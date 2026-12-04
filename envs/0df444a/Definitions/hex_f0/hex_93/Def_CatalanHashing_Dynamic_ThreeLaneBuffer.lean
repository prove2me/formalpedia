-- Prove2me | Definitions.hex_f0.hex_93.Def_CatalanHashing_Dynamic_ThreeLaneBuffer
-- name    : CatalanHashing_Dynamic_ThreeLaneBuffer
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T15:08:01.797962+00:00
-- url     : https://prove2.me/theorems/f09324c8-28b9-5736-b241-ad83aeb192b8
-- title:
--   Three-lane low-load storage and its native scan costs
-- statement:
--   The low-load dictionary has $G$ cyclic groups and three word cells per group. A prefix lookup receives the observed triples starting at a key's home. An ordinary operation may read, write, or make finite hash observations, and deletion returns the previous buffer value. A rebuild boundary resets the three lanes. Native scan cost counts the number of forward groups needed to cover all touched cells. The prefix and maintenance costs may be bounded separately.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, §§5–6, Lemma 8.1 and Appendix C. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges

namespace CatalanHashing.Dynamic.ThreeLaneBuffer
open WindowRouting WindowKernels

abbrev Address (G : ℕ) := Fin G × Fin 3
abbrev Image (G w b : ℕ) := Address G → Cell w b

def zero (G w b : ℕ) : Image G w b := fun _ => (0,0)

/-- Native operations of the low-load structure. A transient computation may
adaptively inspect a cell of one of three lanes or make a finite oracle observation. -/
inductive Program (G w b : ℕ) where
  | read (i : Address G) (next : Cell w b → Program G w b)
  | write (i : Address G) (cell : Cell w b) (next : Program G w b)
  | sample (o : Observation w) (next : ℕ → Program G w b)
  | halt (answer : Answer w) (globals : GlobalState w)

structure Output (G w b : ℕ) where
  answer : Answer w
  mem : Image G w b
  glob : GlobalState w
  touched : Finset (Address G)

def Program.eval {G w b : ℕ} (B : ℕ) (ω : Omega w) : Program G w b → Image G w b → Output G w b
  | .read i f, m =>
    let o := (f (m i)).eval B ω m
    {o with touched := insert i o.touched}
  | .write i c f, m =>
    let o := f.eval B ω (Function.update m i c)
    {o with touched := insert i o.touched}
  | .sample obs f, m => (f (obs.eval ω)).eval B ω m
  | .halt a g, m => ⟨a,m,g.take B,∅⟩

def scan {G w b : ℕ} (m : Image G w b) (t : Fin G) (n : ℕ) : List (Fin 3 → Cell w b) :=
  (List.range n).map fun d l => m (shift t d,l)

/-- Search only the already observed rows. The ordinary program performs
insertion, deletion or lazy maintenance. On deletion it returns the previous
buffer answer so the caller knows whether a resident deletion is needed. -/
structure Buffer (G w b : ℕ) where
  inspect : Key w → GlobalState w → ℕ → List (Fin 3 → Cell w b) → Draw w (Option (Answer w))
  ordinary : Op w → GlobalState w → Program G w b

/-- Reference execution of the three lanes alone, initialized afresh on every
boundary of the window schedule. -/
def Buffer.before {G w b : ℕ} (P : Buffer G w b) (T B : ℕ) (ω : Omega w)
    (σ : List (Op w)) : ℕ → Image G w b × GlobalState w
  | 0 => (zero G w b,[])
  | i+1 =>
    let p := P.before T B ω σ i
    match σ[i]? with
    | none => p
    | some op =>
      if rebuildEpoch T σ i = rebuildEpoch T σ (i+1) then
        let o := (P.ordinary op p.2).eval B ω p.1
        (o.mem,o.glob)
      else (zero G w b,[])

/-- Sound prefix answers, a decision at a full cycle, and the return value of
deletion. These conditions concern only the incremental insertion dictionary. -/
noncomputable def nativeAt {G w b : ℕ} [NeZero G] (P : Buffer G w b) (T B : ℕ)
    (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) : Prop :=
  let (mem,g) := P.before T B ω σ i
  (∀ k : Key w, let t := canonical G (ω (0,k))
    ∀ n ≤ G, let a := (P.inspect k g t.val (scan mem t n)).eval ω
      (∀ v, a = some v → v = (stateAt T σ i).inserted k) ∧
      (n = G → a.isSome)) ∧
  (∀ k, σ[i] = .delete k → ((P.ordinary (.delete k) g).eval B ω mem).answer = (stateAt T σ i).inserted k)

noncomputable def nativeCost {G w b : ℕ} [NeZero G] (P : Buffer G w b) (T B : ℕ)
    (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) (u β : ℕ) : Prop :=
  let (mem,g) := P.before T B ω σ i
  let k := WindowCharges.opKey σ[i]
  let t := canonical G (ω (0,k))
  (∀ p ∈ ((P.ordinary σ[i] g).eval B ω mem).touched, ∃ d < u, p.1 = shift t d) ∧
  (σ[i] = .query k → ∀ n ≤ G, β < n →
    ((P.inspect k g t.val (scan mem t n)).eval ω).isSome)

end CatalanHashing.Dynamic.ThreeLaneBuffer


