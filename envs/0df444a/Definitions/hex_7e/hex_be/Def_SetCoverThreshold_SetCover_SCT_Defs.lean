-- Prove2me | Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
-- name    : SetCoverThreshold_SetCover_SCT_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:03.759149+00:00
-- url     : https://prove2.me/theorems/7ebe6d14-aaa6-5051-80a0-3ae4dda1f09e
-- title:
--   Explicit Feige reduction and degree reduction: definitions
-- statement:
--   Auxiliary definitions for an explicit, computable version of Feige's reduction from 3CNF-5 to Set Cover (Feige 1998, Section 4), and for the degree reduction from 3CNF-$B$ to 3CNF-5 used in Proposition 2.1.2.
--
--   1. **Quasi-polynomial time.** $\mathrm{qbound}(c,n) = n^{c(\lfloor \log_2\lfloor\log_2 n\rfloor\rfloor+1)} + c$ is the time bound of the class $\mathrm{TIME}(n^{O(\log\log n)})$. A function $f$ is *QP-computable* if a one-tape Cook machine computes $f(x)$ within $\mathrm{qbound}(c,|x|)$ steps. $\mathrm{padQ}_c(x)$ appends $\mathrm{qbound}(c,|x|)$ blank symbols to $x$; a Mealy transducer $\mathrm{mealy}(\delta,q_0)$ maps a word letter by letter, emitting a block of output symbols at each step.
--
--   2. **Bit encodings.** $\mathrm{bpair}(u,v)$ is a self-delimiting pairing of bit strings; $\mathrm{satBits}$, $\mathrm{optFinBits}$ and $\mathrm{encOB}$ encode the CNF alphabet, table symbols and the alphabet $\{\bot\}\cup\{0,1\}$ of set-cover instances as bit strings.
--
--   3. **The explicit instance.** For a raw formula (a list of clauses), the number of repetitions $\ell = 2^t\cdot C\lfloor\log_2\lfloor\log_2 p\rfloor\rfloor$, the Hadamard-type code $\mathrm{hcodeRaw}$, and a raw partition-system table, $\mathrm{rawInst}$ builds the set-cover instance of Feige's Section 4 by explicit list manipulation: points are pairs (random string, point of the partition system), and there is one subset for every prover index $i$, question $q$ of prover $i$ and answer $a$. It is a relabelling of the instance $\mathrm{scInst}$ of Theorem 4.4.
--
--   4. **Degree reduction.** $\mathrm{buildCNF}$ maps a CNF formula to a formula in which every clause has three distinct variables and every variable occurs exactly five times: clauses are normalised (tautologies removed, duplicates erased), the formula is doubled, every occurrence gets its own copy variable and the copies of one variable are tied together by a cycle of equality clauses, short clauses are padded by literals $\neg y$ that are forced false by small gadgets, and filler clauses fix the occurrence counts.
--
--   These definitions are the shared interface of a decomposition of the main theorem *A threshold of $\ln n$ for approximating set cover* into reusable lemmas.
--
--   **Formalization Note** All objects are computable Lean functions on lists and natural numbers, so that their polynomial-time computability can be proved with the Complexitylib toolkit.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4), Section 4 (pp. 644-646) and Proposition 2.1.2 (p. 638)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_00.hex_c5.Def_SetCoverThreshold_SetCover_Complexity
import Definitions.hex_84.hex_66.Def_SetCoverThreshold_SetCover_Formula
import Definitions.hex_54.hex_c5.Def_SetCoverThreshold_SetCover_ProofSystem
import Definitions.hex_d7.hex_d4.Def_SetCoverThreshold_SetCover_PartitionSystem
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP

/-! ## Part A: quasi-polynomial time on Cook machines -/

/-- The time bound of `LogLogTime`: `n ^ (c * (⌊log₂ ⌊log₂ n⌋⌋ + 1)) + c`. -/
def qbound (c n : ℕ) : ℕ := n ^ (c * (Nat.log 2 (Nat.log 2 n) + 1)) + c

/-- `f` is computable by a Cook one-tape machine within `qbound c |x|` steps. -/
def QPComputable {S T : Type} (f : List S → List T) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (ι₁ : S ↪ Γ) (ι₂ : T ↪ Γ) (M : TM Γ) (c : ℕ),
    ∀ x : List S, M.HaltsWithin (qbound c x.length) (x.map ι₁) ∧
      M.output (M.run (qbound c x.length) (M.init (x.map ι₁))) = (f x).map (some ∘ ι₂)

/-- Padding: the input followed by `qbound c |x|` blanks (`none`). -/
def padQ {S : Type} (c : ℕ) (x : List S) : List (Option S) :=
  x.map some ++ List.replicate (qbound c x.length) none

/-- A Mealy transducer: finite state, each input symbol emits a list of output symbols. -/
def mealy {A B Q : Type} (δ : Q → A → Q × List B) : Q → List A → List B
  | _, [] => []
  | q, a :: w => (δ q a).2 ++ mealy δ (δ q a).1 w

/-- Binary pair code (the one decoded by `NadlerCLS`' `unbin`). -/
def bpair (u v : List Bool) : List Bool :=
  u.flatMap (fun b => [true, false, b]) ++ false :: v.flatMap (fun b => [true, true, b])

/-- Two-bit code of the CNF alphabet. -/
def satBits : SatSym → List Bool
  | .pos => [false, false]
  | .neg => [false, true]
  | .one => [true, false]
  | .endClause => [true, true]

/-- Code of a table symbol: the separator is `[false]`, entry `j` is `1 1^j 0`. -/
def optFinBits {k : ℕ} : Option (Fin k) → List Bool
  | none => [false]
  | some j => true :: (List.replicate j.val true ++ [false])

/-- Code of a set-cover word: `none ↦ 0`, `some b ↦ 1 b`. -/
def encOB : List (Option Bool) → List Bool :=
  fun s => s.flatMap fun o => match o with
    | none => [false]
    | some b => [true, b]

/-- Bits of the CNF code of a formula. -/
def ybits (φ : Formula5) : List Bool := (encodeCNF φ.toCNF).flatMap satBits

/-- Bits of the code of a partition-system table. -/
def tbits {k : ℕ} (T : List (List (Fin k))) : List Bool := (encodeTable T).flatMap optFinBits

/-! ## Part B: the explicit §4 instance on raw data -/

/-- Number of repetitions: `ℓ(p) = 2^t · C · ⌊log₂ ⌊log₂ p⌋⌋`. -/
def ell (C t p : ℕ) : ℕ := 2 ^ t * (C * Nat.log 2 (Nat.log 2 p))

/-- Hadamard code word of `i + 1` (a `t`-bit nonzero vector when `i + 1 < 2^t`), read at
coordinate `j mod 2^t`. -/
def hcodeRaw (t : ℕ) (i j : ℕ) : Bool :=
  (List.range t).countP (fun b => (i + 1).testBit b && j.testBit b) % 2 == 1

/-- The literal at position `q` of clause `c` of a raw CNF. -/
def litAt (cl : List (List (Bool × ℕ))) (c q : ℕ) : Bool × ℕ :=
  (cl.getD c []).getD q (false, 0)

/-- The `3M` pairs `(clause, position)`. -/
def cpPairs (M : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun c => (List.range 3).map fun q => (c, q)

/-- All random strings of length `ℓ` (coordinate `j` is entry `j`). -/
def rsList (M : ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | ℓ + 1 => (rsList M ℓ).flatMap fun r => (cpPairs M).map fun x => r ++ [x]

/-- Options for coordinate `j` of a question to prover `i`: a clause `(true, c)` or a variable
`(false, v)`. -/
def qOpts (M nv : ℕ) (code : ℕ → ℕ → Bool) (i j : ℕ) : List (Bool × ℕ) :=
  if code i j then (List.range M).map fun c => (true, c) else (List.range nv).map fun v => (false, v)

/-- All questions of length `ℓ` to prover `i`. -/
def qList (M nv : ℕ) (code : ℕ → ℕ → Bool) (i : ℕ) : ℕ → List (List (Bool × ℕ))
  | 0 => [[]]
  | j + 1 => (qList M nv code i j).flatMap fun q => (qOpts M nv code i j).map fun x => q ++ [x]

/-- The eight 3-bit vectors. -/
def bits3 : List (List Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => [a, b, c]

/-- Three bits satisfy clause `c`. -/
def satRaw (cl : List (List (Bool × ℕ))) (c : ℕ) (b : List Bool) : Bool :=
  (List.range 3).any fun p => b.getD p false == (litAt cl c p).1

/-- Canonical answers on one coordinate. -/
def aOpts (cl : List (List (Bool × ℕ))) : Bool × ℕ → List (List Bool)
  | (true, c) => bits3.filter (satRaw cl c)
  | (false, _) => [[false, false, false], [true, false, false]]

/-- All canonical answers to a question. -/
def aList (cl : List (List (Bool × ℕ))) : List (Bool × ℕ) → List (List (List Bool))
  | [] => [[]]
  | x :: q => (aOpts cl x).flatMap fun b => (aList cl q).map fun a => b :: a

/-- All set indices `(i, q, a)`. -/
def setList (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool) :
    List (ℕ × List (Bool × ℕ) × List (List Bool)) :=
  (List.range k).flatMap fun i =>
    (qList cl.length (3 * cl.length / 5) code i ℓ).flatMap fun q =>
      (aList cl q).map fun a => (i, q, a)

/-- The question prover `i` receives on random string `r`. -/
def qRaw (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) :
    List (Bool × ℕ) :=
  (List.range r.length).map fun j =>
    let x := r.getD j (0, 0)
    if code i j then (true, x.1) else (false, (litAt cl x.1 x.2).2)

/-- The induced assignment to the distinguished variables. -/
def indRaw (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) (a : List (List Bool)) : List Bool :=
  (List.range r.length).map fun j =>
    let x := r.getD j (0, 0)
    let b := a.getD j []
    if code i j then b.getD x.2 false else b.getD 0 false

/-- Little-endian value of a bit string. -/
def labelRaw : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * labelRaw bs

/-- Membership of point `(r, b)` in set `(i, q, a)`. -/
def memRaw (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (T : List (List ℕ))
    (pt : List (ℕ × ℕ) × ℕ) (s : ℕ × List (Bool × ℕ) × List (List Bool)) : Bool :=
  decide (qRaw cl code s.1 pt.1 = s.2.1) &&
    decide ((T.getD pt.2 []).getD (labelRaw (indRaw code s.1 pt.1 s.2.2)) 0 = s.1)

/-- All points `(r, b)`. -/
def rawPts (cl : List (List (Bool × ℕ))) (ℓ m' : ℕ) : List (List (ℕ × ℕ) × ℕ) :=
  (rsList cl.length ℓ).flatMap fun r => (List.range m').map fun b => (r, b)

/-- The explicit §4 set-cover instance. -/
def rawInst (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool) (T : List (List ℕ))
    (m' : ℕ) : SCInstance where
  n := (rawPts cl ℓ m').length
  sets := (setList cl ℓ k code).map fun s =>
    Finset.univ.filter fun i : Fin (rawPts cl ℓ m').length =>
      memRaw cl code T ((rawPts cl ℓ m').get i) s = true

/-- The table of a partition system with natural-number entries. -/
def tableNat {m L k d : ℕ} (P : PartitionSystem m L k d) : List (List ℕ) :=
  P.table.map (List.map Fin.val)

/-! ## Part C: the 3CNF-B → 3CNF-5 construction (proof of Proposition 2.1.2) -/

/-- A clause containing complementary literals. -/
def isTaut (C : List (Bool × ℕ)) : Bool :=
  C.any fun l => C.any fun l' => l'.2 == l.2 && l'.1 != l.1

/-- Normalization: drop tautologies, remove repeated literals, keep at most three literals. -/
def normCNF (F : CNF) : CNF := (F.filter fun C => !isTaut C).map fun C => (C.eraseDups).take 3

/-- The doubled normalized formula: every variable that occurs, occurs at least twice. -/
def dblCNF (F : CNF) : CNF := normCNF F ++ normCNF F

/-- Variables of the occurrences, in order. -/
def occVars (F : CNF) : List ℕ := (dblCNF F).flatMap fun C => C.map Prod.snd

/-- The next occurrence (cyclically) of the variable of occurrence `j`. -/
def nextOcc (F : CNF) (j : ℕ) : ℕ :=
  let vs := occVars F
  let v := vs.getD j 0
  match ((vs.drop (j + 1)).findIdx? fun u => u == v) with
  | some i => j + 1 + i
  | none => vs.idxOf v

/-- Derived clauses: occurrence `j` becomes the fresh variable `j`. -/
def derivedCNF (F : CNF) : CNF :=
  let D := dblCNF F
  (List.range D.length).map fun ci =>
    let off := ((D.take ci).map List.length).sum
    (List.range (D.getD ci []).length).map fun q => (((D.getD ci []).getD q (false, 0)).1, off + q)

/-- Equality cycle clauses `(x_j ∨ ¬x_next)`, `(¬x_j ∨ x_next)`. -/
def cycleCNF (F : CNF) : CNF :=
  (List.range (occVars F).length).flatMap fun j =>
    [[(true, j), (false, nextOcc F j)], [(false, j), (true, nextOcc F j)]]

/-- The short clauses that receive dummy literals. -/
def shortCNF (F : CNF) : CNF := derivedCNF F ++ cycleCNF F

/-- Number of dummy slots before clause `s`. -/
def padOff (S : CNF) (s : ℕ) : ℕ := ((S.take s).map fun C => 3 - C.length).sum

/-- Total number of dummy slots. -/
def padTotal (S : CNF) : ℕ := (S.map fun C => 3 - C.length).sum

/-- Short clauses padded by `¬y` literals, `y` numbered from `J`. -/
def paddedCNF (J : ℕ) (S : CNF) : CNF :=
  (List.range S.length).map fun s =>
    S.getD s [] ++ (List.range (3 - (S.getD s []).length)).map fun i => (false, J + padOff S s + i)

/-- Forcing gadget of slot `q`: `y ∨ ±z₁ ∨ ±z₂`. -/
def gadgetCNF (J h : ℕ) : CNF :=
  (List.range h).flatMap fun q =>
    let y := J + q
    let z₁ := J + h + 2 * q
    let z₂ := J + h + 2 * q + 1
    [[(true, y), (true, z₁), (true, z₂)], [(true, y), (false, z₁), (true, z₂)],
      [(true, y), (true, z₁), (false, z₂)], [(true, y), (false, z₁), (false, z₂)]]

/-- Residue block: gives `z` one positive occurrence and four fresh `w`s five each. -/
def e1Block (z w : ℕ) : CNF :=
  [[(true, z), (true, w), (true, w + 1)],
    [(true, w + 1), (true, w + 2), (true, w + 3)], [(true, w + 1), (true, w + 2), (true, w + 3)],
    [(true, w), (true, w + 2), (true, w + 3)], [(true, w), (true, w + 2), (true, w + 3)],
    [(true, w), (true, w + 1), (true, w + 3)], [(true, w), (true, w + 1), (true, w + 2)]]

/-- Filler clauses: every `z` gets exactly one more (positive) occurrence. -/
def fillerCNF (J h : ℕ) : CNF :=
  let r := (2 * h) % 3
  ((List.range r).flatMap fun e => e1Block (J + h + e) (J + 3 * h + 4 * e)) ++
    (List.range ((2 * h - r) / 3)).map fun u =>
      [(true, J + h + r + 3 * u), (true, J + h + r + 3 * u + 1), (true, J + h + r + 3 * u + 2)]

/-- A fixed satisfiable 3CNF-5 formula (used when the normalized formula is empty):
`(x₀ ∨ x₁ ∨ x₂)` five times. -/
def defaultCNF : CNF := List.replicate 5 [(true, 0), (true, 1), (true, 2)]

/-- The 3CNF-5 formula built from a CNF formula. -/
def buildCNF (F : CNF) : CNF :=
  if normCNF F = [] then defaultCNF else
    let J := (occVars F).length
    let S := shortCNF F
    let h := padTotal S
    paddedCNF J S ++ gadgetCNF J h ++ fillerCNF J h

/-- Number of variables of `buildCNF F`. -/
def buildVars (F : CNF) : ℕ :=
  if normCNF F = [] then 3 else
    (occVars F).length + 3 * padTotal (shortCNF F) + 4 * ((2 * padTotal (shortCNF F)) % 3)

end SetCoverThreshold.SetCover.SCT


