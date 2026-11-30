-- Prove2me | Definitions.hex_78.hex_18.Def_HRC_CACHE1
-- name    : HRC_CACHE1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:48:55.32827+00:00
-- url     : https://prove2.me/theorems/78181cef-0881-5877-a2c6-2d8d5ebb694f
-- title:
--   Hypergraph recovery library, part CACHE1 (CACHE)
-- statement:
--   Part `HRC_CACHE1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CACHE.Defs`: CACHE / Defs — the fixed pair cache (Theorem F.1, Lemmas G.1, G.2): computable decoder
--
--   - `Solutions.CACHE.Box`: CACHE / Box — box semantics: sketches, certificate success, erasure, the cut lemma
--
--   - `Solutions.CACHE.Dec`: CACHE / Dec — correctness of power-sum link decoding (`decodeLink`)
--
--   - `Solutions.CACHE.Ideal`: CACHE / Ideal — the true pair vectors, ideal sketch states, good events, invariants
--
--   - `Solutions.CACHE.Stage`: CACHE / Stage — the stage induction of Theorem F.1 (deterministic, on the good events)
--
--   - `Solutions.CACHE.Run`: CACHE / Run — all dyadic stages (Theorem F.1 on the good events)
--
--   - `Solutions.CACHE.Labels`: CACHE / Labels — component labels, record lookup, deletion counting
--
--   - `Solutions.CACHE.G1`: CACHE / G1 — the base partition (Lemma G.1) on the good events
--
--   - `Solutions.CACHE.G2`: CACHE / G2 — exact residual access (Lemma G.2): links of low and raw records
--
--   - `Solutions.CACHE.Good`: CACHE / Good — the deterministic success theorem: on the good events the decoder returns an interface satisfying `Good` (Proposition 4.1 / Lemmas G.1, G.2)
--
--   - `Solutions.CACHE.Prob`: CACHE / Prob — failure probability of the cache (Theorem F.1 / Lemma G.1 probability part)
--
--   - `Solutions.CACHE.Main`: CACHE / Main — the cache success theorem (abstract boxes)
--
--   - `Solutions.CACHE.APBox`: CACHE / APBox — the all-pairs box (stages with `h ≥ n`): one register per pair coordinate, deterministic decoding; plus monotonicity of `BoxSpec`.
--
--   - `Solutions.CACHE.Codec`: CACHE / Codec — flat coin bit vectors for structured coin spaces
--
--   It builds on the parts `HRC_ALG1`, `HRC_GF1`, `HRC_LA1`, `HRC_PR1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb
import Definitions.hex_4e.hex_e4.Def_HRC_ALG1
import Definitions.hex_fd.hex_5f.Def_HRC_GF1
import Definitions.hex_b9.hex_ba.Def_HRC_LA1
import Definitions.hex_3f.hex_6a.Def_HRC_PR1

section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG
structure Box (F : Type) (m : ℕ) where
  Seed : Type
  nS : ℕ
  nP : ℕ
  cS : (p : ℕ) → Seed → ℕ → ℕ × ℕ → ZMod p
  cP : Seed → ℕ → ℕ × ℕ → Fin m → F
  dec : (p : ℕ) → Seed → (ℕ → ZMod p) → (ℕ → F) →
    Option (List ((ℕ × ℕ) × ZMod p × (Fin m → F)))
variable {F : Type} [Field F] [DecidableEq F]
abbrev BSt (F : Type) (p : ℕ) := (ℕ → ZMod p) × (ℕ → F)
def eraseSt {m : ℕ} (B : Box F m) (p : ℕ) (s : B.Seed) (st : BSt F p)
    (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) : BSt F p :=
  (fun i => st.1 i - (recs.map (fun c => B.cS p s i c.1 * c.2.1)).sum,
   fun i => st.2 i - (recs.map (fun c => ∑ j, B.cP s i c.1 j * c.2.2 j)).sum)
def nSt (k : ℕ) : ℕ := Nat.log 2 (Mpow k)
def cc (s : ℕ) : ℕ := 2 * 2 ^ s - 1
def hh (r k s : ℕ) : ℕ := 2 ^ Nat.clog 2 (r * (k - 1) / 2 ^ s + 1)
def ptIdx (n u v ℓ : ℕ) : ℕ := n + 2 * (u * n + v) + ℓ
def momN (c : ℕ) (x : F × F × F) (j : ℕ) : F :=
  if j < 2 * c then x.1 ^ j else if j < 3 * c then x.2.1 * x.1 ^ (j - 2 * c)
  else x.2.2 * x.1 ^ (j - 3 * c)
def momOf (c : ℕ) (R : List (F × F × F)) : Fin (4 * c) → F :=
  fun j => (R.map (fun x => momN c x j.val)).sum
def decodeLink (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F)
    (w c : ℕ) (L : List F) : Option (List (F × F × F)) :=
  match psd w (L.take (2 * c)) with
  | none => none
  | some τs =>
    if τs.length = w then
      some (τs.zip ((cf w ((L.drop (2 * c)).take c) τs).zip (cf w (L.drop (3 * c)) τs)))
    else none
abbrev ARec (F : Type) := (ℕ × ℕ) × ℕ × List (F × F × F)
abbrev CRec (F : Type) := (ℕ × ℕ) × ℕ × List F
def stageDec (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F) (c : ℕ) (B : Box F (4 * c)) (p : ℕ) (s : B.Seed)
    (st : BSt F p) (A : List (ARec F)) : Option (List (ARec F) × List (CRec F)) :=
  let st' := eraseSt B p s st (A.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), momOf c a.2.2)))
  (B.dec p s st'.1 st'.2).map (fun C =>
    (C.filterMap (fun e => if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ c then
        (decodeLink psd cf e.2.1.val c (List.ofFn e.2.2)).map (fun R => (e.1, e.2.1.val, R)) else none),
     C.filterMap (fun e => if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ c then none else
        some (e.1, e.2.1.val, List.ofFn e.2.2))))
def runPre (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F) (S : ℕ) (B : (s : ℕ) → Box F (4 * cc s)) (p : ℕ)
    (seeds : (s : Fin S) → (B s).Seed) (st : Fin S → BSt F p) :
    ℕ → Option (List (ARec F) × List (CRec F))
  | 0 => some ([], [])
  | j + 1 =>
    if h : j < S then
      (runPre psd cf S B p seeds st j).bind (fun AC =>
        (stageDec psd cf (cc j) (B j) p (seeds ⟨j, h⟩) (st ⟨j, h⟩) AC.1).map
          (fun NC => (AC.1 ++ NC.1, NC.2)))
    else runPre psd cf S B p seeds st j
def edgeAdj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  u != v && es.any (fun f => (f.1 == u && f.2 == v) || (f.1 == v && f.2 == u))
def labelsOf (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map (fun v => (reachL n (edgeAdj es) (fun _ => false) v).headD v)
def finalP0 (n K : ℕ) (BF : Box F 0) (p : ℕ) (sF : BF.Seed) (stF : BSt F p)
    (A : List (ARec F)) (Cp : List (CRec F)) : Option (List ℕ) :=
  let recs : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F)) :=
    A.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), fun _ => 0)) ++
      Cp.map (fun c => (c.1, ((c.2.1 : ℕ) : ZMod p), fun _ => 0))
  let st' := eraseSt BF p sF stF recs
  (BF.dec p sF st'.1 st'.2).map (fun CF =>
    labelsOf n (CF.map Prod.fst ++ (Cp.filter (fun c => decide (K < c.2.1))).map Prod.fst))
def tagL (t : List F) (e : List ℕ) : F := (e.map (fun v => t.getD v 0)).sum
def betaL (n : ℕ) (elt : ℕ → F) (f : ℕ × ℕ) (ℓ : ℕ) (e : List ℕ) : F :=
  (e.map (fun w => (elt (ptIdx n f.1 f.2 ℓ) - elt w)⁻¹)).sum
def tripL (n : ℕ) (elt : ℕ → F) (t : List F) (f : ℕ × ℕ) (e : List ℕ) : F × F × F :=
  (tagL t e, betaL n elt f 0 e, betaL n elt f 1 e)
def npair (u v : ℕ) : ℕ × ℕ := (min u v, max u v)
def dPair (D : List (List ℕ)) (u v : ℕ) : List (List ℕ) :=
  D.filter (fun e => e.contains u && e.contains v)
def lookA (A : List (ARec F)) (f : ℕ × ℕ) : Option (ARec F) := A.find? (fun a => a.1 == f)
def lookC (Cp : List (CRec F)) (f : ℕ × ℕ) : Option (CRec F) := Cp.find? (fun a => a.1 == f)
def residL (n : ℕ) (elt : ℕ → F) (t : List F) (c : ℕ) (f : ℕ × ℕ) (L : List F)
    (dD : List (List ℕ)) : List F :=
  (List.range (4 * c)).map (fun j =>
    L.getD j 0 - (dD.map (fun e => momN c (tripL n elt t f e) j)).sum)
def cntF (A : List (ARec F)) (Cp : List (CRec F)) (D : List (List ℕ)) (u v : ℕ) : ℕ :=
  match lookA A (npair u v) with
  | some a => a.2.1 - (dPair D u v).length
  | none =>
    match lookC Cp (npair u v) with
    | some c => c.2.1 - (dPair D u v).length
    | none => 0
def linkF (n c : ℕ) (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F) (elt : ℕ → F) (t : List F) (A : List (ARec F))
    (Cp : List (CRec F)) (D : List (List ℕ)) (u v : ℕ) : List (F × F × F) :=
  match lookA A (npair u v) with
  | some a => a.2.2.filter (fun x => !((dPair D u v).any (fun e => tagL t e == x.1)))
  | none =>
    match lookC Cp (npair u v) with
    | some cr =>
      ((decodeLink psd cf (cr.2.1 - (dPair D u v).length) c
        (residL n elt t c (npair u v) cr.2.2 (dPair D u v))).getD [])
    | none => []
def mkIface (n c : ℕ) (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F) (elt : ℕ → F) (t : List F) (P0 : List ℕ)
    (A : List (ARec F)) (Cp : List (CRec F)) : Iface F where
  P0 := P0
  cnt := cntF A Cp
  link := linkF n c psd cf elt t A Cp
  pole := elt
  pt := fun a b ℓ => elt (ptIdx n a b ℓ)
  tag := tagL t
def crossA (P0 : List ℕ) (A : List (ARec F)) : List (ARec F) :=
  A.filter (fun a => lab P0 a.1.1 != lab P0 a.1.2)
def crossC (P0 : List ℕ) (Cp : List (CRec F)) : List (CRec F) :=
  Cp.filter (fun a => lab P0 a.1.1 != lab P0 a.1.2)
def cacheDec (n k : ℕ) (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F) (elt : ℕ → F) (B : (s : ℕ) → Box F (4 * cc s))
    (BF : Box F 0) (p : ℕ) (t : List F) (seeds : (s : Fin (nSt k)) → (B s).Seed) (sF : BF.Seed)
    (st : Fin (nSt k) → BSt F p) (stF : BSt F p) : Option (Iface F) :=
  match runPre psd cf (nSt k) B p seeds st (nSt k) with
  | none => none
  | some (A, Cp) =>
    match finalP0 n (k - 1) BF p sF stF A Cp with
    | none => none
    | some P0 => some (mkIface n (Mpow k - 1) psd cf elt t P0 (crossA P0 A) (crossC P0 Cp))
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG
variable {F : Type} [Field F] [DecidableEq F]
def pairsF (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun f => f.1 < f.2)
theorem mem_pairsF {n : ℕ} {f : ℕ × ℕ} : f ∈ pairsF n ↔ f.1 < f.2 ∧ f.2 < n := by
  unfold pairsF
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, h⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨⟨by omega, h2⟩, h⟩
def stOf {m : ℕ} (B : Box F m) (p : ℕ) (s : B.Seed) (n : ℕ) (x : ℕ × ℕ → ZMod p × (Fin m → F)) :
    BSt F p :=
  (fun i => ∑ f ∈ pairsF n, B.cS p s i f * (x f).1,
   fun i => ∑ f ∈ pairsF n, ∑ j, B.cP s i f j * (x f).2 j)
def PayOK {p m : ℕ} (n : ℕ) (x : ℕ × ℕ → ZMod p × (Fin m → F)) : Prop :=
  ∀ f ∈ pairsF n, (x f).1 = 0 → (x f).2 = 0
def ConnAv (C : List (ℕ × ℕ)) (X : Finset ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ ((a, b) ∈ C ∨ (b, a) ∈ C))
structure CertOK {p m : ℕ} (n h : ℕ) (x : ℕ × ℕ → ZMod p × (Fin m → F))
    (C : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) : Prop where
  nodup : (C.map Prod.fst).Nodup
  mem : ∀ c ∈ C, c.1 ∈ pairsF n ∧ (x c.1).1 ≠ 0 ∧ c.2 = x c.1
  sep : ∀ f ∈ pairsF n, (x f).1 ≠ 0 → f ∉ C.map Prod.fst → ∀ X : Finset ℕ, X.card < h →
    f.1 ∉ X → f.2 ∉ X → ConnAv (C.map Prod.fst) X f.1 f.2
def BoxOK {m : ℕ} (B : Box F m) (p : ℕ) (s : B.Seed) (n h : ℕ)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) : Prop :=
  ∃ C, B.dec p s (stOf B p s n x).1 (stOf B p s n x).2 = some C ∧ CertOK n h x C
def BoxSpec {m : ℕ} (B : Box F m) [Fintype B.Seed] (n h pmin pmax : ℕ) (β : ℝ) : Prop :=
  ∀ p, p.Prime → pmin ≤ p → p < pmax → ∀ x : ℕ × ℕ → ZMod p × (Fin m → F), PayOK n x →
    PunctSketch.coinProb (fun s : B.Seed => ¬ BoxOK B p s n h x) ≤ β
def BoxCap {m : ℕ} (B : Box F m) (cap : ℕ) : Prop :=
  ∀ p s a b C, B.dec p s a b = some C → C.length ≤ cap
def recVec {p m : ℕ} (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) (f : ℕ × ℕ) :
    ZMod p × (Fin m → F) :=
  ((recs.filter (fun c => c.1 = f)).map Prod.snd).sum
theorem recVec_nil {p m : ℕ} (f : ℕ × ℕ) :
    recVec ([] : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) f = 0 := by
  simp [recVec]
theorem recVec_cons {p m : ℕ} (c : (ℕ × ℕ) × ZMod p × (Fin m → F)) (recs) (f : ℕ × ℕ) :
    recVec (c :: recs) f = (if c.1 = f then c.2 else 0) + recVec recs f := by
  unfold recVec
  by_cases h : c.1 = f <;> simp [List.filter_cons, h]
theorem recVec_append {p m : ℕ} (r1 r2 : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) (f : ℕ × ℕ) :
    recVec (r1 ++ r2) f = recVec r1 f + recVec r2 f := by
  simp [recVec, List.filter_append]
theorem recVec_of_mem {p m : ℕ} {recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F))}
    (hnd : (recs.map Prod.fst).Nodup) {c : (ℕ × ℕ) × ZMod p × (Fin m → F)} (hc : c ∈ recs) :
    recVec recs c.1 = c.2 := by
  induction recs with
  | nil => simp at hc
  | cons d rest ih =>
    rw [recVec_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hc with h | h
    · subst h
      rw [if_pos rfl]
      have : recVec rest c.1 = 0 := by
        unfold recVec
        rw [List.filter_eq_nil_iff.2 (fun x hx => by
          simp only [decide_eq_true_eq]
          intro he; exact hnd.1 (he ▸ List.mem_map_of_mem hx))]
        simp
      rw [this, add_zero]
    · have hne : d.1 ≠ c.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem h)
      rw [if_neg hne, zero_add, ih hnd.2 h]
theorem recVec_of_not_mem {p m : ℕ} {recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F))} {f : ℕ × ℕ}
    (hf : f ∉ recs.map Prod.fst) : recVec recs f = 0 := by
  unfold recVec
  rw [List.filter_eq_nil_iff.2 (fun x hx => by
    simp only [decide_eq_true_eq]
    intro he; exact hf (he ▸ List.mem_map_of_mem hx))]
  simp
theorem sum_ite_pairs {M : Type*} [AddCommMonoid M] {n : ℕ} {g : ℕ × ℕ} (hg : g ∈ pairsF n)
    (φ : ℕ × ℕ → M) : ∑ f ∈ pairsF n, (if g = f then φ f else 0) = φ g := by
  rw [Finset.sum_ite_eq]; simp [hg]
theorem erase_sumS {m : ℕ} (B : Box F m) (p : ℕ) (s : B.Seed) (n i : ℕ)
    (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) (hrec : ∀ c ∈ recs, c.1 ∈ pairsF n) :
    (recs.map (fun c => B.cS p s i c.1 * c.2.1)).sum =
      ∑ f ∈ pairsF n, B.cS p s i f * (recVec recs f).1 := by
  induction recs with
  | nil => simp [recVec_nil]
  | cons c rest ih =>
    rw [List.map_cons, List.sum_cons, ih (fun c' h => hrec c' (List.mem_cons_of_mem _ h))]
    simp only [recVec_cons, Prod.fst_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← sum_ite_pairs (hrec c (List.mem_cons_self ..)) (fun f => B.cS p s i f * c.2.1)]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp
theorem erase_sumP {m : ℕ} (B : Box F m) (p : ℕ) (s : B.Seed) (n i : ℕ)
    (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F))) (hrec : ∀ c ∈ recs, c.1 ∈ pairsF n) :
    (recs.map (fun c => ∑ j, B.cP s i c.1 j * c.2.2 j)).sum =
      ∑ f ∈ pairsF n, ∑ j, B.cP s i f j * (recVec recs f).2 j := by
  induction recs with
  | nil => simp [recVec_nil]
  | cons c rest ih =>
    rw [List.map_cons, List.sum_cons, ih (fun c' h => hrec c' (List.mem_cons_of_mem _ h))]
    simp only [recVec_cons, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← sum_ite_pairs (hrec c (List.mem_cons_self ..)) (fun f => ∑ j, B.cP s i f j * c.2.2 j)]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp
theorem eraseSt_stOf {m : ℕ} (B : Box F m) (p : ℕ) (s : B.Seed) (n : ℕ)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → F)))
    (hrec : ∀ c ∈ recs, c.1 ∈ pairsF n) :
    eraseSt B p s (stOf B p s n x) recs = stOf B p s n (fun f => x f - recVec recs f) := by
  unfold eraseSt stOf
  ext i
  · simp only [erase_sumS B p s n i recs hrec, Prod.fst_sub, mul_sub, Finset.sum_sub_distrib]
  · simp only [erase_sumP B p s n i recs hrec, Prod.snd_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib]
theorem rtg_cross {R : ℕ → ℕ → Prop} {side : ℕ → Prop} {a b : ℕ}
    (h : Relation.ReflTransGen R a b) (hab : side a ↔ ¬ side b) :
    ∃ x y, R x y ∧ (side x ↔ ¬ side y) := by
  induction h with
  | refl => exact absurd hab (by tauto)
  | tail hab' hbc ih =>
    rename_i b' c'
    by_cases hs : side b' ↔ ¬ side c'
    · exact ⟨_, _, hbc, hs⟩
    · exact ih (by tauto)
theorem cert_cross {p m n h : ℕ} {x : ℕ × ℕ → ZMod p × (Fin m → F)}
    {C : List ((ℕ × ℕ) × ZMod p × (Fin m → F))} (hC : CertOK n h x C) (side : ℕ → Prop)
    (Y : Finset ℕ)
    (hY : ∀ f ∈ pairsF n, (x f).1 ≠ 0 → (side f.1 ↔ ¬ side f.2) → f.1 ∈ Y ∧ f.2 ∈ Y)
    (hYh : Y.card < h) :
    ∀ f ∈ pairsF n, (x f).1 ≠ 0 → (side f.1 ↔ ¬ side f.2) → f ∈ C.map Prod.fst := by
  intro f hf hx hcr
  by_contra hfC
  classical
  set X := Y \ {f.1, f.2} with hX
  have hXc : X.card < h := lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hYh
  have h1 : f.1 ∉ X := by simp [hX]
  have h2 : f.2 ∉ X := by simp [hX]
  have hconn := hC.sep f hf hx hfC X hXc h1 h2
  obtain ⟨a, b, ⟨ha, hb, hab⟩, hside⟩ := rtg_cross hconn hcr
  have hpf := mem_pairsF.1 hf
  have key : ∀ g ∈ C.map Prod.fst, (g = (a, b) ∨ g = (b, a)) → g = f := by
    intro g hg hgab
    obtain ⟨c, hcC, rfl⟩ := List.mem_map.1 hg
    obtain ⟨hcp, hcx, -⟩ := hC.mem c hcC
    have hcr' : side c.1.1 ↔ ¬ side c.1.2 := by
      rcases hgab with h | h <;> rw [h] <;> tauto
    obtain ⟨hy1, hy2⟩ := hY c.1 hcp hcx hcr'
    have hn1 : c.1.1 ∉ X := by rcases hgab with h | h <;> rw [h] <;> assumption
    have hn2 : c.1.2 ∉ X := by rcases hgab with h | h <;> rw [h] <;> assumption
    have e1 : c.1.1 = f.1 ∨ c.1.1 = f.2 := by
      by_contra hc; push Not at hc; exact hn1 (by simp [hX, hy1, hc.1, hc.2])
    have e2 : c.1.2 = f.1 ∨ c.1.2 = f.2 := by
      by_contra hc; push Not at hc; exact hn2 (by simp [hX, hy2, hc.1, hc.2])
    have hlt := (mem_pairsF.1 hcp).1
    have hne : c.1.1 ≠ c.1.2 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · omega
    · exact Prod.ext e1 e2
    · omega
    · omega
  rcases hab with hab | hab
  · exact hfC (key _ hab (Or.inl rfl) ▸ hab)
  · exact hfC (key _ hab (Or.inr rfl) ▸ hab)
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov
variable {F : Type} [Field F] [DecidableEq F]
def RootSpec (psd : ℕ → List F → Option (List F)) : Prop :=
  ∀ xs : List F, xs.Nodup → (∀ x ∈ xs, x ≠ 0) → ∀ s : List F,
    (∀ j < 2 * xs.length, s.getD j 0 = (xs.map (· ^ j)).sum) →
      ∃ l, psd xs.length s = some l ∧ l.Perm xs
def CoefSpec (cf : ℕ → List F → List F → List F) : Prop :=
  ∀ xs cs : List F, xs.length = cs.length → xs.Nodup → (∀ x ∈ xs, x ≠ 0) → ∀ s : List F,
    (∀ j < xs.length, s.getD j 0 = ((xs.zip cs).map (fun q => q.2 * q.1 ^ j)).sum) →
      cf xs.length s xs = cs
def pick (R : List (F × F × F)) (τ : F) : F × F × F := (R.find? (fun y => y.1 == τ)).getD (τ, 0, 0)
theorem pick_fst (R : List (F × F × F)) (τ : F) : (pick R τ).1 = τ := by
  unfold pick
  cases h : R.find? (fun y => y.1 == τ) with
  | none => rfl
  | some y => simpa using List.find?_some h
theorem pick_of_mem {R : List (F × F × F)} (hR : (R.map Prod.fst).Nodup) {y : F × F × F}
    (hy : y ∈ R) : pick R y.1 = y := by
  unfold pick
  have hs : (R.find? (fun z => z.1 == y.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨y, hy, by simp⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
  rw [hz]
  simp only [Option.getD_some]
  have hzR := List.mem_of_find?_eq_some hz
  have hz1 : z.1 = y.1 := by simpa using List.find?_some hz
  exact List.inj_on_of_nodup_map hR hzR hy hz1
theorem sum_fin_get {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    ∑ j : Fin l.length, g (l.get j) = (l.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp
theorem zip_map_sum {α : Type*} (l : List α) (g h : α → F) (u : F → F → F) :
    (((l.map g).zip (l.map h)).map (fun q => u q.1 q.2)).sum = (l.map (fun y => u (g y) (h y))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
theorem zip3_map {α β γ : Type*} (l : List (α × β × γ)) :
    (l.map Prod.fst).zip ((l.map (fun y => y.2.1)).zip (l.map (fun y => y.2.2))) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem decodeLink_spec {psd : ℕ → List F → Option (List F)} {cf : ℕ → List F → List F → List F}
    (hpsd : RootSpec psd) (hcf : CoefSpec cf) {c : ℕ} (R : List (F × F × F))
    (hR : (R.map Prod.fst).Nodup) (hR0 : ∀ y ∈ R, y.1 ≠ 0) (hRc : R.length ≤ c) (L : List F)
    (hL : ∀ j < 4 * c, L.getD j 0 = (R.map (fun x => momN c x j)).sum) :
    ∃ R', decodeLink psd cf R.length c L = some R' ∧ R'.Perm R := by
  have hlen0 : (R.map Prod.fst).length = R.length := by simp
  obtain ⟨τs, hτ, hperm⟩ := hpsd (R.map Prod.fst) hR (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hR0 y hy) (L.take (2 * c)) (by
      intro j hj
      rw [hlen0] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega),
        ← List.getD_eq_getElem?_getD, hL j (by omega), List.map_map]
      congr 1
      apply List.map_congr_left
      intro y _
      simp [momN, show j < 2 * c by omega])
  rw [hlen0] at hτ
  have hτlen : τs.length = R.length := by rw [hperm.length_eq]; simp
  have hτnd : τs.Nodup := hperm.nodup_iff.2 hR
  set R'' := τs.map (pick R) with hR''
  have hR''perm : R''.Perm R := by
    have : (R.map Prod.fst).map (pick R) = R := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id R]
      apply List.map_congr_left
      intro y hy
      exact pick_of_mem hR hy
    rw [← this]
    exact hperm.map _
  have hpf : ∀ τ, (pick R τ).1 = τ := pick_fst R
  have hτ0 : ∀ x ∈ τs, x ≠ 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.subset hx)
    exact hR0 y hy
  have hτR : τs = R''.map Prod.fst := by
    rw [hR'', List.map_map]
    conv_lhs => rw [← List.map_id τs]
    apply List.map_congr_left
    intro τ _
    exact (hpf τ).symm
  have hcoef : ∀ (g : F × F × F → F) (off : ℕ) (s : List F),
      (∀ j < c, s.getD j 0 = (R.map (fun y => g y * y.1 ^ j)).sum) →
      cf τs.length s τs = R''.map g := by
    intro g off s hs
    apply hcf τs (R''.map g) (by simp [hR'']) hτnd hτ0 s
    intro j hj
    rw [hτlen] at hj
    rw [hs j (by omega)]
    conv_rhs => rw [hτR]
    rw [zip_map_sum R'' Prod.fst g (fun a b => b * a ^ j)]
    exact (hR''perm.map _).sum_eq.symm
  have h0 := hcoef (fun y => y.2.1) 0 ((L.drop (2 * c)).take c) (by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD, hL _ (by omega)]
    congr 1
    apply List.map_congr_left
    intro y _
    simp [momN, show ¬ (2 * c + j < 2 * c) by omega, show 2 * c + j < 3 * c by omega])
  have h1 := hcoef (fun y => y.2.2) 0 (L.drop (3 * c)) (by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      hL _ (by omega)]
    congr 1
    apply List.map_congr_left
    intro y _
    simp [momN, show ¬ (3 * c + j < 2 * c) by omega, show ¬ (3 * c + j < 3 * c) by omega])
  refine ⟨R'', ?_, hR''perm⟩
  unfold decodeLink
  rw [hτ]
  simp only
  rw [if_pos hτlen, ← hτlen, h0, h1]
  conv_lhs => rw [hτR]
  rw [zip3_map R'']
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
def Lf {n : ℕ} (E : Finset (Finset (Fin n))) (f : ℕ × ℕ) : Finset (Finset (Fin n)) :=
  E.filter (fun e => f.1 ∈ canon e ∧ f.2 ∈ canon e)
def wN {n : ℕ} (E : Finset (Finset (Fin n))) (f : ℕ × ℕ) : ℕ := (Lf E f).card
def tagF {n : ℕ} (t : Fin n → F) (e : Finset (Fin n)) : F := ∑ v ∈ e, t v
def betaF (n : ℕ) (elt : ℕ → F) (f : ℕ × ℕ) (ℓ : ℕ) (e : Finset (Fin n)) : F :=
  ∑ w ∈ e, (elt (ptIdx n f.1 f.2 ℓ) - elt w.val)⁻¹
def tripF (n : ℕ) (elt : ℕ → F) (t : Fin n → F) (f : ℕ × ℕ) (e : Finset (Fin n)) : F × F × F :=
  (tagF t e, betaF n elt f 0 e, betaF n elt f 1 e)
def payF (n : ℕ) (elt : ℕ → F) (t : Fin n → F) (c : ℕ) (E : Finset (Finset (Fin n)))
    (f : ℕ × ℕ) : Fin (4 * c) → F :=
  fun j => ∑ e ∈ Lf E f, momN c (tripF n elt t f e) j.val
def xSt (p n : ℕ) (elt : ℕ → F) (t : Fin n → F) (c : ℕ) (E : Finset (Finset (Fin n)))
    (f : ℕ × ℕ) : ZMod p × (Fin (4 * c) → F) :=
  ((wN E f : ZMod p), payF n elt t c E f)
def xFin (p : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (f : ℕ × ℕ) : ZMod p × (Fin 0 → F) :=
  ((wN E f : ZMod p), fun _ => 0)
def recsA (p c : ℕ) (A : List (ARec F)) : List ((ℕ × ℕ) × ZMod p × (Fin (4 * c) → F)) :=
  A.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), momOf c a.2.2))
def recsF (p : ℕ) (A : List (ARec F)) (Cp : List (CRec F)) :
    List ((ℕ × ℕ) × ZMod p × (Fin 0 → F)) :=
  A.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), fun _ => 0)) ++
    Cp.map (fun c => (c.1, ((c.2.1 : ℕ) : ZMod p), fun _ => 0))
def Xs (p n : ℕ) (elt : ℕ → F) (t : Fin n → F) (c : ℕ) (E : Finset (Finset (Fin n)))
    (A : List (ARec F)) (f : ℕ × ℕ) : ZMod p × (Fin (4 * c) → F) :=
  xSt p n elt t c E f - recVec (recsA p c A) f
def XF (p : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (A : List (ARec F)) (Cp : List (CRec F))
    (f : ℕ × ℕ) : ZMod p × (Fin 0 → F) :=
  xFin p E f - recVec (recsF p A Cp) f
section Run
variable (n k : ℕ) (psd : ℕ → List F → Option (List F)) (cf : ℕ → List F → List F → List F) (elt : ℕ → F) (B : (s : ℕ) → Box F (4 * cc s))
  (BF : Box F 0) (E : Finset (Finset (Fin n)))
def idealSt (p : ℕ) (t : Fin n → F) (seeds : (s : Fin (nSt k)) → (B s).Seed) :
    Fin (nSt k) → BSt F p :=
  fun s => stOf (B s) p (seeds s) n (xSt p n elt t (cc s) E)
def idealRun (p : ℕ) (t : Fin n → F) (seeds : (s : Fin (nSt k)) → (B s).Seed) (j : ℕ) :
    Option (List (ARec F) × List (CRec F)) :=
  runPre psd cf (nSt k) B p seeds (idealSt n k elt B E p t seeds) j
def idealDec (p : ℕ) (t : Fin n → F) (seeds : (s : Fin (nSt k)) → (B s).Seed) (sF : BF.Seed) :
    Option (Iface F) :=
  cacheDec n k psd cf elt B BF p (List.ofFn t) seeds sF (idealSt n k elt B E p t seeds)
    (stOf BF p sF n (xFin p E))
def PrimeOK (p : ℕ) : Prop :=
  p.Prime ∧ k - 1 < p ∧
    ∀ f ∈ pairsF n, ∀ z, z ≤ k - 1 → ((wN E f : ℕ) : ZMod p) = (z : ZMod p) → wN E f = z
def TagOK (t : Fin n → F) : Prop :=
  (∀ e ∈ TK E (k - 1), tagF t e ≠ 0) ∧
    ∀ e ∈ TK E (k - 1), ∀ e' ∈ TK E (k - 1), tagF t e = tagF t e' → e = e'
def StageOK (r p : ℕ) (t : Fin n → F) (seeds : (s : Fin (nSt k)) → (B s).Seed) (s : Fin (nSt k)) :
    Prop :=
  ∀ A Cp, idealRun n k psd cf elt B E p t seeds s.val = some (A, Cp) → (∀ a ∈ A, a.1 ∈ pairsF n) →
    PayOK n (Xs p n elt t (cc s) E A) →
      BoxOK (B s) p (seeds s) n (hh r k s) (Xs p n elt t (cc s) E A)
def FinalOK (p : ℕ) (t : Fin n → F) (seeds : (s : Fin (nSt k)) → (B s).Seed) (sF : BF.Seed) :
    Prop :=
  ∀ A Cp, idealRun n k psd cf elt B E p t seeds (nSt k) = some (A, Cp) → (∀ a ∈ A, a.1 ∈ pairsF n) →
    (∀ c ∈ Cp, c.1 ∈ pairsF n) → BoxOK BF p sF n 1 (XF p E A Cp)
end Run
section Inv
variable {n : ℕ} (k : ℕ) (elt : ℕ → F) (t : Fin n → F) (E : Finset (Finset (Fin n)))
def Cross (S' : Finset (Fin n)) (f : ℕ × ℕ) : Prop := (f.1 ∈ canon S' ↔ f.2 ∉ canon S')
def LinkEq (f : ℕ × ℕ) (R : List (F × F × F)) : Prop :=
  (R.map Prod.fst).Nodup ∧ ∀ x, x ∈ R ↔ ∃ e ∈ Lf E f, x = tripF n elt t f e
structure InvA (j : ℕ) (A : List (ARec F)) : Prop where
  nodup : (A.map Prod.fst).Nodup
  mem : ∀ a ∈ A, a.1 ∈ pairsF n ∧ a.2.1 = wN E a.1 ∧ 1 ≤ a.2.1 ∧ a.2.1 < 2 ^ j ∧
    LinkEq elt t E a.1 a.2.2
  low : ∀ S' : Finset (Fin n), cut E S' ≤ k - 1 → ∀ f ∈ pairsF n, Cross S' f → 1 ≤ wN E f →
    f ∉ A.map Prod.fst → 2 ^ j ≤ wN E f
structure InvC (p j : ℕ) (A : List (ARec F)) (Cp : List (CRec F)) : Prop where
  nodup : (Cp.map Prod.fst).Nodup
  mem : ∀ c ∈ Cp, c.1 ∈ pairsF n ∧ c.1 ∉ A.map Prod.fst ∧ 1 ≤ c.2.1 ∧ c.2.1 < p ∧
    ((c.2.1 : ℕ) : ZMod p) = ((wN E c.1 : ℕ) : ZMod p) ∧ (c.2.1 ≤ k - 1 → 2 ^ j ≤ c.2.1) ∧
    c.2.2 = List.ofFn (payF n elt t (cc (j - 1)) E c.1)
  cover : ∀ S' : Finset (Fin n), cut E S' ≤ k - 1 → ∀ f ∈ pairsF n, Cross S' f → 1 ≤ wN E f →
    f ∉ A.map Prod.fst → f ∈ Cp.map Prod.fst
end Inv
theorem mem_canon_iff {n : ℕ} (e : Finset (Fin n)) (v : Fin n) : v.val ∈ canon e ↔ v ∈ e := by
  rw [mem_canon]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
theorem lt_of_mem_canon {n : ℕ} {e : Finset (Fin n)} {i : ℕ} (h : i ∈ canon e) : i < n :=
  (mem_canon.1 h).1
theorem canon_nodup {n : ℕ} (e : Finset (Fin n)) : (canon e).Nodup := (isRF_canon e).nodup
theorem sum_canon {M : Type*} [AddCommMonoid M] {n : ℕ} (e : Finset (Fin n)) (g : ℕ → M) :
    ((canon e).map g).sum = ∑ v ∈ e, g v.val := by
  have h1 : ((canon e).map g).sum = ∑ i ∈ (canon e).toFinset, g i :=
    (List.sum_toFinset g (canon_nodup e)).symm
  rw [h1]
  have h2 : (canon e).toFinset = e.map Fin.valEmbedding := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · intro h; exact ⟨⟨i, lt_of_mem_canon h⟩, (mem_canon_iff e ⟨i, _⟩).1 h, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (mem_canon_iff e v).2 hv
  rw [h2, Finset.sum_map]
  rfl
theorem tagL_canon {n : ℕ} (t : Fin n → F) (e : Finset (Fin n)) :
    tagL (List.ofFn t) (canon e) = tagF t e := by
  unfold tagL tagF
  rw [sum_canon]
  apply Finset.sum_congr rfl
  intro v _
  simp [List.getD_eq_getElem?_getD, v.2]
theorem tripL_canon {n : ℕ} (elt : ℕ → F) (t : Fin n → F) (f : ℕ × ℕ) (e : Finset (Fin n)) :
    tripL n elt (List.ofFn t) f (canon e) = tripF n elt t f e := by
  unfold tripL tripF betaL betaF
  rw [tagL_canon, sum_canon, sum_canon]
theorem wN_eq_codeg {n : ℕ} (E : Finset (Finset (Fin n))) (u v : Fin n) :
    wN E (u.val, v.val) = codeg E u v := by
  unfold wN Lf codeg
  congr 1
  apply Finset.filter_congr
  intro e _
  simp only [mem_canon_iff]
theorem wN_comm {n : ℕ} (E : Finset (Finset (Fin n))) (a b : ℕ) : wN E (a, b) = wN E (b, a) := by
  unfold wN Lf
  congr 1
  apply Finset.filter_congr
  intro e _
  simp only
  tauto
theorem Lf_sub_bdry {n : ℕ} {E : Finset (Finset (Fin n))} {S' : Finset (Fin n)} {f : ℕ × ℕ}
    (hf : Cross S' f) : Lf E f ⊆ bdry E S' := by
  intro e he
  unfold Lf at he
  rw [Finset.mem_filter] at he
  obtain ⟨heE, h1, h2⟩ := he
  unfold bdry
  rw [Finset.mem_filter]
  refine ⟨heE, ?_⟩
  have hn1 := lt_of_mem_canon h1
  have hn2 := lt_of_mem_canon h2
  have m1 : (⟨f.1, hn1⟩ : Fin n) ∈ e := (mem_canon_iff e ⟨f.1, hn1⟩).1 h1
  have m2 : (⟨f.2, hn2⟩ : Fin n) ∈ e := (mem_canon_iff e ⟨f.2, hn2⟩).1 h2
  have c1 := mem_canon_iff S' ⟨f.1, hn1⟩
  have c2 := mem_canon_iff S' ⟨f.2, hn2⟩
  unfold Cross at hf
  simp only at c1 c2
  by_cases hs : f.1 ∈ canon S'
  · have hs2 : f.2 ∉ canon S' := hf.1 hs
    exact ⟨⟨_, Finset.mem_inter.2 ⟨m1, c1.1 hs⟩⟩, ⟨_, Finset.mem_sdiff.2 ⟨m2, fun h => hs2 (c2.2 h)⟩⟩⟩
  · have hs2 : f.2 ∈ canon S' := by by_contra h; exact hs (hf.2 h)
    exact ⟨⟨_, Finset.mem_inter.2 ⟨m2, c2.1 hs2⟩⟩, ⟨_, Finset.mem_sdiff.2 ⟨m1, fun h => hs (c1.2 h)⟩⟩⟩
theorem wN_le_cut {n : ℕ} {E : Finset (Finset (Fin n))} {S' : Finset (Fin n)} {f : ℕ × ℕ}
    (hf : Cross S' f) : wN E f ≤ cut E S' :=
  Finset.card_le_card (Lf_sub_bdry hf)
theorem card_heavy_le {n r : ℕ} {E : Finset (Finset (Fin n))} (hE : ∀ e ∈ E, e.card ≤ r)
    (S' : Finset (Fin n)) (d : ℕ) :
    ((Finset.range n).filter
      (fun v => d ≤ ((bdry E S').filter (fun e => v ∈ canon e)).card)).card * d ≤ r * cut E S' := by
  set Y := (Finset.range n).filter (fun v => d ≤ ((bdry E S').filter (fun e => v ∈ canon e)).card)
  have h1 : Y.card * d ≤ ∑ v ∈ Y, ((bdry E S').filter (fun e => v ∈ canon e)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_le_sum
    intro v hv
    exact (Finset.mem_filter.1 hv).2
  have h2 : ∑ v ∈ Y, ((bdry E S').filter (fun e => v ∈ canon e)).card ≤
      ∑ v ∈ Finset.range n, ((bdry E S').filter (fun e => v ∈ canon e)).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ v ∈ Finset.range n, ((bdry E S').filter (fun e => v ∈ canon e)).card =
      ∑ e ∈ bdry E S', ((Finset.range n).filter (fun v => v ∈ canon e)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have h4 : ∀ e : Finset (Fin n), ((Finset.range n).filter (fun v => v ∈ canon e)).card = e.card := by
    intro e
    have : (Finset.range n).filter (fun v => v ∈ canon e) = (canon e).toFinset := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_mem_canon h, h⟩⟩
    rw [this, List.toFinset_card_of_nodup (canon_nodup e), length_canon]
  have h5 : ∑ e ∈ bdry E S', ((Finset.range n).filter (fun v => v ∈ canon e)).card ≤
      r * cut E S' := by
    simp only [h4]
    unfold cut
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    apply Finset.sum_le_sum
    intro e he
    exact hE e (Finset.mem_filter.1 he).1
  omega
theorem clog_two_ge {k : ℕ} (hk : 3 ≤ k) : 2 ≤ Nat.clog 2 k := by
  have : 2 ^ 1 < k := by omega
  have := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 this
  omega
theorem Mpow_le {k : ℕ} (hk : 3 ≤ k) : Mpow k ≤ k - 1 := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < k by omega)
  unfold Mpow
  have : Nat.clog 2 k - 1 = (Nat.clog 2 k).pred := rfl
  rw [this]; omega
theorem two_le_Mpow {k : ℕ} (hk : 3 ≤ k) : 2 ≤ Mpow k := by
  unfold Mpow
  have := clog_two_ge hk
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (Nat.clog 2 k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem pow_nSt (k : ℕ) : 2 ^ nSt k = Mpow k := by
  unfold nSt Mpow
  rw [Nat.log_pow (by norm_num)]
theorem nSt_pos {k : ℕ} (hk : 3 ≤ k) : 1 ≤ nSt k := by
  unfold nSt Mpow
  rw [Nat.log_pow (by norm_num)]
  have := clog_two_ge hk
  omega
theorem cc_eq (s : ℕ) : cc s + 1 = 2 ^ (s + 1) := by
  unfold cc
  have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [pow_succ]; omega
theorem lt_hh (r k s : ℕ) : r * (k - 1) / 2 ^ s < hh r k s := by
  unfold hh
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by norm_num) _)
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
section Step
variable {n r k p : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
theorem Lf_sub_TK {f : ℕ × ℕ} (hf : f ∈ pairsF n) (h1 : 1 ≤ wN E f) (hK : wN E f ≤ k - 1) :
    Lf E f ⊆ TK E (k - 1) := by
  intro e he
  have hpf := mem_pairsF.1 hf
  have he' := Finset.mem_filter.1 he
  unfold TK
  rw [Finset.mem_filter]
  refine ⟨he'.1, ⟨f.1, by omega⟩, (mem_canon_iff e ⟨f.1, _⟩).1 he'.2.1, ⟨f.2, hpf.2⟩,
    (mem_canon_iff e ⟨f.2, _⟩).1 he'.2.2, fun h => by simp [Fin.ext_iff] at h; omega, ?_⟩
  have := wN_eq_codeg E ⟨f.1, by omega⟩ ⟨f.2, hpf.2⟩
  simp only at this
  rw [← this]
  exact ⟨h1, hK⟩
theorem tripF_injOn (hT : TagOK n k E t) {f : ℕ × ℕ} (hf : f ∈ pairsF n) (h1 : 1 ≤ wN E f)
    (hK : wN E f ≤ k - 1) : Set.InjOn (tripF n elt t f) (Lf E f) := by
  intro e he e' he' h
  have hs := Lf_sub_TK (k := k) hf h1 hK
  exact hT.2 e (hs he) e' (hs he') (congrArg Prod.fst h)
noncomputable def linkList (n : ℕ) (elt : ℕ → F) (t : Fin n → F) (E : Finset (Finset (Fin n)))
    (f : ℕ × ℕ) : List (F × F × F) :=
  (Lf E f).toList.map (tripF n elt t f)
theorem linkList_spec (hT : TagOK n k E t) {f : ℕ × ℕ} (hf : f ∈ pairsF n) (h1 : 1 ≤ wN E f)
    (hK : wN E f ≤ k - 1) :
    LinkEq elt t E f (linkList n elt t E f) ∧ (linkList n elt t E f).length = wN E f := by
  have hinj := tripF_injOn (elt := elt) hT hf h1 hK
  refine ⟨⟨?_, ?_⟩, by simp [linkList, wN]⟩
  · unfold linkList
    rw [List.map_map]
    apply List.Nodup.map_on _ (Finset.nodup_toList _)
    intro e he e' he' h
    exact hinj (Finset.mem_toList.1 he) (Finset.mem_toList.1 he') (by
      simp only [Function.comp] at h
      exact Prod.ext h (by
        have := hT.2 e (Lf_sub_TK hf h1 hK (Finset.mem_toList.1 he)) e'
          (Lf_sub_TK hf h1 hK (Finset.mem_toList.1 he')) h
        rw [this]))
  · intro x
    simp [linkList, eq_comm]
theorem momOf_link {c : ℕ} (hT : TagOK n k E t) {f : ℕ × ℕ} (hf : f ∈ pairsF n) (h1 : 1 ≤ wN E f)
    (hK : wN E f ≤ k - 1) {R : List (F × F × F)} (hR : LinkEq elt t E f R) :
    momOf c R = payF n elt t c E f := by
  funext j
  unfold momOf payF
  have hnd : R.Nodup := List.Nodup.of_map _ hR.1
  rw [← List.sum_toFinset _ hnd]
  have hR' : R.toFinset = (Lf E f).image (tripF n elt t f) := by
    ext x; simp only [List.mem_toFinset, Finset.mem_image, hR.2 x]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  rw [hR', Finset.sum_image (tripF_injOn hT hf h1 hK)]
theorem Xs_eq {j c : ℕ} (hk : 3 ≤ k) (hT : TagOK n k E t) (hj : 2 ^ j ≤ Mpow k) {A : List (ARec F)}
    (hA : InvA k elt t E j A) (f : ℕ × ℕ) :
    Xs p n elt t c E A f = if f ∈ A.map Prod.fst then 0 else xSt p n elt t c E f := by
  unfold Xs
  have hnd : ((recsA p c A).map Prod.fst).Nodup := by
    unfold recsA; rw [List.map_map]; exact hA.nodup
  split_ifs with h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    have hrec : (a.1, ((a.2.1 : ℕ) : ZMod p), momOf c a.2.2) ∈ recsA p c A :=
      List.mem_map.2 ⟨a, ha, rfl⟩
    rw [recVec_of_mem hnd hrec]
    obtain ⟨hp, hw, h1, hlt, hl⟩ := hA.mem a ha
    have hK : wN E a.1 ≤ k - 1 := by have := Mpow_le hk; omega
    rw [momOf_link hT hp (hw ▸ h1) hK hl]
    unfold xSt
    rw [hw, sub_self]
  · rw [recVec_of_not_mem (by unfold recsA; rw [List.map_map]; exact h), sub_zero]
theorem filterMap_keys_sublist {α β : Type*} (l : List ((ℕ × ℕ) × α)) (g : (ℕ × ℕ) × α → Option ((ℕ × ℕ) × β))
    (hg : ∀ e ∈ l, ∀ y, g e = some y → y.1 = e.1) :
    ((l.filterMap g).map Prod.fst).Sublist (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    have ih' := ih (fun e' he' => hg e' (List.mem_cons_of_mem _ he'))
    rw [List.filterMap_cons]
    cases hge : g e with
    | none => exact ih'.cons _
    | some y =>
      simp only [List.map_cons]
      rw [hg e (List.mem_cons_self ..) y hge]
      exact ih'.cons_cons _
end Step
theorem stage_step {n r k p : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
    {psd : ℕ → List F → Option (List F)} {cf : ℕ → List F → List F → List F}
    (hpsd : RootSpec psd) (hcf : CoefSpec cf) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card ≤ r)
    (hP : PrimeOK n k E p) (hT : TagOK n k E t) {j : ℕ} (hj : 2 ^ (j + 1) ≤ Mpow k)
    {A : List (ARec F)} (hA : InvA k elt t E j A) (Bx : Box F (4 * cc j)) (seed : Bx.Seed)
    (hOK : BoxOK Bx p seed n (hh r k j) (Xs p n elt t (cc j) E A)) :
    ∃ newA Cp, stageDec psd cf (cc j) Bx p seed (stOf Bx p seed n (xSt p n elt t (cc j) E)) A =
        some (newA, Cp) ∧ InvA k elt t E (j + 1) (A ++ newA) ∧
        InvC k elt t E p (j + 1) (A ++ newA) Cp := by
  obtain ⟨hprime, hKp, hres⟩ := hP
  haveI : NeZero p := ⟨hprime.ne_zero⟩
  have hMK := Mpow_le hk
  have hj' : 2 ^ j ≤ Mpow k := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hj
  have hccK : cc j ≤ k - 1 := by have := cc_eq j; omega
  obtain ⟨C, hdec, hC⟩ := hOK
  have hXs := Xs_eq (p := p) (c := cc j) hk hT hj' hA
  have hent : ∀ e ∈ C, e.1 ∈ pairsF n ∧ e.1 ∉ A.map Prod.fst ∧ 1 ≤ wN E e.1 ∧
      e.2.1 = ((wN E e.1 : ℕ) : ZMod p) ∧ e.2.2 = payF n elt t (cc j) E e.1 := by
    intro e he
    obtain ⟨hp, hx, hv⟩ := hC.mem e he
    have hnot : e.1 ∉ A.map Prod.fst := by
      intro h; rw [hXs, if_pos h] at hx; exact hx rfl
    rw [hXs, if_neg hnot] at hx hv
    refine ⟨hp, hnot, ?_, by rw [hv]; rfl, by rw [hv]; rfl⟩
    by_contra h0
    apply hx
    simp only [xSt]
    rw [show wN E e.1 = 0 by omega, Nat.cast_zero]
  have hval : ∀ e ∈ C, 1 ≤ e.2.1.val → e.2.1.val ≤ cc j → wN E e.1 = e.2.1.val := by
    intro e he h1 h2
    obtain ⟨hp, -, -, hs, -⟩ := hent e he
    exact hres e.1 hp _ (by omega) (by rw [← hs, ZMod.natCast_zmod_val])
  have hval' : ∀ e ∈ C, wN E e.1 ≤ k - 1 → e.2.1.val = wN E e.1 := by
    intro e he hw
    obtain ⟨-, -, -, hs, -⟩ := hent e he
    rw [hs, ZMod.val_natCast_of_lt (by omega)]
  have hdl : ∀ e ∈ C, 1 ≤ e.2.1.val → e.2.1.val ≤ cc j → ∃ R',
      decodeLink psd cf e.2.1.val (cc j) (List.ofFn e.2.2) = some R' ∧ LinkEq elt t E e.1 R' := by
    intro e he h1 h2
    obtain ⟨hp, -, hw1, -, hpay⟩ := hent e he
    have hw := hval e he h1 h2
    have hwK : wN E e.1 ≤ k - 1 := by omega
    obtain ⟨hl, hlen⟩ := linkList_spec (elt := elt) hT hp hw1 hwK
    obtain ⟨R', hR', hperm⟩ := decodeLink_spec (c := cc j) hpsd hcf (linkList n elt t E e.1) hl.1
      (by
        intro y hy
        obtain ⟨e', he', rfl⟩ := (hl.2 y).1 hy
        exact hT.1 e' (Lf_sub_TK hp hw1 hwK he'))
      (by rw [hlen, hw]; exact h2)
      (List.ofFn e.2.2) (by
        intro i hi
        rw [hpay, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [List.ofFnNthVal, hi, dite_true, Option.getD_some]
        unfold payF linkList
        rw [List.map_map, Finset.sum_map_toList]
        rfl)
    rw [hlen, hw] at hR'
    refine ⟨R', hR', (hperm.map Prod.fst).nodup_iff.2 hl.1, fun x => ?_⟩
    rw [hperm.mem_iff]; exact hl.2 x
  set gA : (ℕ × ℕ) × ZMod p × (Fin (4 * cc j) → F) → Option (ARec F) := fun e =>
    if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ cc j then
      (decodeLink psd cf e.2.1.val (cc j) (List.ofFn e.2.2)).map (fun R => (e.1, e.2.1.val, R))
    else none with hgA
  set gC : (ℕ × ℕ) × ZMod p × (Fin (4 * cc j) → F) → Option (CRec F) := fun e =>
    if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ cc j then none else some (e.1, e.2.1.val, List.ofFn e.2.2)
    with hgC
  have hrec : ∀ a ∈ A, a.1 ∈ pairsF n := fun a ha => (hA.mem a ha).1
  have hst : stageDec psd cf (cc j) Bx p seed (stOf Bx p seed n (xSt p n elt t (cc j) E)) A =
      some (C.filterMap gA, C.filterMap gC) := by
    unfold stageDec
    have := eraseSt_stOf Bx p seed n (xSt p n elt t (cc j) E) (recsA p (cc j) A)
      (by intro c hc; unfold recsA at hc; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc; exact hrec a ha)
    simp only [recsA] at this
    simp only
    rw [this]
    have h2 : (fun f => xSt p n elt t (cc j) E f -
        recVec (List.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), momOf (cc j) a.2.2)) A) f) =
        Xs p n elt t (cc j) E A := rfl
    rw [h2, hdec]
    rfl
  have hkA : ((C.filterMap gA).map Prod.fst).Sublist (C.map Prod.fst) :=
    filterMap_keys_sublist C gA (by
      intro e _ y hy
      simp only [hgA] at hy
      split_ifs at hy
      · obtain ⟨R, -, rfl⟩ := Option.map_eq_some_iff.1 hy; rfl)
  have hkC : ((C.filterMap gC).map Prod.fst).Sublist (C.map Prod.fst) :=
    filterMap_keys_sublist C gC (by
      intro e _ y hy
      simp only [hgC] at hy
      split_ifs at hy
      · cases hy; rfl)
  have memA : ∀ a ∈ C.filterMap gA, ∃ e ∈ C, a.1 = e.1 ∧ 1 ≤ e.2.1.val ∧ e.2.1.val ≤ cc j ∧
      a.2.1 = e.2.1.val ∧ LinkEq elt t E e.1 a.2.2 := by
    intro a ha
    obtain ⟨e, he, hge⟩ := List.mem_filterMap.1 ha
    simp only [hgA] at hge
    split_ifs at hge with hr
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hge
    obtain ⟨R', hR', hl⟩ := hdl e he hr.1 hr.2
    rw [hR] at hR'; cases hR'
    exact ⟨e, he, rfl, hr.1, hr.2, rfl, hl⟩
  have inA : ∀ e ∈ C, 1 ≤ e.2.1.val → e.2.1.val ≤ cc j → e.1 ∈ (C.filterMap gA).map Prod.fst := by
    intro e he h1 h2
    obtain ⟨R', hR', -⟩ := hdl e he h1 h2
    refine List.mem_map.2 ⟨(e.1, e.2.1.val, R'), List.mem_filterMap.2 ⟨e, he, ?_⟩, rfl⟩
    simp only [hgA, if_pos (And.intro h1 h2), hR', Option.map_some]
  have hCnd := hC.nodup
  have hcross : ∀ S' : Finset (Fin n), cut E S' ≤ k - 1 → ∀ f ∈ pairsF n, Cross S' f →
      1 ≤ wN E f → f ∉ A.map Prod.fst → f ∈ C.map Prod.fst := by
    intro S' hS' f hf hcr h1 hfA
    set Y := (Finset.range n).filter
      (fun v => 2 ^ j ≤ ((bdry E S').filter (fun e => v ∈ canon e)).card) with hY
    have hYc : Y.card < hh r k j := by
      have h1 := card_heavy_le hE S' (2 ^ j)
      have h2 : Y.card ≤ r * (k - 1) / 2 ^ j := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        exact le_trans h1 (Nat.mul_le_mul_left _ hS')
      exact lt_of_le_of_lt h2 (lt_hh r k j)
    refine cert_cross hC (fun v => v ∈ canon S') Y ?_ hYc f hf (by
      rw [hXs, if_neg hfA]; simp only [xSt]
      intro h0
      have := hres f hf 0 (by omega) (by rw [h0]; simp)
      omega) hcr
    intro g hg hgx hgcr
    have hgA : g ∉ A.map Prod.fst := by intro h; rw [hXs, if_pos h] at hgx; exact hgx rfl
    have hg1 : 1 ≤ wN E g := by
      by_contra h0; apply hgx; rw [hXs, if_neg hgA]; simp only [xSt]
      rw [show wN E g = 0 by omega, Nat.cast_zero]
    have hgw := hA.low S' hS' g hg hgcr hg1 hgA
    have hpg := mem_pairsF.1 hg
    have hsub : ∀ v, v = g.1 ∨ v = g.2 → Lf E g ⊆ (bdry E S').filter (fun e => v ∈ canon e) := by
      intro v hv e he
      rw [Finset.mem_filter]
      refine ⟨Lf_sub_bdry hgcr he, ?_⟩
      have := (Finset.mem_filter.1 he).2
      rcases hv with rfl | rfl
      · exact this.1
      · exact this.2
    constructor
    · rw [hY, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans hgw (Finset.card_le_card (hsub g.1 (Or.inl rfl)))⟩
    · rw [hY, Finset.mem_filter, Finset.mem_range]
      exact ⟨hpg.2, le_trans hgw (Finset.card_le_card (hsub g.2 (Or.inr rfl)))⟩
  refine ⟨C.filterMap gA, C.filterMap gC, hst, ?_, ?_⟩
  ·
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hA.nodup, (hkA.nodup hCnd), ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hkA.subset hy)
      exact (hent e he).2.1 hx
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hA.mem a ha
        exact ⟨h1, h2, h3, lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) (by omega)), h5⟩
      · obtain ⟨e, he, hk1, hr1, hr2, hk2, hl⟩ := memA a ha
        rw [hk1, hk2]
        refine ⟨(hent e he).1, (hval e he hr1 hr2).symm, hr1, ?_, hl⟩
        have := cc_eq j; omega
    · intro S' hS' f hf hcr h1 hfA
      rw [List.map_append, List.mem_append, not_or] at hfA
      have hfC := hcross S' hS' f hf hcr h1 hfA.1
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hfC
      by_contra hlt
      push Not at hlt
      have hw : wN E e.1 ≤ cc j := by have := cc_eq j; omega
      have := hval' e he (by omega)
      exact hfA.2 (inA e he (by omega) (by omega))
  ·
    refine ⟨hkC.nodup hCnd, ?_, ?_⟩
    · intro c hc
      obtain ⟨e, he, hge⟩ := List.mem_filterMap.1 hc
      simp only [hgC] at hge
      split_ifs at hge with hr
      cases hge
      obtain ⟨hp, hnA, hw1, hs, hpay⟩ := hent e he
      have hne : e.2.1 ≠ 0 := by
        rw [hs]; intro h0
        have := hres e.1 hp 0 (by omega) (by rw [h0]; simp)
        omega
      have hv1 : 1 ≤ e.2.1.val := by
        rw [Nat.one_le_iff_ne_zero]; intro h; exact hne ((ZMod.val_eq_zero _).1 h)
      refine ⟨hp, ?_, hv1, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, hs], ?_, ?_⟩
      · rw [List.map_append, List.mem_append, not_or]
        refine ⟨hnA, fun h => ?_⟩
        obtain ⟨a, ha, hak⟩ := List.mem_map.1 h
        obtain ⟨e', he', hk1, hr1, hr2, -, -⟩ := memA a ha
        have : e' = e := List.inj_on_of_nodup_map hCnd he' he (by rw [← hk1, hak])
        subst this
        exact hr ⟨hr1, hr2⟩
      · intro _
        show 2 ^ (j + 1) ≤ e.2.1.val
        have := cc_eq j
        have : ¬ e.2.1.val ≤ cc j := fun h => hr ⟨hv1, h⟩
        omega
      · show List.ofFn e.2.2 = List.ofFn (payF n elt t (cc (j + 1 - 1)) E e.1)
        rw [Nat.add_sub_cancel, hpay]
    · intro S' hS' f hf hcr h1 hfA
      rw [List.map_append, List.mem_append, not_or] at hfA
      have hfC := hcross S' hS' f hf hcr h1 hfA.1
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hfC
      by_cases hr : 1 ≤ e.2.1.val ∧ e.2.1.val ≤ cc j
      · exact absurd (inA e he hr.1 hr.2) hfA.2
      · refine List.mem_map.2 ⟨(e.1, e.2.1.val, List.ofFn e.2.2), List.mem_filterMap.2 ⟨e, he, ?_⟩, rfl⟩
        simp only [hgC, if_neg hr]
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
theorem payOK_Xs {n k p j c : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
    (hk : 3 ≤ k) (hP : PrimeOK n k E p) (hT : TagOK n k E t) (hj : 2 ^ j ≤ Mpow k)
    {A : List (ARec F)} (hA : InvA k elt t E j A) : PayOK n (Xs p n elt t c E A) := by
  intro f hf h0
  rw [Xs_eq hk hT hj hA] at h0 ⊢
  split_ifs at h0 ⊢ with h
  · rfl
  · simp only [xSt] at h0 ⊢
    have hw := hP.2.2 f hf 0 (by omega) (by rw [h0]; simp)
    have hL : Lf E f = ∅ := Finset.card_eq_zero.1 hw
    funext i
    simp [payF, hL]
theorem run_inv {n r k p : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
    {psd : ℕ → List F → Option (List F)} {cf : ℕ → List F → List F → List F}
    (hpsd : RootSpec psd) (hcf : CoefSpec cf) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card ≤ r)
    (hP : PrimeOK n k E p) (hT : TagOK n k E t) {B : (s : ℕ) → Box F (4 * cc s)}
    {seeds : (s : Fin (nSt k)) → (B s).Seed}
    (hS : ∀ s, StageOK n k psd cf elt B E r p t seeds s) :
    ∀ j, j ≤ nSt k → ∃ A Cp, idealRun n k psd cf elt B E p t seeds j = some (A, Cp) ∧
      InvA k elt t E j A ∧ (1 ≤ j → InvC k elt t E p j A Cp) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨[], [], rfl, ⟨by simp, by simp, ?_⟩, by omega⟩
    intro S' _ f _ _ h1 _
    simpa using h1
  | succ j ih =>
    intro hjS
    have h : j < nSt k := by omega
    obtain ⟨A, Cp, hrun, hA, -⟩ := ih (by omega)
    have hjM : 2 ^ (j + 1) ≤ Mpow k := by
      rw [← pow_nSt k]; exact Nat.pow_le_pow_right (by norm_num) hjS
    have hjM' : 2 ^ j ≤ Mpow k := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hjM
    have hOK := hS ⟨j, h⟩ A Cp hrun (fun a ha => (hA.mem a ha).1) (payOK_Xs hk hP hT hjM' hA)
    obtain ⟨newA, Cp', hst, hA', hC'⟩ := stage_step hpsd hcf hk hE hP hT hjM hA (B j) (seeds ⟨j, h⟩) hOK
    refine ⟨A ++ newA, Cp', ?_, hA', fun _ => hC'⟩
    unfold idealRun at hrun ⊢
    rw [runPre, dif_pos h, hrun]
    simp only [Option.bind_some]
    have : idealSt n k elt B E p t seeds ⟨j, h⟩ =
        stOf (B j) p (seeds ⟨j, h⟩) n (xSt p n elt t (cc j) E) := rfl
    rw [this, hst]
    rfl
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
theorem edgeAdj_symm (es : List (ℕ × ℕ)) (u v : ℕ) : edgeAdj es u v = edgeAdj es v u := by
  unfold edgeAdj
  rw [bne_comm]
  simp only [Bool.or_comm]
theorem ne_of_edgeAdj {es : List (ℕ × ℕ)} {u v : ℕ} (h : edgeAdj es u v = true) : u ≠ v := by
  unfold edgeAdj at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1
def eGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b : Fin n => edgeAdj es a.val b.val = true)
theorem eGraph_adj {n : ℕ} {es : List (ℕ × ℕ)} {a b : Fin n} :
    (eGraph n es).Adj a b ↔ edgeAdj es a.val b.val = true := by
  unfold eGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [edgeAdj_symm]; exact h
  · intro h
    exact ⟨fun e => ne_of_edgeAdj h (by rw [e]), Or.inl h⟩
theorem eGraph_adj_iff {n : ℕ} {es : List (ℕ × ℕ)} {a b : Fin n} :
    (eGraph n es).Adj a b ↔ a ≠ b ∧ ∃ f ∈ es, (f = (a.val, b.val) ∨ f = (b.val, a.val)) := by
  rw [eGraph_adj]
  unfold edgeAdj
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h, f, hf, h1 | h1⟩
    · exact ⟨fun e => h (by rw [e]), f, hf, Or.inl (Prod.ext h1.1 h1.2)⟩
    · exact ⟨fun e => h (by rw [e]), f, hf, Or.inr (Prod.ext h1.1 h1.2)⟩
  · rintro ⟨h, f, hf, rfl | rfl⟩
    · exact ⟨fun e => h (Fin.ext e), _, hf, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨fun e => h (Fin.ext e), _, hf, Or.inr ⟨rfl, rfl⟩⟩
theorem reachL_eq {n : ℕ} (es : List (ℕ × ℕ)) (z : Fin n) :
    reachL n (edgeAdj es) (fun _ => false) z = canon (rc (eGraph n es) ∅ z) := by
  have h := toFS_reachL (G := eGraph n es) (X := ∅) (adj := edgeAdj es) (avoid := fun _ => false)
    (fun u v => eGraph_adj.symm) (fun v => by simp) z
  rw [← h, canon_toFS (isRF_reachL _ _ _ _)]
theorem rc_empty_iff {n : ℕ} {G : SimpleGraph (Fin n)} {z v : Fin n} :
    v ∈ rc G ∅ z ↔ Relation.ReflTransGen G.Adj z v := by
  rw [mem_rc]
  constructor
  · intro h; exact Relation.ReflTransGen.mono (fun a b (h : _ ∧ _) => h.1) _ _ h
  · intro h
    exact Relation.ReflTransGen.mono (fun a b (h : G.Adj a b) => (⟨h, by simp, by simp⟩ :
      G.Adj a b ∧ a ∉ (∅ : Finset (Fin n)) ∧ b ∉ (∅ : Finset (Fin n)))) _ _ h
theorem lab_labelsOf {n : ℕ} (es : List (ℕ × ℕ)) (v : Fin n) :
    lab (labelsOf n es) v = (canon (rc (eGraph n es) ∅ v)).headD v := by
  unfold lab labelsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2]
  simp only [Option.map_some, Option.getD_some]
  rw [reachL_eq]
theorem length_labelsOf (n : ℕ) (es : List (ℕ × ℕ)) : (labelsOf n es).length = n := by
  simp [labelsOf]
theorem headD_canon_mem {n : ℕ} {G : SimpleGraph (Fin n)} (z : Fin n) :
    ∃ w : Fin n, (canon (rc G ∅ z)).headD z.val = w.val ∧ w ∈ rc G ∅ z := by
  have hz : z.val ∈ canon (rc G ∅ z) := (mem_canon_iff _ z).2 self_mem_rc
  cases h : canon (rc G ∅ z) with
  | nil => rw [h] at hz; simp at hz
  | cons a l =>
    have ha : a ∈ canon (rc G ∅ z) := by rw [h]; exact List.mem_cons_self ..
    have han := lt_of_mem_canon ha
    exact ⟨⟨a, han⟩, rfl, (mem_canon_iff _ ⟨a, han⟩).1 ha⟩
theorem wf_labelsOf (n : ℕ) (es : List (ℕ × ℕ)) : WFPart n (labelsOf n es) := by
  refine ⟨length_labelsOf n es, fun v hv => ?_⟩
  rw [show v = (⟨v, hv⟩ : Fin n).val from rfl, lab_labelsOf]
  obtain ⟨w, hw, -⟩ := headD_canon_mem (G := eGraph n es) ⟨v, hv⟩
  rw [hw]; exact w.2
theorem lab_labelsOf_eq_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    lab (labelsOf n es) u = lab (labelsOf n es) v ↔ Relation.ReflTransGen (eGraph n es).Adj u v := by
  rw [lab_labelsOf, lab_labelsOf]
  have hsymm : ∀ a b, Relation.ReflTransGen (eGraph n es).Adj a b →
      Relation.ReflTransGen (eGraph n es).Adj b a :=
    fun a b h => by
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
  constructor
  · intro h
    obtain ⟨w, hw, hwu⟩ := headD_canon_mem (G := eGraph n es) u
    obtain ⟨w', hw', hwv⟩ := headD_canon_mem (G := eGraph n es) v
    have : w = w' := Fin.ext (by rw [← hw, ← hw', h])
    subst this
    exact (rc_empty_iff.1 hwu).trans (hsymm _ _ (rc_empty_iff.1 hwv))
  · intro h
    have : rc (eGraph n es) ∅ u = rc (eGraph n es) ∅ v := by
      ext w
      rw [rc_empty_iff, rc_empty_iff]
      exact ⟨fun h' => (hsymm _ _ h).trans h', fun h' => h.trans h'⟩
    rw [this]
    have hne : canon (rc (eGraph n es) ∅ v) ≠ [] := by
      intro h0
      have hz : v.val ∈ canon (rc (eGraph n es) ∅ v) := (mem_canon_iff _ v).2 self_mem_rc
      rw [h0] at hz; simp at hz
    cases h0 : canon (rc (eGraph n es) ∅ v) with
    | nil => exact absurd h0 hne
    | cons a l => rfl
theorem find_key {α : Type*} {l : List ((ℕ × ℕ) × α)} (hnd : (l.map Prod.fst).Nodup)
    {a : (ℕ × ℕ) × α} (ha : a ∈ l) : l.find? (fun b => b.1 == a.1) = some a := by
  induction l with
  | nil => simp at ha
  | cons b rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    by_cases hb : b.1 = a.1
    · have : b = a := by
        rcases List.mem_cons.1 ha with h | h
        · exact h.symm
        · exact absurd (hb ▸ List.mem_map_of_mem h) hnd.1
      subst this; simp
    · have hb' : (b.1 == a.1) = false := by simpa using hb
      rw [hb']
      rcases List.mem_cons.1 ha with h | h
      · exact absurd (by rw [h]) hb
      · exact ih hnd.2 h
theorem find_none {α : Type*} {l : List ((ℕ × ℕ) × α)} {f : ℕ × ℕ} (h : f ∉ l.map Prod.fst) :
    l.find? (fun b => b.1 == f) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [beq_iff_eq]
  intro he; exact h (he ▸ List.mem_map_of_mem hx)
theorem toFam_sub {n k : ℕ} {E : Finset (Finset (Fin n))} {D : List (List ℕ)}
    (hD : Genuine n k E D) : toFam n D ⊆ E := by
  intro e he
  unfold toFam at he
  rw [List.mem_toFinset, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  exact (hD.1 d hd).1
theorem codeg_sdiff {n : ℕ} {E T : Finset (Finset (Fin n))} (hT : T ⊆ E) (u v : Fin n) :
    codeg (E \ T) u v = codeg E u v - codeg T u v := by
  unfold codeg
  have : (E \ T).filter (fun e => u ∈ e ∧ v ∈ e) =
      E.filter (fun e => u ∈ e ∧ v ∈ e) \ T.filter (fun e => u ∈ e ∧ v ∈ e) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [this, Finset.card_sdiff_of_subset (Finset.monotone_filter_left _ hT)]
theorem dPair_length {n k : ℕ} {E : Finset (Finset (Fin n))} {D : List (List ℕ)}
    (hD : Genuine n k E D) (u v : Fin n) :
    (dPair D u.val v.val).length = codeg (toFam n D) u v := by
  have hinj : ∀ d ∈ D, ∀ d' ∈ D, toFS n d = toFS n d' → d = d' := by
    intro d hd d' hd' h
    rw [(hD.1 d hd).2, (hD.1 d' hd').2, h]
  have hnd : ((dPair D u.val v.val).map (toFS n)).Nodup := by
    apply List.Nodup.map_on
    · intro d hd d' hd' h
      exact hinj d (List.mem_of_mem_filter hd) d' (List.mem_of_mem_filter hd') h
    · exact hD.2.1.filter _
  unfold codeg
  have : (toFam n D).filter (fun e => u ∈ e ∧ v ∈ e) = ((dPair D u.val v.val).map (toFS n)).toFinset := by
    ext e
    simp only [Finset.mem_filter, toFam, List.mem_toFinset, List.mem_map, dPair, List.mem_filter,
      Bool.and_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hu, hv⟩
      exact ⟨d, ⟨hd, mem_toFS.1 hu, mem_toFS.1 hv⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hu, hv⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, mem_toFS.2 hu, mem_toFS.2 hv⟩
  rw [this, List.toFinset_card_of_nodup hnd, List.length_map]
theorem npair_mem {n : ℕ} {u v : Fin n} (h : u ≠ v) : npair u.val v.val ∈ pairsF n := by
  rw [mem_pairsF]
  unfold npair
  have : u.val ≠ v.val := fun e => h (Fin.ext e)
  constructor
  · simp only; omega
  · simp only; have := u.2; have := v.2; omega
theorem wN_npair {n : ℕ} (E : Finset (Finset (Fin n))) (u v : Fin n) :
    wN E (npair u.val v.val) = codeg E u v := by
  unfold npair
  rcases le_total u.val v.val with h | h
  · rw [min_eq_left h, max_eq_right h, wN_eq_codeg]
  · rw [min_eq_right h, max_eq_left h, wN_comm, wN_eq_codeg]
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
def finEdges {p : ℕ} (k : ℕ) (CF : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F))) (Cp : List (CRec F)) :
    List (ℕ × ℕ) :=
  CF.map Prod.fst ++ (Cp.filter (fun c => decide (k - 1 < c.2.1))).map Prod.fst
section G1
variable {n r k p : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
  {A : List (ARec F)} {Cp : List (CRec F)}
theorem recsF_keys (A : List (ARec F)) (Cp : List (CRec F)) :
    (recsF p A Cp).map Prod.fst = A.map Prod.fst ++ Cp.map Prod.fst := by
  simp [recsF, List.map_map, Function.comp_def]
theorem recsF_nodup (hA : InvA k elt t E (nSt k) A) (hC : InvC k elt t E p (nSt k) A Cp) :
    ((recsF p A Cp).map Prod.fst).Nodup := by
  rw [recsF_keys, List.nodup_append]
  refine ⟨hA.nodup, hC.nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  exact (hC.mem c hc).2.1 hx
theorem XF_fst (hA : InvA k elt t E (nSt k) A) (hC : InvC k elt t E p (nSt k) A Cp)
    (f : ℕ × ℕ) :
    (XF p E A Cp f).1 = if f ∈ A.map Prod.fst ∨ f ∈ Cp.map Prod.fst then 0
      else ((wN E f : ℕ) : ZMod p) := by
  unfold XF
  have hnd := recsF_nodup hA hC
  split_ifs with h
  · rcases h with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      have hm : (a.1, ((a.2.1 : ℕ) : ZMod p), (fun _ => 0 : Fin 0 → F)) ∈ recsF p A Cp :=
        List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)
      rw [Prod.fst_sub, recVec_of_mem hnd hm]
      simp only [xFin]
      rw [(hA.mem a ha).2.1, sub_self]
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      have hm : (c.1, ((c.2.1 : ℕ) : ZMod p), (fun _ => 0 : Fin 0 → F)) ∈ recsF p A Cp :=
        List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      rw [Prod.fst_sub, recVec_of_mem hnd hm]
      simp only [xFin]
      rw [(hC.mem c hc).2.2.2.2.1, sub_self]
  · rw [not_or] at h
    rw [Prod.fst_sub, recVec_of_not_mem (by rw [recsF_keys, List.mem_append]; tauto)]
    simp [xFin]
theorem res_eq (hP : PrimeOK n k E p) (hC : InvC k elt t E p (nSt k) A Cp) {c : CRec F}
    (hc : c ∈ Cp) (h : c.2.1 ≤ k - 1 ∨ wN E c.1 ≤ k - 1) : c.2.1 = wN E c.1 := by
  obtain ⟨hp, -, -, hlt, heq, -⟩ := hC.mem c hc
  rcases h with h | h
  · exact (hP.2.2 c.1 hp c.2.1 h heq.symm).symm
  · have := hP.2.1
    rw [ZMod.natCast_eq_natCast_iff'] at heq
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at heq
theorem one_le_wN_C (hP : PrimeOK n k E p) (hC : InvC k elt t E p (nSt k) A Cp) {c : CRec F}
    (hc : c ∈ Cp) : 1 ≤ wN E c.1 := by
  obtain ⟨hp, -, h1, hlt, heq, -⟩ := hC.mem c hc
  by_contra h0
  rw [show wN E c.1 = 0 by omega, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at heq
  exact absurd (Nat.le_of_dvd (by omega) heq) (by omega)
theorem finEdges_mem {CF : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F))}
    (hC : InvC k elt t E p (nSt k) A Cp) (hCF : CertOK n 1 (XF p E A Cp) CF) :
    ∀ g ∈ finEdges k CF Cp, g ∈ pairsF n := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact (hCF.mem c hc).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact (hC.mem c (List.mem_of_mem_filter hc)).1
theorem finEdges_noCross {CF : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F))} (hP : PrimeOK n k E p)
    (hA : InvA k elt t E (nSt k) A) (hC : InvC k elt t E p (nSt k) A Cp)
    (hCF : CertOK n 1 (XF p E A Cp) CF) (S' : Finset (Fin n)) (hS : cut E S' ≤ k - 1) :
    ∀ g ∈ finEdges k CF Cp, ¬ Cross S' g := by
  intro g hg hcr
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    obtain ⟨hp, hx, -⟩ := hCF.mem c hc
    rw [XF_fst hA hC] at hx
    split_ifs at hx with hk'
    · exact hx rfl
    rw [not_or] at hk'
    have h1 : 1 ≤ wN E c.1 := by
      by_contra h0; apply hx; rw [show wN E c.1 = 0 by omega]; simp
    exact hk'.2 (hC.cover S' hS c.1 hp hcr h1 hk'.1)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    have hcC := List.mem_of_mem_filter hc
    have hK : k - 1 < c.2.1 := by simpa using (List.mem_filter.1 hc).2
    have hw : wN E c.1 ≤ k - 1 := le_trans (wN_le_cut hcr) hS
    have := res_eq hP hC hcC (Or.inr hw)
    omega
theorem safe_labels {CF : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F))} (hP : PrimeOK n k E p)
    (hA : InvA k elt t E (nSt k) A) (hC : InvC k elt t E p (nSt k) A Cp)
    (hCF : CertOK n 1 (XF p E A Cp) CF) (S' : Finset (Fin n)) (hS : cut E S' ≤ k - 1)
    (u v : Fin n) (h : Relation.ReflTransGen (eGraph n (finEdges k CF Cp)).Adj u v) :
    (u ∈ S' ↔ v ∈ S') := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih =>
    rename_i b c _
    rw [ih]
    obtain ⟨-, g, hg, hgbc⟩ := eGraph_adj_iff.1 hbc
    have hnc := finEdges_noCross hP hA hC hCF S' hS g hg
    unfold Cross at hnc
    rw [← mem_canon_iff S' b, ← mem_canon_iff S' c]
    rcases hgbc with rfl | rfl <;> simp only at hnc <;> tauto
theorem connAv_reach {CF : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F))}
    (hCF : ∀ c ∈ CF, c.1 ∈ pairsF n) (es : List (ℕ × ℕ)) (hes : ∀ g ∈ CF.map Prod.fst, g ∈ es)
    {a b : ℕ} (ha : a < n) (h : ConnAv (CF.map Prod.fst) ∅ a b) :
    ∃ hb : b < n, Relation.ReflTransGen (eGraph n es).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact ⟨ha, .refl⟩
  | tail _ hbc ih =>
    rename_i b c _
    obtain ⟨hb, hr⟩ := ih
    obtain ⟨-, -, hbc'⟩ := hbc
    have key : ∀ g ∈ CF.map Prod.fst, g.1 < g.2 ∧ g.2 < n := by
      intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg; exact mem_pairsF.1 (hCF x hx)
    have hc : c < n := by
      rcases hbc' with h | h
      · have := key _ h; simp only at this; omega
      · have := key _ h; simp only at this; omega
    refine ⟨hc, hr.tail (eGraph_adj_iff.2 ⟨?_, ?_⟩)⟩
    · intro he
      have : b = c := by simpa using congrArg Fin.val he
      subst this
      rcases hbc' with h | h <;> (have := key _ h; simp only at this; omega)
    · rcases hbc' with h | h
      · exact ⟨_, hes _ h, Or.inl rfl⟩
      · exact ⟨_, hes _ h, Or.inr rfl⟩
theorem lab_ne_iff_toPF {n : ℕ} {P : List ℕ} (hP : WFPart n P) (u v : Fin n) :
    toPF n P u ≠ toPF n P v ↔ lab P u ≠ lab P v := by
  unfold toPF
  rw [dif_pos (hP.2 u u.2), dif_pos (hP.2 v v.2)]
  simp [Fin.ext_iff]
theorem cross_rec {CF : List ((ℕ × ℕ) × ZMod p × (Fin 0 → F))} (hP : PrimeOK n k E p)
    (hA : InvA k elt t E (nSt k) A) (hC : InvC k elt t E p (nSt k) A Cp)
    (hCF : CertOK n 1 (XF p E A Cp) CF) (u v : Fin n)
    (huv : lab (labelsOf n (finEdges k CF Cp)) u ≠ lab (labelsOf n (finEdges k CF Cp)) v)
    (h1 : 1 ≤ codeg E u v) :
    npair u.val v.val ∈ A.map Prod.fst ∨
      ∃ c ∈ Cp, c.1 = npair u.val v.val ∧ c.2.1 ≤ k - 1 := by
  have hne : u ≠ v := by rintro rfl; exact huv rfl
  set f := npair u.val v.val with hf
  have hfp : f ∈ pairsF n := npair_mem hne
  have hw : wN E f = codeg E u v := wN_npair E u v
  set es := finEdges k CF Cp
  have hsymm : ∀ a b, Relation.ReflTransGen (eGraph n es).Adj a b →
      Relation.ReflTransGen (eGraph n es).Adj b a :=
    fun a b h => by
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
  have hcontra : ∀ (h1 : f.1 < n) (h2 : f.2 < n),
      Relation.ReflTransGen (eGraph n es).Adj ⟨f.1, h1⟩ ⟨f.2, h2⟩ → False := by
    intro h1 h2 hr
    apply huv
    rw [lab_labelsOf_eq_iff]
    rcases le_total u.val v.val with h | h
    · have e1 : (⟨f.1, h1⟩ : Fin n) = u := Fin.ext (by simp [hf, npair, min_eq_left h])
      have e2 : (⟨f.2, h2⟩ : Fin n) = v := Fin.ext (by simp [hf, npair, max_eq_right h])
      rw [e1, e2] at hr; exact hr
    · have e1 : (⟨f.1, h1⟩ : Fin n) = v := Fin.ext (by simp [hf, npair, min_eq_right h])
      have e2 : (⟨f.2, h2⟩ : Fin n) = u := Fin.ext (by simp [hf, npair, max_eq_left h])
      rw [e1, e2] at hr; exact hsymm _ _ hr
  have hpf := mem_pairsF.1 hfp
  have hedge : f ∈ es → False := by
    intro hfe
    apply hcontra (by omega) hpf.2
    apply Relation.ReflTransGen.single
    rw [eGraph_adj_iff]
    exact ⟨fun h => by simp [Fin.ext_iff] at h; omega, f, hfe, Or.inl rfl⟩
  by_contra hcon
  rw [not_or] at hcon
  by_cases hCk : f ∈ Cp.map Prod.fst
  · obtain ⟨c, hc, hcf⟩ := List.mem_map.1 hCk
    have hK : k - 1 < c.2.1 := by
      by_contra hle; exact hcon.2 ⟨c, hc, hcf, by omega⟩
    exact hedge (List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using hK⟩, hcf⟩))
  · have hx : (XF p E A Cp f).1 ≠ 0 := by
      rw [XF_fst hA hC, if_neg (by tauto)]
      intro h0
      have := hP.2.2 f hfp 0 (by omega) (by rw [h0]; simp)
      omega
    by_cases hCF' : f ∈ CF.map Prod.fst
    · exact hedge (List.mem_append_left _ hCF')
    · have hc := hCF.sep f hfp hx hCF' ∅ (by simp) (by simp) (by simp)
      obtain ⟨h2, hr⟩ := connAv_reach (fun c hc => (hCF.mem c hc).1) es
        (fun g hg => List.mem_append_left _ hg) (show f.1 < n by omega) hc
      exact hcontra _ h2 hr
end G1
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
section G2
variable {n k : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
theorem mem_Lf_npair (u v : Fin n) (e : Finset (Fin n)) :
    e ∈ Lf E (npair u.val v.val) ↔ e ∈ E ∧ u ∈ e ∧ v ∈ e := by
  unfold Lf npair
  rw [Finset.mem_filter]
  rcases le_total u.val v.val with h | h
  · rw [min_eq_left h, max_eq_right h]
    simp only [mem_canon_iff]
  · rw [min_eq_right h, max_eq_left h]
    simp only [mem_canon_iff]
    tauto
theorem dPair_finset {D : List (List ℕ)} (hD : Genuine n k E D) (u v : Fin n) :
    ((dPair D u.val v.val).map (toFS n)).Nodup ∧
      ((dPair D u.val v.val).map (toFS n)).toFinset =
        (Lf E (npair u.val v.val)).filter (fun e => e ∈ toFam n D) := by
  have hinj : ∀ d ∈ D, ∀ d' ∈ D, toFS n d = toFS n d' → d = d' := by
    intro d hd d' hd' h
    rw [(hD.1 d hd).2, (hD.1 d' hd').2, h]
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on
    · intro d hd d' hd' h
      exact hinj d (List.mem_of_mem_filter hd) d' (List.mem_of_mem_filter hd') h
    · exact hD.2.1.filter _
  · ext e
    rw [Finset.mem_filter, mem_Lf_npair]
    simp only [toFam, List.mem_toFinset, List.mem_map, dPair, List.mem_filter,
      Bool.and_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨d, ⟨hd, hu, hv⟩, rfl⟩
      exact ⟨⟨(hD.1 d hd).1, mem_toFS.2 hu, mem_toFS.2 hv⟩, d, hd, rfl⟩
    · rintro ⟨⟨_, hu, hv⟩, d, hd, rfl⟩
      exact ⟨d, ⟨hd, mem_toFS.1 hu, mem_toFS.1 hv⟩, rfl⟩
theorem tag_dPair {D : List (List ℕ)} (hD : Genuine n k E D) {u v : Fin n} {e' : List ℕ}
    (he' : e' ∈ dPair D u.val v.val) :
    toFS n e' ∈ Lf E (npair u.val v.val) ∧ toFS n e' ∈ toFam n D ∧
      tripL n elt (List.ofFn t) (npair u.val v.val) e' =
        tripF n elt t (npair u.val v.val) (toFS n e') := by
  have hd := List.mem_of_mem_filter he'
  have hc := (List.mem_filter.1 he').2
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
  refine ⟨(mem_Lf_npair u v _).2 ⟨(hD.1 e' hd).1, mem_toFS.2 hc.1, mem_toFS.2 hc.2⟩, ?_, ?_⟩
  · unfold toFam; rw [List.mem_toFinset]; exact List.mem_map_of_mem hd
  · conv_lhs => rw [(hD.1 e' hd).2]
    exact tripL_canon elt t _ _
theorem link_A (hT : TagOK n k E t) {D : List (List ℕ)} (hD : Genuine n k E D) {u v : Fin n}
    (huv : u ≠ v) (h1 : 1 ≤ wN E (npair u.val v.val)) (hK : wN E (npair u.val v.val) ≤ k - 1)
    {R : List (F × F × F)} (hR : LinkEq elt t E (npair u.val v.val) R) :
    (R.filter (fun x => !((dPair D u.val v.val).any (fun e => tagL (List.ofFn t) e == x.1)))).Nodup ∧
      ∀ x, x ∈ R.filter (fun x => !((dPair D u.val v.val).any
          (fun e => tagL (List.ofFn t) e == x.1))) ↔
        ∃ e ∈ E \ toFam n D, u ∈ e ∧ v ∈ e ∧ x = tripF n elt t (npair u.val v.val) e := by
  set f := npair u.val v.val
  have hfp : f ∈ pairsF n := npair_mem huv
  have hsub := Lf_sub_TK (k := k) hfp h1 hK
  have key : ∀ e ∈ Lf E f, ((dPair D u.val v.val).any
      (fun e' => tagL (List.ofFn t) e' == tagF t e) = true ↔ e ∈ toFam n D) := by
    intro e he
    rw [List.any_eq_true]
    constructor
    · rintro ⟨e', he', heq⟩
      obtain ⟨hL, hF, htr⟩ := tag_dPair (elt := elt) (t := t) hD he'
      have htag : tagF t (toFS n e') = tagF t e := by
        have := congrArg Prod.fst htr
        simp only [tripL, tripF] at this
        rw [← this]; simpa using heq
      rw [← hT.2 _ (hsub hL) _ (hsub he) htag]; exact hF
    · intro hF
      unfold toFam at hF
      rw [List.mem_toFinset, List.mem_map] at hF
      obtain ⟨d, hd, rfl⟩ := hF
      obtain ⟨-, hu, hv⟩ := (mem_Lf_npair u v _).1 he
      refine ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, ?_⟩
      · simp [List.contains_iff_mem, mem_toFS.1 hu, mem_toFS.1 hv]
      · have := tagL_canon t (toFS n d)
        rw [← (hD.1 d hd).2] at this
        simp [this]
  refine ⟨(List.Nodup.of_map _ hR.1).filter _, fun x => ?_⟩
  rw [List.mem_filter, hR.2 x]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hx⟩
    have hnot : e ∉ toFam n D := by
      intro hF
      have := (key e he).2 hF
      simp only [tripF] at hx
      rw [this] at hx
      simp at hx
    obtain ⟨heE, hu, hv⟩ := (mem_Lf_npair u v e).1 he
    exact ⟨e, Finset.mem_sdiff.2 ⟨heE, hnot⟩, hu, hv, rfl⟩
  · rintro ⟨e, he, hu, hv, rfl⟩
    have heL : e ∈ Lf E f := (mem_Lf_npair u v e).2 ⟨(Finset.mem_sdiff.1 he).1, hu, hv⟩
    refine ⟨⟨e, heL, rfl⟩, ?_⟩
    have := mt (key e heL).1 (Finset.mem_sdiff.1 he).2
    simp only [tripF]
    simpa using this
theorem link_C (hT : TagOK n k E t) {psd : ℕ → List F → Option (List F)}
    {cf : ℕ → List F → List F → List F} (hpsd : RootSpec psd) (hcf : CoefSpec cf) {c : ℕ}
    {D : List (List ℕ)} (hD : Genuine n k E D) {u v : Fin n} (huv : u ≠ v)
    (hK : wN E (npair u.val v.val) ≤ k - 1)
    (h1' : 1 ≤ codeg (E \ toFam n D) u v) (hlow : codeg (E \ toFam n D) u v ≤ c) :
    let R := (decodeLink psd cf (wN E (npair u.val v.val) - (dPair D u.val v.val).length) c
      (residL n elt (List.ofFn t) c (npair u.val v.val)
        (List.ofFn (payF n elt t c E (npair u.val v.val))) (dPair D u.val v.val))).getD []
    R.Nodup ∧ ∀ x, x ∈ R ↔
      ∃ e ∈ E \ toFam n D, u ∈ e ∧ v ∈ e ∧ x = tripF n elt t (npair u.val v.val) e := by
  intro R
  set f := npair u.val v.val with hf
  have hfp : f ∈ pairsF n := npair_mem huv
  have hDE := toFam_sub hD
  have hcod : codeg (E \ toFam n D) u v = codeg E u v - codeg (toFam n D) u v :=
    codeg_sdiff hDE u v
  have hw : wN E f = codeg E u v := wN_npair E u v
  have h1 : 1 ≤ wN E f := by
    rw [hw]; have := Finset.card_le_card (Finset.monotone_filter_left
      (fun e => u ∈ e ∧ v ∈ e) (Finset.sdiff_subset (s := E) (t := toFam n D)))
    unfold codeg at h1' ⊢; omega
  have hsub := Lf_sub_TK (k := k) hfp h1 hK
  set Lr := (Lf E f).filter (fun e => e ∉ toFam n D) with hLr
  set R0 := Lr.toList.map (tripF n elt t f) with hR0
  have hLrcard : Lr.card = codeg (E \ toFam n D) u v := by
    unfold codeg
    congr 1
    ext e
    rw [hLr, Finset.mem_filter, mem_Lf_npair, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hlen : R0.length = wN E f - (dPair D u.val v.val).length := by
    rw [hR0, List.length_map, Finset.length_toList, hLrcard, hcod, hw, dPair_length hD]
  have hinj : Set.InjOn (tripF n elt t f) Lr := fun e he e' he' h =>
    hT.2 e (hsub (Finset.mem_filter.1 he).1) e' (hsub (Finset.mem_filter.1 he').1)
      (congrArg Prod.fst h)
  have hkeys : (R0.map Prod.fst).Nodup := by
    rw [hR0, List.map_map]
    apply List.Nodup.map_on _ (Finset.nodup_toList _)
    intro e he e' he' h
    exact hT.2 e (hsub (Finset.mem_filter.1 (Finset.mem_toList.1 he)).1) e'
      (hsub (Finset.mem_filter.1 (Finset.mem_toList.1 he')).1) h
  have h0 : ∀ y ∈ R0, y.1 ≠ 0 := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact hT.1 e (hsub (Finset.mem_filter.1 (Finset.mem_toList.1 he)).1)
  have hL : ∀ j < 4 * c, (residL n elt (List.ofFn t) c f
      (List.ofFn (payF n elt t c E f)) (dPair D u.val v.val)).getD j 0 =
      (R0.map (fun x => momN c x j)).sum := by
    intro j hj
    unfold residL
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hj, dite_true, Option.getD_some]
    obtain ⟨hnd, hfin⟩ := dPair_finset hD u v
    have hsumD : ((dPair D u.val v.val).map (fun e => momN c (tripL n elt (List.ofFn t) f e) j)).sum =
        ∑ e ∈ (Lf E f).filter (fun e => e ∈ toFam n D), momN c (tripF n elt t f e) j := by
      rw [← hfin, List.sum_toFinset _ hnd, List.map_map]
      congr 1
      apply List.map_congr_left
      intro e' he'
      simp only [Function.comp]
      rw [(tag_dPair (elt := elt) (t := t) hD he').2.2]
    rw [hsumD]
    unfold payF
    rw [hR0, List.map_map, Finset.sum_map_toList, hLr]
    rw [← Finset.sum_filter_add_sum_filter_not (Lf E f) (fun e => e ∈ toFam n D)]
    simp only [Function.comp]
    ring
  obtain ⟨R', hR', hperm⟩ := decodeLink_spec (c := c) hpsd hcf R0 hkeys h0
    (by rw [hR0, List.length_map, Finset.length_toList, hLrcard]; exact hlow) _ hL
  rw [hlen] at hR'
  have hRR : R = R' := by
    show (decodeLink psd cf (wN E f - (dPair D u.val v.val).length) c _).getD [] = R'
    rw [hR']; rfl
  rw [hRR]
  refine ⟨(hperm.nodup_iff).2 (List.Nodup.of_map _ hkeys), fun x => ?_⟩
  rw [hperm.mem_iff, hR0, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    have he' := Finset.mem_filter.1 (Finset.mem_toList.1 he)
    obtain ⟨heE, hu, hv⟩ := (mem_Lf_npair u v e).1 he'.1
    exact ⟨e, Finset.mem_sdiff.2 ⟨heE, he'.2⟩, hu, hv, rfl⟩
  · rintro ⟨e, he, hu, hv, rfl⟩
    refine ⟨e, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨(mem_Lf_npair u v e).2
      ⟨(Finset.mem_sdiff.1 he).1, hu, hv⟩, (Finset.mem_sdiff.1 he).2⟩), rfl⟩
end G2
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M
variable {F : Type} [Field F] [DecidableEq F]
theorem ptIdx_lt {n u v ℓ : ℕ} (huv : u < v) (hv : v < n) (hl : ℓ < 2) :
    ptIdx n u v ℓ < n + 2 * n * n := by
  unfold ptIdx
  have : u * n + v < n * n := by nlinarith
  nlinarith
theorem ptIdx_inj {n u v ℓ u' v' ℓ' : ℕ} (hv : v < n) (hv' : v' < n) (hl : ℓ < 2) (hl' : ℓ' < 2)
    (h : ptIdx n u v ℓ = ptIdx n u' v' ℓ') : u = u' ∧ v = v' ∧ ℓ = ℓ' := by
  unfold ptIdx at h
  have h2 : u * n + v = u' * n + v' ∧ ℓ = ℓ' := by omega
  have hn : 0 < n := by omega
  have hu : u = u' := by
    have e := congrArg (· / n) h2.1
    rw [mul_comm u n, mul_comm u' n, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hv'] at e
    omega
  subst hu
  exact ⟨rfl, by omega, h2.2⟩
theorem lab_npair_ne {P : List ℕ} {u v : ℕ} :
    lab P (npair u v).1 ≠ lab P (npair u v).2 ↔ lab P u ≠ lab P v := by
  unfold npair
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨fun h' e => h' e.symm, fun h' e => h' e.symm⟩
theorem crossA_lookup {P : List ℕ} {A : List (ARec F)} (hnd : (A.map Prod.fst).Nodup)
    {u v : ℕ} (huv : lab P u ≠ lab P v) {a : ARec F} (ha : a ∈ A) (haf : a.1 = npair u v) :
    lookA (crossA P A) (npair u v) = some a := by
  unfold lookA
  rw [← haf]
  apply find_key ((List.filter_sublist).map Prod.fst |>.nodup hnd)
  show a ∈ A.filter _
  rw [List.mem_filter]
  refine ⟨ha, ?_⟩
  rw [haf]
  simpa using (lab_npair_ne.2 huv)
theorem crossA_none {P : List ℕ} {A : List (ARec F)} {f : ℕ × ℕ} (hf : f ∉ A.map Prod.fst) :
    lookA (crossA P A) f = none :=
  find_none (fun h => hf (((List.filter_sublist).map Prod.fst).subset h))
theorem crossC_lookup {P : List ℕ} {C : List (CRec F)} (hnd : (C.map Prod.fst).Nodup)
    {u v : ℕ} (huv : lab P u ≠ lab P v) {a : CRec F} (ha : a ∈ C) (haf : a.1 = npair u v) :
    lookC (crossC P C) (npair u v) = some a := by
  unfold lookC
  rw [← haf]
  apply find_key ((List.filter_sublist).map Prod.fst |>.nodup hnd)
  show a ∈ C.filter _
  rw [List.mem_filter]
  refine ⟨ha, ?_⟩
  rw [haf]
  simpa using (lab_npair_ne.2 huv)
theorem crossC_none {P : List ℕ} {C : List (CRec F)} {f : ℕ × ℕ} (hf : f ∉ C.map Prod.fst) :
    lookC (crossC P C) f = none :=
  find_none (fun h => hf (((List.filter_sublist).map Prod.fst).subset h))
theorem good_final {n r k p : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
    {psd : ℕ → List F → Option (List F)} {cf : ℕ → List F → List F → List F}
    (hpsd : RootSpec psd) (hcf : CoefSpec cf) (hk : 3 ≤ k) (hP : PrimeOK n k E p)
    (hT : TagOK n k E t)
    (helt : ∀ a b, a < n + 2 * n * n → b < n + 2 * n * n → elt a = elt b → a = b)
    {B : (s : ℕ) → Box F (4 * cc s)} {BF : Box F 0} {seeds : (s : Fin (nSt k)) → (B s).Seed}
    {sF : BF.Seed} {A : List (ARec F)} {Cp : List (CRec F)}
    (hrun : idealRun n k psd cf elt B E p t seeds (nSt k) = some (A, Cp))
    (hA : InvA k elt t E (nSt k) A) (hC : InvC k elt t E p (nSt k) A Cp)
    (hF : BoxOK BF p sF n 1 (XF p E A Cp)) :
    ∃ I, idealDec n k psd cf elt B BF E p t seeds sF = some I ∧ Good n r k E I := by
  obtain ⟨CF, hdec, hCF⟩ := hF
  set es := finEdges k CF Cp with hes
  set P0 := labelsOf n es with hP0
  have hfin : finalP0 n (k - 1) BF p sF (stOf BF p sF n (xFin p E)) A Cp = some P0 := by
    unfold finalP0
    simp only
    have hrec : ∀ c ∈ recsF p A Cp, c.1 ∈ pairsF n := by
      intro c hc
      rcases List.mem_append.1 hc with h | h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact (hA.mem a ha).1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact (hC.mem a ha).1
    have e1 := eraseSt_stOf BF p sF n (xFin p E) (recsF p A Cp) hrec
    unfold recsF at e1
    rw [e1]
    have e2 : (fun f => xFin p E f - recVec (List.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p),
        (fun _ => 0 : Fin 0 → F))) A ++ List.map (fun c => (c.1, ((c.2.1 : ℕ) : ZMod p),
        (fun _ => 0 : Fin 0 → F))) Cp) f) = XF p E A Cp := rfl
    rw [e2, hdec]
    rfl
  have hrun' : runPre psd cf (nSt k) B p seeds (idealSt n k elt B E p t seeds) (nSt k) =
      some (A, Cp) := hrun
  refine ⟨mkIface n (Mpow k - 1) psd cf elt (List.ofFn t) P0 (crossA P0 A) (crossC P0 Cp), ?_, ?_⟩
  · unfold idealDec cacheDec
    rw [hrun']
    simp only
    rw [hfin]
  have hWF : WFPart n P0 := wf_labelsOf n es
  have hMK := Mpow_le hk
  have hSM := pow_nSt k
  have hS1 := nSt_pos hk
  have hccM : cc (nSt k - 1) = Mpow k - 1 := by
    have := cc_eq (nSt k - 1)
    rw [Nat.sub_add_cancel hS1, hSM] at this
    omega
  have hAw : ∀ a ∈ A, 1 ≤ wN E a.1 ∧ wN E a.1 ≤ k - 1 ∧ a.2.1 = wN E a.1 := by
    intro a ha
    obtain ⟨-, h2, h3, h4, -⟩ := hA.mem a ha
    refine ⟨h2 ▸ h3, by omega, h2⟩
  have hlabne : ∀ u v : Fin n, toPF n P0 u ≠ toPF n P0 v → lab P0 u ≠ lab P0 v :=
    fun u v h => (lab_ne_iff_toPF hWF u v).1 h
  have htrip : ∀ (u v : Fin n) (e : Finset (Fin n)),
      tripF n elt t (npair u.val v.val) e =
        ((mkIface n (Mpow k - 1) psd cf elt (List.ofFn t) P0 (crossA P0 A) (crossC P0 Cp)).tag
          (canon e), beta (mkIface n (Mpow k - 1) psd cf elt (List.ofFn t) P0 (crossA P0 A)
            (crossC P0 Cp)) u v 0 e,
          beta (mkIface n (Mpow k - 1) psd cf elt (List.ofFn t) P0 (crossA P0 A) (crossC P0 Cp))
            u v 1 e) := by
    intro u v e
    simp only [tripF, mkIface, beta, betaF, tagL_canon, npair]
  refine ⟨hWF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro S' hS u v huv
    have hlab : lab P0 u = lab P0 v := by
      by_contra h; exact (lab_ne_iff_toPF hWF u v).2 h huv
    rw [hP0, lab_labelsOf_eq_iff] at hlab
    exact safe_labels hP hA hC hCF S' (by omega) u v hlab
  ·
    intro D hD u v huv
    have hl := hlabne u v huv
    have hne : u ≠ v := by rintro rfl; exact hl rfl
    have hDE := toFam_sub hD
    show cntF (crossA P0 A) (crossC P0 Cp) D u.val v.val = _
    rw [codeg_sdiff hDE, ← dPair_length hD]
    by_cases hw0 : codeg E u v = 0
    · have hnA : npair u.val v.val ∉ A.map Prod.fst := by
        intro h; obtain ⟨a, ha, hf⟩ := List.mem_map.1 h
        have := (hAw a ha).1; rw [hf, wN_npair] at this; omega
      have hnC : npair u.val v.val ∉ Cp.map Prod.fst := by
        intro h; obtain ⟨c, hc, hf⟩ := List.mem_map.1 h
        have := one_le_wN_C hP hC hc; rw [hf, wN_npair] at this; omega
      unfold cntF
      rw [crossA_none hnA, crossC_none hnC, hw0]
      simp
    · rcases cross_rec hP hA hC hCF u v hl (by omega) with h | ⟨c, hc, hcf, hcK⟩
      · obtain ⟨a, ha, hf⟩ := List.mem_map.1 h
        unfold cntF
        rw [crossA_lookup hA.nodup hl ha hf]
        simp only
        rw [(hAw a ha).2.2, hf, wN_npair]
      · have hnA : npair u.val v.val ∉ A.map Prod.fst := hcf ▸ (hC.mem c hc).2.1
        unfold cntF
        rw [crossA_none hnA, crossC_lookup hC.nodup hl hc hcf]
        simp only
        rw [res_eq hP hC hc (Or.inl hcK), hcf, wN_npair]
  ·
    intro D hD u v huv h1' hlow
    have hl := hlabne u v huv
    have hne : u ≠ v := by rintro rfl; exact hl rfl
    have hDE := toFam_sub hD
    have h1 : 1 ≤ codeg E u v := by
      rw [codeg_sdiff hDE] at h1'; omega
    simp only [← htrip]
    show (linkF n (Mpow k - 1) psd cf elt (List.ofFn t) (crossA P0 A) (crossC P0 Cp) D u.val v.val).Nodup ∧
      ∀ x, x ∈ linkF n (Mpow k - 1) psd cf elt (List.ofFn t) (crossA P0 A) (crossC P0 Cp) D u.val v.val ↔ _
    rcases cross_rec hP hA hC hCF u v hl h1 with h | ⟨c, hc, hcn, hcK⟩
    · obtain ⟨a, ha, hf⟩ := List.mem_map.1 h
      unfold linkF
      rw [crossA_lookup hA.nodup hl ha hf]
      simp only
      have hLE := (hA.mem a ha).2.2.2.2
      rw [hf] at hLE
      have hw := hAw a ha
      rw [hf] at hw
      exact link_A hT hD hne hw.1 hw.2.1 hLE
    · have hnA : npair u.val v.val ∉ A.map Prod.fst := hcn ▸ (hC.mem c hc).2.1
      unfold linkF
      rw [crossA_none hnA, crossC_lookup hC.nodup hl hc hcn]
      simp only
      have hres := res_eq hP hC hc (Or.inl hcK)
      have hpay := (hC.mem c hc).2.2.2.2.2.2
      rw [hccM, hcn] at hpay
      rw [hres, hpay, hcn]
      have hwK : wN E (npair u.val v.val) ≤ k - 1 := by rw [← hcn, ← hres]; exact hcK
      exact link_C hT hpsd hcf hD hne hwK h1' (by omega)
  ·
    intro e he e' he' h
    exact hT.2 e he e' he' (by simpa [mkIface, tagL_canon] using h)
  ·
    intro u v hu hv h
    exact helt u v (by nlinarith) (by nlinarith) h
  ·
    intro u v ℓ u' v' ℓ' huv hv huv' hv' hl hl' h
    exact ptIdx_inj hv hv' hl hl' (helt _ _ (ptIdx_lt huv hv hl) (ptIdx_lt huv' hv' hl') h)
  ·
    intro u v ℓ w huv hv hl hw h
    have := helt _ _ (ptIdx_lt huv hv hl) (by nlinarith) h
    unfold ptIdx at this; omega
  ·
    intro u v huv
    have hl := hlabne u v huv
    by_cases hw0 : codeg E u v = 0
    · omega
    · rcases cross_rec hP hA hC hCF u v hl (by omega) with h | ⟨c, hc, hcf, hcK⟩
      · obtain ⟨a, ha, hf⟩ := List.mem_map.1 h
        have := (hAw a ha).2.1; rw [hf, wN_npair] at this; exact this
      · have := res_eq hP hC hc (Or.inl hcK)
        rw [← wN_npair, ← hcf, ← this]; exact hcK
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M HypRecov.PR
variable {F : Type} [Field F] [DecidableEq F]
theorem coinProb_dpi_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (t : ι) {X : Type*} (g : (∀ i, Ω i) → X)
    (hg : ∀ ω c, g (Function.update ω t c) = g ω) (E : X → Ω t → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ x, coinProb (E x) ≤ δ) :
    coinProb (fun ω : (∀ i, Ω i) => E (g ω) (ω t)) ≤ δ := by
  classical
  set e := Equiv.piSplitAt t Ω
  have hsymm : ∀ c c' r, e.symm (c, r) = Function.update (e.symm (c', r)) t c := by
    intro c c' r; funext j
    by_cases hj : j = t
    · subst hj; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hj]
  obtain ⟨c0⟩ := (inferInstance : Nonempty (Ω t))
  have h1 : coinProb (fun ω : (∀ i, Ω i) => E (g ω) (ω t))
      = coinProb (fun pr : Ω t × (∀ j : {j // j ≠ t}, Ω j) => E (g (e.symm (c0, pr.2))) pr.1) := by
    rw [← coinProb_comp_equiv e]
    apply coinProb_congr; intro ω
    have : ω = Function.update (e.symm (c0, (e ω).2)) t (e ω).1 := by
      rw [← hsymm]; simp
    conv_lhs => rw [this, hg]
    simp [e, Equiv.piSplitAt]
  rw [h1]
  exact AGM.coinProb_prod_fiber_snd (fun c r => E (g (e.symm (c0, r))) c) δ hδ (fun r => h _)
theorem runPre_congr {psd : ℕ → List F → Option (List F)} {cf : ℕ → List F → List F → List F}
    {S : ℕ} {B : (s : ℕ) → Box F (4 * cc s)} {p : ℕ} {seeds seeds' : (s : Fin S) → (B s).Seed}
    {st st' : Fin S → BSt F p} (j : ℕ)
    (h : ∀ i : Fin S, i.val < j → seeds i = seeds' i ∧ st i = st' i) :
    runPre psd cf S B p seeds st j = runPre psd cf S B p seeds' st' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold runPre
    by_cases hj : j < S
    · rw [dif_pos hj, dif_pos hj, ih (fun i hi => h i (by omega))]
      obtain ⟨h1, h2⟩ := h ⟨j, hj⟩ (by simp)
      rw [h1, h2]
    · rw [dif_neg hj, dif_neg hj, ih (fun i hi => h i (by omega))]
theorem idealRun_update {n k : ℕ} {psd : ℕ → List F → Option (List F)}
    {cf : ℕ → List F → List F → List F} {elt : ℕ → F} {B : (s : ℕ) → Box F (4 * cc s)}
    {E : Finset (Finset (Fin n))} {p : ℕ} {t : Fin n → F} (seeds : (s : Fin (nSt k)) → (B s).Seed)
    (s : Fin (nSt k)) (c : (B s).Seed) :
    idealRun n k psd cf elt B E p t (Function.update seeds s c) s.val =
      idealRun n k psd cf elt B E p t seeds s.val := by
  unfold idealRun
  apply runPre_congr
  intro i hi
  have hne : i ≠ s := fun h => by rw [h] at hi; omega
  refine ⟨Function.update_of_ne hne _ _, ?_⟩
  unfold idealSt
  rw [Function.update_of_ne hne]
theorem stage_bad_le {n r k p pmin pmax : ℕ} {psd : ℕ → List F → Option (List F)}
    {cf : ℕ → List F → List F → List F} {elt : ℕ → F} {B : (s : ℕ) → Box F (4 * cc s)}
    [∀ s, Fintype (B s).Seed] [∀ s, Nonempty (B s).Seed]
    {E : Finset (Finset (Fin n))} (t : Fin n → F) (s : Fin (nSt k)) {β : ℝ}
    (hB : BoxSpec (B s) n (hh r k s) pmin pmax β) (hp : p.Prime) (hpm : pmin ≤ p) (hpM : p < pmax) :
    coinProb (fun seeds : ((s : Fin (nSt k)) → (B s).Seed) =>
      ¬ StageOK n k psd cf elt B E r p t seeds s) ≤ β := by
  classical
  have hβ : 0 ≤ β := le_trans (coinProb_nonneg _)
    (hB p hp hpm hpM (fun _ => 0) (fun _ _ _ => rfl))
  let Ev : Option (List (ARec F) × List (CRec F)) → (B s).Seed → Prop := fun x a =>
    ∃ A Cp, x = some (A, Cp) ∧ (∀ a ∈ A, a.1 ∈ pairsF n) ∧
      PayOK n (Xs p n elt t (cc s) E A) ∧
      ¬ BoxOK (B s) p a n (hh r k s) (Xs p n elt t (cc s) E A)
  have hmono : ∀ seeds : ((s : Fin (nSt k)) → (B s).Seed),
      ¬ StageOK n k psd cf elt B E r p t seeds s →
        Ev (idealRun n k psd cf elt B E p t seeds s.val) (seeds s) := by
    intro seeds h
    unfold StageOK at h
    push Not at h
    obtain ⟨A, Cp, h1, h2, h3, h4⟩ := h
    exact ⟨A, Cp, h1, h2, h3, h4⟩
  refine le_trans (coinProb_mono hmono) ?_
  apply coinProb_dpi_fiber s (fun seeds => idealRun n k psd cf elt B E p t seeds s.val)
    (fun ω c => idealRun_update ω s c) Ev β hβ
  intro x
  rcases x with _ | ⟨A, Cp⟩
  · rw [coinProb_eq_zero_of_forall (by rintro a ⟨A, Cp, h, -⟩; cases h)]; exact hβ
  · by_cases hcond : (∀ a ∈ A, a.1 ∈ pairsF n) ∧ PayOK n (Xs p n elt t (cc s) E A)
    · refine le_trans (coinProb_mono ?_) (hB p hp hpm hpM _ hcond.2)
      rintro a ⟨A', Cp', h1, -, -, h4⟩
      cases h1; exact h4
    · rw [coinProb_eq_zero_of_forall (by
        rintro a ⟨A', Cp', h1, h2, h3, -⟩
        cases h1; exact hcond ⟨h2, h3⟩)]
      exact hβ
theorem final_bad_le {n k p pmin pmax : ℕ} {psd : ℕ → List F → Option (List F)}
    {cf : ℕ → List F → List F → List F} {elt : ℕ → F} {B : (s : ℕ) → Box F (4 * cc s)}
    {BF : Box F 0} [Fintype BF.Seed] {E : Finset (Finset (Fin n))} (t : Fin n → F)
    (seeds : (s : Fin (nSt k)) → (B s).Seed) {β : ℝ} (hB : BoxSpec BF n 1 pmin pmax β)
    (hp : p.Prime) (hpm : pmin ≤ p) (hpM : p < pmax) :
    coinProb (fun sF : BF.Seed => ¬ FinalOK n k psd cf elt B BF E p t seeds sF) ≤ β := by
  classical
  have hβ : 0 ≤ β := le_trans (coinProb_nonneg _)
    (hB p hp hpm hpM (fun _ => 0) (fun _ _ _ => rfl))
  rcases hrun : idealRun n k psd cf elt B E p t seeds (nSt k) with _ | ⟨A, Cp⟩
  · rw [coinProb_eq_zero_of_forall]; · exact hβ
    intro sF h; apply h; intro A Cp h1; rw [hrun] at h1; cases h1
  · refine le_trans (coinProb_mono ?_) (hB p hp hpm hpM (XF p E A Cp) (fun f _ _ => funext (fun i => i.elim0)))
    intro sF h hOK
    apply h
    intro A' Cp' h1 _ _
    rw [hrun] at h1; cases h1; exact hOK
theorem coinProb_linear_eq_le [Fintype F] {n : ℕ} (a : Fin n → F) (v0 : Fin n) (ha : a v0 ≠ 0)
    (c : F) :
    coinProb (fun t : Fin n → F => ∑ v, a v * t v = c) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hsplit : ∀ t : Fin n → F, ∑ v, a v * t v =
      a v0 * t v0 + ∑ v, a v * (Function.update t v0 0) v := by
    intro t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), ← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
    simp only [Function.update_self, mul_zero, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have : (fun t : Fin n → F => ∑ v, a v * t v = c) =
      (fun t => (fun (x : Fin n → F) (y : F) => a v0 * y + ∑ v, a v * x v = c)
        (Function.update t v0 0) (t v0)) := by
    funext t; rw [hsplit]
  rw [this]
  refine AGM.coinProb_pi_fiber v0 (fun t => Function.update t v0 0)
    (fun ω c => Function.update_idem _ _ _)
    (fun (x : Fin n → F) (y : F) => a v0 * y + ∑ v, a v * x v = c) _ (by positivity) ?_
  intro x
  have huniq : ∀ y, a v0 * y + ∑ v, a v * x v = c ↔ y = (c - ∑ v, a v * x v) / a v0 := by
    intro y; constructor
    · intro h; field_simp; linear_combination h
    · rintro rfl; field_simp; ring
  rw [coinProb_congr huniq, coinProb_eq, Finset.filter_eq' Finset.univ, if_pos (Finset.mem_univ _),
    Finset.card_singleton]
  simp
theorem tag_ne_le [Fintype F] {n : ℕ} {e e' : Finset (Fin n)} (h : e ≠ e') :
    coinProb (fun t : Fin n → F => tagF t e = tagF t e') ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  obtain ⟨v0, hv0⟩ : ∃ v0, (v0 ∈ e ↔ v0 ∉ e') := by
    by_contra hc; push Not at hc
    apply h; ext v; have := hc v; tauto
  have := coinProb_linear_eq_le (F := F) (fun v => (if v ∈ e then 1 else 0) - (if v ∈ e' then 1 else 0))
    v0 (by by_cases h1 : v0 ∈ e <;> simp [h1, hv0.1, hv0.2] at * <;> tauto) 0
  refine le_trans (le_of_eq (coinProb_congr ?_)) this
  intro t
  unfold tagF
  rw [← sub_eq_zero]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter]
theorem tag_zero_le [Fintype F] {n : ℕ} {e : Finset (Fin n)} (h : e.Nonempty) :
    coinProb (fun t : Fin n → F => tagF t e = 0) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  obtain ⟨v0, hv0⟩ := h
  have := coinProb_linear_eq_le (F := F) (fun v => if v ∈ e then 1 else 0) v0 (by simp [hv0]) 0
  refine le_trans (le_of_eq (coinProb_congr ?_)) this
  intro t
  unfold tagF
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
theorem TK_nonempty {n K : ℕ} {E : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (he : e ∈ TK E K) : e.Nonempty := by
  unfold TK at he
  obtain ⟨-, u, hu, -⟩ := Finset.mem_filter.1 he
  exact ⟨u, hu⟩
theorem tag_bad_le [Fintype F] {n k : ℕ} (E : Finset (Finset (Fin n))) :
    coinProb (fun t : Fin n → F => ¬ TagOK n k E t) ≤
      ((TK E (k - 1)).card + (TK E (k - 1)).card ^ 2 : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set T := TK E (k - 1)
  have h1 : (fun t : Fin n → F => ¬ TagOK n k E t) ≤ fun t =>
      (∃ e ∈ T, tagF t e = 0) ∨ ∃ q ∈ (T ×ˢ T).filter (fun q => q.1 ≠ q.2),
        tagF t q.1 = tagF t q.2 := by
    intro t h
    unfold TagOK at h
    rw [not_and_or] at h
    rcases h with h | h
    · push Not at h; exact Or.inl h
    · push Not at h
      obtain ⟨e, he, e', he', heq, hne⟩ := h
      exact Or.inr ⟨(e, e'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨he, he'⟩, hne⟩, heq⟩
  refine le_trans (coinProb_mono h1) (le_trans (coinProb_or_le _ _) ?_)
  have h2 := coinProb_exists_finset_le T (fun e (t : Fin n → F) => tagF t e = 0)
  have h3 := coinProb_exists_finset_le ((T ×ˢ T).filter (fun q => q.1 ≠ q.2))
    (fun q (t : Fin n → F) => tagF t q.1 = tagF t q.2)
  have h2' : ∑ e ∈ T, coinProb (fun t : Fin n → F => tagF t e = 0) ≤
      T.card * (1 / (Fintype.card F : ℝ)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun e he => tag_zero_le (TK_nonempty he))
  have h3' : ∑ q ∈ (T ×ˢ T).filter (fun q => q.1 ≠ q.2),
      coinProb (fun t : Fin n → F => tagF t q.1 = tagF t q.2) ≤
      ((T ×ˢ T).filter (fun q => q.1 ≠ q.2)).card * (1 / (Fintype.card F : ℝ)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun q hq => tag_ne_le (Finset.mem_filter.1 hq).2)
  have hcard : (((T ×ˢ T).filter (fun q => q.1 ≠ q.2)).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
    have := Finset.card_filter_le (T ×ˢ T) (fun q => q.1 ≠ q.2)
    rw [Finset.card_product] at this
    rw [sq]; exact_mod_cast this
  have hF : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by positivity
  calc _ ≤ T.card * (1 / (Fintype.card F : ℝ)) +
        ((T ×ˢ T).filter (fun q => q.1 ≠ q.2)).card * (1 / (Fintype.card F : ℝ)) :=
          add_le_add (le_trans h2 h2') (le_trans h3 h3')
    _ ≤ T.card * (1 / (Fintype.card F : ℝ)) + (T.card : ℝ) ^ 2 * (1 / (Fintype.card F : ℝ)) := by
          gcongr
    _ = _ := by ring
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M HypRecov.PR
variable {F : Type} [Field F] [DecidableEq F]
theorem good_of_events {n r k p : ℕ} {elt : ℕ → F} {t : Fin n → F} {E : Finset (Finset (Fin n))}
    {psd : ℕ → List F → Option (List F)} {cf : ℕ → List F → List F → List F}
    (hpsd : RootSpec psd) (hcf : CoefSpec cf) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card ≤ r)
    (helt : ∀ a b, a < n + 2 * n * n → b < n + 2 * n * n → elt a = elt b → a = b)
    {B : (s : ℕ) → Box F (4 * cc s)} {BF : Box F 0} {seeds : (s : Fin (nSt k)) → (B s).Seed}
    {sF : BF.Seed} (hP : PrimeOK n k E p) (hT : TagOK n k E t)
    (hS : ∀ s, StageOK n k psd cf elt B E r p t seeds s)
    (hF : FinalOK n k psd cf elt B BF E p t seeds sF) :
    ∃ I, idealDec n k psd cf elt B BF E p t seeds sF = some I ∧ Good n r k E I := by
  obtain ⟨A, Cp, hrun, hA, hC⟩ := run_inv hpsd hcf hk hE hP hT hS (nSt k) le_rfl
  have hC' := hC (nSt_pos hk)
  have hOK := hF A Cp hrun (fun a ha => (hA.mem a ha).1) (fun c hc => (hC'.mem c hc).1)
  exact good_final hpsd hcf hk hP hT helt hrun hA hC' hOK
theorem card_pairsF_le (n : ℕ) : (pairsF n).card ≤ n * n := by
  unfold pairsF
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp
theorem wN_le_pow {n : ℕ} (E : Finset (Finset (Fin n))) (f : ℕ × ℕ) : wN E f ≤ 2 ^ n := by
  unfold wN Lf
  refine le_trans (Finset.card_filter_le _ _) (le_trans (Finset.card_le_univ _) ?_)
  simp
theorem prime_bad_le {n k : ℕ} (E : Finset (Finset (Fin n))) (P : ℕ) (hP : 2 ^ 20 ≤ P)
    (hPk : k - 1 < P) (hk1 : 1 ≤ k) :
    coinProb (fun ω : Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2 =>
        ¬ PrimeOK n k E (pickPrime P (primeBits P) (primeTrials P (lenP P)) ω)) ≤
      primeTrials P (lenP P) * ((n * n * k * (n + k + 1) : ℕ) * (2 / (3 * P))) + 1 / P := by
  classical
  set X : Finset ℕ := (pairsF n ×ˢ Finset.range k).biUnion
    (fun q => (((wN E q.1 : ℤ) - q.2).natAbs.primeFactors.filter (P ≤ ·))) with hX
  have hmem : ∀ x, ¬ PrimeOK n k E x → x.Prime → P ≤ x → x < 4 * P → x ∈ X := by
    intro x hbad hx hPx _
    unfold PrimeOK at hbad
    push Not at hbad
    obtain ⟨f, hf, z, hz, heq, hne⟩ := hbad hx (by omega)
    rw [hX, Finset.mem_biUnion]
    refine ⟨(f, z), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨mem_primeFactors_of_dvd _ (by
      intro h0; apply hne; have := sub_eq_zero.1 h0; exact_mod_cast this) x hx ?_, hPx⟩
    simp only
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 heq
    have h2 : (x : ℤ) ∣ (z : ℤ) - (wN E f : ℤ) := Nat.ModEq.dvd this
    have h3 : (x : ℤ) ∣ -((z : ℤ) - (wN E f : ℤ)) := (dvd_neg).2 h2
    rwa [neg_sub] at h3
  have hcard : X.card ≤ n * n * k * (n + k + 1) := by
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ q ∈ pairsF n ×ˢ Finset.range k,
        ((((wN E q.1 : ℤ) - q.2).natAbs.primeFactors.filter (P ≤ ·))).card ≤ n + k + 1 := by
      intro q hq
      have hz := Finset.mem_range.1 (Finset.mem_product.1 hq).2
      by_cases h0 : ((wN E q.1 : ℤ) - q.2) = 0
      · rw [h0]; simp
      · apply le_of_lt
        apply card_primeFactors_ge_lt _ h0 (n + k + 1) P (by omega)
        have hw := wN_le_pow E q.1
        have h1 : ((wN E q.1 : ℤ) - q.2).natAbs ≤ wN E q.1 + q.2 := by omega
        have h2 : wN E q.1 + q.2 < 2 ^ (n + k + 1) := by
          have : k < 2 ^ k := Nat.lt_two_pow_self
          have e1 : 2 ^ n ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have e2 : 2 ^ k ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ]; omega
        omega
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
    rw [smul_eq_mul, Finset.card_product, Finset.card_range]
    have := card_pairsF_le n
    have : (pairsF n).card * k ≤ n * n * k := Nat.mul_le_mul_right _ this
    exact Nat.mul_le_mul_right _ this
  refine le_trans (coinProb_pickPrime_bad_le_lenP P hP (fun x => ¬ PrimeOK n k E x) X hmem) ?_
  gcongr
theorem TK_card_le {n : ℕ} (E : Finset (Finset (Fin n))) (K : ℕ) : (TK E K).card ≤ n * n * K := by
  classical
  have hsub : TK E K ⊆ (pairsF n).biUnion (fun f => if wN E f ≤ K then Lf E f else ∅) := by
    intro e he
    unfold TK at he
    obtain ⟨heE, u, hu, v, hv, huv, h1, hK⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_biUnion]
    refine ⟨npair u.val v.val, npair_mem huv, ?_⟩
    rw [wN_npair, if_pos hK]
    exact (mem_Lf_npair u v e).2 ⟨heE, hu, hv⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  refine le_trans (Finset.sum_le_card_nsmul _ _ K ?_) ?_
  · intro f _
    split_ifs with h
    · exact h
    · simp
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_pairsF_le n)
noncomputable def epsPrime (n k P : ℕ) : ℝ :=
  primeTrials P (lenP P) * ((n * n * k * (n + k + 1) : ℕ) * (2 / (3 * P))) + 1 / P
noncomputable def epsTag (n k Q : ℕ) : ℝ := ((n * n * k : ℕ) + ((n * n * k : ℕ) : ℝ) ^ 2) / Q
theorem cache_good_abs [Fintype F] {n r k : ℕ} (hk : 3 ≤ k) {E : Finset (Finset (Fin n))}
    (hE : ∀ e ∈ E, e.card ≤ r) {psd : ℕ → List F → Option (List F)}
    {cf : ℕ → List F → List F → List F} (hpsd : RootSpec psd) (hcf : CoefSpec cf) {elt : ℕ → F}
    (helt : ∀ a b, a < n + 2 * n * n → b < n + 2 * n * n → elt a = elt b → a = b)
    {B : (s : ℕ) → Box F (4 * cc s)} [∀ s, Fintype (B s).Seed] [∀ s, Nonempty (B s).Seed]
    {BF : Box F 0} [Fintype BF.Seed] [Nonempty BF.Seed] {pmin P : ℕ} {β : ℕ → ℝ} {βF : ℝ}
    (hB : ∀ s : Fin (nSt k), BoxSpec (B s) n (hh r k s) pmin (4 * P) (β s))
    (hBF : BoxSpec BF n 1 pmin (4 * P) βF) (hP20 : 2 ^ 20 ≤ P) (hPm : pmin ≤ P)
    (hPk : k - 1 < P) :
    coinProb (fun ω : (Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2) × (Fin n → F) ×
        ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed =>
      ¬ ∃ I, idealDec n k psd cf elt B BF E (pickPrime P (primeBits P) (primeTrials P (lenP P)) ω.1)
        ω.2.1 ω.2.2.1 ω.2.2.2 = some I ∧ Good n r k E I) ≤
      epsPrime n k P + epsTag n k (Fintype.card F) + ∑ s : Fin (nSt k), β s + βF := by
  classical
  set pk := fun ω : Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2 =>
    pickPrime P (primeBits P) (primeTrials P (lenP P)) ω with hpk
  have hprime : ∀ ω, (pk ω).Prime := fun ω => pickPrime_prime _ _ _ ω
  have hpmin : ∀ ω, pmin ≤ pk ω := fun ω => le_trans hPm (pickPrime_mem _ _ _ (by omega) ω).1
  have hpmax : ∀ ω, pk ω < 4 * P := fun ω => (pickPrime_mem _ _ _ (by omega) ω).2
  have hβ0 : ∀ s : Fin (nSt k), 0 ≤ β s := fun s =>
    le_trans (coinProb_nonneg _) (hB s (pk (fun _ _ => 0)) (hprime _) (hpmin _) (hpmax _) (fun _ => 0)
      (fun _ _ _ => rfl))
  have hβF0 : 0 ≤ βF := le_trans (coinProb_nonneg _)
    (hBF (pk (fun _ _ => 0)) (hprime _) (hpmin _) (hpmax _) (fun _ => 0) (fun _ _ _ => rfl))
  have hεP : 0 ≤ epsPrime n k P := by unfold epsPrime; positivity
  have hεT : 0 ≤ epsTag n k (Fintype.card F) := by unfold epsTag; positivity
  have hred : ∀ ω : (Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2) × (Fin n → F) ×
      ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed,
      (¬ ∃ I, idealDec n k psd cf elt B BF E (pk ω.1) ω.2.1 ω.2.2.1 ω.2.2.2 = some I ∧
        Good n r k E I) →
      ¬ PrimeOK n k E (pk ω.1) ∨ ¬ TagOK n k E ω.2.1 ∨
        (∃ s, ¬ StageOK n k psd cf elt B E r (pk ω.1) ω.2.1 ω.2.2.1 s) ∨
        ¬ FinalOK n k psd cf elt B BF E (pk ω.1) ω.2.1 ω.2.2.1 ω.2.2.2 := by
    intro ω h
    by_contra hc
    push Not at hc
    exact h (good_of_events hpsd hcf hk hE helt hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  set A1 := fun ω : (Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2) × (Fin n → F) ×
      ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed => ¬ PrimeOK n k E (pk ω.1) with hA1
  set A2 := fun ω : (Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2) × (Fin n → F) ×
      ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed => ¬ TagOK n k E ω.2.1 with hA2
  set A3 := fun ω : (Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2) × (Fin n → F) ×
      ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed =>
      ∃ s, ¬ StageOK n k psd cf elt B E r (pk ω.1) ω.2.1 ω.2.2.1 s with hA3
  set A4 := fun ω : (Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2) × (Fin n → F) ×
      ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed =>
      ¬ FinalOK n k psd cf elt B BF E (pk ω.1) ω.2.1 ω.2.2.1 ω.2.2.2 with hA4
  have m0 := coinProb_mono (fun ω h => (show A1 ω ∨ A2 ω ∨ A3 ω ∨ A4 ω from hred ω h))
  have o1 : coinProb (fun ω => A1 ω ∨ A2 ω ∨ A3 ω ∨ A4 ω) ≤
      coinProb A1 + coinProb (fun ω => A2 ω ∨ A3 ω ∨ A4 ω) := coinProb_or_le _ _
  have o2 : coinProb (fun ω => A2 ω ∨ A3 ω ∨ A4 ω) ≤
      coinProb A2 + coinProb (fun ω => A3 ω ∨ A4 ω) := coinProb_or_le _ _
  have o3 : coinProb (fun ω => A3 ω ∨ A4 ω) ≤ coinProb A3 + coinProb A4 := coinProb_or_le _ _
  have e1 : coinProb A1 ≤ epsPrime n k P :=
    AGM.coinProb_prod_fiber_snd (fun a (_ : (Fin n → F) × ((s : Fin (nSt k)) → (B s).Seed) ×
      BF.Seed) => ¬ PrimeOK n k E (pk a)) _ hεP (fun _ => prime_bad_le E P hP20 hPk (by omega))
  have e2 : coinProb A2 ≤ epsTag n k (Fintype.card F) := by
    refine AGM.coinProb_prod_fiber_fst (fun _ (b : (Fin n → F) × ((s : Fin (nSt k)) → (B s).Seed) ×
      BF.Seed) => ¬ TagOK n k E b.1) _ hεT (fun _ => ?_)
    refine AGM.coinProb_prod_fiber_snd (fun (t : Fin n → F) (_ : ((s : Fin (nSt k)) → (B s).Seed) ×
      BF.Seed) => ¬ TagOK n k E t) _ hεT (fun _ => ?_)
    refine le_trans (tag_bad_le E) ?_
    unfold epsTag
    have hT := TK_card_le E (k - 1)
    have hT' : ((TK E (k - 1)).card : ℝ) ≤ ((n * n * k : ℕ) : ℝ) := by
      exact_mod_cast le_trans hT (Nat.mul_le_mul_left _ (Nat.sub_le k 1))
    gcongr
  have e3 : coinProb A3 ≤ ∑ s : Fin (nSt k), β s := by
    refine le_trans (coinProb_exists_le _) (Finset.sum_le_sum (fun s _ => ?_))
    refine AGM.coinProb_prod_fiber_fst (fun a (b : (Fin n → F) × ((s : Fin (nSt k)) → (B s).Seed) ×
      BF.Seed) => ¬ StageOK n k psd cf elt B E r (pk a) b.1 b.2.1 s) _ (hβ0 s) (fun a => ?_)
    refine AGM.coinProb_prod_fiber_fst (fun t (b : ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed) =>
      ¬ StageOK n k psd cf elt B E r (pk a) t b.1 s) _ (hβ0 s) (fun t => ?_)
    refine AGM.coinProb_prod_fiber_snd (fun (seeds : (s : Fin (nSt k)) → (B s).Seed) (_ : BF.Seed) =>
      ¬ StageOK n k psd cf elt B E r (pk a) t seeds s) _ (hβ0 s) (fun _ => ?_)
    exact stage_bad_le t s (hB s) (hprime a) (hpmin a) (hpmax a)
  have e4 : coinProb A4 ≤ βF := by
    refine AGM.coinProb_prod_fiber_fst (fun a (b : (Fin n → F) × ((s : Fin (nSt k)) → (B s).Seed) ×
      BF.Seed) => ¬ FinalOK n k psd cf elt B BF E (pk a) b.1 b.2.1 b.2.2) _ hβF0 (fun a => ?_)
    refine AGM.coinProb_prod_fiber_fst (fun t (b : ((s : Fin (nSt k)) → (B s).Seed) × BF.Seed) =>
      ¬ FinalOK n k psd cf elt B BF E (pk a) t b.1 b.2) _ hβF0 (fun t => ?_)
    refine AGM.coinProb_prod_fiber_fst (fun (seeds : (s : Fin (nSt k)) → (B s).Seed) (sF : BF.Seed) =>
      ¬ FinalOK n k psd cf elt B BF E (pk a) t seeds sF) _ hβF0 (fun seeds => ?_)
    exact final_bad_le t seeds hBF (hprime a) (hpmin a) (hpmax a)
  linarith [m0, o1, o2, o3, e1, e2, e3, e4]
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.PR PunctSketch
variable {F : Type} [Field F] [DecidableEq F]
def pairsL (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => (List.range n).filterMap fun v => if u < v then some (u, v) else none
theorem mem_pairsL {n : ℕ} {f : ℕ × ℕ} : f ∈ pairsL n ↔ f ∈ pairsF n := by
  rw [mem_pairsF]
  unfold pairsL
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩; exact ⟨huv, hv⟩
  · rintro ⟨h1, h2⟩; exact ⟨f.1, by omega, f.2, h2, h1, rfl⟩
theorem pairsL_nodup (n : ℕ) : (pairsL n).Nodup := by
  unfold pairsL
  rw [List.nodup_flatMap]
  constructor
  · intro u _
    apply List.Nodup.filterMap _ (List.nodup_range)
    intro a a' b hb hb'
    have h1 : (u, a) = b := by split_ifs at hb <;> simp_all
    have h2 : (u, a') = b := by split_ifs at hb' <;> simp_all
    rw [← h2] at h1; exact (Prod.mk.inj h1).2
  · apply List.Pairwise.imp _ (List.nodup_range)
    intro a b hab
    rw [Function.onFun, List.disjoint_left]
    intro f hf hf'
    simp only [List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
      Option.some.injEq] at hf hf'
    obtain ⟨_, _, _, rfl⟩ := hf
    obtain ⟨_, _, _, h⟩ := hf'
    exact hab (congrArg Prod.fst h).symm
def pIdx (n : ℕ) (f : ℕ × ℕ) : ℕ := f.1 * n + f.2
theorem pIdx_inj {n : ℕ} {f g : ℕ × ℕ} (hf : f.2 < n) (hg : g.2 < n) (h : pIdx n f = pIdx n g) :
    f = g := by
  unfold pIdx at h
  have e : ∀ a b : ℕ, b < n → (a * n + b) / n = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  have h1 : f.1 = g.1 := by rw [← e f.1 f.2 hf, h, e g.1 g.2 hg]
  have h2 : f.2 = g.2 := by rw [h1] at h; omega
  exact Prod.ext h1 h2
def apBox (F : Type) [Field F] [DecidableEq F] (n m : ℕ) : Box F m where
  Seed := Unit
  nS := n * n
  nP := n * n * m
  cS := fun _ _ i f => if i = pIdx n f then 1 else 0
  cP := fun _ i f j => if i = pIdx n f * m + j then 1 else 0
  dec := fun _ _ a b => some ((pairsL n).filterMap fun f =>
    if a (pIdx n f) = 0 then none else some (f, a (pIdx n f), fun j : Fin m => b (pIdx n f * m + j)))
instance (n m : ℕ) : Fintype (apBox F n m).Seed := inferInstanceAs (Fintype Unit)
instance (n m : ℕ) : Nonempty (apBox F n m).Seed := inferInstanceAs (Nonempty Unit)
theorem apBox_stS {n m p : ℕ} (x : ℕ × ℕ → ZMod p × (Fin m → F)) {f : ℕ × ℕ} (hf : f ∈ pairsF n) :
    (stOf (apBox F n m) p () n x).1 (pIdx n f) = (x f).1 := by
  simp only [stOf, apBox]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g hg hne
    rw [if_neg (fun h => hne (pIdx_inj (mem_pairsF.1 hf).2 (mem_pairsF.1 hg).2 h).symm)]
    simp
  · intro h; exact absurd hf h
theorem apBox_stP {n m p : ℕ} (x : ℕ × ℕ → ZMod p × (Fin m → F)) {f : ℕ × ℕ} (hf : f ∈ pairsF n)
    (j : Fin m) : (stOf (apBox F n m) p () n x).2 (pIdx n f * m + j) = (x f).2 j := by
  simp only [stOf, apBox]
  have key : ∀ g ∈ pairsF n, ∀ j' : Fin m, pIdx n f * m + j = pIdx n g * m + j' → g = f ∧ j' = j := by
    intro g hg j' h
    have hj := j.2; have hj' := j'.2
    have e : ∀ a b : ℕ, b < m → (a * m + b) / m = a := fun a b hb => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
    have h1 : pIdx n f = pIdx n g := by rw [← e (pIdx n f) j hj, h, e _ _ hj']
    have hg' := pIdx_inj (mem_pairsF.1 hf).2 (mem_pairsF.1 hg).2 h1
    refine ⟨hg'.symm, Fin.ext ?_⟩
    rw [h1] at h; omega
  rw [Finset.sum_eq_single f]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [if_neg (fun h => hj' (key f hf j' h).2)]; simp
    · simp
  · intro g hg hne
    apply Finset.sum_eq_zero
    intro j' _
    rw [if_neg (fun h => hne (key g hg j' h).1)]; simp
  · intro h; exact absurd hf h
theorem apBox_ok {n m p : ℕ} (h : ℕ) (x : ℕ × ℕ → ZMod p × (Fin m → F)) :
    BoxOK (apBox F n m) p () n h x := by
  set C := (pairsL n).filterMap fun f =>
    if (stOf (apBox F n m) p () n x).1 (pIdx n f) = 0 then none else
      some (f, (stOf (apBox F n m) p () n x).1 (pIdx n f),
        fun j : Fin m => (stOf (apBox F n m) p () n x).2 (pIdx n f * m + j)) with hC
  have hmemC : ∀ c ∈ C, c.1 ∈ pairsF n ∧ (x c.1).1 ≠ 0 ∧ c.2 = x c.1 := by
    intro c hc
    rw [hC, List.mem_filterMap] at hc
    obtain ⟨f, hf, hfc⟩ := hc
    have hf' := mem_pairsL.1 hf
    split_ifs at hfc with h0
    cases hfc
    rw [apBox_stS x hf'] at h0 ⊢
    refine ⟨hf', h0, ?_⟩
    show ((x f).1, fun j : Fin m => (stOf (apBox F n m) p () n x).2 (pIdx n f * m + j)) = x f
    ext j
    · rfl
    · exact apBox_stP x hf' j
  have hkeys : C.map Prod.fst = (pairsL n).filter (fun f => (x f).1 ≠ 0) := by
    rw [hC, List.map_filterMap, ← List.filterMap_eq_filter]
    apply List.filterMap_congr
    intro f hf
    rw [apBox_stS x (mem_pairsL.1 hf)]
    by_cases h0 : (x f).1 = 0 <;> simp [h0, Option.guard]
  refine ⟨C, rfl, ⟨?_, hmemC, ?_⟩⟩
  · rw [hkeys]; exact (pairsL_nodup n).filter _
  · intro f hf hx hfC
    exfalso; apply hfC
    rw [hkeys, List.mem_filter]
    exact ⟨mem_pairsL.2 hf, by simpa using hx⟩
theorem apBox_spec (n m h pmin pmax : ℕ) : BoxSpec (apBox F n m) n h pmin pmax 0 := by
  intro p _ _ _ x _
  rw [coinProb_eq_zero_of_forall (fun s => by cases s; exact not_not.2 (apBox_ok h x))]
omit [DecidableEq F] in
theorem boxSpec_mono {m : ℕ} {B : Box F m} [Fintype B.Seed] {n h h' pmin pmin' pmax pmax' : ℕ}
    {β β' : ℝ} (hB : BoxSpec B n h' pmin' pmax' β) (hh : h ≤ h') (hmin : pmin' ≤ pmin)
    (hmax : pmax ≤ pmax') (hβ : β ≤ β') : BoxSpec B n h pmin pmax β' := by
  intro p hp h1 h2 x hx
  refine le_trans (coinProb_mono ?_) (le_trans (hB p hp (le_trans hmin h1) (by omega) x hx) hβ)
  intro s hs hc
  apply hs
  obtain ⟨C, hdec, hok⟩ := hc
  exact ⟨C, hdec, ⟨hok.nodup, hok.mem, fun f hf hx hfC X hX => hok.sep f hf hx hfC X (by omega)⟩⟩
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov
theorem length_bitsOf {N : ℕ} (ω : Fin N → Fin 2) : (PR.bitsOf ω).length = N := by
  simp [PR.bitsOf]
theorem getD_bitsOf {N : ℕ} (ω : Fin N → Fin 2) (i : ℕ) (hi : i < N) :
    (PR.bitsOf ω).getD i false = decide ((ω ⟨i, hi⟩).val = 1) := by
  simp [PR.bitsOf, List.getD_eq_getElem?_getD, hi]
theorem bitsOf_drop_take {N : ℕ} (ω : Fin N → Fin 2) (a n : ℕ) (h : a + n ≤ N) :
    ((PR.bitsOf ω).drop a).take n = PR.bitsOf (fun j : Fin n => ω ⟨a + j, by omega⟩) := by
  apply List.ext_getElem
  · simp [length_bitsOf]; omega
  · intro i h1 h2
    simp [PR.bitsOf]
theorem bitsOf_take {N : ℕ} (ω : Fin N → Fin 2) (n : ℕ) (h : n ≤ N) :
    (PR.bitsOf ω).take n = PR.bitsOf (fun j : Fin n => ω ⟨j, by omega⟩) := by
  apply List.ext_getElem
  · simp [length_bitsOf]; omega
  · intro i h1 h2
    simp [PR.bitsOf]
theorem bitsOf_drop {N : ℕ} (ω : Fin N → Fin 2) (a n : ℕ) (h : a + n = N) :
    (PR.bitsOf ω).drop a = PR.bitsOf (fun j : Fin n => ω ⟨a + j, by omega⟩) := by
  apply List.ext_getElem
  · simp [length_bitsOf]; omega
  · intro i h1 h2
    simp [PR.bitsOf]
def CodecFor (Ω : Type) (N : ℕ) (parse : List Bool → Ω) : Prop :=
  ∃ e : (Fin N → Fin 2) ≃ Ω, ∀ ω : Fin N → Fin 2, parse (PR.bitsOf ω) = e ω
theorem coinProb_codec {Ω : Type} [Fintype Ω] {N : ℕ} {parse : List Bool → Ω}
    (h : CodecFor Ω N parse) (A : Ω → Prop) :
    coinProb (fun ω : Fin N → Fin 2 => A (parse (PR.bitsOf ω))) = coinProb A := by
  obtain ⟨e, he⟩ := h
  have : (fun ω : Fin N → Fin 2 => A (parse (PR.bitsOf ω))) = fun ω => A (e ω) :=
    funext fun ω => by rw [he]
  rw [this]
  exact PR.coinProb_comp_equiv e A
theorem codec_cast {Ω : Type} {N N' : ℕ} {p : List Bool → Ω} (h : CodecFor Ω N p) (hN : N = N') :
    CodecFor Ω N' p := hN ▸ h
theorem codec_congr {Ω : Type} {N : ℕ} {p q : List Bool → Ω} (h : CodecFor Ω N p)
    (hpq : ∀ ω : Fin N → Fin 2, p (PR.bitsOf ω) = q (PR.bitsOf ω)) : CodecFor Ω N q := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ω => by rw [← hpq, he]⟩
theorem codec_equiv {Ω Ω' : Type} {N : ℕ} {p : List Bool → Ω} (h : CodecFor Ω N p) (e : Ω ≃ Ω') :
    CodecFor Ω' N (fun ρ => e (p ρ)) := by
  obtain ⟨e₀, he⟩ := h
  exact ⟨e₀.trans e, fun ω => by simp [he]⟩
def parseBits (b : ℕ) (ρ : List Bool) : Fin b → Fin 2 :=
  fun i => if ρ.getD i false then 1 else 0
theorem parseBits_bitsOf {b : ℕ} (ω : Fin b → Fin 2) : parseBits b (PR.bitsOf ω) = ω := by
  funext i
  simp only [parseBits, getD_bitsOf ω i.1 i.2]
  have key : ∀ x : Fin 2, (if decide (x.val = 1) = true then (1 : Fin 2) else 0) = x := by decide
  exact key _
theorem codec_bits (b : ℕ) : CodecFor (Fin b → Fin 2) b (parseBits b) :=
  ⟨Equiv.refl _, fun ω => parseBits_bitsOf ω⟩
def parseFin2 (b : ℕ) (ρ : List Bool) : Fin (2 ^ b) :=
  ⟨PR.natOfBits (ρ.take b) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
theorem codec_fin2 (b : ℕ) : CodecFor (Fin (2 ^ b)) b (parseFin2 b) := by
  refine ⟨finFunctionFinEquiv, fun ω => ?_⟩
  apply Fin.ext
  have ht : (PR.bitsOf ω).take b = PR.bitsOf ω := List.take_of_length_le (by rw [length_bitsOf])
  simp only [parseFin2, ht, PR.natOfBits_bitsOf_eq_equiv]
  exact Nat.mod_eq_of_lt (finFunctionFinEquiv ω).2
def parseG (l : ℕ) (ρ : List Bool) : SYN.G l :=
  ⟨List.ofFn (fun i : Fin (GF.d l) => ρ.getD i false), by simp⟩
def equivG (l : ℕ) : (Fin (GF.d l) → Fin 2) ≃ SYN.G l where
  toFun ω := ⟨PR.bitsOf ω, length_bitsOf ω⟩
  invFun x := parseBits (GF.d l) x.1
  left_inv ω := parseBits_bitsOf ω
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    show PR.bitsOf (parseBits (GF.d l) x) = x
    apply List.ext_getElem
    · rw [length_bitsOf, hx]
    · intro i h1 h2
      simp only [PR.bitsOf, List.getElem_ofFn, parseBits, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2, Option.getD_some]
      cases x[i] <;> rfl
theorem codec_G (l : ℕ) : CodecFor (SYN.G l) (GF.d l) (parseG l) := by
  refine ⟨equivG l, fun ω => ?_⟩
  apply Subtype.ext
  show List.ofFn (fun i : Fin (GF.d l) => (PR.bitsOf ω).getD i false) = PR.bitsOf ω
  simp only [getD_bitsOf ω _ (Fin.is_lt _)]
  rfl
instance instFintypeG (l : ℕ) : Fintype (SYN.G l) := Fintype.ofEquiv _ (equivG l)
theorem card_G (l : ℕ) : Fintype.card (SYN.G l) = 2 ^ GF.d l := by
  rw [← Fintype.card_congr (equivG l)]
  simp
def parseUnit (_ρ : List Bool) : Unit := ()
theorem codec_unit : CodecFor Unit 0 parseUnit :=
  ⟨{ toFun := fun _ => (), invFun := fun _ i => i.elim0,
     left_inv := fun _ => funext fun i => i.elim0, right_inv := fun _ => rfl },
   fun _ => rfl⟩
def parseProd {Ω₁ Ω₂ : Type} (N₁ : ℕ) (p₁ : List Bool → Ω₁) (p₂ : List Bool → Ω₂) (ρ : List Bool) :
    Ω₁ × Ω₂ :=
  (p₁ (ρ.take N₁), p₂ (ρ.drop N₁))
theorem codec_prod {Ω₁ Ω₂ : Type} {N₁ N₂ : ℕ} {p₁ : List Bool → Ω₁} {p₂ : List Bool → Ω₂}
    (h₁ : CodecFor Ω₁ N₁ p₁) (h₂ : CodecFor Ω₂ N₂ p₂) :
    CodecFor (Ω₁ × Ω₂) (N₁ + N₂) (parseProd N₁ p₁ p₂) := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨(PR.splitAppendEquiv (Fin 2) N₁ N₂).trans (e₁.prodCongr e₂), fun ω => ?_⟩
  simp only [parseProd, bitsOf_take ω N₁ (by omega), bitsOf_drop ω N₁ N₂ rfl, he₁, he₂]
  rfl
def offs (N : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, N j
def parsePi (S : ℕ) {Ω : Fin S → Type} (N : ℕ → ℕ) (p : (i : Fin S) → List Bool → Ω i)
    (ρ : List Bool) : (i : Fin S) → Ω i :=
  fun i => p i ((ρ.drop (offs N i)).take (N i))
theorem offs_add_le {S : ℕ} (N : ℕ → ℕ) (i : Fin S) :
    offs N i + N i ≤ ∑ i ∈ Finset.range S, N i := by
  unfold offs
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 i.2)
theorem finSigmaFinEquiv_val {S : ℕ} (N : ℕ → ℕ) (i : Fin S) (j : Fin (N i)) :
    ((finSigmaFinEquiv (n := fun i : Fin S => N i) ⟨i, j⟩ : Fin _) : ℕ) = offs N i + j := by
  rw [finSigmaFinEquiv_apply]
  simp only [offs]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => N k) i
theorem codec_pi {S : ℕ} {Ω : Fin S → Type} (N : ℕ → ℕ) (p : (i : Fin S) → List Bool → Ω i)
    (h : ∀ i, CodecFor (Ω i) (N i) (p i)) :
    CodecFor ((i : Fin S) → Ω i) (∑ i ∈ Finset.range S, N i) (parsePi S N p) := by
  choose e he using h
  have hsum : ∑ i : Fin S, N i = ∑ i ∈ Finset.range S, N i := Fin.sum_univ_eq_sum_range N S
  refine codec_cast (N := ∑ i : Fin S, N i) ?_ hsum
  let E : (Fin (∑ i : Fin S, N i) → Fin 2) ≃ ((i : Fin S) → Ω i) :=
    ((Equiv.arrowCongr (finSigmaFinEquiv (n := fun i : Fin S => N i)) (Equiv.refl (Fin 2))).symm.trans
      (Equiv.piCurry (fun (i : Fin S) (_ : Fin (N i)) => Fin 2))).trans
      (Equiv.piCongrRight e)
  refine ⟨E, fun ω => ?_⟩
  funext i
  have hle := offs_add_le N i
  simp only [parsePi]
  rw [bitsOf_drop_take ω (offs N i) (N i) (by omega), he]
  simp only [E, Equiv.trans_apply, Equiv.piCongrRight_apply]
  congr 1
  funext j
  simp only [Equiv.piCurry_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm, Sigma.curry]
  congr 1
  apply Fin.ext
  rw [finSigmaFinEquiv_val]
def parsePiC {Ω₀ : Type} (S Nc : ℕ) (p : List Bool → Ω₀) (ρ : List Bool) : Fin S → Ω₀ :=
  fun i => p ((ρ.drop (i * Nc)).take Nc)
theorem codec_piC {Ω₀ : Type} {p : List Bool → Ω₀} (S Nc : ℕ) (h : CodecFor Ω₀ Nc p) :
    CodecFor (Fin S → Ω₀) (S * Nc) (parsePiC S Nc p) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(PR.coinBlockEquiv (Fin 2) S Nc).trans (Equiv.arrowCongr (Equiv.refl _) e), fun ω => ?_⟩
  funext t
  have h1 : (t.1 + 1) * Nc ≤ S * Nc := Nat.mul_le_mul_right _ t.2
  rw [Nat.succ_mul] at h1
  simp only [parsePiC]
  rw [bitsOf_drop_take ω (t.1 * Nc) Nc h1, he]
  rfl
end HypRecov.CACHE

end


