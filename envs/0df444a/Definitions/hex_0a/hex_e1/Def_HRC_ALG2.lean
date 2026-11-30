-- Prove2me | Definitions.hex_0a.hex_e1.Def_HRC_ALG2
-- name    : HRC_ALG2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:08.383184+00:00
-- url     : https://prove2.me/theorems/0ae195bb-5cdd-5ddd-8c1f-efdd1a170d10
-- title:
--   Hypergraph recovery library, part ALG2 (linear algebra and polynomials, syndrome decoding, Algorithm 1)
-- statement:
--   Part `HRC_ALG2` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component LA (linear algebra and polynomials).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Computable linear algebra over a field on list data: list polynomials (evaluation, multiplication, division with remainder, gcd, modular powers), Gaussian elimination with a correctness proof, Cauchy rational reconstruction, and Vandermonde solving / minimal recurrences via Hankel systems.
--
--   **Component SYN (syndrome decoding).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Syndrome decoding: a computable field structure on bit lists, BCH-type labels and their decoder (Lemma A.2), sparse recovery from power syndromes by trace splitting (Theorem A.3), and recovery of a sparse full cut (Theorem A.6), instantiated over the cyclotomic binary fields.
--
--   **Component ALG (Algorithm 1).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Algorithm 1 (the discovery main loop of Theorem 6.4): the shared cache interface, the completion step with its soundness and completeness (via Cauchy points and rational reconstruction), the separator scan, the merge steps, and the discovery guarantees with an ideal capped-cut oracle.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.LA.Gauss`: LA/Gauss — Gaussian elimination over a field
--
--   - `Solutions.LA.RatRecon`: LA/RatRecon — Cauchy rational reconstruction (paper §5, proof of Lemma 5.2)
--
--   - `Solutions.LA.Hankel`: LA/Hankel — Vandermonde solving and minimal recurrences via Hankel systems
--
--   - `Solutions.SYN.Defs`: SYN/Defs — computable algorithms: BCH labels (A.2), sparse recovery (A.3), full-cut decoder (A.6)
--
--   - `Solutions.SYN.Trace`: SYN/Trace — correctness of root extraction by trace splitting (A.3)
--
--   - `Solutions.SYN.Inner`: SYN/Inner — Lemma A.2: inner labels and their decoder
--
--   - `Solutions.SYN.Outer`: SYN/Outer — Theorem A.3: sparse recovery from power syndromes (O(K) space: PADE key equation + trace roots)
--
--   - `Solutions.SYN.FullCut`: SYN/FullCut — Theorem A.6: recovery of a supplied sparse full cut
--
--   - `Solutions.ALG.CDefs`: Fork ALGC — the completion step of Algorithm 1 (computable)
--
--   - `Solutions.ALG.CL`: Fork ALGC — list/Finset bridges and the translation of the cache reads (on `Good`)
--
--   - `Solutions.ALG.CK`: Fork ALGC — the computed `P_τ`, `U_τ`, points equal `knownMembers`, `envelope`, `numPoints` of the true edge `e0` with tag `τ = tag(e0)` (on `Good` + `CrossLow`).
--
--   - `Solutions.ALG.CP`: Fork ALGC — the available Cauchy points of the true edge `e0`
--
--   - `Solutions.ALG.CR`: Fork ALGC — rational reconstruction recovers the edge; the per-tag decoder `decodeTag`
--
--   - `Solutions.ALG.C1`: Fork ALGC — (C1) soundness of the completion step
--
--   - `Solutions.ALG.C2`: Fork ALGC — (C2) completeness of the completion step
--
--   - `Solutions.ALG.MAlg`: Algorithm 1 with the completion step of fork ALGC (`complStep`), and its guarantees
--
--   It builds on the parts `HRC_ALG1`, `HRC_GF1`, `HRC_LA1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Section 5 (proof of Lemma 5.2) and Appendix A.3; Appendix A, Lemma A.2, Theorems A.3 and A.6; Section 6, Algorithm 1 and Theorem 6.4

import Mathlib
import Definitions.hex_4e.hex_e4.Def_HRC_ALG1
import Definitions.hex_fd.hex_5f.Def_HRC_GF1
import Definitions.hex_b9.hex_ba.Def_HRC_LA1

section
open Polynomial Matrix
namespace HypRecov.LA
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type} [Field F] [DecidableEq F]
def dot (r x : List F) : F := (List.zipWith (· * ·) r x).sum
def extractPivot : List (List F × F) → Option ((List F × F) × List (List F × F))
  | [] => none
  | r :: rs =>
    if r.1.headD 0 = 0 then (extractPivot rs).map (fun pr => (pr.1, r :: pr.2)) else some (r, rs)
def elimRow (p r : List F × F) : List F × F :=
  let f := r.1.headD 0 * (p.1.headD 0)⁻¹
  (pSub r.1.tail (pScale f p.1.tail), r.2 - f * p.2)
def gaussAux : ℕ → List (List F × F) → Option (List F)
  | 0, _ => some []
  | n + 1, rows =>
    match extractPivot rows with
    | none => none
    | some (p, rest) =>
      match gaussAux n (rest.map (elimRow p)) with
      | none => none
      | some x => some (((p.2 - dot p.1.tail x) * (p.1.headD 0)⁻¹) :: x)
def augRows (A : List (List F)) (b : List F) : List (List F × F) :=
  (List.range A.length).map fun i => (A.getD i [], b.getD i 0)
def gaussSolve (A : List (List F)) (b : List F) : Option (List F) :=
  gaussAux A.length (augRows A b)
def isNonsing (A : List (List F)) : Bool := (gaussSolve A []).isSome
def toMat (A : List (List F)) (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j => (A.getD i []).getD j 0
def toVec (x : List F) (m : ℕ) : Fin m → F := fun j => x.getD j 0
@[simp] theorem dot_nil_right (r : List F) : dot r [] = 0 := by simp [dot]
@[simp] theorem dot_nil_left (x : List F) : dot [] x = 0 := by simp [dot]
theorem dot_cons_cons (a : F) (r : List F) (c : F) (x : List F) :
    dot (a :: r) (c :: x) = a * c + dot r x := by simp [dot]
theorem dot_cons_right (r : List F) (c : F) (x : List F) :
    dot r (c :: x) = r.headD 0 * c + dot r.tail x := by
  cases r with
  | nil => simp
  | cons a r => simp [dot_cons_cons]
theorem dot_pAdd (u v x : List F) : dot (pAdd u v) x = dot u x + dot v x := by
  induction x generalizing u v with
  | nil => simp
  | cons c x ih =>
    rw [dot_cons_right, dot_cons_right, dot_cons_right]
    cases u with
    | nil => cases v <;> simp [pAdd]
    | cons a u =>
      cases v with
      | nil => simp [pAdd]
      | cons b v => simp only [pAdd, List.headD_cons, List.tail_cons, ih]; ring
theorem dot_pScale (c : F) (u x : List F) : dot (pScale c u) x = c * dot u x := by
  induction x generalizing u with
  | nil => simp
  | cons d x ih =>
    rw [dot_cons_right, dot_cons_right]
    cases u with
    | nil => simp [pScale]
    | cons a u =>
      have : pScale c (a :: u) = (c * a) :: pScale c u := rfl
      rw [this]; simp only [List.headD_cons, List.tail_cons, ih]; ring
theorem dot_pNeg (u x : List F) : dot (pNeg u) x = - dot u x := by
  have : pNeg u = pScale (-1) u := by simp [pNeg, pScale]
  rw [this, dot_pScale]; ring
theorem dot_pSub (u v x : List F) : dot (pSub u v) x = dot u x - dot v x := by
  rw [pSub, dot_pAdd, dot_pNeg]; ring
theorem dot_comm (r x : List F) : dot r x = dot x r := by
  induction r generalizing x with
  | nil => simp
  | cons a r ih => cases x with
    | nil => simp
    | cons c x => rw [dot_cons_cons, dot_cons_cons, ih]; ring
theorem dot_pAdd_right (r x y : List F) : dot r (pAdd x y) = dot r x + dot r y := by
  rw [dot_comm, dot_pAdd, dot_comm x, dot_comm y]
theorem dot_pScale_right (r : List F) (c : F) (x : List F) : dot r (pScale c x) = c * dot r x := by
  rw [dot_comm, dot_pScale, dot_comm]
theorem dot_pSub_right (r x y : List F) : dot r (pSub x y) = dot r x - dot r y := by
  rw [dot_comm, dot_pSub, dot_comm x, dot_comm y]
theorem dot_replicate_zero (r : List F) (n : ℕ) : dot r (List.replicate n 0) = 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, dot_cons_right, ih]; ring
theorem dot_ofFn {m : ℕ} (r : List F) (v : Fin m → F) :
    dot r (List.ofFn v) = ∑ j : Fin m, r.getD j 0 * v j := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, dot_cons_right, ih, Fin.sum_univ_succ]
    congr 1
    · cases r <;> simp
    · apply Finset.sum_congr rfl; intro j _
      cases r <;> simp
theorem ofFn_getD (x : List F) (m : ℕ) (hx : x.length = m) :
    List.ofFn (fun j : Fin m => x.getD j 0) = x := by
  subst hx
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem ofFn_toVec (x : List F) (m : ℕ) (hx : x.length = m) : List.ofFn (toVec x m) = x :=
  ofFn_getD x m hx
theorem extractPivot_some {rows : List (List F × F)} {p : List F × F} {rest : List (List F × F)}
    (h : extractPivot rows = some (p, rest)) : p.1.headD 0 ≠ 0 ∧ rows.Perm (p :: rest) := by
  induction rows generalizing rest with
  | nil => simp [extractPivot] at h
  | cons r rs ih =>
    simp only [extractPivot] at h
    split_ifs at h with hr
    · obtain ⟨⟨p', rest'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hp, hperm⟩ := ih h1
      exact ⟨hp, (hperm.cons r).trans (List.Perm.swap _ _ _)⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hr, List.Perm.refl _⟩
theorem extractPivot_none {rows : List (List F × F)} (h : extractPivot rows = none) :
    ∀ r ∈ rows, r.1.headD 0 = 0 := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [extractPivot] at h
    split_ifs at h with hr
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hr
      · exact ih (Option.map_eq_none_iff.mp h) r' hr'
theorem dot_elimRow (p r : List F × F) (y : List F) :
    dot (elimRow p r).1 y = dot r.1.tail y - r.1.headD 0 * (p.1.headD 0)⁻¹ * dot p.1.tail y := by
  simp only [elimRow, dot_pSub, dot_pScale]
def Sat (rows : List (List F × F)) (x : List F) : Prop := ∀ r ∈ rows, dot r.1 x = r.2
theorem elim_iff (p r : List F × F) (hp : p.1.headD 0 ≠ 0) (y0 : F) (y : List F)
    (hpy : dot p.1 (y0 :: y) = p.2) :
    dot r.1 (y0 :: y) = r.2 ↔ dot (elimRow p r).1 y = (elimRow p r).2 := by
  rw [dot_cons_right] at hpy ⊢
  rw [dot_elimRow]
  simp only [elimRow]
  have key : dot r.1.tail y - r.1.headD 0 * (p.1.headD 0)⁻¹ * dot p.1.tail y -
      (r.2 - r.1.headD 0 * (p.1.headD 0)⁻¹ * p.2) = r.1.headD 0 * y0 + dot r.1.tail y - r.2 := by
    rw [← hpy]; field_simp; ring
  constructor
  · intro h; rw [← sub_eq_zero, key, h, sub_self]
  · intro h; rw [← sub_eq_zero, ← key, h, sub_self]
theorem gaussAux_sound (n : ℕ) (rows : List (List F × F)) (hn : rows.length = n) (x : List F)
    (h : gaussAux n rows = some x) : x.length = n ∧ Sat rows x := by
  induction n generalizing rows x with
  | zero =>
    simp only [gaussAux, Option.some.injEq] at h
    subst h
    have : rows = [] := List.length_eq_zero_iff.mp hn
    subst this
    simp [Sat]
  | succ n ih =>
    simp only [gaussAux] at h
    split at h
    · simp at h
    · rename_i p rest hpiv
      obtain ⟨hp, hperm⟩ := extractPivot_some hpiv
      have hlen : (rest.map (elimRow p)).length = n := by
        have := hperm.length_eq; simp at this ⊢; omega
      split at h
      · simp at h
      · rename_i x' hx'
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hl, hs⟩ := ih _ hlen x' hx'
        refine ⟨by simp [hl], ?_⟩
        have hpy : dot p.1 (((p.2 - dot p.1.tail x') * (p.1.headD 0)⁻¹) :: x') = p.2 := by
          rw [dot_cons_right]; field_simp; ring
        intro r hr
        rcases List.mem_cons.mp (hperm.subset hr) with rfl | hr'
        · exact hpy
        · exact (elim_iff p r hp _ x' hpy).mpr (hs _ (List.mem_map_of_mem hr'))
theorem gaussAux_unique (n : ℕ) (rows : List (List F × F)) (hn : rows.length = n) (x : List F)
    (h : gaussAux n rows = some x) (y : List F) (hy : y.length = n) (hsy : Sat rows y) : y = x := by
  induction n generalizing rows x y with
  | zero =>
    simp only [gaussAux, Option.some.injEq] at h
    subst h
    exact List.length_eq_zero_iff.mp hy
  | succ n ih =>
    simp only [gaussAux] at h
    split at h
    · simp at h
    · rename_i p rest hpiv
      obtain ⟨hp, hperm⟩ := extractPivot_some hpiv
      have hlen : (rest.map (elimRow p)).length = n := by
        have := hperm.length_eq; simp at this ⊢; omega
      split at h
      · simp at h
      · rename_i x' hx'
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨y0, y', rfl⟩ : ∃ y0 y', y = y0 :: y' := by
          cases y with
          | nil => simp at hy
          | cons y0 y' => exact ⟨y0, y', rfl⟩
        have hpy : dot p.1 (y0 :: y') = p.2 := hsy p (hperm.symm.subset (List.mem_cons_self))
        have hy' : Sat (rest.map (elimRow p)) y' := by
          intro r' hr'
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          exact (elim_iff p r hp y0 y' hpy).mp (hsy r (hperm.symm.subset (List.mem_cons_of_mem _ hr)))
        have := ih _ hlen x' hx' y' (by simpa using hy) hy'
        subst this
        rw [dot_cons_right] at hpy
        congr 1
        field_simp
        linear_combination hpy
theorem gaussAux_none (n : ℕ) (rows : List (List F × F)) (hn : rows.length = n)
    (h : gaussAux n rows = none) :
    ∃ y : List F, y.length = n ∧ (∃ a ∈ y, a ≠ 0) ∧ ∀ r ∈ rows, dot r.1 y = 0 := by
  induction n generalizing rows with
  | zero => simp [gaussAux] at h
  | succ n ih =>
    simp only [gaussAux] at h
    split at h
    · rename_i hpiv
      refine ⟨1 :: List.replicate n 0, by simp, ⟨1, List.mem_cons_self, one_ne_zero⟩, ?_⟩
      intro r hr
      rw [dot_cons_right, extractPivot_none hpiv r hr, dot_replicate_zero]; ring
    · rename_i p rest hpiv
      obtain ⟨hp, hperm⟩ := extractPivot_some hpiv
      have hlen : (rest.map (elimRow p)).length = n := by
        have := hperm.length_eq; simp at this ⊢; omega
      split at h
      · rename_i hx'
        obtain ⟨y', hl, ⟨a, ha, ha0⟩, hk⟩ := ih _ hlen hx'
        refine ⟨(-(dot p.1.tail y') * (p.1.headD 0)⁻¹) :: y', by simp [hl],
          ⟨a, List.mem_cons_of_mem _ ha, ha0⟩, ?_⟩
        intro r hr
        rcases List.mem_cons.mp (hperm.subset hr) with rfl | hr'
        · rw [dot_cons_right]; field_simp; ring
        · have h1 := hk _ (List.mem_map_of_mem hr')
          rw [dot_elimRow] at h1
          rw [dot_cons_right]
          have : dot r.1.tail y' = r.1.headD 0 * (p.1.headD 0)⁻¹ * dot p.1.tail y' := by
            linear_combination h1
          rw [this]; field_simp; ring
      · simp at h
theorem gaussAux_kernel (n : ℕ) (rows : List (List F × F)) (hn : rows.length = n) (x : List F)
    (h : gaussAux n rows = some x) (y : List F) (hy : y.length = n)
    (hk : ∀ r ∈ rows, dot r.1 y = 0) : ∀ a ∈ y, a = 0 := by
  obtain ⟨hxl, hxs⟩ := gaussAux_sound n rows hn x h
  have hsum : pAdd x y = x := by
    apply gaussAux_unique n rows hn x h
    · rw [length_pAdd]; omega
    · intro r hr; rw [dot_pAdd_right, hxs r hr, hk r hr, add_zero]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := congrArg (fun l => l.getD i 0) hsum
  simp only [getD_pAdd] at this
  have h2 : y.getD i 0 = y[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [← h2]; linear_combination this
theorem mem_augRows (A : List (List F)) (b : List F) (r : List F × F) :
    r ∈ augRows A b ↔ ∃ i < A.length, r = (A.getD i [], b.getD i 0) := by
  simp [augRows, eq_comm]
theorem length_augRows (A : List (List F)) (b : List F) : (augRows A b).length = A.length := by
  simp [augRows]
theorem sat_augRows (A : List (List F)) (b y : List F) :
    Sat (augRows A b) y ↔ ∀ i < A.length, dot (A.getD i []) y = b.getD i 0 := by
  constructor
  · intro h i hi; exact h _ ((mem_augRows A b _).mpr ⟨i, hi, rfl⟩)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := (mem_augRows A b r).mp hr
    exact h i hi
theorem gaussSolve_sound {A : List (List F)} {b x : List F} (h : gaussSolve A b = some x) :
    x.length = A.length ∧ ∀ i < A.length, dot (A.getD i []) x = b.getD i 0 := by
  obtain ⟨h1, h2⟩ := gaussAux_sound _ _ (length_augRows A b) x h
  exact ⟨h1, (sat_augRows A b x).mp h2⟩
theorem gaussSolve_unique {A : List (List F)} {b x : List F} (h : gaussSolve A b = some x)
    (y : List F) (hy : y.length = A.length) (hs : ∀ i < A.length, dot (A.getD i []) y = b.getD i 0) :
    y = x :=
  gaussAux_unique _ _ (length_augRows A b) x h y hy ((sat_augRows A b y).mpr hs)
theorem gaussSolve_none {A : List (List F)} {b : List F} (h : gaussSolve A b = none) :
    ∃ y : List F, y.length = A.length ∧ (∃ a ∈ y, a ≠ 0) ∧
      ∀ i < A.length, dot (A.getD i []) y = 0 := by
  obtain ⟨y, h1, h2, h3⟩ := gaussAux_none _ _ (length_augRows A b) h
  refine ⟨y, h1, h2, fun i hi => h3 _ ((mem_augRows A b _).mpr ⟨i, hi, rfl⟩)⟩
theorem gaussSolve_eq_some_of {A : List (List F)} {b y : List F}
    (hker : ∀ z : List F, z.length = A.length → (∀ i < A.length, dot (A.getD i []) z = 0) →
      ∀ a ∈ z, a = 0)
    (hy : y.length = A.length) (hs : ∀ i < A.length, dot (A.getD i []) y = b.getD i 0) :
    gaussSolve A b = some y := by
  cases hg : gaussSolve A b with
  | none =>
    obtain ⟨z, hz, ⟨a, ha, ha0⟩, hk⟩ := gaussSolve_none hg
    exact absurd (hker z hz hk a ha) ha0
  | some x => rw [gaussSolve_unique hg y hy hs]
theorem gaussSolve_eq_none_of {A : List (List F)} (b : List F) (z : List F)
    (hz : z.length = A.length) (hnz : ∃ a ∈ z, a ≠ 0)
    (hk : ∀ i < A.length, dot (A.getD i []) z = 0) : gaussSolve A b = none := by
  cases hg : gaussSolve A b with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨a, ha, ha0⟩ := hnz
    exact ha0 (gaussAux_kernel _ _ (length_augRows A b) x hg z hz
      (fun r hr => by
        obtain ⟨i, hi, rfl⟩ := (mem_augRows A b r).mp hr
        exact hk i hi) a ha)
theorem gaussSolve_isSome_iff (A : List (List F)) (b : List F) :
    (gaussSolve A b).isSome ↔ ∀ z : List F, z.length = A.length →
      (∀ i < A.length, dot (A.getD i []) z = 0) → ∀ a ∈ z, a = 0 := by
  constructor
  · intro h z hz hk
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact gaussAux_kernel _ _ (length_augRows A b) x hx z hz
      (fun r hr => by
        obtain ⟨i, hi, rfl⟩ := (mem_augRows A b r).mp hr
        exact hk i hi)
  · intro hker
    cases hg : gaussSolve A b with
    | none =>
      obtain ⟨z, hz, ⟨a, ha, ha0⟩, hk⟩ := gaussSolve_none hg
      exact absurd (hker z hz hk a ha) ha0
    | some x => rfl
theorem toMat_mulVec (A : List (List F)) (v : Fin A.length → F) (i : Fin A.length) :
    (toMat A A.length *ᵥ v) i = dot (A.getD i []) (List.ofFn v) := by
  rw [dot_ofFn]; rfl
theorem kernel_iff_det (A : List (List F)) :
    (∀ z : List F, z.length = A.length → (∀ i < A.length, dot (A.getD i []) z = 0) →
      ∀ a ∈ z, a = 0) ↔ (toMat A A.length).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro hker ⟨v, hv0, hv⟩
    apply hv0
    have := hker (List.ofFn v) (by simp) (fun i hi => by
      rw [← toMat_mulVec A v ⟨i, hi⟩, hv]; rfl)
    funext j
    exact this (v j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro hno z hz hk a ha
    by_contra ha0
    apply hno
    refine ⟨toVec z A.length, ?_, ?_⟩
    · intro h0
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      apply ha0
      have := congrFun h0 ⟨i, hz ▸ hi⟩
      simpa [toVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
    · funext i
      rw [toMat_mulVec, ofFn_toVec z _ hz, hk i i.2]; rfl
theorem isNonsing_iff (A : List (List F)) : isNonsing A = true ↔ (toMat A A.length).det ≠ 0 := by
  rw [isNonsing, gaussSolve_isSome_iff, kernel_iff_det]
theorem gaussSolve_eq (A : List (List F)) (b : List F) :
    gaussSolve A b = if (toMat A A.length).det ≠ 0 then
      some (List.ofFn ((toMat A A.length)⁻¹ *ᵥ toVec b A.length)) else none := by
  split_ifs with hdet
  · apply gaussSolve_eq_some_of ((kernel_iff_det A).mpr hdet) (by simp)
    intro i hi
    rw [← toMat_mulVec A _ ⟨i, hi⟩, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    rfl
  · cases hg : gaussSolve A b with
    | none => rfl
    | some x =>
      exfalso; apply hdet
      exact (kernel_iff_det A).mp ((gaussSolve_isSome_iff A b).mp (by simp [hg]))
theorem gaussSolve_isSome_iff_det (A : List (List F)) (b : List F) :
    (gaussSolve A b).isSome ↔ (toMat A A.length).det ≠ 0 := by
  rw [gaussSolve_isSome_iff, kernel_iff_det]
theorem gaussSolve_mulVec {A : List (List F)} {b x : List F} (h : gaussSolve A b = some x) :
    x.length = A.length ∧ toMat A A.length *ᵥ toVec x A.length = toVec b A.length := by
  obtain ⟨h1, h2⟩ := gaussSolve_sound h
  refine ⟨h1, ?_⟩
  funext i
  rw [toMat_mulVec, ofFn_toVec x _ h1, h2 i i.2]; rfl
end HypRecov.LA

end
section
open Polynomial
namespace HypRecov.LA
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type} [Field F] [DecidableEq F]
def powList (a : F) (u : ℕ) : List F := (List.range u).map (fun j => a ^ j)
def ratRow (u : ℕ) (pt : F × F) : List F × F :=
  (pScale (-pt.2) (powList pt.1 u) ++ powList pt.1 u, pt.2 * pt.1 ^ u)
def ratRecon (u : ℕ) (pts : List (F × F)) : Option (List F) :=
  if pts.length < 2 * u then none else
    let rows := (pts.take (2 * u)).map (ratRow u)
    (gaussSolve (rows.map Prod.fst) (rows.map Prod.snd)).map (fun x => x.take u ++ [1])
def rootsAmong (P : List F) (cands : List F) : List F := cands.filter (fun c => pEval P c = 0)
theorem length_powList (a : F) (u : ℕ) : (powList a u).length = u := by simp [powList]
theorem powList_succ (a : F) (u : ℕ) : powList a (u + 1) = 1 :: pScale a (powList a u) := by
  simp [powList, List.range_succ_eq_map, pScale, pow_succ, mul_comm]
theorem dot_powList (a : F) (u : ℕ) (c : List F) (hc : c.length ≤ u) :
    dot (powList a u) c = (toPoly c).eval a := by
  induction c generalizing u with
  | nil => simp
  | cons c0 c ih =>
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by simp at hc; omega⟩
    rw [powList_succ, dot_cons_cons, dot_pScale, ih u' (by simp at hc; omega)]
    simp
theorem dot_append (l1 l2 y : List F) :
    dot (l1 ++ l2) y = dot l1 (y.take l1.length) + dot l2 (y.drop l1.length) := by
  induction l1 generalizing y with
  | nil => simp
  | cons a l1 ih =>
    cases y with
    | nil => simp
    | cons c y => simp only [List.cons_append, dot_cons_cons, ih, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons]; ring
theorem toPoly_append (l1 l2 : List F) :
    toPoly (l1 ++ l2) = toPoly l1 + X ^ l1.length * toPoly l2 := by
  induction l1 with
  | nil => simp
  | cons a l1 ih => simp [ih, pow_succ]; ring
theorem eq_zero_of_toPoly_eq_zero {l : List F} (h : toPoly l = 0) : ∀ a ∈ l, a = 0 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := coeff_toPoly l i
  rw [h, coeff_zero, List.getD_eq_getElem _ _ hi] at this
  exact this.symm
theorem natDegree_toPoly_lt {l : List F} {u : ℕ} (hl : l.length ≤ u) (hu : 0 < u) :
    (toPoly l).natDegree < u := by
  have := natDegree_toPoly_le l; omega
theorem dot_ratRow (u : ℕ) (pt : F × F) (y : List F) (hy : y.length = 2 * u) :
    dot (ratRow u pt).1 y =
      -pt.2 * (toPoly (y.take u)).eval pt.1 + (toPoly (y.drop u)).eval pt.1 := by
  simp only [ratRow]
  rw [dot_append, length_pScale, length_powList, dot_pScale,
    dot_powList _ _ _ (by simp only [List.length_take]; omega),
    dot_powList _ _ _ (by simp only [List.length_drop]; omega)]
theorem eval_derivative_fromRoots (zs : List F) (a : F) (ha : a ∉ zs) :
    (derivative (zs.map (fun z => X - C z)).prod).eval a =
      (zs.map (fun z => (a - z)⁻¹)).sum * ((zs.map (fun z => X - C z)).prod).eval a := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.mem_cons, not_or] at ha
    have hz : a - z ≠ 0 := sub_ne_zero.mpr ha.1
    simp only [List.map_cons, List.prod_cons, List.sum_cons, derivative_mul, derivative_sub,
      derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      ih ha.2]
    field_simp
theorem eval_derivative_fromRoots_ne_zero (zs : List F) (hzs : zs.Nodup) (z : F) (hz : z ∈ zs) :
    (derivative (zs.map (fun z => X - C z)).prod).eval z ≠ 0 := by
  induction zs with
  | nil => simp at hz
  | cons w zs ih =>
    rw [List.nodup_cons] at hzs
    simp only [List.map_cons, List.prod_cons, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp only [sub_self, zero_mul, add_zero]
      rw [Ne, eval_fromRoots_eq_zero_iff]; exact hzs.1
    · have h1 : ((zs.map (fun z => X - C z)).prod).eval z = 0 :=
        (eval_fromRoots_eq_zero_iff zs z).mpr hz'
      rw [h1, zero_add]
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hzs.1 (h ▸ hz'))
      exact mul_ne_zero hzw (ih hzs.2 hz')
theorem getD_ofLT {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) :
    l.getD i d = l[i] := List.getD_eq_getElem _ _ h
theorem ratRecon_spec (u : ℕ) (pts : List (F × F)) (zs : List F) (hzs : zs.Nodup)
    (hu : zs.length = u) (hlen : 2 * u ≤ pts.length)
    (hdist : ((pts.take (2 * u)).map Prod.fst).Nodup)
    (hval : ∀ p ∈ pts.take (2 * u), p.1 ∉ zs ∧ p.2 = (zs.map (fun z => (p.1 - z)⁻¹)).sum) :
    ratRecon u pts = some (pFromRoots zs) := by
  set PX : F[X] := (zs.map (fun z => X - C z)).prod with hPX
  set ℓ := pFromRoots zs with hℓ
  have hℓlen : ℓ.length = u + 1 := by rw [hℓ, length_pFromRoots, hu]
  have hℓeq : ℓ = ℓ.take u ++ [1] := by rw [hℓ, ← hu]; exact pFromRoots_eq_take_append zs
  have hPXℓ : toPoly ℓ = PX := toPoly_pFromRoots zs
  have hPXmon : PX.Monic := fromRoots_monic zs
  have hPXdeg : PX.natDegree = u := by rw [hPX, natDegree_fromRoots, hu]
  set pts' := pts.take (2 * u) with hpts'
  have hpts'len : pts'.length = 2 * u := by rw [hpts', List.length_take]; omega
  set rows := pts'.map (ratRow u) with hrows
  set A := rows.map Prod.fst with hA
  set B := rows.map Prod.snd with hB
  have hAlen : A.length = 2 * u := by simp [hA, hrows, hpts'len]
  have hArow : ∀ i (hi : i < 2 * u), A.getD i [] = (ratRow u (pts'[i]'(by omega))).1 := by
    intro i hi
    rw [getD_ofLT _ _ _ (by omega)]; simp [hA, hrows]
  have hBrow : ∀ i (hi : i < 2 * u), B.getD i 0 = (ratRow u (pts'[i]'(by omega))).2 := by
    intro i hi
    rw [getD_ofLT _ _ _ (by simp [hB, hrows]; omega)]; simp [hB, hrows]
  have hmem : ∀ i (hi : i < 2 * u), pts'[i]'(by omega) ∈ pts' := fun i hi => List.getElem_mem _
  set ystar := ℓ.take u ++ pDeriv ℓ with hystar
  have hderlen : (pDeriv ℓ).length = u := by rw [length_pDeriv, hℓlen]; rfl
  have hystarlen : ystar.length = 2 * u := by
    rw [hystar, List.length_append, hderlen, List.length_take, hℓlen]; omega
  have htake : ystar.take u = ℓ.take u := by
    rw [hystar, List.take_append_of_le_length (by simp [hℓlen])]
    simp [hℓlen]
  have hdrop : ystar.drop u = pDeriv ℓ := by
    rw [hystar, List.drop_append_of_le_length (by simp [hℓlen])]
    simp [hℓlen]
  have hPXsplit : PX = toPoly (ℓ.take u) + X ^ u := by
    rw [← hPXℓ]; conv_lhs => rw [hℓeq]
    rw [toPoly_append]; simp [hℓlen]
  have hker : ∀ z : List F, z.length = A.length → (∀ i < A.length, dot (A.getD i []) z = 0) →
      ∀ a ∈ z, a = 0 := by
    intro z hz hk
    rw [hAlen] at hz
    rcases Nat.eq_zero_or_pos u with hu0 | hupos
    · subst hu0; simp at hz; simp [hz]
    set P0 := toPoly (z.take u) with hP0
    set N0 := toPoly (z.drop u) with hN0
    have hP0deg : P0.natDegree < u := natDegree_toPoly_lt (by simp only [List.length_take]; omega) hupos
    have hN0deg : N0.natDegree < u := natDegree_toPoly_lt (by simp only [List.length_drop]; omega) hupos
    have heq : ∀ i (hi : i < 2 * u), N0.eval (pts'[i]'(by omega)).1 =
        (pts'[i]'(by omega)).2 * P0.eval (pts'[i]'(by omega)).1 := by
      intro i hi
      have := hk i (by omega)
      rw [hArow i hi, dot_ratRow u _ z hz] at this
      linear_combination this
    set Q := N0 * PX - derivative PX * P0 with hQ
    have hQ0 : Q = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (pts'.map Prod.fst).toFinset
      · intro a ha
        rw [List.mem_toFinset, List.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hi' : i < 2 * u := by omega
        obtain ⟨hnot, hb⟩ := hval _ (hmem i hi')
        rw [hQ, eval_sub, eval_mul, eval_mul, heq i hi', hPX,
          eval_derivative_fromRoots zs _ hnot, ← hb]
        ring
      · rw [List.toFinset_card_of_nodup hdist, List.length_map, hpts'len]
        refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (natDegree_mul_le).trans_lt ?_; omega
        · refine (natDegree_mul_le).trans_lt ?_
          have := natDegree_derivative_le PX; omega
    have hP0z : P0 = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P0 zs.toFinset
      · intro w hw
        rw [List.mem_toFinset] at hw
        have h1 := congrArg (eval w) hQ0
        rw [hQ, eval_sub, eval_mul, eval_mul, eval_zero] at h1
        have hPXw : PX.eval w = 0 := (eval_fromRoots_eq_zero_iff zs w).mpr hw
        rw [hPXw, mul_zero, zero_sub, neg_eq_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (eval_derivative_fromRoots_ne_zero zs hzs w hw)
      · rw [List.toFinset_card_of_nodup hzs, hu]; exact hP0deg
    have hN0z : N0 = 0 := by
      have hQ0' : N0 * PX - derivative PX * P0 = 0 := hQ0
      rw [hP0z, mul_zero, sub_zero] at hQ0'
      have hQ0 := hQ0'
      exact (mul_eq_zero.mp hQ0).resolve_right hPXmon.ne_zero
    intro a ha
    rw [← List.take_append_drop u z, List.mem_append] at ha
    rcases ha with ha | ha
    · exact eq_zero_of_toPoly_eq_zero hP0z a ha
    · exact eq_zero_of_toPoly_eq_zero hN0z a ha
  have hsol : ∀ i < A.length, dot (A.getD i []) ystar = B.getD i 0 := by
    intro i hi
    rw [hAlen] at hi
    rw [hArow i hi, hBrow i hi, dot_ratRow u _ ystar hystarlen, htake, hdrop, toPoly_pDeriv, hPXℓ]
    obtain ⟨hnot, hb⟩ := hval _ (hmem i hi)
    simp only [ratRow]
    rw [eval_derivative_fromRoots zs _ hnot, ← hb, ← hPX, hPXsplit]
    simp only [eval_add, eval_pow, eval_X]
    ring
  have hgs : gaussSolve A B = some ystar :=
    gaussSolve_eq_some_of hker (by rw [hystarlen, hAlen]) hsol
  unfold ratRecon
  rw [if_neg (by omega)]
  simp only
  rw [← hpts', ← hrows, ← hA, ← hB, hgs, Option.map_some, htake, ← hℓeq]
theorem ratRecon_toPoly (u : ℕ) (pts : List (F × F)) (zs : List F) (hzs : zs.Nodup)
    (hu : zs.length = u) (hlen : 2 * u ≤ pts.length)
    (hdist : ((pts.take (2 * u)).map Prod.fst).Nodup)
    (hval : ∀ p ∈ pts.take (2 * u), p.1 ∉ zs ∧ p.2 = (zs.map (fun z => (p.1 - z)⁻¹)).sum) :
    ∃ P, ratRecon u pts = some P ∧ toPoly P = (zs.map (fun z => X - C z)).prod :=
  ⟨_, ratRecon_spec u pts zs hzs hu hlen hdist hval, toPoly_pFromRoots zs⟩
theorem ratRecon_finset (u : ℕ) (pts : List (F × F)) (S : Finset F) (hu : S.card = u)
    (hlen : 2 * u ≤ pts.length)
    (hdist : ((pts.take (2 * u)).map Prod.fst).Nodup)
    (hval : ∀ p ∈ pts.take (2 * u), p.1 ∉ S ∧ p.2 = ∑ z ∈ S, (p.1 - z)⁻¹) :
    ∃ P, ratRecon u pts = some P ∧ toPoly P = ∏ z ∈ S, (X - C z) := by
  obtain ⟨P, h1, h2⟩ := ratRecon_toPoly u pts S.toList (Finset.nodup_toList S)
    (by rw [Finset.length_toList, hu]) hlen hdist
    (fun p hp => ⟨by simpa using (hval p hp).1, by rw [Finset.sum_map_toList]; exact (hval p hp).2⟩)
  exact ⟨P, h1, by rw [h2, Finset.prod_map_toList]⟩
theorem mem_rootsAmong (P cands : List F) (c : F) :
    c ∈ rootsAmong P cands ↔ c ∈ cands ∧ (toPoly P).eval c = 0 := by
  simp [rootsAmong, pEval_eq]
theorem mem_rootsAmong_fromRoots (zs cands : List F) (c : F) :
    c ∈ rootsAmong (pFromRoots zs) cands ↔ c ∈ cands ∧ c ∈ zs := by
  rw [mem_rootsAmong, toPoly_pFromRoots, eval_fromRoots_eq_zero_iff]
theorem rootsAmong_fromRoots_perm (zs cands : List F) (hzs : zs.Nodup) (hc : cands.Nodup)
    (hsub : zs ⊆ cands) : (rootsAmong (pFromRoots zs) cands).Perm zs := by
  rw [List.perm_ext_iff_of_nodup (by unfold rootsAmong; exact hc.filter _) hzs]
  intro c
  rw [mem_rootsAmong_fromRoots]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
theorem rootsAmong_fromRoots_toFinset (zs cands : List F) (hsub : zs ⊆ cands) :
    (rootsAmong (pFromRoots zs) cands).toFinset = zs.toFinset := by
  ext c
  simp only [List.mem_toFinset, mem_rootsAmong_fromRoots]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
theorem length_rootsAmong_le (P cands : List F) : (rootsAmong P cands).length ≤ cands.length :=
  List.length_filter_le _ _
theorem length_ratRecon {u : ℕ} {pts : List (F × F)} {P : List F} (h : ratRecon u pts = some P) :
    P.length = u + 1 := by
  unfold ratRecon at h
  split_ifs at h with hl
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have := (gaussSolve_sound hx).1
  simp only [List.length_map, List.length_take] at this
  simp [this]; omega
end HypRecov.LA

end
section
open Polynomial Matrix
namespace HypRecov.LA
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type} [Field F] [DecidableEq F]
def vandMat (xs : List F) : List (List F) := (List.range xs.length).map fun i => xs.map (· ^ i)
def hankelMat (s : List F) (m : ℕ) : List (List F) :=
  (List.range m).map fun i => (List.range m).map fun j => s.getD (i + j) 0
def hankelRhs (s : List F) (m : ℕ) : List F := (List.range m).map fun i => -(s.getD (m + i) 0)
def connTry (s : List F) (m : ℕ) : Option (List F) :=
  (gaussSolve (hankelMat s m) (hankelRhs s m)).map (· ++ [1])
def connAux (s : List F) : ℕ → Option (List F)
  | 0 => connTry s 0
  | m + 1 =>
    match connTry s (m + 1) with
    | some r => some r
    | none => connAux s m
def connPoly (K : ℕ) (s : List F) : Option (List F) := connAux s K
theorem dot_eq_sum (r z : List F) (n : ℕ) (hz : z.length = n) :
    dot r z = ∑ k : Fin n, r.getD k 0 * z.getD k 0 := by
  conv_lhs => rw [← ofFn_getD z n hz]
  rw [dot_ofFn]
theorem eval_toPoly_eq_sum (z : List F) (n : ℕ) (hz : z.length = n) (a : F) :
    (toPoly z).eval a = ∑ k : Fin n, z.getD k 0 * a ^ (k : ℕ) := by
  rw [← dot_powList a n z (by omega), dot_eq_sum _ _ n hz]
  apply Finset.sum_congr rfl
  intro k _
  rw [List.getD_eq_getElem _ _ (by simp [length_powList])]
  simp [powList, mul_comm]
theorem getD_ofFn {m : ℕ} (f : Fin m → F) (j : Fin m) : (List.ofFn f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem vandermonde_kernel {t : ℕ} (x : Fin t → F) (hx : Function.Injective x) (w : Fin t → F)
    (h : ∀ i < t, ∑ j, w j * x j ^ i = 0) : w = 0 := by
  have hdet : ((vandermonde x)ᵀ).det ≠ 0 := by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.mpr hx
  apply eq_zero_of_mulVec_eq_zero hdet
  funext i
  simp only [mulVec, dotProduct, transpose_apply, vandermonde_apply, Pi.zero_apply]
  rw [← h i i.2]
  apply Finset.sum_congr rfl; intro j _; ring
theorem vandMat_getD {m : ℕ} (x : Fin m → F) (i : ℕ) (hi : i < m) (j : Fin m) :
    ((vandMat (List.ofFn x)).getD i []).getD j 0 = x j ^ i := by
  have hrow : (vandMat (List.ofFn x)).getD i [] = (List.ofFn x).map (· ^ i) := by
    rw [List.getD_eq_getElem _ _ (by simp [vandMat]; omega)]; simp [vandMat]
  rw [hrow, List.getD_eq_getElem _ _ (by simp)]; simp
theorem gaussSolve_vandMat {m : ℕ} (x c : Fin m → F) (hx : Function.Injective x) (s : List F)
    (hs : ∀ i < m, s.getD i 0 = ∑ j, c j * x j ^ i) :
    gaussSolve (vandMat (List.ofFn x)) s = some (List.ofFn c) := by
  have hlen : (vandMat (List.ofFn x)).length = m := by simp [vandMat]
  apply gaussSolve_eq_some_of
  · intro z hz hk a ha
    rw [hlen] at hz
    have hw := vandermonde_kernel x hx (fun j => z.getD j 0) (fun i hi => by
      have := hk i (by omega)
      rw [dot_eq_sum _ _ m hz] at this
      refine Eq.trans ?_ this
      apply Finset.sum_congr rfl; intro j _
      rw [vandMat_getD x i hi]; ring)
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem ha
    have := congrFun hw ⟨k, by omega⟩
    simp only [Pi.zero_apply] at this
    rwa [List.getD_eq_getElem _ _ hk'] at this
  · simp [hlen]
  · intro i hi
    rw [hlen] at hi
    rw [dot_ofFn, hs i hi]
    apply Finset.sum_congr rfl; intro j _
    rw [vandMat_getD x i hi]; ring
section Hankel
variable {t K : ℕ} (x c : Fin t → F) (s : List F)
theorem hankelMat_length (m : ℕ) : (hankelMat s m).length = m := by simp [hankelMat]
theorem hankelMat_getD (m i : ℕ) (hi : i < m) (k : ℕ) (hk : k < m) :
    ((hankelMat s m).getD i []).getD k 0 = s.getD (i + k) 0 := by
  have hrow : (hankelMat s m).getD i [] = (List.range m).map fun j => s.getD (i + j) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hankelMat]; omega)]; simp [hankelMat]
  rw [hrow, List.getD_eq_getElem _ _ (by simp; omega)]; simp
theorem hankelRhs_getD (m i : ℕ) (hi : i < m) : (hankelRhs s m).getD i 0 = -(s.getD (m + i) 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [hankelRhs]; omega)]
  simp [hankelRhs]
theorem hankel_dot (hs : ∀ i < 2 * K, s.getD i 0 = ∑ j, c j * x j ^ i) (m : ℕ) (hm : m ≤ K)
    (i : ℕ) (hi : i < m) (z : List F) (hz : z.length = m) :
    dot ((hankelMat s m).getD i []) z = ∑ j, c j * x j ^ i * (toPoly z).eval (x j) := by
  rw [dot_eq_sum _ _ m hz]
  simp_rw [eval_toPoly_eq_sum z m hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [hankelMat_getD s m i hi k k.2, hs (i + k) (by omega), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [pow_add]; ring
variable (hx : Function.Injective x) (hc : ∀ j, c j ≠ 0)
  (hs : ∀ i < 2 * K, s.getD i 0 = ∑ j, c j * x j ^ i)
include hx hc hs
theorem hankel_singular (m : ℕ) (htm : t < m) (hmK : m ≤ K) (b : List F) :
    gaussSolve (hankelMat s m) b = none := by
  set ℓ := pFromRoots (List.ofFn x) with hℓ
  have hℓlen : ℓ.length = t + 1 := by rw [hℓ, length_pFromRoots, List.length_ofFn]
  set z := ℓ ++ List.replicate (m - (t + 1)) 0 with hz
  have hzlen : z.length = m := by simp [hz, hℓlen]; omega
  have hzpoly : toPoly z = toPoly ℓ := by
    rw [hz, toPoly_append]
    have : toPoly (List.replicate (m - (t + 1)) (0 : F)) = 0 := by
      rw [← toPoly_nil]; apply toPoly_ext; intro i
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
    rw [this, mul_zero, add_zero]
  apply gaussSolve_eq_none_of b z (by rw [hzlen, hankelMat_length])
  · refine ⟨1, ?_, one_ne_zero⟩
    rw [hz, hℓ, pFromRoots_eq_take_append]
    simp
  · intro i hi
    rw [hankelMat_length] at hi
    rw [hankel_dot x c s hs m hmK i hi z hzlen, hzpoly, hℓ, toPoly_pFromRoots]
    apply Finset.sum_eq_zero; intro j _
    rw [(eval_fromRoots_eq_zero_iff _ _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩), mul_zero]
theorem hankel_solve (htK : t ≤ K) :
    gaussSolve (hankelMat s t) (hankelRhs s t) = some ((pFromRoots (List.ofFn x)).take t) := by
  set ℓ := pFromRoots (List.ofFn x) with hℓ
  have hℓlen : ℓ.length = t + 1 := by rw [hℓ, length_pFromRoots, List.length_ofFn]
  have hℓeq : ℓ = ℓ.take t ++ [1] := by
    have := pFromRoots_eq_take_append (List.ofFn x); rwa [List.length_ofFn] at this
  have hlamlen : (ℓ.take t).length = t := by simp [hℓlen]
  apply gaussSolve_eq_some_of
  · intro z hz hk a ha
    rw [hankelMat_length] at hz
    have hw := vandermonde_kernel x hx (fun j => c j * (toPoly z).eval (x j)) (fun i hi => by
      have := hk i (by rw [hankelMat_length]; exact hi)
      rw [hankel_dot x c s hs t htK i hi z hz] at this
      refine Eq.trans ?_ this
      apply Finset.sum_congr rfl; intro j _; ring)
    have hroots : ∀ j, (toPoly z).eval (x j) = 0 := by
      intro j
      have := congrFun hw j
      simp only [Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (hc j)
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0; simp [List.length_eq_zero_iff.mp hz] at ha
    have hQ : toPoly z = 0 :=
      eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx hroots
        (by rw [Fintype.card_fin]; exact natDegree_toPoly_lt (by omega) htpos)
    exact eq_zero_of_toPoly_eq_zero hQ a ha
  · rw [hlamlen, hankelMat_length]
  · intro i hi
    rw [hankelMat_length] at hi
    rw [hankel_dot x c s hs t htK i hi _ hlamlen, hankelRhs_getD s t i hi, hs (t + i) (by omega),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hroot : (toPoly ℓ).eval (x j) = 0 := by
      rw [hℓ, toPoly_pFromRoots]
      exact (eval_fromRoots_eq_zero_iff _ _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hsplit : toPoly ℓ = toPoly (ℓ.take t) + X ^ t := by
      conv_lhs => rw [hℓeq]
      rw [toPoly_append, hlamlen]; simp
    rw [hsplit, eval_add, eval_pow, eval_X] at hroot
    rw [show (toPoly (ℓ.take t)).eval (x j) = - x j ^ t by linear_combination hroot]
    ring
theorem connTry_t (htK : t ≤ K) : connTry s t = some (pFromRoots (List.ofFn x)) := by
  rw [connTry, hankel_solve x c s hx hc hs htK, Option.map_some]
  congr 1
  have := pFromRoots_eq_take_append (List.ofFn x); rw [List.length_ofFn] at this
  exact this.symm
theorem connTry_none (m : ℕ) (htm : t < m) (hmK : m ≤ K) : connTry s m = none := by
  rw [connTry, hankel_singular x c s hx hc hs m htm hmK, Option.map_none]
theorem connAux_spec (htK : t ≤ K) (m : ℕ) (htm : t ≤ m) (hmK : m ≤ K) :
    connAux s m = some (pFromRoots (List.ofFn x)) := by
  induction m with
  | zero =>
    have : t = 0 := by omega
    subst this
    simp only [connAux]
    exact connTry_t x c s hx hc hs htK
  | succ m ih =>
    simp only [connAux]
    rcases Nat.lt_or_ge t (m + 1) with h | h
    · rw [connTry_none x c s hx hc hs (m + 1) h hmK]
      exact ih (by omega) (by omega)
    · have : t = m + 1 := by omega
      subst this
      rw [connTry_t x c s hx hc hs htK]
theorem connPoly_spec (htK : t ≤ K) : connPoly K s = some (pFromRoots (List.ofFn x)) :=
  connAux_spec x c s hx hc hs htK K htK le_rfl
theorem connPoly_toPoly (htK : t ≤ K) :
    ∃ P, connPoly K s = some P ∧ toPoly P = ∏ j, (X - C (x j)) := by
  refine ⟨_, connPoly_spec x c s hx hc hs htK, ?_⟩
  rw [toPoly_pFromRoots, List.map_ofFn, List.prod_ofFn]
  rfl
end Hankel
theorem length_connAux (s : List F) (m : ℕ) (P : List F) (h : connAux s m = some P) :
    P.length ≤ m + 1 := by
  induction m with
  | zero =>
    simp only [connAux, connTry] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    have := (gaussSolve_sound hx).1
    simp [hankelMat_length] at this; simp [this]
  | succ m ih =>
    simp only [connAux] at h
    split at h
    · rename_i r hr
      simp only [Option.some.injEq] at h; subst h
      simp only [connTry] at hr
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hr
      have := (gaussSolve_sound hx).1
      simp [hankelMat_length] at this; simp [this]
    · have := ih h; omega
theorem length_connPoly (K : ℕ) (s P : List F) (h : connPoly K s = some P) : P.length ≤ K + 1 :=
  length_connAux s K P h
end HypRecov.LA

end
section
namespace HypRecov.SYN
open HypRecov.LA HypRecov.GF
section Generic
variable {K : Type} [Field K] [DecidableEq K]
def trStep (f : List K) (st : List K × List K) : List K × List K :=
  (pAdd st.1 st.2, pMod (pMul st.2 st.2) f)
def trMod (D : ℕ) (f : List K) (b : K) : List K :=
  ((List.range D).foldl (fun st _ => trStep f st) ([], pMod [0, b] f)).1
def splitOne (D : ℕ) (b : K) (f : List K) : List (List K) :=
  let h := pGcd f (trMod D f b)
  let q := pDiv f h
  (if pDeg h = 0 then [] else [h]) ++ (if pDeg q = 0 then [] else [q])
def splitAll (D : ℕ) (bs : List K) (P : List K) : List (List K) :=
  bs.foldl (fun fs b => fs.flatMap (splitOne D b)) (if pDeg P = 0 then [] else [P])
def linRoot (g : List K) : K := -(g.getD 0 0) / (g.getD 1 0)
def rootsTr (D : ℕ) (bs : List K) (P : List K) : Option (List K) :=
  let fs := splitAll D bs P
  if fs.all (fun g => pDeg g == 1) then some (fs.map linRoot) else none
def outerDec (lamF : ℕ → List K → Option (List K)) (coefF : ℕ → List K → List K → K → K)
    (D : ℕ) (bs : List K) (dec : K → Option (List ℕ)) (lab : List ℕ → K) (r Kb : ℕ)
    (S : List K) : Option (List (List ℕ × K)) := do
  let lam ← lamF Kb S
  let ws ← rootsTr D bs (pMonic lam)
  let zs := ws.map (·⁻¹)
  let cs := zs.map (coefF Kb S lam)
  let es ← zs.mapM dec
  let L := es.zip cs
  if decide (L.length ≤ Kb) && decide (L.map Prod.fst).Nodup && L.all (fun p => p.1.length == r) &&
      (List.range (2 * Kb)).all (fun j => S.getD j 0 == (L.map fun p => p.2 * lab p.1 ^ j).sum)
  then some L else none
end Generic
structure LabelData (E K : Type) [Field E] [Field K] where
  β : ℕ → E
  ι : E →+* K
  ζ : K
  coord : K → ℕ → E
namespace LabelData
variable {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K] (L : LabelData E K)
def gam (r v : ℕ) : K := ((List.range (2 * r)).map fun j => L.ι (L.β v ^ j) * L.ζ ^ j).sum
def alphaL (r : ℕ) (T : List ℕ) : K := (T.map (L.gam r)).sum
def innerDec (n r : ℕ) (x : K) : Option (List ℕ) := do
  let P ← connPoly r ((List.range (2 * r)).map (L.coord x))
  let T := (List.range n).filter (fun v => decide (pEval P (L.β v) = 0))
  if decide (T.length ≤ r) && L.alphaL r T == x then some T else none
def fcValL (r v j : ℕ) (C : List ℕ) : K :=
  if v ∈ C then L.gam r v * L.alphaL r C ^ (j + 1) + L.gam r v ^ 2 * L.alphaL r C ^ j else 0
def fullCutDec (lamF : ℕ → List K → Option (List K)) (coefF : ℕ → List K → List K → K → K)
    (n r Kb D : ℕ) (bs : List K) (R : ℕ → ℕ → K) (S : List ℕ) :
    Option (List (List ℕ)) := do
  let Sv := (List.range n).filter (fun v => decide (v ∈ S))
  let T := (List.range (2 * Kb)).map (fun j => (Sv.map (fun v => R v j)).sum)
  let M ← outerDec lamF coefF D bs (L.innerDec n r) (L.alphaL r) r Kb T
  if M.all (fun p => p.1.any (fun v => decide (v ∈ S)) && p.1.any (fun v => decide (v ∉ S)) &&
      p.2 == L.alphaL r (p.1.filter (fun v => decide (v ∈ S))) *
        L.alphaL r (p.1.filter (fun v => decide (v ∉ S))))
  then some ((M.map Prod.fst).mergeSort (fun a b => decide (a ≤ b))) else none
end LabelData
def levA (n : ℕ) : ℕ := gfLevel (Nat.log2 n + 1)
def levB (n r : ℕ) : ℕ := levA n + gfLevel (4 * r)
theorem levA_le_levB (n r : ℕ) : levA n ≤ levB n r := Nat.le_add_right _ _
def gLD (n r : ℕ) : LabelData (G (levA n)) (G (levB n r)) where
  β := gBeta (levA n)
  ι := gIota (levA n) (levB n r) (levA_le_levB n r)
  ζ := gRoot (levB n r)
  coord := gCoord (levA n) (levB n r)
def gBasis (n r : ℕ) : List (G (levB n r)) := (List.range (d (levB n r))).map (gRoot (levB n r) ^ ·)
def gInnerDec (n r : ℕ) (x : G (levB n r)) : Option (List ℕ) := (gLD n r).innerDec n r x
end HypRecov.SYN

end
section
namespace HypRecov.SYN
open HypRecov.LA Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [DecidableEq K]
noncomputable def prodL (B : List K) : K[X] := (B.map fun z => X - C z).prod
theorem prodL_monic (B : List K) : (prodL B).Monic := fromRoots_monic B
theorem prodL_ne_zero (B : List K) : prodL B ≠ 0 := (prodL_monic B).ne_zero
theorem natDegree_prodL (B : List K) : (prodL B).natDegree = B.length := natDegree_fromRoots B
theorem prodL_eq_multiset (B : List K) :
    prodL B = (((B : Multiset K)).map fun z => X - C z).prod := by
  rw [prodL, Multiset.map_coe, Multiset.prod_coe]
theorem roots_prodL (B : List K) : (prodL B).roots = (B : Multiset K) := by
  rw [prodL_eq_multiset, roots_multiset_prod_X_sub_C]
theorem prodL_perm {B B' : List K} (h : B.Perm B') : prodL B = prodL B' :=
  (h.map _).prod_eq
theorem prodL_filter (B : List K) (p : K → Bool) :
    prodL B = prodL (B.filter p) * prodL (B.filter fun z => !p z) := by
  rw [← prodL_perm (List.filter_append_perm p B), prodL, List.map_append, List.prod_append]; rfl
theorem eval_mod_of_root {p f : K[X]} {z : K} (hz : f.eval z = 0) : (p % f).eval z = p.eval z := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, hz, zero_mul, sub_zero]
theorem dvd_prodL_eq (B : List K) (hB : B.Nodup) (h : K[X]) (hm : h.Monic) (hd : h ∣ prodL B) :
    h = prodL (B.filter fun z => decide (h.eval z = 0)) := by
  obtain ⟨w, hw⟩ := hd
  have hf0 := prodL_ne_zero B
  have hh0 : h ≠ 0 := hm.ne_zero
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact hf0 hw
  have hroots : (prodL B).roots = h.roots + w.roots := by rw [hw, roots_mul (hw ▸ hf0)]
  have hdeg : (prodL B).natDegree = h.natDegree + w.natDegree := by rw [hw, natDegree_mul hh0 hw0]
  have h1 := card_roots' h
  have h2 := card_roots' w
  have hcardf : Multiset.card (prodL B).roots = (prodL B).natDegree := by
    rw [roots_prodL, natDegree_prodL, Multiset.coe_card]
  rw [hroots, Multiset.card_add] at hcardf
  have hcard : Multiset.card h.roots = h.natDegree := by omega
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hm.leadingCoeff, C_1, one_mul] at hprod
  have hnd : h.roots.Nodup := by
    have hle : h.roots ≤ (prodL B).roots := by rw [hroots]; exact Multiset.le_add_right _ _
    rw [roots_prodL] at hle
    exact Multiset.nodup_of_le hle (Multiset.coe_nodup.mpr hB)
  have heq : h.roots = ((B.filter fun z => decide (h.eval z = 0) : List K) : Multiset K) := by
    refine (Multiset.Nodup.ext hnd (Multiset.coe_nodup.mpr (hB.filter _))).mpr ?_
    intro z
    rw [Multiset.mem_coe, List.mem_filter, mem_roots hh0, IsRoot.def, decide_eq_true_iff]
    constructor
    · intro hz
      refine ⟨?_, hz⟩
      have : (prodL B).eval z = 0 := by rw [hw, eval_mul, hz, zero_mul]
      have hz' : z ∈ (prodL B).roots := (mem_roots hf0).mpr this
      rwa [roots_prodL, Multiset.mem_coe] at hz'
    · exact fun h => h.2
  conv_lhs => rw [← hprod, heq]
  rw [prodL_eq_multiset]
theorem trFold_eval (f : List K) (b z : K) (hz : (toPoly f).eval z = 0) (i : ℕ) :
    (toPoly ((List.range i).foldl (fun st _ => trStep f st) ([], pMod [0, b] f)).1).eval z =
        ∑ ℓ ∈ Finset.range i, (b * z) ^ (2 ^ ℓ) ∧
      (toPoly ((List.range i).foldl (fun st _ => trStep f st) ([], pMod [0, b] f)).2).eval z =
        (b * z) ^ (2 ^ i) := by
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [List.range_zero, List.foldl_nil, toPoly_pMod]
    rw [eval_mod_of_root hz]
    simp only [toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero,
      zero_add, pow_zero, pow_one]
    ring
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range i).foldl (fun st _ => trStep f st) ([], pMod [0, b] f) = st at ih ⊢
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [trStep, toPoly_pAdd, eval_add, ih1, ih2, Finset.sum_range_succ]
    · simp only [trStep, toPoly_pMod, toPoly_pMul]
      rw [eval_mod_of_root hz, eval_mul, ih2, ← pow_add]
      congr 1
      rw [pow_succ]; ring
theorem trMod_eval (D : ℕ) (f : List K) (b z : K) (hz : (toPoly f).eval z = 0) :
    (toPoly (trMod D f b)).eval z = trF D (b * z) :=
  (trFold_eval f b z hz D).1
theorem eval_prodL_of_mem {B : List K} {z : K} (hz : z ∈ B) : (prodL B).eval z = 0 := by
  have : z ∈ (prodL B).roots := by rw [roots_prodL]; exact Multiset.mem_coe.mpr hz
  exact (mem_roots (prodL_ne_zero B)).mp this
theorem split_gcd (D : ℕ) (b : K) (f : List K) (B : List K) (hB : B.Nodup) (hf : toPoly f = prodL B) :
    toPoly (pGcd f (trMod D f b)) = prodL (B.filter fun z => decide (trF D (b * z) = 0)) := by
  have hm : (toPoly (pGcd f (trMod D f b))).Monic :=
    pGcd_monic _ _ (Or.inl (hf ▸ prodL_ne_zero B))
  have hd : toPoly (pGcd f (trMod D f b)) ∣ prodL B := hf ▸ pGcd_dvd_left _ _
  rw [dvd_prodL_eq B hB _ hm hd]
  congr 1
  apply List.filter_congr
  intro z hz
  have hfz : (toPoly f).eval z = 0 := by rw [hf]; exact eval_prodL_of_mem hz
  rw [← trMod_eval D f b z hfz, decide_eq_decide, ← IsRoot.def, ← dvd_iff_isRoot, pGcd_dvd_iff,
    dvd_iff_isRoot, dvd_iff_isRoot, IsRoot.def, IsRoot.def]
  exact ⟨fun h => h.2, fun h => ⟨hfz, h⟩⟩
theorem split_div (D : ℕ) (b : K) (f : List K) (B : List K) (hB : B.Nodup) (hf : toPoly f = prodL B) :
    toPoly (pDiv f (pGcd f (trMod D f b))) =
      prodL (B.filter fun z => !decide (trF D (b * z) = 0)) := by
  rw [toPoly_pDiv, split_gcd D b f B hB hf, hf,
    prodL_filter B (fun z => decide (trF D (b * z) = 0))]
  exact mul_div_cancel_left₀ _ (prodL_ne_zero _)
def RepR (f : List K) (B : List K) : Prop := toPoly f = prodL B ∧ B ≠ [] ∧ B.Nodup
def splitB (p : K → Bool) (B : List K) : List (List K) :=
  (if B.filter p = [] then [] else [B.filter p]) ++
    (if B.filter (fun z => !p z) = [] then [] else [B.filter (fun z => !p z)])
theorem pDeg_eq_zero_iff_of {f B : List K} (hf : toPoly f = prodL B) : pDeg f = 0 ↔ B = [] := by
  rw [pDeg_eq, hf, natDegree_prodL, List.length_eq_zero_iff]
theorem splitOne_spec (D : ℕ) (b : K) (f B : List K) (h : RepR f B) :
    List.Forall₂ RepR (splitOne D b f) (splitB (fun z => decide (trF D (b * z) = 0)) B) := by
  have h1 := split_gcd D b f B h.2.2 h.1
  have h2 := split_div D b f B h.2.2 h.1
  have n1 : (B.filter fun z => decide (trF D (b * z) = 0)).Nodup := h.2.2.filter _
  have n2 : (B.filter fun z => !decide (trF D (b * z) = 0)).Nodup := h.2.2.filter _
  unfold splitOne splitB
  simp only [pDeg_eq_zero_iff_of h1, pDeg_eq_zero_iff_of h2]
  split_ifs with c1 c2 c2 <;> simp_all [RepR]; exact List.exists_mem_of_ne_nil _ h.2.1
theorem forall₂_flatMap {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} (H : ∀ a b, R a b → List.Forall₂ R' (f a) (g b)) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      List.Forall₂ R' (l1.flatMap f) (l2.flatMap g)
  | _, _, .nil => by simp
  | _, _, .cons h hl => by
    simp only [List.flatMap_cons]
    exact List.rel_append (H _ _ h) (forall₂_flatMap H hl)
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {b : β}, b ∈ l2 → ∃ a, R a b
  | _, _, .nil, _, hb => by simp at hb
  | _, _, .cons (a := a) h hl, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, h⟩
    · exact forall₂_mem_right hl hb
theorem splitB_flatten_perm (p : K → Bool) (B : List K) : (splitB p B).flatten.Perm B := by
  have := List.filter_append_perm p B
  unfold splitB
  split_ifs with c1 c2 c2 <;> simp_all
theorem flatMap_splitB_perm (p : K → Bool) (Bs : List (List K)) :
    (Bs.flatMap (splitB p)).flatten.Perm Bs.flatten := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    rw [List.flatMap_cons, List.flatten_append, List.flatten_cons]
    exact (splitB_flatten_perm p B).append ih
theorem mem_splitB {p : K → Bool} {B B' : List K} (h : B' ∈ splitB p B) :
    B' = B.filter p ∨ B' = B.filter (fun z => !p z) := by
  unfold splitB at h
  split_ifs at h <;> simp_all
structure SInv (D : ℕ) (zs bs0 : List K) (fs : List (List K)) (Bs : List (List K)) : Prop where
  rep : List.Forall₂ RepR fs Bs
  perm : Bs.flatten.Perm zs
  sep : ∀ B ∈ Bs, ∀ z ∈ B, ∀ z' ∈ B, ∀ b ∈ bs0, (trF D (b * z) = 0 ↔ trF D (b * z') = 0)
theorem SInv.step {D : ℕ} {zs bs0 : List K} {fs : List (List K)} {Bs : List (List K)}
    (h : SInv D zs bs0 fs Bs) (b : K) :
    SInv D zs (bs0 ++ [b]) (fs.flatMap (splitOne D b))
      (Bs.flatMap (splitB (fun z => decide (trF D (b * z) = 0)))) where
  rep := forall₂_flatMap (fun f B hfB => splitOne_spec D b f B hfB) h.rep
  perm := (flatMap_splitB_perm _ Bs).trans h.perm
  sep := by
    intro B' hB' z hz z' hz' b' hb'
    obtain ⟨B, hB, hB'B⟩ := List.mem_flatMap.mp hB'
    have hsub : ∀ y ∈ B', y ∈ B := by
      rcases mem_splitB hB'B with rfl | rfl <;> intro y hy <;> exact (List.mem_filter.mp hy).1
    rcases List.mem_append.mp hb' with hb0 | hb1
    · exact h.sep B hB z (hsub z hz) z' (hsub z' hz') b' hb0
    · rw [List.mem_singleton] at hb1
      subst hb1
      rcases mem_splitB hB'B with rfl | rfl
      · simp only [List.mem_filter, decide_eq_true_eq] at hz hz'
        exact ⟨fun _ => hz'.2, fun _ => hz.2⟩
      · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
          at hz hz'
        exact ⟨fun h => absurd h hz.2, fun h => absurd h hz'.2⟩
theorem splitAll_fold (D : ℕ) (zs : List K) (bs : List K) :
    ∀ (bs0 : List K) (fs : List (List K)) (Bs : List (List K)), SInv D zs bs0 fs Bs →
      ∃ Bs', SInv D zs (bs0 ++ bs) (bs.foldl (fun fs b => fs.flatMap (splitOne D b)) fs) Bs' := by
  induction bs with
  | nil => intro bs0 fs Bs h; exact ⟨Bs, by simpa using h⟩
  | cons b bs ih =>
    intro bs0 fs Bs h
    obtain ⟨Bs', h'⟩ := ih _ _ _ (h.step b)
    exact ⟨Bs', by simpa using h'⟩
theorem trF_sub [CharP K 2] (D : ℕ) (x y : K) : trF D (x - y) = trF D x - trF D y := by
  unfold trF
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_pow_char_pow]
theorem linRoot_of {f : List K} {z : K} (hf : toPoly f = prodL [z]) : linRoot f = z := by
  have h0 : f.getD 0 0 = -z := by
    rw [← coeff_toPoly, hf]; simp [prodL]
  have h1 : f.getD 1 0 = 1 := by
    rw [← coeff_toPoly, hf]; simp [prodL, coeff_X]
  rw [linRoot, h0, h1, neg_neg, div_one]
theorem final_of_singletons : ∀ {fs : List (List K)} {Bs : List (List K)},
    List.Forall₂ RepR fs Bs → (∀ B ∈ Bs, ∃ z, B = [z]) →
      fs.all (fun g => pDeg g == 1) = true ∧ fs.map linRoot = Bs.flatten
  | _, _, .nil, _ => by simp
  | _, _, .cons (a := f) (b := B) hfB hl, H => by
    obtain ⟨z, rfl⟩ := H B (by simp)
    have ih := final_of_singletons hl (fun B hB => H B (by simp [hB]))
    have hdeg : pDeg f = 1 := by rw [pDeg_eq, hfB.1, natDegree_prodL]; rfl
    simp only [List.all_cons, hdeg, beq_self_eq_true, Bool.true_and, List.map_cons,
      List.flatten_cons, ih.1, ih.2, linRoot_of hfB.1, true_and]
    rfl
theorem rootsTr_spec [CharP K 2] (D : ℕ) (bs : List K)
    (h01 : ∀ y : K, trF D y = 0 ∨ trF D y = 1)
    (hsep : ∀ x : K, x ≠ 0 → ∃ b ∈ bs, trF D (b * x) ≠ 0)
    (P zs : List K) (hzs : zs.Nodup) (hP : toPoly P = prodL zs) :
    ∃ ws, rootsTr D bs P = some ws ∧ ws.Perm zs := by
  have hinit : SInv D zs [] (if pDeg P = 0 then [] else [P]) (if zs = [] then [] else [zs]) := by
    simp only [pDeg_eq_zero_iff_of hP]
    split_ifs with hz
    · subst hz; exact ⟨List.Forall₂.nil, by simp, by simp⟩
    · exact ⟨List.Forall₂.cons ⟨hP, hz, hzs⟩ List.Forall₂.nil, by simp, by simp⟩
  obtain ⟨Bs, hInv⟩ := splitAll_fold D zs bs [] _ _ hinit
  rw [List.nil_append] at hInv
  have hsing : ∀ B ∈ Bs, ∃ z, B = [z] := by
    intro B hB
    obtain ⟨f, hfB⟩ := forall₂_mem_right hInv.rep hB
    obtain ⟨-, hne, hnd⟩ := hfB
    match B, hne, hnd, hB with
    | [z], _, _, _ => exact ⟨z, rfl⟩
    | z :: z' :: t, _, hnd, hB =>
      exfalso
      have hzz : z ≠ z' := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      obtain ⟨b, hb, hne⟩ := hsep (z - z') (sub_ne_zero.mpr hzz)
      have hiff := hInv.sep _ hB z (by simp) z' (by simp) b hb
      rw [mul_sub, trF_sub] at hne
      rcases h01 (b * z) with h1 | h1 <;> rcases h01 (b * z') with h2 | h2
      · exact hne (by rw [h1, h2, sub_zero])
      · exact one_ne_zero (h2.symm.trans (hiff.mp h1))
      · exact one_ne_zero (h1.symm.trans (hiff.mpr h2))
      · exact hne (by rw [h1, h2, sub_self])
  obtain ⟨hall, hmap⟩ := final_of_singletons hInv.rep hsing
  refine ⟨_, ?_, hmap ▸ hInv.perm⟩
  simp only [rootsTr, splitAll, hall, ↓reduceIte]
end HypRecov.SYN

end
section
namespace HypRecov.SYN
open HypRecov.LA HypRecov.ALG Polynomial
set_option linter.unusedSectionVars false
theorem sum_range_list {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem mem_canon {n : ℕ} (T : Finset (Fin n)) (i : ℕ) :
    i ∈ canon T ↔ ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ T := by
  simp only [canon, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem canon_nodup {n : ℕ} (T : Finset (Fin n)) : (canon T).Nodup :=
  (List.nodup_range).filter _
theorem canon_toFinset {n : ℕ} (T : Finset (Fin n)) :
    (canon T).toFinset = T.map Fin.valEmbedding := by
  ext i
  simp only [List.mem_toFinset, mem_canon, Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h, hT⟩; exact ⟨_, hT, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
theorem length_canon {n : ℕ} (T : Finset (Fin n)) : (canon T).length = T.card := by
  rw [← List.toFinset_card_of_nodup (canon_nodup T), canon_toFinset, Finset.card_map]
theorem sum_canon {n : ℕ} {M : Type*} [AddCommMonoid M] (T : Finset (Fin n)) (g : ℕ → M) :
    ((canon T).map g).sum = ∑ v ∈ T, g v.val := by
  rw [← List.sum_toFinset g (canon_nodup T), canon_toFinset, Finset.sum_map]; rfl
theorem canon_injective {n : ℕ} {T T' : Finset (Fin n)} (h : canon T = canon T') : T = T' := by
  ext v
  have := mem_canon T v.val
  rw [h, mem_canon] at this
  exact ⟨fun hv => (this.mpr ⟨v.2, hv⟩).2, fun hv => (this.mp ⟨v.2, hv⟩).2⟩
theorem canon_filter_range {n : ℕ} (p : ℕ → Bool) :
    canon (toFS n ((List.range n).filter p)) = (List.range n).filter p := by
  unfold canon toFS
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp [hi]
theorem canon_filter {n : ℕ} (T : Finset (Fin n)) (q : ℕ → Prop) [DecidablePred q] :
    (canon T).filter (fun v => decide (q v)) = canon (T.filter (fun v => q v.val)) := by
  unfold canon
  rw [List.filter_filter]
  apply List.filter_congr
  intro i hi
  by_cases hq : q i <;> simp [hq, Finset.mem_filter]
theorem sum_map_fin {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ w : Fin l.length, g (l.get w) := by
  rw [← List.sum_ofFn]; congr 1
  apply List.ext_get (by simp)
  intro i h1 h2; simp
namespace LabelData
variable {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K] (L : LabelData E K)
noncomputable def alphaF {n : ℕ} (r : ℕ) (T : Finset (Fin n)) : K := ∑ v ∈ T, L.gam r v.val
theorem alphaL_canon {n : ℕ} (r : ℕ) (T : Finset (Fin n)) : L.alphaL r (canon T) = L.alphaF r T :=
  sum_canon T (L.gam r)
theorem alphaL_nil (r : ℕ) : L.alphaL r [] = 0 := rfl
theorem alphaL_cons (r v : ℕ) (T : List ℕ) : L.alphaL r (v :: T) = L.gam r v + L.alphaL r T := by
  simp [alphaL]
def psum (r : ℕ) (T : List ℕ) (i : ℕ) : E := if i < 2 * r then (T.map fun v => L.β v ^ i).sum else 0
theorem gam_eq (r m : ℕ) (hm : 2 * r ≤ m) (v : ℕ) :
    L.gam r v = ∑ i ∈ Finset.range m, L.ι (if i < 2 * r then L.β v ^ i else 0) * L.ζ ^ i := by
  rw [gam, sum_range_list]
  have hsub := Finset.sum_subset
    (f := fun i => L.ι (if i < 2 * r then L.β v ^ i else 0) * L.ζ ^ i)
    (Finset.range_subset_range.mpr hm) (fun i _ hi => by
      rw [Finset.mem_range] at hi; rw [if_neg hi, map_zero, zero_mul])
  rw [← hsub]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [if_pos (Finset.mem_range.mp hi)]
theorem alphaL_eq (r m : ℕ) (hm : 2 * r ≤ m) (T : List ℕ) :
    L.alphaL r T = ∑ i ∈ Finset.range m, L.ι (L.psum r T i) * L.ζ ^ i := by
  induction T with
  | nil => simp [alphaL, psum]
  | cons v T ih =>
    rw [alphaL_cons, ih, gam_eq L r m hm v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← add_mul, ← map_add]
    congr 2
    unfold psum
    split_ifs <;> simp
structure Valid (n r m : ℕ) : Prop where
  hβ : ∀ v w, v < n → w < n → L.β v = L.β w → v = w
  hm : 2 * r ≤ m
  hcoord : ∀ c : ℕ → E, ∀ j < m, L.coord (∑ i ∈ Finset.range m, L.ι (c i) * L.ζ ^ i) j = c j
variable {L}
theorem Valid.coord_alphaL {n r m : ℕ} (hL : L.Valid n r m) (T : List ℕ) (j : ℕ) (hj : j < 2 * r) :
    L.coord (L.alphaL r T) j = (T.map fun v => L.β v ^ j).sum := by
  rw [alphaL_eq L r m hL.hm, hL.hcoord _ j (by have := hL.hm; omega), psum, if_pos hj]
theorem Valid.innerDec_alpha {n r m : ℕ} (hL : L.Valid n r m) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    L.innerDec n r (L.alphaL r (canon T)) = some (canon T) := by
  set cl := canon T with hcl
  set x : Fin cl.length → E := fun w => L.β (cl.get w) with hx
  have hlt : ∀ v ∈ cl, v < n := fun v hv => ((mem_canon T v).mp hv).1
  have hxinj : Function.Injective x := by
    intro w w' h
    have := hL.hβ _ _ (hlt _ (List.get_mem cl w)) (hlt _ (List.get_mem cl w')) h
    exact Fin.ext ((canon_nodup T).get_inj_iff.mp this |> congrArg Fin.val)
  set s := (List.range (2 * r)).map (L.coord (L.alphaL r cl)) with hs
  have hsum : ∀ i < 2 * r, s.getD i 0 = ∑ j, (fun _ => (1 : E)) j * x j ^ i := by
    intro i hi
    rw [hs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      hL.coord_alphaL cl i hi, sum_map_fin]
    simp [hx]
  have hconn := connPoly_spec (K := r) x (fun _ => (1 : E)) s hxinj (fun _ => one_ne_zero) hsum
    (by rw [hcl, length_canon]; exact hT)
  have hfilt : (List.range n).filter (fun v => decide (pEval (pFromRoots (List.ofFn x)) (L.β v) = 0))
      = cl := by
    show _ = canon T
    unfold canon
    apply List.filter_congr
    intro v hv
    rw [List.mem_range] at hv
    rw [pEval_eq, toPoly_pFromRoots, decide_eq_decide, eval_fromRoots_eq_zero_iff, List.mem_ofFn]
    constructor
    · rintro ⟨w, hw⟩
      have := hL.hβ _ _ (hlt _ (List.get_mem cl w)) hv hw
      have hm : v ∈ cl := this ▸ List.get_mem cl w
      exact (mem_canon T v).mp hm
    · intro h
      have hm : v ∈ cl := (mem_canon T v).mpr h
      obtain ⟨w, hw⟩ := List.get_of_mem hm
      exact ⟨w, by rw [← hw]⟩
  simp only [innerDec, Option.bind_eq_bind]
  rw [← hs, hconn, Option.bind_some, hfilt, if_pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨by rw [hcl, length_canon]; exact hT, trivial⟩
theorem innerDec_sound {n r : ℕ} {x : K} {T : List ℕ} (h : L.innerDec n r x = some T) :
    T = canon (toFS n T) ∧ T.length ≤ r ∧ L.alphaL r T = x := by
  simp only [innerDec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨P, -, h⟩ := h
  split_ifs at h with hc
  · simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact ⟨(canon_filter_range _).symm, hc.1, hc.2⟩
theorem Valid.alphaF_inj {n r m : ℕ} (hL : L.Valid n r m) {T T' : Finset (Fin n)} (hT : T.card ≤ r)
    (hT' : T'.card ≤ r) (h : L.alphaF r T = L.alphaF r T') : T = T' := by
  have h1 := hL.innerDec_alpha T hT
  have h2 := hL.innerDec_alpha T' hT'
  rw [alphaL_canon, h, ← alphaL_canon, h2] at h1
  exact canon_injective (Option.some.inj h1).symm
theorem Valid.alphaF_ne_zero {n r m : ℕ} (hL : L.Valid n r m) {T : Finset (Fin n)} (hT : T.card ≤ r)
    (hne : T.Nonempty) : L.alphaF r T ≠ 0 := by
  intro h0
  have : L.alphaF r T = L.alphaF r (∅ : Finset (Fin n)) := by rw [h0]; simp [alphaF]
  have := hL.alphaF_inj hT (by simp) this
  exact hne.ne_empty this
end LabelData
end HypRecov.SYN

end
section
namespace HypRecov.SYN
open HypRecov.LA Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [DecidableEq K]
theorem mapM_some_of {α β : Type} (dec : α → Option β) (dflt : β) :
    ∀ (zs : List α), (∀ z ∈ zs, ∃ e, dec z = some e) →
      zs.mapM dec = some (zs.map fun z => (dec z).getD dflt)
  | [], _ => rfl
  | z :: zs, h => by
    obtain ⟨e, he⟩ := h z (by simp)
    have ih := mapM_some_of dec dflt zs (fun z hz => h z (by simp [hz]))
    simp [List.mapM_cons, he, ih]
theorem mem_of_mapM_some {α β : Type} (dec : α → Option β) :
    ∀ (zs : List α) (es : List β), zs.mapM dec = some es → ∀ e ∈ es, ∃ z ∈ zs, dec z = some e
  | [], es, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | z :: zs, es, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨z, by simp, hb⟩
    · obtain ⟨z', hz', h'⟩ := mem_of_mapM_some dec zs bs hbs e he
      exact ⟨z', by simp [hz'], h'⟩
theorem ofFn_get_map {α β : Type} (l : List α) (f : α → β) :
    List.ofFn (fun i : Fin l.length => f (l.get i)) = l.map f := by
  apply List.ext_get (by simp)
  intro i h1 h2; simp
def LamSpec (lamF : ℕ → List K → Option (List K)) : Prop :=
  ∀ (Kb t : ℕ) (x c : Fin t → K) (s : List K), Function.Injective x → (∀ i, x i ≠ 0) →
    (∀ i, c i ≠ 0) → t ≤ Kb → s.length = 2 * Kb → (∀ j < 2 * Kb, s.getD j 0 = ∑ i, c i * x i ^ j) →
    ∃ lam, lamF Kb s = some lam ∧ toPoly lam = ∏ i, (1 - C (x i) * X)
def CoefSpec (lamF : ℕ → List K → Option (List K)) (coefF : ℕ → List K → List K → K → K) : Prop :=
  ∀ (Kb t : ℕ) (x c : Fin t → K) (s : List K), Function.Injective x → (∀ i, x i ≠ 0) →
    (∀ i, c i ≠ 0) → t ≤ Kb → s.length = 2 * Kb → (∀ j < 2 * Kb, s.getD j 0 = ∑ i, c i * x i ^ j) →
    ∀ lam, lamF Kb s = some lam → ∀ i, coefF Kb s lam (x i) = c i
theorem prodL_ofFn {t : ℕ} (y : Fin t → K) : prodL (List.ofFn y) = ∏ i, (X - C (y i)) := by
  rw [prodL, List.map_ofFn, List.prod_ofFn]; rfl
theorem toPoly_pMonic_lam {t : ℕ} (x : Fin t → K) (hx0 : ∀ i, x i ≠ 0) (lam : List K)
    (h : toPoly lam = ∏ i, (1 - C (x i) * X)) :
    toPoly (pMonic lam) = prodL (List.ofFn fun i => (x i)⁻¹) := by
  have h1 : ∀ i, (1 - C (x i) * X) = C (-(x i)) * (X - C (x i)⁻¹) := by
    intro i
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hx0 i), C_neg, C_neg, C_1]; ring
  have hm : (∏ i, (X - C (x i)⁻¹)).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have ha : (∏ i, -(x i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hx0 i))
  have h2 : toPoly lam = C (∏ i, -(x i)) * ∏ i, (X - C (x i)⁻¹) := by
    rw [h, Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, map_prod]
  rw [toPoly_pMonic, h2, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one, ← mul_assoc,
    ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul, prodL_ofFn]
theorem outerDec_complete [CharP K 2] (lamF : ℕ → List K → Option (List K))
    (coefF : ℕ → List K → List K → K → K) (hlam : LamSpec lamF) (hcoef : CoefSpec lamF coefF)
    (D : ℕ) (bs : List K)
    (h01 : ∀ y : K, trF D y = 0 ∨ trF D y = 1)
    (hsep : ∀ x : K, x ≠ 0 → ∃ b ∈ bs, trF D (b * x) ≠ 0)
    (dec : K → Option (List ℕ)) (lab : List ℕ → K) (r Kb : ℕ)
    (es : List (List ℕ)) (μ : List ℕ → K) (hnd : es.Nodup)
    (hdec : ∀ e ∈ es, dec (lab e) = some e) (hlen : ∀ e ∈ es, e.length = r)
    (hμ : ∀ e ∈ es, μ e ≠ 0) (hlab0 : ∀ e ∈ es, lab e ≠ 0) (hK : es.length ≤ Kb) (S : List K)
    (hSlen : S.length = 2 * Kb)
    (hS : ∀ j < 2 * Kb, S.getD j 0 = (es.map fun e => μ e * lab e ^ j).sum) :
    ∃ L, outerDec lamF coefF D bs dec lab r Kb S = some L ∧ L.Perm (es.map fun e => (e, μ e)) := by
  set x : Fin es.length → K := fun i => lab (es.get i) with hxdef
  have hxinj : Function.Injective x := by
    intro i i' h
    have h1 := hdec _ (List.get_mem es i)
    have h2 := hdec _ (List.get_mem es i')
    simp only [hxdef] at h
    rw [h, h2] at h1
    exact (hnd.get_inj_iff).mp (Option.some.inj h1).symm
  have hx0 : ∀ i, x i ≠ 0 := fun i => hlab0 _ (List.get_mem es i)
  have hc0 : ∀ i, μ (es.get i) ≠ 0 := fun i => hμ _ (List.get_mem es i)
  have hsx : ∀ i < 2 * Kb, S.getD i 0 = ∑ j, (fun j => μ (es.get j)) j * x j ^ i := by
    intro i hi; rw [hS i hi, sum_map_fin]
  obtain ⟨lam, hlamS, hlamP⟩ := hlam Kb _ x (fun j => μ (es.get j)) S hxinj hx0 hc0 hK hSlen hsx
  have hcf := hcoef Kb _ x (fun j => μ (es.get j)) S hxinj hx0 hc0 hK hSlen hsx lam hlamS
  have hofn : List.ofFn (fun i => (x i)⁻¹) = (es.map lab).map (·⁻¹) := by
    rw [List.map_map]; exact ofFn_get_map es (fun e => (lab e)⁻¹)
  have hP := toPoly_pMonic_lam x hx0 lam hlamP
  rw [hofn] at hP
  have hlabnd : (es.map lab).Nodup := by
    rw [← ofFn_get_map es lab]; exact List.nodup_ofFn.mpr hxinj
  have hinvnd : ((es.map lab).map (·⁻¹)).Nodup := hlabnd.map inv_injective
  obtain ⟨ws, hroots, hperm⟩ := rootsTr_spec D bs h01 hsep _ _ hinvnd hP
  obtain ⟨zs, hzs⟩ : ∃ zs : List K, zs = ws.map (·⁻¹) := ⟨_, rfl⟩
  have hzperm : zs.Perm (es.map lab) := by
    have := hperm.map (·⁻¹)
    rw [List.map_map, show ((·⁻¹) ∘ (·⁻¹) : K → K) = id from funext inv_inv, List.map_id] at this
    rw [hzs]; exact this
  set g : K → K := coefF Kb S lam with hg
  set dg : K → List ℕ := fun z => (dec z).getD [] with hdg
  have hgl : ∀ e ∈ es, g (lab e) = μ e := fun e he => by
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    exact hcf i
  have hdgl : ∀ e ∈ es, dg (lab e) = e := fun e he => by simp [hdg, hdec e he]
  have hmem : ∀ z ∈ zs, ∃ e ∈ es, z = lab e := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hzperm.mem_iff.mp hz)
    exact ⟨e, he, rfl⟩
  have hmapM : zs.mapM dec = some (zs.map dg) := by
    apply mapM_some_of
    intro z hz
    obtain ⟨e, he, rfl⟩ := hmem z hz
    exact ⟨e, hdec e he⟩
  have hzip : (zs.map dg).zip (zs.map g) = zs.map fun z => (dg z, g z) := by
    clear hmapM hmem hzperm hzs
    induction zs with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hLperm : (zs.map fun z => (dg z, g z)).Perm (es.map fun e => (e, μ e)) := by
    have := hzperm.map (fun z => (dg z, g z))
    rw [List.map_map] at this
    refine this.trans (List.Perm.of_eq ?_)
    apply List.map_congr_left; intro e he; simp [hdgl e he, hgl e he]
  refine ⟨zs.map fun z => (dg z, g z), ?_, hLperm⟩
  simp only [outerDec, hlamS, hroots, bind, Option.bind_some]
  rw [← hzs, hmapM, Option.bind_some, ← hg, hzip]
  rw [if_pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hLperm.length_eq, List.length_map]; exact hK
  · refine (hLperm.map Prod.fst).nodup_iff.mpr ?_
    rw [List.map_map, show (Prod.fst ∘ fun e : List ℕ => (e, μ e)) = id from rfl, List.map_id]
    exact hnd
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hLperm.mem_iff.mp hp)
    exact hlen e he
  · intro j hj
    rw [List.mem_range] at hj
    rw [hS j hj, (hLperm.map _).sum_eq, List.map_map]
    rfl
theorem outerDec_sound (lamF : ℕ → List K → Option (List K))
    (coefF : ℕ → List K → List K → K → K) (D : ℕ) (bs : List K) (dec : K → Option (List ℕ))
    (lab : List ℕ → K) (r Kb : ℕ) (S : List K) (L : List (List ℕ × K))
    (h : outerDec lamF coefF D bs dec lab r Kb S = some L) :
    L.length ≤ Kb ∧ (L.map Prod.fst).Nodup ∧ (∀ p ∈ L, p.1.length = r ∧ ∃ z, dec z = some p.1) ∧
      ∀ j < 2 * Kb, S.getD j 0 = (L.map fun p => p.2 * lab p.1 ^ j).sum := by
  simp only [outerDec, bind, Option.bind_eq_some_iff] at h
  obtain ⟨lam, -, ws, -, es, hes, h⟩ := h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine ⟨h1, h2, fun p hp => ⟨h3 p hp, ?_⟩, fun j hj => h4 j (List.mem_range.mpr hj)⟩
  obtain ⟨z, -, hz⟩ := mem_of_mapM_some dec _ es hes p.1 (List.of_mem_zip hp).1
  exact ⟨z, hz⟩
end HypRecov.SYN

end
section
namespace HypRecov.SYN
open HypRecov.LA HypRecov.ALG Polynomial
set_option linter.unusedSectionVars false
namespace LabelData
variable {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K] (L : LabelData E K)
noncomputable def fcReg {n : ℕ} (r : ℕ) (Eg : Finset (Finset (Fin n))) (v j : ℕ) : K :=
  ∑ e ∈ Eg, L.fcValL r v j (canon e)
theorem fcReg_sdiff {n : ℕ} (r : ℕ) (Eg Dg : Finset (Finset (Fin n))) (hD : Dg ⊆ Eg) (v j : ℕ) :
    L.fcReg r (Eg \ Dg) v j = L.fcReg r Eg v j - ∑ e ∈ Dg, L.fcValL r v j (canon e) := by
  unfold fcReg
  rw [Finset.sum_sdiff_eq_sub hD]
theorem toFS_inter {n : ℕ} (e : Finset (Fin n)) (S : List ℕ) :
    e.filter (fun v => v.val ∈ S) = e ∩ toFS n S := by
  ext v; simp [toFS]
theorem toFS_sdiff {n : ℕ} (e : Finset (Fin n)) (S : List ℕ) :
    e.filter (fun v => v.val ∉ S) = e \ toFS n S := by
  ext v; simp [toFS]
theorem filter_range_mem (n : ℕ) (S : List ℕ) :
    (List.range n).filter (fun v => decide (v ∈ S)) = canon (toFS n S) := by
  unfold canon
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp [toFS, hi]
variable [CharP K 2]
theorem sum_fcVal {n : ℕ} (r j : ℕ) (e S : Finset (Fin n)) :
    ∑ v ∈ S, L.fcValL r v.val j (canon e) =
      L.alphaF r (e ∩ S) * L.alphaF r (e \ S) * L.alphaF r e ^ j := by
  have hmem : ∀ v : Fin n, v.val ∈ canon e ↔ v ∈ e := fun v => by
    rw [mem_canon]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  simp only [fcValL, hmem, alphaL_canon]
  rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hfe : S.filter (· ∈ e) = e ∩ S := by ext v; simp [and_comm]
  rw [hfe]
  have hsq : ∑ v ∈ e ∩ S, L.gam r v.val ^ 2 = L.alphaF r (e ∩ S) ^ 2 := by
    rw [alphaF, sum_pow_char]
  rw [hsq]
  have hsplit : L.alphaF r e = L.alphaF r (e ∩ S) + L.alphaF r (e \ S) := by
    unfold alphaF; rw [Finset.sum_inter_add_sum_sdiff]
  have h2 : L.alphaF r (e ∩ S) + L.alphaF r (e ∩ S) = 0 := CharTwo.add_self_eq_zero _
  unfold alphaF at hsplit h2 ⊢
  set a := ∑ v ∈ e ∩ S, L.gam r v.val
  set b := ∑ v ∈ e \ S, L.gam r v.val
  set A := ∑ v ∈ e, L.gam r v.val
  linear_combination (a * A ^ j) * hsplit + (a * A ^ j) * h2
theorem cutSum_eq {n : ℕ} (r j : ℕ) (Eg : Finset (Finset (Fin n))) (S : List ℕ) :
    (((List.range n).filter (fun v => decide (v ∈ S))).map (fun v => L.fcReg r Eg v j)).sum =
      ∑ e ∈ bdry Eg (toFS n S),
        L.alphaF r (e ∩ toFS n S) * L.alphaF r (e \ toFS n S) * L.alphaF r e ^ j := by
  rw [filter_range_mem, sum_canon]
  unfold fcReg
  rw [Finset.sum_comm]
  simp_rw [sum_fcVal]
  unfold bdry
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp [alphaF]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp [alphaF]
noncomputable def bdryList {n : ℕ} (Eg : Finset (Finset (Fin n))) (S : List ℕ) : List (List ℕ) :=
  ((bdry Eg (toFS n S)).image canon).sort (· ≤ ·)
theorem mem_bdryList {n : ℕ} {Eg : Finset (Finset (Fin n))} {S : List ℕ} {l : List ℕ} :
    l ∈ bdryList Eg S ↔ ∃ e ∈ bdry Eg (toFS n S), canon e = l := by
  rw [bdryList, Finset.mem_sort, Finset.mem_image]
theorem bdryList_nodup {n : ℕ} (Eg : Finset (Finset (Fin n))) (S : List ℕ) :
    (bdryList Eg S).Nodup := Finset.sort_nodup _ _
theorem length_bdryList {n : ℕ} (Eg : Finset (Finset (Fin n))) (S : List ℕ) :
    (bdryList Eg S).length = (bdry Eg (toFS n S)).card := by
  rw [bdryList, Finset.length_sort, Finset.card_image_of_injective _ (fun _ _ h => canon_injective h)]
theorem sum_bdryList {n : ℕ} {M : Type*} [AddCommMonoid M] (Eg : Finset (Finset (Fin n)))
    (S : List ℕ) (f : List ℕ → M) :
    ((bdryList Eg S).map f).sum = ∑ e ∈ bdry Eg (toFS n S), f (canon e) := by
  rw [← List.sum_toFinset f (bdryList_nodup Eg S), bdryList, Finset.sort_toFinset,
    Finset.sum_image (fun _ _ _ _ h => canon_injective h)]
def muL (r : ℕ) (S l : List ℕ) : K :=
  L.alphaL r (l.filter (fun v => decide (v ∈ S))) * L.alphaL r (l.filter (fun v => decide (v ∉ S)))
theorem muL_canon {n : ℕ} (r : ℕ) (S : List ℕ) (e : Finset (Fin n)) :
    L.muL r S (canon e) = L.alphaF r (e ∩ toFS n S) * L.alphaF r (e \ toFS n S) := by
  rw [muL, canon_filter e (fun v => v ∈ S), canon_filter e (fun v => v ∉ S), alphaL_canon,
    alphaL_canon, toFS_inter, toFS_sdiff]
theorem le_trans_bool : ∀ a b c : List ℕ, decide (a ≤ b) = true → decide (b ≤ c) = true →
    decide (a ≤ c) = true := by
  intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact le_trans h1 h2
theorem le_total_bool : ∀ a b : List ℕ, (decide (a ≤ b) || decide (b ≤ a)) = true := by
  intro a b; simpa using le_total a b
theorem Valid.fullCutDec_complete {n r m : ℕ} (hL : L.Valid n r m)
    (lamF : ℕ → List K → Option (List K)) (coefF : ℕ → List K → List K → K → K)
    (hlam : LamSpec lamF) (hcoef : CoefSpec lamF coefF) (D : ℕ) (bs : List K)
    (h01 : ∀ y : K, trF D y = 0 ∨ trF D y = 1)
    (hsep : ∀ x : K, x ≠ 0 → ∃ b ∈ bs, trF D (b * x) ≠ 0)
    (Kb : ℕ) (Eg : Finset (Finset (Fin n))) (hE : ∀ e ∈ Eg, e.card = r) (S : List ℕ)
    (hcut : (bdry Eg (toFS n S)).card ≤ Kb) :
    L.fullCutDec lamF coefF n r Kb D bs (L.fcReg r Eg) S = some (bdryList Eg S) := by
  have hbE : ∀ e ∈ bdry Eg (toFS n S), e ∈ Eg ∧ (e ∩ toFS n S).Nonempty ∧ (e \ toFS n S).Nonempty :=
    fun e he => by unfold bdry at he; simpa using he
  set Ls := bdryList Eg S with hLs
  set T := (List.range (2 * Kb)).map (fun j =>
    (((List.range n).filter (fun v => decide (v ∈ S))).map (fun v => L.fcReg r Eg v j)).sum) with hT
  have hTj : ∀ j < 2 * Kb, T.getD j 0 =
      (Ls.map fun l => L.muL r S l * L.alphaL r l ^ j).sum := by
    intro j hj
    rw [hT, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
      cutSum_eq, hLs, sum_bdryList]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [muL_canon, alphaL_canon]
  obtain ⟨M, hM, hMperm⟩ := outerDec_complete lamF coefF hlam hcoef D bs h01 hsep
    (L.innerDec n r) (L.alphaL r) r Kb
    Ls (L.muL r S) (bdryList_nodup Eg S)
    (fun l hl => by
      obtain ⟨e, he, rfl⟩ := mem_bdryList.mp hl
      exact hL.innerDec_alpha e (hE e (hbE e he).1).le)
    (fun l hl => by
      obtain ⟨e, he, rfl⟩ := mem_bdryList.mp hl
      rw [length_canon, hE e (hbE e he).1])
    (fun l hl => by
      obtain ⟨e, he, rfl⟩ := mem_bdryList.mp hl
      obtain ⟨heE, h1, h2⟩ := hbE e he
      rw [muL_canon]
      exact mul_ne_zero
        (hL.alphaF_ne_zero ((Finset.card_le_card Finset.inter_subset_left).trans (hE e heE).le) h1)
        (hL.alphaF_ne_zero ((Finset.card_le_card Finset.sdiff_subset).trans (hE e heE).le) h2))
    (fun l hl => by
      obtain ⟨e, he, rfl⟩ := mem_bdryList.mp hl
      obtain ⟨heE, h1, -⟩ := hbE e he
      rw [alphaL_canon]
      exact hL.alphaF_ne_zero (hE e heE).le (h1.mono Finset.inter_subset_left))
    (by rw [hLs, length_bdryList]; exact hcut) T (by simp [hT]) hTj
  have hfst : (M.map Prod.fst).Perm Ls := by
    have := hMperm.map Prod.fst
    rwa [List.map_map, show (Prod.fst ∘ fun e : List ℕ => (e, L.muL r S e)) = id from rfl,
      List.map_id] at this
  simp only [fullCutDec, ← hT, hM, bind, Option.bind_some]
  rw [if_pos]
  · congr 1
    apply List.Perm.eq_of_pairwise (le := fun a b => a ≤ b)
    · intro a b _ _ h1 h2; exact le_antisymm h1 h2
    · have := List.pairwise_mergeSort le_trans_bool le_total_bool (M.map Prod.fst)
      simpa using this
    · exact Finset.pairwise_sort _ _
    · exact (List.mergeSort_perm _ _).trans hfst
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hMperm.mem_iff.mp hp)
    obtain ⟨e, he, rfl⟩ := mem_bdryList.mp hl
    obtain ⟨-, ⟨v, hv⟩, ⟨w, hw⟩⟩ := hbE e he
    simp only [Finset.mem_inter, Finset.mem_sdiff, toFS, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv hw
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨v.val, (mem_canon e _).mpr ⟨v.2, hv.1⟩, hv.2⟩,
      ⟨w.val, (mem_canon e _).mpr ⟨w.2, hw.1⟩, hw.2⟩⟩, rfl⟩
theorem fullCutDec_sound {n r : ℕ} (lamF : ℕ → List K → Option (List K))
    (coefF : ℕ → List K → List K → K → K) (Kb D : ℕ) (bs : List K) (R : ℕ → ℕ → K) (S : List ℕ)
    (out : List (List ℕ)) (h : L.fullCutDec lamF coefF n r Kb D bs R S = some out) :
    out.length ≤ Kb ∧ out.Nodup ∧ out.Pairwise (· ≤ ·) ∧
      ∀ l ∈ out, ∃ e : Finset (Fin n), l = canon e ∧ e.card = r ∧
        (e ∩ toFS n S).Nonempty ∧ (e \ toFS n S).Nonempty := by
  simp only [fullCutDec, bind, Option.bind_eq_some_iff] at h
  obtain ⟨M, hM, h⟩ := h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨h1, h2, h3, -⟩ := outerDec_sound _ _ _ _ _ _ _ _ _ M hM
  have hperm := List.mergeSort_perm (M.map Prod.fst) (fun a b => decide (a ≤ b))
  refine ⟨?_, hperm.nodup_iff.mpr h2, ?_, ?_⟩
  · rw [hperm.length_eq, List.length_map]; exact h1
  · have := List.pairwise_mergeSort le_trans_bool le_total_bool (M.map Prod.fst)
    simpa using this
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hl)
    obtain ⟨hlen, z, hz⟩ := h3 p hp
    obtain ⟨hcan, -, -⟩ := innerDec_sound hz
    refine ⟨toFS n p.1, hcan, ?_, ?_, ?_⟩
    · rw [← length_canon, ← hcan, hlen]
    · rw [List.all_eq_true] at hc
      have := hc p hp
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨v, hv, hvS⟩ := this.1.1
      have hvn : v < n := by
        rw [hcan] at hv; exact ((mem_canon _ v).mp hv).1
      refine ⟨⟨v, hvn⟩, ?_⟩
      simp [toFS, hv, hvS]
    · rw [List.all_eq_true] at hc
      have := hc p hp
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨v, hv, hvS⟩ := this.1.2
      have hvn : v < n := by
        rw [hcan] at hv; exact ((mem_canon _ v).mp hv).1
      refine ⟨⟨v, hvn⟩, ?_⟩
      simp [toFS, hv, hvS]
end LabelData
end HypRecov.SYN

end
section
namespace HypRecov.ALG
open HypRecov
variable {F : Type} [Field F] [DecidableEq F]
def availB (k : ℕ) (I : Iface F) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide (lab I.P0 u ≠ lab I.P0 v) && decide (1 ≤ I.cnt D u v) &&
    decide (I.cnt D u v < Mpow k)
def linkOf (I : Iface F) (D : List (List ℕ)) (u v : ℕ) : List (F × F × F) :=
  I.link D (min u v) (max u v)
def hasTag (I : Iface F) (D : List (List ℕ)) (u v : ℕ) (τ : F) : Bool :=
  (linkOf I D u v).any (fun x => decide (x.1 = τ))
def carriers (n k : ℕ) (I : Iface F) (D : List (List ℕ)) (τ : F) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun u => ((List.range n).filter (fun v =>
    decide (u < v) && (availB k I D u v && hasTag I D u v τ))).map (fun v => (u, v)))
def knownL (n k : ℕ) (I : Iface F) (D : List (List ℕ)) (τ : F) : List ℕ :=
  (List.range n).filter (fun w =>
    (carriers n k I D τ).any (fun f => decide (f.1 = w) || decide (f.2 = w)))
def g0B (I : Iface F) (D : List (List ℕ)) (p w : ℕ) : Bool :=
  decide (p ≠ w) && (decide (lab I.P0 p = lab I.P0 w) || decide (1 ≤ I.cnt D p w))
def envL (n k : ℕ) (I : Iface F) (D : List (List ℕ)) (τ : F) (Pτ : List ℕ) : List ℕ :=
  (List.range n).filter (fun w =>
    Pτ.all (fun p => decide (p = w) || g0B I D p w) &&
      !(Pτ.any (fun p => availB k I D p w && !hasTag I D p w τ)))
def pairPts (I : Iface F) (D : List (List ℕ)) (τ : F) (f : ℕ × ℕ) : List (F × F) :=
  match (linkOf I D f.1 f.2).find? (fun x => decide (x.1 = τ)) with
  | some x => [(I.pt f.1 f.2 0, x.2.1), (I.pt f.1 f.2 1, x.2.2)]
  | none => []
def ptsL (I : Iface F) (D : List (List ℕ)) (τ : F) (cs : List (ℕ × ℕ)) : List (F × F) :=
  cs.flatMap (pairPts I D τ)
def cauchyL (I : Iface F) (a : F) (S : List ℕ) : F :=
  (S.map (fun w => (a - I.pole w)⁻¹)).sum
def recon (r : ℕ) (I : Iface F) (Pτ Uτ : List ℕ) (pts : List (F × F)) : Option (List ℕ) :=
  if Uτ.length - r ≤ r - Pτ.length then
    match LA.ratRecon (Uτ.length - r) (pts.map (fun p => (p.1, cauchyL I p.1 Uτ - p.2))) with
    | some Q => some (Uτ.filter (fun w => !(decide (LA.pEval Q (I.pole w) = 0))))
    | none => none
  else
    match LA.ratRecon (r - Pτ.length) (pts.map (fun p => (p.1, p.2 - cauchyL I p.1 Pτ))) with
    | some Q => some (Uτ.filter (fun w => decide (w ∈ Pτ) || decide (LA.pEval Q (I.pole w) = 0)))
    | none => none
def spansB (P : List ℕ) (e : List ℕ) : Bool :=
  e.any (fun u => e.any (fun v => decide (lab P u ≠ lab P v)))
def decodeTag (n r k : ℕ) (I : Iface F) (P : List ℕ) (D : List (List ℕ)) (τ : F) :
    Option (List ℕ) :=
  let cs := carriers n k I D τ
  let Pτ := knownL n k I D τ
  let Uτ := envL n k I D τ Pτ
  if 2 * min (r - Pτ.length) (Uτ.length - r) ≤ 2 * cs.length then
    match recon r I Pτ Uτ (ptsL I D τ cs) with
    | some e => if spansB P e && decide (e.length = r) then some e else none
    | none => none
  else none
def complStep (n r k : ℕ) (I : Iface F) (P : List ℕ) (D : List (List ℕ)) : Option (List ℕ) :=
  (List.range n).findSome? (fun u => (List.range n).findSome? (fun v =>
    if decide (u < v) && availB k I D u v then
      (linkOf I D u v).findSome? (fun x => decodeTag n r k I P D x.1)
    else none))
def CrossLow (n k : ℕ) (E : Finset (Finset (Fin n))) (I : Iface F) : Prop :=
  ∀ u v : Fin n, toPF n I.P0 u ≠ toPF n I.P0 v → codeg E u v ≤ k - 1
end HypRecov.ALG

end
section
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
lemma mem_toFS {L : List ℕ} {w : Fin n} : w ∈ toFS n L ↔ w.val ∈ L := by
  simp [toFS]
lemma toFS_eq_of {L : List ℕ} {S : Finset (Fin n)} (h : ∀ w : Fin n, w.val ∈ L ↔ w ∈ S) :
    toFS n L = S := by
  ext w; rw [mem_toFS, h]
lemma map_toFS {L : List ℕ} (hlt : ∀ w ∈ L, w < n) :
    (toFS n L).map Fin.valEmbedding = L.toFinset := by
  ext x
  simp only [Finset.mem_map, Fin.valEmbedding_apply, mem_toFS, List.mem_toFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hx; exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
lemma length_eq_card {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ w ∈ L, w < n) :
    L.length = (toFS n L).card := by
  rw [← Finset.card_map Fin.valEmbedding, map_toFS hlt, List.toFinset_card_of_nodup hnd]
lemma sum_eq_toFS {M : Type} [AddCommMonoid M] {L : List ℕ} (hnd : L.Nodup)
    (hlt : ∀ w ∈ L, w < n) (g : ℕ → M) :
    (L.map g).sum = ∑ w ∈ toFS n L, g w.val := by
  rw [← List.sum_toFinset g hnd, ← map_toFS hlt, Finset.sum_map]
  rfl
lemma filter_range_nodup (p : ℕ → Bool) : ((List.range n).filter p).Nodup :=
  List.nodup_range.filter _
lemma filter_range_lt {p : ℕ → Bool} {w : ℕ} (h : w ∈ (List.range n).filter p) : w < n :=
  List.mem_range.1 (List.mem_of_mem_filter h)
lemma mem_canon {s : Finset (Fin n)} {i : ℕ} : i ∈ canon s ↔ ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ s := by
  unfold canon
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h, h'⟩; exact ⟨h, h, h'⟩
lemma mem_canon_fin (s : Finset (Fin n)) (w : Fin n) : w.val ∈ canon s ↔ w ∈ s := by
  rw [mem_canon]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨w.isLt, h⟩⟩
lemma canon_nodup (s : Finset (Fin n)) : (canon s).Nodup := filter_range_nodup _
lemma canon_lt (s : Finset (Fin n)) : ∀ w ∈ canon s, w < n := fun _ h => filter_range_lt h
lemma toFS_canon (s : Finset (Fin n)) : toFS n (canon s) = s := toFS_eq_of (mem_canon_fin s)
lemma length_canon (s : Finset (Fin n)) : (canon s).length = s.card := by
  rw [length_eq_card (canon_nodup s) (canon_lt s), toFS_canon]
lemma canon_eq_filter {p : ℕ → Bool} {s : Finset (Fin n)}
    (h : ∀ w : Fin n, p w.val = true ↔ w ∈ s) : canon s = (List.range n).filter p := by
  unfold canon
  apply List.filter_congr
  intro i hi
  have hi' : i < n := List.mem_range.1 hi
  have := h ⟨i, hi'⟩
  by_cases hp : p i = true
  · rw [hp]; simp only [decide_eq_true_eq]; exact ⟨hi', this.1 hp⟩
  · simp only [Bool.not_eq_true] at hp
    rw [hp]; simp only [decide_eq_false_iff_not, not_exists]
    intro _ hm; rw [← this] at hm; simp_all
lemma sum_canon {M : Type} [AddCommMonoid M] (s : Finset (Fin n)) (g : ℕ → M) :
    ((canon s).map g).sum = ∑ w ∈ s, g w.val := by
  rw [sum_eq_toFS (canon_nodup s) (canon_lt s), toFS_canon]
lemma forall_mem_iff {L : List ℕ} {S : Finset (Fin n)} (hlt : ∀ w ∈ L, w < n)
    (h : ∀ w : Fin n, w.val ∈ L ↔ w ∈ S) (φ : ℕ → Prop) :
    (∀ x ∈ L, φ x) ↔ ∀ p ∈ S, φ p.val := by
  constructor
  · intro H p hp; exact H _ ((h p).2 hp)
  · intro H x hx; exact H ⟨x, hlt x hx⟩ ((h ⟨x, hlt x hx⟩).1 hx)
lemma exists_mem_iff {L : List ℕ} {S : Finset (Fin n)} (hlt : ∀ w ∈ L, w < n)
    (h : ∀ w : Fin n, w.val ∈ L ↔ w ∈ S) (φ : ℕ → Prop) :
    (∃ x ∈ L, φ x) ↔ ∃ p ∈ S, φ p.val := by
  constructor
  · rintro ⟨x, hx, hφ⟩; exact ⟨⟨x, hlt x hx⟩, (h ⟨x, hlt x hx⟩).1 hx, hφ⟩
  · rintro ⟨p, hp, hφ⟩; exact ⟨p.val, (h p).2 hp, hφ⟩
lemma toPF_val {P : List ℕ} (hP : WFPart n P) (v : Fin n) : (toPF n P v).val = lab P v.val := by
  unfold toPF; rw [dif_pos (hP.2 v.val v.isLt)]
lemma toPF_eq_iff {P : List ℕ} (hP : WFPart n P) (u v : Fin n) :
    toPF n P u = toPF n P v ↔ lab P u.val = lab P v.val := by
  rw [Fin.ext_iff, toPF_val hP, toPF_val hP]
lemma codeg_comm' (J : Finset (Finset (Fin n))) (u v : Fin n) : codeg J u v = codeg J v u := by
  unfold codeg; congr 1; ext e; simp [and_comm]
lemma avail_symm' {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ} {u v : Fin n}
    (h : avail J P₀ M u v) : avail J P₀ M v u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨Ne.symm h1, Ne.symm h2, by rwa [codeg_comm'], by rwa [codeg_comm']⟩
lemma beta_comm (I : Iface F) (u v ℓ : ℕ) (e : Finset (Fin n)) : beta I u v ℓ e = beta I v u ℓ e := by
  unfold beta; rw [min_comm, max_comm]
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
lemma availB_iff (hG : Good n r k E I) (hD : Genuine n k E D) (u v : Fin n) :
    availB k I D u.val v.val = true ↔ avail (E \ toFam n D) (toPF n I.P0) (Mpow k) u v := by
  unfold availB avail
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  by_cases h : lab I.P0 u.val = lab I.P0 v.val
  · have : toPF n I.P0 u = toPF n I.P0 v := (toPF_eq_iff hG.wf u v).2 h
    simp [h, this]
  · have hne : toPF n I.P0 u ≠ toPF n I.P0 v := fun h' => h ((toPF_eq_iff hG.wf u v).1 h')
    rw [hG.cnt_eq D hD u v hne]
    simp [h, hne, Fin.ext_iff, and_assoc]
lemma g0B_iff (hG : Good n r k E I) (hD : Genuine n k E D) (p w : Fin n) :
    g0B I D p.val w.val = true ↔ (blockGraph (E \ toFam n D) (toPF n I.P0)).Adj p w := by
  unfold g0B
  simp only [blockGraph, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
  by_cases h : lab I.P0 p.val = lab I.P0 w.val
  · have : toPF n I.P0 p = toPF n I.P0 w := (toPF_eq_iff hG.wf p w).2 h
    simp [h, this, Fin.ext_iff]
  · have hne : toPF n I.P0 p ≠ toPF n I.P0 w := fun h' => h ((toPF_eq_iff hG.wf p w).1 h')
    rw [hG.cnt_eq D hD p w hne]
    simp [h, hne, Fin.ext_iff]
lemma mem_linkOf (hG : Good n r k E I) (hD : Genuine n k E D) {u v : Fin n}
    (h : avail (E \ toFam n D) (toPF n I.P0) (Mpow k) u v) (x : F × F × F) :
    x ∈ linkOf I D u.val v.val ↔ ∃ e ∈ E \ toFam n D, u ∈ e ∧ v ∈ e ∧
      x = (I.tag (canon e), beta I u v 0 e, beta I u v 1 e) := by
  obtain ⟨_, hP, h1, h2⟩ := h
  unfold linkOf
  rcases le_total u.val v.val with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; exact (hG.link_eq D hD u v hP h1 h2).2 x
  · rw [min_eq_right hle, max_eq_left hle]
    rw [(hG.link_eq D hD v u (Ne.symm hP) (by rwa [codeg_comm']) (by rwa [codeg_comm'])).2 x]
    constructor
    · rintro ⟨e, he, h1, h2, rfl⟩
      exact ⟨e, he, h2, h1, by rw [beta_comm I v u 0, beta_comm I v u 1]⟩
    · rintro ⟨e, he, h1, h2, rfl⟩
      exact ⟨e, he, h2, h1, by rw [beta_comm I v u 0, beta_comm I v u 1]⟩
lemma mem_TK (hlow : CrossLow n k E I) {e : Finset (Fin n)} (he : e ∈ E \ toFam n D)
    {u v : Fin n} (hu : u ∈ e) (hv : v ∈ e)
    (h : avail (E \ toFam n D) (toPF n I.P0) (Mpow k) u v) : e ∈ TK E (k - 1) := by
  have heE : e ∈ E := (Finset.mem_sdiff.1 he).1
  unfold TK
  refine Finset.mem_filter.2 ⟨heE, u, hu, v, hv, h.1, ?_, hlow u v h.2.1⟩
  unfold codeg
  exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨heE, hu, hv⟩⟩
lemma hasTag_iff (hG : Good n r k E I) (hD : Genuine n k E D) (hlow : CrossLow n k E I)
    {e0 : Finset (Fin n)} (he0 : e0 ∈ E \ toFam n D) (hT : e0 ∈ TK E (k - 1)) {u v : Fin n}
    (h : avail (E \ toFam n D) (toPF n I.P0) (Mpow k) u v) :
    hasTag I D u.val v.val (I.tag (canon e0)) = true ↔ u ∈ e0 ∧ v ∈ e0 := by
  unfold hasTag
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hx1⟩
    obtain ⟨e, he, hu, hv, rfl⟩ := (mem_linkOf hG hD h x).1 hx
    simp only [decide_eq_true_eq] at hx1
    have := hG.tag_inj e (mem_TK hlow he hu hv h) e0 hT hx1
    subst this; exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    exact ⟨_, (mem_linkOf hG hD h _).2 ⟨e0, he0, hu, hv, rfl⟩, by simp⟩
end HypRecov.ALG

end
section
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
def allPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun u => ((List.range n).filter (fun v => decide (u < v))).map
    (fun v => (u, v)))
lemma mem_allPairs {f : ℕ × ℕ} : f ∈ allPairs n ↔ f.1 < f.2 ∧ f.2 < n := by
  unfold allPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, _, v, ⟨hv, huv⟩, rfl⟩; exact ⟨huv, hv⟩
  · rintro ⟨h1, h2⟩; exact ⟨f.1, by omega, f.2, ⟨h2, h1⟩, rfl⟩
lemma allPairs_nodup : (allPairs n).Nodup := by
  unfold allPairs
  rw [List.nodup_flatMap]
  constructor
  · intro u _
    exact (filter_range_nodup _).map (fun a b h => (Prod.mk.inj h).2)
  · refine List.nodup_range.imp ?_
    intro a b hab x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hab (Prod.mk.inj h).1.symm
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
lemma carriers_eq (τ : F) : carriers n k I D τ =
    (allPairs n).filter (fun f => availB k I D f.1 f.2 && hasTag I D f.1 f.2 τ) := by
  unfold carriers allPairs
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro u _
  rw [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp, Bool.and_comm]
lemma carriers_sub {τ : F} {f : ℕ × ℕ} (h : f ∈ carriers n k I D τ) : f.1 < f.2 ∧ f.2 < n := by
  rw [carriers_eq] at h
  exact mem_allPairs.1 (List.mem_of_mem_filter h)
lemma carriers_nodup (τ : F) : (carriers n k I D τ).Nodup := by
  rw [carriers_eq]; exact allPairs_nodup.filter _
section edge
variable (hG : Good n r k E I) (hD : Genuine n k E D) (hlow : CrossLow n k E I)
  {e0 : Finset (Fin n)} (he0 : e0 ∈ E \ toFam n D) (hT : e0 ∈ TK E (k - 1))
include hG hD hlow he0 hT
lemma mem_carriers_fin (u v : Fin n) :
    (u.val, v.val) ∈ carriers n k I D (I.tag (canon e0)) ↔
      u.val < v.val ∧ avail (E \ toFam n D) (toPF n I.P0) (Mpow k) u v ∧ u ∈ e0 ∧ v ∈ e0 := by
  rw [carriers_eq, List.mem_filter, mem_allPairs]
  simp only [Bool.and_eq_true]
  rw [availB_iff hG hD]
  constructor
  · rintro ⟨⟨h1, _⟩, ha, ht⟩; exact ⟨h1, ha, (hasTag_iff hG hD hlow he0 hT ha).1 ht⟩
  · rintro ⟨h1, ha, hu, hv⟩
    exact ⟨⟨h1, v.isLt⟩, ha, (hasTag_iff hG hD hlow he0 hT ha).2 ⟨hu, hv⟩⟩
lemma mem_carriers_gen {f : ℕ × ℕ} (hf : f ∈ carriers n k I D (I.tag (canon e0))) :
    ∃ u v : Fin n, f = (u.val, v.val) ∧ u.val < v.val ∧
      avail (E \ toFam n D) (toPF n I.P0) (Mpow k) u v ∧ u ∈ e0 ∧ v ∈ e0 := by
  obtain ⟨h1, h2⟩ := carriers_sub hf
  refine ⟨⟨f.1, by omega⟩, ⟨f.2, h2⟩, rfl, ?_⟩
  exact (mem_carriers_fin hG hD hlow he0 hT _ _).1 hf
lemma mem_knownL (w : Fin n) :
    w.val ∈ knownL n k I D (I.tag (canon e0)) ↔
      w ∈ knownMembers (E \ toFam n D) (toPF n I.P0) (Mpow k) e0 := by
  classical
  unfold knownL knownMembers
  simp only [List.mem_filter, List.mem_range, w.isLt, true_and, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨f, hf, hfw⟩
    obtain ⟨u, v, rfl, _, ha, hu, hv⟩ := mem_carriers_gen hG hD hlow he0 hT hf
    rcases hfw with h | h
    · have : u = w := Fin.ext h
      subst this; exact ⟨hu, v, hv, ha⟩
    · have : v = w := Fin.ext h
      subst this; exact ⟨hv, u, hu, avail_symm' ha⟩
  · rintro ⟨hw, y, hy, ha⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha.1) with hlt | hlt
    · exact ⟨(w.val, y.val), (mem_carriers_fin hG hD hlow he0 hT _ _).2 ⟨hlt, ha, hw, hy⟩,
        Or.inl rfl⟩
    · exact ⟨(y.val, w.val),
        (mem_carriers_fin hG hD hlow he0 hT _ _).2 ⟨hlt, avail_symm' ha, hy, hw⟩, Or.inr rfl⟩
lemma mem_envL (w : Fin n) :
    w.val ∈ envL n k I D (I.tag (canon e0)) (knownL n k I D (I.tag (canon e0))) ↔
      w ∈ envelope (E \ toFam n D) (toPF n I.P0) (Mpow k) e0 := by
  classical
  have hK := mem_knownL hG hD hlow he0 hT
  have hlt : ∀ x ∈ knownL n k I D (I.tag (canon e0)), x < n := fun _ h => filter_range_lt h
  unfold envL
  simp only [List.mem_filter, List.mem_range, w.isLt, true_and, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
  rw [forall_mem_iff hlt hK, forall_mem_iff hlt hK]
  unfold envelope
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  apply and_congr
  · apply forall₂_congr
    intro p _
    rw [Bool.or_eq_true, decide_eq_true_eq, g0B_iff hG hD, Fin.ext_iff, eq_comm]
  · apply forall₂_congr
    intro p hp
    rw [availB_iff hG hD, Bool.not_eq_false]
    apply imp_congr_right
    intro ha
    rw [hasTag_iff hG hD hlow he0 hT ha]
    tauto
end edge
end HypRecov.ALG
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
section edge2
variable (hG : Good n r k E I) (hD : Genuine n k E D) (hlow : CrossLow n k E I)
  {e0 : Finset (Fin n)} (he0 : e0 ∈ E \ toFam n D) (hT : e0 ∈ TK E (k - 1))
include hG hD hlow he0 hT
lemma knownL_eq_canon :
    knownL n k I D (I.tag (canon e0)) =
      canon (knownMembers (E \ toFam n D) (toPF n I.P0) (Mpow k) e0) := by
  symm
  unfold knownL
  apply canon_eq_filter
  intro w
  have := mem_knownL hG hD hlow he0 hT w
  unfold knownL at this
  rw [List.mem_filter] at this
  simpa [w.isLt] using this
lemma envL_eq_canon :
    envL n k I D (I.tag (canon e0)) (knownL n k I D (I.tag (canon e0))) =
      canon (envelope (E \ toFam n D) (toPF n I.P0) (Mpow k) e0) := by
  symm
  unfold envL
  apply canon_eq_filter
  intro w
  have := mem_envL hG hD hlow he0 hT w
  unfold envL at this
  rw [List.mem_filter] at this
  simpa [w.isLt] using this
end edge2
end HypRecov.ALG

end
section
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
section edge
variable (hG : Good n r k E I) (hD : Genuine n k E D) (hlow : CrossLow n k E I)
  {e0 : Finset (Fin n)} (he0 : e0 ∈ E \ toFam n D) (hT : e0 ∈ TK E (k - 1))
include hG hD hlow he0 hT
lemma numPoints_eq :
    numPoints (E \ toFam n D) (toPF n I.P0) (Mpow k) e0 =
      2 * (carriers n k I D (I.tag (canon e0))).length := by
  classical
  unfold numPoints
  congr 1
  rw [← List.toFinset_card_of_nodup (carriers_nodup _)]
  symm
  apply Finset.card_bij (fun f _ => toFS n [f.1, f.2])
  · intro f hf
    rw [List.mem_toFinset] at hf
    obtain ⟨u, v, rfl, _, ha, hu, hv⟩ := mem_carriers_gen hG hD hlow he0 hT hf
    have hT2 : toFS n [u.val, v.val] = {u, v} := by
      ext x; simp [mem_toFS, Fin.ext_iff]
    simp only [hT2]
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair ha.1⟩, u, by simp, v, by simp, ha⟩
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro f hf g hg heq
    rw [List.mem_toFinset] at hf hg
    obtain ⟨u, v, rfl, hlt, -, -, -⟩ := mem_carriers_gen hG hD hlow he0 hT hf
    obtain ⟨u', v', rfl, hlt', -, -, -⟩ := mem_carriers_gen hG hD hlow he0 hT hg
    simp only at heq
    have h1 : u ∈ toFS n [u'.val, v'.val] := by rw [← heq]; simp [mem_toFS]
    have h2 : v ∈ toFS n [u'.val, v'.val] := by rw [← heq]; simp [mem_toFS]
    have h3 : u' ∈ toFS n [u.val, v.val] := by rw [heq]; simp [mem_toFS]
    simp only [mem_toFS, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsub, hcard⟩, u, hu, v, hv, ha⟩ := hs
    have hs2 : ({u, v} : Finset (Fin n)) = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hcard, Finset.card_pair ha.1]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha.1) with hlt | hlt
    · refine ⟨(u.val, v.val), List.mem_toFinset.2
        ((mem_carriers_fin hG hD hlow he0 hT _ _).2 ⟨hlt, ha, hsub hu, hsub hv⟩), ?_⟩
      rw [← hs2]; ext x; simp [mem_toFS, Fin.ext_iff]
    · refine ⟨(v.val, u.val), List.mem_toFinset.2
        ((mem_carriers_fin hG hD hlow he0 hT _ _).2 ⟨hlt, avail_symm' ha, hsub hv, hsub hu⟩), ?_⟩
      rw [← hs2]; ext x; simp [mem_toFS, Fin.ext_iff, or_comm]
lemma pairPts_eq {u v : Fin n} (hc : (u.val, v.val) ∈ carriers n k I D (I.tag (canon e0))) :
    pairPts I D (I.tag (canon e0)) (u.val, v.val) =
      [(I.pt u v 0, beta I u v 0 e0), (I.pt u v 1, beta I u v 1 e0)] := by
  obtain ⟨_, ha, hu, hv⟩ := (mem_carriers_fin hG hD hlow he0 hT _ _).1 hc
  obtain ⟨x, hf⟩ : ∃ x, (linkOf I D u.val v.val).find?
      (fun x => decide (x.1 = I.tag (canon e0))) = some x := by
    cases hf : (linkOf I D u.val v.val).find? (fun x => decide (x.1 = I.tag (canon e0))) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      exact hf _ ((mem_linkOf hG hD ha _).2 ⟨e0, he0, hu, hv, rfl⟩) (by simp)
    | some x => exact ⟨x, rfl⟩
  have hx := List.mem_of_find?_eq_some hf
  have hx1 := List.find?_some hf
  obtain ⟨e, he, hue, hve, rfl⟩ := (mem_linkOf hG hD ha x).1 hx
  simp only [decide_eq_true_eq] at hx1
  have := hG.tag_inj e (mem_TK hlow he hue hve ha) e0 hT hx1
  subst this
  simp only [pairPts, hf]
lemma ptsL_eq :
    ptsL I D (I.tag (canon e0)) (carriers n k I D (I.tag (canon e0))) =
      (carriers n k I D (I.tag (canon e0))).flatMap (fun f =>
        [(I.pt f.1 f.2 0, beta I f.1 f.2 0 e0), (I.pt f.1 f.2 1, beta I f.1 f.2 1 e0)]) := by
  unfold ptsL
  apply List.flatMap_congr
  intro f hf
  obtain ⟨u, v, rfl, -⟩ := mem_carriers_gen hG hD hlow he0 hT hf
  exact pairPts_eq hG hD hlow he0 hT hf
lemma length_ptsL :
    (ptsL I D (I.tag (canon e0)) (carriers n k I D (I.tag (canon e0)))).length =
      2 * (carriers n k I D (I.tag (canon e0))).length := by
  rw [ptsL_eq hG hD hlow he0 hT]
  generalize carriers n k I D (I.tag (canon e0)) = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
      List.length_nil]; ring
lemma ptsL_fst_nodup :
    ((ptsL I D (I.tag (canon e0)) (carriers n k I D (I.tag (canon e0)))).map Prod.fst).Nodup := by
  rw [ptsL_eq hG hD hlow he0 hT, List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro f hf
    obtain ⟨h1, h2⟩ := carriers_sub hf
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro h
    have := (hG.pt_inj _ _ 0 _ _ 1 h1 h2 h1 h2 (by norm_num) (by norm_num) h).2.2
    exact absurd this (by norm_num)
  · refine (carriers_nodup _).imp_of_mem ?_
    intro f g hf hg hfg x hx hy
    obtain ⟨h1, h2⟩ := carriers_sub hf
    obtain ⟨h1', h2'⟩ := carriers_sub hg
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    apply hfg
    have key : ∀ ℓ ℓ' : ℕ, ℓ < 2 → ℓ' < 2 → I.pt f.1 f.2 ℓ = I.pt g.1 g.2 ℓ' → f = g := by
      intro ℓ ℓ' hℓ hℓ' h
      obtain ⟨a, b, -⟩ := hG.pt_inj _ _ _ _ _ _ h1 h2 h1' h2' hℓ hℓ' h
      exact Prod.ext a b
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact key 0 0 (by norm_num) (by norm_num) h
    · exact key 0 1 (by norm_num) (by norm_num) h
    · exact key 1 0 (by norm_num) (by norm_num) h
    · exact key 1 1 (by norm_num) (by norm_num) h
lemma ptsL_spec {p : F × F}
    (hp : p ∈ ptsL I D (I.tag (canon e0)) (carriers n k I D (I.tag (canon e0)))) :
    (∀ w : Fin n, p.1 ≠ I.pole w.val) ∧ p.2 = ∑ w ∈ e0, (p.1 - I.pole w.val)⁻¹ := by
  rw [ptsL_eq hG hD hlow he0 hT, List.mem_flatMap] at hp
  obtain ⟨f, hf, hp⟩ := hp
  obtain ⟨h1, h2⟩ := carriers_sub hf
  have hmin : min f.1 f.2 = f.1 := min_eq_left h1.le
  have hmax : max f.1 f.2 = f.2 := max_eq_right h1.le
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨fun w => hG.pt_ne_pole _ _ _ _ h1 h2 (by norm_num) w.isLt, ?_⟩
    simp only [beta, hmin, hmax]
  · refine ⟨fun w => hG.pt_ne_pole _ _ _ _ h1 h2 (by norm_num) w.isLt, ?_⟩
    simp only [beta, hmin, hmax]
end edge
end HypRecov.ALG

end
section
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
lemma canon_filter (S : Finset (Fin n)) (q : ℕ → Bool) :
    (canon S).filter q = canon (S.filter (fun w => q w.val = true)) := by
  unfold canon
  rw [List.filter_filter]
  apply List.filter_congr
  intro i hi
  have hi' : i < n := List.mem_range.1 hi
  by_cases hq : q i = true
  · simp [hq, Finset.mem_filter]
  · simp only [Bool.not_eq_true] at hq
    simp [hq, Finset.mem_filter]
lemma recon_core (hG : Good n r k E I) (X : Finset (Fin n)) (pts : List (F × F))
    (hlen : 2 * X.card ≤ pts.length) (hdist : (pts.map Prod.fst).Nodup)
    (havoid : ∀ p ∈ pts, ∀ w : Fin n, p.1 ≠ I.pole w.val)
    (hval : ∀ p ∈ pts, p.2 = ∑ w ∈ X, (p.1 - I.pole w.val)⁻¹) :
    ∃ Q, LA.ratRecon X.card pts = some Q ∧
      ∀ w : Fin n, (LA.pEval Q (I.pole w.val) = 0 ↔ w ∈ X) := by
  set zs := (canon X).map (fun w => I.pole w) with hzs
  have hpole : ∀ a ∈ canon X, ∀ b ∈ canon X, I.pole a = I.pole b → a = b :=
    fun a ha b hb h => hG.pole_inj a b (canon_lt X a ha) (canon_lt X b hb) h
  have hnd : zs.Nodup := (canon_nodup X).map_on hpole
  have hl : zs.length = X.card := by rw [hzs, List.length_map, length_canon]
  have hmemz : ∀ w : Fin n, I.pole w.val ∈ zs ↔ w ∈ X := by
    intro w
    rw [hzs, List.mem_map]
    constructor
    · rintro ⟨a, ha, h⟩
      have := hG.pole_inj a w.val (canon_lt X a ha) w.isLt h
      subst this
      exact (mem_canon_fin X w).1 ha
    · intro hw; exact ⟨w.val, (mem_canon_fin X w).2 hw, rfl⟩
  refine ⟨LA.pFromRoots zs, LA.ratRecon_spec X.card pts zs hnd hl hlen ?_ ?_, ?_⟩
  · exact hdist.sublist ((List.take_sublist _ _).map _)
  · intro p hp
    have hp' := List.mem_of_mem_take hp
    refine ⟨?_, ?_⟩
    · intro hz
      rw [hzs, List.mem_map] at hz
      obtain ⟨a, ha, h⟩ := hz
      exact havoid p hp' ⟨a, canon_lt X a ha⟩ h.symm
    · rw [hval p hp', hzs, List.map_map, ← sum_canon X (fun w => (p.1 - I.pole w)⁻¹)]
      rfl
  · intro w
    rw [LA.pEval_eq, LA.toPoly_pFromRoots, LA.eval_fromRoots_eq_zero_iff, hmemz]
lemma recon_eq (hG : Good n r k E I) {K U e0 : Finset (Fin n)} (hK : K ⊆ e0) (hU : e0 ⊆ U)
    (he : e0.card = r) (pts : List (F × F)) (hdist : (pts.map Prod.fst).Nodup)
    (havoid : ∀ p ∈ pts, ∀ w : Fin n, p.1 ≠ I.pole w.val)
    (hval : ∀ p ∈ pts, p.2 = ∑ w ∈ e0, (p.1 - I.pole w.val)⁻¹)
    (htest : 2 * min (r - K.card) (U.card - r) ≤ pts.length) :
    recon r I (canon K) (canon U) pts = some (canon e0) := by
  have hUc := Finset.card_sdiff_add_card_eq_card hU
  have hKc := Finset.card_sdiff_add_card_eq_card hK
  unfold recon
  rw [length_canon, length_canon]
  split_ifs with hb
  ·
    have hX : (U \ e0).card = U.card - r := by omega
    obtain ⟨Q, hQ, hroot⟩ := recon_core hG (U \ e0)
      (pts.map (fun p => (p.1, cauchyL I p.1 (canon U) - p.2))) (by
        rw [List.length_map]; have := min_eq_right hb; rw [min_comm] at this; omega)
      (by rw [List.map_map]; exact hdist)
      (by intro p hp; rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; exact havoid q hq)
      (by
        intro p hp
        rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        simp only
        rw [hval q hq, Finset.sum_sdiff_eq_sub hU, cauchyL, sum_canon U (fun w => (q.1 - I.pole w)⁻¹)])
    rw [← hX, hQ]
    simp only [Option.some.injEq]
    rw [canon_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, hroot,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
    · intro h; exact ⟨hU h, fun h' => h'.2 h⟩
  ·
    have hX : (e0 \ K).card = r - K.card := by omega
    obtain ⟨Q, hQ, hroot⟩ := recon_core hG (e0 \ K)
      (pts.map (fun p => (p.1, p.2 - cauchyL I p.1 (canon K)))) (by
        rw [List.length_map]
        have : min (r - K.card) (U.card - r) = r - K.card := min_eq_left (by omega)
        omega)
      (by rw [List.map_map]; exact hdist)
      (by intro p hp; rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; exact havoid q hq)
      (by
        intro p hp
        rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        simp only
        rw [hval q hq, Finset.sum_sdiff_eq_sub hK, cauchyL, sum_canon K (fun w => (q.1 - I.pole w)⁻¹)])
    rw [← hX, hQ]
    simp only [Option.some.injEq]
    rw [canon_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter, Bool.or_eq_true, decide_eq_true_eq, hroot, mem_canon_fin,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨_, h | h⟩
      · exact hK h
      · exact h.1
    · intro h
      refine ⟨hU h, ?_⟩
      by_cases hk : w ∈ K
      · exact Or.inl hk
      · exact Or.inr ⟨h, hk⟩
lemma spansB_canon {P : List ℕ} (hP : WFPart n P) (s : Finset (Fin n)) :
    spansB P (canon s) = true ↔ Spans (toPF n P) s := by
  unfold spansB Spans
  simp only [List.any_eq_true, decide_eq_true_eq, ne_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨ha', ha⟩ := mem_canon.1 ha
    obtain ⟨hb', hb⟩ := mem_canon.1 hb
    exact ⟨_, ha, _, hb, fun h => hab ((toPF_eq_iff hP _ _).1 h)⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a.val, (mem_canon_fin s a).2 ha, b.val, (mem_canon_fin s b).2 hb,
      fun h => hab ((toPF_eq_iff hP _ _).2 h)⟩
lemma known_sub' (J : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n) (M : ℕ) (e : Finset (Fin n)) :
    knownMembers J P₀ M e ⊆ e := by
  classical
  intro x hx
  unfold knownMembers at hx
  exact (Finset.mem_filter.1 hx).2.1
lemma sub_envelope' {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ}
    {e : Finset (Fin n)} (he : e ∈ J) : e ⊆ envelope J P₀ M e := by
  classical
  intro v hv
  unfold envelope
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro p hp
    have hpe := known_sub' J P₀ M e hp
    by_cases hpv : v = p
    · exact Or.inl hpv
    · refine Or.inr ⟨Ne.symm hpv, Or.inr ?_⟩
      unfold codeg
      exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hpe, hv⟩⟩
  · rintro ⟨p, hp, _, h⟩
    exact h ⟨known_sub' J P₀ M e hp, hv⟩
open Classical in
theorem decodeTag_eq (hG : Good n r k E I) (hD : Genuine n k E D) (hlow : CrossLow n k E I)
    {P : List ℕ} (hP : WFPart n P) (hE : ∀ e ∈ E, e.card = r)
    {e0 : Finset (Fin n)} (he0 : e0 ∈ E \ toFam n D) (hT : e0 ∈ TK E (k - 1)) :
    decodeTag n r k I P D (I.tag (canon e0)) =
      if CompletionTest r (E \ toFam n D) (toPF n I.P0) (Mpow k) e0 ∧ Spans (toPF n P) e0 then
        some (canon e0) else none := by
  have her : e0.card = r := hE e0 (Finset.mem_sdiff.1 he0).1
  have hlen := length_ptsL hG hD hlow he0 hT
  unfold decodeTag
  simp only []
  rw [envL_eq_canon hG hD hlow he0 hT, knownL_eq_canon hG hD hlow he0 hT, length_canon,
    length_canon, ← numPoints_eq hG hD hlow he0 hT]
  by_cases hC : CompletionTest r (E \ toFam n D) (toPF n I.P0) (Mpow k) e0
  · have hC' := hC
    unfold CompletionTest at hC'
    rw [if_pos hC']
    rw [recon_eq hG (known_sub' _ _ _ _) (sub_envelope' he0) her _
      (ptsL_fst_nodup hG hD hlow he0 hT)
      (fun p hp => (ptsL_spec hG hD hlow he0 hT hp).1)
      (fun p hp => (ptsL_spec hG hD hlow he0 hT hp).2)
      (by rw [hlen, ← numPoints_eq hG hD hlow he0 hT]; exact hC')]
    simp only [length_canon, her, decide_true, Bool.and_true]
    by_cases hS : Spans (toPF n P) e0
    · rw [if_pos ((spansB_canon hP e0).2 hS), if_pos ⟨hC, hS⟩]
    · have : ¬ spansB P (canon e0) = true := fun h => hS ((spansB_canon hP e0).1 h)
      rw [if_neg this, if_neg (fun h => hS h.2)]
  · have hC' := hC
    unfold CompletionTest at hC'
    rw [if_neg hC', if_neg (fun h => hC h.1)]
end HypRecov.ALG

end
section
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
theorem complStep_qualifies (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hlow : CrossLow n k E I) (hD : Genuine n k E D) {P : List ℕ} (hP : WFPart n P)
    {e : List ℕ} (h : complStep n r k I P D = some e) :
    ∃ e0 : Finset (Fin n), e = canon e0 ∧
      Qualifies r (E \ toFam n D) (toPF n I.P0) (toPF n P) (Mpow k) e0 := by
  classical
  unfold complStep at h
  obtain ⟨u, hu, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
  have hu' : u < n := List.mem_range.1 hu
  have hv' : v < n := List.mem_range.1 hv
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨_, hav⟩ := hc
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  have ha := (availB_iff hG hD ⟨u, hu'⟩ ⟨v, hv'⟩).1 hav
  obtain ⟨e0, he0, hue, hve, rfl⟩ := (mem_linkOf hG hD ha x).1 hx
  have hT := mem_TK hlow he0 hue hve ha
  rw [decodeTag_eq hG hD hlow hP hE he0 hT] at h
  split_ifs at h with hq
  obtain ⟨hC, hS⟩ := hq
  simp only [Option.some.injEq] at h
  exact ⟨e0, h.symm, he0, ⟨_, hue, _, hve, ha⟩, hC, hS⟩
theorem complStep_sound (_hk : 3 ≤ k) (_hr : 2 ≤ r) (_hrn : r ≤ n) (hE : ∀ e ∈ E, e.card = r)
    (hG : Good n r k E I) (hlow : CrossLow n k E I) (hD : Genuine n k E D) {P : List ℕ}
    (hP : WFPart n P) (_hco : Coarsens (toPF n I.P0) (toPF n P)) (_hsafe : Safe E k (toPF n P))
    {e : List ℕ} (h : complStep n r k I P D = some e) :
    toFS n e ∈ E \ toFam n D ∧ e = canon (toFS n e) ∧ Spans (toPF n P) (toFS n e) := by
  obtain ⟨e0, rfl, he0, -, -, hS⟩ := complStep_qualifies hE hG hlow hD hP h
  rw [toFS_canon]
  exact ⟨he0, rfl, hS⟩
end HypRecov.ALG

end
section
namespace HypRecov.ALG
open HypRecov
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F} {D : List (List ℕ)}
theorem complStep_ne_none_of (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I)
    (hlow : CrossLow n k E I) (hD : Genuine n k E D) {P : List ℕ} (hP : WFPart n P)
    (hq : ∃ e, Qualifies r (E \ toFam n D) (toPF n I.P0) (toPF n P) (Mpow k) e) :
    complStep n r k I P D ≠ none := by
  classical
  obtain ⟨e0, he0, ⟨u, hu, v, hv, ha⟩, hC, hS⟩ := hq
  obtain ⟨a, b, hab, ha', hae, hbe⟩ : ∃ a b : Fin n, a.val < b.val ∧
      avail (E \ toFam n D) (toPF n I.P0) (Mpow k) a b ∧ a ∈ e0 ∧ b ∈ e0 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha.1) with hlt | hlt
    · exact ⟨u, v, hlt, ha, hu, hv⟩
    · exact ⟨v, u, hlt, avail_symm' ha, hv, hu⟩
  have hT := mem_TK hlow he0 hae hbe ha'
  have hdec := decodeTag_eq hG hD hlow hP hE he0 hT
  rw [if_pos ⟨hC, hS⟩] at hdec
  intro hnone
  unfold complStep at hnone
  rw [List.findSome?_eq_none_iff] at hnone
  have h1 := hnone a.val (List.mem_range.2 a.isLt)
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 b.val (List.mem_range.2 b.isLt)
  have hc : (decide (a.val < b.val) && availB k I D a.val b.val) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hab, (availB_iff hG hD a b).2 ha'⟩
  rw [if_pos hc, List.findSome?_eq_none_iff] at h2
  have h3 := h2 _ ((mem_linkOf hG hD ha' _).2 ⟨e0, he0, hae, hbe, rfl⟩)
  simp only at h3
  rw [hdec] at h3
  exact Option.some_ne_none _ h3
theorem complStep_complete (_hk : 3 ≤ k) (_hr : 2 ≤ r) (_hrn : r ≤ n) (hE : ∀ e ∈ E, e.card = r)
    (hG : Good n r k E I) (hlow : CrossLow n k E I) (hD : Genuine n k E D) {P : List ℕ}
    (hP : WFPart n P) (_hco : Coarsens (toPF n I.P0) (toPF n P)) (_hsafe : Safe E k (toPF n P))
    (hq : ∃ e, Qualifies r (E \ toFam n D) (toPF n I.P0) (toPF n P) (Mpow k) e) :
    complStep n r k I P D ≠ none :=
  complStep_ne_none_of hE hG hlow hD hP hq
end HypRecov.ALG

end
section
open HypRecov
namespace HypRecov.ALG
variable {F : Type} [Field F] [DecidableEq F]
def alg1Dec (n r k : ℕ) (I : Iface F) (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) :
    Option (List (List ℕ)) :=
  alg1Res (complStep n r k I) n r k I orc
def alg1 (n r k : ℕ) (I : Iface F) (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) :
    Option (List (List ℕ)) × List (List (List ℕ) × List ℕ) :=
  alg1Gen (complStep n r k I) n r k I orc
theorem alg1_fst (n r k : ℕ) (I : Iface F) (orc : List (List ℕ) → List ℕ → Option (List (List ℕ))) :
    (alg1 n r k I orc).1 = alg1Dec n r k I orc := rfl
theorem c1_of {n r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I) :
    M.C1Spec (complStep n r k I) n r k E I :=
  fun _ _ _ hP hco hs hD h => complStep_sound hk hr hrn hE hG hG.cross_low hD hP hco hs h
theorem c2_of {n r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I) :
    M.C2Spec (complStep n r k I) n r k E I :=
  fun _ _ hP hco hs hD hq => complStep_complete hk hr hrn hE hG hG.cross_low hD hP hco hs hq
theorem alg1_correct {n r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I) :
    ∃ D, (alg1 n r k I (idealOrc n (k - 1) E)).1 = some D ∧
      crisp E k ⊆ toFam n D ∧ Genuine n k E D :=
  M.alg1Gen_correct hr hk hE hG (c1_of hr hrn hk hE hG) (c2_of hr hrn hk hE hG)
theorem alg1_local {n r k : ℕ} {I : Iface F}
    {orc orc' : List (List ℕ) → List ℕ → Option (List (List ℕ))}
    (hag : ∀ q ∈ (alg1 n r k I orc).2, orc q.1 q.2 = orc' q.1 q.2) :
    alg1 n r k I orc = alg1 n r k I orc' :=
  M.alg1Gen_local hag
theorem alg1_transcript {n r k : ℕ} {E : Finset (Finset (Fin n))} {I : Iface F}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k) (hE : ∀ e ∈ E, e.card = r) (hG : Good n r k E I) :
    (∀ q ∈ (alg1 n r k I (idealOrc n (k - 1) E)).2, Genuine n k E q.1) ∧
      ∀ orc : List (List ℕ) → List ℕ → Option (List (List ℕ)),
        (alg1 n r k I orc).2.length ≤ Bpass n k * (n * n) :=
  M.alg1Gen_transcript hr hk hE hG (c1_of hr hrn hk hE hG) (c2_of hr hrn hk hE hG)
end HypRecov.ALG

end


