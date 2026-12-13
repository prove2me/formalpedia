-- Prove2me | Definitions.hex_1c.hex_8b.Def_USubmissionJointThirtyQuad
-- name    : USubmissionJointThirtyQuad
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:44:42.297527+00:00
-- url     : https://prove2.me/theorems/1c8b0df6-f4fe-54f5-a5ed-b5a8886ad757
-- title:
--   U module Submission.JointThirtyQuad
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_0a.hex_9e.Def_USubmissionJointThirtyGeneric
import Definitions.hex_6b.hex_f2.Def_USubmissionJointThirtyRadicals

/-! A rank argument for closing the quadratic constraints on generic curve grids. -/
namespace GridRefinement.JointThirty

open Polynomial OAI.PlanarUnitDistances Set Submodule

variable {F : Type*} [Field F]

theorem independent_qRow_of_separators {ι : Type*} [Fintype ι] (p : ι → F × F)
    (h : ∀ i, ∃ c : Fin 6 → F, quad c (p i) ≠ 0 ∧ ∀ j, j ≠ i → quad c (p j) = 0) :
    LinearIndependent F (qRow ∘ p) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨c, hne, hz⟩ := h i
  have he (k : Fin 6) : ∑ j, a j * qRow (p j) k = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
      using congrFun ha k
  have he' : ∑ j, a j * quad c (p j) = 0 := by
    simp_rw [← qRow_dot, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, he, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero]) (by simp)] at he'
  exact (mul_eq_zero.mp he').resolve_right hne

theorem three_qRows_independent (p : Fin 3 → F × F)
    (hx : Function.Injective fun i => (p i).1) : LinearIndependent F (qRow ∘ p) := by
  apply independent_qRow_of_separators
  intro i
  let j := i + 1
  let k := i + 2
  have hj : j ≠ i := by dsimp [j]; decide +revert
  have hk : k ≠ i := by dsimp [k]; decide +revert
  have hcover (t : Fin 3) : t ≠ i → t = j ∨ t = k := by dsimp [j, k]; decide +revert
  let x := (p j).1
  let y := (p k).1
  let c : Fin 6 → F := ![x*y, -(x+y), 0, 1, 0, 0]
  have he (t : Fin 3) : quad c (p t) = ((p t).1 - x) * ((p t).1 - y) := by
    simp [quad, c]; ring
  refine ⟨c, ?_, ?_⟩
  · rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr (hx.ne hj.symm)) (sub_ne_zero.mpr (hx.ne hk.symm))
  · intro t ht
    rw [he]
    rcases hcover t ht with rfl | rfl <;> simp [x, y]

theorem four_qRows_independent (p : Fin 4 → F × F)
    (hx : Function.Injective fun i => (p i).1)
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (p i) (p j) (p k) ≠ 0) :
    LinearIndependent F (qRow ∘ p) := by
  apply independent_qRow_of_separators
  intro i
  let j := i + 1
  let k := i + 2
  let l := i + 3
  have hji : j ≠ i := by dsimp [j]; decide +revert
  have hki : k ≠ i := by dsimp [k]; decide +revert
  have hli : l ≠ i := by dsimp [l]; decide +revert
  have hjk : j ≠ k := by dsimp [j, k]; decide +revert
  have hcover (t : Fin 4) : t ≠ i → t = j ∨ t = k ∨ t = l := by dsimp [j, k, l]; decide +revert
  let x := (p l).1
  let A := (p k).1 - (p j).1
  let B := (p k).2 - (p j).2
  let C := B * (p j).1 - A * (p j).2
  let c : Fin 6 → F := ![-C*x, C+B*x, -A*x, -B, A, 0]
  have he (t : Fin 4) : quad c (p t) = area (p j) (p k) (p t) * ((p t).1 - x) := by
    simp [quad, area, A, B, C, c]; ring
  refine ⟨c, ?_, ?_⟩
  · rw [he]
    exact mul_ne_zero (harea j k i hjk hji hki) (sub_ne_zero.mpr (hx.ne hli.symm))
  · intro t ht
    rw [he]
    rcases hcover t ht with rfl | rfl | rfl <;> simp [x, area, mul_comm]

/-- In a dependent family of evaluation rows, some row outside any given
independent subfamily is in the span of the other rows. -/
theorem exists_row_span_other {α β : Type*} [Fintype α] [Fintype β]
    (v : α ⊕ β → Fin 6 → F) (hdep : ¬ LinearIndependent F v)
    (hind : LinearIndependent F (v ∘ Sum.inl)) :
    ∃ b : β, v (.inr b) ∈ span F (v '' {i | i ≠ .inr b}) := by
  classical
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hex : ∃ b, a (.inr b) ≠ 0 := by
    by_contra! h
    rw [Fintype.sum_sum_type] at ha
    have hl : ∑ j : α, a (.inl j) • v (.inl j) = 0 := by simpa [h] using ha
    have hh := Fintype.linearIndependent_iff.mp hind _ hl
    cases i with
    | inl i => exact hi (hh i)
    | inr i => exact hi (h i)
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, ?_⟩
  let W := span F (v '' {i | i ≠ .inr b})
  change v (.inr b) ∈ W
  have hs : ∑ i ∈ Finset.univ.erase (.inr b), a i • v i ∈ W := by
    apply Submodule.sum_mem
    intro j hj
    exact smul_mem _ _ (subset_span ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ha, zero_sub, neg_mem_iff] at hs
  have := smul_mem W (a (.inr b))⁻¹ hs
  simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul] using this

/-- A coefficient vector over a subfield which vanishes on all the other rows
vanishes on a dependent row, even if the row dependence is only over `F`. -/
theorem quad_zero_of_mem_span {C : Subfield F} (c : Fin 6 → C) (x : F × F)
    (s : Set (F × F)) (hx : qRow x ∈ span F (qRow '' s))
    (h : ∀ p ∈ s, quad (fun k => (c k : F)) p = 0) :
    quad (fun k => (c k : F)) x = 0 := by
  let φ : (Fin 6 → F) →ₗ[F] F :=
    ∑ k, (c k : F) • LinearMap.proj k
  have hφ (p : F × F) : φ (qRow p) = quad (fun k => (c k : F)) p := by
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    simp only [mul_comm (c _ : F), qRow_dot]
  rw [← hφ]
  apply LinearMap.mem_ker.mp
  apply (span_le.mpr ?_) hx
  rintro _ ⟨p, hp, rfl⟩
  exact LinearMap.mem_ker.mpr ((hφ p).trans (h p hp))

theorem quad_row_mem_span {C : Subfield F} (p : C × C) (s : Set (C × C))
    (h : ∀ c : Fin 6 → C, (∀ q ∈ s, quad c q = 0) → quad c p = 0) :
    qRow p ∈ span C (qRow '' s) := by
  let W := span C (qRow '' s)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  let c (k : Fin 6) := φ (Pi.single k 1)
  have he (q : C × C) : φ (qRow q) = quad c q := by
    rw [← qRow_dot]
    conv_lhs => rw [← Finset.univ_sum_single (qRow q), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have heq : Pi.single j (qRow q j) = qRow q j • (Pi.single j 1 : Fin 6 → C) := by
      ext k
      by_cases hj : k = j <;> simp [hj]
    rw [heq, map_smul]
    rfl
  rw [he]
  apply h
  intro q hq
  rw [← he]
  exact (Submodule.mem_dualAnnihilator _).mp hφ _ (subset_span ⟨q, hq, rfl⟩)

theorem map_quad {C : Subfield F} (c : Fin 6 → C) (p : C × C) :
    ((quad c p : C) : F) = quad (fun k => (c k : F)) ((p.1 : F), (p.2 : F)) := rfl

/-- The kernel of the old rows is determined over their coefficient field.
To test another constant row, it thus suffices to test quadratic coefficients in that field. -/
theorem quad_zero_of_constants {C : Subfield F} (p : C × C) (s : Set (C × C))
    (h : ∀ c : Fin 6 → C, (∀ q ∈ s, quad c q = 0) → quad c p = 0)
    (c : Fin 6 → F) (hc : ∀ q ∈ s, quad c ((q.1 : F), (q.2 : F)) = 0) :
    quad c ((p.1 : F), (p.2 : F)) = 0 := by
  let φ : (Fin 6 → F) →ₗ[F] F := ∑ k, c k • LinearMap.proj k
  have hφ (q : C × C) : φ (fun i => ((qRow q i : C) : F)) = quad c ((q.1 : F), (q.2 : F)) := by
    have hr : (fun i => ((qRow q i : C) : F)) = qRow ((q.1 : F), (q.2 : F)) := by
      funext i; fin_cases i <;> rfl
    rw [hr]
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    simp only [mul_comm (c _), qRow_dot]
  rw [← hφ]
  refine (show ∀ x ∈ span C (qRow '' s), φ (fun i => ((x i : C) : F)) = 0 from ?_) _
    (quad_row_mem_span p s h)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    rw [hφ]
    exact hc q hq
  | zero =>
    change φ 0 = 0
    exact map_zero φ
  | add x y _ _ hx hy =>
    change φ ((fun i => (x i : F)) + fun i => (y i : F)) = 0
    rw [map_add, hx, hy, zero_add]
  | smul a x _ hx =>
    change φ ((a : F) • fun i => (x i : F)) = 0
    rw [map_smul, hx, smul_zero]

private noncomputable def quadPoly {C : Type*} [Field C] (c : Fin 6 → C) : C[X][X] :=
  Polynomial.C (Polynomial.C (c 0) + Polynomial.C (c 1) * X + Polynomial.C (c 3) * X^2) +
  Polynomial.C (Polynomial.C (c 2) + Polynomial.C (c 4) * X) * X + Polynomial.C (Polynomial.C (c 5)) * X^2

theorem eval_quadPoly {C : Subfield F} (c : Fin 6 → C) (z w : F) :
    (quadPoly c).eval₂ (aeval z).toRingHom w = quad (fun k => (c k : F)) (z, w) := by
  simp only [quadPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_C, aeval_X, quad]
  change (c 0 : F) + (c 1 : F) * z + (c 3 : F) * z^2 +
    ((c 2 : F) + (c 4 : F) * z) * w + (c 5 : F) * w^2 = _
  ring

/-- A quadratic over `C` vanishing at a point with transcendental abscissa
on an absolutely irreducible curve vanishes on the whole curve. -/
theorem quad_zero_of_curve_generic [CharZero F] (B C : Subfield F) (hBC : B ≤ C)
    {f : B[X][X]} (hf : Irreducible (mapLocus (algebraMap B F) f)) (fd : f.natDegree ≠ 0)
    (p q : F × F) (ht : Transcendental C p.1)
    (hp : f.eval₂ (aeval p.1).toRingHom p.2 = 0)
    (hq : f.eval₂ (aeval q.1).toRingHom q.2 = 0)
    (c : Fin 6 → C) (hc : quad (fun k => (c k : F)) p = 0) :
    quad (fun k => (c k : F)) q = 0 := by
  let : Algebra B C := (Subfield.inclusion hBC).toAlgebra
  let : IsScalarTower B C F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : C[X][X] := mapLocus (algebraMap B C) f
  have hg : Irreducible g := irreducible_of_rowField B C hBC hf fd
  have hgd : g.natDegree ≠ 0 := (natDegree_mapLocus_inclusion B C hBC).trans_ne fd
  have hp' : g.eval₂ (aeval p.1).toRingHom p.2 = 0 := by
    rw [show g = mapLocus (algebraMap B C) f from rfl, eval₂_mapLocus_aeval]
    exact hp
  have hq' : g.eval₂ (aeval q.1).toRingHom q.2 = 0 := by
    rw [show g = mapLocus (algebraMap B C) f from rfl, eval₂_mapLocus_aeval]
    exact hq
  have hdiv : g ∣ quadPoly c := by
    by_contra hn
    exact (CurveSeparation.eval_ne_zero g _ hg hgd hn p.1 p.2 ht hp') ((eval_quadPoly _ _ _).trans hc)
  obtain ⟨r, hr⟩ := hdiv
  rw [← eval_quadPoly, hr, eval₂_mul, hq', zero_mul]

theorem quad_zero_of_plane_generic (C : Subfield F) (p q : F × F)
    (ht : AlgebraicIndependent C ![p.1, p.2]) (c : Fin 6 → C)
    (hc : quad (fun k => (c k : F)) p = 0) : quad (fun k => (c k : F)) q = 0 := by
  let Q : MvPolynomial (Fin 2) C := MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
    MvPolynomial.C (c 2) * MvPolynomial.X 1 + MvPolynomial.C (c 3) * (MvPolynomial.X 0)^2 +
    MvPolynomial.C (c 4) * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (c 5) * (MvPolynomial.X 1)^2
  have h (x : F × F) : MvPolynomial.aeval ![x.1, x.2] Q = quad (fun k => (c k : F)) x := by
    simp only [Q, quad, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hQ : Q = 0 := ht.eq_zero_of_aeval_eq_zero Q ((h p).trans hc)
  rw [← h q, hQ, map_zero]

/-- Dependent core evaluation rows imply closure on an entire generic side.
Specialize a row with nonzero dependence coefficient outside the independent
subfamily, then test with coefficients in the field of the other points. -/
theorem closure_of_generic_rows {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → F × F) (t : F × F)
    (hind : LinearIndependent F (qRow ∘ p ∘ Sum.inl))
    (hcard : 6 < Fintype.card α + Fintype.card β)
    (hgeneric : ∀ b : β, ∃ (C : Subfield F),
      (∀ j, j ≠ Sum.inr b → (p j).1 ∈ C ∧ (p j).2 ∈ C) ∧ t.1 ∈ C ∧ t.2 ∈ C ∧
      ∀ c : Fin 6 → C, quad (fun k => (c k : F)) (p (.inr b)) = 0 →
        quad (fun k => (c k : F)) t = 0)
    (c : Fin 6 → F) (hc : ∀ j, quad c (p j) = 0) : quad c t = 0 := by
  have hdep : ¬ LinearIndependent F (qRow ∘ p) := by
    intro h
    have hb := h.fintype_card_le_finrank
    simp only [Fintype.card_sum, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hb
    omega
  obtain ⟨b, hb⟩ := exists_row_span_other (qRow ∘ p) hdep hind
  obtain ⟨C, hC, htx, hty, ht⟩ := hgeneric b
  let idx := {j : α ⊕ β // j ≠ Sum.inr b}
  let p' (j : idx) : C × C := (⟨(p j).1, (hC j j.2).1⟩, ⟨(p j).2, (hC j j.2).2⟩)
  let t' : C × C := (⟨t.1, htx⟩, ⟨t.2, hty⟩)
  have he (x : F × F) : (x.1, x.2) = x := Prod.eta _
  change quad c ((t'.1 : F), (t'.2 : F)) = 0
  · rw [he]
    -- Use the coefficient field's span relation after extending scalars.
    have hC' : ∀ a : Fin 6 → C, (∀ q ∈ Set.range p', quad a q = 0) → quad a t' = 0 := by
      intro a ha
      apply (algebraMap C F).injective
      change ((quad a t' : C) : F) = 0
      rw [map_quad, he]
      apply ht
      refine quad_zero_of_mem_span a (p (.inr b)) (p '' {j | j ≠ .inr b}) ?_ ?_
      · rw [Set.image_image]
        exact hb
      · rintro q ⟨j, hj, rfl⟩
        have hz := congrArg (fun x : C => (x : F)) (ha (p' ⟨j, hj⟩) ⟨⟨j, hj⟩, rfl⟩)
        rwa [map_quad, show (((p' ⟨j, hj⟩).1 : F), ((p' ⟨j, hj⟩).2 : F)) = p j from he _] at hz
    have h := quad_zero_of_constants t' (Set.range p') hC' c (by
      rintro q ⟨j, rfl⟩
      exact hc j)
    exact h

def firstFour : Fin 4 → Fin 6 := Fin.castLE (by decide)
def firstThree : Fin 3 → Fin 5 := Fin.castLE (by decide)

/-- The four left and three right core rows suffice, provided each omitted
core point is generic relative to all the other vertices. -/
theorem quadClosure_of_generic_points (p : Fin 6 → F × F) (q : Fin 5 → F × F)
    (hp : Function.Injective fun i => (p i).1) (hq : Function.Injective fun j => (q j).1)
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (p i) (p j) (p k) ≠ 0)
    (hL : ∀ i, ∃ C : Subfield F,
      (∀ j, j ≠ i → (p j).1 ∈ C ∧ (p j).2 ∈ C) ∧ (∀ j, (q j).1 ∈ C ∧ (q j).2 ∈ C) ∧
      ∀ j, ∀ c : Fin 6 → C, quad (fun k => (c k : F)) (p i) = 0 →
        quad (fun k => (c k : F)) (p j) = 0)
    (hR : ∀ j, ∃ C : Subfield F,
      (∀ i, (p i).1 ∈ C ∧ (p i).2 ∈ C) ∧ (∀ k, k ≠ j → (q k).1 ∈ C ∧ (q k).2 ∈ C) ∧
      ∀ k, ∀ c : Fin 6 → C, quad (fun i => (c i : F)) (q j) = 0 →
        quad (fun i => (c i : F)) (q k) = 0) : QuadClosure p q := by
  have h4 : Function.Injective firstFour := Fin.castLE_injective _
  have h3 : Function.Injective firstThree := Fin.castLE_injective _
  intro c hc hd
  constructor
  · intro j
    by_cases hj : j.val < 4
    · exact hc j hj
    let v := Sum.elim (q ∘ firstThree) (p ∘ firstFour)
    refine closure_of_generic_rows v (p j) (three_qRows_independent _ (hq.comp h3)) (by decide)
      ?_ c (fun s => Sum.rec (fun k => hd _ k.2) (fun k => hc _ k.2) s)
    intro b
    obtain ⟨C, hcp, hcq, hg⟩ := hL (firstFour b)
    have ht := hcp j (fun h => hj (h ▸ b.2))
    refine ⟨C, ?_, ht.1, ht.2, hg j⟩
    intro k hk
    cases k with
    | inl k => exact hcq (firstThree k)
    | inr k => exact hcp _ (fun h => hk (congrArg Sum.inr (h4 h)))
  · intro j
    by_cases hj : j.val < 3
    · exact hd j hj
    let v := Sum.elim (p ∘ firstFour) (q ∘ firstThree)
    have hi := four_qRows_independent (p ∘ firstFour) (hp.comp h4)
      (fun a b d ha hb hd => harea _ _ _ (h4.ne ha) (h4.ne hb) (h4.ne hd))
    refine closure_of_generic_rows v (q j) hi (by decide) ?_ c
      (fun s => Sum.rec (fun k => hc _ k.2) (fun k => hd _ k.2) s)
    intro b
    obtain ⟨C, hcp, hcq, hg⟩ := hR (firstThree b)
    have ht := hcq j (fun h => hj (h ▸ b.2))
    refine ⟨C, ?_, ht.1, ht.2, hg j⟩
    intro k hk
    cases k with
    | inl k => exact hcp (firstFour k)
    | inr k => exact hcq _ (fun h => hk (congrArg Sum.inr (h3 h)))

section Geometry

variable [CharZero F] (B : Subfield F)

/-- The subfield with the parameters of one point omitted. -/
abbrev omitPointField {n : ℕ} {δ ρ : Type*} (X : Fin n × δ → F) (Y : ρ → F) (i : Fin n) : Subfield F :=
  (PositionField B (Sum.elim (fun p : {j : Fin n // j ≠ i} × δ => X (p.1.1, p.2)) Y)).toSubfield

omit [CharZero F] in
theorem ai_swap {ι κ : Type*} {x : ι → F} {y : κ → F}
    (h : AlgebraicIndependent B (Sum.elim x y)) : AlgebraicIndependent B (Sum.elim y x) := by
  convert h.comp (Equiv.sumComm κ ι) (Equiv.sumComm κ ι).injective using 1
  funext s
  cases s <;> rfl

omit [CharZero F] in
/-- A dependent ordinate can be included in any position field whose parameters contain its abscissa. -/
theorem ordinate_mem_positions {ρ : Type*} (r : ρ → F) (i : ρ) (w : F)
    {f : B[X][X]} (hf : f ≠ 0) (ht : Transcendental B (r i))
    (hroot : f.eval₂ (aeval (r i)).toRingHom w = 0) : w ∈ PositionField B r := by
  rw [mem_algebraicClosure_iff]
  apply second_coordinate_algebraic f hf (r i) w ht _ _ hroot
  · intro x hx
    exact (IntermediateField.adjoin B (range r)).algebraMap_mem (⟨x, hx⟩ : B)
  · exact IntermediateField.subset_adjoin B _ ⟨i, rfl⟩

omit [CharZero F] in
/-- In a curve block, any point other than the omitted point has both coordinates in the constants. -/
theorem omitPointField_curve_mem {n : ℕ} {ρ : Type*} (x y : Fin n → F) (Y : ρ → F)
    {f : B[X][X]} (hf : f ≠ 0) (hroot : OnCurve B f x y)
    (hai : AlgebraicIndependent B (CurveParameters x)) (i j : Fin n) (hj : j ≠ i) :
    x j ∈ omitPointField B (CurveParameters x) Y i ∧ y j ∈ omitPointField B (CurveParameters x) Y i := by
  let r : ({k : Fin n // k ≠ i} × Fin 1) ⊕ ρ → F :=
    Sum.elim (fun p => CurveParameters x (p.1.1, p.2)) Y
  exact ⟨position_parameter_mem r (Sum.inl (⟨j, hj⟩, 0)),
    ordinate_mem_positions B r (Sum.inl (⟨j, hj⟩, 0)) _ hf (hai.transcendental (j, 0)) (hroot j)⟩

/-- Four generic noncollinear curve points and three independent plane points
close the quadratic constraints on the entire grid. -/
theorem cp_quadClosure (P : GridPositions F 6 5) (f : B[X][X])
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (fd : f.natDegree ≠ 0)
    (left : OnCurve B f P.z P.w)
    (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b)))
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (pcPoint P i) (pcPoint P j) (pcPoint P k) ≠ 0) :
    QuadClosure (pcPoint P) (pcAnchor P) := by
  have hz := cp_hz P joint
  have hfn := cp_f_ne_zero hf
  apply quadClosure_of_generic_points _ _ (cp_inj_left P hz) (cp_inj_anchor_a P (cp_hV P joint)) harea
  · intro i
    let C := curvePlaneRowField B P i
    refine ⟨C, fun k hk => ⟨curvePlaneRow_z_mem B P i hk,
      curvePlaneRow_w_mem B P hfn hz left i hk⟩,
      fun j => ⟨curvePlaneRow_anchor_mem B P i j 0, curvePlaneRow_anchor_mem B P i j 1⟩, ?_⟩
    intro j c hc
    exact quad_zero_of_curve_generic B C (fun _ hx => curvePlaneRow_base_mem B P i hx) hf fd
      _ _ (curvePlaneRow_transcendental B P joint i) (left i) (left j) c hc
  · intro j
    let r : ({k : Fin 5 // k ≠ j} × Fin 2) ⊕ (Fin 6 × Fin 1) → F :=
      Sum.elim (fun p => PlaneParameters P.a P.b (p.1.1, p.2)) (CurveParameters P.z)
    let C := (PositionField B r).toSubfield
    refine ⟨C, ?_, ?_, ?_⟩
    · intro i
      exact ⟨position_parameter_mem r (Sum.inr (i, 0)),
        ordinate_mem_positions B r (Sum.inr (i, 0)) _ hfn (hz.transcendental (i, 0)) (left i)⟩
    · intro k hk
      exact ⟨position_parameter_mem r (Sum.inl (⟨k, hk⟩, 0)),
        position_parameter_mem r (Sum.inl (⟨k, hk⟩, 1))⟩
    · intro k c hc
      have h := independent_row_block B (PlaneParameters P.a P.b) (CurveParameters P.z) (ai_swap B joint) j
      exact quad_zero_of_plane_generic C (pcAnchor P j) (pcAnchor P k) h c hc

/-- For two irreducible curve blocks, genericity gives quadratic closure without
assuming that the defining polynomial is itself quadratic. -/
theorem cc_quadClosure (P : GridPositions F 6 5) (f g : B[X][X])
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (hg : Irreducible (mapLocus (algebraMap B F) g))
    (fd : f.natDegree ≠ 0) (gd : g.natDegree ≠ 0)
    (left : OnCurve B f P.z P.w) (right : OnCurve B g P.a P.b)
    (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a))
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (pcPoint P i) (pcPoint P j) (pcPoint P k) ≠ 0) :
    QuadClosure (pcPoint P) (pcAnchor P) := by
  have hz : AlgebraicIndependent B (CurveParameters P.z) := joint.comp Sum.inl Sum.inl_injective
  have ha : AlgebraicIndependent B P.a := joint.comp Sum.inr Sum.inr_injective
  have hfn := cp_f_ne_zero hf
  have hgn := cp_f_ne_zero hg
  apply quadClosure_of_generic_points _ _ (cp_inj_left P hz) ha.injective harea
  · intro i
    let C := curveCurveRowField B P i
    refine ⟨C, fun k hk => ⟨curveCurveRow_z_mem B P i hk,
      curveCurveRow_w_mem B P hfn hz left i hk⟩,
      fun j => ⟨curveCurveRow_a_mem B P i j, curveCurveRow_b_mem B P hgn ha right i j⟩, ?_⟩
    intro j c hc
    exact quad_zero_of_curve_generic B C (fun _ hx => curveCurveRow_base_mem B P i hx) hf fd
      _ _ (curveCurveRow_transcendental B P joint i) (left i) (left j) c hc
  · intro j
    let r : ({k : Fin 5 // k ≠ j} × Fin 1) ⊕ (Fin 6 × Fin 1) → F :=
      Sum.elim (fun p => CurveParameters P.a (p.1.1, p.2)) (CurveParameters P.z)
    let C := (PositionField B r).toSubfield
    have hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.a) (CurveParameters P.z)) := by
      let e : (Fin 5 × Fin 1) ⊕ (Fin 6 × Fin 1) → Fin 5 ⊕ (Fin 6 × Fin 1) := Sum.map Prod.fst id
      have he : Function.Injective e := Sum.map_injective.mpr ⟨fun x y h => Prod.ext h (Subsingleton.elim _ _), Function.injective_id⟩
      convert (ai_swap B joint).comp e he using 1
      funext s
      cases s <;> rfl
    refine ⟨C, ?_, omitPointField_curve_mem B P.a P.b (CurveParameters P.z) hgn right
      (hj.comp Sum.inl Sum.inl_injective) j, ?_⟩
    · intro i
      exact ⟨position_parameter_mem r (Sum.inr (i, 0)),
        ordinate_mem_positions B r (Sum.inr (i, 0)) _ hfn (hz.transcendental (i, 0)) (left i)⟩
    · intro k c hc
      exact quad_zero_of_curve_generic B C (fun _ h => position_base_mem r h) hg gd _ _
        ((independent_row_block B (CurveParameters P.a) (CurveParameters P.z) hj j).transcendental 0) (right j) (right k) c hc

end Geometry

end GridRefinement.JointThirty


