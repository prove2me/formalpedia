-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P23.physical_covariant_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:21:30.404505+00:00
-- url     : https://prove2.me/submissions/34cfc853-44e8-40bc-94ac-c1622bc22eb6

import Theorems.hex_43.hex_7b.Thm_QAlgorithms_Papers_Independent_Gap48_P23_choi_basis_change
import Theorems.hex_ab.hex_93.Thm_QAlgorithms_Papers_Independent_Gap48_P23_dicke_matrix_action
import Theorems.hex_79.hex_1a.Thm_QAlgorithms_Papers_Independent_Gap48_P23_dual_cg_decomposition
import Theorems.hex_1a.hex_16.Thm_QAlgorithms_Papers_Independent_Gap48_P23_polynomial_irrep_irreducible
import Theorems.hex_c7.hex_a4.Thm_QAlgorithms_Papers_Independent_Gap48_P23_polynomial_irrep_properties
import Theorems.hex_99.hex_2a.Thm_QAlgorithms_Papers_Independent_Gap48_P23_extremal_matrix_units
import Theorems.hex_39.hex_e2.Thm_QAlgorithms_Papers_Independent_Gap48_P23_coherent_pure_image

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Gap48.P23

open Information100.P21 (Op)
open Support21.P18 (symmetricAction qubitOperatorPower occupationEmbedding siteReduction
  bitIndex pureLaw estimationEffect estimationWeight orthogonalDensity measurementNot symmetricQubitKet)

local notation "U₂" => Matrix.unitaryGroup (Fin 2) ℂ

private theorem representation_bridge (ell : ℕ) (M : Op (Fin 2)) :
    polynomialIrrep ell M = symmetricAction ell M :=
  (dicke_matrix_action ell M).2.symm

private theorem block_eq {i j : Type*} (A : Op i) (B : Op j) :
    blockDiagonal A B = fromBlocks A 0 0 B := by
  ext a b
  cases a <;> cases b <;> rfl

private def IrreducibleFamily {i : Type*} [Fintype i] (T : U₂ → Op i) : Prop :=
  ∀ S : Submodule ℂ (i → ℂ),
    (∀ U : U₂, U.val.det = 1 → ∀ v ∈ S, (T U).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤

/- Schur’s lemma for the two concrete determinant-one representations. -/
private theorem scalar_of_commutes {i : Type*} [Fintype i] [DecidableEq i] [Nonempty i]
    {T : U₂ → Op i} (hT : IrreducibleFamily T) (A : Op i)
    (h : ∀ U : U₂, U.val.det = 1 → A * T U = T U * A) :
    ∃ a : ℂ, A = a • (1 : Op i) := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (toLin' A)
  have htop : Module.End.eigenspace (toLin' A) a = ⊤ := by
    apply (hT _ ?_).resolve_left (Module.End.hasEigenvalue_iff.mp ha)
    intro U hU v hv
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv ⊢
    rw [mulVec_mulVec, h U hU, ← mulVec_mulVec, hv, mulVec_smul]
  refine ⟨a, toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  have hv : v ∈ Module.End.eigenspace (toLin' A) a := htop.symm ▸ Submodule.mem_top
  simpa using Module.End.mem_eigenspace_iff.mp hv

private theorem zero_of_intertwines {i j : Type*}
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    {T : U₂ → Op i} {R : U₂ → Op j} (hT : IrreducibleFamily T) (hR : IrreducibleFamily R)
    (hne : Fintype.card i ≠ Fintype.card j) (A : Matrix j i ℂ)
    (h : ∀ U : U₂, U.val.det = 1 → A * T U = R U * A) : A = 0 := by
  let f := toLin' A
  have hf (U : U₂) (hU : U.val.det = 1) (v : i → ℂ) :
      f ((T U).mulVec v) = (R U).mulVec (f v) := by
    change A.mulVec ((T U).mulVec v) = (R U).mulVec (A.mulVec v)
    rw [mulVec_mulVec, mulVec_mulVec, h U hU]
  rcases hT f.ker (fun U hU v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hf U hU, hv, mulVec_zero]) with hker | hker
  · rcases hR f.range (fun U hU v hv => by
      obtain ⟨w, rfl⟩ := hv
      exact ⟨(T U).mulVec w, hf U hU w⟩) with hrange | hrange
    · have hf0 : f = 0 := LinearMap.range_eq_bot.mp hrange
      apply toLin'.injective
      simpa only [map_zero] using hf0
    · exfalso
      let e := LinearEquiv.ofBijective f
        ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
      apply hne
      simpa [Module.finrank_pi_fintype] using e.finrank_eq
  · have hf0 : f = 0 := by
      apply LinearMap.ext
      intro x
      have hx : x ∈ f.ker := hker.symm ▸ Submodule.mem_top
      simpa using hx
    apply toLin'.injective
    simpa only [map_zero] using hf0

private theorem lower_irreducible {ell : ℕ} (hell : 1 ≤ ell) :
    IrreducibleFamily (fun U : U₂ => lowerDualAction ell U.val) := by
  cases ell with
  | zero => omega
  | succ n =>
    intro S hS
    exact polynomial_irrep_irreducible n S hS

private theorem scalar_blocks (ell : ℕ) (hell : 1 ≤ ell)
    (J : Op (Fin ell ⊕ Fin (ell + 2)))
    (hJ : ∀ U : U₂, U.val.det = 1 →
      J * blockDiagonal (lowerDualAction ell U.val) (polynomialIrrep (ell + 1) U.val) =
      blockDiagonal (lowerDualAction ell U.val) (polynomialIrrep (ell + 1) U.val) * J) :
    ∃ a b : ℂ, J = blockDiagonal (a • (1 : Op (Fin ell))) (b • (1 : Op (Fin (ell + 2)))) := by
  have blocks (U : U₂) (hU : U.val.det = 1) := by
    have heq := hJ U hU
    nth_rw 1 2 [← fromBlocks_toBlocks J] at heq
    simp only [block_eq, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add] at heq
    exact heq
  have : Nonempty (Fin ell) := ⟨⟨0, by omega⟩⟩
  have hlo := lower_irreducible hell
  have hhi : IrreducibleFamily (fun U : U₂ => polynomialIrrep (ell + 1) U.val) :=
    polynomial_irrep_irreducible (ell + 1)
  obtain ⟨a, ha⟩ := scalar_of_commutes hlo J.toBlocks₁₁ (fun U hU => (blocks U hU).1)
  obtain ⟨b, hb⟩ := scalar_of_commutes hhi J.toBlocks₂₂ (fun U hU => (blocks U hU).2.2.2)
  have hc := zero_of_intertwines hhi hlo (by simp only [Fintype.card_fin]; omega) J.toBlocks₁₂ (fun U hU => (blocks U hU).2.1)
  have hd := zero_of_intertwines hlo hhi (by simp only [Fintype.card_fin]; omega) J.toBlocks₂₁ (fun U hU => (blocks U hU).2.2.1)
  refine ⟨a, b, (fromBlocks_toBlocks J).symm.trans ?_⟩
  rw [block_eq, ha, hb, hc, hd]

/- Output-first Choi coordinates and the dual Clebsch–Gordan basis. -/
private def choiAction (ell : ℕ) (U : U₂) : Op (Fin 2 × Fin (ell + 1)) :=
  Matrix.kronecker U.val ((polynomialIrrep ell U.val).map star)

private theorem choiAction_unitary (ell : ℕ) (U : U₂) :
    (choiAction ell U)ᴴ * choiAction ell U = 1 := by
  have hT := ((polynomial_irrep_properties ell).2.2.2.2.2.2.1 U).1
  have hb := Matrix.mem_unitaryGroup_iff'.mp (map_star_mem_unitaryGroup_iff.mpr
    (Matrix.mem_unitaryGroup_iff'.mpr (show star (polynomialIrrep ell U.val) * _ = 1 from hT)))
  unfold choiAction Matrix.kronecker
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property]
  rw [show ((polynomialIrrep ell U.val).map star)ᴴ * _ = 1 from hb, one_kronecker_one]

private theorem choiAction_cg (ell : ℕ) (U : U₂) :
    dualCG ell * choiAction ell (UnitaryGroup.map_star U) * (dualCG ell)ᴴ =
      blockDiagonal (lowerDualAction ell U.val) (U.val.det⁻¹ • polynomialIrrep (ell + 1) U.val) := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hp := ((polynomial_irrep_properties ell).2.2.2.2.2.1 U.val).2.1
  have hp' : polynomialIrrep ell (U.val.map star) = (polynomialIrrep ell U.val).map star := hp
  change dualCG ell * Matrix.kronecker (U.val.map star)
    ((polynomialIrrep ell (U.val.map star)).map star) * (dualCG ell)ᴴ = _
  rw [hp']
  have hrr : ((polynomialIrrep ell U.val).map star).map star = polynomialIrrep ell U.val := by
    ext i j
    exact star_star _
  rw [hrr, ← conjTranspose_transpose, ← Matrix.inv_eq_left_inv hu]
  exact (dual_cg_decomposition ell).2.2 U.val (Matrix.det_ne_zero_of_left_inverse hu)

private theorem conj_mul {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (D : Matrix j i ℂ) (hD : Dᴴ * D = 1) (A B : Op i) :
    (D * A * Dᴴ) * (D * B * Dᴴ) = D * (A * B) * Dᴴ := by
  calc
    _ = D * A * (Dᴴ * D) * B * Dᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hD, Matrix.mul_one, Matrix.mul_assoc D A B]

private theorem conj_injective {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (D : Matrix j i ℂ) (hD : Dᴴ * D = 1) :
    Function.Injective (fun A : Op i => D * A * Dᴴ) := by
  intro A B h
  change D * A * Dᴴ = D * B * Dᴴ at h
  have hf (X : Op i) : Dᴴ * (D * X * Dᴴ) * D = X := by
    calc
      _ = (Dᴴ * D) * X * (Dᴴ * D) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hD]
  rw [← hf A, h, hf B]

private theorem choi_scalar_blocks (ell : ℕ) (hell : 1 ≤ ell) (J : Op (Fin 2 × Fin (ell + 1)))
    (hJ : ∀ U : U₂, J * choiAction ell U = choiAction ell U * J) :
    ∃ a b : ℂ, dualCG ell * J * (dualCG ell)ᴴ =
      blockDiagonal (a • (1 : Op (Fin ell))) (b • (1 : Op (Fin (ell + 2)))) := by
  apply scalar_blocks ell hell
  intro U hU
  have hD := (dual_cg_decomposition ell).1
  have h := choiAction_cg ell U
  rw [hU, inv_one, one_smul] at h
  rw [← h, conj_mul _ hD, conj_mul _ hD, hJ]

private theorem linear_eq_of_choi {i j : Type*} [Fintype i] [DecidableEq i]
    {F G : Op i →ₗ[ℂ] Op j} (h : functionOutputChoi F = functionOutputChoi G) : F = G := by
  apply Matrix.ext_linearMap
  intro a b
  apply LinearMap.ext_ring
  apply Matrix.ext
  intro c d
  exact congrFun (congrFun h (c, a)) (d, b)

private def conjugationLinear {i j : Type*} [Fintype i] (A : Matrix j i ℂ) : Op i →ₗ[ℂ] Op j where
  toFun := conjSuperop A
  map_add' X Y := by simp [conjSuperop, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [conjSuperop, Matrix.mul_smul, Matrix.smul_mul]

private theorem conjugationLinear_coe {i j : Type*} [Fintype i] (A : Matrix j i ℂ) :
    ⇑(conjugationLinear A) = conjSuperop A := rfl

private theorem covariance_commutes (ell : ℕ) (F : Op (Fin (ell + 1)) →ₗ[ℂ] Op (Fin 2)) :
    PolynomialCovariant ell F ↔
      ∀ U : U₂, functionOutputChoi F * choiAction ell U = choiAction ell U * functionOutputChoi F := by
  let J := functionOutputChoi F
  have hu (U : U₂) : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hu' (U : U₂) : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hk (U : U₂) : (choiAction ell U)ᴴ * choiAction ell U = 1 := choiAction_unitary ell U
  have hk' (U : U₂) : choiAction ell U * (choiAction ell U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr (hk U))
  have transform (U : U₂) :
      functionOutputChoi ((conjugationLinear U.valᴴ).comp
        (F.comp (conjugationLinear (polynomialIrrep ell U.val)))) =
      (choiAction ell U)ᴴ * J * choiAction ell U := by
    simp only [LinearMap.coe_comp, conjugationLinear_coe, Function.comp_def, conjSuperop,
      conjTranspose_conjTranspose]
    exact choi_basis_change (ell + 1) 2 F (polynomialIrrep ell U.val) U.val
  constructor
  · intro h U
    have hf : (conjugationLinear U.valᴴ).comp
        (F.comp (conjugationLinear (polynomialIrrep ell U.val))) = F := by
      apply LinearMap.ext
      intro X
      change U.valᴴ * F (conjSuperop (polynomialIrrep ell U.val) X) * U.valᴴᴴ = F X
      rw [h U X, conjTranspose_conjTranspose, conjSuperop]
      calc
        _ = (U.valᴴ * U.val) * F X * (U.valᴴ * U.val) := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hu U]
    have hh := transform U
    rw [hf] at hh
    change J = _ at hh
    change J * choiAction ell U = choiAction ell U * J
    calc
      _ = (choiAction ell U * (choiAction ell U)ᴴ) * J * choiAction ell U := by
        rw [hk', Matrix.one_mul]
      _ = choiAction ell U * ((choiAction ell U)ᴴ * J * choiAction ell U) := by
        simp only [Matrix.mul_assoc]
      _ = _ := congrArg (choiAction ell U * ·) hh.symm
  · intro h U X
    have hc : functionOutputChoi ((conjugationLinear U.valᴴ).comp
        (F.comp (conjugationLinear (polynomialIrrep ell U.val)))) = functionOutputChoi F := by
      rw [transform, Matrix.mul_assoc, h U, ← Matrix.mul_assoc, hk, Matrix.one_mul]
    have he := DFunLike.congr_fun (linear_eq_of_choi hc) X
    change U.valᴴ * F (conjSuperop (polynomialIrrep ell U.val) X) * U.valᴴᴴ = F X at he
    rw [conjTranspose_conjTranspose] at he
    have he' := congrArg (fun Y : Op (Fin 2) => U.val * Y * U.valᴴ) he
    change _ = conjSuperop U.val (F X) at he'
    convert he' using 1
    calc
      F (conjSuperop (polynomialIrrep ell U.val) X) =
          (U.val * U.valᴴ) * F (conjSuperop (polynomialIrrep ell U.val) X) * (U.val * U.valᴴ) := by
        simp [hu' U]
      _ = _ := by simp only [Matrix.mul_assoc]

private def ofChoiLinear {i j : Type*} [Fintype i] (J : Op (j × i)) : Op i →ₗ[ℂ] Op j where
  toFun := ofChoi J
  map_add' X Y := by
    ext a b
    simp [ofChoi, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp only [ofChoi, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring

private theorem choi_ofChoi {i j : Type*} [Fintype i] [DecidableEq i] (J : Op (j × i)) :
    functionOutputChoi (ofChoi J) = J := by
  apply Matrix.ext
  intro ⟨a, i⟩ ⟨b, j⟩
  change (∑ x, ∑ y, J (a, x) (b, y) * single i j (1 : ℂ) x y) = _
  simp [Matrix.single, ite_and, mul_ite, Finset.sum_ite_irrel]

private def krausLinear {k i j : Type*} [Fintype k] [Fintype i] (E : k → Matrix j i ℂ) :
    Op i →ₗ[ℂ] Op j := ∑ x, conjugationLinear (E x)

private theorem krausLinear_apply {k i j : Type*} [Fintype k] [Fintype i]
    (E : k → Matrix j i ℂ) (X : Op i) : krausLinear E X = krausApply E X := by
  simp [krausLinear, LinearMap.sum_apply, conjugationLinear_coe, krausApply, conjSuperop]

private theorem kraus_choi_pos {k i j : Type*} [Fintype k] [Fintype i] [Fintype j] [DecidableEq i]
    (E : k → Matrix j i ℂ) : (functionOutputChoi (krausApply E)).PosSemidef := by
  let v (x : k) (p : j × i) := E x p.1 p.2
  have h : functionOutputChoi (krausApply E) = ∑ x, vecMulVec (v x) (star ∘ v x) := by
    apply Matrix.ext
    intro ⟨a, i⟩ ⟨b, j⟩
    change (∑ x, E x * single i j (1 : ℂ) * (E x)ᴴ) a b = _
    simp [v, Matrix.sum_apply, Matrix.mul_apply, Matrix.single, vecMulVec, ite_and, mul_ite, ite_mul]
  rw [h]
  exact posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _)

private theorem kraus_trace_preserved {k i j : Type*} [Fintype k] [Fintype i] [Fintype j]
    [DecidableEq i] (E : k → Matrix j i ℂ) (hE : IsKrausFamily E) (X : Op i) :
    (krausApply E X).trace = X.trace := by
  change (∑ x, (E x)ᴴ * E x) = 1 at hE
  simp only [krausApply, trace_sum, trace_mul_cycle (E _) X ((E _)ᴴ)]
  rw [← trace_sum, ← Matrix.sum_mul, hE, Matrix.one_mul]

private theorem choi_trace {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (F : Superop i j) (h : ∀ X, (F X).trace = X.trace) :
    (functionOutputChoi F).trace = (Fintype.card i : ℂ) := by
  change (∑ p : j × i, F (single p.2 p.2 1) p.1 p.1) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ a : i, (F (single a a 1)).trace) = _
  simp_rw [h]
  simp [Matrix.trace, Matrix.single]

private theorem cg_trace (ell : ℕ) (J : Op (Fin 2 × Fin (ell + 1))) :
    (dualCG ell * J * (dualCG ell)ᴴ).trace = J.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, (dual_cg_decomposition ell).1, Matrix.one_mul]

private theorem block_trace {i j : Type*} [Fintype i] [Fintype j] (A : Op i) (B : Op j) :
    (blockDiagonal A B).trace = A.trace + B.trace :=
  Fintype.sum_sum_type _

private theorem cg_extremal (ell : ℕ) (second : Bool) :
    dualCG ell * extremalChoi ell second * (dualCG ell)ᴴ =
      blockDiagonal
        (if second then 0 else (((ell : ℂ) + 1) / ell) • (1 : Op (Fin ell)))
        (if second then (((ell : ℂ) + 1) / (ell + 2)) • (1 : Op (Fin (ell + 2))) else 0) := by
  have hD := (dual_cg_decomposition ell).2.1
  unfold extremalChoi
  generalize blockDiagonal _ _ = B
  calc
    _ = (dualCG ell * (dualCG ell)ᴴ) * B * (dualCG ell * (dualCG ell)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [hD]

private theorem extremal_covariant (ell : ℕ) (second : Bool) :
    PolynomialCovariant ell (extremalChannel ell second) := by
  change PolynomialCovariant ell (ofChoiLinear (extremalChoi ell second))
  rw [covariance_commutes]
  intro U
  change functionOutputChoi (ofChoi (extremalChoi ell second)) * choiAction ell U =
    choiAction ell U * functionOutputChoi (ofChoi (extremalChoi ell second))
  rw [choi_ofChoi]
  have hD := (dual_cg_decomposition ell).1
  have hbar : UnitaryGroup.map_star (UnitaryGroup.map_star U) = U := by
    apply Subtype.ext
    ext i j
    exact star_star _
  have h := choiAction_cg ell (UnitaryGroup.map_star U)
  rw [hbar] at h
  apply conj_injective _ hD
  change dualCG ell * (_ * _) * (dualCG ell)ᴴ = dualCG ell * (_ * _) * (dualCG ell)ᴴ
  rw [← conj_mul _ hD, ← conj_mul _ hD, cg_extremal, h]
  cases second <;>
    simp [block_eq, fromBlocks_multiply, Matrix.mul_smul]
  rw [smul_smul, smul_smul, mul_comm]

private theorem normalized_block_span (ell : ℕ) (hell : 1 ≤ ell)
    (F : Op (Fin (ell + 1)) →ₗ[ℂ] Op (Fin 2)) (hF : PolynomialCovariant ell F) :
    ∃ a b : ℂ, (∀ X, F X = a • extremalChannel ell false X + b • extremalChannel ell true X) ∧
      dualCG ell * functionOutputChoi F * (dualCG ell)ᴴ =
        blockDiagonal ((a * (((ell : ℂ) + 1) / ell)) • (1 : Op (Fin ell)))
          ((b * (((ell : ℂ) + 1) / (ell + 2))) • (1 : Op (Fin (ell + 2)))) := by
  obtain ⟨x, y, h⟩ := choi_scalar_blocks ell hell _ ((covariance_commutes ell F).mp hF)
  let p : ℂ := ((ell : ℂ) + 1) / ell
  let q : ℂ := ((ell : ℂ) + 1) / (ell + 2)
  have hℓ : (ell : ℂ) ≠ 0 := by exact_mod_cast (show ell ≠ 0 by omega)
  have h1 : (ell : ℂ) + 1 ≠ 0 := by exact_mod_cast (show ell + 1 ≠ 0 by omega)
  have h2 : (ell : ℂ) + 2 ≠ 0 := by exact_mod_cast (show ell + 2 ≠ 0 by omega)
  have hp : p ≠ 0 := div_ne_zero h1 hℓ
  have hq : q ≠ 0 := div_ne_zero h1 h2
  let a := x / p
  let b := y / q
  have hap : a * p = x := div_mul_cancel₀ _ hp
  have hbq : b * q = y := div_mul_cancel₀ _ hq
  refine ⟨a, b, ?_, ?_⟩
  · let G := a • ofChoiLinear (extremalChoi ell false) + b • ofChoiLinear (extremalChoi ell true)
    have heq : F = G := by
      apply linear_eq_of_choi
      have hG : functionOutputChoi G = a • extremalChoi ell false + b • extremalChoi ell true := by
        ext ⟨i, j⟩ ⟨k, l⟩
        change a * functionOutputChoi (ofChoi (extremalChoi ell false)) (i, j) (k, l) +
          b * functionOutputChoi (ofChoi (extremalChoi ell true)) (i, j) (k, l) = _
        simp [choi_ofChoi]
      rw [hG]
      apply conj_injective _ (dual_cg_decomposition ell).1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, cg_extremal,
        Bool.false_eq_true, ↓reduceIte, h]
      change blockDiagonal _ _ = a • blockDiagonal (p • (1 : Op (Fin ell))) 0 +
        b • blockDiagonal 0 (q • (1 : Op (Fin (ell + 2))))
      rw [block_eq, block_eq, block_eq, fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
      simp [smul_smul, hap, hbq]
    intro X
    exact DFunLike.congr_fun heq X
  · change _ = blockDiagonal ((a * p) • _) ((b * q) • _)
    rw [hap, hbq, h]

private theorem conjugate_single {i j : Type*} [Fintype i] [DecidableEq i]
    (A : Matrix j i ℂ) (x y : i) (a b : j) :
    (A * single x y (1 : ℂ) * Aᴴ) a b = A a x * star (A b y) := by
  simp [Matrix.mul_apply, Matrix.single, ite_and, ite_mul, mul_ite]

/- The physical first-site partial trace. -/
private def traceRightLinear {i j : Type*} [Fintype j] : Op (i × j) →ₗ[ℂ] Op i where
  toFun := traceRight
  map_add' X Y := by
    ext a b
    simp [traceRight, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp [traceRight, Finset.mul_sum, smul_eq_mul]

private theorem traceRight_conjugation {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    [DecidableEq j] (A : Op i) (B : Op j) (hB : Bᴴ * B = 1) (X : Op (i × j)) :
    traceRight (conjSuperop (Matrix.kronecker A B) X) = conjSuperop A (traceRight X) := by
  let F := traceRightLinear.comp (conjugationLinear (Matrix.kronecker A B))
  let G := (conjugationLinear A).comp (traceRightLinear (i := i) (j := j))
  suffices F = G from DFunLike.congr_fun this X
  apply Matrix.ext_linearMap
  intro ⟨x, p⟩ ⟨y, q⟩
  apply LinearMap.ext_ring
  apply Matrix.ext
  intro a b
  change (∑ k, ((Matrix.kronecker A B) * single (x,p) (y,q) (1 : ℂ) *
    (Matrix.kronecker A B)ᴴ) (a,k) (b,k)) =
    (A * traceRight (single (x,p) (y,q) 1) * Aᴴ) a b
  have hs : traceRight (single (x,p) (y,q) (1 : ℂ)) = if p = q then single x y 1 else 0 := by
    ext i j
    by_cases hp : p = q
    · subst q
      simp [traceRight, Matrix.single, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, eq_comm]
    · simp only [traceRight, Matrix.single, Matrix.of_apply, Prod.mk.injEq, if_neg hp, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with h
      · exact (hp (h.1.2.trans h.2.2.symm)).elim
      · rfl
  have hentry : (∑ k, B k p * star (B k q)) = (1 : Op j) q p := by
    rw [← hB, Matrix.mul_apply]
    simp [mul_comm]
  simp_rw [conjugate_single]
  change (∑ k, (A a x * B k p) * star (A b y * B k q)) = _
  simp_rw [star_mul]
  trans (A a x * star (A b y)) * (1 : Op j) q p
  · rw [← hentry, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · rw [hs]
    by_cases hp : p = q
    · subst q
      simp [conjugate_single]
    · simp [hp, Ne.symm hp]

private def splitQubits (n : ℕ) : Fin 2 × Qubits n ≃ Qubits (n + 1) :=
  (Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans (Fin.consEquiv (fun _ => Bool))

private theorem splitQubits_apply (n : ℕ) (p : Fin 2 × Qubits n) :
    splitQubits n p = Fin.cons (decide (p.1 = 1)) p.2 := by
  rcases p with ⟨a, x⟩
  fin_cases a <;> rfl

private theorem split_power (n : ℕ) (A : Op (Fin 2)) :
    (qubitOperatorPower (n + 1) A).submatrix (splitQubits n) (splitQubits n) =
      Matrix.kronecker A (qubitOperatorPower n A) := by
  have hf (a : Fin 2) : bitIndex (decide (a = 1)) = a := by fin_cases a <;> rfl
  apply Matrix.ext
  intro ⟨a, x⟩ ⟨b, y⟩
  simp [qubitOperatorPower, Information100.P63.tensorPower, Matrix.submatrix, splitQubits_apply,
    Fin.prod_univ_succ, hf]

private theorem qubit_power_unitary (n : ℕ) {A : Op (Fin 2)} (hA : Aᴴ * A = 1) :
    (qubitOperatorPower n A)ᴴ * qubitOperatorPower n A = 1 := by
  induction n with
  | zero =>
    ext a b
    have : a = b := Subsingleton.elim _ _
    subst b
    simp [Matrix.mul_apply, qubitOperatorPower, Information100.P63.tensorPower, Matrix.submatrix]
  | succ n ih =>
    have h := split_power n A
    apply Matrix.ext
    intro a b
    obtain ⟨a, rfl⟩ := (splitQubits n).surjective a
    obtain ⟨b, rfl⟩ := (splitQubits n).surjective b
    change ((qubitOperatorPower (n+1) A)ᴴ * qubitOperatorPower (n+1) A).submatrix
      (splitQubits n) (splitQubits n) a b = _
    rw [← submatrix_mul_equiv _ _ (splitQubits n) (splitQubits n) (splitQubits n),
      ← conjTranspose_submatrix, h]
    change ((Matrix.kroneckerMap (fun x y : ℂ => x * y) A (qubitOperatorPower n A))ᴴ *
      Matrix.kroneckerMap (fun x y : ℂ => x * y) A (qubitOperatorPower n A)) a b = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, ih, one_kronecker_one]
    simp [Matrix.one_apply, (splitQubits n).injective.eq_iff]

private theorem siteReduction_split (n : ℕ) (X : Op (Qubits (n + 1))) :
    siteReduction X (0 : Fin (n + 1)) = traceRight (X.submatrix (splitQubits n) (splitQubits n)) := by
  have hf (a : Fin 2) : bitIndex (decide (a = 1)) = a := by fin_cases a <;> rfl
  have hu (c b : Fin 2) (x : Qubits n) :
      Function.update (splitQubits n (c,x)) 0 (decide (b = 1)) = splitQubits n (b,x) := by
    rw [splitQubits_apply, splitQubits_apply]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  apply Matrix.ext
  intro a b
  change (∑ x : Qubits (n+1), if bitIndex (x 0) = a then
    X x (Function.update x 0 (decide (b = 1))) else 0) =
    ∑ x : Qubits n, X (splitQubits n (a,x)) (splitQubits n (b,x))
  rw [← Equiv.sum_comp (splitQubits n), Fintype.sum_prod_type]
  simp only [hu, show ∀ (c : Fin 2) (x : Qubits n), splitQubits n (c,x) 0 = decide (c=1) by
    intro c x; rw [splitQubits_apply,Fin.cons_zero], hf, Finset.sum_ite_irrel]
  simp

private theorem partial_trace_covariant (ell : ℕ) (hell : 1 ≤ ell) :
    PolynomialCovariant ell (partialTraceChannel ell) := by
  cases ell with
  | zero => omega
  | succ n =>
    intro U X
    have hE := (dicke_matrix_action (n + 1) U.val).1
    have hE' := congrArg Matrix.conjTranspose hE
    simp only [conjTranspose_mul] at hE'
    have hS : symmetricEmbeddingChannel (n+1) (conjSuperop (polynomialIrrep (n+1) U.val) X) =
      conjSuperop (qubitOperatorPower (n+1) U.val) (symmetricEmbeddingChannel (n+1) X) := by
      unfold symmetricEmbeddingChannel conjSuperop
      rw [← Matrix.mul_assoc (symmetricEmbedding (n+1)) (polynomialIrrep (n+1) U.val * X) _,
        ← Matrix.mul_assoc (symmetricEmbedding (n+1)) (polynomialIrrep (n+1) U.val) X, ← hE]
      simp only [Matrix.mul_assoc, hE'.symm]
    have hpos : 0 < n+1 := by omega
    simp only [partialTraceChannel, dif_pos hpos, hS]
    change siteReduction _ (0 : Fin (n+1)) = conjSuperop U.val (siteReduction _ (0 : Fin (n+1)))
    rw [siteReduction_split, siteReduction_split]
    have hK := split_power n U.val
    simp only [conjSuperop]
    rw [← submatrix_mul_equiv _ _ (splitQubits n) (splitQubits n) (splitQubits n),
      ← submatrix_mul_equiv _ _ (splitQubits n) (splitQubits n) (splitQubits n),
      ← conjTranspose_submatrix, hK]
    exact traceRight_conjugation U.val _ (qubit_power_unitary n (Matrix.mem_unitaryGroup_iff'.mp U.property)) _

private def partialTraceLinear (ell : ℕ) : Op (Fin (ell + 1)) →ₗ[ℂ] Op (Fin 2) where
  toFun := partialTraceChannel ell
  map_add' X Y := by
    by_cases h : 0 < ell
    · ext a b
      simp [partialTraceChannel, symmetricEmbeddingChannel, conjSuperop, Matrix.mul_add,
        Matrix.add_mul, siteReduction, h, ← Finset.sum_add_distrib, ite_add_ite]
    · simp [partialTraceChannel, h]
  map_smul' c X := by
    by_cases h : 0 < ell
    · ext a b
      simp [partialTraceChannel, symmetricEmbeddingChannel, conjSuperop, Matrix.mul_smul,
        Matrix.smul_mul, h, siteReduction, smul_eq_mul, Finset.mul_sum, mul_ite]
    · simp [partialTraceChannel, h]

private theorem trace_zero_weight (ell : ℕ) (hell : 1 ≤ ell) :
    partialTraceChannel ell (single 0 0 1) = single 0 0 1 := by
  have hp : 0 < ell := by omega
  let z : Qubits ell := fun _ => false
  have hw (x : Qubits ell) : hammingWeight x = 0 ↔ x = z := by
    simp [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, z,
      funext_iff, Bool.not_eq_true]
  have hw' (x : Qubits ell) : symmetricEmbedding ell x 0 = if x = z then 1 else 0 := by
    simp [symmetricEmbedding, occupationEmbedding, hw]
  have he : symmetricEmbeddingChannel ell (single 0 0 1) = single z z 1 := by
    ext a b
    change (symmetricEmbedding ell * single (0 : Fin (ell + 1)) (0 : Fin (ell + 1)) (1 : ℂ) * (symmetricEmbedding ell)ᴴ) a b = _
    rw [conjugate_single, hw', hw']
    by_cases ha : a = z <;> by_cases hb : b = z <;>
      simp [Matrix.single, ha, hb, eq_comm]
  rw [partialTraceChannel, dif_pos hp, he]
  apply Matrix.ext
  intro a b
  change (∑ x : Qubits ell, if bitIndex (x ⟨0,hp⟩) = a then
    single z z (1 : ℂ) x (Function.update x ⟨0,hp⟩ (decide (b = 1))) else 0) = _
  rw [Finset.sum_eq_single z]
  · have hupdate : Function.update z ⟨0,hp⟩ (decide (b = 1)) = z ↔ b = 0 := by
      fin_cases b
      · simp [z, Function.update_eq_self]
      · constructor
        · intro h
          have hh := congrFun h ⟨0,hp⟩
          simp [z] at hh
        · intro h
          simp at h
    simp [Matrix.single, z, hupdate, bitIndex, eq_comm, ite_and]
  · intro x _ hx
    simp [Matrix.single, Ne.symm hx]
  · simp

open scoped Matrix.Norms.L2Operator

private theorem matrix_star_mul {i j k : Type*} [Fintype j]
    (A : Matrix i j ℂ) (B : Matrix j k ℂ) : (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private def haarKet (U : U₂) : EuclideanSpace ℂ (Fin 2) := act U.val (ket 0)

/- The Choi kernel for the coherent-state measure-and-prepare channel. -/
private def notKernel (ell : ℕ) (φ : EuclideanSpace ℂ (Fin 2)) : Op (Fin 2 × Fin (ell+1)) :=
  ((ell : ℂ) + 1) • Matrix.kronecker (orthogonalDensity φ)
    ((pureDensity (symmetricQubitKet ell φ)).map star)

private def notSeed (ell : ℕ) : Op (Fin 2 × Fin (ell+1)) := single (1, 0) (1, 0) 1

private theorem haarKet_density (U : U₂) :
    pureDensity (haarKet U) = conjSuperop U.val (single 0 0 1) := by
  have hv (i : Fin 2) : haarKet U i = U.val i 0 := by
    simp [haarKet, act, ket, Matrix.mulVec_single, EuclideanSpace.single, Matrix.col]
  ext i j
  change haarKet U i * star (haarKet U j) =
    (U.val * single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) * U.valᴴ) i j
  rw [conjugate_single, hv, hv]

private theorem notKernel_orbit (ell : ℕ) (U : U₂) :
    notKernel ell (haarKet U) =
      ((ell : ℂ) + 1) • conjSuperop (choiAction ell U) (notSeed ell) := by
  let T := polynomialIrrep ell U.val
  have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hsum : (1 : Op (Fin 2)) - single 0 0 1 = single 1 1 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply, Matrix.single]
  have horth : orthogonalDensity (haarKet U) = conjSuperop U.val (single 1 1 1) := by
    rw [orthogonalDensity, haarKet_density, ← hsum]
    simp [conjSuperop, Matrix.mul_sub, Matrix.sub_mul, hU]
  have hpow : pureDensity (symmetricQubitKet ell (haarKet U)) = conjSuperop T (single 0 0 1) := by
    change pureDensity (monomialKet ell (haarKet U)) = _
    rw [← (coherent_pure_image ell (haarKet U)).1, haarKet_density]
    simp only [conjSuperop, (polynomial_irrep_properties ell).1,
      (polynomial_irrep_properties ell).2.2.2.2.1,
      ((polynomial_irrep_properties ell).2.2.2.2.2.1 U.val).2.2, T]
  have hP : ((single 0 0 1 : Op (Fin (ell+1))).map star) = single 0 0 1 := by
    ext i j
    simp [Matrix.single, apply_ite]
  have hstar : ((Tᴴ).map star) = (T.map star)ᴴ := by
    exact conjTranspose_map _ (fun _ => rfl)
  have hSeed : Matrix.kronecker (single 1 1 (1 : ℂ) : Op (Fin 2))
      (single 0 0 (1 : ℂ) : Op (Fin (ell+1))) = notSeed ell := by
    apply Matrix.ext
    intro ⟨i, x⟩ ⟨j, y⟩
    change (single 1 1 (1 : ℂ) : Op (Fin 2)) i j * (single 0 0 (1 : ℂ)) x y = _
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [notSeed, Matrix.single, eq_comm, hi, hj, hx, hy]
  rw [notKernel, horth, hpow]
  congr 1
  simp only [conjSuperop, choiAction, matrix_star_mul, hP, hstar, T,
    Matrix.kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← hSeed]

private theorem notKernel_continuous (ell : ℕ) : Continuous (notKernel ell) := by
  apply continuous_matrix
  intro a b
  change Continuous fun φ : EuclideanSpace ℂ (Fin 2) => ((ell : ℂ) + 1) *
    (((1 : Op (Fin 2)) a.1 b.1 - φ a.1 * star (φ b.1)) *
    star ((symmetricQubitKet ell φ) a.2 * star ((symmetricQubitKet ell φ) b.2)))
  have hsym (i : Fin (ell+1)) : Continuous fun φ : EuclideanSpace ℂ (Fin 2) =>
      (symmetricQubitKet ell φ) i := by
    change Continuous fun φ : EuclideanSpace ℂ (Fin 2) =>
      (Real.sqrt (Nat.choose ell i.val : ℝ) : ℂ) * φ 0 ^ (ell-i.val) * φ 1 ^ i.val
    fun_prop
  fun_prop

private theorem haar_univ : Schur.unitaryHaar 2 Set.univ = 1 := Measure.haarMeasure_self

private theorem notKernel_integrable (ell : ℕ) : Integrable (notKernel ell) pureLaw := by
  let f := notKernel ell
  have hf := notKernel_continuous ell
  have hk : Continuous haarKet := QuditFidelity.haarState_continuous 2 (by norm_num)
  have hfinite : Schur.unitaryHaar 2 Set.univ ≠ ⊤ := by simp [haar_univ]
  have hi := (hf.comp hk).continuousOn.integrableOn_of_subset_isCompact isCompact_univ
    MeasurableSet.univ (Set.Subset.rfl) hfinite
  change Integrable f ((Schur.unitaryHaar 2).map haarKet)
  apply (integrable_map_measure hf.aestronglyMeasurable hk.measurable.aemeasurable).mpr
  simpa [IntegrableOn, Function.comp_def] using hi

private def choiEvalLinear {i j : Type*} [Fintype i] (X : Op i) : Op (j × i) →ₗ[ℂ] Op j where
  toFun := fun J => ofChoi J X
  map_add' A B := by
    ext i j
    simp [ofChoi, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i j
    simp [ofChoi, Finset.mul_sum, smul_eq_mul, mul_assoc]

private theorem notKernel_apply (ell : ℕ) (φ : EuclideanSpace ℂ (Fin 2)) (X : Op (Fin (ell+1))) :
    ofChoi (notKernel ell φ) X = estimationWeight ell X φ • orthogonalDensity φ := by
  let P := pureDensity (symmetricQubitKet ell φ)
  have hP (i j : Fin (ell+1)) : star (P i j) = P j i := by
    simp [P, pureDensity, star_mul]
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, (((ell : ℂ) + 1) * (orthogonalDensity φ a b * star (P i j))) * X i j) = _
  simp_rw [hP]
  rw [estimationWeight, estimationEffect]
  change (∑ i, ∑ j, (((ell : ℂ) + 1) * (orthogonalDensity φ a b * P j i)) * X i j) =
    ((((ell + 1 : ℕ) : ℂ) • P) * X).trace * orthogonalDensity φ a b
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Nat.cast_add, Nat.cast_one,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private def integratedChoi (ell : ℕ) : Op (Fin 2 × Fin (ell+1)) := ∫ φ, notKernel ell φ ∂pureLaw

private theorem measurement_not_ofChoi (ell : ℕ) : measurementNot ell = ofChoi (integratedChoi ell) := by
  funext X
  let L : Op (Fin 2 × Fin (ell+1)) →L[ℂ] Op (Fin 2) := (choiEvalLinear X).toContinuousLinearMap
  change (∫ φ, estimationWeight ell X φ • orthogonalDensity φ ∂pureLaw) = L (integratedChoi ell)
  rw [integratedChoi, ← L.integral_comp_comm (notKernel_integrable ell)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun φ => (notKernel_apply ell φ X).symm))

private theorem integratedChoi_orbit (ell : ℕ) :
    integratedChoi ell = ∫ U : U₂, (notKernel ell (haarKet U)) ∂Schur.unitaryHaar 2 := by
  change (∫ φ, notKernel ell φ ∂(Schur.unitaryHaar 2).map haarKet) = _
  exact integral_map (QuditFidelity.haarState_continuous 2 (by norm_num)).measurable.aemeasurable
    (notKernel_continuous ell).aestronglyMeasurable

private theorem choiAction_mul (ell : ℕ) (U V : U₂) :
    choiAction ell (U * V) = choiAction ell U * choiAction ell V := by
  change Matrix.kroneckerMap (fun x y : ℂ => x*y) (U.val * V.val)
    ((polynomialIrrep ell (U.val * V.val)).map star) = _
  rw [(polynomial_irrep_properties ell).1, matrix_star_mul, mul_kronecker_mul]
  rfl

private theorem integratedChoi_commutes (ell : ℕ) (U : U₂) :
    integratedChoi ell * choiAction ell U = choiAction ell U * integratedChoi ell := by
  let K := choiAction ell U
  let F := fun V : U₂ => notKernel ell (haarKet V)
  let L : Op (Fin 2 × Fin (ell+1)) →L[ℂ] Op (Fin 2 × Fin (ell+1)) :=
    (conjugationLinear K).toContinuousLinearMap
  have hF : Integrable F (Schur.unitaryHaar 2) := by
    let hf := (notKernel_continuous ell).comp (QuditFidelity.haarState_continuous 2 (by norm_num))
    simpa [F, haarKet, Function.comp_def, IntegrableOn] using
      hf.continuousOn.integrableOn_of_subset_isCompact isCompact_univ MeasurableSet.univ
        (Set.Subset.rfl) (by rw [haar_univ]; exact ENNReal.one_ne_top)
  have he (V : U₂) : L (F V) = F (U * V) := by
    change conjSuperop K (notKernel ell (haarKet V)) = notKernel ell (haarKet (U * V))
    rw [notKernel_orbit, notKernel_orbit, choiAction_mul, conjSuperop, conjSuperop, conjSuperop]
    simp only [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc, K]
  have hnorm : conjSuperop K (integratedChoi ell) = integratedChoi ell := by
    change L (integratedChoi ell) = integratedChoi ell
    rw [integratedChoi_orbit, ← L.integral_comp_comm hF]
    have : (Schur.unitaryHaar 2).IsMulLeftInvariant := by
      unfold Schur.unitaryHaar
      infer_instance
    exact (integral_congr_ae (Filter.Eventually.of_forall he)).trans (integral_mul_left_eq_self F U)
  change K * integratedChoi ell * Kᴴ = integratedChoi ell at hnorm
  change integratedChoi ell * K = K * integratedChoi ell
  calc
    _ = (K * integratedChoi ell * Kᴴ) * K := by rw [hnorm]
    _ = (K * integratedChoi ell) * (Kᴴ * K) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [choiAction_unitary ell U, Matrix.mul_one]

private theorem haar_orbit_integrable (ell : ℕ) :
    Integrable (fun U : U₂ => notKernel ell (haarKet U)) (Schur.unitaryHaar 2) := by
  have hk : Continuous haarKet := QuditFidelity.haarState_continuous 2 (by norm_num)
  have hf := (notKernel_continuous ell).comp hk
  simpa [Function.comp_def, IntegrableOn] using
    hf.continuousOn.integrableOn_of_subset_isCompact isCompact_univ MeasurableSet.univ
      (Set.Subset.rfl) (by rw [haar_univ]; exact ENNReal.one_ne_top)

private theorem dualCG_not_column (ell : ℕ) (j : Fin ell) : dualCG ell (Sum.inl j) (1, 0) = 0 := by
  unfold dualCG
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [ordinaryCG, Matrix.one_apply]

private theorem notKernel_lower_entry (ell : ℕ) (U : U₂) (j : Fin ell) :
    (dualCG ell * notKernel ell (haarKet U) * (dualCG ell)ᴴ) (Sum.inl j) (Sum.inl j) = 0 := by
  let D := dualCG ell
  let K := choiAction ell U
  let e : Fin 2 × Fin (ell+1) := (1, 0)
  have hD := (dual_cg_decomposition ell).1
  have hbar : UnitaryGroup.map_star (UnitaryGroup.map_star U) = U := by
    apply Subtype.ext
    ext a b
    exact star_star _
  have h := choiAction_cg ell (UnitaryGroup.map_star U)
  rw [hbar] at h
  let W := UnitaryGroup.map_star U
  have hDK :
      D * K = blockDiagonal (lowerDualAction ell W.val)
        (W.val.det⁻¹ • polynomialIrrep (ell+1) W.val) * D := by
    change D * K * Dᴴ = _ at h
    rw [← h, Matrix.mul_assoc _ Dᴴ D, hD, Matrix.mul_one]
  have hf : (D * K) (Sum.inl j) e = 0 := by
    rw [hDK, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [blockDiagonal, show ∀ v : Fin ell, D (Sum.inl v) e = 0 from dualCG_not_column ell,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hconj : D * notKernel ell (haarKet U) * Dᴴ =
      ((ell : ℂ) + 1) • ((D * K) * single e e (1 : ℂ) * (D * K)ᴴ) := by
    rw [notKernel_orbit]
    simp only [notSeed, Matrix.mul_smul, Matrix.smul_mul, conjSuperop, conjTranspose_mul,
      Matrix.mul_assoc, K, e]
  change (D * notKernel ell (haarKet U) * Dᴴ) (Sum.inl j) (Sum.inl j) = 0
  rw [hconj, Matrix.smul_apply, conjugate_single, hf, zero_mul, smul_zero]

private theorem integratedChoi_trace (ell : ℕ) : (integratedChoi ell).trace = (ell : ℂ) + 1 := by
  let L : Op (Fin 2 × Fin (ell+1)) →L[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin 2 × Fin (ell+1)) ℂ ℂ).toContinuousLinearMap
  change L (integratedChoi ell) = _
  rw [integratedChoi_orbit, ← L.integral_comp_comm (haar_orbit_integrable ell)]
  have hf (U : U₂) : L (notKernel ell (haarKet U)) = (ell : ℂ) + 1 := by
    change (notKernel ell (haarKet U)).trace = _
    rw [notKernel_orbit, Matrix.trace_smul, conjSuperop,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, choiAction_unitary, Matrix.one_mul]
    simp [notSeed, Matrix.trace, Matrix.single]
  rw [show (fun U : U₂ => L (notKernel ell (haarKet U))) = fun _ => (ell : ℂ) + 1 from funext hf]
  simp [Measure.real, haar_univ]

private theorem universal_not_endpoint (ell : ℕ) (hell : 1 ≤ ell) :
    universalNotChannel ell = extremalChannel ell true := by
  change measurementNot ell = extremalChannel ell true
  rw [measurement_not_ofChoi]
  unfold extremalChannel
  congr 1
  obtain ⟨a, b, hb⟩ := choi_scalar_blocks ell hell (integratedChoi ell) (integratedChoi_commutes ell)
  let j : Fin ell := ⟨0, by omega⟩
  let L : Op (Fin 2 × Fin (ell+1)) →L[ℂ] ℂ :=
    ((Matrix.entryLinearMap ℂ ℂ (Sum.inl j : Fin ell ⊕ Fin (ell+2)) (Sum.inl j)).comp
      (conjugationLinear (dualCG ell))).toContinuousLinearMap
  have hzero : L (integratedChoi ell) = 0 := by
    rw [integratedChoi_orbit, ← L.integral_comp_comm (haar_orbit_integrable ell)]
    have hz : (fun U : U₂ => L (notKernel ell (haarKet U))) = 0 :=
      funext (fun U => notKernel_lower_entry ell U j)
    rw [hz]
    exact integral_zero _ _
  have ha : a = 0 := by
    change (dualCG ell * integratedChoi ell * (dualCG ell)ᴴ) (Sum.inl j) (Sum.inl j) = 0 at hzero
    rw [hb] at hzero
    simpa [blockDiagonal] using hzero
  have ht := congrArg Matrix.trace hb
  rw [cg_trace, integratedChoi_trace, block_trace, trace_smul, trace_smul, trace_one, trace_one, ha] at ht
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, smul_eq_mul, zero_mul, zero_add] at ht
  have h2 : ((ell : ℂ) + 2) ≠ 0 := by exact_mod_cast (show ell+2 ≠ 0 by omega)
  have hb' : b = ((ell : ℂ) + 1) / (ell + 2) := (eq_div_iff h2).2 ht.symm
  apply conj_injective _ (dual_cg_decomposition ell).1
  change dualCG ell * integratedChoi ell * (dualCG ell)ᴴ =
    dualCG ell * extremalChoi ell true * (dualCG ell)ᴴ
  simp [hb, ha, hb', cg_extremal]

private theorem partial_trace_endpoint (ell : ℕ) (hell : 1 ≤ ell) :
    partialTraceChannel ell = extremalChannel ell false := by
  obtain ⟨a, b, hab, _⟩ := normalized_block_span ell hell (partialTraceLinear ell)
    (partial_trace_covariant ell hell)
  have hx := hab (single 0 0 1)
  change partialTraceChannel ell (single 0 0 1) = _ at hx
  rw [trace_zero_weight ell hell, (extremal_matrix_units ell hell 0 0).1,
    (extremal_matrix_units ell hell 0 0).2] at hx
  have h1 : ((ell : ℂ) + 1) ≠ 0 := by exact_mod_cast (show ell+1 ≠ 0 by omega)
  have h2 : ((ell : ℂ) + 2) ≠ 0 := by exact_mod_cast (show ell+2 ≠ 0 by omega)
  have hb := congrFun (congrFun hx 1) 1
  simp [traceMatrixUnit, notMatrixUnit, Matrix.single, smul_eq_mul, h1, h2] at hb
  have hℓ : (ell : ℂ) ≠ 0 := by exact_mod_cast (show ell ≠ 0 by omega)
  have ha := congrFun (congrFun hx 0) 0
  simp [traceMatrixUnit, notMatrixUnit, Matrix.single, smul_eq_mul, hb, hℓ] at ha
  funext X
  change partialTraceLinear ell X = _
  simp [hab X, ← ha, hb]

private theorem nonneg_mul_real (a : ℂ) (q : ℝ) (hq : 0 < q) (ha : 0 ≤ a * (q : ℂ)) :
    0 ≤ a.re ∧ (a.re : ℂ) = a := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp ha
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add, sub_zero] at hr hi
  refine ⟨(mul_nonneg_iff_of_pos_right hq).mp hr, ?_⟩
  have hz : a.im = 0 := (mul_eq_zero.mp hi.symm).resolve_right hq.ne'
  exact Complex.ext (by simp) (by simpa using hz.symm)

private theorem channel_convex_span (ell : ℕ) (hell : 1 ≤ ell)
    (Phi : Superop (Fin (ell+1)) (Fin 2)) (hPhi : IsChannel Phi)
    (hcov : PolynomialCovariant ell Phi) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ X,
      Phi X = (t : ℂ) • extremalChannel ell false X + ((1-t : ℝ) : ℂ) • extremalChannel ell true X := by
  obtain ⟨m, E, hE, heq⟩ := hPhi
  let F := krausLinear E
  have hF : ⇑F = Phi := funext (fun X => (krausLinear_apply E X).trans (heq X).symm)
  obtain ⟨a,b,hab,hblocks⟩ := normalized_block_span ell hell F (hF.symm ▸ hcov)
  have hpos : (functionOutputChoi F).PosSemidef := by
    rw [hF, funext heq]
    exact kraus_choi_pos E
  have htrace : (functionOutputChoi F).trace = ((ell : ℂ) + 1) := by
    rw [hF, funext heq, choi_trace (krausApply E) (kraus_trace_preserved E hE)]
    simp
  have h := hpos.mul_mul_conjTranspose_same (dualCG ell)
  rw [hblocks] at h
  let j : Fin ell := ⟨0, by omega⟩
  have ha : 0 ≤ a * (((ell : ℂ) + 1) / ell) := by
    simpa [blockDiagonal] using h.diag_nonneg (i := Sum.inl j)
  have hb : 0 ≤ b * (((ell : ℂ) + 1) / (ell + 2)) := by
    simpa [blockDiagonal] using h.diag_nonneg (i := Sum.inr (0 : Fin (ell+2)))
  have hℓR : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hr := nonneg_mul_real a (((ell : ℝ) + 1)/ell) (by positivity) (by push_cast; exact ha)
  have hs := nonneg_mul_real b (((ell : ℝ) + 1)/(ell+2)) (by positivity) (by push_cast; exact hb)
  have hsum := congrArg Matrix.trace hblocks
  rw [cg_trace, htrace, block_trace, trace_smul, trace_smul, trace_one, trace_one] at hsum
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, smul_eq_mul] at hsum
  have hℓ : (ell : ℂ) ≠ 0 := by exact_mod_cast (show ell ≠ 0 by omega)
  have h1 : ((ell : ℂ) + 1) ≠ 0 := by exact_mod_cast (show ell+1 ≠ 0 by omega)
  have h2 : ((ell : ℂ) + 2) ≠ 0 := by exact_mod_cast (show ell+2 ≠ 0 by omega)
  have hsum' : ((ell : ℂ) + 1) * 1 = ((ell : ℂ) + 1) * (a + b) := by
    rw [mul_assoc a, div_mul_cancel₀ _ hℓ, mul_assoc b, div_mul_cancel₀ _ h2] at hsum
    rw [mul_one, mul_add, mul_comm _ a, mul_comm _ b]
    exact hsum
  have ht : a.re + b.re = 1 := by
    have hh := congrArg Complex.re (mul_left_cancel₀ h1 hsum').symm
    simpa using hh
  have hbt : ((1-a.re : ℝ) : ℂ) = b := by
    rw [show (1-a.re : ℝ) = b.re by linarith, hs.2]
  refine ⟨a.re, hr.1, by linarith [hs.1], ?_⟩
  intro X
  rw [hr.2, hbt, ← hF]
  exact hab X

end QAlgorithms.Papers.Independent.Gap48.P23

open QAlgorithms
open QAlgorithms.Papers.Independent.Gap48.P23
open QAlgorithms.Papers.Independent.Information100.P21 (Op)

theorem solution (ell : ℕ) (hell : 1 ≤ ell) :
    (∀ M : Op (Fin 2), polynomialIrrep ell M =
      QAlgorithms.Papers.Independent.Support21.P18.symmetricAction ell M) ∧
    PolynomialCovariant ell (partialTraceChannel ell) ∧ PolynomialCovariant ell (universalNotChannel ell) ∧
    ∀ Phi : Superop (Fin (ell + 1)) (Fin 2), IsChannel Phi → PolynomialCovariant ell Phi →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ rho,
        Phi rho = (t : ℂ) • partialTraceChannel ell rho +
          ((1-t : ℝ) : ℂ) • universalNotChannel ell rho := by
  refine ⟨representation_bridge ell, partial_trace_covariant ell hell, ?_, ?_⟩
  · rw [universal_not_endpoint ell hell]
    exact extremal_covariant ell true
  · rw [partial_trace_endpoint ell hell, universal_not_endpoint ell hell]
    exact channel_convex_span ell hell
