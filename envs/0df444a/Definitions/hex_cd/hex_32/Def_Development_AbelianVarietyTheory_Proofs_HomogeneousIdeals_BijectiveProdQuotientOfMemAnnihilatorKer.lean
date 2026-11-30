-- Prove2me | Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
-- name    : Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:50:55.024591+00:00
-- url     : https://prove2.me/theorems/cd320299-2170-43b1-99c2-74084923ab1f
-- title:
--   Bijective Prod Quotient Of Mem Annihilator Ker
-- statement:
--   Definitions and structural lemmas for Bijective Prod Quotient Of Mem Annihilator Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Theorems.hex_a6.hex_fc.Thm_GlobalTheory_CartierDual_tensorToHom_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_4d.hex_9a.Thm_GlobalTheory_IsCoaction_rid_counit
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_3b.hex_7b.Thm_GlobalTheory_germIdeal_eq_span
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X


set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
namespace GlobalTheory
section Comodule
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
def dualContraction (ρ : M →ₗ[R] M ⊗[R] C) : CartierDual R C →ₗ[R] Module.End R M :=
  (tensorToHom R M C ∘ₗ ρ).flip
theorem dualContraction_apply (ρ : M →ₗ[R] M ⊗[R] C) (w : CartierDual R C) (m : M) :
    dualContraction ρ w m = tensorToHom R M C (ρ m) w := rfl
theorem dualContraction_eq_rid (ρ : M →ₗ[R] M ⊗[R] C) (w : CartierDual R C) (m : M) :
    dualContraction ρ w m = TensorProduct.rid R M (w.ofConv.lTensor M (ρ m)) :=
  tensorToHom_apply _ _
variable (R M C) in

def dualContractionEquiv [Module.Finite R C] [Module.Projective R C] :
    (M →ₗ[R] M ⊗[R] C) ≃ (CartierDual R C →ₗ[R] Module.End R M) where
  toFun := dualContraction
  invFun θ := (tensorEquivHom R M C).symm.toLinearMap ∘ₗ θ.flip
  left_inv ρ := LinearMap.ext fun m => (tensorEquivHom R M C).symm_apply_apply (ρ m)
  right_inv θ := LinearMap.ext fun w => LinearMap.ext fun m =>
    congr($((tensorEquivHom R M C).apply_symm_apply (θ.flip m)) w)
@[simp] theorem dualContractionEquiv_apply [Module.Finite R C] [Module.Projective R C]
    (ρ : M →ₗ[R] M ⊗[R] C) : dualContractionEquiv R C M ρ = dualContraction ρ := rfl
variable [Coalgebra R C]
theorem tensorToHom_assoc_rTensor (ρ : M →ₗ[R] M ⊗[R] C) (φ ψ : CartierDual R C)
    (x : M ⊗[R] C) :
    tensorToHom R M (C ⊗[R] C) (TensorProduct.assoc R M C C (ρ.rTensor C x))
      (toConv (pair R C C (φ ⊗ₜ ψ))) = dualContraction ρ φ (tensorToHom R M C x ψ) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul m c =>
    rw [LinearMap.rTensor_tmul, tensorToHom_tmul, map_smul, dualContraction_apply]
    generalize ρ m = s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_tmul, smul_add, hx, hy]
    | tmul m' c' => simp [smul_smul, mul_comm]
theorem tensorToHom_lTensor_comul (φ ψ : CartierDual R C) (x : M ⊗[R] C) :
    tensorToHom R M (C ⊗[R] C) ((comul : C →ₗ[R] C ⊗[R] C).lTensor M x)
      (toConv (pair R C C (φ ⊗ₜ ψ))) = tensorToHom R M C x (φ * ψ) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul m c => rw [LinearMap.lTensor_tmul, tensorToHom_tmul, tensorToHom_tmul, mul_apply]
theorem IsCoaction.dualContraction_one {ρ : M →ₗ[R] M ⊗[R] C} (h : IsCoaction ρ) :
    dualContraction ρ 1 = 1 :=
  LinearMap.ext fun m => (dualContraction_eq_rid ρ 1 m).trans (h.rid_counit m)
theorem IsCoaction.dualContraction_mul {ρ : M →ₗ[R] M ⊗[R] C} (h : IsCoaction ρ)
    (φ ψ : CartierDual R C) :
    dualContraction ρ (φ * ψ) = dualContraction ρ φ * dualContraction ρ ψ :=
  LinearMap.ext fun m => by
    rw [Module.End.mul_apply, dualContraction_apply, dualContraction_apply ρ ψ,
      ← tensorToHom_lTensor_comul, ← h.coassoc, tensorToHom_assoc_rTensor]
theorem isCoaction_iff_dualContraction [Module.Finite R C] [Module.Projective R C]
    {ρ : M →ₗ[R] M ⊗[R] C} :
    IsCoaction ρ ↔ dualContraction ρ 1 = 1 ∧
      ∀ φ ψ, dualContraction ρ (φ * ψ) = dualContraction ρ φ * dualContraction ρ ψ := by
  refine ⟨fun h => ⟨h.dualContraction_one, h.dualContraction_mul⟩, fun ⟨h1, h2⟩ =>
    ⟨fun m => eq_of_forall_tensorToHom_pair fun φ ψ => ?_, fun m => ?_⟩⟩
  · rw [tensorToHom_lTensor_comul, tensorToHom_assoc_rTensor]
    exact congr($(h2 φ ψ) m).symm
  · refine (TensorProduct.rid R M).injective ?_
    rw [TensorProduct.rid_tmul, one_smul]
    exact (dualContraction_eq_rid ρ 1 m).symm.trans congr($h1 m)
def IsCoaction.dualAction {ρ : M →ₗ[R] M ⊗[R] C} (h : IsCoaction ρ) :
    CartierDual R C →ₐ[R] Module.End R M :=
  AlgHom.ofLinearMap (dualContraction ρ) h.dualContraction_one h.dualContraction_mul
@[simp] theorem IsCoaction.dualAction_apply {ρ : M →ₗ[R] M ⊗[R] C} (h : IsCoaction ρ)
    (w : CartierDual R C) : h.dualAction w = dualContraction ρ w := rfl
abbrev IsCoaction.dualModule {ρ : M →ₗ[R] M ⊗[R] C} (h : IsCoaction ρ) :
    Module (CartierDual R C) M :=
  Module.compHom M h.dualAction.toRingHom
variable (R C M) in

def coactionEquivDualAction [Module.Finite R C] [Module.Projective R C] :
    {ρ : M →ₗ[R] M ⊗[R] C // IsCoaction ρ} ≃ (CartierDual R C →ₐ[R] Module.End R M) where
  toFun ρ := ρ.2.dualAction
  invFun θ := ⟨(dualContractionEquiv R C M).symm θ.toLinearMap, by
    rw [isCoaction_iff_dualContraction, ← dualContractionEquiv_apply, Equiv.apply_symm_apply]
    exact ⟨map_one θ, map_mul θ⟩⟩
  left_inv ρ := Subtype.ext ((dualContractionEquiv R C M).symm_apply_apply ρ.1)
  right_inv θ := AlgHom.toLinearMap_injective
    ((dualContractionEquiv R C M).apply_symm_apply θ.toLinearMap)
@[simp] theorem coactionEquivDualAction_apply [Module.Finite R C] [Module.Projective R C]
    (ρ : {ρ : M →ₗ[R] M ⊗[R] C // IsCoaction ρ}) :
    coactionEquivDualAction R C M ρ = ρ.2.dualAction := rfl
end Comodule
section Augmented
variable {R : Type*} [CommRing R]
section Noncommutative
variable {D : Type*} [Ring D] [Algebra R D] {M : Type*} [AddCommGroup M] [Module R M] [Module D M]
  [IsScalarTower R D M]
end Noncommutative
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
end Augmented
section Invariants
variable {R H M : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [AddCommGroup M] [Module R M]
end Invariants
section Unramified
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
end Unramified
section BaseChange
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
def augmentationBaseChange (ε : D →ₐ[R] R) : K ⊗[R] D →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) ((Algebra.ofId R K).comp ε) fun _ _ => Commute.all _ _
@[simp] theorem augmentationBaseChange_tmul (ε : D →ₐ[R] R) (k : K) (d : D) :
    augmentationBaseChange K ε (k ⊗ₜ d) = k * algebraMap R K (ε d) := rfl
variable {K}
end BaseChange
section GenericFibre
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
  (K : Type*) [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [Module.IsTorsionFree R D] [Algebra.FormallyUnramified K (K ⊗[R] D)]
  [Algebra.EssFiniteType K (K ⊗[R] D)]
end GenericFibre
section ComoduleBaseChange
open CartierDual
variable {R K H M M' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module K M'] [IsScalarTower R K M']
variable [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H] [IsCocomm R H]
end ComoduleBaseChange
section Cramer
open Matrix
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
theorem det_mul_eq_zero_of_sum_mul_eq_zero {D : Type*} [CommRing D] {a : Matrix σ σ D} {x : σ → D}
    (h : ∀ i, ∑ j, a i j * x j = 0) (j : σ) : a.det * x j = 0 := by
  have h0 : a *ᵥ x = 0 := funext h
  have h1 : a.adjugate *ᵥ (a *ᵥ x) = a.det • x := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [h0, mulVec_zero] at h1
  exact (congrFun h1 j).symm
theorem det_mem_annihilator_span {D : Type*} [CommRing D] {a : Matrix σ σ D} {x : σ → D}
    (h : ∀ i, ∑ j, a i j * x j = 0) : a.det ∈ (Ideal.span (Set.range x)).annihilator :=
  (Submodule.mem_annihilator_span _ _).2 fun ⟨_, j, hj⟩ =>
    hj ▸ det_mul_eq_zero_of_sum_mul_eq_zero h j
open MvPowerSeries
variable {R : Type*} [CommRing R]
omit [DecidableEq σ] in

theorem exists_matrix_eq_sum_mul_X {τ : Type*} {f : τ → MvPowerSeries σ R}
    (hf : ∀ i, constantCoeff (f i) = 0) :
    ∃ a : Matrix τ σ (MvPowerSeries σ R), ∀ i, f i = ∑ j, a i j * X j := by
  have h (i) : ∃ c : σ → MvPowerSeries σ R, f i = ∑ j, c j * X j := by
    have : f i ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) :=
      germIdeal_eq_span (σ := σ) (R := R) ▸ hf i
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
    exact ⟨c, hc.symm⟩
  choose a ha using h
  exact ⟨a, ha⟩
omit [DecidableEq σ] in

theorem coeff_single_sum_mul_X (c : σ → MvPowerSeries σ R) (j : σ) :
    coeff (Finsupp.single j 1) (∑ l, c l * X l) = constantCoeff (c j) := by
  classical
  rw [map_sum, Finset.sum_eq_single j]
  · have := coeff_add_mul_monomial (0 : σ →₀ ℕ) (Finsupp.single j 1) (c j) 1
    rwa [zero_add, mul_one, ← X_def, coeff_zero_eq_constantCoeff_apply] at this
  · intro l _ hl
    exact X_dvd_iff.1 (dvd_mul_left (X l) (c l)) _ (Finsupp.single_eq_of_ne hl)
  · simp
variable {D : Type*} [CommRing D] [Algebra R D]
omit [DecidableEq σ] in

theorem ker_eq_span_range_X {π : MvPowerSeries σ R →ₐ[R] D} (hπ : Function.Surjective π)
    {ε : D →ₐ[R] R} (hε : ∀ g, ε (π g) = constantCoeff g) :
    RingHom.ker ε = Ideal.span (Set.range fun j => π (X j)) := by
  refine le_antisymm (fun d hd => ?_) (Ideal.span_le.2 ?_)
  · obtain ⟨g, rfl⟩ := hπ d
    obtain ⟨a, ha⟩ := exists_matrix_eq_sum_mul_X (f := fun _ : Unit => g) fun _ => (hε g).symm.trans hd
    rw [ha (), map_sum]
    exact Ideal.sum_mem _ fun j _ => by
      rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, hε]
theorem map_det_mul_map_X {π : MvPowerSeries σ R →ₐ[R] D} {a : Matrix σ σ (MvPowerSeries σ R)}
    (ha : ∀ i, π (∑ j, a i j * X j) = 0) (j : σ) : π a.det * π (X j) = 0 := by
  rw [AlgHom.map_det]
  exact det_mul_eq_zero_of_sum_mul_eq_zero (x := fun j => π (X j)) (fun i => by simpa using ha i) j
theorem map_det_mem_annihilator_ker {π : MvPowerSeries σ R →ₐ[R] D} (hπ : Function.Surjective π)
    {ε : D →ₐ[R] R} (hε : ∀ g, ε (π g) = constantCoeff g) {a : Matrix σ σ (MvPowerSeries σ R)}
    (ha : ∀ i, π (∑ j, a i j * X j) = 0) : π a.det ∈ (RingHom.ker ε).annihilator := by
  rw [ker_eq_span_range_X hπ hε, AlgHom.map_det]
  exact det_mem_annihilator_span fun i => by simpa using ha i
theorem constantCoeff_det {a : Matrix σ σ (MvPowerSeries σ R)} {f : σ → MvPowerSeries σ R}
    (hf : ∀ i, f i = ∑ j, a i j * X j) :
    constantCoeff a.det = (Matrix.of fun i j => coeff (Finsupp.single j 1) (f i)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [hf, coeff_single_sum_mul_X, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
omit [Fintype σ] [DecidableEq σ] in

def quotientConstantCoeff {τ : Type*} (f : τ → MvPowerSeries σ R)
    (hf : ∀ i, constantCoeff (f i) = 0) :
    (MvPowerSeries σ R ⧸ Ideal.span (Set.range f)) →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ { constantCoeff with commutes' := fun r => constantCoeff_C r }
    fun _ hg => (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hf i) :
      Ideal.span (Set.range f) ≤ germIdeal σ R) hg
omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem quotientConstantCoeff_mk {τ : Type*} (f : τ → MvPowerSeries σ R)
    (hf : ∀ i, constantCoeff (f i) = 0) (g : MvPowerSeries σ R) :
    quotientConstantCoeff f hf (Ideal.Quotient.mk _ g) = constantCoeff g := rfl
omit [DecidableEq σ] in

theorem constantCoeff_eq_zero_of_eq_sum_mul_X {τ : Type*} {a : Matrix τ σ (MvPowerSeries σ R)}
    {f : τ → MvPowerSeries σ R} (hf : ∀ i, f i = ∑ j, a i j * X j) (i : τ) :
    constantCoeff (f i) = 0 := by
  simp [hf]
theorem cramer_quotient {a : Matrix σ σ (MvPowerSeries σ R)} {f : σ → MvPowerSeries σ R}
    (hf : ∀ i, f i = ∑ j, a i j * X j) :
    let ε := quotientConstantCoeff f (constantCoeff_eq_zero_of_eq_sum_mul_X hf)
    let Λ := Ideal.Quotient.mk (Ideal.span (Set.range f)) a.det
    (∀ j, Λ * Ideal.Quotient.mk _ (X j) = 0) ∧ Λ ∈ (RingHom.ker ε).annihilator ∧
      ε Λ = (a.map constantCoeff).det ∧
      ε Λ = (Matrix.of fun i j => coeff (Finsupp.single j 1) (f i)).det := by
  have ha (i) : Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)) (∑ j, a i j * X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, hf i⟩)
  exact ⟨map_det_mul_map_X ha,
    map_det_mem_annihilator_ker (Ideal.Quotient.mkₐ_surjective R _) (fun _ => rfl) ha,
    RingHom.map_det (constantCoeff : MvPowerSeries σ R →+* R) a, constantCoeff_det hf⟩
end Cramer
universe u v w
section Examples
example : ¬ ∀ w : CartierDual ℤ (AddMonoidAlgebra ℤ (ZMod 2)),
    dualContraction (comul (R := ℤ)) w (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℤ)) =
      w 1 • AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℤ) := fun h => by
  have h1 := h ((CartierDual.addMonoidAlgebraEquiv ℤ (ZMod 2)).symm (Pi.single 0 1))
  rw [dualContraction_apply, AddMonoidAlgebra.one_def] at h1
  simp [eq_comm] at h1
open MvPowerSeries in

example : ∃ ε : (MvPowerSeries Unit ℤ ⧸
      Ideal.span (Set.range fun _ : Unit => (2 + X ()) * (X () : MvPowerSeries Unit ℤ))) →ₐ[ℤ] ℤ,
    Ideal.Quotient.mk _ (2 + X ()) ∈ (RingHom.ker ε).annihilator ∧
      ε (Ideal.Quotient.mk _ (2 + X ())) = 2 := by
  have h := cramer_quotient (a := Matrix.of fun _ _ : Unit => (2 + X () : MvPowerSeries Unit ℤ))
    (f := fun _ : Unit => (2 + X ()) * X ()) (by simp)
  refine ⟨_, by simpa using h.2.1, ?_⟩
  simp [map_ofNat]
end Examples
end GlobalTheory


