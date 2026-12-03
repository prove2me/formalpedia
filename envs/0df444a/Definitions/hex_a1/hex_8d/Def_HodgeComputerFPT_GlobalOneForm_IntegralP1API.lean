-- Prove2me | Definitions.hex_a1.hex_8d.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1API
-- name    : HodgeComputerFPT_GlobalOneForm_IntegralP1API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:41:51.402127+00:00
-- url     : https://prove2.me/theorems/a18dfa61-4a55-5a19-9881-c766928bdca9
-- title:
--   HodgeComputer definitions: GlobalOneForm IntegralP1API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_IntegralP1API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_58.hex_7b.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1BundleStep1
import Definitions.hex_b1.hex_86.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1BundleReg
import Theorems.hex_85.hex_60.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_integralP1_step1
import Theorems.hex_f5.hex_31.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_integralP1_regular

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

lemma integralP1OverlapEquivL_res_left {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) :
    (integralP1OverlapEquivL hLF ϖ hϖ
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (show integralP1J K D M ϖ ⁻¹ᵁ ((integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁) ≤
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ from fun _ hx => hx.1) x)).1 =
      (integralP1Equiv0L hLF ϖ hϖ x).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1.integralP1OverlapEquivL_res_left hLF ϖ hϖ x

lemma integralP1OverlapEquivL_res_right {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) :
    (integralP1OverlapEquivL hLF ϖ hϖ
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (show integralP1J K D M ϖ ⁻¹ᵁ ((integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁) ≤
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁ from fun _ hx => hx.2) x)).1 =
      (integralP1Equiv1L hLF ϖ hϖ x).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1.integralP1OverlapEquivL_res_right hLF ϖ hϖ x

theorem exists_dvr_oneForm_of_integralP1_cover {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    {m : ℕ} (W : Fin m → (integralP1GlueData K D M).scheme.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M).sX W 2 1)
    (hc : HodgeComputer.CechDeRham.cechDiff (integralP1GlueData K D M).sX W 2 1 c = 0)
    (L_lift : FptCech.TwoOpenLift
      (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun i => le_refl _) 2 1 c)) :
    haveI : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    ∃ ηD : KaehlerDifferential K D,
      (⟨ExteriorAlgebra.ι L (KaehlerDifferential.map K K D L ηD), by
          change _ ∈ (LinearMap.range (ExteriorAlgebra.ι L)) ^ 1
          rw [pow_one]; exact LinearMap.mem_range_self _ _⟩ : HodgeComputer.CechDeRham.deRhamModule K L 1) =
        FptCech.laurentTraceRes (K := K) (D := L) (F := F) (M := M)
          (FptCech.baseChangeKaehlerBasis bD) ↥(integralClosure L[T;T⁻¹] M)
          (HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (K := K) (D := D) (L := L) (F := F) (M := M) hLF ϖ hϖ).toAlgHom.comp
            (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_regular.exists_dvr_oneForm_of_integralP1_cover hLF bD ϖ hϖ W hWaff hWcov c hc L_lift

lemma isFractionRing_poly_of_isFractionRing {D L F : Type} [CommRing D] [IsDomain D]
    [Field L] [Field F] [Algebra D L] [IsFractionRing D L]
    [Algebra L F] [Algebra D[X] F] [Algebra L[X] F]
    (hDF : ∀ p : D[X], algebraMap D[X] F p = algebraMap L[X] F (Polynomial.map (algebraMap D L) p))
    [IsFractionRing L[X] F] :
    IsFractionRing D[X] F :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_regular.isFractionRing_poly_of_isFractionRing hDF

lemma isFractionRing_laurent_of_poly {R F : Type} [CommRing R] [IsDomain R]
    [Field F] [Algebra R[X] F] [Algebra R[T;T⁻¹] F] [IsScalarTower R[X] R[T;T⁻¹] F]
    [IsFractionRing R[X] F] :
    IsFractionRing R[T;T⁻¹] F :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_regular.isFractionRing_laurent_of_poly

end FptGlobalOneForm


