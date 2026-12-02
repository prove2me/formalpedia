-- Prove2me | Definitions.hex_f0.hex_35.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1BundleStep2
-- name    : HodgeComputerFPT_GlobalOneForm_IntegralP1BundleStep2
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:29:11.034194+00:00
-- url     : https://prove2.me/theorems/f0359f6f-7209-5707-86e8-24158520f2bc
-- title:
--   HodgeComputer definitions: GlobalOneForm IntegralP1BundleStep2
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_IntegralP1BundleStep2` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_f0.hex_4e.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

/-- Bundled `IntegralP1Cover` generic-fiber trace-residue step (`Part 3C-2c`). -/
structure IntegralP1Step2Bundle : Prop where
  integralP1_twoOpen_eq_laurentTraceRes_step : ∀ {K D L F M : Type} [Field K] [CharZero K]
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
    [Algebra.FormallyEtale D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    [Algebra L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower K L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [Algebra L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [IsScalarTower K L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [IsScalarTower L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [Algebra.IsIntegral L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [(((integralP1GlueData K D M).scheme.basicOpen (integralP1VarpiX K D M ϖ)).toScheme).IsSeparated]
    (_h01L_eq : ∀ x, algebraMap (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M x =
      (integralP1OverlapEquivL hLF ϖ hϖ x).1)
    (_h01L_res_left :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) inf_le_left) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M)
    (φinfL : L[X] →ₐ[K] HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))
    (_hintInfL : ∀ b : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁),
      @IsIntegral L[X] _ _ _ φinfL.toRingHom.toAlgebra b)
    (_h01L_res_right :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) inf_le_right) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M)
    (_hφinfL :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (FptCech.toLaurentInvAlgHom K L))
    {m : ℕ} (W : Fin m → (integralP1GlueData K D M).scheme.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (c : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M).sX W 2 1)
    (hU₀L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))
    (hU₁L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))
    (hWcovL : ⨆ i : Fin m, integralP1J K D M ϖ ⁻¹ᵁ W i = ⊤)
    (hcL : HodgeComputer.CechDeRham.cechDiff (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2 1
        (FptCech.cechPullback (f := integralP1J K D M ϖ)
          (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
          (sX := (integralP1GlueData K D M).sX)
          (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
          rfl (fun _ => le_refl _) 2 1 c) = 0)
    (L_lift : FptCech.TwoOpenLift
      (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun _ => le_refl _) 2 1 c)),
    FptCech.twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
      (FptCech.baseChangeKaehlerBasis bD)
      (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      hU₀L hU₁L
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i)
      (fun i => (hWaff i).ι_basicOpen_preimage (integralP1VarpiX K D M ϖ))
      hWcovL
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun _ => le_refl _) 2 1 c) hcL =
      FptCech.laurentTraceRes (K := K) (D := L) (F := F) (M := M)
        (FptCech.baseChangeKaehlerBasis bD) ↥(integralClosure L[T;T⁻¹] M)
        (HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (K := K) (D := D) (L := L) (F := F) (M := M) hLF ϖ hϖ).toAlgHom.comp
          (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf)

end FptGlobalOneForm


