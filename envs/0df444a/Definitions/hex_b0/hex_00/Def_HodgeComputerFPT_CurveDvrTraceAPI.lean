-- Prove2me | Definitions.hex_b0.hex_00.Def_HodgeComputerFPT_CurveDvrTraceAPI
-- name    : HodgeComputerFPT_CurveDvrTraceAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:11:00.754097+00:00
-- url     : https://prove2.me/theorems/b0005fb3-b6f8-5770-8037-80dabff12cb4
-- title:
--   HodgeComputer definitions: CurveDvrTraceAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CurveDvrTraceAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCurveDvrTrace.lean

import Definitions.hex_55.hex_fe.Def_HodgeComputerFPT_CurveDvrTrace_TwoOpen
import Theorems.hex_93.hex_9f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_twoOpenCechTraceRes_eq
import Theorems.hex_b9.hex_88.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_regular_residue

set_option autoImplicit false

open scoped Polynomial LaurentPolynomial nonZeroDivisors
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

namespace FptCech

universe u

theorem twoOpenCechTraceRes_eq_of_lift_and_coboundary
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    {c c' : cechObj sX W 2 1} (hc : cechDiff sX W 2 1 c = 0)
    (e : cechObj sX W 2 0) (hdiff : c' - c = cechDiff sX W 2 0 e)
    (L' : TwoOpenLift sX U₀ Uinf W 2 c') :
    twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf :=
  HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq bD sX hU₀ hUinf hres₀ φinf hintInf hresInf hcompatInf W hWaff hWcov hc e hdiff L'

theorem regular_residue_of_finite_P1_cover
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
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
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X XL : Scheme.{u}} [X.IsSeparated] [XL.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sXL : XL ⟶ Spec (CommRingCat.of K))
    {j : XL ⟶ X} (hj : j ≫ sX = sXL)
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (hU₀L : IsAffineOpen (j ⁻¹ᵁ U₀)) (hUinfL : IsAffineOpen (j ⁻¹ᵁ Uinf))
    -- Integral `ℙ¹_D`-cover structure on `X`
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    -- Integral `ℙ¹_L`-cover structure on `XL`
    [Algebra L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower K L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [Algebra (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower K L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower L[X] (Sec sXL (j ⁻¹ᵁ U₀)) M] [Algebra.IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ U₀))]
    (hres₀L : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_left) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀)) M)
    [Algebra (Sec sXL (j ⁻¹ᵁ Uinf)) M] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ Uinf)) M]
    (φinfL : L[X] →ₐ[K] Sec sXL (j ⁻¹ᵁ Uinf))
    (hintInfL : ∀ b : Sec sXL (j ⁻¹ᵁ Uinf),
      @IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ Uinf)) _ _ φinfL.toRingHom.toAlgebra b)
    (hresInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_right) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M)
    (hcompatInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (toLaurentInvAlgHom K L))
    -- Compatibility of `j^*` on `U₀ ⊓ Uinf` with `M`
    (hjM : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secPullback hj (U := U₀ ⊓ Uinf) (V := j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf) (fun _ hx => hx)) =
      IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M)
    -- Finite affine cover `W` of `X` whose pullback is affine on `XL`
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWaffL : ∀ i, IsAffineOpen (j ⁻¹ᵁ W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : cechObj sX W 2 1) (hc : cechDiff sX W 2 1 c = 0) :
    have : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    have hWcovL : ⨆ i : Fin m, j ⁻¹ᵁ W i = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin m, j ⁻¹ᵁ W i) ↔ True
      simp only [iff_true, Opens.mem_iSup]
      have hxTop : j.base x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxTop
      exact ⟨i, hi⟩
    have hcL : cechDiff sXL (fun i => j ⁻¹ᵁ W i) 2 1
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) = 0 := by
      rw [cechDiff_cechPullback, hc, map_zero]
    let η := twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc
    (∀ L_lift : TwoOpenLift sX U₀ Uinf W 2 c,
      η = laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L_lift.θ₀inf) ∧
    (∀ (c' : cechObj sX W 2 1) (hc' : cechDiff sX W 2 1 c' = 0) (e : cechObj sX W 2 0),
      c' - c = cechDiff sX W 2 0 e →
      twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c' hc' = η) ∧
    (deRhamMap (IsScalarTower.toAlgHom K D L) 1 η =
      twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) sXL hU₀L hUinfL (fun i => j ⁻¹ᵁ W i) hWaffL hWcovL
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) hcL) :=
  HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_regular_residue hLF bD sX sXL hj hU₀ hUinf hU₀L hUinfL hres₀ φinf hintInf hresInf hcompatInf hres₀L φinfL hintInfL hresInfL hcompatInfL hjM W hWaff hWaffL hWcov c hc

end FptCech


