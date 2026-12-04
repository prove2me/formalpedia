-- Prove2me | Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T19:15:31.062993+00:00
-- url     : https://prove2.me/theorems/d98b9a60-b998-5d8b-9f39-c2d6ebf9349a
-- title:
--   Base Matrix Algebra
-- statement:
--   Definitions and structural lemmas for Base Matrix Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/BaseMatrixAlgebra.lean

import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model.TS (fockR)
def RestTSX : Prop :=
  ∀ (p n' : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O),
    HidaSetting p n' W Qq O Kf ι σ j w →
    ∀ (m r : ℕ) (X : Fin n' → Fin (m + 1) → ℤ), IsDominant X →
    ∃ (Ψ : Module.Dual Kf ↥(Vsp Kf X) ≃ₗ[Kf] ↥(Vsp Kf X)) (c : Kf), c ≠ 0 ∧
      TSProp p n' (W := W) (O := O) ι σ w r X Ψ ∧
      ∀ y u : Vsp Kf X, Ψ.symm y u =
        c * fockR (u : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
          (y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
def OpFAt {n' : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] {m : ℕ} (TT : Finset (Fin n'))
    (d : Fin n' → ℕ) (rest : Fin n' → Fin (m + 1) → ℤ) (c0 : ℕ)
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d))) : Prop :=
  ∀ (κ : Kf) (β s : Vsp Kf rest) (F : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O)),
    ∃ F' : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O),
      (F' : MvPolynomial (Fin n' × Fin (m + 1)) (KK O)) ∈
        OpCl TT c0 (Submodule.span (KK O) {(F : MvPolynomial (Fin n' × Fin (m + 1)) (KK O))}) ∧
      ∀ Y : Vsp Kf (flW (m := m) d),
        fockR ((Θ F' : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
            (Y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
          κ * fockR (((Θ F : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) *
              (s : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf))
            ((Y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) *
              (β : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf))
def OpFStep (C : ℝ) : Prop :=
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ),
    ∀ hSet : UnramifiedQuadraticSetting p n' W Qq O Kf ι σ j w,
    Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar →
    ∀ (hm : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq), IsUnit hm.det →
      ∀ Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) (dT TT lam0)).restrictScalars O) ≃ₗ[O]
      ↥(Vsp Kf (flW (m := m) (dT TT lam0))),
        IsTrueTheta hSet.1 (dT TT lam0) (flW (dT TT lam0)) (vecE n') hm Θ →
        OpFAt TT (dT TT lam0) (topW TT (restW TT lam0)) c0 Θ
def RestOpF : Prop := ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → OpFStep C
end Formalism.MainNotions.TestSideCounting


