-- Prove2me | Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:50:50.691428+00:00
-- url     : https://prove2.me/theorems/5f68544e-e0a0-490a-af5a-5ac09bc65fb3
-- title:
--   In HHCut
-- statement:
--   Definitions and structural lemmas for In HHCut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHCut.lean

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem muA_isHaar' (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] :
    (I.muA μf).IsHaarMeasure := by
  unfold Formalism.MainNotions.S.AutInst.muA Formalism.REAL.muG
  infer_instance
section Abs
variable {G : Type*} [Group G]
end Abs
section WellDef
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def NfinGroup : Prop :=
  (∀ n ∈ X.NfinU u, ∀ n' ∈ X.NfinU u, n * n' ∈ X.NfinU u ∧
      X.psiFinU u (n * n') = X.psiFinU u n * X.psiFinU u n') ∧
    ∀ n ∈ X.NfinU u, n⁻¹ ∈ X.NfinU u
def NfinConj : Prop :=
  ∀ h : Hfin X u, ∀ n ∈ X.NfinU u, (h : X.B.I.Gf) * n * (h : X.B.I.Gf)⁻¹ ∈ X.NfinU u ∧
    X.psiFinU u ((h : X.B.I.Gf) * n * (h : X.B.I.Gf)⁻¹) = X.psiFinU u n
def LevelDec : Prop :=
  ∀ n ∈ X.NfinU u, ∀ h : Hfin X u, (X.xu u)⁻¹ * (n * (h : X.B.I.Gf)) * X.xu u ∈ X.K2 →
    (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.K2 ∧
      X.chi2 ((X.xu u)⁻¹ * (n * (h : X.B.I.Gf)) * X.xu u) =
        X.psiFinU u n * X.chi2 ((X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u)
end WellDef
section Props
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def WuRph : Prop :=
  ∀ x, Integrable (fun y => X.ph y • X.Wu u (x * y)) (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧
    ∫ y, X.ph y • X.Wu u (x * y) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = X.Wu u x
def PhMeas (hK : X.LevelSubgroupCharacter) : Prop := ∀ T : Cu X u hK, Measurable (Ph X u hK T)
def PhLeftInv (hK : X.LevelSubgroupCharacter) : Prop :=
  ∀ T : Cu X u hK, ∀ γ ∈ Srat X u, ∀ y, Ph X u hK T (γ * y) = Ph X u hK T y
def evL (hK : X.LevelSubgroupCharacter) (T : Cu X u hK) (h : Hfin X u) : X.Vpi u →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj ((1 : Hinf X u), h)).comp (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)))
end Props
section Lin
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Lin
section Fold
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def SratFund : Prop := ∃ Fs : Set X.B.I.GA, IsFundamentalDomain (Srat X u) Fs (X.B.I.muA X.B.μf)
def MultPoly : Prop :=
  ∀ Ω CC : Set X.B.I.GA, IsCompact Ω → IsCompact CC → ∃ C : ℝ, ∀ c ∈ CC, ∀ g : X.B.I.Ginf,
    FoldBound.mult (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω (c * (g, 1)) ≤
      ENNReal.ofReal (C * WuDecay.normInf X g ^ WuDecay.N1 X)
def IUnfold (hK : X.LevelSubgroupCharacter) : Prop :=
  MultPoly X → WuDecay.WuDecay X → PhWellDef X u hK →
    ∀ (T : Cu X u hK) (Ω : Set X.B.I.GA), IsCompact Ω → ∀ Fs : Set X.B.I.GA,
      IsFundamentalDomain (Srat X u) Fs (X.B.I.muA X.B.μf) →
        PoincareSeriesSquareIntegrable.multiplicityLIntegral (X.B.I.muA X.B.μf) (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω Fs (Ph X u hK T) < ⊤
def PhReprod (hK : X.LevelSubgroupCharacter) : Prop :=
  ∃ (Ω₀ : Set X.B.I.GA) (a : ℝ≥0), IsCompact Ω₀ ∧ (1 : X.B.I.GA) ∈ Ω₀ ∧ ∀ (T : Cu X u hK) (y : X.B.I.GA),
    ‖Ph X u hK T y‖ₑ ≤ (a : ℝ≥0∞) * ∫⁻ ω in Ω₀, ‖Ph X u hK T (y * ω)‖ₑ ∂(X.B.I.muA X.B.μf)
def FoldReadyX : Prop :=
  LocallyCompactSpace X.B.I.GA ∧ SecondCountableTopology X.B.I.GA ∧ T2Space X.B.I.GA ∧
    BorelSpace X.B.I.GA ∧ DiscreteTopology (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I)
def FundBridge : Prop :=
  IsFundamentalDomain (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) X.B.fund (X.B.I.muA X.B.μf)
def PhInt : Prop := Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I)
def ArchimedeanConvolutionFixesInvariantL2 : Prop :=
  ∀ f : X.B.I.GA → ℂ, Measurable f → (∀ γ ∈ X.B.I.GFset, ∀ y, f (γ * y) = f y) →
    ∀ hm : MemLp f 2 ((X.B.I.muA X.B.μf).restrict X.B.fund), PhInt X →
      (∀ᵐ y ∂(X.B.I.muA X.B.μf),
        ∫ z, X.ph z * f (y * (z, 1)) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = f y) →
      X.Rph (hm.toLp f) = hm.toLp f
def IdempotentFixesInvariantL2 : Prop :=
  ∀ f : X.B.I.GA → ℂ, Measurable f → (∀ γ ∈ X.B.I.GFset, ∀ y, f (γ * y) = f y) →
    ∀ hm : MemLp f 2 ((X.B.I.muA X.B.μf).restrict X.B.fund),
      (∀ᵐ y ∂(X.B.I.muA X.B.μf), ∫ g, X.B.e g * f (y * (1, g)) ∂X.B.μf = f y) →
      X.B.Re (hm.toLp f) = hm.toLp f
def PserMeas (hK : X.LevelSubgroupCharacter) : Prop :=
  PhMeas X u hK → ∀ (T : Cu X u hK) (Dt : Set X.B.I.GA), IsReps X u Dt →
    (∀ x, Summable fun δ : Dt => ‖Ph X u hK T ((δ : X.B.I.GA) * x)‖) → Measurable (Pser X u hK Dt T)
def PserRph (hK : X.LevelSubgroupCharacter) : Prop :=
  WuDecay.FoldOK X u hK → PhInt X → PhProps X u hK → ∀ (T : Cu X u hK) (Dt : Set X.B.I.GA), IsReps X u Dt →
    ∀ᵐ y ∂(X.B.I.muA X.B.μf),
      ∫ z, X.ph z * Pser X u hK Dt T (y * (z, 1)) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = Pser X u hK Dt T y
end Fold
end Formalism.L2.SG.PoincareInHH.Cut


