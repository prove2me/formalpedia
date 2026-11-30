-- Prove2me | Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T15:11:13.205922+00:00
-- url     : https://prove2.me/theorems/67e87ff8-c721-59b7-9fed-01400e248ee1
-- title:
--   IUnfold
-- statement:
--   Definitions and structural lemmas for IUnfold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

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
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
section MultAbs
variable {G : Type*} [Group G]
end MultAbs
section Inst
variable (I : AutInst)
def normI (g : I.Ginf) : ℝ := ∏ v, WuDecay.opn (uMat (g v))
def nilradicalExponent : ℝ := 4 * (I.n : ℝ) ^ 2 * Real.sqrt (2 * ((Finset.univ.sup fun v => I.qAt v : ℕ) : ℝ))
def TauTrans : Prop :=
  1 ≤ I.n → ∀ (x : I.GA) (g : I.Ginf),
    LitS.Size.tau1 I x ≤ LitS.Size.tau1 I (x * ((g, 1) : I.GA)) * normI I g ^ ((1 : ℝ) / (I.f : ℝ))
def NormPow : Prop :=
  1 ≤ I.n → ∀ g : I.Ginf, normI I g ^ ((4 * I.n ^ 2 : ℕ) : ℝ) ≤ normI I g ^ nilradicalExponent I
def NormGeOne : Prop := 1 ≤ I.n → ∀ g : I.Ginf, 1 ≤ normI I g
def OmCover : Prop :=
  ∀ Ω : Set I.GA, IsCompact Ω → ∃ (r : InfinitePlace I.F → ℝ) (K' : Subgroup I.Gf) (A : Finset I.Gf),
    (∀ v, 0 ≤ r v) ∧ (K' : Set I.Gf) ⊆ I.Kset ∧
      Ω ⊆ ⋃ a ∈ A, (fun w => w * ((1, a) : I.GA)⁻¹) ⁻¹' Count.Om I r (K' : Set I.Gf)
end Inst
section Steps
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def SCompact : Prop :=
  ∃ CS : Set X.B.I.GA, IsCompact CS ∧ ∀ y : X.B.I.GA, y.1 ∈ X.SinfU u → y.2 ∈ SfinU X u →
    ∃ σ ∈ Srat X u, ∃ c ∈ CS, y = σ * c
def LevelSubgroupCompactOpen : Prop := IsOpen X.K2 ∧ IsCompact X.K2
def PsiUnit : Prop := ∀ n ∈ X.NfinU u, ‖X.psiFinU u n‖ ≤ 1
def ColBound (hK : X.LevelSubgroupCharacter) : Prop :=
  ∀ T : Cu X u hK, ∃ M : ℝ, ∀ (h : Hfin X u) (ξ : X.Vpi u),
    ‖(T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) ξ (1, h)‖ ≤ M * ‖ξ‖
def WuNormInv : Prop := ∀ s ∈ X.SinfU u, ∀ x, ‖X.Wu u (s * x)‖ = ‖X.Wu u x‖
def WeightMeas : Prop := Measurable (WuDecay.nuInf X u) ∧ Measurable fun x => ‖X.Wu u x‖
def SinfSection : Prop :=
  ∀ C : Set X.B.I.Ginf, IsCompact C → ∃ (a : X.B.I.Ginf → ℝ≥0∞) (B : ℝ≥0∞), Measurable a ∧ (∀ x, a x ≤ 1) ∧
    B < ⊤ ∧ (∀ x, ∫⁻ p, a (p.1 * p.2 * x) ∂((X.muN u).prod (X.muH u)) ≤ B) ∧
    ∀ x, ∃ t ∈ X.SinfU u, ∀ c ∈ C, c ∈ X.SinfU u → a (c * t * x) = 1
end Steps
section SGrp
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end SGrp
section Weight
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def wt (x : X.B.I.Ginf) : ℝ≥0∞ := ENNReal.ofReal (WuDecay.nuInf X u x ^ WuDecay.N1 X) * ‖X.Wu u x‖ₑ
end Weight
section Close
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Close
section Norms
end Norms
section Close2
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Close2
section TauT
open LitS.Size
variable (I : AutInst)
end TauT
end Formalism.L2.SG.Pf


