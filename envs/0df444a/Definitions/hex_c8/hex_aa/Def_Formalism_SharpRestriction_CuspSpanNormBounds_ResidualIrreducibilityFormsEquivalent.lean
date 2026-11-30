-- Prove2me | Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:58:05.031193+00:00
-- url     : https://prove2.me/theorems/c8aa6b87-08cd-4a3f-8932-16ad8e891d64
-- title:
--   Residual Irreducibility Forms Equivalent
-- statement:
--   Definitions and structural lemmas for Residual Irreducibility Forms Equivalent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions
section Parts25
variable {D : Formalism.BasicNotions.D7} {C : ℝ}
end Parts25
section RadialChainStatements
variable (D : Formalism.BasicNotions.D7) (C : ℝ)
end RadialChainStatements
section BlockEstimateTheorem
variable (D : Formalism.BasicNotions.D7) (C : ℝ)
end BlockEstimateTheorem
section HereditaryPositivity
variable (D : Formalism.BasicNotions.D7) (C : ℝ)
end HereditaryPositivity
section RadialRuleConsequences
variable (D : Formalism.BasicNotions.D7) (C : ℝ)
end RadialRuleConsequences
section OnePlaceEstimates
variable (D : Formalism.BasicNotions.D7) (C : ℝ)
variable (Gm : HereditaryPositivity.GM) (Ks : ℕ) (E₀ Eg E₁ E₂ E₃ : ℝ)
end OnePlaceEstimates
open Filter Topology in

def HereditaryPositivity.EnergyBridge (D : Formalism.BasicNotions.D7) (Ks : ℕ) (C₀ Cg : ℝ) : Prop :=
  ∀ (k0 : ℕ) (X : S.GramWordSpace.Dat D k0), X.Std Ks C₀ Cg → ∀ χ : ℝ → ℝ, S.IsCutoff χ → ∀ w : S.GramWordSpace.GWord D, X.admitted w →
    S.GramWordSpace.Len (S.GramWordSpace.NN D Ks) w → ∀ ε : ℝ, 0 < ε → ∀ v,
      X.gramLow v 0 (Nat.zero_le _) (w v) (X.Fv χ ε v) S.GramWordSpace.pt0 S.GramWordSpace.pt0 =
        RadialRuleConsequences.energy (X.B v) (X.μsec v) (X.I v) (w v) (RadialRuleConsequences.cutF (X.B v).z (X.B v).z' χ ε (X.f v))
section P07aE
variable (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (Ks : ℕ) (E₀ Eg E₁ E₂ E₃ : ℝ)
end P07aE
def RadialRuleConsequences.Rest (D : Formalism.BasicNotions.D7) (CB Co Cd Cs c C₁ : ℝ) : Prop :=
  RadialRuleConsequences.adm1 D CB ∧ RadialRuleConsequences.CapelliEigenvalueAlt D ∧ RadialRuleConsequences.adm3b D ∧ RadialRuleConsequences.ArithmeticRiemannRochThetaCond D ∧ RadialRuleConsequences.DualityForLists D CB Co Cd ∧ RadialRuleConsequences.adm9 D ∧
    RadialRuleConsequences.PlaneWaveLetters D ∧ RadialRuleConsequences.SliceBoundC D Cs ∧ RadialRuleConsequences.SmoothnessTheoremP D CB ∧ RadialRuleConsequences.SliceBoundE D Cs ∧ RadialRuleConsequences.adm13 D c C₁ ∧ RadialRuleConsequences.adm14 D ∧ RadialRuleConsequences.adm15 D ∧
    RadialRuleConsequences.adm16 D ∧ RadialRuleConsequences.adm17 D ∧ RadialRuleConsequences.adm18 D
def RadialChainStatements.Rest (D : Formalism.BasicNotions.D7) (CB Co Cd Cs c C₁ Cg₁ Cg₂ : ℝ) : Prop :=
  RadialChainStatements.adm1 D CB ∧ RadialChainStatements.CapelliEigenvalueAlt D ∧ RadialChainStatements.adm3b D ∧ RadialChainStatements.ArithmeticRiemannRochThetaCond D ∧ RadialChainStatements.DualityForLists D CB Co Cd ∧ RadialChainStatements.adm9 D ∧
    RadialChainStatements.PlaneWaveLetters D ∧ RadialChainStatements.SliceBoundC D Cs ∧ RadialChainStatements.SmoothnessTheoremP D CB ∧ RadialChainStatements.SliceBoundE D Cs ∧ RadialChainStatements.adm13 D c C₁ ∧ RadialChainStatements.adm14 D ∧
    RadialChainStatements.adm15 D ∧ RadialChainStatements.adm16 D ∧ RadialChainStatements.adm17 D Cg₁ Cg₂ ∧ RadialChainStatements.adm18 D
def HereditaryPositivity.Rest (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (CB Co Cd Cs c C₁ : ℝ) (Ks : ℕ) (C₀ Cg : ℝ) : Prop :=
  HereditaryPositivity.adm1 D CB ∧ HereditaryPositivity.CapelliEigenvalueAlt D ∧ HereditaryPositivity.adm3b D ∧ HereditaryPositivity.ArithmeticRiemannRochThetaCond D ∧ HereditaryPositivity.DualityForLists D CB Co Cd ∧ HereditaryPositivity.adm9 D ∧
    HereditaryPositivity.PlaneWaveLetters D ∧ HereditaryPositivity.SliceBoundC D Cs ∧ HereditaryPositivity.SmoothnessTheoremP D CB ∧ HereditaryPositivity.SliceBoundE D Gm Ks C₀ Cg ∧ HereditaryPositivity.TopLevelPlaneWave D Gm Ks C₀ Cg ∧
    HereditaryPositivity.LowerLevelPositivity D Ks C₀ Cg ∧ HereditaryPositivity.adm13 D c C₁ ∧ HereditaryPositivity.adm14 D ∧ HereditaryPositivity.adm15 D ∧ HereditaryPositivity.adm16 D ∧ HereditaryPositivity.adm17 D ∧ HereditaryPositivity.adm18 D
def OnePlaceEstimates.Rest (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (CB Co Cd Cg₁ Cg₂ c C₁ Cs C₃ : ℝ) : Prop :=
  OnePlaceEstimates.adm1 D CB ∧ OnePlaceEstimates.ArithmeticRiemannRochThetaCond D ∧ OnePlaceEstimates.ConjugateSelfDualCharacter D CB Co Cd ∧ OnePlaceEstimates.DualityInequality D ∧ OnePlaceEstimates.adm11 D Cg₁ Cg₂ ∧ OnePlaceEstimates.adm12 D CB ∧
    OnePlaceEstimates.ShortGridGramBound D Gm CB Cs ∧ OnePlaceEstimates.LiftGridGramBound D Gm CB Cs ∧ OnePlaceEstimates.LargeBlockGridBound D Gm CB Cs C₃ ∧ OnePlaceEstimates.UniformGridGramBound D Gm CB Cs C₃ ∧ OnePlaceEstimates.adm18 D ∧
    OnePlaceEstimates.DualTranslationPrinciple D ∧ OnePlaceEstimates.adm19 D ∧ OnePlaceEstimates.adm20 D ∧ OnePlaceEstimates.adm21 D c C₁ ∧ OnePlaceEstimates.CapelliEigenvalueAlt D
def BlockEstimateTheorem.Rest (D : Formalism.BasicNotions.D7) (Gm : BlockEstimateTheorem.GM) (Ks : ℕ) (CB Co Cd Cs c C₁ Cg₁ Cg₂ E₀ Eg : ℝ) : Prop :=
  BlockEstimateTheorem.adm1 D CB ∧ BlockEstimateTheorem.CapelliEigenvalueAlt D ∧ BlockEstimateTheorem.adm3b D ∧ BlockEstimateTheorem.ArithmeticRiemannRochThetaCond D ∧ BlockEstimateTheorem.DualityForLists D CB Co Cd ∧ BlockEstimateTheorem.adm9 D ∧
    BlockEstimateTheorem.PlaneWaveLetters D ∧ BlockEstimateTheorem.SliceBoundC D Cs ∧ BlockEstimateTheorem.SmoothnessTheoremP D CB ∧ BlockEstimateTheorem.SliceBoundE D Gm Ks E₀ Eg ∧ BlockEstimateTheorem.TopLevelPlaneWave D Gm Ks E₀ Eg ∧
    BlockEstimateTheorem.LowerLevelPositivity D Ks E₀ Eg ∧ BlockEstimateTheorem.adm23 D ∧
    BlockEstimateTheorem.adm13 D c C₁ ∧ BlockEstimateTheorem.adm14 D ∧ BlockEstimateTheorem.adm15 D ∧ BlockEstimateTheorem.adm16 D ∧ BlockEstimateTheorem.adm17 D Cg₁ Cg₂ ∧ BlockEstimateTheorem.adm18 D
section Same
variable (D : Formalism.BasicNotions.D7)
end Same
def ChainHypothesesBlockEstimate (Gm : BlockEstimateTheorem.GM) (Ks : ℕ) : Prop :=
  ∃ CB₀ Co Cd Cs c C₁ Cg₁ Cg₂ E₀₀ Eg₀ : ℝ, ∀ CB ≥ CB₀, ∀ D : Formalism.BasicNotions.D7, ChoiceOfModulusAndDiscriminant.admitted D CB ∧
    ∀ E₀ ≥ E₀₀, ∀ Eg ≥ Eg₀, BlockEstimateTheorem.Rest D Gm Ks CB Co Cd Cs c C₁ Cg₁ Cg₂ E₀ Eg ∧ HereditaryPositivity.Rest D Gm CB Co Cd Cs c C₁ Ks E₀ Eg
def ChainHypothesesHereditaryPositivity (Gm : HereditaryPositivity.GM) (Ks : ℕ) : Prop :=
  (∃ CB₀ Co Cd Cs c C₁ Cg₁ Cg₂ Ss C₃ E₀₀ Eg₀ : ℝ, ∀ CB ≥ CB₀, ∀ D : Formalism.BasicNotions.D7, ChoiceOfModulusAndDiscriminant.admitted D CB ∧
    RadialRuleConsequences.Rest D CB Co Cd Cs c C₁ ∧ OnePlaceEstimates.Rest D Gm CB Co Cd Cg₁ Cg₂ c C₁ Ss C₃ ∧
    ∀ E₀ ≥ E₀₀, ∀ Eg ≥ Eg₀, HereditaryPositivity.Rest D Gm CB Co Cd Cs c C₁ Ks E₀ Eg) ∧
  ∀ Ch : ℝ, ∃ Gg₀ Gq₀ : ℝ, ∀ Cg ≥ Gg₀, ∀ Cq ≥ Gq₀, ∀ D : Formalism.BasicNotions.D7, OnePlaceEstimates.adm22 D Ch Cg Cq
section Assembly
variable {CB Co Cd Cs Cg₁ Cg₂ c C₁ : ℝ}
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Assembly
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ)
variable (Gm : HereditaryPositivity.GM) (Ks : ℕ) (E₀ Eg E₁ E₂ E₃ : ℝ)
end Family
end Formalism.MainNotions


