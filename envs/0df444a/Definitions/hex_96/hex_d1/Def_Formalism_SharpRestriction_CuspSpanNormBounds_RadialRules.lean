-- Prove2me | Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:28:28.17895+00:00
-- url     : https://prove2.me/theorems/96d1bc1c-c1bc-45f7-a834-6ef8948899b5
-- title:
--   Radial Rules
-- statement:
--   Definitions and structural lemmas for Radial Rules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialRules.lean

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.RadialRules
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
export Formalism.MainNotions.S.UnitaryLevelOperators (lenI AEq mid3 wnormSq)
def adm1 (_D : Formalism.BasicNotions.D7) (CB : ℝ) : Prop := LemmaBCont CB
def adm2 (_D : Formalism.BasicNotions.D7) (CB : ℝ) : Prop := LemmaBAdj CB
def adm3 (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stQ_cap
def ArchimedeanSignatureMatching (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stQ_anti
def adm5 (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stQ_branch
def adm6 (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stQ_wigner
def adm10 (_D : Formalism.BasicNotions.D7) (CB : ℝ) : Prop := LemmaBRad CB
def RulesGauge (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stA_gauge
def ResidueBoundAlt (_D : Formalism.BasicNotions.D7) (C : ℝ) : Prop := S.UnitaryLevelOperators.stA_herm C
def RulesCapelli (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stA_capelli
def RadialRulesCombined (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.cuspSpanTopCondition
def RulesSigns (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stA_signs
def adm7 (D : Formalism.BasicNotions.D7) (C : ℝ) : Prop :=
  RulesGauge D ∧ ResidueBoundAlt D C ∧ RulesCapelli D ∧ RadialRulesCombined D ∧ RulesSigns D
def RulesRTT (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stB_rtt
def RulesDeterminant (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stB_det
def adm8 (D : Formalism.BasicNotions.D7) : Prop := RulesRTT D ∧ RulesDeterminant D
def RulesWordModule (_D : Formalism.BasicNotions.D7) (C : ℝ) : Prop := S.UnitaryLevelOperators.stC_module C
def RulesFormHermitian (_D : Formalism.BasicNotions.D7) (C : ℝ) : Prop := S.UnitaryLevelOperators.stC_rrherm C
def RulesTelescoping (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stC_tele
def RadialRuleLeadingEntry (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.stC_entry
def RulesDuality (_D : Formalism.BasicNotions.D7) (C : ℝ) : Prop := S.UnitaryLevelOperators.stC_dual C
def RulesPlaneWave (_D : Formalism.BasicNotions.D7) : Prop := S.UnitaryLevelOperators.cuspSpanWaveCondition
def adm9 (D : Formalism.BasicNotions.D7) (C : ℝ) : Prop :=
  RulesWordModule D C ∧ RulesFormHermitian D C ∧ RulesTelescoping D ∧ RadialRuleLeadingEntry D ∧ RulesDuality D C ∧ RulesPlaneWave D
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
section Parts
variable {B : Base E} {r : ℕ} (C : Ctx B r) (Γ : GCtx E r)
def LevelRDecomposition (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop :=
  S.UnitaryLevelOperators.stLevR C h SS
def GroupLevelInvariants (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop :=
  S.UnitaryLevelOperators.stLev0 C Γ h SS
def LevelOperatorRules (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop :=
  S.UnitaryLevelOperators.stRules C h SS
def ProductRuleLevelR (Cv : ℝ) (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) :
    Prop := S.UnitaryLevelOperators.stProd C Cv h SS
def FrameFactorisationLevelR (okF : ℕ → Prop) (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) :
    Prop := S.UnitaryLevelOperators.stFrameR C okF h SS
def FrameComponentsGroup (Cr : Ctx B 0) (C0 : Ctx B r) (lift : Op 1 E → Op (r + 1) E)
    (pull : ((Fin 1 → ℂ) → E →L[ℂ] E) → (Fin (r + 1) → ℂ) → E →L[ℂ] E)
    (h : (Fin 1 → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin 1 → ℂ) → E →L[ℂ] E) : Prop :=
  S.UnitaryLevelOperators.stFrameG Cr C0 lift pull h SS
def AuxBlock3 (C1 C2 : ℝ) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop := S.UnitaryLevelOperators.stRes C C1 C2 SS
end Parts
def OmegaPolynomialVanishes (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) : Prop := S.UnitaryLevelOperators.stOm k r z z'
def aux₃ (_D : Formalism.BasicNotions.D7) (C Cv C1 C2 : ℝ) : Prop := S.UnitaryLevelOperators.stLevel C Cv C1 C2
def admitted (D : Formalism.BasicNotions.D7) (CB Ca : ℝ) : Prop :=
  adm1 D CB ∧ adm2 D CB ∧ adm3 D ∧ ArchimedeanSignatureMatching D ∧ adm5 D ∧ adm6 D ∧ adm7 D Ca ∧ adm8 D ∧ adm9 D Ca ∧ adm10 D CB
def Stmt (D : Formalism.BasicNotions.D7) (CB Ca C Cv C1 C2 : ℝ) : Prop := admitted D CB Ca → aux₃ D C Cv C1 C2
def UniformExportStatement : Prop :=
  ∀ CB Ca : ℝ, ∃ C₀ Cv : ℝ, ∀ C1 : ℝ, ∃ C2 : ℝ, ∀ C ≥ C₀, ∀ D : Formalism.BasicNotions.D7, Stmt D CB Ca C Cv C1 C2
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def admF1 (CB : ℝ) : Prop := ∀ x (i : Fm.Ix x), adm1 (Fm.D x i) CB
def admF2 (CB : ℝ) : Prop := ∀ x (i : Fm.Ix x), adm2 (Fm.D x i) CB
def admF3 : Prop := ∀ x (i : Fm.Ix x), adm3 (Fm.D x i)
def admF4 : Prop := ∀ x (i : Fm.Ix x), ArchimedeanSignatureMatching (Fm.D x i)
def admF5 : Prop := ∀ x (i : Fm.Ix x), adm5 (Fm.D x i)
def admF6 : Prop := ∀ x (i : Fm.Ix x), adm6 (Fm.D x i)
def admF7 (Ca : ℝ) : Prop := ∀ x (i : Fm.Ix x), adm7 (Fm.D x i) Ca
def admF8 : Prop := ∀ x (i : Fm.Ix x), adm8 (Fm.D x i)
def admF9 (Ca : ℝ) : Prop := ∀ x (i : Fm.Ix x), adm9 (Fm.D x i) Ca
def FamilyRowsCountHypothesis (CB : ℝ) : Prop := ∀ x (i : Fm.Ix x), adm10 (Fm.D x i) CB
def AdmF (CB Ca : ℝ) : Prop :=
  admF1 Fm CB ∧ admF2 Fm CB ∧ admF3 Fm ∧ admF4 Fm ∧ admF5 Fm ∧ admF6 Fm ∧ admF7 Fm Ca ∧ admF8 Fm ∧ admF9 Fm Ca ∧
    FamilyRowsCountHypothesis Fm CB
def FamilyTargetsAtConstants (C Cv C1 C2 : ℝ) : Prop := ∀ x (i : Fm.Ix x), aux₃ (Fm.D x i) C Cv C1 C2
def OrbitValuationBound (C C1 : ℝ) : Prop := ∃ Cv C2 : ℝ, FamilyTargetsAtConstants Fm C Cv C1 C2
def FamilyStatementAtConstants (CB Ca C Cv C1 C2 : ℝ) : Prop := AdmF Fm CB Ca → FamilyTargetsAtConstants Fm C Cv C1 C2
def KudlaFamilyStatement (CB Ca C C1 : ℝ) : Prop := AdmF Fm CB Ca → OrbitValuationBound Fm C C1
end Family
end Formalism.MainNotions.RadialRules


