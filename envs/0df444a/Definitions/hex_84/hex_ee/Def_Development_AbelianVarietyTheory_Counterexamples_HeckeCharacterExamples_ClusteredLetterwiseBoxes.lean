-- Prove2me | Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:36:27.589072+00:00
-- url     : https://prove2.me/theorems/84ee5717-b782-523b-94ff-8f9cf76cb689
-- title:
--   Clustered Letterwise Boxes
-- statement:
--   Definitions and structural lemmas for Clustered Letterwise Boxes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/ClusteredLetterwiseBoxes.lean

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec
def reBox {n : ℕ} (Wd : NWord n) (Mi hi : ZMod n → ℕ) : NWord n := { Wd with Mi := Mi, hi := hi }
section
variable {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
  (Cx : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hG : Good (D.nbr i w hw).Kw 1 Cx.LL) (Wd : NWord (RecS.nLet i w hw))
end
def boxM {n : ℕ} (Wd : NWord n) (a : ZMod n) : ℕ := if Wd.up a then Wd.η else max Wd.η (Wd.sz a + Wd.S)
def boxH {n : ℕ} (Wd : NWord n) (a : ZMod n) : ℕ := if Wd.up a then max Wd.η (Wd.sz a + Wd.S) else Wd.η
def JointBWith {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (C₂ : ℝ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ i, InertUnr D (D.nd.l i) → Rec.IsRowB L (D.nd.l i) → ∀ r ρ π, RecS.PtIn i r ρ π → ∀ w hw,
    (D.nbr i w hw).Kw.1 ≤ MaximalUnramifiedExtension (D.nd.l i) ∧
    ∀ (Cx : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hG : Good (D.nbr i w hw).Kw 1 Cx.LL), ∃ Wd : NWord (RecS.nLet i w hw),
      (RecS.WordBase L HW i r ρ π w hw Cx hG Wd ∧ RecS.ThickLetterWordLatticeSurjectionHypotheses HW i r ρ π w hw Cx hG Wd ∧ 11 ≤ D.nd.l i ∧
      jA L (D.nd.l i) + 1 ≤ RecS.nLet i w hw ∧
      C₂ * ((jA L (D.nd.l i) : ℝ) + 1) * (((Wd.w + Wd.S + Wd.η : ℕ) : ℝ) + 1) ≤ (Wd.b : ℝ) ∧
      TruncatedSeriesCountingBounds.Clusters (jA L (D.nd.l i)) (TruncatedSeriesCountingBounds.Thick Wd.b Wd.η Wd.sz)) ∧ ∀ a, P (Wd.Mi a) (Wd.hi a)
def toDat {n : ℕ} (Wd : NWord n) : WordDat n :=
  ⟨Wd.b, Wd.w, Wd.S, Wd.η, Wd.m, Wd.up, Wd.sz, Wd.Mi, Wd.hi⟩
section
variable {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end
end GlobalTheory.Survey.ClusteredLetterwiseBoxes


