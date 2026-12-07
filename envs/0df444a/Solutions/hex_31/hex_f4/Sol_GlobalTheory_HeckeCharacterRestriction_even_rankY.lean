-- Prove2me | solution 1 for GlobalTheory.HeckeCharacterRestriction.even_rankY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:43.325226+00:00
-- url     : https://prove2.me/submissions/2255b52a-77ae-4ad5-9978-1352170239eb

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsAtAndSeedFacts
import Theorems.hex_8e.hex_c7.Thm_GlobalTheory_HeckeCharacterRestriction_odd_r
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
import Theorems.hex_02.hex_e7.Thm_GlobalTheory_NormSum_Pair_even_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeCharacterRestriction
variable {D : D7}
variable {T : Type} {L : LevCh D T} {μ0 : T}
namespace GlobalTheory.HeckeCharacterRestriction
theorem _root_.solution (j : ℕ) : Even (D.R.rankY j) ↔ ¬ Even j := by
  have h1 : ¬ Even D.R.r := Nat.not_even_iff_odd.2 odd_r
  have h2 : ¬ Even D.R.t := Nat.not_even_iff_odd.2 D.R.t_odd
  unfold Ranks.rankY
  rw [Nat.even_add, Nat.even_mul]
  tauto
end GlobalTheory.HeckeCharacterRestriction
