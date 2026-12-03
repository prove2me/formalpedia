-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.kodaira_generic_of_ample_section_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T01:28:19.477744+00:00
-- url     : https://prove2.me/submissions/4481d8e1-51f3-4efa-8e1b-b1445cf546c0

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_87.hex_af.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuKodaira
import Definitions.hex_0d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KodairaGenericOfAmpleSectionCount
import Theorems.hex_a0.hex_ce.Thm_PositivityTheory_HtPt_Siua_siu_kodaira
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000
theorem _root_.solution : VeryAmpleNefPlusAmple.Statement → SectionCount.Statement → GroundTheory.Heights₂.Heights.HilbertSamuel.KodairaGeneric.Statement := by
  first
  | exact (fun hh1 => (fun hh2 => ((PositivityTheory.HtPt.Siua.siu_kodaira hh1) hh2)))
  | (intros; exact (fun hh1 => (fun hh2 => ((PositivityTheory.HtPt.Siua.siu_kodaira hh1) hh2))))
  | (apply PositivityTheory.HtPt.Siua.siu_kodaira <;> first | assumption | infer_instance)
