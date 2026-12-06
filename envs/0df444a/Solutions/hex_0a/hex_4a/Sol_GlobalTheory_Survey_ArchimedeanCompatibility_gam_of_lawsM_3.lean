-- Prove2me | solution 3 for GlobalTheory.Survey.ArchimedeanCompatibility.gam_of_lawsM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:22:46.12195+00:00
-- url     : https://prove2.me/submissions/ba1fb4a4-6305-4093-901b-16211a9ff88d

import Mathlib
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing
import Theorems.hex_99.hex_f2.Thm_GlobalTheory_Survey_ArchimedeanCompatibility_gam_iff
import Theorems.hex_7d.hex_11.Thm_GlobalTheory_RunIn_gamAt_of_lawsM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ArchimedeanCompatibility
open GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma GlobalTheory.PrincCore
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution {D : D7} (hglue : ∀ V : HSp D, ArchGlue V) (T : Core D) (h : LawsM T) : Gam T := by
  first
  | exact (((GlobalTheory.Survey.ArchimedeanCompatibility.gam_iff T)).mpr (GlobalTheory.RunIn.gamAt_of_lawsM _ T h))
  | (intros; exact (((GlobalTheory.Survey.ArchimedeanCompatibility.gam_iff T)).mpr (GlobalTheory.RunIn.gamAt_of_lawsM _ T h)))
  | (apply GlobalTheory.RunIn.gamAt_of_lawsM <;> first | assumption | infer_instance)
