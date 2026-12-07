-- Prove2me | solution 3 for GlobalTheory.Survey.ArchimedeanCompatibility.gam_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:30.345923+00:00
-- url     : https://prove2.me/submissions/8eebfbfa-4b46-431e-bfb7-7d0a82237fc8

import Mathlib
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_Survey_ArchimedeanCompatibility_gam_of_lawsM
import Theorems.hex_4c.hex_1c.Thm_GlobalTheory_Survey_ArchimedeanCompatibility_archGlue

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
namespace GlobalTheory.Survey.ArchimedeanCompatibility
theorem _root_.solution {D : D7} (T : Core D) (h : LawsM T) : Gam T := gam_of_lawsM archGlue T h
end GlobalTheory.Survey.ArchimedeanCompatibility
