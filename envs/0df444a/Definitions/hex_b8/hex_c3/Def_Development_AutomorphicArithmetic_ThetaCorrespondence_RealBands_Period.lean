-- Prove2me | Definitions.hex_b8.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Period
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Period
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:54:05.725016+00:00
-- url     : https://prove2.me/theorems/b8c3ef53-1e4c-5c9b-8b90-7a6aeae75d00
-- title:
--   Period
-- statement:
--   Definitions and structural lemmas for Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Period.lean

import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCuspFormPeriodNeZero
import Definitions.hex_67.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodNonvanishingOfArchimedeanInputs
import Definitions.hex_16.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ExistsMultTEqPoin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace UpperTheory.Lit.Cusp
end UpperTheory.Lit.Cusp
end


