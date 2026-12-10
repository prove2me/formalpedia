-- Prove2me | Definitions.hex_02.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FibreIntegralEqZero
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FibreIntegralEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T05:02:00.602572+00:00
-- url     : https://prove2.me/theorems/02e7de9d-359e-5486-85d7-73c6e9dc3c1d
-- title:
--   Fibre Integral Eq Zero
-- statement:
--   Definitions and structural lemmas for Fibre Integral Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/FibreIntegralEqZero.lean

import Definitions.hex_2e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClosedParabolicSubgroups
import Definitions.hex_c6.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IntegralCoefEqZero
import Definitions.hex_c5.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsCompactBall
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
open GlobalTheory.FibreAtTau
end UpperTheory.Lit.Cusp


