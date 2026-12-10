-- Prove2me | Definitions.hex_9d.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ThetaIntegralCompWeil
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ThetaIntegralCompWeil
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:53:26.261431+00:00
-- url     : https://prove2.me/theorems/9d29f8e8-62ac-53f0-9d84-dd0da668d182
-- title:
--   Theta Integral Comp Weil
-- statement:
--   Definitions and structural lemmas for Theta Integral Comp Weil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ThetaIntegralCompWeil.lean

import Definitions.hex_38.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaAutomorphicOfConvergence
import Definitions.hex_8c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerFunctionUnitaryLeviRadicalActionsStatement
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralTranslateSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.Sw.Glob.GCommH
variable {D : D7} {n : ℕ}
end PositivityTheory.Rg.Sw.Glob.GCommH


