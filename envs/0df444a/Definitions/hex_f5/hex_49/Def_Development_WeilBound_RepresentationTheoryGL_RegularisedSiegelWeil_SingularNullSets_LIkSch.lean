-- Prove2me | Definitions.hex_f5.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIkSch
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIkSch
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T02:40:23.397519+00:00
-- url     : https://prove2.me/theorems/f5499a0c-91dd-5eab-a0a0-0d6ed48ff0f7
-- title:
--   LIk Sch
-- statement:
--   Definitions and structural lemmas for LIk Sch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LIkSch.lean

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageSchwartzProjectionMemAdelicSchwartStatement
import Definitions.hex_84.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartzStatement
import Definitions.hex_9b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodMajorantLevelConjUnitaryAdelicMaximalCompactStatement
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilizeStatement
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
namespace PositivityTheory.Rg.Rsw.L.LIkSch
end PositivityTheory.Rg.Rsw.L.LIkSch
namespace PositivityTheory.Rg.Rsw.L
end PositivityTheory.Rg.Rsw.L


