-- Prove2me | Definitions.hex_77.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstFin
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_ThConstFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:02.552154+00:00
-- url     : https://prove2.me/theorems/77db87af-20f4-5154-9768-952a3ca6e4fd
-- title:
--   Th Const Fin
-- statement:
--   Definitions and structural lemmas for Th Const Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstFin.lean

import Definitions.hex_8a.hex_11.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConst
import Definitions.hex_ae.hex_7f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstSplit
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end GlobalTheory.ThK.Dbl
end


