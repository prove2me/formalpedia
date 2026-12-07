-- Prove2me | Definitions.hex_d6.hex_f1.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_DarbouxModelRationalLatticeOf
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_DarbouxModelRationalLatticeOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:29:31.367485+00:00
-- url     : https://prove2.me/theorems/d6f137da-c301-5016-ab3a-8bd35f0850b8
-- title:
--   Darboux Model Rational Lattice Of
-- statement:
--   Definitions and structural lemmas for Darboux Model Rational Lattice Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/DarbouxModelRationalLatticeOf.lean

import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_75.hex_fc.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_CompFinLiftE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


