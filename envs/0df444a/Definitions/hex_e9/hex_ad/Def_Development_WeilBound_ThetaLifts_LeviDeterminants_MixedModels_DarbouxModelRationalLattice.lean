-- Prove2me | Definitions.hex_e9.hex_ad.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_DarbouxModelRationalLattice
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_DarbouxModelRationalLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:56.11472+00:00
-- url     : https://prove2.me/theorems/e9ad59e7-b611-5ad4-abf4-d43e2ea1a249
-- title:
--   Darboux Model Rational Lattice
-- statement:
--   Definitions and structural lemmas for Darboux Model Rational Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/DarbouxModelRationalLattice.lean

import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Definitions.hex_d6.hex_f1.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_DarbouxModelRationalLatticeOf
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


