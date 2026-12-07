-- Prove2me | Definitions.hex_dc.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoLeaves
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoLeaves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:51:10.024318+00:00
-- url     : https://prove2.me/theorems/dc41cb70-9c73-5b8d-be0c-ba49db1c8f24
-- title:
--   Geo Leaves
-- statement:
--   Definitions and structural lemmas for Geo Leaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/GeoLeaves.lean

import Definitions.hex_47.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagLine
import Definitions.hex_02.hex_29.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoCore
import Definitions.hex_7c.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoAdm
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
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
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.ThKF0
open Geo
end PositivityTheory.ThKF0


