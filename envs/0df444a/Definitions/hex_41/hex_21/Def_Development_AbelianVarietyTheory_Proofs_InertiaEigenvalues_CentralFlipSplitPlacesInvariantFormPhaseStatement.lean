-- Prove2me | Definitions.hex_41.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipSplitPlacesInvariantFormPhaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipSplitPlacesInvariantFormPhaseStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:15:49.875985+00:00
-- url     : https://prove2.me/theorems/41218a0e-b5d0-50c1-a637-62fe5cb3d1de
-- title:
--   Central Flip Split Places Invariant Form Phase Statement
-- statement:
--   Definitions and structural lemmas for Central Flip Split Places Invariant Form Phase Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralFlipSplitPlacesInvariantFormPhaseStatement.lean

import Mathlib
import Definitions.hex_02.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipSplitPlacesInvariantFormPhase
import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries


