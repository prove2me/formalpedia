-- Prove2me | Definitions.hex_40.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelTranslateSumEqClassicalShortSeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelTranslateSumEqClassicalShortSeriesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:56:36.981623+00:00
-- url     : https://prove2.me/theorems/40834141-9e73-5871-8a9a-6bf0fa548483
-- title:
--   Theta Kernel Translate Sum Eq Classical Short Series Statement
-- statement:
--   Definitions and structural lemmas for Theta Kernel Translate Sum Eq Classical Short Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaKernelTranslateSumEqClassicalShortSeriesStatement.lean

import Mathlib
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelTranslateSumEqClassicalShortSeries
import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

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
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000


