-- Prove2me | Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementLocalComponentsLevelNumberStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementLocalComponentsLevelNumberStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:43:14.816564+00:00
-- url     : https://prove2.me/theorems/f7fb3bb1-ae8c-52ca-bab8-00669301dbdb
-- title:
--   Exists Field Element Local Components Level Number Statement
-- statement:
--   Definitions and structural lemmas for Exists Field Element Local Components Level Number Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldElementLocalComponentsLevelNumberStatement.lean

import Mathlib
import Definitions.hex_89.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementLocalComponentsLevelNumber
import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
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


