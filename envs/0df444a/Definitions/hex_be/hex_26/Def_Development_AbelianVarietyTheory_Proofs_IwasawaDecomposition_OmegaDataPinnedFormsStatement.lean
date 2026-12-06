-- Prove2me | Definitions.hex_be.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataPinnedFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataPinnedFormsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:03:05.144075+00:00
-- url     : https://prove2.me/theorems/be260283-14f2-53d8-b833-6c5e2d93fdb7
-- title:
--   Omega Data Pinned Forms Statement
-- statement:
--   Definitions and structural lemmas for Omega Data Pinned Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDataPinnedFormsStatement.lean

import Mathlib
import Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataPinnedForms
import Definitions.hex_cd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar


