-- Prove2me | Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:17:54.134648+00:00
-- url     : https://prove2.me/theorems/354e004c-bea7-50d4-806d-3a81115d0787
-- title:
--   Artin Map Split Place Uniformiser Eq Frobenius Inv Statement
-- statement:
--   Definitions and structural lemmas for Artin Map Split Place Uniformiser Eq Frobenius Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement.lean

import Mathlib
import Definitions.hex_96.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInv
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie


