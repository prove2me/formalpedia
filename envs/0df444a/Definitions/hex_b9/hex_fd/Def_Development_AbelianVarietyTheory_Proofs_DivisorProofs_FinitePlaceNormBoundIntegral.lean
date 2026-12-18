-- Prove2me | Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceNormBoundIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceNormBoundIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:37:45.32527+00:00
-- url     : https://prove2.me/theorems/b9fd5e8b-df9c-556d-99c1-2b8c5c5e2c75
-- title:
--   Finite Place Norm Bound Integral
-- statement:
--   Definitions and structural lemmas for Finite Place Norm Bound Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePlaceNormBoundIntegral.lean

import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_02.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtensionStatement
import Definitions.hex_48.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugateStatement
import Definitions.hex_ca.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstEqFalseOfMemSupport
import Definitions.hex_6f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtSpMapEqDrViaStatement
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CovHt.Link
end GlobalTheory.CovHt.Link


