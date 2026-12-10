-- Prove2me | Definitions.hex_d1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeQuotientIntegralFramedPointCompleteField
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeQuotientIntegralFramedPointCompleteField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T06:50:09.592744+00:00
-- url     : https://prove2.me/theorems/d12425c4-6354-5e42-8111-b7b5fa477f7a
-- title:
--   Hecke Quotient Integral Framed Point Complete Field
-- statement:
--   Definitions and structural lemmas for Hecke Quotient Integral Framed Point Complete Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeQuotientIntegralFramedPointCompleteField.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCpStatement
import Definitions.hex_98.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLaws
import Definitions.hex_b6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCDVRFractionFieldReadingInCpFiniteExtensionStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeQuotientFrameChangeOfTriangularFrameChangeStatement
import Definitions.hex_dc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitHeckePrimeOffLevelOfHeckeIndexPlaceStatement
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePointIntegralUpToUnitsAnyAlgClosedFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.HeckeStableAt
end GlobalTheory.HeckeStableAt


