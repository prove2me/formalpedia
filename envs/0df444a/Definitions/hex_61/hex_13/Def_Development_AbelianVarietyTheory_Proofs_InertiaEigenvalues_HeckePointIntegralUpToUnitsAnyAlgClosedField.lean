-- Prove2me | Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePointIntegralUpToUnitsAnyAlgClosedField
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePointIntegralUpToUnitsAnyAlgClosedField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:57:25.209477+00:00
-- url     : https://prove2.me/theorems/61136b89-3c01-502e-8309-981856133261
-- title:
--   Hecke Point Integral Up To Units Any Alg Closed Field
-- statement:
--   Definitions and structural lemmas for Hecke Point Integral Up To Units Any Alg Closed Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckePointIntegralUpToUnitsAnyAlgClosedField.lean

import Mathlib
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeFrameIntAnyField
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
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt GlobalTheory.FlagTan GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39
namespace GlobalTheory.HkAnyFieldOf
end GlobalTheory.HkAnyFieldOf


