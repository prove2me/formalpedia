-- Prove2me | Definitions.hex_de.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdeleRingCocompactDiscreteNumberField
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdeleRingCocompactDiscreteNumberField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:49.410786+00:00
-- url     : https://prove2.me/theorems/de82f252-3c3b-50ac-9151-db0fa80ccb3f
-- title:
--   Adele Ring Cocompact Discrete Number Field
-- statement:
--   Definitions and structural lemmas for Adele Ring Cocompact Discrete Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdeleRingCocompactDiscreteNumberField.lean

import Mathlib
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactAdelesRationalPointsFiniteEventuallyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.Adelic.FieldCocompact
end GlobalTheory.CompanionTheory.Adelic.FieldCocompact


