-- Prove2me | Definitions.hex_f9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroClosureEtaleAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroClosureEtaleAt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:12:04.614129+00:00
-- url     : https://prove2.me/theorems/f90af676-cf3f-53b1-b9fa-d38b78caf73c
-- title:
--   Exists Ne Zero Closure Etale At
-- statement:
--   Definitions and structural lemmas for Exists Ne Zero Closure Etale At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroClosureEtaleAt.lean

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorExistsPointFiniteSeparable
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_8f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIntegralClosureOverGenericFibreOfEtaleStatement
import Definitions.hex_06.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosurePrimeRegularHeight
import Definitions.hex_2b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayOfIsEtaleAtOffSubmonoidStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfEtaleAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KeyOriginEnlarge
end GlobalTheory.KeyOriginEnlarge


