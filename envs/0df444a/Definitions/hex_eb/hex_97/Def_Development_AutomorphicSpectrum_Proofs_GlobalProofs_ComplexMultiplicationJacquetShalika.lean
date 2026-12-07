-- Prove2me | Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:34.770381+00:00
-- url     : https://prove2.me/theorems/eb972d0f-7274-5e22-92b5-48f249c5841d
-- title:
--   Complex Multiplication Jacquet Shalika
-- statement:
--   Definitions and structural lemmas for Complex Multiplication Jacquet Shalika, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
namespace GlobalTheory.CompanionTheory.Published
section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
end
end GlobalTheory.CompanionTheory.Published


