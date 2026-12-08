-- Prove2me | Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
-- name    : Formalism_LocalToGlobal_Columns_TiedUpDnB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T17:18:32.532525+00:00
-- url     : https://prove2.me/theorems/04d23968-ed5d-56ac-ad9e-8fd58c25d456
-- title:
--   Tied Up Dn B
-- statement:
--   Definitions and structural lemmas for Tied Up Dn B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnB.lean

import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
open Formalism.L2.DIV (Pl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
end Formalism.L2.Col


