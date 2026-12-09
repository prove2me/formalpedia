-- Prove2me | Definitions.hex_99.hex_fd.Def_Formalism_LocalToGlobal_Columns_QthPrincInv
-- name    : Formalism_LocalToGlobal_Columns_QthPrincInv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T18:45:11.56635+00:00
-- url     : https://prove2.me/theorems/99fdd467-2943-5214-834b-9c9e83ac11ae
-- title:
--   Qth Princ Inv
-- statement:
--   Definitions and structural lemmas for Qth Princ Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthPrincInv.lean

import Definitions.hex_39.hex_19.Def_Formalism_LocalToGlobal_Columns_QthCloseScl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Ext
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) {n c : ℕ}
end Ext
end Formalism.L2.Col


