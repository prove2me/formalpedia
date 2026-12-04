-- Prove2me | Definitions.hex_97.hex_ea.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabRestrict
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabRestrict
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:01:16.699505+00:00
-- url     : https://prove2.me/theorems/97ead56d-2f3c-5e2d-ae2c-abba122f088f
-- title:
--   Stab Restrict
-- statement:
--   Definitions and structural lemmas for Stab Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/StabRestrict.lean

import Definitions.hex_3e.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InJSymRestrict
import Definitions.hex_d0.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfInjection
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end Formalism.L2.GlobalTheoryTheory.Br


