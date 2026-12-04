-- Prove2me | Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:17:08.945521+00:00
-- url     : https://prove2.me/theorems/091362d7-fa3c-5f0f-9a20-34f69f19a4c5
-- title:
--   Til Eq Level
-- statement:
--   Definitions and structural lemmas for Til Eq Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/TilEqLevel.lean

import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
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
variable {D : D7}
section IsExtAlg
variable {z0 : Fin (D.R.N D.R.m) → D.host.E} {R : Type} [CommRing R] {φ : D.host.E →+* R}
end IsExtAlg
variable {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end Formalism.L2.GlobalTheoryTheory.Br


