-- Prove2me | Definitions.hex_51.hex_6f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_MixedChange
-- name    : Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_MixedChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T05:07:53.564821+00:00
-- url     : https://prove2.me/theorems/516f611f-c5aa-5eaa-b5d2-5f61366859db
-- title:
--   Mixed Change
-- statement:
--   Definitions and structural lemmas for Mixed Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/MixedChange.lean

import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Classical
variable {D : D7} {u : D.what₂.Word}
def mixF (τ₀ : D.what₂.Tau) (B B' : GL (Fin (D.R.N 0)) D.host.E) : D.what₂.Tau → Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ :=
  fun τ => if τ = τ₀ then atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 τ
    else atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 τ
end Formalism.L2.GlobalTheoryTheory.LemB


