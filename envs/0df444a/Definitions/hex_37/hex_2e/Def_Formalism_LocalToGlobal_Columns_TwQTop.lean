-- Prove2me | Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_Columns_TwQTop
-- name    : Formalism_LocalToGlobal_Columns_TwQTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T10:19:50.699862+00:00
-- url     : https://prove2.me/theorems/372e2474-31d8-5397-9a8d-942df4b1ef18
-- title:
--   Tw QTop
-- statement:
--   Definitions and structural lemmas for Tw QTop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQTop.lean

import Definitions.hex_5d.hex_ac.Def_Formalism_LocalToGlobal_Columns_TwQRec
import Theorems.hex_67.hex_e0.Thm_Formalism_L2_Col_decoPtSurjF_of
import Theorems.hex_34.hex_4a.Thm_Formalism_L2_Col_qdf_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl)
section QTop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
  {H : Subgroup (GLG E n SG)}
def recClsFOf (hS : DecoPtSurj hc n ST SG) (hQ : QOff (F := F) ST SG Q) (q : QLoc hc n Q Θ) (hF : FrLat ST SG q)
    (hE : FrExists (n := n) ST SG Q) (s : DecoFCl (K := K) n ST SG Q H Θ → DecoF E n ST SG Q)
    (hs : ∀ c, (Quotient.mk'' (s c) : DecoFCl (K := K) n ST SG Q H Θ) = c) : RecClsF hc n ST SG Q H q s :=
  recClsF q (decoPtSurjF_of hS hQ q hF (qdf_lift q)) hF hE s hs
end QTop
end Formalism.L2.Col


