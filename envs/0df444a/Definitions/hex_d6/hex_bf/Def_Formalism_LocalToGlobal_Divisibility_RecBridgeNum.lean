-- Prove2me | Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
-- name    : Formalism_LocalToGlobal_Divisibility_RecBridgeNum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:07:00.789094+00:00
-- url     : https://prove2.me/theorems/d6bf7276-3027-507e-8539-5665263aef09
-- title:
--   Rec Bridge Num
-- statement:
--   Definitions and structural lemmas for Rec Bridge Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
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
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.MainNotions.G
structure NumRecTieH (Nd : NumDatum) {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (δ : Code Nd) (Tl : ℕ) (Del h0 : ℕ) : Prop where

  datum : Nd = ofRecord D L Del h0

  word : HEq δ (letterOf D L Del h0 u)

  prime : Tl = (D.mem u).A.T

  del : D.s.Del = (Del : ℚ)

  eta : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)
end Formalism.L2.DIV
namespace Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
end Formalism.L2.DIV.NumTieH
namespace Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
end Formalism.L2.DIV.NumTieH
namespace Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
end Formalism.L2.DIV.NumTieH
namespace Formalism.L2.DIV
open Formalism.BasicNotions
end Formalism.L2.DIV


