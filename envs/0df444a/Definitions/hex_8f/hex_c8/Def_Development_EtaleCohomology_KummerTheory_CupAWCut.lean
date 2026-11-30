-- Prove2me | Definitions.hex_8f.hex_c8.Def_Development_EtaleCohomology_KummerTheory_CupAWCut
-- name    : Development_EtaleCohomology_KummerTheory_CupAWCut
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:33:35.706313+00:00
-- url     : https://prove2.me/theorems/8fc89efc-d9c6-566f-b83a-f9fa2ab1f980
-- title:
--   Cup AWCut
-- statement:
--   Definitions and structural lemmas for Cup AWCut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCut.lean

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_c4.hex_ac.Def_Development_EtaleCohomology_TateTwists_CupflipWdPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R] {E : Spc} {I J K : Cx R} {n m k : ℤ} {U : Scheme.{0}}
def ev0 (α : Cochain ((chains R).obj E) I n) (s : ℤ) (U : Scheme.{0}) (p : ℕ) (x : Sx E p U) : Sec (I.X s) U :=
  if h : -(p : ℤ) + n = s then ev α p s h U x else 0
def pr (μ : Pair I J K) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m) (w : ℤ) (U : Scheme.{0})
    (p q : ℕ) (y : Sx E p U) (z : Sx E q U) : Sec (K.X w) U :=
  if h : (-(p : ℤ) + n) + (-(q : ℤ) + m) = w then μ.mul U _ _ w h (ev α p _ rfl U y) (ev β q _ rfl U z) else 0
variable (μ : Pair I J K) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m)
end LateralTheory.KummerTheory.AW
end


