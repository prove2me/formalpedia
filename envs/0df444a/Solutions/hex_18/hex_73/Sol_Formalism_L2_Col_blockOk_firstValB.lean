-- Prove2me | solution 1 for Formalism.L2.Col.blockOk_firstValB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:55.028151+00:00
-- url     : https://prove2.me/submissions/9bbdc4b3-ff30-47fd-a2e7-aaa375793ba4

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_70.hex_d1.Thm_Formalism_L2_Col_firstValB_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}
namespace Formalism.L2.Col
theorem _root_.solution {K Pl : Type} [Field K] [CharZero K] {m : ℕ} (muV : Fin m → Pl → Kˣ) {q : Pl → ℕ}
    (r : ℕ) {t : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hq : ∀ P, q P ≠ 0) :
    BlockOk t (List.ofFn fun j : Fin m => fun P => firstValB (muV j) q r m t P) :=
  ⟨ht, fun h => by
    have h1 := congrArg List.length h
    rw [List.length_ofFn, List.length_nil] at h1
    omega, fun ν hν P => by
    rw [List.mem_ofFn] at hν
    obtain ⟨j, rfl⟩ := hν
    exact firstValB_ne_zero (muV j) r m t (hq P)⟩
end Formalism.L2.Col
