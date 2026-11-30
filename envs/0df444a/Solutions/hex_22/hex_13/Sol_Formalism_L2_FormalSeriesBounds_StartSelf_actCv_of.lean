-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.StartSelf.actCv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:38:59.722494+00:00
-- url     : https://prove2.me/submissions/2dc063b9-8560-4fc8-a372-ec26ac8cdbca

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Theorems.hex_9f.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_le_pow_succ
import Theorems.hex_89.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_dvd_of_ge
import Theorems.hex_a0.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_lSmall_holds
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_pow_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.StartSelf
theorem _root_.solution (Y : FBChart C V O dd) (em : ZMod d → (O →+* C)) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hεI : ∀ a, V.Ge 0 (em a ε)) (hεx : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (M : ℕ → O) (hM : ∀ (N : ℕ) a, V.Ge ((N + 1 : ℕ) : ℝ) (em a (M (N + 1) - M N))) :
    ActCv Y (fun N => M N * ε ^ V.l ^ N) := by
  have hl2 := V.l_prime.two_le
  have hd : ∀ n, ((V.l : O) ^ (n + 1)) ∣ M (n + 1) * ε ^ V.l ^ (n + 1) - M n * ε ^ V.l ^ n := by
    intro n
    obtain ⟨z, hz⟩ := dvd_of_ge em ε hεI hεx (n + 1) (M (n + 1) - M n) (hM n)
    have hsplit : ε ^ V.l ^ (n + 1) = ε ^ (V.l ^ (n + 1) - (n + 1)) * ε ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (le_pow_succ hl2 n)]
    have e1 : M (n + 1) * ε ^ V.l ^ (n + 1) - M n * ε ^ V.l ^ n =
        ε ^ (V.l ^ (n + 1) - (n + 1)) * (ε ^ (n + 1) * (M (n + 1) - M n)) +
          M n * (ε ^ V.l ^ (n + 1) - ε ^ V.l ^ n) := by
      rw [hsplit]; ring
    rw [e1, hz]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (pow_cong hl2 hε n) _)
  intro N i μ
  obtain ⟨n0, h⟩ := RowTiePLSmall.lSmall_holds C V O dd Y (fun n => M (n + 1) * ε ^ V.l ^ (n + 1))
    (fun n => M n * ε ^ V.l ^ n) hd N i μ
  exact ⟨n0, h⟩
end Formalism.L2.FormalSeriesBounds.StartSelf
