-- Prove2me | solution 1 for P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:04.484687+00:00
-- url     : https://prove2.me/submissions/04a98c0d-97a1-4453-abbf-e2da7d7f14b5

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_20.hex_07.Thm_GlobalTheory_LeviCut_GridProof_keeps_mul
import Theorems.hex_23.hex_ec.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {P : W → Prop} (h : ℕ → Module.End ℚ W) (k : ℕ) (hpair : Keeps P (h k * h (k + 1))) :
    ∀ n s, s ≤ k → k + 1 < s + n → (∀ m, s ≤ m → m < s + n → m ≠ k → m ≠ k + 1 → Keeps P (h m)) →
      Keeps P ((List.range' s n).map h).prod := by
  intro n
  induction n with
  | zero => intro s hs hn; omega
  | succ n ih =>
    intro s hs hn hm
    rw [List.range'_succ, List.map_cons, List.prod_cons]
    by_cases hsk : s = k
    · subst hsk
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [List.range'_succ, List.map_cons, List.prod_cons, ← mul_assoc]
      exact keeps_mul hpair (keeps_range' h _ _ fun m h1 h2 => hm m (by omega) (by omega) (by omega) (by omega))
    · exact keeps_mul (hm s le_rfl (by omega) hsk (by omega))
        (ih (s + 1) (by omega) (by omega) fun m h1 h2 h3 h4 => hm m (by omega) (by omega) h3 h4)
end GlobalTheory.LeviCut.GridProof
