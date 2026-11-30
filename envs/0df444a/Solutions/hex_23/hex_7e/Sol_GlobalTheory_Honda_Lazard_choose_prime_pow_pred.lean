-- Prove2me | solution 1 for GlobalTheory.Honda.Lazard.choose_prime_pow_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:29:11.807798+00:00
-- url     : https://prove2.me/submissions/6c5c8073-5ea9-41b8-ade3-6a62a7c97732

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametric
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.Lazard
namespace GlobalTheory.Honda.Lazard
theorem _root_.solution {l : ℕ} (hp : l.Prime) (i : ℕ) (hi : 0 < i) :
    ∃ m : ℕ, ¬ l ∣ m ∧ (l ^ i).choose (l ^ (i - 1)) = l * m := by
  have hle : l ^ (i - 1) ≤ l ^ i := Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)
  have h := hp.emultiplicity_choose_prime_pow_add_emultiplicity hle (pow_ne_zero _ hp.ne_zero)
  rw [emultiplicity_pow_self_of_prime hp.prime] at h
  have h1 : emultiplicity l ((l ^ i).choose (l ^ (i - 1))) = ((1 : ℕ) : ℕ∞) := by
    have : ((i : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) + ((i - 1 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [this] at h
    exact WithTop.add_right_cancel (ENat.coe_ne_top _) h
  rw [emultiplicity_eq_coe] at h1
  obtain ⟨⟨m, hm⟩, hn⟩ := h1
  refine ⟨m, ?_, by simpa using hm⟩
  rintro ⟨c, rfl⟩
  apply hn
  exact ⟨c, by rw [hm]; ring⟩
end GlobalTheory.Honda.Lazard
