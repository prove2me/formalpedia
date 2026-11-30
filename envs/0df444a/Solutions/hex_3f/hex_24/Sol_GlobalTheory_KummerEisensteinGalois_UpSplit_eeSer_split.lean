-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.eeSer_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:34.459528+00:00
-- url     : https://prove2.me/submissions/a156403e-80dd-4807-aca6-87d7ae7b8612

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Theorems.hex_3f.hex_29.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eePos_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UpSplit
theorem _root_.solution (N p m : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (t : ℤ) (ζ : K) :
    eeSer N p m ψ t ζ = (fun n => if n = 0 then 0 else eePos N p m ψ t ζ false n) +
      vp p (eeSer N p m ψ t ζ) := by
  funext n
  simp only [Pi.add_apply]
  by_cases hn : n = 0
  · subst hn; simp [eeSer, vp]
  · simp only [eeSer, hn, if_false, vp]
    rw [eePos_split N p m ψ t ζ n hn]
    congr 1
    split_ifs with h1 h2
    · exact absurd h2 (by
        obtain ⟨j, rfl⟩ := h1
        have : j ≠ 0 := by rintro rfl; simp at hn
        simpa [Nat.mul_div_cancel_left _ hp.out.pos] using this)
    · rfl
    · rfl
end GlobalTheory.KummerEisensteinGalois.UpSplit
