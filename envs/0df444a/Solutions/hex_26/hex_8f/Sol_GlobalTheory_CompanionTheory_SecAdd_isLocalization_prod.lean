-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecAdd.isLocalization_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:59.771137+00:00
-- url     : https://prove2.me/submissions/1535e4e8-01ae-41d0-8377-1c5e34a1e3b5

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_5c.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthogonalIdempotentSum
import Theorems.hex_3c.hex_9a.Thm_GlobalTheory_CompanionTheory_SecAdd_away_self_eq_one
import Theorems.hex_d5.hex_e1.Thm_GlobalTheory_CompanionTheory_SecAdd_away_orth_eq_zero
import Theorems.hex_80.hex_c4.Thm_GlobalTheory_CompanionTheory_SecAdd_away_surj
import Theorems.hex_39.hex_24.Thm_GlobalTheory_CompanionTheory_SecAdd_away_ker
import Theorems.hex_6d.hex_03.Thm_GlobalTheory_CompanionTheory_SecAdd_isIdempotentElem_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecAdd
variable {S : Type} [CommRing S]
namespace GlobalTheory.CompanionTheory.SecAdd
theorem _root_.solution {e e' : S} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e * e' = 0) :
    IsLocalization.Away (e + e') (Localization.Away e × Localization.Away e') := by
  have h' : e' * e = 0 := by rw [mul_comm, h]
  have key : ∀ z : S, algebraMap S (Localization.Away e × Localization.Away e') z = 0 ↔
      (e + e') * z = 0 := by
    intro z
    constructor
    · intro hz
      have h1 : algebraMap S (Localization.Away e) z = 0 := congrArg Prod.fst hz
      have h2 : algebraMap S (Localization.Away e') z = 0 := congrArg Prod.snd hz
      rw [add_mul, away_ker he h1, away_ker he' h2, add_zero]
    · intro hz
      have h1 : e * z = 0 := by
        have := congrArg (e * ·) hz
        simp only [mul_zero] at this
        rw [← this, ← mul_assoc, mul_add, he.eq, h, add_zero]
      have h2 : e' * z = 0 := by
        have := congrArg (e' * ·) hz
        simp only [mul_zero] at this
        rw [← this, ← mul_assoc, mul_add, he'.eq, h', zero_add]
      exact Prod.ext (away_orth_eq_zero he h1) (away_orth_eq_zero he' h2)
  refine IsLocalization.away_of_isIdempotentElem_of_mul (isIdempotentElem_add he he' h) ?_ ?_
  · intro x y
    rw [← sub_eq_zero, ← map_sub, key, mul_sub, sub_eq_zero]
  · rintro ⟨b, c⟩
    obtain ⟨x, rfl⟩ := away_surj he b
    obtain ⟨y, rfl⟩ := away_surj he' c
    refine ⟨e * x + e' * y, Prod.ext ?_ ?_⟩
    · change algebraMap S (Localization.Away e) (e * x + e' * y) = _
      have : algebraMap S (Localization.Away e) e' = 0 := away_orth_eq_zero he h
      rw [map_add, map_mul, map_mul, away_self_eq_one he, this, one_mul, zero_mul, add_zero]
    · change algebraMap S (Localization.Away e') (e * x + e' * y) = _
      have : algebraMap S (Localization.Away e') e = 0 := away_orth_eq_zero he' h'
      rw [map_add, map_mul, map_mul, away_self_eq_one he', this, one_mul, zero_mul, zero_add]
end GlobalTheory.CompanionTheory.SecAdd
