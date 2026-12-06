-- Prove2me | solution 1 for ssc_d1_grid_valuation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.537553+00:00
-- url     : https://prove2.me/submissions/a9181c2b-b862-4ee2-9791-f858a139dad0

import Definitions.hex_44.hex_b0.Def_SscDyadic
private theorem levelBound {a : ℕ} (z : Ssc.D1.Grid a) (hz : z ≠ 0) :
    Ssc.D1.gridLevel z ≤ a := by
  have h := (ZMod.val_eq_zero z).not.mpr hz
  by_contra! high
  have div := (padicValNat_dvd_iff_le (p:=2) h).mpr (show a+1 ≤ _ from high)
  exact (not_le_of_gt z.val_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) div)

theorem solution {a : ℕ} (z : Ssc.D1.Grid a) (hz : z ≠ 0) (x : ℤ)
    (lift : (x : Ssc.D1.Grid a) = z) :
    padicValInt 2 x = Ssc.D1.gridLevel z ∧ Ssc.D1.gridLevel z ≤ a := by
  have hval := (ZMod.val_eq_zero z).not.mpr hz
  have xnz : x ≠ 0 := fun e => hz (by simpa [e] using lift.symm)
  have cong : x ≡ (z.val:ℤ) [ZMOD ((2^(a+1):ℕ):ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa using lift
  have test (j : ℕ) (hj : j ≤ a+1) : j ≤ padicValInt 2 x ↔ j ≤ Ssc.D1.gridLevel z := by
    have small : (2:ℤ)^j ∣ ((2^(a+1):ℕ):ℤ) := by push_cast; exact pow_dvd_pow 2 hj
    have same := (cong.of_dvd small).dvd_iff
    change (((2:ℕ):ℤ)^j ∣ x) ↔ (((2:ℕ):ℤ)^j ∣ (z.val:ℤ)) at same
    rw [padicValInt_dvd_iff (p:=2), or_iff_right xnz, padicValInt_dvd_iff (p:=2),
      or_iff_right (Int.natCast_ne_zero.mpr hval)] at same
    exact same
  have bound := levelBound z hz
  refine ⟨le_antisymm ?_ ((test _ (by omega)).mpr le_rfl),bound⟩
  by_contra! high
  have bad := (test (Ssc.D1.gridLevel z+1) (by omega)).mp high
  omega
