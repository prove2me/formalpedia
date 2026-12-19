-- Prove2me | solution 1 for PrimeGap186.trial_seven_residue_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:58:33.361497+00:00
-- url     : https://prove2.me/submissions/3f0998c5-aa53-4792-8af1-25ea7549cb34

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 2000000 in
theorem solution (N m r v : ℕ) (hr : r < N) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range N, a e i) * (∑ j ∈ Finset.range N, b e j)
    let c := ∑ e, w e * ∑ i ∈ Finset.range (r+1), a e i * b e (r-i)
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v ≤ mass →
    (∀ p ∈ ([2305843009211596801,2305843009210023937,2305843009208713217,2305843009202159617,2305843009200586753,2305843009196916737,2305843009195868161] : List ℕ), (v : ZMod p) = (c : ZMod p)) →
    v = c := by
  intro mass c hm hv h
  have hc : c ≤ mass := by
    unfold c mass
    apply Finset.sum_le_sum
    intro e _
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt hr)) (fun _ _ _ => Nat.zero_le _))
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    exact Finset.single_le_sum (f := b e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have h0 : v ≡ c [MOD 2305843009211596801] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009211596801 (by simp))
  have h1 : v ≡ c [MOD 2305843009210023937] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009210023937 (by simp))
  have g1 : v ≡ c [MOD 5316911983126365312211161035202625537] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 2305843009211596801) (n := 2305843009210023937) (by decide)).mp ⟨h0,h1⟩
  have h2 : v ≡ c [MOD 2305843009208713217] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009208713217 (by simp))
  have g2 : v ≡ c [MOD 12259964326869965223246361426623977795898511055673622529] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 5316911983126365312211161035202625537) (n := 2305843009208713217) (by decide)).mp ⟨g1,h2⟩
  have h3 : v ≡ c [MOD 2305843009202159617] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009202159617 (by simp))
  have g3 : v ≡ c [MOD 28269553036180969854849441758602969595093687545469579460084794968465211393] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 12259964326869965223246361426623977795898511055673622529) (n := 2305843009202159617) (by decide)).mp ⟨g2,h3⟩
  have h4 : v ≡ c [MOD 2305843009200586753] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009200586753 (by simp))
  have g4 : v ≡ c [MOD 65185151241703111250933162290202453873707119613988966935748801829407785277651375683780476929] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 28269553036180969854849441758602969595093687545469579460084794968465211393) (n := 2305843009200586753) (by decide)).mp ⟨g3,h4⟩
  have h5 : v ≡ c [MOD 2305843009196916737] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009196916737 (by simp))
  have g5 : v ≡ c [MOD 150306725294124835614881151983407503982610644961646654099983933801454895000552160278949555340631634702162460673] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 65185151241703111250933162290202453873707119613988966935748801829407785277651375683780476929) (n := 2305843009196916737) (by decide)).mp ⟨g4,h5⟩
  have h6 : v ≡ c [MOD 2305843009195868161] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009195868161 (by simp))
  have g6 : v ≡ c [MOD 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 150306725294124835614881151983407503982610644961646654099983933801454895000552160278949555340631634702162460673) (n := 2305843009195868161) (by decide)).mp ⟨g5,h6⟩
  exact g6.eq_of_lt_of_lt (hv.trans_lt hm) (hc.trans_lt hm)
