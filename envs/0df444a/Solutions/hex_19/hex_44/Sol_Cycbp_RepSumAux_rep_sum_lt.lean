-- Prove2me | solution 1 for Cycbp.RepSumAux.rep_sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:48:32.628173+00:00
-- url     : https://prove2.me/submissions/28d34173-72ef-416d-9177-eab93fea13eb

import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_34.hex_2f.Thm_Cycbp_MinOddWalk_rep_odd

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

theorem adj_fwd {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (hu : WalkFn G L u) {a b : ℕ}
    (ha : a < L) (hb : b = a + 1) : G.Adj (u a) (u b) := hb ▸ hu a ha

theorem adj_bwd {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (hu : WalkFn G L u) {a b : ℕ}
    (hb : b < L) (ha : a = b + 1) : G.Adj (u a) (u b) := ha ▸ (hu b hb).symm

theorem spliceFn_walk {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (hu : WalkFn G L u) {i j k m : ℕ}
    (hi : i ≤ L) (hk : k ≤ j) (hj : j ≤ L) (hm : m ≤ L) (hij : u i = u j) (hkm : u k = u m) :
    WalkFn G (i + (j - k) + (L - m)) (spliceFn u i j k m) := by
  intro t ht
  simp only [spliceFn]
  by_cases hA : t + 1 ≤ i
  · rw [if_pos (by omega : t ≤ i), if_pos hA]
    exact adj_fwd hu (by omega) rfl
  by_cases hB : t ≤ i
  · have hti : t = i := by omega
    rw [if_pos hB, if_neg hA]
    by_cases hC : t + 1 ≤ i + (j - k)
    · rw [if_pos hC, hti, hij]
      exact adj_bwd hu (by omega) (by omega)
    · rw [if_neg hC, hti, hij, show j = k by omega, hkm]
      exact adj_fwd hu (by omega) (by omega)
  rw [if_neg hB, if_neg (by omega : ¬ t + 1 ≤ i)]
  by_cases hD : t + 1 ≤ i + (j - k)
  · rw [if_pos (by omega : t ≤ i + (j - k)), if_pos hD]
    exact adj_bwd hu (by omega) (by omega)
  by_cases hE : t ≤ i + (j - k)
  · rw [if_pos hE, if_neg hD, show j + i - t = k by omega, hkm]
    exact adj_fwd hu (by omega) (by omega)
  · rw [if_neg hE, if_neg hD]
    exact adj_fwd hu (by omega) (by omega)

theorem spliceFn_of_le (u : ℕ → V) {i j k m t : ℕ} (ht : t ≤ i) : spliceFn u i j k m t = u t := by
  simp only [spliceFn, if_pos ht]

theorem spliceFn_end {L : ℕ} {u : ℕ → V} {i j k m : ℕ} (hk : k ≤ j) (hm : m ≤ L)
    (hij : u i = u j) (hkm : u k = u m) : spliceFn u i j k m (i + (j - k) + (L - m)) = u L := by
  simp only [spliceFn]
  by_cases h1 : i + (j - k) + (L - m) ≤ i
  · rw [if_pos h1, show i + (j - k) + (L - m) = i by omega, hij, show j = k by omega, hkm,
      show m = L by omega]
  by_cases h2 : i + (j - k) + (L - m) ≤ i + (j - k)
  · rw [if_neg h1, if_pos h2, show j + i - (i + (j - k) + (L - m)) = k by omega, hkm,
      show m = L by omega]
  · rw [if_neg h1, if_neg h2, show i + (j - k) + (L - m) + m - (i + (j - k)) = L by omega]

/-- A splice of a shortest odd walk is not an odd walk that is strictly shorter. -/
theorem no_splice {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V} (h : MinOddWalk G x y L u)
    {i j k m : ℕ} (hi : i ≤ L) (hk : k ≤ j) (hj : j ≤ L) (hm : m ≤ L) (hij : u i = u j)
    (hkm : u k = u m) (hodd : (i + (j - k) + (L - m)) % 2 = 1) (hlt : i + (j - k) + (L - m) < L) : False := by
  have := h.min _ _ (Nat.odd_iff.mpr hodd) (spliceFn_walk h.walk hi hk hj hm hij hkm)
    (by rw [spliceFn_of_le u (Nat.zero_le _)]; exact h.start)
    (by rw [spliceFn_end hk hm hij hkm]; exact h.stop)
  omega

theorem odd_gap {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V} (h : MinOddWalk G x y L u)
    {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) : (q - p) % 2 = 1 :=
  Nat.odd_iff.mp (h.rep_odd hpq hq he)

end RepSumAux

end Cycbp

namespace Cycbp.RepSumAux
end Cycbp.RepSumAux
open Cycbp Cycbp.RepSumAux
universe u
variable {V : Type u}

/-- The case `p < p'`. -/
theorem solution {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') (hpp : p < p') : p + q = p' + q' := by
  have hL : L % 2 = 1 := Nat.odd_iff.mp h.odd
  have o1 := odd_gap h hpq hq he
  have o2 := odd_gap h hpq' hq' he'
  rcases le_or_gt q p' with hd | hd
  · -- disjoint: cut both loops
    exfalso
    have hw1 := spliceFn_walk h.walk (by omega) (le_refl p') (by omega) hq' rfl he'
    set L1 := p' + (p' - p') + (L - q') with hL1
    set w1 := spliceFn u p' p' p' q' with hw1def
    have e1 : w1 p = w1 q := by
      rw [hw1def, spliceFn_of_le u (by omega : p ≤ p'), spliceFn_of_le u hd, he]
    have hqL1 : q ≤ L1 := by omega
    have := h.min _ _ ?_ (spliceFn_walk hw1 (by omega) (le_refl p) (by omega) hqL1 rfl e1)
      (by rw [spliceFn_of_le w1 (Nat.zero_le _), hw1def, spliceFn_of_le u (Nat.zero_le _)];
          exact h.start)
      (by rw [spliceFn_end (le_refl p) hqL1 rfl e1, hw1def, spliceFn_end (le_refl p') hq' rfl he'];
          exact h.stop)
    · omega
    · apply Nat.odd_iff.mpr; omega
  rcases lt_trichotomy q q' with hc | hc | hc
  · -- crossing p < p' < q < q'
    exfalso
    exact no_splice h (i := p) (j := q) (k := p') (m := q') (by omega) (by omega) hq hq' he he'
      (by omega) (by omega)
  · -- q = q'
    exfalso
    have o3 := odd_gap h hpp (by omega) (by rw [he, he', hc])
    omega
  · -- nested p < p' < q' < q
    by_contra hne
    rcases lt_or_gt_of_ne (show p' - p ≠ q - q' by omega) with hab | hab
    · exact no_splice h (i := q') (j := p') (k := p) (m := q) (by omega) (by omega) (by omega) hq he'.symm he
        (by omega) (by omega)
    · exact no_splice h (i := p) (j := q) (k := q') (m := p') (by omega) (by omega) hq (by omega) he he'.symm
        (by omega) (by omega)
