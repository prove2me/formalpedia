-- Prove2me | Definitions.hex_28.hex_b1.Def_KCF_L31_L
-- name    : KCF_L31_L
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:57:51.422515+00:00
-- url     : https://prove2.me/theorems/28b1a118-a619-5b6c-a177-27a449954136
-- title:
--   Polynomial cost bound of the search
-- statement:
--   The cost of the search program of Lemma 3.1 and the number of coins it reads are at most $M^{d+n_0+30}(B_i+1)$, where $M=4\sigma(x)+3|P|+C+d+200$ and $B_i$ is the step budget of the decision algorithm on the input.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_22.hex_6f.Def_KCF_L31_K

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem fc_pow (M Y a k N S Tb : ℕ) (hM : 64 ≤ M) (hY : 1 ≤ Y) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hN : N ≤ M ^ a) (hS : S ≤ M) (hT : Tb ≤ M ^ k * Y) : forCost N S Tb ≤ M ^ (a + k + 1) * Y := by
  obtain ⟨A, hA⟩ : ∃ A, A = M ^ a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M ^ k * Y := ⟨_, rfl⟩
  have hA1 : M ≤ A := by rw [hA]; exact Nat.le_self_pow (by omega) M
  have hB1 : M ≤ B := by
    rw [hB]; exact (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (by omega))
  have e : M ^ (a + k + 1) * Y = A * B * M := by rw [hA, hB]; ring
  rw [e]
  unfold forCost
  have h1 : N * (Tb + 4 + (1 + (S + 2)) + 2) ≤ A * (B + M + 9) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : A * (B + M + 9) = A * B + A * M + 9 * A := by ring
  have h3 : 64 * (A * B) ≤ A * B * M := by rw [mul_comm 64]; exact Nat.mul_le_mul_left _ hM
  have h4 : A * M ≤ A * B := Nat.mul_le_mul_left _ hB1
  have h5 : M * M ≤ A * M := Nat.mul_le_mul_right _ hA1
  have h6 : 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM
  have h7 : A * 64 ≤ A * M := Nat.mul_le_mul_left _ hM
  omega

theorem fc_pow' (M Y a k e N S Tb : ℕ) (hM : 64 ≤ M) (hY : 1 ≤ Y) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hN : N ≤ M ^ a) (hS : S ≤ M) (hT : Tb ≤ M ^ k * Y) (he : a + k + 1 = e := by omega) :
    forCost N S Tb ≤ M ^ e * Y :=
  he ▸ fc_pow M Y a k N S Tb hM hY ha hk hN hS hT

theorem pw_step (M Y k : ℕ) (hM : 64 ≤ M) : 64 * (M ^ k * Y) ≤ M ^ (k + 1) * Y := by
  rw [pow_succ, mul_comm (M ^ k) M, mul_assoc, mul_comm M, mul_assoc]
  exact Nat.mul_le_mul_right _ hM |>.trans_eq (by ring)

theorem pw_mono (M Y k k' : ℕ) (hM : 1 ≤ M) (h : k ≤ k') : M ^ k * Y ≤ M ^ k' * Y :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM h)

theorem pw_M (M Y k : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) (hk : 1 ≤ k) : M ≤ M ^ k * Y :=
  (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (by omega))

set_option maxHeartbeats 1000000 in
theorem cost_bound (cx : Ctx) (d C n0 Bi M : ℕ)
    (hM : M = 4 * bitSize cx.x + (3 * cx.P.length + C + d + 200)) (hR4 : cx.R = 4 * cx.L)
    (hn0 : 1 ≤ n0) :
    proCost cx.L + 3 +
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost +
        ((Ex.size (.c n0) + Ex.size (.v 40) +
          ((if n0 ≤ cx.I.n then forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) else 0) +
            (if n0 ≤ cx.I.n then 0 else BFc cx) + 2)) + FIN.cost)) + emCost cx.L ≤
      M ^ (d + n0 + 30) * (Bi + 1) ∧
    0 + ((if n0 ≤ cx.I.n then cx.I.n * (cx.L * (cx.R * Bi)) else 0) + 0) ≤
      M ^ (d + n0 + 30) * (Bi + 1) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hLb : cx.L ≤ bitSize cx.x := length_le_bitSize cx.x
  have hnL : cx.I.n ≤ cx.L := by have := Nat.le_mul_self cx.I.n; omega
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize cx.x := ⟨_, rfl⟩
  rw [← hb] at hM hLb ⊢
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Bi + 1 := ⟨_, rfl⟩
  rw [← hYd]
  have hY : 1 ≤ Y := by omega
  have hM64 : 64 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hp : ∀ k k', k + 1 = k' → 64 * (M ^ k * Y) ≤ M ^ k' * Y := fun k k' h => h ▸ pw_step M Y k hM64
  have hm : ∀ k, 1 ≤ k → M ≤ M ^ k * Y := fun k hk => pw_M M Y k hM1 hY hk
  have hmo : ∀ k k', k ≤ k' → M ^ k * Y ≤ M ^ k' * Y := fun k k' h => pw_mono M Y k k' hM1 h
  have hM1' : ∀ z, z ≤ M → z ≤ M ^ 1 := fun z h => by simpa using h
  have hc : ∀ z, z ≤ 64 → z ≤ M ^ 1 * Y := fun z h => by have := hm 1 le_rfl; omega

  have cRPO : CRPO cx.L ≤ M ^ 4 * Y := by
    unfold CRPO
    have := fc_pow' M Y 1 1 3 cx.L 3 RPC.cost hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by rw [show RPC.cost = 14 from rfl]; norm_num))
    have := hp 3 4 rfl; have := hm 3 (by norm_num); omega
  have cRPU : CRPU cx.L ≤ M ^ 5 * Y := by
    unfold CRPU; rw [show RPV.cost = 18 from rfl]; have := hp 4 5 rfl; have := hm 4 (by norm_num); omega
  have cREPL : CREPL cx.I.n cx.L ≤ M ^ 8 * Y := by
    unfold CREPL
    have hn1 : cx.I.n + 1 ≤ M := by omega
    have h1 := fc_pow' M Y 2 1 4 (1 + cx.I.n * cx.I.n) 5 RP1.cost hM64 hY (by norm_num) le_rfl
      (by rw [pow_two]; nlinarith [Nat.mul_le_mul hn1 hn1]) (by omega)
      (hc _ (by rw [show RP1.cost = 10 from rfl]; norm_num))
    have h2 := fc_pow' M Y 1 5 7 cx.I.n 1 (CRPU cx.L) hM64 hY le_rfl (by norm_num) (hM1' _ (by omega))
      (by omega) cRPU
    have := hmo 4 7 (by norm_num); have := hp 7 8 rfl; have := hm 7 (by norm_num); omega

  have hPY : (3 * cx.P.length + 40) * Y ≤ M ^ 8 * Y :=
    (Nat.mul_le_mul_right _ (show 3 * cx.P.length + 40 ≤ M by omega)).trans
      (by have := hmo 1 8 (by norm_num); simpa using this)
  have cTB : TBc cx Bi ≤ M ^ 9 * Y := by
    unfold TBc; rw [show TRPOST.cost = 28 from rfl, ← hYd]
    have := hp 8 9 rfl; have := hm 8 (by norm_num); omega
  have cTP : TPc cx ≤ M ^ 9 * Y := by
    unfold TPc; have := hp 8 9 rfl; have := hm 8 (by norm_num); omega
  have cTEST : CTEST cx Bi ≤ M ^ 12 * Y := by
    unfold CTEST; rw [show TPRE.cost = 13 from rfl]
    have h1 := fc_pow' M Y 1 9 11 cx.R (Ex.size (.v 41)) (TBc cx Bi) hM64 hY le_rfl (by norm_num)
      (hM1' _ (by omega)) (by simp [Ex.size]; omega) cTB
    have := hmo 9 11 (by norm_num); have := hp 11 12 rfl; have := hm 11 (by norm_num); omega
  have cVB : VBc cx Bi ≤ M ^ 16 * Y := by
    unfold VBc; rw [show VPRE.cost = 5 from rfl, show VPOST.cost = 12 from rfl]
    have h0 : 1 + 1 + (CTEST cx Bi + 0 + 2) ≤ M ^ 13 * Y := by
      have := hp 12 13 rfl; have := hm 12 (by norm_num); omega
    have h1 := fc_pow' M Y 1 13 15 cx.L (Ex.size (.v 48)) _ hM64 hY le_rfl (by norm_num)
      (hM1' _ (by omega)) (by simp [Ex.size]; omega) h0
    have := hp 15 16 rfl; have := hm 15 (by norm_num); omega
  have cVL : forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) ≤ M ^ 18 * Y :=
    fc_pow' M Y 1 16 18 cx.I.n _ _ hM64 hY le_rfl (by norm_num) (hM1' _ (by omega))
      (by simp [Ex.size]; omega) cVB

  have cCHK : CHKc cx ≤ M ^ 6 * Y := by
    unfold CHKc
    have h1 := fc_pow' M Y 1 1 3 cx.I.n 1 CHKB.cost hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by rw [show CHKB.cost = 48 from rfl]; norm_num))
    have h2 := fc_pow' M Y 1 3 5 cx.I.n 1 _ hM64 hY le_rfl (by norm_num) (hM1' _ (by omega)) (by omega) h1
    have := hp 5 6 rfl; have := hm 5 (by norm_num); omega
  have cBFB : BFBc cx ≤ M ^ 7 * Y := by
    unfold BFBc; rw [show DECB.cost = 27 from rfl, show OFF0.size = 7 from rfl]
    have h1 := fc_pow' M Y 1 1 3 cx.I.n 1 27 hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by norm_num))
    have h2 := fc_pow' M Y 1 1 3 cx.I.n 1 (5 + 4 + 1) hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by norm_num))
    have := hmo 3 6 (by norm_num); have := hp 6 7 rfl; have := hm 6 (by norm_num); omega
  have cBF : cx.I.n < n0 → BFc cx ≤ M ^ (n0 + 9) * Y := by
    intro hlt
    unfold BFc; rw [show PRODB.cost = 13 from rfl, show OFF0.size = 7 from rfl]
    have hPP : PP (szN cx.I) cx.I.n ≤ M ^ n0 :=
      (PP_le_L cx cx.I.n le_rfl).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right hM1 hlt.le))
    have h1 := fc_pow' M Y 1 1 3 cx.I.n 1 13 hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by norm_num))
    have h2 := fc_pow' M Y n0 7 (n0 + 8) _ 1 _ hM64 hY hn0 (by norm_num) hPP (by omega) cBFB
    have := hmo 3 (n0 + 8) (by omega); have := hp (n0 + 8) (n0 + 9) rfl; have := hm (n0 + 8) (by omega); omega

  have cSET : CSETUP cx.L b d (C * (b + 1) ^ d) ≤ M ^ (d + 6) * Y := by
    unfold CSETUP; rw [show SZP.cost = 17 from rfl, show SZB.cost = 8 from rfl]
    have h0 : 17 + (1 + 1 + ((b + 1) * (8 + (1 + 1) + 2) + 2)) ≤ M ^ 3 * Y := by
      have e1 : 12 * M ≤ M ^ 2 * Y := by
        have := hp 1 2 rfl; have := hm 1 le_rfl; omega
      have := hp 2 3 rfl; have := hm 2 (by norm_num); nlinarith
    have h1 := fc_pow' M Y 1 3 5 cx.L 1 _ hM64 hY le_rfl (by norm_num) (hM1' _ (by omega)) (by omega) h0
    have h2 := fc_pow' M Y 1 1 3 d 1 6 hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega) (hc _ (by norm_num))
    have hE : C * (b + 1) ^ d ≤ M ^ (d + 1) := by
      rw [pow_succ, mul_comm (M ^ d)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h3 := fc_pow' M Y (d + 1) 1 (d + 3) _ 1 4 hM64 hY (by omega) le_rfl hE (by omega) (hc _ (by norm_num))
    have := hmo 5 (d + 5) (by omega); have := hmo 3 (d + 5) (by omega)
    have := hmo (d + 3) (d + 5) (by omega)
    have := hp (d + 5) (d + 6) rfl; have := hm (d + 5) (by omega); omega

  have hD := hp (d + n0 + 29) (d + n0 + 30) rfl
  have hmD := hm (d + n0 + 29) (by omega)
  have m1 := hmo (d + 6) (d + n0 + 29) (by omega)
  have m2 := hmo 18 (d + n0 + 29) (by omega)
  have m3 := hmo (n0 + 9) (d + n0 + 29) (by omega)
  have m4 := hmo 3 (d + n0 + 29) (by omega)
  have hpro : proCost cx.L ≤ 7 * cx.L + 60 := by unfold proCost; omega
  have hem : emCost cx.L ≤ 6 * cx.L + 23 := by unfold emCost; omega
  rw [show INIT.cost = 27 from rfl, show L31.FIN.cost = 5 from rfl]
  simp only [Ex.size] at cVL ⊢
  have hK : cx.I.n * (cx.L * (cx.R * Bi)) ≤ M ^ 3 * Y := by
    have e : M ^ 3 * Y = M * (M * (M * Y)) := by ring
    rw [e]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  constructor
  · split_ifs with h
    · omega
    · have := cBF (by omega); omega
  · split_ifs <;> omega

end KColoringFaster.ListBootstrap.L31


