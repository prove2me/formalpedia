-- Prove2me | solution 1 for Ning2026AFK.davenport_6_15
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T12:48:26.417463+00:00
-- url     : https://prove2.me/submissions/ea94c036-d47d-4805-b968-d8a5ee4c63b1

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs

open Ning2026AFK

-- One block W_i together with its three incoming signs t, a, b.
set_option maxHeartbeats 10000000 in
theorem Ning2026AFK_seqS_block (x y p1 p2 p3 q1 q2 q3 t a b : ℕ) (hx : x ≤ 1) (hy : y ≤ 3)
    (hp1 : p1 ≤ 2) (hp2 : p2 ≤ 2) (hp3 : p3 ≤ 2) (hq1 : q1 ≤ 3) (hq2 : q2 ≤ 3) (hq3 : q3 ≤ 3)
    (ht : t ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (h1 : 6 ∣ x + p1 + q1 + 5 * a) (h2 : 6 ∣ x + p2 + q2 + a + 5 * b) (h3 : 6 ∣ x + p3 + q3 + b)
    (h4 : 6 ∣ 4 * x + y + q1 + q2 + q3 + 5 * t + 5 * a + 5 * b) :
    (t = 0 ∧ a = 0 ∧ b = 0 ∧ x + y + p1 + p2 + p3 + q1 + q2 + q3 = 0) ∨ (t = 0 ∧ a + b = 1) ∨
      (t = 1 ∧ a = 0 ∧ b = 0) ∨ (t = 1 ∧ a = 1 ∧ b = 1) := by
  interval_cases t <;> interval_cases a <;> interval_cases b <;> interval_cases x <;> omega

set_option maxHeartbeats 0 in
theorem Ning2026AFK_seqS_zsf : ZeroSumFree seqS := by
  intro T hT hsum
  let b : Fin 76 → ℕ := fun i => if i ∈ T then 1 else 0
  have hb : ∀ i, b i ≤ 1 := fun i => by simp only [b]; split_ifs <;> omega
  have hc : ∀ c, 6 ∣ ∑ i, b i * (seqS i c).val := by
    intro c
    have h := congrFun hsum c
    rw [Finset.sum_apply] at h
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [b, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      ZMod.natCast_val, ZMod.cast_id', id]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact h
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  have c4 := hc 4
  have c5 := hc 5
  have c6 := hc 6
  have c7 := hc 7
  have c8 := hc 8
  have c9 := hc 9
  have c10 := hc 10
  have c11 := hc 11
  have c12 := hc 12
  have c13 := hc 13
  have c14 := hc 14
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, seqS] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  simp at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  have v1 : (1 : ZMod 6).val = 1 := rfl
  have v2 : (2 : ZMod 6).val = 2 := rfl
  have v3 : (3 : ZMod 6).val = 3 := rfl
  have v4 : (4 : ZMod 6).val = 4 := rfl
  have v5 : (5 : ZMod 6).val = 5 := rfl
  simp only [v1, v2, v3, v4, v5, mul_one] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  have hb' : b 0 ≤ 1 ∧ b 1 ≤ 1 ∧ b 2 ≤ 1 ∧ b 3 ≤ 1 ∧ b 4 ≤ 1 ∧ b 5 ≤ 1 ∧ b 6 ≤ 1 ∧ b 7 ≤ 1 ∧ b 8 ≤ 1 ∧ b 9 ≤ 1 ∧ b 10 ≤ 1 ∧ b 11 ≤ 1 ∧ b 12 ≤ 1 ∧ b 13 ≤ 1 ∧ b 14 ≤ 1 ∧ b 15 ≤ 1 ∧ b 16 ≤ 1 ∧ b 17 ≤ 1 ∧ b 18 ≤ 1 ∧ b 19 ≤ 1 ∧ b 20 ≤ 1 ∧ b 21 ≤ 1 ∧ b 22 ≤ 1 ∧ b 23 ≤ 1 ∧ b 24 ≤ 1 ∧ b 25 ≤ 1 ∧ b 26 ≤ 1 ∧ b 27 ≤ 1 ∧ b 28 ≤ 1 ∧ b 29 ≤ 1 ∧ b 30 ≤ 1 ∧ b 31 ≤ 1 ∧ b 32 ≤ 1 ∧ b 33 ≤ 1 ∧ b 34 ≤ 1 ∧ b 35 ≤ 1 ∧ b 36 ≤ 1 ∧ b 37 ≤ 1 ∧ b 38 ≤ 1 ∧ b 39 ≤ 1 ∧ b 40 ≤ 1 ∧ b 41 ≤ 1 ∧ b 42 ≤ 1 ∧ b 43 ≤ 1 ∧ b 44 ≤ 1 ∧ b 45 ≤ 1 ∧ b 46 ≤ 1 ∧ b 47 ≤ 1 ∧ b 48 ≤ 1 ∧ b 49 ≤ 1 ∧ b 50 ≤ 1 ∧ b 51 ≤ 1 ∧ b 52 ≤ 1 ∧ b 53 ≤ 1 ∧ b 54 ≤ 1 ∧ b 55 ≤ 1 ∧ b 56 ≤ 1 ∧ b 57 ≤ 1 ∧ b 58 ≤ 1 ∧ b 59 ≤ 1 ∧ b 60 ≤ 1 ∧ b 61 ≤ 1 ∧ b 62 ≤ 1 ∧ b 63 ≤ 1 ∧ b 64 ≤ 1 ∧ b 65 ≤ 1 ∧ b 66 ≤ 1 ∧ b 67 ≤ 1 ∧ b 68 ≤ 1 ∧ b 69 ≤ 1 ∧ b 70 ≤ 1 ∧ b 71 ≤ 1 ∧ b 72 ≤ 1 ∧ b 73 ≤ 1 ∧ b 74 ≤ 1 ∧ b 75 ≤ 1 := by
    refine ⟨hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7, hb 8, hb 9, hb 10, hb 11, hb 12, hb 13, hb 14, hb 15, hb 16, hb 17, hb 18, hb 19, hb 20, hb 21, hb 22, hb 23, hb 24, hb 25, hb 26, hb 27, hb 28, hb 29, hb 30, hb 31, hb 32, hb 33, hb 34, hb 35, hb 36, hb 37, hb 38, hb 39, hb 40, hb 41, hb 42, hb 43, hb 44, hb 45, hb 46, hb 47, hb 48, hb 49, hb 50, hb 51, hb 52, hb 53, hb 54, hb 55, hb 56, hb 57, hb 58, hb 59, hb 60, hb 61, hb 62, hb 63, hb 64, hb 65, hb 66, hb 67, hb 68, hb 69, hb 70, hb 71, hb 72, hb 73, hb 74, hb 75⟩
  obtain ⟨B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B23, B24, B25, B26, B27, B28, B29, B30, B31, B32, B33, B34, B35, B36, B37, B38, B39, B40, B41, B42, B43, B44, B45, B46, B47, B48, B49, B50, B51, B52, B53, B54, B55, B56, B57, B58, B59, B60, B61, B62, B63, B64, B65, B66, B67, B68, B69, B70, B71, B72, B73, B74, B75⟩ := hb'
  have K1 := Ning2026AFK_seqS_block (b 0) (b 1 + b 2 + b 3) (b 4 + b 5) (b 9 + b 10) (b 14 + b 15) (b 6 + b 7 + b 8) (b 11 + b 12 + b 13) (b 16 + b 17 + b 18) (b 65) (b 66) (b 67)
    (by clear * - B0; omega) (by clear * - B1 B2 B3; omega) (by clear * - B4 B5; omega) (by clear * - B9 B10; omega) (by clear * - B14 B15; omega) (by clear * - B6 B7 B8; omega) (by clear * - B11 B12 B13; omega) (by clear * - B16 B17 B18; omega) (by clear * - B65; omega) (by clear * - B66; omega) (by clear * - B67; omega)
    (by clear * - c0; omega) (by clear * - c1; omega) (by clear * - c2; omega) (by clear * - c3; omega)
  have K2 := Ning2026AFK_seqS_block (b 19) (b 20 + b 21 + b 22) (b 23 + b 24) (b 28 + b 29) (b 33 + b 34) (b 25 + b 26 + b 27) (b 30 + b 31 + b 32) (b 35 + b 36 + b 37) (b 65) (b 70) (b 71)
    (by clear * - B19; omega) (by clear * - B20 B21 B22; omega) (by clear * - B23 B24; omega) (by clear * - B28 B29; omega) (by clear * - B33 B34; omega) (by clear * - B25 B26 B27; omega) (by clear * - B30 B31 B32; omega) (by clear * - B35 B36 B37; omega) (by clear * - B65; omega) (by clear * - B70; omega) (by clear * - B71; omega)
    (by clear * - c4; omega) (by clear * - c5; omega) (by clear * - c6; omega) (by clear * - c7; omega)
  have K3 := Ning2026AFK_seqS_block (b 38) (b 39 + b 40 + b 41) (b 42 + b 43) (b 47 + b 48) (b 52 + b 53) (b 44 + b 45 + b 46) (b 49 + b 50 + b 51) (b 54 + b 55 + b 56) (b 65) (b 74) (b 75)
    (by clear * - B38; omega) (by clear * - B39 B40 B41; omega) (by clear * - B42 B43; omega) (by clear * - B47 B48; omega) (by clear * - B52 B53; omega) (by clear * - B44 B45 B46; omega) (by clear * - B49 B50 B51; omega) (by clear * - B54 B55 B56; omega) (by clear * - B65; omega) (by clear * - B74; omega) (by clear * - B75; omega)
    (by clear * - c8; omega) (by clear * - c9; omega) (by clear * - c10; omega) (by clear * - c11; omega)
  have K1' : (b 65 = 0 ∧ b 66 = 0 ∧ b 67 = 0) ∨ (b 65 = 0 ∧ b 66 + b 67 = 1) ∨ (b 65 = 1 ∧ b 66 = 0 ∧ b 67 = 0) ∨ (b 65 = 1 ∧ b 66 = 1 ∧ b 67 = 1) := by
    clear * - K1; omega
  have K2' : (b 65 = 0 ∧ b 70 = 0 ∧ b 71 = 0) ∨ (b 65 = 0 ∧ b 70 + b 71 = 1) ∨ (b 65 = 1 ∧ b 70 = 0 ∧ b 71 = 0) ∨ (b 65 = 1 ∧ b 70 = 1 ∧ b 71 = 1) := by
    clear * - K2; omega
  have K3' : (b 65 = 0 ∧ b 74 = 0 ∧ b 75 = 0) ∨ (b 65 = 0 ∧ b 74 + b 75 = 1) ∨ (b 65 = 1 ∧ b 74 = 0 ∧ b 75 = 0) ∨ (b 65 = 1 ∧ b 74 = 1 ∧ b 75 = 1) := by
    clear * - K3; omega
  have hg : b 57 = 0 ∧ b 58 = 0 ∧ b 59 = 0 ∧ b 60 = 0 ∧ b 61 = 0 ∧ b 62 = 0 ∧ b 63 = 0 ∧ b 64 = 0 ∧ b 65 = 0 ∧ b 66 = 0 ∧ b 67 = 0 ∧ b 68 = 0 ∧ b 69 = 0 ∧ b 70 = 0 ∧ b 71 = 0 ∧ b 72 = 0 ∧ b 73 = 0 ∧ b 74 = 0 ∧ b 75 = 0 := by
    clear * - K1' K2' K3' c12 c13 c14 B57 B58 B59 B60 B61 B62 B63 B64 B65 B66 B67 B68 B69 B70 B71 B72 B73 B74 B75
    omega
  have z1 : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 0 ∧ b 4 = 0 ∧ b 5 = 0 ∧ b 6 = 0 ∧ b 7 = 0 ∧ b 8 = 0 ∧ b 9 = 0 ∧ b 10 = 0 ∧ b 11 = 0 ∧ b 12 = 0 ∧ b 13 = 0 ∧ b 14 = 0 ∧ b 15 = 0 ∧ b 16 = 0 ∧ b 17 = 0 ∧ b 18 = 0 := by
    clear * - K1 hg B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 B18
    omega
  have z2 : b 19 = 0 ∧ b 20 = 0 ∧ b 21 = 0 ∧ b 22 = 0 ∧ b 23 = 0 ∧ b 24 = 0 ∧ b 25 = 0 ∧ b 26 = 0 ∧ b 27 = 0 ∧ b 28 = 0 ∧ b 29 = 0 ∧ b 30 = 0 ∧ b 31 = 0 ∧ b 32 = 0 ∧ b 33 = 0 ∧ b 34 = 0 ∧ b 35 = 0 ∧ b 36 = 0 ∧ b 37 = 0 := by
    clear * - K2 hg B19 B20 B21 B22 B23 B24 B25 B26 B27 B28 B29 B30 B31 B32 B33 B34 B35 B36 B37
    omega
  have z3 : b 38 = 0 ∧ b 39 = 0 ∧ b 40 = 0 ∧ b 41 = 0 ∧ b 42 = 0 ∧ b 43 = 0 ∧ b 44 = 0 ∧ b 45 = 0 ∧ b 46 = 0 ∧ b 47 = 0 ∧ b 48 = 0 ∧ b 49 = 0 ∧ b 50 = 0 ∧ b 51 = 0 ∧ b 52 = 0 ∧ b 53 = 0 ∧ b 54 = 0 ∧ b 55 = 0 ∧ b 56 = 0 := by
    clear * - K3 hg B38 B39 B40 B41 B42 B43 B44 B45 B46 B47 B48 B49 B50 B51 B52 B53 B54 B55 B56
    omega
  obtain ⟨i, hi⟩ := hT
  have hs : ∀ j, b j = 0 := by
    clear * - z1 z2 z3 hg
    intro j
    fin_cases j <;> simp [z1, z2, z3, hg]
  have := hs i
  simp [b, hi] at this

theorem Ning2026AFK_card_mem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ s : Fin (Fintype.card G) → G, ¬ ZeroSumFree s := by
  intro s hs
  let P : Fin (Fintype.card G + 1) → G := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < k.val), s i
  obtain ⟨a, b, hab, hP⟩ := Fintype.exists_ne_map_eq_of_card_lt P (by simp)
  have key : ∀ a b : Fin (Fintype.card G + 1), a.val < b.val → P a = P b → False := by
    intro a b hlt hP
    let T := Finset.univ.filter (fun i : Fin (Fintype.card G) => a.val ≤ i.val ∧ i.val < b.val)
    have hT : T.Nonempty := ⟨⟨a.val, by omega⟩, by simp [T, hlt]⟩
    have hsplit : Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < b.val) =
        Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < a.val) ∪ T := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, T]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < a.val)) T := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hi hi'; omega
    have hPb : P b = P a + ∑ i ∈ T, s i := by
      simp only [P]; rw [hsplit, Finset.sum_union hdisj]
    apply hs T hT
    have := hP.trans hPb
    exact (add_eq_left.mp this.symm)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key a b h hP
  · exact key b a h hP.symm

open Ning2026AFK in
theorem solution : 15 * (6 - 1) + 1 < davenport 6 15 := by
  classical
  unfold davenport
  set S := {m : ℕ | ∀ s : Fin m → (Fin 15 → ZMod 6), ¬ ZeroSumFree s}
  have hne : S.Nonempty := ⟨_, Ning2026AFK_card_mem⟩
  by_contra hle
  push_neg at hle
  have hm := Nat.sInf_mem hne
  set m := sInf S
  have hm76 : m ≤ 76 := by omega
  apply hm (fun i => seqS (Fin.castLE hm76 i))
  intro T hT hsum
  apply Ning2026AFK_seqS_zsf (T.map (Fin.castLEEmb hm76)) (hT.map)
  rw [Finset.sum_map]
  exact hsum
