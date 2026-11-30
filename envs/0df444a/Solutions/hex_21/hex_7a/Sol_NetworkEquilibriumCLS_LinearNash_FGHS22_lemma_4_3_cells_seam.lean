-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells_seam
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:00:58.725538+00:00
-- url     : https://prove2.me/submissions/0582bb23-a24a-4c50-b412-9ccd41c30f1b

import Mathlib
import Definitions.hex_62.hex_9f.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Seam
import Theorems.hex_1f.hex_f6.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_seam_checks
import Theorems.hex_cb.hex_ad.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_seam_agree

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace SeamPf
open Seam

theorem agreeH (I : AbsInst) (hI : I.Valid) (x y : ℕ) (h1 : 1 ≤ x) (h2 : x + 1 ≤ I.V) (h3 : 1 ≤ y)
    (h4 : y ≤ I.V) : Rcls (I.bigType x y) = Lcls (I.bigType (x + 1) y) := (seam_agree I hI).1 x y h1 h2 h3 h4
theorem agreeV (I : AbsInst) (hI : I.Valid) (x y : ℕ) (h1 : 1 ≤ x) (h2 : 1 ≤ y) :
    Tcls (I.bigType x y) = Bcls (I.bigType x (y + 1)) := (seam_agree I hI).2 x y h1 h2

theorem Kc (I : AbsInst) : (I.K : ℤ) = 2 * I.c ∧ (I.c : ℤ) = 8 * I.U ∧ (1 : ℤ) ≤ I.U := by
  unfold AbsInst.K AbsInst.c AbsInst.U
  have : 1 ≤ 2 ^ I.m := Nat.one_le_two_pow
  have h2 : ((2 ^ I.m : ℕ) : ℤ) ≥ 1 := by exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩ <;> push_cast at h2 ⊢ <;> omega

def hat (I : AbsInst) (i : ℤ) : ℤ :=
  if i = 0 then 0 else if i = (I.K : ℤ) then 18 else if |i - I.c| ≤ 7 then i - I.c + 9
  else if i < I.c then 1 else 17

theorem tau_hat (I : AbsInst) (h : ℤ) (hh : h = 4 ∨ h = 8) (i : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K) :
    I.tau i h = tauA (hat I i) h := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  simp only [AbsInst.tau, tauA, hat, abs_le]
  rcases hh with rfl | rfl <;> split_ifs <;> omega

theorem hat_props (I : AbsInst) (i : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K) :
    (hat I i = 8 ↔ i = I.c - 1) ∧ (hat I i = 9 ↔ i = I.c) ∧ (hat I i = 10 ↔ i = I.c + 1) ∧
    (hat I i < 6 ↔ i < I.c - 3) ∧ (i ≤ 1 → hat I i ≤ 2) ∧ ((I.K : ℤ) - 1 ≤ i → 16 ≤ hat I i) ∧
    0 ≤ hat I i ∧ hat I i ≤ 18 := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  simp only [hat, abs_le]
  split_ifs <;> omega

theorem hat_refl (I : AbsInst) (i : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K) :
    hat I (I.K - i) = 18 - hat I i := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  simp only [hat, abs_le]
  split_ifs <;> omega

theorem hat_spec (I : AbsInst) (i : ℤ) :
    (i = 0 ∧ hat I i = 0) ∨ (i ≠ 0 ∧ i = I.K ∧ hat I i = 18) ∨
    (i ≠ 0 ∧ i ≠ I.K ∧ -7 ≤ i - I.c ∧ i - I.c ≤ 7 ∧ hat I i = i - I.c + 9) ∨
    (i ≠ 0 ∧ i ≠ I.K ∧ i - I.c < -7 ∧ hat I i = 1) ∨ (i ≠ 0 ∧ i ≠ I.K ∧ 7 < i - I.c ∧ hat I i = 17) := by
  simp only [hat, abs_le]
  split_ifs <;> omega

theorem rowPairs_of (a b : ℤ) (h : (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ (b = 1 ∨ b = 2)) ∨
    (2 ≤ a ∧ a ≤ 15 ∧ b = a + 1) ∨ (a = 16 ∧ (b = 17 ∨ b = 18)) ∨ (a = 17 ∧ (b = 17 ∨ b = 18))) :
    (a, b) ∈ rowPairs := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals try decide
  interval_cases a <;> decide

theorem hat_step (I : AbsInst) (j : ℤ) (hj0 : 0 ≤ j) (hjK : j + 1 ≤ I.K) :
    (hat I j, hat I (j + 1)) ∈ rowPairs := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  have h1 := hat_spec I j
  have h2 := hat_spec I (j + 1)
  apply rowPairs_of
  omega

theorem labA_A (I : AbsInst) (i j : ℤ) (hc8 : (I.c : ℤ) = 8 * I.U) (hU : (1 : ℤ) ≤ I.U) (hi0 : 0 ≤ i) (hi : i ≤ 1) :
    I.labA i j = if j = I.c - 1 then kD else if j = I.c then oR else if j = I.c + 1 then oU else kL := by
  simp only [AbsInst.labA]
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> first | omega | rfl

theorem labA_B (I : AbsInst) (i j : ℤ) (hc8 : (I.c : ℤ) = 8 * I.U) (hU : (1 : ℤ) ≤ I.U)
    (hi : 2 * (I.c : ℤ) - 1 ≤ i) : I.labA i j = kL := by
  simp only [AbsInst.labA]
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> first | omega | rfl

theorem labA_C (I : AbsInst) (i j : ℤ) (hc8 : (I.c : ℤ) = 8 * I.U) (hU : (1 : ℤ) ≤ I.U) (hj0 : 0 ≤ j) (hj : j ≤ 1) :
    I.labA i j = if i = I.c - 1 then kD else if i = I.c then gR else if i = I.c + 1 then gU else kL := by
  simp only [AbsInst.labA]
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> first | omega | rfl

theorem labA_D (I : AbsInst) (i j : ℤ) (hc8 : (I.c : ℤ) = 8 * I.U) (hU : (1 : ℤ) ≤ I.U)
    (hj : 2 * (I.c : ℤ) - 1 ≤ j) : I.labA i j = kL := by
  simp only [AbsInst.labA]
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> first | omega | rfl

theorem absLA_A (a b : ℤ) (ha : a ≤ 2) :
    absLA a b = if b = 8 then kD else if b = 9 then oR else if b = 10 then oU else kL := by
  simp only [absLA]; split_ifs <;> first | omega | rfl
theorem absLA_B (a b : ℤ) (ha : 16 ≤ a) : absLA a b = kL := by
  simp only [absLA]; split_ifs <;> first | omega | rfl
theorem absLA_C (a b : ℤ) (hb : b ≤ 2) :
    absLA a b = if a = 8 then kD else if a = 9 then gR else if a = 10 then gU else kL := by
  simp only [absLA]; split_ifs <;> first | omega | rfl
theorem absLA_D (a b : ℤ) (hb : 16 ≤ b) : absLA a b = kL := by
  simp only [absLA]; split_ifs <;> first | omega | rfl
theorem labA_edge (I : AbsInst) (i j : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K) (hj0 : 0 ≤ j) (hjK : j ≤ I.K)
    (he : i ≤ 1 ∨ (I.K : ℤ) - 1 ≤ i ∨ j ≤ 1 ∨ (I.K : ℤ) - 1 ≤ j) :
    I.labA i j = absLA (hat I i) (hat I j) := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  obtain ⟨a8, a9, a10, -, al, ah, -, -⟩ := hat_props I i hi0 hiK
  obtain ⟨b8, b9, b10, -, bl, bh, -, -⟩ := hat_props I j hj0 hjK
  rcases he with h | h | h | h
  · rw [labA_A I i j hc hU hi0 h, absLA_A _ _ (al h)]; simp only [b8, b9, b10]
  · rw [labA_B I i j hc hU (by omega), absLA_B _ _ (ah h)]
  · rw [labA_C I i j hc hU hj0 h, absLA_C _ _ (bl h)]; simp only [a8, a9, a10]
  · rw [labA_D I i j hc hU (by omega), absLA_D _ _ (bh h)]

def lbl (I : AbsInst) (t : BigType) (i j : ℤ) : Colour × Arrow :=
  match t with
  | .LA => I.labA i j
  | .LB => let p := I.labA (I.K - i) (I.K - j); (p.1.swap, p.2)
  | .G7 => tget tG7 (I.tau i 8) (I.tau j 8)
  | .O7 => tget tO7 (I.tau i 8) (I.tau j 8)
  | t => tget (bigTmpl t) (I.tau i 4) (I.tau j 4)

theorem coord_split (V K : ℕ) (hK : 0 < K) (b : ℕ) (hb : b < V) (i : ℤ) (hi0 : 0 ≤ i)
    (hi : i < K ∨ (i = K ∧ b + 1 = V)) :
    max 0 (min ((V * K : ℕ) : ℤ) ((b : ℤ) * K + i)) = (b : ℤ) * K + i ∧
    min (((b : ℤ) * K + i) / (K : ℤ)) ((V : ℤ) - 1) = b := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hbV : (b : ℤ) + 1 ≤ V := by exact_mod_cast hb
  have hle : (b : ℤ) * K + i ≤ ((V * K : ℕ) : ℤ) := by
    push_cast
    rcases hi with h | ⟨h, _⟩ <;> nlinarith
  constructor
  · rw [min_eq_right hle, max_eq_right (by positivity)]
  · rcases hi with h | ⟨h, hV⟩
    · have : ((b : ℤ) * K + i) / K = b := by
        rw [add_comm, Int.add_mul_ediv_right _ _ hKz.ne', Int.ediv_eq_zero_of_lt hi0 h, zero_add]
      rw [this]; omega
    · subst h
      have : ((b : ℤ) * K + K) / K = b + 1 := by
        rw [show (b : ℤ) * K + K = (b + 1) * K by ring, Int.mul_ediv_cancel _ hKz.ne']
      rw [this]; omega

theorem gridPt_gen (I : AbsInst) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V) (i j : ℤ)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i < I.K ∨ (i = I.K ∧ bx + 1 = I.V))
    (hj : j < I.K ∨ (j = I.K ∧ by' + 1 = I.V)) :
    I.gridPt (bx * I.K + i) (by' * I.K + j) = lbl I (I.bigType (bx + 1) (by' + 1)) i j := by
  have hK : 0 < I.K := by unfold AbsInst.K AbsInst.U; positivity
  obtain ⟨hx1, hx2⟩ := coord_split I.V I.K hK bx hbx i hi0 hi
  obtain ⟨hy1, hy2⟩ := coord_split I.V I.K hK by' hby j hj0 hj
  unfold AbsInst.gridPt
  simp only [AbsInst.N] at *
  rw [hx1, hy1] at *
  simp only [hx2, hy2, add_sub_cancel_left]
  have e1 : ((bx : ℤ) + 1).toNat = bx + 1 := by omega
  have e2 : ((by' : ℤ) + 1).toNat = by' + 1 := by omega
  rw [e1, e2]
  generalize I.bigType (bx + 1) (by' + 1) = t
  cases t <;> rfl

theorem lbl_albl (I : AbsInst) (t : BigType) (i j : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K) (hj0 : 0 ≤ j)
    (hjK : j ≤ I.K) (he : i ≤ 1 ∨ (I.K : ℤ) - 1 ≤ i ∨ j ≤ 1 ∨ (I.K : ℤ) - 1 ≤ j) :
    lbl I t i j = albl t (hat I i) (hat I j) := by
  have t4i := tau_hat I 4 (Or.inl rfl) i hi0 hiK
  have t4j := tau_hat I 4 (Or.inl rfl) j hj0 hjK
  have t8i := tau_hat I 8 (Or.inr rfl) i hi0 hiK
  have t8j := tau_hat I 8 (Or.inr rfl) j hj0 hjK
  cases t <;> simp only [lbl, albl] <;> try rw [t4i, t4j]
  · rw [t8i, t8j]
  · rw [t8i, t8j]
  · exact labA_edge I i j hi0 hiK hj0 hjK he
  · rw [labA_edge I (I.K - i) (I.K - j) (by omega) (by omega) (by omega) (by omega) (by omega),
      hat_refl I i hi0 hiK, hat_refl I j hj0 hjK]

theorem hat_zero (I : AbsInst) : hat I 0 = 0 := by simp [hat]

theorem hat_top (I : AbsInst) (i : ℤ) (h : i + 1 = I.K) : hat I i ∈ hi := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  have := hat_spec I i
  simp only [hi, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem hat_K (I : AbsInst) : hat I I.K = 18 := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  have := hat_spec I I.K
  omega

theorem mem_allT (t : BigType) : t ∈ allT := by cases t <;> decide
theorem mem_fl (b : Bool) : b ∈ fl := by cases b <;> decide

theorem flag_and (p : Prop) [Decidable p] (b : Bool) (h : p → b = true) : (decide p && b) = decide p := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

theorem col1 (I : AbsInst) (y : ℕ) : Tcls (I.bigType 1 y) = 3 ∧ e2s (I.bigType 1 y) = true := by
  unfold AbsInst.bigType; split_ifs <;> simp_all [Tcls, e2s]

theorem col1B (I : AbsInst) (y : ℕ) (hy : 2 ≤ y) : Bcls (I.bigType 1 y) = 3 := by
  have : (1 : ℕ) ≠ y := by omega
  unfold AbsInst.bigType; simp [this, Bcls]

theorem colge2 (I : AbsInst) (x y : ℕ) (hx : 2 ≤ x) : e2s (I.bigType x y) = false := by
  unfold AbsInst.bigType; split_ifs <;> simp [e2s] <;> omega

theorem pos_eq (K : ℤ) (hK : 0 < K) (a b : ℕ) (u : ℤ) (h0 : 0 ≤ u) (h1 : u + 1 ≤ K)
    (h : (a : ℤ) * K + (u + 1) = b * K) : u + 1 = K := by
  have e : ((b : ℤ) - a) * K = u + 1 := by linarith
  rcases lt_trichotomy ((b : ℤ) - a) 1 with h2 | h2 | h2
  · have : ((b : ℤ) - a) * K ≤ 0 := by nlinarith
    linarith
  · rw [h2] at e; linarith
  · have : ((b : ℤ) - a) * K ≥ 2 * K := by nlinarith
    linarith

theorem zero_eq (K : ℤ) (hK : 0 < K) (a : ℕ) (u : ℤ) (h0 : 0 ≤ u) (h : (a : ℤ) * K + u = 0) :
    u = 0 ∧ a = 0 := by
  have ha : (0 : ℤ) ≤ (a : ℤ) * K := by positivity
  have hu : u = 0 := by linarith
  refine ⟨hu, ?_⟩
  rw [hu, add_zero] at h
  rcases mul_eq_zero.1 h with h' | h'
  · exact_mod_cast h'
  · omega

theorem neqN (K : ℤ) (hK : 0 < K) (a V : ℕ) (ha : a + 1 < V) (u : ℤ) (h0 : 0 ≤ u) (h1 : u + 1 ≤ K) :
    (a : ℤ) * K + (u + 1) ≠ V * K := by
  intro h
  have := pos_eq K hK a V u h0 h1 h
  have e : ((V : ℤ) - a) * K = K := by linarith
  have : ((V : ℤ) - a) = 1 := by
    have := mul_right_cancel₀ (ne_of_gt hK) (show ((V : ℤ) - a) * K = 1 * K by linarith)
    exact this
  omega

theorem seam (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 ≤ I.K) (hj : j + 1 ≤ I.K)
    (hs : (i + 1 = I.K ∧ bx + 1 < I.V) ∨ (j + 1 = I.K ∧ by' + 1 < I.V)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true := by
  obtain ⟨hK, hc, hU⟩ := Kc I
  have hN : ((I.N : ℕ) : ℤ) = (I.V : ℤ) * I.K := by simp [AbsInst.N]
  have hbxz : (bx : ℤ) + 1 ≤ I.V := by exact_mod_cast hbx
  have hbyz : (by' : ℤ) + 1 ≤ I.V := by exact_mod_cast hby
  have hK16 : (16 : ℤ) ≤ I.K := by omega
  have p1 : (0 : ℤ) ≤ (bx : ℤ) * I.K := by positivity
  have p2 : (0 : ℤ) ≤ (by' : ℤ) * I.K := by positivity
  have mono : ∀ (a b : ℕ) (u : ℤ), a + 1 ≤ b → 0 ≤ u → u + 1 ≤ I.K → (a : ℤ) * I.K + u + 1 ≤ b * I.K := by
    intro a b u hab hu hu2
    have : ((a : ℤ) + 1) * I.K ≤ (b : ℤ) * I.K :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by omega)
    nlinarith
  have hv := (seam_checks).1
  have hh := (seam_checks).2.1
  have hc' := (seam_checks).2.2.1
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq] at hv hh hc'
  by_cases hV : i + 1 = I.K ∧ bx + 1 < I.V
  · by_cases hH : j + 1 = I.K ∧ by' + 1 < I.V
    · -- corner of four big squares
      obtain ⟨hi1, hbx1⟩ := hV
      obtain ⟨hj1, hby1⟩ := hH
      have e1 : (bx : ℤ) * I.K + i + 1 = ((bx + 1 : ℕ) : ℤ) * I.K + 0 := by push_cast; linear_combination hi1
      have e2 : (by' : ℤ) * I.K + j + 1 = ((by' + 1 : ℕ) : ℤ) * I.K + 0 := by push_cast; linear_combination hj1
      rw [e1, e2, gridPt_gen I bx by' hbx hby i j hi0 hj0 (Or.inl (by omega)) (Or.inl (by omega)),
        gridPt_gen I bx (by' + 1) hbx hby1 i 0 hi0 le_rfl (Or.inl (by omega)) (Or.inl (by omega)),
        gridPt_gen I (bx + 1) by' hbx1 hby 0 j le_rfl hj0 (Or.inl (by omega)) (Or.inl (by omega)),
        gridPt_gen I (bx + 1) (by' + 1) hbx1 hby1 0 0 le_rfl le_rfl (Or.inl (by omega)) (Or.inl (by omega))]
      rw [lbl_albl I _ i j hi0 (by omega) hj0 (by omega) (Or.inr (Or.inl (by omega))),
        lbl_albl I _ i 0 hi0 (by omega) le_rfl (by omega) (Or.inr (Or.inr (Or.inl (by omega)))),
        lbl_albl I _ 0 j le_rfl (by omega) hj0 (by omega) (Or.inl (by omega)),
        lbl_albl I _ 0 0 le_rfl (by omega) le_rfl (by omega) (Or.inl (by omega)), hat_zero]
      have ha := hat_top I i hi1
      have hb := hat_top I j hj1
      have g1 := hc' _ ha _ hb (I.bigType (bx + 1) (by' + 1)) (mem_allT _)
      have g2 := hc' _ ha _ hb (I.bigType (bx + 1) (by' + 1 + 1)) (mem_allT _)
      have g3 := hc' _ ha _ hb (I.bigType (bx + 1 + 1) (by' + 1)) (mem_allT _)
      have g4 := hc' _ ha _ hb (I.bigType (bx + 1 + 1) (by' + 1 + 1)) (mem_allT _)
      rw [colge2 I _ _ (by omega)] at g3 g4
      simp only [Bool.false_eq_true, false_or] at g3 g4
      rw [g1.1.1, g2.1.2, g3.2.1, g4.2.2]
      have f1 : decide ((bx : ℤ) * I.K + i = 0) = false := decide_eq_false (by omega)
      have f2 : decide (((bx + 1 : ℕ) : ℤ) * I.K + 0 = I.N) = false := decide_eq_false (by
        have := neqN I.K (by omega) bx I.V hbx1 (I.K - 1) (by omega) (by omega)
        rw [hN]; push_cast; intro h; apply this; linarith)
      have f3 : decide ((by' : ℤ) * I.K + j = 0) = false := decide_eq_false (by omega)
      have f4 : decide (((by' + 1 : ℕ) : ℤ) * I.K + 0 = I.N) = false := decide_eq_false (by
        have := neqN I.K (by omega) by' I.V hby1 (I.K - 1) (by omega) (by omega)
        rw [hN]; push_cast; intro h; apply this; linarith)
      rw [f1, f2, f3, f4]
      exact (seam_checks).2.2.2
    · -- vertical seam
      obtain ⟨hi1, hbx1⟩ := hV
      have hj' : j + 1 < I.K ∨ (j + 1 = I.K ∧ by' + 1 = I.V) := by omega
      have e1 : (bx : ℤ) * I.K + i + 1 = ((bx + 1 : ℕ) : ℤ) * I.K + 0 := by push_cast; linear_combination hi1
      rw [e1, add_assoc ((by' : ℤ) * I.K) j 1,
        gridPt_gen I bx by' hbx hby i j hi0 hj0 (Or.inl (by omega)) (Or.inl (by omega)),
        gridPt_gen I bx by' hbx hby i (j + 1) hi0 (by omega) (Or.inl (by omega)) (by omega),
        gridPt_gen I (bx + 1) by' hbx1 hby 0 j le_rfl hj0 (Or.inl (by omega)) (Or.inl (by omega)),
        gridPt_gen I (bx + 1) by' hbx1 hby 0 (j + 1) le_rfl (by omega) (Or.inl (by omega)) (by omega)]
      rw [lbl_albl I _ i j hi0 (by omega) hj0 (by omega) (Or.inr (Or.inl (by omega))),
        lbl_albl I _ i (j + 1) hi0 (by omega) (by omega) (by omega) (Or.inr (Or.inl (by omega))),
        lbl_albl I _ 0 j le_rfl (by omega) hj0 (by omega) (Or.inl (by omega)),
        lbl_albl I _ 0 (j + 1) le_rfl (by omega) (by omega) (by omega) (Or.inl (by omega))]
      have agree := agreeH I hI (bx + 1) (by' + 1) (by omega) (by omega) (by omega) (by omega)
      have key := (hv _ (mem_allT (I.bigType (bx + 1) (by' + 1))) _
        (mem_allT (I.bigType (bx + 1 + 1) (by' + 1)))).resolve_left (by simpa using agree)
        _ (hat_top I i hi1) _ (hat_step I j hj0 hj) _ (mem_fl (decide ((by' : ℤ) * I.K + j = 0)))
        _ (mem_fl (decide ((by' : ℤ) * I.K + (j + 1) = I.N)))
      simp only at key
      rw [flag_and _ _ (fun h => by
            have : j = 0 := (zero_eq I.K (by omega) by' j hj0 h).1
            subst this; simp [hat_zero]),
          flag_and _ _ (fun h => by
            have : j + 1 = I.K := pos_eq I.K (by omega) by' I.V j hj0 hj (by rw [hN] at h; linarith)
            rw [this, hat_K]; rfl)] at key
      have f1 : decide ((bx : ℤ) * I.K + i = 0) = false := decide_eq_false (by omega)
      have f2 : decide (((bx + 1 : ℕ) : ℤ) * I.K + 0 = I.N) = false := decide_eq_false (by
        have := neqN I.K (by omega) bx I.V hbx1 (I.K - 1) (by omega) (by omega)
        rw [hN]; push_cast; intro h; apply this; linarith)
      rw [f1, f2]
      exact key
  · -- horizontal seam
    have hH : j + 1 = I.K ∧ by' + 1 < I.V := hs.resolve_left hV
    obtain ⟨hj1, hby1⟩ := hH
    have hi' : i + 1 < I.K ∨ (i + 1 = I.K ∧ bx + 1 = I.V) := by omega
    have e2 : (by' : ℤ) * I.K + j + 1 = ((by' + 1 : ℕ) : ℤ) * I.K + 0 := by push_cast; linear_combination hj1
    rw [e2, add_assoc ((bx : ℤ) * I.K) i 1,
      gridPt_gen I bx by' hbx hby i j hi0 hj0 (Or.inl (by omega)) (Or.inl (by omega)),
      gridPt_gen I bx (by' + 1) hbx hby1 i 0 hi0 le_rfl (Or.inl (by omega)) (Or.inl (by omega)),
      gridPt_gen I bx by' hbx hby (i + 1) j (by omega) hj0 (by omega) (Or.inl (by omega)),
      gridPt_gen I bx (by' + 1) hbx hby1 (i + 1) 0 (by omega) le_rfl (by omega) (Or.inl (by omega))]
    rw [lbl_albl I _ i j hi0 (by omega) hj0 (by omega) (Or.inr (Or.inr (Or.inr (by omega)))),
      lbl_albl I _ i 0 hi0 (by omega) le_rfl (by omega) (Or.inr (Or.inr (Or.inl (by omega)))),
      lbl_albl I _ (i + 1) j (by omega) (by omega) hj0 (by omega) (Or.inr (Or.inr (Or.inr (by omega)))),
      lbl_albl I _ (i + 1) 0 (by omega) (by omega) le_rfl (by omega) (Or.inr (Or.inr (Or.inl (by omega)))),
      hat_zero]
    have agree := agreeV I hI (bx + 1) (by' + 1) (by omega) (by omega)
    have key := (hh _ (mem_allT (I.bigType (bx + 1) (by' + 1))) _
      (mem_allT (I.bigType (bx + 1) (by' + 1 + 1)))).resolve_left (by simpa using agree)
      _ (hat_top I j hj1) _ (hat_step I i hi0 hi) _ (mem_fl (decide ((bx : ℤ) * I.K + i = 0)))
      _ (mem_fl (decide ((bx : ℤ) * I.K + (i + 1) = I.N)))
    simp only at key
    rw [flag_and _ _ (fun h => by
          obtain ⟨hi00, hb0⟩ := zero_eq I.K (by omega) bx i hi0 h
          subst hi00 hb0
          simp [hat_zero, (col1 I (by' + 1)).2, (col1 I (by' + 1 + 1)).2]),
        flag_and _ _ (fun h => by
          have : i + 1 = I.K := pos_eq I.K (by omega) bx I.V i hi0 hi (by rw [hN] at h; linarith)
          rw [this, hat_K]; rfl)] at key
    have f3 : decide ((by' : ℤ) * I.K + j = 0) = false := decide_eq_false (by omega)
    have f4 : decide (((by' + 1 : ℕ) : ℤ) * I.K + 0 = I.N) = false := decide_eq_false (by
      have := neqN I.K (by omega) by' I.V hby1 (I.K - 1) (by omega) (by omega)
      rw [hN]; push_cast; intro h; apply this; linarith)
    rw [f3, f4]
    exact key

end SeamPf
end NetworkEquilibriumCLS.LinearNash.FGHS22

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 ≤ I.K) (hj : j + 1 ≤ I.K)
    (hs : (i + 1 = I.K ∧ bx + 1 < I.V) ∨ (j + 1 = I.K ∧ by' + 1 < I.V))
    (hR : ¬ I.CellInRegion (bx * I.K + i) (by' * I.K + j)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true :=
  SeamPf.seam I hI bx by' hbx hby i j hi0 hj0 hi hj hs
