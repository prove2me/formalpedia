-- Prove2me | solution 1 for PlugInRisk.vdvw_2_7_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:31:49.716958+00:00
-- url     : https://prove2.me/submissions/89ae4838-b1dc-4c17-b0da-0334fb6401a5

import Mathlib

private lemma nat_add_one_le_three_pow (n : ℕ) : n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc n + 1 + 1 ≤ 3 * (n + 1) := by omega
      _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 1) := by rw [pow_succ']

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ T : Finset (ℝ → ℝ), (T.card : ℝ) ≤ Real.exp (C / min δ 1) ∧
        ∀ φ : ℝ → ℝ, LipschitzOnWith 1 φ (Set.Icc (-1) 1) →
          (∀ t ∈ Set.Icc (-1 : ℝ) 1, |φ t| ≤ 1) →
          ∃ φ' ∈ T, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |φ t - φ' t| ≤ δ := by
  refine ⟨20, by norm_num, fun δ hδ => ?_⟩
  classical
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨{fun _ => (0 : ℝ)}, ?_, fun φ _ hbnd => ⟨fun _ => 0, by simp, fun t ht => ?_⟩⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_exp (div_nonneg (by norm_num) (le_min hδ.le zero_le_one))
    · simpa using (hbnd t ht).trans hδ1
  · have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
    have hmin_eq : min δ 1 = δ := min_eq_left hδ_lt1.le
    rw [hmin_eq]
    set m : ℕ := ⌈4 / δ⌉₊
    have h4δ_gt4 : 4 < 4 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
    have hm_ge5 : 5 ≤ m := by
      by_contra hm_lt
      have hm_le4 : m ≤ 4 := by omega
      have hle : 4 / δ ≤ (m : ℝ) := Nat.le_ceil _
      have hm_r : (m : ℝ) ≤ 4 := by exact_mod_cast hm_le4
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_le_ceil : 4 / δ ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt_add : (m : ℝ) < 4 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm_lt_5δ : (m : ℝ) < 5 / δ := by
      have h1δ : 1 < 1 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
      have h41 : 4 / δ + 1 / δ = 5 / δ := by ring
      linarith
    let h : ℝ := 2 / (m : ℝ)
    have hh_pos : 0 < h := div_pos two_pos hm_pos
    have h2h_le : 2 * h ≤ δ := by
      have h4le : 4 ≤ δ * (m : ℝ) := (div_le_iff₀ hδ).mp hm_le_ceil |>.trans_eq (mul_comm _ _)
      dsimp [h]
      rw [show 2 * (2 / (m : ℝ)) = 4 / (m : ℝ) by ring, div_le_iff₀ hm_pos]
      exact h4le
    let x : ℕ → ℝ := fun k => -1 + (k : ℝ) * h
    have hx_mem : ∀ k : ℕ, k < m → x k ∈ Set.Icc (-1 : ℝ) 1 := fun k hk => by
      dsimp [x]
      have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.le
      have hkh : (k : ℝ) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hkm hh_pos.le
      have hmh : (m : ℝ) * h = 2 := by dsimp [h]; field_simp [hm_pos.ne']
      exact ⟨by linarith, by linarith⟩
    let idx : ℝ → ℕ := fun t => min (m - 1) ⌊(t + 1) / h⌋₊
    have hidx_lt : ∀ t : ℝ, idx t < m := fun t => by
      dsimp [idx]
      have hle : min (m - 1) ⌊(t + 1) / h⌋₊ ≤ m - 1 := min_le_left _ _
      omega
    have hidx_dist : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |t - x (idx t)| ≤ h := fun t ht => by
      by_cases hfl : ⌊(t + 1) / h⌋₊ ≤ m - 1
      · have hidx_eq : idx t = ⌊(t + 1) / h⌋₊ := min_eq_right hfl
        rw [hidx_eq]
        have hpos_arg : 0 ≤ (t + 1) / h := div_nonneg (by linarith [ht.1]) hh_pos.le
        have hfl_le : (⌊(t + 1) / h⌋₊ : ℝ) ≤ (t + 1) / h := Nat.floor_le hpos_arg
        have hlt_fl : (t + 1) / h < (⌊(t + 1) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (⌊(t + 1) / h⌋₊ : ℝ) * h ≤ t + 1 := (le_div_iff₀ hh_pos).mp hfl_le
        have h2 : t + 1 < ((⌊(t + 1) / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp hlt_fl
        dsimp [x]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm_le_fl : m ≤ ⌊(t + 1) / h⌋₊ := by omega
        have hidx_eq : idx t = m - 1 := min_eq_left (by omega)
        rw [hidx_eq]
        have hpos_arg : 0 ≤ (t + 1) / h := div_nonneg (by linarith [ht.1]) hh_pos.le
        have hm_le_div : (m : ℝ) ≤ (t + 1) / h := Nat.le_floor_iff hpos_arg |>.mp hm_le_fl
        have h2_le : 2 ≤ t + 1 := by
          have h1 := (le_div_iff₀ hh_pos).mp hm_le_div
          have hmh : (m : ℝ) * h = 2 := by dsimp [h]; field_simp [hm_pos.ne']
          linarith
        have ht1 : t = 1 := le_antisymm ht.2 (by linarith)
        have hxm : x (m - 1) = 1 - h := by
          dsimp [x, h]
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          field_simp [hm_pos.ne']
          ring
        rw [ht1, hxm, show (1 : ℝ) - (1 - h) = h by ring, abs_of_pos hh_pos]
    let seq : Fin (m + 1) → (Fin m → Fin 3) → ℕ → ℤ := fun a₀ step =>
      Nat.rec (a₀.1 : ℤ) (fun k acc => acc + if hk : k < m then ((step ⟨k, hk⟩).1 : ℤ) - 1 else 0)
    let decode : Fin (m + 1) × (Fin m → Fin 3) → ℝ → ℝ := fun p t =>
      -1 + (Int.cast (seq p.1 p.2 (idx t)) : ℝ) * h
    let T : Finset (ℝ → ℝ) := (Finset.univ : Finset (Fin (m + 1) × (Fin m → Fin 3))).image decode
    refine ⟨T, ?_, fun φ hLip hbnd => ?_⟩
    · have hcard1 : (T.card : ℝ) ≤ ((m + 1) * 3 ^ m : ℕ) := by
        have hle : T.card ≤ (Finset.univ : Finset (Fin (m + 1) × (Fin m → Fin 3))).card :=
          Finset.card_image_le
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at hle
        exact_mod_cast hle
      have hcard2 : (T.card : ℝ) ≤ (3 : ℝ) ^ (2 * m) := by
        refine hcard1.trans ?_
        have hpow_le : (m + 1) * 3 ^ m ≤ 3 ^ (2 * m) := by
          calc (m + 1) * 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul_right _ (nat_add_one_le_three_pow m)
            _ = 3 ^ (2 * m) := by rw [← pow_add, two_mul]
        exact_mod_cast hpow_le
      have h3le : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.add_one_le_exp (2 : ℝ)
        linarith
      have h3pow : (3 : ℝ) ^ (2 * m) ≤ Real.exp (4 * (m : ℝ)) := by
        calc (3 : ℝ) ^ (2 * m) ≤ (Real.exp 2) ^ (2 * m) :=
              pow_le_pow_left₀ (by norm_num) h3le (2 * m)
          _ = Real.exp (((2 * m : ℕ) : ℝ) * 2) := (Real.exp_nat_mul 2 (2 * m)).symm
          _ = Real.exp (4 * (m : ℝ)) := by push_cast; ring_nf
      have h4m_le : 4 * (m : ℝ) ≤ 20 / δ := by
        have h45 : 4 * (5 / δ) = 20 / δ := by ring
        linarith
      exact hcard2.trans (h3pow.trans (Real.exp_le_exp.mpr h4m_le))
    · let a : ℕ → ℤ := fun k => ⌊(φ (x k) + 1) / h⌋
      have ha0_nn : 0 ≤ a 0 := by
        refine Int.floor_nonneg.mpr (div_nonneg ?_ hh_pos.le)
        have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := hx_mem 0 (by omega)
        linarith [(abs_le.mp (hbnd (x 0) hx0)).1]
      have ha0_le : a 0 ≤ (m : ℤ) := by
        have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := hx_mem 0 (by omega)
        have hup : (φ (x 0) + 1) / h ≤ (m : ℝ) := by
          have hφ1 : φ (x 0) + 1 ≤ 2 := by linarith [(abs_le.mp (hbnd (x 0) hx0)).2]
          have hdiv : (φ (x 0) + 1) / h ≤ 2 / h := div_le_div_of_nonneg_right hφ1 hh_pos.le
          have h2h_eq : 2 / h = (m : ℝ) := by dsimp [h]; field_simp [hm_pos.ne']
          linarith
        have hfl_r : ((a 0 : ℤ) : ℝ) ≤ (m : ℝ) := (Int.floor_le _).trans hup
        exact_mod_cast hfl_r
      let a₀ : Fin (m + 1) := ⟨(a 0).toNat, by omega⟩
      have ha_step : ∀ k : ℕ, k + 1 < m → -1 ≤ a (k + 1) - a k ∧ a (k + 1) - a k ≤ 1 := by
        intro k hk1
        have hxk : x k ∈ Set.Icc (-1 : ℝ) 1 := hx_mem k (by omega)
        have hxk1 : x (k + 1) ∈ Set.Icc (-1 : ℝ) 1 := hx_mem (k + 1) hk1
        have hdiff_x : |x (k + 1) - x k| = h := by
          dsimp [x]
          rw [show -1 + ((k + 1 : ℕ) : ℝ) * h - (-1 + (k : ℝ) * h) = h by push_cast; ring,
            abs_of_pos hh_pos]
        have hlip_k : |φ (x (k + 1)) - φ (x k)| ≤ h := by
          have hd := hLip.dist_le_mul (x (k + 1)) hxk1 (x k) hxk
          simpa [Real.dist_eq, hdiff_x] using hd
        have hd_div : |(φ (x (k + 1)) + 1) / h - (φ (x k) + 1) / h| ≤ 1 := by
          rw [show (φ (x (k + 1)) + 1) / h - (φ (x k) + 1) / h = (φ (x (k + 1)) - φ (x k)) / h by ring,
            abs_div, abs_of_pos hh_pos, div_le_one hh_pos]
          exact hlip_k
        have hd_pair := abs_le.mp hd_div
        have hfl1 : ((a (k + 1) : ℤ) : ℝ) ≤ (φ (x (k + 1)) + 1) / h := Int.floor_le _
        have hfl2 : (φ (x k) + 1) / h < ((a k : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have hfl3 : ((a k : ℤ) : ℝ) ≤ (φ (x k) + 1) / h := Int.floor_le _
        have hfl4 : (φ (x (k + 1)) + 1) / h < ((a (k + 1) : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have hlt_up : (a (k + 1) : ℝ) < (a k : ℝ) + 2 := by linarith
        have hlt_dn : (a k : ℝ) < (a (k + 1) : ℝ) + 2 := by linarith
        have hlt_up_z : a (k + 1) < a k + 2 := by exact_mod_cast hlt_up
        have hlt_dn_z : a k < a (k + 1) + 2 := by exact_mod_cast hlt_dn
        omega
      let step : Fin m → Fin 3 := fun k =>
        if hk : k.1 + 1 < m then ⟨(a (k.1 + 1) - a k.1 + 1).toNat, by
          have hs := ha_step k.1 hk
          omega⟩
        else ⟨1, by omega⟩
      have hseq_eq : ∀ k : ℕ, k < m → seq a₀ step k = a k := by
        intro k
        induction k with
        | zero =>
          intro _
          dsimp [seq, a₀]
          omega
        | succ k ih =>
          intro hk1
          have hkm : k < m := by omega
          have ih' := ih hkm
          have hrec : seq a₀ step (k + 1) =
              seq a₀ step k + if hk : k < m then ((step ⟨k, hk⟩).1 : ℤ) - 1 else 0 := rfl
          rw [hrec, ih', dif_pos hkm]
          have hst : ((step ⟨k, hkm⟩).1 : ℤ) = a (k + 1) - a k + 1 := by
            dsimp [step]
            rw [dif_pos hk1]
            have hs := ha_step k hk1
            dsimp only
            rw [Int.ofNat_toNat, max_eq_left (by omega)]
          rw [hst]
          ring
      refine ⟨decode (a₀, step), Finset.mem_image.mpr ⟨(a₀, step), Finset.mem_univ _, rfl⟩, ?_⟩
      intro t ht
      have hk_lt : idx t < m := hidx_lt t
      have hx_idx : x (idx t) ∈ Set.Icc (-1 : ℝ) 1 := hx_mem (idx t) hk_lt
      have hdec_eq : decode (a₀, step) t = -1 + (a (idx t) : ℝ) * h := by
        dsimp [decode]
        rw [hseq_eq (idx t) hk_lt]
      have hquant : |φ (x (idx t)) - decode (a₀, step) t| ≤ h := by
        rw [hdec_eq]
        have hfl_le : ((a (idx t) : ℤ) : ℝ) ≤ (φ (x (idx t)) + 1) / h := Int.floor_le _
        have hlt_fl : (φ (x (idx t)) + 1) / h < ((a (idx t) : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : (a (idx t) : ℝ) * h ≤ φ (x (idx t)) + 1 := (le_div_iff₀ hh_pos).mp hfl_le
        have h2 : φ (x (idx t)) + 1 < ((a (idx t) : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp hlt_fl
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hlip_t : |φ t - φ (x (idx t))| ≤ h := by
        have hd := hLip.dist_le_mul t ht (x (idx t)) hx_idx
        have hdist : |t - x (idx t)| ≤ h := hidx_dist t ht
        have hle1 : |φ t - φ (x (idx t))| ≤ |t - x (idx t)| := by
          simpa [Real.dist_eq] using hd
        exact hle1.trans hdist
      calc |φ t - decode (a₀, step) t|
          = |(φ t - φ (x (idx t))) + (φ (x (idx t)) - decode (a₀, step) t)| := by ring_nf
        _ ≤ |φ t - φ (x (idx t))| + |φ (x (idx t)) - decode (a₀, step) t| := abs_add_le _ _
        _ ≤ h + h := add_le_add hlip_t hquant
        _ ≤ δ := by linarith
