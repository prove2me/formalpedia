-- Prove2me | solution 1 for PLCMarkets.Rationality.exists_rational_equilibrium_polyBits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:01.798319+00:00
-- url     : https://prove2.me/submissions/3e77bd7a-21e9-4019-96ff-2bb83d225f3d

import Mathlib
import Definitions.hex_06.hex_c9.Def_PLCMarkets_Rationality_EncodingSize
import Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces
import Theorems.hex_42.hex_3a.Thm_PLCMarkets_Rationality_LP_exists_rat_point_bitSize
import Theorems.hex_d2.hex_b8.Thm_PLCMarkets_Rationality_PLConcave_eval_sub_le_of_supergrad
import Theorems.hex_41.hex_cb.Thm_PLCMarkets_Rationality_PLConcave_eventually_right_gain
import Theorems.hex_aa.hex_9b.Thm_PLCMarkets_Rationality_PLConcave_eventually_left_loss
import Theorems.hex_19.hex_a7.Thm_PLCMarkets_Rationality_PLConcave_pslope_le_of_up_down

namespace PLCMarkets.Rationality.MainAux
open PLCMarkets.Rationality
open Filter Topology

variable {n g : ℕ}
/-- `q` becomes an integer of absolute value at most `H` after multiplication by `D`. -/
def Good (D H : ℕ) (q : ℚ) : Prop := ∃ k : ℤ, (D : ℚ) * q = k ∧ |k| ≤ H

lemma den_le_two_pow_bitSize (q : ℚ) : q.den ≤ 2 ^ bitSize q := by
  have h1 : q.den < 2 ^ Nat.size q.den := Nat.lt_size_self _
  have h2 : 2 ^ Nat.size q.den ≤ 2 ^ bitSize q :=
    Nat.pow_le_pow_right (by norm_num) (by unfold bitSize; omega)
  omega

lemma natAbs_num_le_two_pow_bitSize (q : ℚ) : q.num.natAbs ≤ 2 ^ bitSize q := by
  have h1 : q.num.natAbs < 2 ^ Nat.size q.num.natAbs := Nat.lt_size_self _
  have h2 : 2 ^ Nat.size q.num.natAbs ≤ 2 ^ bitSize q :=
    Nat.pow_le_pow_right (by norm_num) (by unfold bitSize; omega)
  omega

lemma exists_int_of_dvd {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    ∃ k : ℤ, (D : ℚ) * q = k ∧ |k| ≤ (D : ℤ) * (q.num.natAbs : ℤ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * q.num, ?_, ?_⟩
  · rw [hc]; push_cast
    have := Rat.mul_den_eq_num q
    calc (q.den : ℚ) * c * q = c * (q * q.den) := by ring
      _ = c * q.num := by rw [this]
  · have hcD : (c : ℤ) ≤ (D : ℤ) := by
      have : c ≤ q.den * c := Nat.le_mul_of_pos_left c q.den_pos
      rw [hc]; exact_mod_cast this
    rw [abs_mul, Int.natCast_natAbs]
    have : |(c : ℤ)| = c := abs_of_nonneg (by positivity)
    rw [this]
    exact mul_le_mul_of_nonneg_right hcD (abs_nonneg _)

lemma list_sum_int {D : ℕ} : ∀ (L : List ℚ), (∀ q ∈ L, q.den ∣ D) →
    ∃ k : ℤ, (D : ℚ) * L.sum = k ∧
      |k| ≤ (D : ℤ) * (((L.map fun q => q.num.natAbs).sum : ℕ) : ℤ)
  | [], _ => ⟨0, by simp, by simp⟩
  | q :: L, h => by
    obtain ⟨k1, hk1, hb1⟩ := exists_int_of_dvd (h q (by simp))
    obtain ⟨k2, hk2, hb2⟩ := list_sum_int L (fun r hr => h r (by simp [hr]))
    refine ⟨k1 + k2, ?_, ?_⟩
    · simp [List.sum_cons, mul_add, hk1, hk2]
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [mul_add]
      linarith [abs_add_le k1 k2]

lemma list_sum_le_two_pow : ∀ L : List ℕ, L.sum + 1 ≤ 2 ^ (L.map Nat.size).sum
  | [] => by simp
  | a :: L => by
    have ha : a < 2 ^ Nat.size a := Nat.lt_size_self a
    have := list_sum_le_two_pow L
    simp only [List.sum_cons, List.map_cons, pow_add]
    calc a + L.sum + 1 ≤ (a + 1) * (L.sum + 1) := by
          have := Nat.zero_le (a * L.sum); simp only [add_mul, mul_add, mul_one, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul ha this

lemma list_prod_le {α : Type} (L : List α) (u v : α → ℕ) (h : ∀ x ∈ L, u x ≤ 2 ^ v x) :
    (L.map u).prod ≤ 2 ^ (L.map v).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Product of the denominators of the data of a piecewise-linear concave function. -/
def fden (f : PLConcave) : ℕ := (f.segs.map (fun s => s.1.den * s.2.den)).prod * f.tail.den

/-- Product of all denominators of the data of a market. -/
def mden {n g : ℕ} (M : FisherMarket n g) : ℕ :=
  (∏ i, (M.budget i).den) * ∏ i, ∏ j, fden (M.util i j)

lemma fden_pos (f : PLConcave) : 0 < fden f := by
  unfold fden
  refine Nat.mul_pos (List.prod_pos ?_) f.tail.den_pos
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨s, -, rfl⟩ := ha
  exact Nat.mul_pos s.1.den_pos s.2.den_pos

lemma fden_le (f : PLConcave) : fden f ≤ 2 ^ f.encodingSize := by
  unfold fden PLConcave.encodingSize
  have h1 := list_prod_le f.segs (fun s => s.1.den * s.2.den)
    (fun s => bitSize s.1 + bitSize s.2) (fun s _ => by
      rw [pow_add]; exact Nat.mul_le_mul (den_le_two_pow_bitSize _) (den_le_two_pow_bitSize _))
  have h2 := den_le_two_pow_bitSize f.tail
  calc _ ≤ 2 ^ (f.segs.map (fun s => bitSize s.1 + bitSize s.2)).sum * 2 ^ bitSize f.tail :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ ((f.segs.map (fun s => bitSize s.1 + bitSize s.2)).sum + bitSize f.tail) := by
        rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma mden_pos {n g : ℕ} (M : FisherMarket n g) : 0 < mden M := by
  unfold mden
  exact Nat.mul_pos (Finset.prod_pos fun i _ => (M.budget i).den_pos)
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => fden_pos _)

lemma mden_le {n g : ℕ} (M : FisherMarket n g) : mden M ≤ 2 ^ M.encodingSize := by
  unfold mden FisherMarket.encodingSize
  have h1 : ∏ i, (M.budget i).den ≤ 2 ^ ∑ i, bitSize (M.budget i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun i _ => den_le_two_pow_bitSize _
  have h2 : ∏ i, ∏ j, fden (M.util i j) ≤ 2 ^ ∑ i, ∑ j, (M.util i j).encodingSize := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun j _ => fden_le _
  calc _ ≤ (2 ^ ∑ i, bitSize (M.budget i)) * 2 ^ (∑ i, ∑ j, (M.util i j).encodingSize) :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ ((∑ i, bitSize (M.budget i)) + ∑ i, ∑ j, (M.util i j).encodingSize) := by
        rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma fden_dvd_mden {n g : ℕ} (M : FisherMarket n g) (i : Fin n) (j : Fin g) :
    fden (M.util i j) ∣ mden M := by
  unfold mden
  exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, fden (M.util i j)) (Finset.mem_univ i))) _

lemma enc_le {n g : ℕ} (M : FisherMarket n g) (i : Fin n) (j : Fin g) :
    (M.util i j).encodingSize ≤ M.encodingSize := by
  unfold FisherMarket.encodingSize
  have h1 : (M.util i j).encodingSize ≤ ∑ j, (M.util i j).encodingSize :=
    Finset.single_le_sum (f := fun j => (M.util i j).encodingSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h2 : ∑ j, (M.util i j).encodingSize ≤ ∑ i, ∑ j, (M.util i j).encodingSize :=
    Finset.single_le_sum (f := fun i => ∑ j, (M.util i j).encodingSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

lemma seg_bits_le (f : PLConcave) (s : ℚ × ℚ) (hs : s ∈ f.segs) :
    bitSize s.1 + bitSize s.2 ≤ f.encodingSize := by
  unfold PLConcave.encodingSize
  have : bitSize s.1 + bitSize s.2 ≤ (f.segs.map (fun s => bitSize s.1 + bitSize s.2)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  omega

lemma seg_dvd (f : PLConcave) (s : ℚ × ℚ) (hs : s ∈ f.segs) :
    s.1.den ∣ fden f ∧ s.2.den ∣ fden f := by
  have h : s.1.den * s.2.den ∣ fden f := by
    unfold fden
    exact Dvd.dvd.mul_right (List.dvd_prod
      (List.mem_map_of_mem (f := fun s : ℚ × ℚ => s.1.den * s.2.den) hs)) _
  exact ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩

lemma good_of {D S : ℕ} {q : ℚ} (hd : q.den ∣ D) (hD : D ≤ 2 ^ S) (hq : bitSize q ≤ S) :
    Good D (4 ^ S) q := by
  obtain ⟨k, hk, hb⟩ := exists_int_of_dvd hd
  refine ⟨k, hk, hb.trans ?_⟩
  have hn : q.num.natAbs ≤ 2 ^ S :=
    (natAbs_num_le_two_pow_bitSize q).trans (Nat.pow_le_pow_right (by norm_num) hq)
  have : D * q.num.natAbs ≤ 4 ^ S := by
    calc D * q.num.natAbs ≤ 2 ^ S * 2 ^ S := Nat.mul_le_mul hD hn
      _ = 4 ^ S := by rw [← mul_pow]; norm_num
  exact_mod_cast this

theorem market_scale {n g : ℕ} (M : FisherMarket n g) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ M.encodingSize ∧
      (∀ i, Good D (4 ^ M.encodingSize) (M.budget i)) ∧
      (∀ i j σ, Good D (4 ^ M.encodingSize) ((M.util i j).pslope σ)) ∧
      (∀ i j k, Good D (4 ^ M.encodingSize) ((M.util i j).brk k)) := by
  refine ⟨mden M, mden_pos M, mden_le M, ?_, ?_, ?_⟩
  · intro i
    refine good_of ?_ (mden_le M) ?_
    · unfold mden
      exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun i => (M.budget i).den)
        (Finset.mem_univ i)) _
    · unfold FisherMarket.encodingSize
      have : bitSize (M.budget i) ≤ ∑ i, bitSize (M.budget i) :=
        Finset.single_le_sum (f := fun i => bitSize (M.budget i)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
  · intro i j σ
    have hfd := fden_dvd_mden M i j
    have henc := enc_le M i j
    cases σ with
    | none =>
      refine good_of ?_ (mden_le M) ?_
      · exact (show (M.util i j).tail.den ∣ fden (M.util i j) from
          Dvd.intro_left _ rfl).trans hfd
      · have : bitSize (M.util i j).tail ≤ (M.util i j).encodingSize := by
          unfold PLConcave.encodingSize; omega
        exact this.trans henc
    | some k =>
      have hmem : (M.util i j).segs.get k ∈ (M.util i j).segs := List.get_mem _ _
      refine good_of ?_ (mden_le M) ?_
      · exact (seg_dvd _ _ hmem).1.trans hfd
      · have := seg_bits_le _ _ hmem
        show bitSize ((M.util i j).segs.get k).1 ≤ _
        omega
  · intro i j k
    set f := M.util i j with hf
    have hfd := fden_dvd_mden M i j
    have henc := enc_le M i j
    obtain ⟨z, hz, hb⟩ := list_sum_int (D := mden M) ((f.segs.take k).map Prod.snd) (by
      intro q hq
      simp only [List.mem_map] at hq
      obtain ⟨s, hs, rfl⟩ := hq
      exact (seg_dvd f s (List.mem_of_mem_take hs)).2.trans hfd)
    refine ⟨z, hz, hb.trans ?_⟩
    -- bound the sum of numerators
    set L' := f.segs.map (fun s => s.2.num.natAbs) with hL'
    have hmap : (((f.segs.take k).map Prod.snd).map fun q => q.num.natAbs) = L'.take k := by
      rw [hL', List.map_map, List.map_take]; rfl
    have htake : (L'.take k).sum ≤ L'.sum := by
      have := List.sum_take_add_sum_drop L' k; omega
    have hL1 := list_sum_le_two_pow L'
    have hsz : (L'.map Nat.size).sum ≤ f.encodingSize := by
      have h1 : (L'.map Nat.size).sum ≤
          (f.segs.map (fun s => bitSize s.1 + bitSize s.2)).sum := by
        rw [hL', List.map_map]
        apply List.sum_le_sum
        intro s _
        show Nat.size s.2.num.natAbs ≤ bitSize s.1 + bitSize s.2
        unfold bitSize; omega
      unfold PLConcave.encodingSize; omega
    have hL2 : L'.sum ≤ 2 ^ M.encodingSize := by
      have : 2 ^ (L'.map Nat.size).sum ≤ 2 ^ M.encodingSize :=
        Nat.pow_le_pow_right (by norm_num) (hsz.trans henc)
      omega
    have hfin : mden M * (L'.take k).sum ≤ 4 ^ M.encodingSize := by
      calc mden M * (L'.take k).sum ≤ 2 ^ M.encodingSize * 2 ^ M.encodingSize :=
            Nat.mul_le_mul (mden_le M) (htake.trans hL2)
        _ = 4 ^ M.encodingSize := by rw [← mul_pow]; norm_num
    rw [hmap]
    exact_mod_cast hfin


theorem pslope_nonneg (f : PLConcave) (σ : Option (Fin f.segs.length)) : 0 ≤ f.pslope σ := by
  cases σ with
  | none => exact f.tail_nonneg
  | some k => exact f.slope_nonneg _ (List.get_mem _ _)

theorem brk_nonneg (f : PLConcave) (k : ℕ) : 0 ≤ f.brk k := by
  unfold PLConcave.brk
  apply List.sum_nonneg
  intro a ha
  rcases List.mem_map.1 ha with ⟨s, hs, rfl⟩
  exact (f.amount_pos s (List.mem_of_mem_take hs)).le

theorem pos_of_isDown (f : PLConcave) (x : ℝ) (σ : Option (Fin f.segs.length))
    (h : f.IsDown x σ) : 0 < x := by
  cases σ with
  | none =>
    have := brk_nonneg f f.segs.length
    exact lt_of_le_of_lt (by exact_mod_cast this) h
  | some k =>
    have := brk_nonneg f k
    exact lt_of_le_of_lt (by exact_mod_cast this) h

theorem utility_sub (M : FisherMarket n g) (i : Fin n) (x y : Fin g → ℝ) :
    M.utility i y - M.utility i x =
      ∑ j, ((M.util i j).eval (y j) - (M.util i j).eval (x j)) := by
  simp [FisherMarket.utility, Finset.sum_sub_distrib]

theorem sum_mul_update (p x : Fin g → ℝ) (j : Fin g) (v : ℝ) :
    ∑ k, p k * Function.update x j v k = ∑ k, p k * x k + p j * (v - x j) := by
  have : ∀ k, p k * Function.update x j v k =
      p k * x k + (if k = j then p j * (v - x j) else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem utility_update (M : FisherMarket n g) (i : Fin n) (x : Fin g → ℝ) (j : Fin g) (v : ℝ) :
    M.utility i (Function.update x j v) - M.utility i x =
      (M.util i j).eval v - (M.util i j).eval (x j) := by
  rw [utility_sub, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem utility_update2 (M : FisherMarket n g) (i : Fin n) (x : Fin g → ℝ) (j j' : Fin g)
    (hjj : j ≠ j') (v v' : ℝ) :
    M.utility i (Function.update (Function.update x j v) j' v') - M.utility i x =
      ((M.util i j).eval v - (M.util i j).eval (x j)) +
        ((M.util i j').eval v' - (M.util i j').eval (x j')) := by
  rw [utility_sub, Finset.sum_eq_add j j' hjj]
  · simp [Function.update_of_ne hjj]
  · intro c _ hc
    simp [Function.update_of_ne hc.1, Function.update_of_ne hc.2]
  · simp
  · simp

theorem exists_small {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → P ε := by
  rcases (mem_nhdsGT_iff_exists_Ioo_subset).1 h with ⟨u, hu, hsub⟩
  exact ⟨u, hu, fun ε h1 h2 => hsub ⟨h1, h2⟩⟩

/-- Necessity, one good: a not-full piece of good `j` has slope `≤ 0` if good `j` is free or the
buyer has money left. -/
theorem nec_up (M : FisherMarket n g) (p : Fin g → ℝ) (i : Fin n) (xi : Fin g → ℝ)
    (hopt : M.IsOptimalBundle p i xi) (hp : ∀ j, 0 ≤ p j) (j : Fin g)
    (σ : Option (Fin (M.util i j).segs.length)) (hup : (M.util i j).IsUp (xi j) σ)
    (hslack : p j = 0 ∨ ∑ k, p k * xi k < M.budget i) :
    ((M.util i j).pslope σ : ℝ) ≤ 0 := by
  obtain ⟨hx0, hxb, hxopt⟩ := hopt
  by_contra hc
  push Not at hc
  obtain ⟨δ, hδ, hδP⟩ := exists_small
    ((M.util i j).eventually_right_gain (xi j) (hx0 j) σ hup)
  -- slack
  set s : ℝ := (M.budget i : ℝ) - ∑ k, p k * xi k
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  -- choose ε
  obtain ⟨ε, hε0, hεδ, hεb⟩ : ∃ ε, 0 < ε ∧ ε < δ ∧ p j * ε ≤ s := by
    rcases hslack with h0 | h1
    · exact ⟨δ / 2, by positivity, by linarith, by rw [h0]; simpa using hs0⟩
    · have hs : 0 < s := by simp only [s]; linarith
      refine ⟨min (δ / 2) (s / (p j + 1)), lt_min (by linarith) (div_pos hs (by linarith [hp j])), by
        have := min_le_left (δ / 2) (s / (p j + 1)); linarith, ?_⟩
      have h2 : min (δ / 2) (s / (p j + 1)) ≤ s / (p j + 1) := min_le_right _ _
      have hpj := hp j
      have h3 : p j * min (δ / 2) (s / (p j + 1)) ≤ (p j + 1) * (s / (p j + 1)) := by
        have hm : 0 ≤ min (δ / 2) (s / (p j + 1)) := le_min (by linarith) (div_nonneg hs.le (by linarith [hp j]))
        nlinarith
      rwa [mul_div_cancel₀ _ (by linarith)] at h3
  have hgain := hδP ε hε0 hεδ
  set y := Function.update xi j (xi j + ε)
  have hy0 : ∀ k, 0 ≤ y k := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [y]; linarith [hx0 k]
    · simp [y, hk, hx0 k]
  have hyb : ∑ k, p k * y k ≤ M.budget i := by
    simp only [y]; rw [sum_mul_update]; simp only [s] at hεb; nlinarith
  have := hxopt y hy0 hyb
  have hd := utility_update M i xi j (xi j + ε)
  have : (0 : ℝ) < ((M.util i j).pslope σ : ℝ) * ε := mul_pos hc hε0
  linarith

theorem tendsto_mul_const_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => ε * c) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun ε : ℝ => ε * c) (𝓝 0) (𝓝 (0 * c)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun ε hε => mul_pos hε hc

/-- Necessity, pairwise: a not-full piece `σ` of good `j'` and a bought piece `τ` of good `j`
satisfy `slope(σ) p_j ≤ slope(τ) p_{j'}` (otherwise moving money from `j` to `j'` helps). -/
theorem nec_pair (M : FisherMarket n g) (p : Fin g → ℝ) (i : Fin n) (xi : Fin g → ℝ)
    (hopt : M.IsOptimalBundle p i xi) (hp : ∀ j, 0 ≤ p j) (j' j : Fin g)
    (σ : Option (Fin (M.util i j').segs.length)) (τ : Option (Fin (M.util i j).segs.length))
    (hup : (M.util i j').IsUp (xi j') σ) (hdown : (M.util i j).IsDown (xi j) τ) :
    ((M.util i j').pslope σ : ℝ) * p j ≤ ((M.util i j).pslope τ : ℝ) * p j' := by
  by_cases hjj : j' = j
  · subst hjj
    have := (M.util i j').pslope_le_of_up_down (xi j') σ τ hup hdown
    have h' : ((M.util i j').pslope σ : ℝ) ≤ (M.util i j').pslope τ := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h' (hp j')
  have hσ0 : (0 : ℝ) ≤ (M.util i j').pslope σ := by exact_mod_cast pslope_nonneg _ _
  have hτ0 : (0 : ℝ) ≤ (M.util i j).pslope τ := by exact_mod_cast pslope_nonneg _ _
  rcases (hp j').lt_or_eq with hpj' | hpj'
  swap
  · have := nec_up M p i xi hopt hp j' σ hup (Or.inl hpj'.symm)
    rw [← hpj']
    nlinarith [hp j]
  rcases (hp j).lt_or_eq with hpj | hpj
  swap
  · rw [← hpj]; nlinarith
  by_contra hc
  push Not at hc
  obtain ⟨hx0, hxb, hxopt⟩ := hopt
  have E1 := (tendsto_mul_const_nhdsGT hpj).eventually
    ((M.util i j').eventually_right_gain (xi j') (hx0 j') σ hup)
  have E2 := (tendsto_mul_const_nhdsGT hpj').eventually
    ((M.util i j).eventually_left_loss (xi j) τ hdown)
  obtain ⟨δ, hδ, hδP⟩ := exists_small (E1.and E2)
  have hxj := pos_of_isDown _ _ _ hdown
  set ε := min (δ / 2) (xi j / p j') with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos hxj hpj')
  have hεδ : ε < δ := by have := min_le_left (δ / 2) (xi j / p j'); linarith
  have hεx : ε * p j' ≤ xi j := by
    have := min_le_right (δ / 2) (xi j / p j')
    calc ε * p j' ≤ xi j / p j' * p j' := mul_le_mul_of_nonneg_right this (hp j')
      _ = xi j := div_mul_cancel₀ _ hpj'.ne'
  obtain ⟨h1, h2⟩ := hδP ε hε0 hεδ
  set y := Function.update (Function.update xi j (xi j - ε * p j')) j' (xi j' + ε * p j)
  have hjj' : j ≠ j' := fun h => hjj h.symm
  have hy0 : ∀ k, 0 ≤ y k := by
    intro k
    by_cases hk : k = j'
    · subst hk; simp [y]; nlinarith [hx0 k]
    · by_cases hk2 : k = j
      · subst hk2; simp [y, hk]; linarith
      · simp [y, hk, hk2, hx0 k]
  have hyb : ∑ k, p k * y k ≤ M.budget i := by
    simp only [y]
    rw [sum_mul_update, sum_mul_update]
    simp only [Function.update_of_ne hjj]
    nlinarith
  have hle := hxopt y hy0 hyb
  have hd := utility_update2 M i xi j j' hjj' (xi j - ε * p j') (xi j' + ε * p j)
  have : 0 < ((M.util i j').pslope σ : ℝ) * (ε * p j) - ((M.util i j).pslope τ : ℝ) * (ε * p j') := by
    have : ((M.util i j').pslope σ : ℝ) * (ε * p j) - ((M.util i j).pslope τ : ℝ) * (ε * p j') =
        ε * (((M.util i j').pslope σ : ℝ) * p j - ((M.util i j).pslope τ : ℝ) * p j') := by ring
    rw [this]; exact mul_pos hε0 (by linarith)
  linarith

/-! ## The frozen system -/

/-- Variables: prices `p_j` (`inl j`) and money flows `w_ij = p_j x_ij` (`inr (i, j)`). -/
abbrev V (n g : ℕ) := Fin g ⊕ (Fin n × Fin g)

def lin (a : Fin g → ℚ) (c : Fin n → Fin g → ℚ) : V n g → ℚ :=
  Sum.elim a (fun ij => c ij.1 ij.2)

theorem ev_lin (a : Fin g → ℚ) (c : Fin n → Fin g → ℚ) (z : V n g → ℝ) :
    ∑ v, ((lin a c v : ℚ) : ℝ) * z v =
      ∑ j, (a j : ℝ) * z (Sum.inl j) + ∑ i, ∑ j, (c i j : ℝ) * z (Sum.inr (i, j)) := by
  simp [lin, Fintype.sum_sum_type, Fintype.sum_prod_type]

abbrev PatIdx (M : FisherMarket n g) :=
  Σ ij : Fin n × Fin g, Fin ((M.util ij.1 ij.2).segs.length + 1)

abbrev PairIdx (M : FisherMarket n g) :=
  Σ i : Fin n, (Σ j : Fin g, Option (Fin (M.util i j).segs.length)) ×
    (Σ j : Fin g, Option (Fin (M.util i j).segs.length))

abbrev RowIdx (M : FisherMarket n g) :=
  PatIdx M ⊕ PatIdx M ⊕ Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin n ⊕ Fin g ⊕ PairIdx M

open Classical in
noncomputable def rowA (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ) :
    RowIdx M → V n g → ℚ
  | Sum.inl ⟨(i, j), k⟩ =>
      if xs i j ≤ ((M.util i j).brk k : ℝ) then
        lin (fun j' => if j' = j then -(M.util i j).brk k else 0)
          (fun i' j' => if i' = i ∧ j' = j then 1 else 0)
      else 0
  | Sum.inr (Sum.inl ⟨(i, j), k⟩) =>
      if ((M.util i j).brk k : ℝ) ≤ xs i j then
        lin (fun j' => if j' = j then (M.util i j).brk k else 0)
          (fun i' j' => if i' = i ∧ j' = j then -1 else 0)
      else 0
  | Sum.inr (Sum.inr (Sum.inl j)) =>
      lin (fun j' => if j' = j then -1 else 0) (fun _ j' => if j' = j then 1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      lin (fun j' => if j' = j then 1 else 0) (fun _ j' => if j' = j then -1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
      lin 0 (fun i' _ => if i' = i then 1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =>
      if ∑ j, ps j * xs i j = M.budget i then lin 0 (fun i' _ => if i' = i then -1 else 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =>
      if ps j = 0 then lin (fun j' => if j' = j then 1 else 0) 0 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, ⟨j', s⟩, ⟨j, t⟩⟩)))))) =>
      if j' ≠ j ∧ (M.util i j').IsUp (xs i j') s ∧ (M.util i j).IsDown (xs i j) t then
        lin (fun k => (if k = j then (M.util i j').pslope s else 0) -
          (if k = j' then (M.util i j).pslope t else 0)) 0
      else 0

open Classical in
noncomputable def rowb (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ) :
    RowIdx M → ℚ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => M.budget i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =>
      if ∑ j, ps j * xs i j = M.budget i then -M.budget i else 0
  | _ => 0

open Classical in
noncomputable def strA (ps : Fin g → ℝ) : Fin g → V n g → ℚ := fun j =>
  if 0 < ps j then lin (fun j' => if j' = j then -1 else 0) 0 else 0

open Classical in
noncomputable def strb (ps : Fin g → ℝ) : Fin g → ℚ := fun j => if 0 < ps j then 0 else 1

/-- The point `(p*, p* x*)`. -/
noncomputable def zstar (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ) : V n g → ℝ :=
  Sum.elim ps (fun ij => ps ij.2 * xs ij.1 ij.2)

theorem s1 (j : Fin g) (a : ℚ) (f : Fin g → ℝ) :
    ∑ j', (((if j' = j then a else 0 : ℚ)) : ℝ) * f j' = a * f j := by
  rw [Finset.sum_eq_single j] <;> simp_all
theorem s2 (i : Fin n) (j : Fin g) (a : ℚ) (F : Fin n → Fin g → ℝ) :
    ∑ i', ∑ j', (((if i' = i ∧ j' = j then a else 0 : ℚ)) : ℝ) * F i' j' = a * F i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all
  · intro b _ hb; simp [hb]
  · simp
theorem s3 (j : Fin g) (a : ℚ) (F : Fin n → Fin g → ℝ) :
    ∑ i', ∑ j', (((if j' = j then a else 0 : ℚ)) : ℝ) * F i' j' = a * ∑ i', F i' j := by
  rw [Finset.mul_sum]; congr 1; funext i'; exact s1 j a (F i')
theorem s4 (i : Fin n) (a : ℚ) (F : Fin n → Fin g → ℝ) :
    ∑ i', ∑ j', (((if i' = i then a else 0 : ℚ)) : ℝ) * F i' j' = a * ∑ j', F i j' := by
  rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum]
  · intro b _ hb; simp [hb]
  · simp
theorem s0 (F : Fin n → Fin g → ℝ) :
    ∑ i', ∑ j', (((0 : Fin n → Fin g → ℚ) i' j' : ℚ) : ℝ) * F i' j' = 0 := by simp
theorem s0' (f : Fin g → ℝ) : ∑ j', (((0 : Fin g → ℚ) j' : ℚ) : ℝ) * f j' = 0 := by simp
theorem ev_zero (z : V n g → ℝ) : ∑ v, (((0 : V n g → ℚ) v : ℚ) : ℝ) * z v = 0 := by simp

section Semantics
variable (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ) (z : V n g → ℝ)

theorem ev_R1 (i : Fin n) (j : Fin g) (k : Fin ((M.util i j).segs.length + 1)) :
    ∑ v, (rowA M ps xs (Sum.inl ⟨(i, j), k⟩) v : ℝ) * z v =
      if xs i j ≤ ((M.util i j).brk k : ℝ) then
        z (Sum.inr (i, j)) - ((M.util i j).brk k : ℝ) * z (Sum.inl j) else 0 := by
  by_cases h : xs i j ≤ ((M.util i j).brk k : ℝ)
  · simp only [rowA, if_pos h, ev_lin]
    rw [s1 j _ (fun j' => z (Sum.inl j')), s2 i j _ (fun i' j' => z (Sum.inr (i', j')))]
    push_cast; ring
  · simp only [rowA, if_neg h, ev_zero]

theorem ev_R2 (i : Fin n) (j : Fin g) (k : Fin ((M.util i j).segs.length + 1)) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inl ⟨(i, j), k⟩)) v : ℝ) * z v =
      if ((M.util i j).brk k : ℝ) ≤ xs i j then
        ((M.util i j).brk k : ℝ) * z (Sum.inl j) - z (Sum.inr (i, j)) else 0 := by
  by_cases h : ((M.util i j).brk k : ℝ) ≤ xs i j
  · simp only [rowA, if_pos h, ev_lin]
    rw [s1 j _ (fun j' => z (Sum.inl j')), s2 i j _ (fun i' j' => z (Sum.inr (i', j')))]
    push_cast; ring
  · simp only [rowA, if_neg h, ev_zero]

theorem ev_R3 (j : Fin g) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inr (Sum.inl j))) v : ℝ) * z v =
      ∑ i, z (Sum.inr (i, j)) - z (Sum.inl j) := by
  simp only [rowA, ev_lin]
  rw [s1 j _ (fun j' => z (Sum.inl j')), s3 j _ (fun i' j' => z (Sum.inr (i', j')))]
  push_cast; ring

theorem ev_R4 (j : Fin g) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) v : ℝ) * z v =
      z (Sum.inl j) - ∑ i, z (Sum.inr (i, j)) := by
  simp only [rowA, ev_lin]
  rw [s1 j _ (fun j' => z (Sum.inl j')), s3 j _ (fun i' j' => z (Sum.inr (i', j')))]
  push_cast; ring

theorem ev_R5 (i : Fin n) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) v : ℝ) * z v =
      ∑ j, z (Sum.inr (i, j)) := by
  simp only [rowA, ev_lin]
  rw [s0' (fun j' => z (Sum.inl j')), s4 i _ (fun i' j' => z (Sum.inr (i', j')))]
  push_cast; ring

theorem ev_R6 (i : Fin n) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) v : ℝ) * z v =
      if ∑ j, ps j * xs i j = M.budget i then -∑ j, z (Sum.inr (i, j)) else 0 := by
  by_cases h : ∑ j, ps j * xs i j = M.budget i
  · simp only [rowA, if_pos h, ev_lin]
    rw [s0' (fun j' => z (Sum.inl j')), s4 i _ (fun i' j' => z (Sum.inr (i', j')))]
    push_cast; ring
  · simp only [rowA, if_neg h, ev_zero]

theorem ev_R7 (j : Fin g) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))) v
      : ℝ) * z v = if ps j = 0 then z (Sum.inl j) else 0 := by
  by_cases h : ps j = 0
  · simp only [rowA, if_pos h, ev_lin]
    rw [s1 j _ (fun j' => z (Sum.inl j')), s0 (fun i' j' => z (Sum.inr (i', j')))]
    push_cast; ring
  · simp only [rowA, if_neg h, ev_zero]

open Classical in
theorem ev_R8 (i : Fin n) (j' : Fin g) (s : Option (Fin (M.util i j').segs.length))
    (j : Fin g) (t : Option (Fin (M.util i j).segs.length)) :
    ∑ v, (rowA M ps xs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr ⟨i, ⟨j', s⟩, ⟨j, t⟩⟩))))))) v : ℝ) * z v =
      if j' ≠ j ∧ (M.util i j').IsUp (xs i j') s ∧ (M.util i j).IsDown (xs i j) t then
        ((M.util i j').pslope s : ℝ) * z (Sum.inl j) - ((M.util i j).pslope t : ℝ) * z (Sum.inl j')
      else 0 := by
  by_cases h : j' ≠ j ∧ (M.util i j').IsUp (xs i j') s ∧ (M.util i j).IsDown (xs i j) t
  · simp only [rowA, if_pos h, ev_lin]
    rw [s0 (fun i' j' => z (Sum.inr (i', j')))]
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [s1 j _ (fun j' => z (Sum.inl j')), s1 j' _ (fun j' => z (Sum.inl j'))]
    ring
  · simp only [rowA, if_neg h, ev_zero]

theorem ev_str (j : Fin g) :
    ∑ v, (strA ps j v : ℝ) * z v = if 0 < ps j then -z (Sum.inl j) else 0 := by
  by_cases h : 0 < ps j
  · simp only [strA, if_pos h, ev_lin]
    rw [s1 j _ (fun j' => z (Sum.inl j')), s0 (fun i' j' => z (Sum.inr (i', j')))]
    push_cast; ring
  · simp only [strA, if_neg h, ev_zero]

end Semantics

section Nec
variable (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ)

theorem nec_rows (hps : ∀ j, 0 ≤ ps j) (hopt : ∀ i, M.IsOptimalBundle ps i (xs i))
    (hclr : ∀ j, ∑ i, xs i j = 1) :
    (∀ v, 0 ≤ zstar ps xs v) ∧
    (∀ r, ∑ v, (rowA M ps xs r v : ℝ) * zstar ps xs v ≤ rowb M ps xs r) ∧
    (∀ s, ∑ v, (strA ps s v : ℝ) * zstar ps xs v < strb ps s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rcases v with j | ⟨i, j⟩
    · exact hps j
    · exact mul_nonneg (hps j) ((hopt i).1 j)
  · intro r
    rcases r with ⟨⟨i, j⟩, k⟩ | ⟨⟨i, j⟩, k⟩ | j | j | i | i | j | ⟨i, ⟨j', s⟩, ⟨j, t⟩⟩
    · rw [ev_R1]; split_ifs with h
      · simp only [zstar, Sum.elim_inl, Sum.elim_inr, rowb]
        have := mul_le_mul_of_nonneg_left h (hps j)
        push_cast; linarith
      · simp [rowb]
    · rw [ev_R2]; split_ifs with h
      · simp only [zstar, Sum.elim_inl, Sum.elim_inr, rowb]
        have := mul_le_mul_of_nonneg_left h (hps j)
        push_cast; linarith
      · simp [rowb]
    · rw [ev_R3]; simp only [zstar, Sum.elim_inl, Sum.elim_inr, rowb]
      rw [← Finset.mul_sum, hclr j]; simp
    · rw [ev_R4]; simp only [zstar, Sum.elim_inl, Sum.elim_inr, rowb]
      rw [← Finset.mul_sum, hclr j]; simp
    · rw [ev_R5]; simp only [zstar, Sum.elim_inl, Sum.elim_inr, rowb]
      exact (hopt i).2.1
    · rw [ev_R6]; split_ifs with h
      · simp only [zstar, Sum.elim_inl, Sum.elim_inr, rowb, if_pos h]; push_cast; linarith
      · simp only [rowb, if_neg h]; simp
    · rw [ev_R7]; split_ifs with h
      · simp only [zstar, Sum.elim_inl, rowb, h]; simp
      · simp [rowb]
    · rw [ev_R8]; split_ifs with h
      · simp only [zstar, Sum.elim_inl, rowb]
        have := nec_pair M ps i (xs i) (hopt i) hps j' j s t h.2.1 h.2.2
        push_cast; linarith
      · simp [rowb]
  · intro j
    rw [ev_str]
    split_ifs with h
    · simp only [zstar, Sum.elim_inl, strb, if_pos h]; push_cast; linarith
    · simp only [strb, if_neg h]; norm_num

end Nec

section Suff
variable (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ)

theorem pat_up_of (i : Fin n) (j : Fin g) (xv : ℝ)
    (hpat : ∀ k : Fin ((M.util i j).segs.length + 1),
      ((M.util i j).brk k : ℝ) ≤ xs i j → ((M.util i j).brk k : ℝ) ≤ xv)
    (σ : Option (Fin (M.util i j).segs.length)) (h : (M.util i j).IsUp xv σ) :
    (M.util i j).IsUp (xs i j) σ := by
  cases σ with
  | none => trivial
  | some k =>
    simp only [PLConcave.IsUp] at h ⊢
    by_contra hc; push Not at hc
    have := hpat ⟨(k : ℕ) + 1, by omega⟩ hc
    simp only at this
    linarith

theorem pat_down_of (i : Fin n) (j : Fin g) (xv : ℝ)
    (hpat : ∀ k : Fin ((M.util i j).segs.length + 1),
      xs i j ≤ ((M.util i j).brk k : ℝ) → xv ≤ ((M.util i j).brk k : ℝ))
    (σ : Option (Fin (M.util i j).segs.length)) (h : (M.util i j).IsDown xv σ) :
    (M.util i j).IsDown (xs i j) σ := by
  cases σ with
  | none =>
    simp only [PLConcave.IsDown] at h ⊢
    by_contra hc; push Not at hc
    have := hpat ⟨(M.util i j).segs.length, by omega⟩ hc
    simp only at this
    linarith
  | some k =>
    simp only [PLConcave.IsDown] at h ⊢
    by_contra hc; push Not at hc
    have := hpat ⟨(k : ℕ), by omega⟩ hc
    simp only at this
    linarith

theorem suff (hps : ∀ j, 0 ≤ ps j) (hopt : ∀ i, M.IsOptimalBundle ps i (xs i))
    (z : V n g → ℝ) (hz0 : ∀ v, 0 ≤ z v)
    (hrows : ∀ r, ∑ v, (rowA M ps xs r v : ℝ) * z v ≤ rowb M ps xs r)
    (hstr : ∀ s, ∑ v, (strA ps s v : ℝ) * z v < strb ps s)
    (hclr : ∀ j, ∑ i, xs i j = 1) :
    M.IsEquilibrium (fun j => z (Sum.inl j)) := by
  classical
  set q : Fin g → ℝ := fun j => z (Sum.inl j) with hq
  set w : Fin n → Fin g → ℝ := fun i j => z (Sum.inr (i, j)) with hw
  have hq0 : ∀ j, 0 ≤ q j := fun j => hz0 _
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => hz0 _
  -- positivity / zero pattern
  have hqpos : ∀ j, 0 < ps j → 0 < q j := by
    intro j hj
    have := hstr j
    rw [ev_str, if_pos hj] at this
    simp only [strb, if_pos hj] at this
    push_cast at this; simp only [hq]; linarith
  have hqzero : ∀ j, ¬ 0 < ps j → q j = 0 := by
    intro j hj
    have hj0 : ps j = 0 := le_antisymm (not_lt.1 hj) (hps j)
    have := hrows (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))))
    rw [ev_R7, if_pos hj0] at this
    simp only [rowb] at this
    push_cast at this
    exact le_antisymm (by simpa [hq] using this) (hq0 j)
  have hclrw : ∀ j, ∑ i, w i j = q j := by
    intro j
    have h3 := hrows (Sum.inr (Sum.inr (Sum.inl j)))
    have h4 := hrows (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    rw [ev_R3] at h3; rw [ev_R4] at h4
    simp only [rowb] at h3 h4; push_cast at h3 h4
    simp only [hw, hq]; linarith
  have hwzero : ∀ i j, ¬ 0 < ps j → w i j = 0 := by
    intro i j hj
    have hs := hclrw j
    rw [hqzero j hj] at hs
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw0 i j)).1 hs i (Finset.mem_univ _)
  -- the allocation
  set x : Fin n → Fin g → ℝ := fun i j => if 0 < ps j then w i j / q j else xs i j with hx
  have hx0 : ∀ i j, 0 ≤ x i j := by
    intro i j; simp only [hx]; split_ifs with h
    · exact div_nonneg (hw0 i j) (hq0 j)
    · exact (hopt i).1 j
  have hspend : ∀ i, ∑ j, q j * x i j = ∑ j, w i j := by
    intro i; apply Finset.sum_congr rfl; intro j _
    simp only [hx]; split_ifs with h
    · field_simp [(hqpos j h).ne']
    · rw [hqzero j h, hwzero i j h]; simp
  -- pattern
  have hpatU : ∀ i j (k : Fin ((M.util i j).segs.length + 1)),
      ((M.util i j).brk k : ℝ) ≤ xs i j → ((M.util i j).brk k : ℝ) ≤ x i j := by
    intro i j k hk
    simp only [hx]; split_ifs with h
    · have := hrows (Sum.inr (Sum.inl ⟨(i, j), k⟩))
      rw [ev_R2, if_pos hk] at this
      simp only [rowb] at this; push_cast at this
      rw [le_div_iff₀ (hqpos j h)]; simp only [hw, hq]; linarith
    · exact hk
  have hpatD : ∀ i j (k : Fin ((M.util i j).segs.length + 1)),
      xs i j ≤ ((M.util i j).brk k : ℝ) → x i j ≤ ((M.util i j).brk k : ℝ) := by
    intro i j k hk
    simp only [hx]; split_ifs with h
    · have := hrows (Sum.inl ⟨(i, j), k⟩)
      rw [ev_R1, if_pos hk] at this
      simp only [rowb] at this; push_cast at this
      rw [div_le_iff₀ (hqpos j h)]; simp only [hw, hq]; linarith
    · exact hk
  refine ⟨hq0, x, ?_, ?_⟩
  swap
  · intro j
    by_cases h : 0 < ps j
    · simp only [hx, if_pos h]
      rw [← Finset.sum_div, hclrw j, div_self (hqpos j h).ne']
    · simp only [hx, if_neg h]; exact hclr j
  intro i
  have hbud : ∑ j, q j * x i j ≤ M.budget i := by
    rw [hspend]
    have := hrows (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    rw [ev_R5] at this; simpa [rowb, hw] using this
  refine ⟨hx0 i, hbud, ?_⟩
  intro y hy0 hyb
  -- KKT data at xs
  have F1 : ∀ j (σ : Option (Fin (M.util i j).segs.length)), (M.util i j).IsUp (xs i j) σ →
      (ps j = 0 ∨ ∑ k, ps k * xs i k < M.budget i) → ((M.util i j).pslope σ : ℝ) ≤ 0 :=
    fun j σ h1 h2 => nec_up M ps i (xs i) (hopt i) hps j σ h1 h2
  by_cases htight : ∑ k, ps k * xs i k = M.budget i
  · -- tight buyer
    set g0 : (Σ j : Fin g, Option (Fin (M.util i j).segs.length)) → ℝ := fun σ =>
      if 0 < ps σ.1 ∧ (M.util i σ.1).IsUp (xs i σ.1) σ.2 then
        ((M.util i σ.1).pslope σ.2 : ℝ) / q σ.1 else 0 with hg0
    set lam : ℝ := ⨆ σ, g0 σ with hlam
    have hbdd : BddAbove (Set.range g0) := (Set.finite_range g0).bddAbove
    have hlam0 : 0 ≤ lam := by
      apply Real.iSup_nonneg; intro σ; simp only [hg0]; split_ifs with h
      · exact div_nonneg (by exact_mod_cast pslope_nonneg _ _) (hq0 _)
      · exact le_refl _
    have hsuper : ∀ j, ∀ yv, 0 ≤ yv →
        (M.util i j).eval yv - (M.util i j).eval (x i j) ≤ lam * q j * (yv - x i j) := by
      intro j yv hyv
      apply PLConcave.eval_sub_le_of_supergrad _ _ _ (hx0 i j)
      · intro σ hσ
        have hσ' := pat_up_of M xs i j (x i j) (hpatU i j) σ hσ
        by_cases hj : 0 < ps j
        · have := le_ciSup hbdd ⟨j, σ⟩
          simp only [hg0, if_pos (And.intro hj hσ')] at this
          rw [div_le_iff₀ (hqpos j hj)] at this
          linarith
        · have hj0 : ps j = 0 := le_antisymm (not_lt.1 hj) (hps j)
          have := F1 j σ hσ' (Or.inl hj0)
          rw [hqzero j hj]; simpa using this
      · intro τ hτ
        have hτ' := pat_down_of M xs i j (x i j) (hpatD i j) τ hτ
        have hτ0 : (0 : ℝ) ≤ (M.util i j).pslope τ := by exact_mod_cast pslope_nonneg _ _
        by_cases hj : 0 < ps j
        · have hle : lam ≤ ((M.util i j).pslope τ : ℝ) / q j := by
            apply Real.iSup_le _ (div_nonneg hτ0 (hq0 j))
            rintro ⟨j', σ'⟩
            simp only [hg0]
            split_ifs with hc
            · rw [div_le_div_iff₀ (hqpos j' hc.1) (hqpos j hj)]
              by_cases hjj : j' = j
              · subst hjj
                have := (M.util i j').pslope_le_of_up_down (xs i j') σ' τ hc.2 hτ'
                have h' : ((M.util i j').pslope σ' : ℝ) ≤ (M.util i j').pslope τ := by
                  exact_mod_cast this
                exact mul_le_mul_of_nonneg_right h' (hq0 j')
              · have := hrows (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
                  (Sum.inr ⟨i, ⟨j', σ'⟩, ⟨j, τ⟩⟩)))))))
                rw [ev_R8, if_pos ⟨hjj, hc.2, hτ'⟩] at this
                simp only [rowb] at this; push_cast at this
                simp only [hq] at *; linarith
            · exact div_nonneg hτ0 (hq0 j)
          rw [le_div_iff₀ (hqpos j hj)] at hle
          linarith
        · rw [hqzero j hj]; simpa using hτ0
      · exact hyv
    have hsum : M.utility i y - M.utility i (x i) ≤ lam * (∑ j, q j * y j - ∑ j, q j * x i j) := by
      rw [utility_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro j _
      have := hsuper j (y j) (hy0 j)
      nlinarith
    have hge : (M.budget i : ℝ) ≤ ∑ j, q j * x i j := by
      rw [hspend]
      have := hrows (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
      rw [ev_R6, if_pos htight] at this
      simp only [rowb, if_pos htight] at this; push_cast at this
      simp only [hw]; linarith
    have : lam * (∑ j, q j * y j - ∑ j, q j * x i j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith)
    linarith
  · -- slack buyer: every not-full piece has slope ≤ 0
    have hslack : ∑ k, ps k * xs i k < M.budget i := lt_of_le_of_ne (hopt i).2.1 htight
    have hsuper : ∀ j, (M.util i j).eval (y j) - (M.util i j).eval (x i j) ≤ 0 * (y j - x i j) := by
      intro j
      apply PLConcave.eval_sub_le_of_supergrad _ _ _ (hx0 i j)
      · intro σ hσ
        exact F1 j σ (pat_up_of M xs i j (x i j) (hpatU i j) σ hσ) (Or.inr hslack)
      · intro τ _; exact_mod_cast pslope_nonneg _ _
      · exact hy0 j
    rw [← sub_nonpos, utility_sub]
    apply Finset.sum_nonpos; intro j _
    simpa using hsuper j

end Suff


/-! ## Goodness of the rows -/

theorem good_zero {D H : ℕ} : Good D H 0 := ⟨0, by simp, by simp⟩

theorem good_one {D H : ℕ} (h : D ≤ H) : Good D H 1 := ⟨D, by simp, by simp; exact_mod_cast h⟩

theorem good_neg {D H : ℕ} {q : ℚ} (h : Good D H q) : Good D H (-q) := by
  obtain ⟨k, hk, hk2⟩ := h
  exact ⟨-k, by push_cast; rw [mul_neg, hk], by rwa [abs_neg]⟩

theorem good_ite {D H : ℕ} {c : Prop} [Decidable c] {a b : ℚ} (ha : Good D H a) (hb : Good D H b) :
    Good D H (if c then a else b) := by
  split_ifs <;> assumption

theorem good_lin {D H : ℕ} {a : Fin g → ℚ} {c : Fin n → Fin g → ℚ} (ha : ∀ j, Good D H (a j))
    (hc : ∀ i j, Good D H (c i j)) : ∀ v, Good D H (lin a c v) := by
  intro v; rcases v with j | ⟨i, j⟩
  · exact ha j
  · exact hc i j

theorem good_rowA (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ) (D H : ℕ)
    (hDH : D ≤ H) (hsl : ∀ i j σ, Good D H ((M.util i j).pslope σ))
    (hbrk : ∀ i j k, Good D H ((M.util i j).brk k)) :
    ∀ r v, Good D H (rowA M ps xs r v) := by
  classical
  intro r v
  have g0 : Good D H 0 := good_zero
  have g1 : Good D H 1 := good_one hDH
  rcases r with ⟨⟨i, j⟩, k⟩ | ⟨⟨i, j⟩, k⟩ | j | j | i | i | j | ⟨i, ⟨j', s⟩, ⟨j, t⟩⟩
  · simp only [rowA]; split_ifs
    · exact good_lin (fun _ => good_ite (good_neg (hbrk _ _ _)) g0) (fun _ _ => good_ite g1 g0) v
    · exact g0
  · simp only [rowA]; split_ifs
    · exact good_lin (fun _ => good_ite (hbrk _ _ _) g0) (fun _ _ => good_ite (good_neg g1) g0) v
    · exact g0
  · simp only [rowA]; exact good_lin (fun _ => good_ite (good_neg g1) g0) (fun _ _ => good_ite g1 g0) v
  · simp only [rowA]; exact good_lin (fun _ => good_ite g1 g0) (fun _ _ => good_ite (good_neg g1) g0) v
  · simp only [rowA]; exact good_lin (fun _ => g0) (fun _ _ => good_ite g1 g0) v
  · simp only [rowA]; split_ifs
    · exact good_lin (fun _ => g0) (fun _ _ => good_ite (good_neg g1) g0) v
    · exact g0
  · simp only [rowA]; split_ifs
    · exact good_lin (fun _ => good_ite g1 g0) (fun _ _ => g0) v
    · exact g0
  · simp only [rowA]; split_ifs with h
    · apply good_lin _ (fun _ _ => g0) v
      intro k
      by_cases h1 : k = j
      · subst h1
        have : k ≠ j' := fun e => h.1 e.symm
        simp only [if_pos rfl, if_neg this, sub_zero]; exact hsl _ _ _
      · by_cases h2 : k = j'
        · subst h2; simp only [if_neg h1, if_pos rfl, zero_sub]; exact good_neg (hsl _ _ _)
        · simp only [if_neg h1, if_neg h2, sub_zero]; exact g0
    · exact g0

theorem good_rowb (M : FisherMarket n g) (ps : Fin g → ℝ) (xs : Fin n → Fin g → ℝ) (D H : ℕ)
    (hb : ∀ i, Good D H (M.budget i)) : ∀ r, Good D H (rowb M ps xs r) := by
  classical
  intro r
  rcases r with ⟨⟨i, j⟩, k⟩ | ⟨⟨i, j⟩, k⟩ | j | j | i | i | j | ⟨i, ⟨j', s⟩, ⟨j, t⟩⟩ <;>
    simp only [rowb]
  all_goals first
    | exact good_zero
    | exact hb i
    | (split_ifs; exacts [good_neg (hb i), good_zero])

theorem good_strA (ps : Fin g → ℝ) (D H : ℕ) (hDH : D ≤ H) :
    ∀ s v, Good D H (strA (n := n) ps s v) := by
  classical
  intro s v
  simp only [strA]; split_ifs
  · exact good_lin (fun _ => good_ite (good_neg (good_one hDH)) good_zero) (fun _ _ => good_zero) v
  · exact good_zero

theorem good_strb (ps : Fin g → ℝ) (D H : ℕ) (hDH : D ≤ H) : ∀ s, Good D H (strb ps s) := by
  classical
  intro s; simp only [strb]; split_ifs
  · exact good_zero
  · exact good_one hDH

/-! ## Arithmetic of the final bound -/

theorem final_arith (n g S : ℕ) (hS : n + g ≤ S) :
    g * (2 * ((g + n * g + 1) ^ 2 + (g + n * g + 1) * (2 * S + 1) + 1)) ≤ 8 * (S + 1) ^ 5 := by
  have hg : g ≤ S := by omega
  have hn : n ≤ S := by omega
  have hT : g + n * g + 1 ≤ (S + 1) ^ 2 := by nlinarith
  have h1 : (g + n * g + 1) ^ 2 ≤ (S + 1) ^ 4 := by
    calc (g + n * g + 1) ^ 2 ≤ ((S + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hT 2
      _ = (S + 1) ^ 4 := by ring
  have h2 : (g + n * g + 1) * (2 * S + 1) ≤ 2 * (S + 1) ^ 4 := by
    calc (g + n * g + 1) * (2 * S + 1) ≤ (S + 1) ^ 2 * (2 * (S + 1)) :=
          Nat.mul_le_mul hT (by omega)
      _ = 2 * (S + 1) ^ 3 := by ring
      _ ≤ 2 * (S + 1) ^ 4 := by
          have : (S + 1) ^ 3 ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
  have h3 : 1 ≤ (S + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hin : 2 * ((g + n * g + 1) ^ 2 + (g + n * g + 1) * (2 * S + 1) + 1) ≤ 8 * (S + 1) ^ 4 := by
    omega
  calc g * (2 * ((g + n * g + 1) ^ 2 + (g + n * g + 1) * (2 * S + 1) + 1))
      ≤ (S + 1) * (8 * (S + 1) ^ 4) := Nat.mul_le_mul (by omega) hin
    _ = 8 * (S + 1) ^ 5 := by ring

theorem size_four_pow (S : ℕ) : Nat.size (4 ^ S) = 2 * S + 1 := by
  have : (4 : ℕ) ^ S = 2 ^ (2 * S) := by rw [pow_mul]; norm_num
  rw [this, Nat.size_pow]

theorem n_add_g_le (M : FisherMarket n g) : n + g ≤ M.encodingSize := by
  unfold FisherMarket.encodingSize; omega

/-! ## Main theorem -/

theorem main_thm :
    ∃ P : Polynomial ℕ, ∀ (n g : ℕ) (M : FisherMarket n g),
      (∃ p : Fin g → ℝ, M.IsEquilibrium p) →
      ∃ q : Fin g → ℚ, M.IsEquilibrium (fun j => (q j : ℝ)) ∧
        ∑ j, bitSize (q j) ≤ P.eval M.encodingSize := by
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 5, ?_⟩
  intro n g M ⟨ps, hps, xs, hopt, hclr⟩
  obtain ⟨D, hD, hDle, hb, hsl, hbrk⟩ := market_scale M
  set S := M.encodingSize with hSdef
  have hDH : D ≤ 4 ^ S := le_trans hDle (Nat.pow_le_pow_left (by norm_num) S)
  obtain ⟨h0, h1, h2⟩ := nec_rows M ps xs hps hopt hclr
  obtain ⟨z, hz0, hzr, hzs, hzb⟩ :=
    PLCMarkets.Rationality.LP.exists_rat_point_bitSize (rowA M ps xs) (rowb M ps xs)
      (strA ps) (strb ps) D (4 ^ S) hD hDH
      (good_rowA M ps xs D _ hDH hsl hbrk) (good_rowb M ps xs D _ hb)
      (good_strA ps D _ hDH) (good_strb ps D _ hDH) (zstar ps xs) h0 h1 h2
  refine ⟨fun j => z (Sum.inl j), ?_, ?_⟩
  · have := suff M ps xs hps hopt (fun v => (z v : ℝ)) (fun v => by exact_mod_cast hz0 v)
      (fun r => by have := hzr r; exact_mod_cast this)
      (fun s => by have := hzs s; exact_mod_cast this) hclr
    simpa using this
  · have hcard : Fintype.card (V n g) = g + n * g := by
      simp [V, Fintype.card_sum, Fintype.card_prod]
    have hb' : ∀ j, bitSize (z (Sum.inl j)) ≤
        2 * ((g + n * g + 1) ^ 2 + (g + n * g + 1) * (2 * S + 1) + 1) := by
      intro j; have := hzb (Sum.inl j); rwa [hcard, size_four_pow] at this
    calc ∑ j, bitSize (z (Sum.inl j))
        ≤ ∑ _j : Fin g, 2 * ((g + n * g + 1) ^ 2 + (g + n * g + 1) * (2 * S + 1) + 1) :=
          Finset.sum_le_sum fun j _ => hb' j
      _ = g * (2 * ((g + n * g + 1) ^ 2 + (g + n * g + 1) * (2 * S + 1) + 1)) := by simp
      _ ≤ 8 * (S + 1) ^ 5 := final_arith n g S (n_add_g_le M)
      _ = (Polynomial.C 8 * (Polynomial.X + 1) ^ 5 : Polynomial ℕ).eval S := by simp

end PLCMarkets.Rationality.MainAux

theorem solution :
    ∃ P : Polynomial ℕ, ∀ (n g : ℕ) (M : PLCMarkets.Rationality.FisherMarket n g),
      (∃ p : Fin g → ℝ, M.IsEquilibrium p) →
      ∃ q : Fin g → ℚ, M.IsEquilibrium (fun j => (q j : ℝ)) ∧
        ∑ j, PLCMarkets.Rationality.bitSize (q j) ≤ P.eval M.encodingSize :=
  PLCMarkets.Rationality.MainAux.main_thm
