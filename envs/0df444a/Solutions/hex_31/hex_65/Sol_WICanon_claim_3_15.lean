-- Prove2me | solution 1 for WICanon.claim_3_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:13:09.010271+00:00
-- url     : https://prove2.me/submissions/5e0d18f1-2c84-4b9e-adbe-dc005d68f968

import Mathlib
import Definitions.hex_ea.hex_57.Def_WICanon_Law
import Definitions.hex_ce.hex_11.Def_WICanon_NextBit
import Definitions.hex_1b.hex_c7.Def_QiOPoQ_UPPT

set_option autoImplicit false

namespace WICanon.C314Lib
open WICanon QAlgorithms.Complexity

lemma mapLaw_apply (g : Str → Str) (P : Law) (w : Str) :
    mapLaw g P w = ∑ s ∈ P.support, if g s = w then P s else 0 := by
  unfold mapLaw RegevRecon.Law.map RegevRecon.Law.bind RegevRecon.Law.dirac
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

lemma mapLaw_apply' (g : Str → Str) (P : Law) (w : Str) (T : Finset Str) (hT : P.support ⊆ T) :
    mapLaw g P w = ∑ s ∈ T, if g s = w then P s else 0 := by
  rw [mapLaw_apply]
  apply Finset.sum_subset hT
  intro s _ hs
  simp [Finsupp.notMem_support_iff.mp hs]

lemma expect_eq (P : Law) (f : Str → ℝ) : expect P f = ∑ u ∈ P.support, P u * f u := rfl

lemma real_key (A0 A1 B0 B1 : ℝ) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    (A0 + A1) * |A1 / (A0 + A1) - B1 / (B0 + B1)| ≤ |A1 - B1| + |A0 - B0| := by
  rcases eq_or_lt_of_le (add_nonneg hA0 hA1) with hA | hA
  · rw [← hA]; simp; positivity
  rcases eq_or_lt_of_le (add_nonneg hB0 hB1) with hB | hB
  · have hb0 : B0 = 0 := by linarith
    have hb1 : B1 = 0 := by linarith
    subst hb0 hb1
    simp only [add_zero, div_zero, sub_zero, sub_zero]
    rw [abs_of_nonneg (div_nonneg hA1 hA.le), mul_div_cancel₀ _ hA.ne', abs_of_nonneg hA1,
      abs_of_nonneg hA0]
    linarith
  · have e : (A0 + A1) * |A1 / (A0 + A1) - B1 / (B0 + B1)| =
        |(A1 - B1) * B0 - (A0 - B0) * B1| / (B0 + B1) := by
      rw [← abs_of_pos hA, ← abs_mul, abs_of_pos hA, eq_div_iff hB.ne', ← abs_of_pos hB,
        ← abs_mul, abs_of_pos hB]
      congr 1
      field_simp
      ring
    rw [e, div_le_iff₀ hB]
    calc |(A1 - B1) * B0 - (A0 - B0) * B1| ≤ |(A1 - B1) * B0| + |(A0 - B0) * B1| := abs_sub _ _
      _ = |A1 - B1| * B0 + |A0 - B0| * B1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg hB1]
      _ ≤ (|A1 - B1| + |A0 - B0|) * (B0 + B1) := by
          nlinarith [abs_nonneg (A1 - B1), abs_nonneg (A0 - B0)]

lemma take_succ_eq (s : Str) (j : ℕ) (h : j < s.length) :
    s.take (j + 1) = s.take j ++ [s.getD j false] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

lemma take_succ_iff (s u : Str) (j : ℕ) (h : j < s.length) (hu : u.length = j) (b : Bool) :
    s.take (j + 1) = u ++ [b] ↔ (s.take j = u ∧ s.getD j false = b) := by
  rw [take_succ_eq s j h]
  constructor
  · intro e
    have := List.append_inj' e (by simp)
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem main (n : ℕ) (Z0 Z1 : Law) (h0 : IsLawOn Z0 n) (h1 : IsLawOn Z1 n) (ε : ℝ)
    (hsd : SD Z0 Z1 ≤ ε) (j : ℕ) (hj : j < n) :
    expect (prefixLaw Z0 j) (fun u => |condProb Z0 u - condProb Z1 u|) ≤ 2 * ε := by
  classical
  set T := Z0.support ∪ Z1.support with hT
  have hlen : ∀ s ∈ T, s.length = n := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact h0.2 s h
    · exact h1.2 s h
  have hnn0 : ∀ s, 0 ≤ Z0 s := h0.1.1
  have hnn1 : ∀ s, 0 ≤ Z1 s := h1.1.1
  let D : Str → ℝ := fun s => |Z0 s - Z1 s|
  let E : Str → ℝ := fun u => ∑ s ∈ T, if s.take j = u then D s else 0
  -- masses
  let M : Law → Str → Bool → ℝ := fun Z u b =>
    ∑ s ∈ T, if (s.take j = u ∧ s.getD j false = b) then Z s else 0
  have hpre : ∀ (Z : Law), Z.support ⊆ T → ∀ u : Str, u.length = j →
      prefixLaw Z u.length u = M Z u false + M Z u true ∧
      prefixLaw Z (u.length + 1) (u ++ [true]) = M Z u true := by
    intro Z hZ u hu
    constructor
    · unfold prefixLaw
      rw [mapLaw_apply' _ _ _ T hZ, hu, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h1 : s.take j = u <;> cases hb : s.getD j false <;> simp [h1]
    · unfold prefixLaw
      rw [mapLaw_apply' _ _ _ T hZ, hu]
      apply Finset.sum_congr rfl
      intro s hs
      have hl : j < s.length := by rw [hlen s hs]; exact hj
      simp only [take_succ_iff s u j hl hu true]
  have hsub0 : Z0.support ⊆ T := Finset.subset_union_left
  have hsub1 : Z1.support ⊆ T := Finset.subset_union_right
  have hMnn : ∀ Z : Law, (∀ s, 0 ≤ Z s) → ∀ u b, 0 ≤ M Z u b := by
    intro Z hZ u b
    apply Finset.sum_nonneg; intro s _; split_ifs <;> simp [hZ s]
  have hMdiff : ∀ u b, |M Z0 u b - M Z1 u b| ≤
      ∑ s ∈ T, if (s.take j = u ∧ s.getD j false = b) then D s else 0 := by
    intro u b
    simp only [M]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [D]
  have hsplitE : ∀ u, (∑ s ∈ T, if (s.take j = u ∧ s.getD j false = true) then D s else 0) +
      (∑ s ∈ T, if (s.take j = u ∧ s.getD j false = false) then D s else 0) = E u := by
    intro u
    simp only [E]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _
    by_cases h1 : s.take j = u <;> cases hb : s.getD j false <;> simp [h1]
  have hEnn : ∀ u, 0 ≤ E u := by
    intro u; apply Finset.sum_nonneg; intro s _; split_ifs <;> simp [D]
  -- per-term bound
  have hterm : ∀ u ∈ (prefixLaw Z0 j).support,
      prefixLaw Z0 j u * |condProb Z0 u - condProb Z1 u| ≤ E u := by
    intro u hu
    have hulen : u.length = j := by
      by_contra hne
      apply Finsupp.mem_support_iff.mp hu
      unfold prefixLaw
      rw [mapLaw_apply]
      apply Finset.sum_eq_zero
      intro s hs
      have : (s.take j).length = j := by
        rw [List.length_take, h0.2 s hs]; omega
      rw [if_neg]; intro e; apply hne; rw [← e, this]
    obtain ⟨hA, hA1⟩ := hpre Z0 hsub0 u hulen
    obtain ⟨hB, hB1⟩ := hpre Z1 hsub1 u hulen
    unfold condProb
    rw [hA1, hB1, hA, hB]
    have h := real_key (M Z0 u false) (M Z0 u true) (M Z1 u false) (M Z1 u true)
      (hMnn Z0 hnn0 u false) (hMnn Z0 hnn0 u true) (hMnn Z1 hnn1 u false) (hMnn Z1 hnn1 u true)
    have hpj : prefixLaw Z0 j u = M Z0 u false + M Z0 u true := by rw [← hulen]; exact hA
    rw [hpj]
    refine h.trans ?_
    rw [← hsplitE u]
    exact add_le_add (hMdiff u true) (hMdiff u false)
  rw [expect_eq]
  calc ∑ u ∈ (prefixLaw Z0 j).support, prefixLaw Z0 j u * |condProb Z0 u - condProb Z1 u|
      ≤ ∑ u ∈ (prefixLaw Z0 j).support, E u := Finset.sum_le_sum hterm
    _ ≤ ∑ u ∈ T.image (List.take j), E u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          by_contra hne
          apply Finsupp.mem_support_iff.mp hu
          unfold prefixLaw
          rw [mapLaw_apply]
          apply Finset.sum_eq_zero
          intro s hs
          rw [if_neg]; intro e; apply hne
          exact Finset.mem_image.mpr ⟨s, hsub0 hs, e⟩
        · intro u _ _; exact hEnn u
    _ = ∑ s ∈ T, D s := by
        simp only [E]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_image_of_mem _ hs]
    _ = 2 * SD Z0 Z1 := by simp only [SD, D, hT]; ring
    _ ≤ 2 * ε := by linarith

end WICanon.C314Lib

namespace WICanon.C315Lib
open WICanon QAlgorithms.Complexity QiOPoQ C314Lib

lemma lexRank_append (l : Str) (b : Bool) : lexRank (l ++ [b]) = 2 * lexRank l + b.toNat := by
  simp [lexRank, List.foldl_append]

lemma lexRank_inj : ∀ l l' : Str, l.length = l'.length → lexRank l = lexRank l' → l = l' := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro l' hl _; exact (List.length_eq_zero_iff.mp hl.symm).symm
  | append_singleton l b ih =>
    intro l' hl hr
    rcases List.eq_nil_or_concat l' with h | ⟨L, c, h⟩
    · subst h; simp at hl
    · subst h
      simp only [List.concat_eq_append] at hl hr ⊢
      rw [lexRank_append, lexRank_append] at hr
      simp only [List.length_append, List.length_singleton] at hl
      have hbc : b = c := by
        cases b <;> cases c <;> first | rfl | (simp at hr; omega)
      subst hbc
      have : lexRank l = lexRank L := by omega
      rw [ih L (by omega) this]

lemma ofFn_rank_inj (ℓ : ℕ) : Function.Injective (fun r : Fin ℓ → Bool => lexRank (List.ofFn r)) := by
  intro r r' h
  have := lexRank_inj _ _ (by simp) h
  exact List.ofFn_injective this

lemma count_between (ℓ K0 K1 : ℕ) :
    ((Finset.univ.filter (fun r : Fin ℓ → Bool =>
      decide (lexRank (List.ofFn r) < K0) ≠ decide (lexRank (List.ofFn r) < K1))).card : ℝ)
      ≤ |(K0 : ℝ) - K1| := by
  classical
  have h1 : (Finset.univ.filter (fun r : Fin ℓ → Bool =>
      decide (lexRank (List.ofFn r) < K0) ≠ decide (lexRank (List.ofFn r) < K1))).card ≤
      (Finset.Ico (min K0 K1) (max K0 K1)).card := by
    apply Finset.card_le_card_of_injOn (fun r => lexRank (List.ofFn r))
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr
      simp only [Finset.coe_Ico, Set.mem_Ico]
      by_cases a : lexRank (List.ofFn r) < K0 <;> by_cases b : lexRank (List.ofFn r) < K1 <;>
        simp_all <;> omega
    · intro r _ r' _ h; exact ofFn_rank_inj ℓ h
  rw [Nat.card_Ico] at h1
  calc _ ≤ ((max K0 K1 - min K0 K1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = |(K0 : ℝ) - K1| := by
      rcases le_total K0 K1 with h | h
      · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

def splitEquiv (a b : ℕ) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun r := (fun i => r (Fin.castAdd b i), fun j => r (Fin.natAdd a j))
  left_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv r := Fin.append_castAdd_natAdd

lemma avgCoins_split (a b : ℕ) (g : Str → ℝ) :
    avgCoins (a + b) g = avgCoins a (fun r1 => avgCoins b (fun r2 => g (r1 ++ r2))) := by
  unfold avgCoins
  rw [← (splitEquiv a b).sum_comp, Fintype.sum_prod_type, pow_add, mul_comm (2 ^ a : ℝ),
    ← div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun r1 _ => ?_)
  simp [splitEquiv, List.ofFn_fin_append]

lemma avgCoins_mono (m : ℕ) (f g : Str → ℝ) (h : ∀ r, r.length = m → f r ≤ g r) :
    avgCoins m f ≤ avgCoins m g := by
  unfold avgCoins
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun r _ => h _ (by simp))

lemma avgCoins_add (m : ℕ) (f g : Str → ℝ) :
    avgCoins m (fun r => f r + g r) = avgCoins m f + avgCoins m g := by
  unfold avgCoins; rw [Finset.sum_add_distrib, add_div]

lemma avgCoins_const (m : ℕ) (c : ℝ) : avgCoins m (fun _ => c) = c := by
  unfold avgCoins
  simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

lemma avgCoins_sub (m : ℕ) (f g : Str → ℝ) :
    avgCoins m (fun r => f r - g r) = avgCoins m f - avgCoins m g := by
  unfold avgCoins; rw [Finset.sum_sub_distrib, sub_div]

lemma avgCoins_nonneg (m : ℕ) (f : Str → ℝ) (h : ∀ r, r.length = m → 0 ≤ f r) :
    0 ≤ avgCoins m f := by
  have := avgCoins_mono m (fun _ => 0) f h
  rwa [avgCoins_const] at this

lemma avgCoins_le_one (m : ℕ) (f : Str → ℝ) (h : ∀ r, r.length = m → f r ≤ 1) :
    avgCoins m f ≤ 1 := by
  have := avgCoins_mono m f (fun _ => 1) h
  rwa [avgCoins_const] at this

/-- The per-prefix sampler disagreement bound. -/
lemma samp_disagree (ℓPred ℓS : ℕ) (Pred0 Pred1 : Str → Str → ℚ)
    (hr0 : NoRounding Pred0 ℓPred ℓS) (hr1 : NoRounding Pred1 ℓPred ℓS) (u : Str) :
    avgCoins (ℓPred + ℓS) (fun r =>
      if samp Pred0 ℓPred ℓS u r ≠ samp Pred1 ℓPred ℓS u r then 1 else 0) ≤
    avgCoins ℓPred (fun r1 => |((Pred0 u r1 : ℚ) : ℝ) - ((Pred1 u r1 : ℚ) : ℝ)|) := by
  classical
  rw [avgCoins_split]
  apply avgCoins_mono
  intro r1 hlen
  obtain ⟨K0, hK0⟩ := hr0 u r1 hlen
  obtain ⟨K1, hK1⟩ := hr1 u r1 hlen
  have hs : ∀ (Pred : Str → Str → ℚ) (K : ℕ), Pred u r1 * 2 ^ ℓS = K → ∀ r2 : Str,
      samp Pred ℓPred ℓS u (r1 ++ r2) = decide (lexRank r2 < K) := by
    intro Pred K hK r2
    unfold samp
    rw [List.take_left' hlen, List.drop_left' hlen, hK]
    simp
  unfold avgCoins
  simp only [hs Pred0 K0 hK0, hs Pred1 K1 hK1]
  rw [div_le_iff₀ (by positivity)]
  have hc := count_between ℓS K0 K1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine hc.trans (le_of_eq ?_)
  have e0 : ((Pred0 u r1 : ℚ) : ℝ) = (K0 : ℝ) / 2 ^ ℓS := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast hK0
  have e1 : ((Pred1 u r1 : ℚ) : ℝ) = (K1 : ℝ) / 2 ^ ℓS := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast hK1
  rw [e0, e1, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ℓS),
    div_mul_cancel₀ _ (by positivity)]


section Prob
variable (T : Finset Str)

lemma expect_over (P : Law) (U : Finset Str) (hU : P.support ⊆ U) (f : Str → ℝ) :
    expect P f = ∑ u ∈ U, P u * f u := by
  rw [expect_eq]
  apply Finset.sum_subset hU
  intro u _ hu
  simp [Finsupp.notMem_support_iff.mp hu]

lemma prefix_support (Z : Law) (j : ℕ) (hZ : Z.support ⊆ T) :
    (prefixLaw Z j).support ⊆ T.image (List.take j) := by
  intro u hu
  by_contra hne
  apply Finsupp.mem_support_iff.mp hu
  unfold prefixLaw
  rw [mapLaw_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [if_neg]; intro e; apply hne
  exact Finset.mem_image.mpr ⟨s, hZ hs, e⟩

lemma prefix_apply (Z : Law) (j : ℕ) (hZ : Z.support ⊆ T) (u : Str) :
    prefixLaw Z j u = ∑ s ∈ T, if s.take j = u then Z s else 0 :=
  mapLaw_apply' _ _ _ T hZ

lemma prefix_nonneg (Z : Law) (hZ : ∀ s, 0 ≤ Z s) (j : ℕ) (u : Str) : 0 ≤ prefixLaw Z j u := by
  unfold prefixLaw; rw [mapLaw_apply]
  apply Finset.sum_nonneg; intro s _; split_ifs <;> simp [hZ s]

lemma prefix_total (Z : Law) (hZ : Z.support ⊆ T) (hP : RegevRecon.Law.IsProb Z) (j : ℕ) :
    ∑ u ∈ T.image (List.take j), prefixLaw Z j u = 1 := by
  simp only [prefix_apply T Z j hZ]
  rw [Finset.sum_comm]
  have : ∑ s ∈ T, Z s = 1 := by
    have h2 := hP.2
    unfold Finsupp.sum at h2
    rw [← h2]
    symm
    apply Finset.sum_subset hZ
    intro s _ hs; exact Finsupp.notMem_support_iff.mp hs
  rw [← this]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_image_of_mem _ hs]

lemma expect_mono (P : Law) (hP : ∀ u, 0 ≤ P u) (f g : Str → ℝ) (h : ∀ u ∈ P.support, f u ≤ g u) :
    expect P f ≤ expect P g := by
  rw [expect_eq, expect_eq]
  exact Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (h u hu) (hP u))

lemma expect_add (P : Law) (f g : Str → ℝ) :
    expect P (fun u => f u + g u) = expect P f + expect P g := by
  rw [expect_eq, expect_eq, expect_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; ring

lemma expect_sub (P : Law) (f g : Str → ℝ) :
    expect P (fun u => f u - g u) = expect P f - expect P g := by
  rw [expect_eq, expect_eq, expect_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro u _; ring

lemma expect_const (Z : Law) (hZ : Z.support ⊆ T) (hP : RegevRecon.Law.IsProb Z) (j : ℕ) (c : ℝ) :
    expect (prefixLaw Z j) (fun _ => c) = c := by
  rw [expect_over _ _ (prefix_support T Z j hZ), ← Finset.sum_mul, prefix_total T Z hZ hP, one_mul]

lemma condProb_mem (Z : Law) (hZ : ∀ s, 0 ≤ Z s) (u : Str) :
    0 ≤ condProb Z u ∧ condProb Z u ≤ 1 := by
  unfold condProb
  have hnum : 0 ≤ prefixLaw Z (u.length + 1) (u ++ [true]) := prefix_nonneg Z hZ _ _
  have hle : prefixLaw Z (u.length + 1) (u ++ [true]) ≤ prefixLaw Z u.length u := by
    unfold prefixLaw; rw [mapLaw_apply, mapLaw_apply]
    apply Finset.sum_le_sum
    intro s _
    by_cases h : s.take (u.length + 1) = u ++ [true]
    · have : s.take u.length = u := by
        have := congrArg (List.take u.length) h
        rw [List.take_take, min_eq_left (by omega), List.take_left' rfl] at this
        exact this
      simp [h, this]
    · rw [if_neg h]; split_ifs <;> simp [hZ s]
  refine ⟨div_nonneg hnum (hnum.trans hle), ?_⟩
  rcases eq_or_lt_of_le (hnum.trans hle) with h | h
  · rw [← h, div_zero]; norm_num
  · exact (div_le_one h).mpr hle

end Prob

open Classical in
lemma bound_pred (n ℓPred : ℕ) (Z : Law) (hZ : IsLawOn Z n) (Pred : Str → Str → ℚ) (μ : ℝ)
    (hP : IsNextBitPredictor Z n ℓPred Pred μ) (j : ℕ) (hj : j < n) :
    expect (prefixLaw Z j) (fun u => avgCoins ℓPred (fun r => |((Pred u r : ℚ) : ℝ) - condProb Z u|))
      ≤ 2 * μ := by
  have hc := hP.2 j hj
  have hsub : Z.support ⊆ Z.support := le_rfl
  have hnn : ∀ s, 0 ≤ Z s := hZ.1.1
  have hc1 : expect (prefixLaw Z j) (fun u => avgCoins ℓPred fun r =>
      if |((Pred u r : ℚ) : ℝ) - condProb Z u| ≤ μ then 1 else 0) ≤ 1 := by
    calc _ ≤ expect (prefixLaw Z j) (fun _ => (1 : ℝ)) := by
          apply expect_mono _ (prefix_nonneg Z hnn j)
          intro u _
          apply avgCoins_le_one; intro r _; split_ifs <;> norm_num
      _ = 1 := expect_const Z.support Z hsub hZ.1 j 1
  have hμ : 0 ≤ μ := by linarith
  calc expect (prefixLaw Z j) (fun u => avgCoins ℓPred (fun r => |((Pred u r : ℚ) : ℝ) - condProb Z u|))
      ≤ expect (prefixLaw Z j) (fun u => (μ + 1) - avgCoins ℓPred fun r =>
          if |((Pred u r : ℚ) : ℝ) - condProb Z u| ≤ μ then 1 else 0) := by
        apply expect_mono _ (prefix_nonneg Z hnn j)
        intro u _
        rw [← avgCoins_const ℓPred (μ + 1), ← avgCoins_sub]
        apply avgCoins_mono
        intro r hr
        obtain ⟨h0, h1, -⟩ := hP.1 u r hr
        have h0' : (0 : ℝ) ≤ ((Pred u r : ℚ) : ℝ) := by exact_mod_cast h0
        have h1' : ((Pred u r : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h1
        obtain ⟨c0, c1⟩ := condProb_mem Z hnn u
        split_ifs with h
        · linarith
        · rw [abs_le]; constructor <;> linarith
    _ = (μ + 1) - expect (prefixLaw Z j) (fun u => avgCoins ℓPred fun r =>
          if |((Pred u r : ℚ) : ℝ) - condProb Z u| ≤ μ then 1 else 0) := by
        rw [expect_sub, expect_const Z.support Z hsub hZ.1 j]
    _ ≤ 2 * μ := by linarith

lemma transfer (n : ℕ) (Z0 Z1 : Law) (h0 : IsLawOn Z0 n) (h1 : IsLawOn Z1 n) (ε : ℝ)
    (hsd : SD Z0 Z1 ≤ ε) (j : ℕ) (g : Str → ℝ) (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ 1) :
    expect (prefixLaw Z0 j) g ≤ expect (prefixLaw Z1 j) g + ε := by
  classical
  set T := Z0.support ∪ Z1.support with hT
  have hs0 : Z0.support ⊆ T := Finset.subset_union_left
  have hs1 : Z1.support ⊆ T := Finset.subset_union_right
  rw [expect_over _ (T.image (List.take j)) (prefix_support T Z0 j hs0), expect_over _ (T.image (List.take j)) (prefix_support T Z1 j hs1)]
  have t0 := prefix_total T Z0 hs0 h0.1 j
  have t1 := prefix_total T Z1 hs1 h1.1 j
  have key : ∑ u ∈ T.image (List.take j), prefixLaw Z0 j u * g u - ∑ u ∈ T.image (List.take j), prefixLaw Z1 j u * g u =
      ∑ u ∈ T.image (List.take j), (prefixLaw Z0 j u - prefixLaw Z1 j u) * (g u - 1 / 2) := by
    have e : ∀ u, (prefixLaw Z0 j u - prefixLaw Z1 j u) * (g u - 1 / 2) =
        (prefixLaw Z0 j u * g u - prefixLaw Z1 j u * g u) -
          (1 / 2 * prefixLaw Z0 j u - 1 / 2 * prefixLaw Z1 j u) := by intro u; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, t0, t1]
    ring
  have hb : ∑ u ∈ T.image (List.take j), (prefixLaw Z0 j u - prefixLaw Z1 j u) * (g u - 1 / 2) ≤
      (1 / 2) * ∑ u ∈ T.image (List.take j), |prefixLaw Z0 j u - prefixLaw Z1 j u| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    have : |g u - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hg0 u, hg1 u]
    calc (prefixLaw Z0 j u - prefixLaw Z1 j u) * (g u - 1 / 2)
        ≤ |(prefixLaw Z0 j u - prefixLaw Z1 j u) * (g u - 1 / 2)| := le_abs_self _
      _ = |prefixLaw Z0 j u - prefixLaw Z1 j u| * |g u - 1 / 2| := abs_mul _ _
      _ ≤ |prefixLaw Z0 j u - prefixLaw Z1 j u| * (1 / 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 1 / 2 * |prefixLaw Z0 j u - prefixLaw Z1 j u| := by ring
  have hdp : ∑ u ∈ T.image (List.take j), |prefixLaw Z0 j u - prefixLaw Z1 j u| ≤ ∑ s ∈ T, |Z0 s - Z1 s| := by
    calc ∑ u ∈ T.image (List.take j), |prefixLaw Z0 j u - prefixLaw Z1 j u|
        ≤ ∑ u ∈ T.image (List.take j), ∑ s ∈ T, if s.take j = u then |Z0 s - Z1 s| else 0 := by
          apply Finset.sum_le_sum; intro u _
          rw [prefix_apply T Z0 j hs0, prefix_apply T Z1 j hs1, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp
      _ = ∑ s ∈ T, |Z0 s - Z1 s| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_image_of_mem _ hs]
  have hSD : ∑ s ∈ T, |Z0 s - Z1 s| = 2 * SD Z0 Z1 := by simp only [SD, hT]; ring
  linarith

open Classical in
theorem main (n ℓPred ℓS : ℕ) (Z0 Z1 : Law) (h0 : IsLawOn Z0 n) (h1 : IsLawOn Z1 n)
    (Pred0 Pred1 : Str → Str → ℚ) (μ ε : ℝ)
    (hP0 : IsNextBitPredictor Z0 n ℓPred Pred0 μ) (hP1 : IsNextBitPredictor Z1 n ℓPred Pred1 μ)
    (hr0 : NoRounding Pred0 ℓPred ℓS) (hr1 : NoRounding Pred1 ℓPred ℓS)
    (hsd : SD Z0 Z1 ≤ ε) (j : ℕ) (hj : j < n) :
    (expect (prefixLaw Z0 j) fun u => avgCoins (ℓPred + ℓS) fun r =>
      if samp Pred0 ℓPred ℓS u r ≠ samp Pred1 ℓPred ℓS u r then 1 else 0) ≤ 3 * ε + 4 * μ := by
  have hnn0 : ∀ s, 0 ≤ Z0 s := h0.1.1
  have hnn1 : ∀ s, 0 ≤ Z1 s := h1.1.1
  have hpn := prefix_nonneg Z0 hnn0 j
  set A : Str → ℝ := fun u => avgCoins ℓPred (fun r => |((Pred0 u r : ℚ) : ℝ) - condProb Z0 u|)
  set B : Str → ℝ := fun u => avgCoins ℓPred (fun r => |((Pred1 u r : ℚ) : ℝ) - condProb Z1 u|)
  have hB0 : ∀ u, 0 ≤ B u := fun u => avgCoins_nonneg _ _ (fun r _ => abs_nonneg _)
  have hB1 : ∀ u, B u ≤ 1 := by
    intro u; apply avgCoins_le_one; intro r hr
    obtain ⟨a0, a1, -⟩ := hP1.1 u r hr
    have a0' : (0 : ℝ) ≤ ((Pred1 u r : ℚ) : ℝ) := by exact_mod_cast a0
    have a1' : ((Pred1 u r : ℚ) : ℝ) ≤ 1 := by exact_mod_cast a1
    obtain ⟨c0, c1⟩ := condProb_mem Z1 hnn1 u
    rw [abs_le]; constructor <;> linarith
  have e1 := bound_pred n ℓPred Z0 h0 Pred0 μ hP0 j hj
  have e2 := C314Lib.main n Z0 Z1 h0 h1 ε hsd j hj
  have e3 := bound_pred n ℓPred Z1 h1 Pred1 μ hP1 j hj
  have e4 := transfer n Z0 Z1 h0 h1 ε hsd j B hB0 hB1
  calc _ ≤ expect (prefixLaw Z0 j) (fun u => (A u + |condProb Z0 u - condProb Z1 u|) + B u) := by
        apply expect_mono _ hpn
        intro u _
        refine (samp_disagree ℓPred ℓS Pred0 Pred1 hr0 hr1 u).trans ?_
        simp only [A, B]
        rw [← avgCoins_const ℓPred |condProb Z0 u - condProb Z1 u|, ← avgCoins_add, ← avgCoins_add]
        apply avgCoins_mono; intro r _
        have := abs_sub_le ((Pred0 u r : ℚ) : ℝ) (condProb Z0 u) ((Pred1 u r : ℚ) : ℝ)
        have := abs_sub_le (condProb Z0 u) (condProb Z1 u) ((Pred1 u r : ℚ) : ℝ)
        rw [abs_sub_comm ((Pred1 u r : ℚ) : ℝ)]
        linarith
    _ = expect (prefixLaw Z0 j) A + expect (prefixLaw Z0 j) (fun u => |condProb Z0 u - condProb Z1 u|)
          + expect (prefixLaw Z0 j) B := by rw [expect_add, expect_add]
    _ ≤ 3 * ε + 4 * μ := by linarith

end WICanon.C315Lib

open WICanon QAlgorithms.Complexity QiOPoQ in
open Classical in
theorem solution (n ℓPred ℓS : ℕ) (Z0 Z1 : Law) (h0 : IsLawOn Z0 n) (h1 : IsLawOn Z1 n)
    (Pred0 Pred1 : Str → Str → ℚ) (μ ε : ℝ)
    (hP0 : IsNextBitPredictor Z0 n ℓPred Pred0 μ) (hP1 : IsNextBitPredictor Z1 n ℓPred Pred1 μ)
    (hr0 : NoRounding Pred0 ℓPred ℓS) (hr1 : NoRounding Pred1 ℓPred ℓS)
    (hsd : SD Z0 Z1 ≤ ε) (j : ℕ) (hj : j < n) :
    (expect (prefixLaw Z0 j) fun u => avgCoins (ℓPred + ℓS) fun r =>
      if samp Pred0 ℓPred ℓS u r ≠ samp Pred1 ℓPred ℓS u r then 1 else 0) ≤ 3 * ε + 4 * μ :=
  WICanon.C315Lib.main n ℓPred ℓS Z0 Z1 h0 h1 Pred0 Pred1 μ ε hP0 hP1 hr0 hr1 hsd j hj
