-- Prove2me | solution 1 for DynStrings.lemma_5_4_active_pairs
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:39:16.288153+00:00
-- url     : https://prove2.me/submissions/d366b618-a084-4622-bbfe-62cab6772ed3

import Theorems.hex_29.hex_c9.Thm_DynStrings_lemma_5_3_witness_fragments
import Theorems.hex_ec.hex_5a.Thm_DynStrings_fact_4_4_local_sparsity

open DynStrings

variable {α : Type}

private theorem index_in_frag {w : List (StrSym α)} {a b i : ℕ}
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ w.length) : w[i]'(hi.trans_le hb) ∈ frag w a b := by
  have hlocal : i - a < (frag w a b).length := by
    simp only [frag, List.length_take, List.length_drop]
    omega
  have heq : a + (i - a) = i := by omega
  have hmem := List.getElem_mem (l := frag w a b) hlocal
  simpa only [frag, List.getElem_take, List.getElem_drop, heq] using hmem

variable [DecidableEq α]

private theorem late_level_short (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    (X : List α) {k : ℕ} (hk : kappa X.length ≤ k) : (level lt X k).length ≤ 1 := by
  let b : ℝ := 4 / 3
  let n : ℝ := X.length
  let t := ⌈Real.logb b (4 * max 2 n)⌉₊
  have hc : 2 * t ≤ k := hk
  have hb : 1 < b := by norm_num [b]
  have hx : 0 < 4 * max 2 n := mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
  have hpow : 4 * max 2 n ≤ b ^ t := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow hb hx).1 (Nat.le_ceil _)
  have hexp : (t : ℤ) ≤ (((k + 1 + 1) / 2 : ℕ) : ℤ) - 1 := by omega
  have hell : b ^ t ≤ ell (k + 1) := by
    unfold ell
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hb.le hexp
  have h4n : 4 * n ≤ ell (k + 1) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (hpow.trans hell)
  have hpos : 0 < ell (k + 1) := hx.trans_le (hpow.trans hell)
  have hratio : 4 * n / ell (k + 1) ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using h4n)
  have hbound := (fact_4_4_local_sparsity X k lt hlt).2
  have hlt₂ : ((level lt X k).length : ℝ) < 2 :=
    hbound.trans_le (by linarith only [hratio])
  have hnat : (level lt X k).length < 2 := by exact_mod_cast hlt₂
  omega

private theorem lg_at_least_one (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem kappa_le_twenty (n : ℕ) : (kappa n : ℝ) ≤ 20 * lg n := by
  let b : ℝ := 4 / 3
  let x : ℝ := 4 * max 2 (n : ℝ)
  have hb : 1 < b := by norm_num [b]
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : (2 : ℝ) ≤ max 2 (n : ℝ) := le_max_left _ _
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hcubed : (2 : ℝ) ≤ b ^ (3 : ℕ) := by norm_num [b]
  have hlogs : Real.log 2 ≤ 3 * Real.log b := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hcubed
    simpa [Real.log_pow] using h
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.logb 2 x = 2 + lg n := by
    dsimp [x, lg, Real.logb]
    rw [Real.log_mul (by norm_num) (zero_lt_two.trans_le hmax).ne', hlog4]
    field_simp
  have he : Real.logb b x ≤ 3 * (2 + lg n) := calc
    _ = (Real.log 2 / Real.log b) * Real.logb 2 x := by
      unfold Real.logb
      field_simp
    _ ≤ 3 * (2 + lg n) := by
      rw [hlog2]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlb).2 hlogs)
        (by linarith [lg_at_least_one (n : ℝ)])
  have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg hb hx)
  change ((2 * ⌈Real.logb b x⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  linarith [lg_at_least_one (n : ℝ)]

private theorem ell_next (k : ℕ) : ell (k + 1) = (4 / 3 : ℝ) ^ (k / 2) := by
  unfold ell
  have he : ((((k + 1 + 1) / 2 : ℕ) : ℤ) - 1) = ((k / 2 : ℕ) : ℤ) := by omega
  rw [he, zpow_natCast]

private noncomputable def scaleExponent (k : ℕ) : ℕ :=
    ⌈Real.logb 2 (50 * ell (k + 1))⌉₊

-- Six levels increase the length threshold by at least (4/3)^3 > 2.
private theorem scale_separated {k l : ℕ} (hkl : k + 6 ≤ l) :
    scaleExponent k < scaleExponent l := by
  let b : ℝ := 4 / 3
  have hb : 1 ≤ b := by norm_num [b]
  have hk : (1 : ℝ) ≤ ell (k + 1) := by
    rw [ell_next]
    exact one_le_pow₀ hb
  have hkl' : k / 2 + 3 ≤ l / 2 := by omega
  have hlarge : 2 * ell (k + 1) ≤ ell (l + 1) := calc
    _ = 2 * b ^ (k / 2) := by rw [ell_next]
    _ ≤ b ^ (3 : ℕ) * b ^ (k / 2) :=
      mul_le_mul_of_nonneg_right (by norm_num [b]) (by positivity)
    _ = b ^ (k / 2 + 3) := by rw [pow_add, mul_comm]
    _ ≤ ell (l + 1) := by rw [ell_next]; exact pow_le_pow_right₀ hb hkl'
  have hx : 1 ≤ 50 * ell (k + 1) := by linarith
  have hxpos : 0 < 50 * ell (k + 1) := by linarith
  have hlog : 1 + Real.logb 2 (50 * ell (k + 1)) ≤ Real.logb 2 (50 * ell (l + 1)) := calc
    _ = Real.logb 2 (2 * (50 * ell (k + 1))) := by
      rw [Real.logb_mul (by norm_num) hxpos.ne', Real.logb_self_eq_one (by norm_num)]
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [hlarge])
  apply Nat.lt_ceil.mpr
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hx)).trans_le (by
    linarith only [hlog])

private theorem scale_fiber_card (s : Finset ℕ) (p : ℕ) :
    (s.filter (fun k => scaleExponent k = p)).card ≤ 6 := by
  have h := Finset.card_le_card_of_injOn
    (s := s.filter (fun k => scaleExponent k = p)) (t := Finset.range 6) (fun k => k % 6)
    (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by decide))) (by
      intro k hk l hl he
      have hke : scaleExponent k = p := (Finset.mem_filter.mp hk).2
      have hle : scaleExponent l = p := (Finset.mem_filter.mp hl).2
      have hnotkl : ¬ k + 6 ≤ l := by
        intro hkl
        have hs := scale_separated hkl
        rw [hke, hle] at hs
        exact (lt_irrefl _ hs)
      have hnotlk : ¬ l + 6 ≤ k := by
        intro hlk
        have hs := scale_separated hlk
        rw [hke, hle] at hs
        exact (lt_irrefl _ hs)
      change k % 6 = l % 6 at he
      have hkDiv := Nat.mod_add_div k 6
      have hlDiv := Nat.mod_add_div l 6
      omega)
  simpa using h

private theorem enov_zero_beyond {X : List α} (𝒞 : Multiset (List α)) {m : ℕ}
    (hm : X.length < m) : enov m X 𝒞 = 0 := by
  have hz : X.length + 1 - m = 0 := by omega
  simp [enov, subs, hz]

private theorem sum_local_novelty (X : List α) (𝒞 : Multiset (List α)) :
    (∑ k ∈ Finset.range (kappa X.length), DeltaLoc X 𝒞 k 1) ≤ 26 * Lam X 𝒞 := by
  classical
  let N := kappa X.length
  let L := ⌈lg (X.length : ℝ)⌉₊ + 1
  let f (p : ℕ) := (enov (2 ^ p) X 𝒞 : ℝ) / (2 : ℝ) ^ p
  have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hzero (p : ℕ) (hp : p ∉ Finset.range L) : f p = 0 := by
    have hp' : ⌈lg (X.length : ℝ)⌉₊ < p := by
      simp only [Finset.mem_range, not_lt, L] at hp
      omega
    have htop : max 2 (X.length : ℝ) ≤ (2 : ℝ) ^ ⌈lg (X.length : ℝ)⌉₊ := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num)
        (zero_lt_two.trans_le (le_max_left _ _))).1 (Nat.le_ceil _)
    have hnlt : (X.length : ℝ) < (2 : ℝ) ^ p :=
      ((le_max_right _ _).trans htop).trans_lt (pow_lt_pow_right₀ (by norm_num) hp')
    have hnlt' : X.length < 2 ^ p := by exact_mod_cast hnlt
    simp [f, enov_zero_beyond 𝒞 hnlt']
  have hLam : Lam X 𝒞 = (L : ℝ) + ∑ p ∈ Finset.range L, f p := by
    unfold Lam
    rw [Finset.sum_add_distrib]
    simp [L, f]
  have hsum_nonneg : 0 ≤ ∑ p ∈ Finset.range L, f p := Finset.sum_nonneg (fun p _ => hf p)
  have hlg : lg (X.length : ℝ) ≤ Lam X 𝒞 := by
    rw [hLam]
    have hceil := Nat.le_ceil (lg (X.length : ℝ))
    dsimp [L]
    push_cast
    linarith
  have hsum : (∑ p ∈ Finset.range L, f p) ≤ Lam X 𝒞 := by
    rw [hLam]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  -- Sum by exponent after discarding scales whose novelty count is zero.
  have hweighted : (∑ k ∈ Finset.range N, f (scaleExponent k)) ≤
      6 * ∑ p ∈ Finset.range L, f p := calc
    _ = ∑ k ∈ (Finset.range N).filter (fun k => scaleExponent k ∈ Finset.range L),
          f (scaleExponent k) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k hk hn
          exact hzero _ (fun h => hn (Finset.mem_filter.mpr ⟨hk, h⟩))
    _ = ∑ p ∈ Finset.range L, ∑ k ∈ (Finset.range N).filter (fun k => scaleExponent k = p),
          f (scaleExponent k) := (Finset.sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      calc
        _ = ∑ _k ∈ (Finset.range N).filter (fun k => scaleExponent k = p), f p := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [(Finset.mem_filter.mp hk).2]
        _ ≤ 6 * f p := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast scale_fiber_card (Finset.range N) p) (hf p)
  have hDelta (k : ℕ) : DeltaLoc X 𝒞 k 1 = 1 + f (scaleExponent k) := by
    simp [DeltaLoc, Rscale, scaleExponent, f]
  rw [Finset.sum_congr rfl (fun k _ => hDelta k), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  change (N : ℝ) + _ ≤ _
  have hN := kappa_le_twenty X.length
  linarith only [hN, hlg, hsum, hweighted]

private theorem singleton_frag {β : Type} (w : List β) {i : ℕ} (hi : i < w.length) :
    frag w i (i + 1) = [w[i]] := by
  simpa [frag] using List.take_one_drop_eq_of_lt_length hi

private theorem leftmost_singleton_witness (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (𝒞 : Multiset (List α)) {k : ℕ} {A : StrSym α}
    (hm : A ∈ level lt X k) (ha : Active (k + 1) A)
    (havoid : ∀ Y ∈ 𝒞, (level lt Y k).length ≠ 1 → A ∉ level lt Y k) :
    ∃ i, ∃ hi : i < (level lt X k).length,
      (level lt X k)[i] = A ∧ IsWordWitness lt X 𝒞 k 1 i (i + 1) := by
  classical
  let w := level lt X k
  have hsome : ∃ i : ℕ, w[i]? = some A := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
    exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩⟩
  let i := Nat.find hsome
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp (Nat.find_spec hsome)
  have hword : frag w i (i + 1) = [A] := (singleton_frag w hi).trans (congrArg (fun a => [a]) heq)
  refine ⟨i, hi, heq, by omega, hi, by omega, ?_, ?_, ?_⟩
  · intro B hB
    change B ∈ frag w i (i + 1) at hB
    rw [hword] at hB
    rw [List.mem_singleton.mp hB]
    exact ha
  · intro Y hY hYlen hYfrag
    apply havoid Y hY hYlen
    change frag w i (i + 1) <:+: level lt Y k at hYfrag
    rw [hword] at hYfrag
    exact hYfrag.sublist.subset (by simp)
  · intro j hj hsame
    have hj' : j < w.length := hj.trans hi
    change frag w j (j + (i + 1 - i)) = frag w i (i + 1) at hsame
    rw [show i + 1 - i = 1 by omega, singleton_frag w hj', hword] at hsame
    have hget : w[j] = A := List.mem_singleton.mp (hsame ▸ List.mem_singleton_self _)
    exact Nat.find_min hsome hj (List.getElem?_eq_some_iff.mpr ⟨hj', hget⟩)

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α : Type) [DecidableEq α] (X : List α) (𝒞 : Multiset (List α))
      (lt : ℕ → StrSym α → StrSym α → Prop), X ≠ [] → IsOrderFamily lt →
      (activePairs lt X 𝒞).Finite ∧ ((activePairs lt X 𝒞).ncard : ℝ) ≤ C₀ * Lam X 𝒞 := by
  classical
  obtain ⟨C, hC, hw⟩ := lemma_5_3_witness_fragments
  refine ⟨26 * C ^ 2, by positivity, ?_⟩
  intro α _ X 𝒞 lt _ hlt
  choose Φ hΦ using (fun k : ℕ => hw α X 𝒞 k 1 le_rfl)
  let F (k : ℕ) := Φ k (level lt X k)
  let covered (k : ℕ) := (F k).biUnion
    (fun p => (frag (level lt X k) p.1 p.2).toFinset)
  let P := (Finset.range (kappa X.length)).biUnion
    (fun k => (covered k).image (fun A => (A, k)))
  have hcovered (k : ℕ) : ((covered k).card : ℝ) ≤ C ^ 2 * DeltaLoc X 𝒞 k 1 := by
    obtain ⟨hcount, hlen, _, _⟩ := hΦ k lt hlt
    calc
      _ ≤ ∑ p ∈ F k, ((frag (level lt X k) p.1 p.2).toFinset.card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := F k)
          (t := fun p => (frag (level lt X k) p.1 p.2).toFinset))
      _ ≤ ∑ _p ∈ F k, C := by
        apply Finset.sum_le_sum
        intro p hp
        have hcard : ((frag (level lt X k) p.1 p.2).toFinset.card : ℝ) ≤
            ((p.2 - p.1 : ℕ) : ℝ) := by
          have h := (List.toFinset_card_le _).trans
            (List.length_take_le (p.2 - p.1) ((level lt X k).drop p.1))
          exact_mod_cast h
        exact hcard.trans (by simpa using (hlen p hp).2.2)
      _ = C * ((F k).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ C ^ 2 * DeltaLoc X 𝒞 k 1 := by
        simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hcount hC.le
  have hsub : activePairs lt X 𝒞 ⊆ (P : Set (StrSym α × ℕ)) := by
    intro q hq
    obtain ⟨A, k⟩ := q
    change (level lt X k).length ≠ 1 ∧ A ∈ level lt X k ∧ Active (k + 1) A ∧
      (∀ Y ∈ 𝒞, (level lt Y k).length ≠ 1 → A ∉ level lt Y k) at hq
    rcases hq with ⟨hns, hmem, ha, havoid⟩
    have hk : k < kappa X.length := by
      by_contra! hlate
      have hs := late_level_short lt hlt X hlate
      have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
      omega
    obtain ⟨i, hi, heq, hwitness⟩ := leftmost_singleton_witness lt X 𝒞 hmem ha havoid
    obtain ⟨p, hp, hpi, hip⟩ := (hΦ k lt hlt).2.2.1 i (i + 1) hwitness
    have hpl := ((hΦ k lt hlt).2.1 p hp).2.1
    have hA : A ∈ covered k := Finset.mem_biUnion.mpr ⟨p, hp,
      List.mem_toFinset.mpr (heq ▸ index_in_frag hpi (Nat.lt_of_succ_le hip) hpl)⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
      Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩
  refine ⟨P.finite_toSet.subset hsub, ?_⟩
  have hcard : (activePairs lt X 𝒞).ncard ≤ P.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub P.finite_toSet
  calc
    ((activePairs lt X 𝒞).ncard : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ k ∈ Finset.range (kappa X.length),
        (((covered k).image (fun A => (A, k))).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.range (kappa X.length))
        (t := fun k => (covered k).image (fun A => (A, k))))
    _ ≤ ∑ k ∈ Finset.range (kappa X.length), C ^ 2 * DeltaLoc X 𝒞 k 1 := by
      apply Finset.sum_le_sum
      intro k _
      exact (by exact_mod_cast Finset.card_image_le :
        (((covered k).image (fun A => (A, k))).card : ℝ) ≤ ((covered k).card : ℝ)).trans (hcovered k)
    _ ≤ (26 * C ^ 2) * Lam X 𝒞 := by
      rw [← Finset.mul_sum, mul_comm (26 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_local_novelty X 𝒞) (by positivity)
