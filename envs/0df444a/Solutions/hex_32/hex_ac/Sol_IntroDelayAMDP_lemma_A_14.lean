-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:17.763806+00:00
-- url     : https://prove2.me/submissions/b9e03050-5f88-4d48-97c1-ede7158f1df4

import Mathlib
import Theorems.hex_1d.hex_e7.Thm_IntroDelayAMDP_lemma_D_2
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_ae.hex_03.Def_IntroDelayAMDP_eventA14
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy

open MeasureTheory IntroDelayAMDP

namespace A14Aux

instance tape_prob (St A : Type) [Fintype St] [Fintype A] (K H : ℕ) :
    IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance

theorem measurable_of_fibers {Ω D β : Type*} [Countable D] {m : MeasurableSpace Ω}
    [MeasurableSpace β] (d : Ω → D) (hd : ∀ x, MeasurableSet[m] {ω | d ω = x}) (g : D → β) :
    Measurable[m] (fun ω => g (d ω)) := by
  intro T _
  have : (fun ω => g (d ω)) ⁻¹' T = ⋃ x ∈ g ⁻¹' T, {ω | d ω = x} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun x _ => hd x)

theorem expPolicy_isPolicy {St A : Type} [Fintype A] [Nonempty A] (η : ℝ) (G : St → A → ℝ) :
    IsPolicy (expPolicy η G) := by
  intro s
  have hpos : 0 < ∑ a', Real.exp (-η * G s a') :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  unfold expPolicy
  rw [← Finset.sum_div, div_self hpos.ne']

/-- harmonic-type bound -/
theorem harm_aux (c : ℕ) : ∑ n ∈ Finset.range (c + 2), (1 : ℝ) / max 1 (n : ℝ) ≤ 2 + Real.log (c + 1) := by
  induction c with
  | zero => norm_num [Finset.sum_range_succ]
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have hc : (0:ℝ) < c + 1 := by positivity
    have hmax : max 1 ((c + 2 : ℕ) : ℝ) = (c + 2 : ℝ) := by
      rw [max_eq_right]; push_cast; ring_nf; norm_num; linarith
    rw [hmax]
    have key : (1:ℝ) / (c + 2) ≤ Real.log ((c:ℝ) + 1 + 1) - Real.log (c + 1) := by
      rw [← Real.log_div (by positivity) hc.ne']
      have h1 := Real.log_le_sub_one_of_pos (x := ((c:ℝ) + 1) / (c + 1 + 1)) (by positivity)
      rw [Real.log_div hc.ne' (by positivity)] at h1
      rw [Real.log_div (by positivity) hc.ne']
      have : ((c:ℝ) + 1) / (c + 1 + 1) - 1 = -(1 / (c + 2)) := by field_simp; ring
      linarith
    push_cast at ih ⊢
    linarith

theorem harm_le (m K : ℕ) (hm : m ≤ K) :
    ∑ n ∈ Finset.range m, (1 : ℝ) / max 1 (n : ℝ) ≤ 2 + Real.log K := by
  have hlogK : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  rcases m with _ | _ | m
  · simp; linarith
  · simp; linarith
  · have := harm_aux m
    have h2 : Real.log ((m:ℝ) + 1) ≤ Real.log K := by
      apply Real.log_le_log (by positivity); exact_mod_cast (by omega : m + 1 ≤ K)
    calc _ ≤ 2 + Real.log (m + 1) := this
      _ ≤ _ := by linarith

/-- the visit sum along a run -/
theorem visit_sum (v : ℕ → Prop) [DecidablePred v] (K : ℕ) :
    ∑ j ∈ Finset.range K, (if v j then (1:ℝ) / max 1 (((Finset.range j).filter v).card : ℝ) else 0)
      = ∑ n ∈ Finset.range ((Finset.range K).filter v).card, (1 : ℝ) / max 1 (n : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hv : v K
    · simp only [hv, if_true]
      rw [Finset.card_insert_of_notMem (by simp), Finset.sum_range_succ]
    · simp [hv]


theorem sum_Icc_one (K : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ j ∈ Finset.range K, f (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

open Classical in
/-- at most `H` pairs are visited in one trajectory -/
theorem visit_count_le {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (τ : ℕ → St × A) :
    ∑ s, ∑ a, (if τ (L.layer s) = (s, a) then (1:ℝ) else 0) ≤ H := by
  classical
  have h1 : ∀ s, ∑ a, (if τ (L.layer s) = (s, a) then (1:ℝ) else 0)
      = if (τ (L.layer s)).1 = s then 1 else 0 := by
    intro s
    by_cases hs : (τ (L.layer s)).1 = s
    · rw [if_pos hs, Finset.sum_eq_single (τ (L.layer s)).2]
      · simp [Prod.ext_iff, hs]
      · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h]
      · simp
    · rw [if_neg hs]; apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro h; apply hs; rw [h]
  simp_rw [h1]
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun s => (τ (L.layer s)).1 = s)).card ≤ (Finset.range H).card := by
    apply Finset.card_le_card_of_injOn L.layer
    · intro s _; simp [L.layer_lt s]
    · intro s hs s' hs' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
      rw [← hs, ← hs', heq]
  simp at this; exact_mod_cast this

theorem A14_fixed (C : ℝ) (hC : 32 ≤ C) (St A : Type) [Fintype St] [DecidableEq St] [Fintype A]
    [Nonempty A] (H K : ℕ) (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 1 ≤ K) :
    tapeMeasure St A K H (eventA14 K L P ℓ (tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ))ᶜ
      ≤ ENNReal.ofReal (δ / 32) := by
  classical
  set p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ with hp
  set μ := tapeMeasure St A K H with hμ
  have hH : 0 < H := lt_of_le_of_lt (Nat.zero_le _) (L.layer_lt L.s0)
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  obtain ⟨hle, hmono, hfac, htraj, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Tape St A K H)) :=
    ⟨tapeFilt St A K H, fun i j hij => hmono i j hij, hle⟩
  let vis : ℕ → St → A → Tape St A K H → ℝ := fun j s a ω =>
    if alg1Traj L P ℓ p ω j (L.layer s) = (s, a) then 1 else 0
  let N : ℕ → St → A → Tape St A K H → ℝ := fun j s a ω => max 1 (alg1Visits L P ℓ p ω j s a : ℝ)
  let Y : ℕ → Tape St A K H → ℝ := fun j ω => ∑ s, ∑ a, vis j s a ω / N j s a ω
  let X : ℕ → Tape St A K H → ℝ := fun k ω => if k = 0 then 0 else Y (k - 1) ω
  have hN1 : ∀ j s a ω, 1 ≤ N j s a ω := fun j s a ω => le_max_left _ _
  have hNm : ∀ j s a, Measurable[tapeFilt St A K H j] (N j s a) := by
    intro j s a
    obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := hfac j
    have : N j s a = fun ω => (fun x => max 1 ((Φ x).visits s a : ℝ)) (d ω) := by
      funext ω; simp only [N, alg1Visits, hΦ ω]
    rw [this]; exact measurable_of_fibers (m := tapeFilt St A K H j) (β := ℝ) d hd (fun x => max 1 ((Φ x).visits s a : ℝ))
  have hvism : ∀ j s a, Measurable[tapeFilt St A K H (j + 1)] (vis j s a) := by
    intro j s a
    letI := tapeFilt St A K H (j + 1)
    exact Measurable.ite (htraj j (L.layer s) (s, a)) measurable_const measurable_const
  have hvis01 : ∀ j s a ω, 0 ≤ vis j s a ω ∧ vis j s a ω ≤ 1 := by
    intro j s a ω; simp only [vis]; split_ifs <;> norm_num
  have hYm : ∀ j, Measurable[tapeFilt St A K H (j + 1)] (Y j) := by
    intro j
    letI := tapeFilt St A K H (j + 1)
    refine Finset.measurable_sum _ (fun s _ => Finset.measurable_sum _ (fun a _ => ?_))
    exact (hvism j s a).div ((hNm j s a).mono (hmono _ _ (Nat.le_succ j)) le_rfl)
  have hY0 : ∀ j ω, 0 ≤ Y j ω := fun j ω =>
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      div_nonneg (hvis01 j s a ω).1 (by linarith [hN1 j s a ω])
  have hYH : ∀ j ω, Y j ω ≤ H := by
    intro j ω
    calc Y j ω ≤ ∑ s, ∑ a, vis j s a ω := by
          apply Finset.sum_le_sum; intro s _; apply Finset.sum_le_sum; intro a _
          exact div_le_self (hvis01 j s a ω).1 (hN1 j s a ω)
      _ ≤ H := visit_count_le L (alg1Traj L P ℓ p ω j)
  have hX0 : ∀ k ω, 0 ≤ X k ω := by intro k ω; simp only [X]; split_ifs; rfl; exact hY0 _ _
  have hXH : ∀ k ω, X k ω ≤ H := by intro k ω; simp only [X]; split_ifs; positivity; exact hYH _ _
  have hXm : ∀ k, Measurable[tapeFilt St A K H k] (X k) := by
    intro k
    rcases k with _ | k
    · simp only [X, if_pos]; exact measurable_const
    · have : X (k + 1) = Y k := by funext ω; simp [X]
      rw [this]; exact hYm k
  have hXa : Adapted ℱ X := fun k => hXm k
  have hXmeas : ∀ k, Measurable (X k) := fun k => (hXm k).mono (hle k) le_rfl
  have hXint : ∀ k, Integrable (X k) μ := fun k =>
    Integrable.of_bound (hXmeas k).aestronglyMeasurable H
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 k ω)]; exact hXH k ω)
  have hX2 : ∀ k, MemLp (X k) 2 μ := fun k =>
    MemLp.of_bound (hXmeas k).aestronglyMeasurable H
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 k ω)]; exact hXH k ω)
  have hD2 := lemma_D_2 μ ℱ X K hXa hX0 hX2 (1 / H) (δ / 32) (by positivity) (by positivity)
    (by linarith)
  -- conditional expectation of Y
  have hcond : ∀ j, j < K → μ[Y j | tapeFilt St A K H j] =ᵐ[μ]
      fun ω => ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω j) s a / N j s a ω := by
    intro j hj
    have hint : ∀ s a, Integrable (fun ω => vis j s a ω / N j s a ω) μ := by
      intro s a
      refine Integrable.of_bound (((hvism j s a).div ((hNm j s a).mono
        (hmono _ _ (Nat.le_succ j)) le_rfl)).mono (hle _) le_rfl).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hvis01 j s a ω).1 (by linarith [hN1 j s a ω]))]
      exact (div_le_self (hvis01 j s a ω).1 (hN1 j s a ω)).trans (hvis01 j s a ω).2
    have hYsum : Y j = ∑ s, ∑ a, (fun ω => vis j s a ω / N j s a ω) := by
      funext ω; simp [Y, Finset.sum_apply]
    rw [hYsum]
    refine (condExp_finsetSum (fun s _ => integrable_finsetSum' _ (fun a _ => hint s a)) _).trans ?_
    have hinner : ∀ s, μ[∑ a, (fun ω => vis j s a ω / N j s a ω) | tapeFilt St A K H j] =ᵐ[μ]
        fun ω => ∑ a, occ L P (alg1Policy L P ℓ p ω j) s a / N j s a ω := by
      intro s
      refine (condExp_finsetSum (fun a _ => hint s a) _).trans ?_
      have hone : ∀ a, μ[(fun ω => vis j s a ω / N j s a ω) | tapeFilt St A K H j] =ᵐ[μ]
          fun ω => occ L P (alg1Policy L P ℓ p ω j) s a / N j s a ω := by
        intro a
        have hcd := Infra.traj_condExp L P hP ℓ p j hj (L.layer s) (L.layer_lt s)
          (fun ω t => (if t (Fin.last (L.layer s)) = (s, a) then (1:ℝ) else 0) / N j s a ω)
          (fun t => by
            letI := tapeFilt St A K H j
            exact measurable_const.div (hNm j s a))
          ⟨1, fun ω t => by
            rw [abs_of_nonneg (div_nonneg (by split_ifs <;> norm_num) (by linarith [hN1 j s a ω]))]
            exact (div_le_self (by split_ifs <;> norm_num) (hN1 j s a ω)).trans
              (by split_ifs <;> norm_num)⟩
        have hfun : (fun ω => (if (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω j i)
            (Fin.last (L.layer s)) = (s, a) then (1:ℝ) else 0) / N j s a ω) =
            fun ω => vis j s a ω / N j s a ω := by
          funext ω; simp [vis, Fin.val_last]
        rw [hfun] at hcd
        refine hcd.trans (Filter.Eventually.of_forall fun ω => ?_)
        have hs := (Infra.trajProb_sums L P hP (alg1Policy L P ℓ p ω j)
          (expPolicy_isPolicy _ _)).2.1 (L.layer s) (L.layer_lt s) s a rfl
        simp only
        rw [← hs, Finset.sum_div]
        apply Finset.sum_congr rfl; intro t _; ring
      refine (eventuallyEq_sum (fun a _ => hone a)).trans ?_
      exact Filter.Eventually.of_forall fun ω => by simp [Finset.sum_apply]
    refine (eventuallyEq_sum (fun s _ => hinner s)).trans ?_
    exact Filter.Eventually.of_forall fun ω => by simp [Finset.sum_apply]

  have hcond2 : ∀ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] =ᵐ[μ]
      fun ω => ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω (k - 1)) s a / N (k - 1) s a ω := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    have : X k = Y (k - 1) := by funext ω; simp only [X]; rw [if_neg (by omega)]
    rw [this]
    exact hcond (k - 1) (by omega)
  have hsq : ∀ k ∈ Finset.Icc 1 K, μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ≤ᵐ[μ]
      fun ω => (H : ℝ) * μ[X k | ℱ (k - 1)] ω := by
    intro k _
    have hm : μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ≤ᵐ[μ] μ[(H : ℝ) • X k | ℱ (k - 1)] := by
      apply condExp_mono ((hX2 k).integrable_sq) ((hXint k).smul (H : ℝ))
      refine Filter.Eventually.of_forall fun ω => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [hX0 k ω, hXH k ω]
    refine hm.trans (Filter.EventuallyEq.le ?_)
    refine (condExp_smul (H : ℝ) (X k) _).trans ?_
    exact Filter.Eventually.of_forall fun ω => by simp
  have hae : ∀ᵐ ω ∂μ, ∀ k, k ∈ Finset.Icc 1 K →
      (μ[X k | ℱ (k - 1)] ω =
        ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω (k - 1)) s a / N (k - 1) s a ω) ∧
      μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ω ≤ (H : ℝ) * μ[X k | ℱ (k - 1)] ω := by
    rw [ae_all_iff]; intro k
    by_cases hk : k ∈ Finset.Icc 1 K
    · filter_upwards [hcond2 k hk, hsq k hk] with ω h1 h2
      exact fun _ => ⟨h1, h2⟩
    · exact Filter.Eventually.of_forall fun ω h => absurd h hk
  -- positivity of the parameters
  have hS : (1:ℝ) ≤ Fintype.card St := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨L.s0⟩
  have hA : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hprod : 32 ≤ C * Fintype.card St * Fintype.card A * H * K := by
    have h1 : (1:ℝ) ≤ (Fintype.card St : ℝ) * Fintype.card A := one_le_mul_of_one_le_of_one_le hS hA
    have h2 : (1:ℝ) ≤ (Fintype.card St : ℝ) * Fintype.card A * H := one_le_mul_of_one_le_of_one_le h1 hH1
    have h3 : (1:ℝ) ≤ (Fintype.card St : ℝ) * Fintype.card A * H * K :=
      one_le_mul_of_one_le_of_one_le h2 hK1
    calc (32:ℝ) ≤ C * 1 := by linarith
      _ ≤ C * ((Fintype.card St : ℝ) * Fintype.card A * H * K) := by gcongr
      _ = _ := by ring
  have hlog : Real.log (1 / (δ / 32)) ≤ p.iota := by
    have hx : (1:ℝ) ≤ 32 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hy : 32 / δ ≤ C * Fintype.card St * Fintype.card A * H * K / δ :=
      div_le_div_of_nonneg_right hprod hδ0.le
    have e1 : Real.log (1 / (δ / 32)) = Real.log (32 / δ) := by congr 1; field_simp
    rw [e1]
    have h0 : 0 ≤ Real.log (32 / δ) := Real.log_nonneg hx
    have h1 : Real.log (32 / δ) ≤ Real.log (C * Fintype.card St * Fintype.card A * H * K / δ) :=
      Real.log_le_log (by positivity) hy
    show _ ≤ 2 * Real.log (C * (Fintype.card St : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * (K : ℝ) / δ)
    linarith
  have hιpos : 0 < p.iota := by
    show 0 < 2 * Real.log (C * (Fintype.card St : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * (K : ℝ) / δ)
    have : 1 < C * (Fintype.card St : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * (K : ℝ) / δ := by
      rw [lt_div_iff₀ hδ0]; linarith
    linarith [Real.log_pos this]
  have hM : 1 ≤ p.M := by
    show 1 ≤ Nat.ceil (4 * p.iota / p.theta)
    rw [Nat.one_le_ceil_iff]
    have hν : 0 ≤ p.nu := by show 0 ≤ 10 * p.iota ^ 2; positivity
    have hη : 0 < p.eta := by
      show 0 < min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0:ℕ):ℝ))))
        (Real.sqrt ((H * Real.log (Fintype.card A) + p.iota ^ 3) /
          ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * (Fintype.card St) * (Fintype.card A) * K)))
      have hlA : 0 ≤ Real.log (Fintype.card A) := Real.log_nonneg hA
      apply lt_min
      · have : 0 < C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0:ℕ):ℝ)) := by
          have : (0:ℝ) < C := by linarith
          simp only [Nat.cast_zero, add_zero]; positivity
        positivity
      · apply Real.sqrt_pos.2
        apply div_pos (by positivity)
        have : (0:ℝ) < p.nu + H := by linarith
        positivity
    have hθ : 0 < p.theta := by
      show 0 < C ^ 2 * p.eta * (H : ℝ) ^ 2 * (p.nu + H) * p.iota
      have : (0:ℝ) < p.nu + H := by linarith
      have : (0:ℝ) < C := by linarith
      positivity
    positivity
  have hνp : 0 ≤ p.nu := by show 0 ≤ 10 * p.iota ^ 2; positivity
  -- the deterministic visit sum
  have hvisit : ∀ ω, ∑ j ∈ Finset.range K, Y j ω ≤
      Fintype.card St * Fintype.card A * (2 + Real.log K) := by
    intro ω
    have hinv := (Infra.run_invariants L P ℓ p hM hνp ω).2.2.2.2.2.2.2.2.2.2
    have : ∑ j ∈ Finset.range K, Y j ω = ∑ s, ∑ a, ∑ j ∈ Finset.range K,
        (if alg1Traj L P ℓ p ω j (L.layer s) = (s, a) then (1:ℝ) / max 1
          (((Finset.range j).filter (fun k => alg1Traj L P ℓ p ω k (L.layer s) = (s, a))).card : ℝ)
          else 0) := by
      simp only [Y]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro j hj
      simp only [vis, N, alg1Visits]
      rw [hinv j s a (Finset.mem_range.1 hj).le]
      split_ifs <;> simp
    rw [this]
    calc _ ≤ ∑ s : St, ∑ a : A, (2 + Real.log K) := by
          apply Finset.sum_le_sum; intro s _; apply Finset.sum_le_sum; intro a _
          rw [visit_sum]
          apply harm_le
          exact (Finset.card_filter_le _ _).trans (by simp)
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  refine (measure_mono_ae ?_).trans hD2
  filter_upwards [hae] with ω hω
  intro hc
  by_contra hb
  apply hc
  replace hb := not_lt.1 hb
  rw [eventA14, Set.mem_setOf_eq]
  have hE : ∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω = ∑ j ∈ Finset.range K, ∑ s, ∑ a,
      occ L P (alg1Policy L P ℓ p ω j) s a / max 1 (alg1Visits L P ℓ p ω j s a : ℝ) := by
    rw [sum_Icc_one]; apply Finset.sum_congr rfl; intro j hj
    rw [(hω (j + 1) (Finset.mem_Icc.2 ⟨by omega, by simp at hj; omega⟩)).1]
    simp [N]
  have hE2 : ∑ k ∈ Finset.Icc 1 K, μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ω ≤
      (H : ℝ) * ∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => (hω k hk).2
  have hX : ∑ k ∈ Finset.Icc 1 K, X k ω = ∑ j ∈ Finset.range K, Y j ω := by
    rw [sum_Icc_one]; apply Finset.sum_congr rfl; intro j _; simp [X]
  rw [hX] at hb
  rw [← hE]
  have hv := hvisit ω
  have key : 1 / (H:ℝ) / 2 * ∑ k ∈ Finset.Icc 1 K, μ[(fun ω' => X k ω' ^ 2) | ℱ (k - 1)] ω ≤
      (∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω) / 2 := by
    have : 1 / (H:ℝ) / 2 * ((H : ℝ) * ∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω) =
        (∑ k ∈ Finset.Icc 1 K, μ[X k | ℱ (k - 1)] ω) / 2 := by field_simp
    rw [← this]; apply mul_le_mul_of_nonneg_left hE2; positivity
  have hdiv : Real.log (1 / (δ / 32)) / (1 / (H:ℝ)) = H * Real.log (1 / (δ / 32)) := by
    field_simp
  rw [hdiv] at hb
  have hHl : (H:ℝ) * Real.log (1 / (δ / 32)) ≤ H * p.iota := mul_le_mul_of_nonneg_left hlog hHr.le
  nlinarith

end A14Aux

theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (eventA14 K L P ℓ p)ᶜ ≤ ENNReal.ofReal (δ / 32) := by
  refine ⟨32, fun C hC St A _ _ _ _ H K L P hP ℓ _ δ hδ0 hδ1 hK => ?_⟩
  exact A14Aux.A14_fixed C hC St A H K L P hP ℓ δ hδ0 hδ1 hK
