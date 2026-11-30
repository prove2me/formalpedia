-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_acoe_limit_policy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:18:51.125461+00:00
-- url     : https://prove2.me/submissions/77282b5e-505b-4bf0-abf7-2933c9e97fb4

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
import Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
import Theorems.hex_78.hex_15.Thm_FeinbergLiang_ACOE_vDisc_stationary_eq
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_LIM

lemma meas_cont_of_fin (f : ℝ → ℝ≥0∞) (hf : ∀ x, f x ≠ ⊤)
    (hc : Continuous fun x => (f x).toReal) : Measurable f ∧ Continuous f := by
  have : f = fun x => ENNReal.ofReal (f x).toReal := by
    funext x; rw [ENNReal.ofReal_toReal (hf x)]
  have hc' : Continuous f := by rw [this]; exact ENNReal.continuous_ofReal.comp hc
  exact ⟨hc'.measurable, hc'⟩

lemma split_m (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (m : ℝ≥0∞) :
    m = ENNReal.ofReal (1 - β) * m + ENNReal.ofReal β * m := by
  rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hβ.2]) hβ.1]
  simp

lemma lint_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ≥0∞) (m : ℝ≥0∞) :
    ∫⁻ d, (g d + m) ∂μ = ∫⁻ d, g d ∂μ + m := by
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

lemma conv_le (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m ux c : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (hm : m ≠ ⊤)
    (h : ux + m ≤ c + ENNReal.ofReal β * ∫⁻ d, (g d + m) ∂μ) :
    ENNReal.ofReal (1 - β) * m + ux ≤ c + ENNReal.ofReal β * ∫⁻ d, g d ∂μ := by
  rw [lint_add_const, mul_add] at h
  have hfin : ENNReal.ofReal β * m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
  have e := split_m β hβ m
  have h2 : (ENNReal.ofReal (1 - β) * m + ux) + ENNReal.ofReal β * m ≤
      (c + ENNReal.ofReal β * ∫⁻ d, g d ∂μ) + ENNReal.ofReal β * m := by
    calc (ENNReal.ofReal (1 - β) * m + ux) + ENNReal.ofReal β * m
        = ux + (ENNReal.ofReal (1 - β) * m + ENNReal.ofReal β * m) := by ring
      _ = ux + m := by rw [← e]
      _ ≤ _ := h.trans_eq (add_assoc _ _ _).symm
  exact (ENNReal.add_le_add_iff_right hfin).mp h2

lemma conv_eq (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m ux c : ℝ≥0∞) (g : ℝ → ℝ≥0∞) (hm : m ≠ ⊤)
    (h : ux + m = c + ENNReal.ofReal β * ∫⁻ d, (g d + m) ∂μ) :
    ENNReal.ofReal (1 - β) * m + ux = c + ENNReal.ofReal β * ∫⁻ d, g d ∂μ := by
  rw [lint_add_const, mul_add] at h
  have hfin : ENNReal.ofReal β * m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
  have e := split_m β hβ m
  have h2 : (ENNReal.ofReal (1 - β) * m + ux) + ENNReal.ofReal β * m =
      (c + ENNReal.ofReal β * ∫⁻ d, g d ∂μ) + ENNReal.ofReal β * m := by
    calc (ENNReal.ofReal (1 - β) * m + ux) + ENNReal.ofReal β * m
        = ux + (ENNReal.ofReal (1 - β) * m + ENNReal.ofReal β * m) := by ring
      _ = ux + m := by rw [← e]
      _ = _ := h.trans (add_assoc _ _ _).symm
  exact (ENNReal.add_left_inj hfin).mp h2

lemma joint_conv (μ : Measure ℝ) (F : ℕ → ℝ → ℝ≥0∞) (G U Ub : ℝ → ℝ≥0∞)
    (hFm : ∀ k, Measurable (F k)) (hbd : ∀ k z, F k z ≤ U z)
    (hUb : ∀ z w : ℝ, |z - w| ≤ 1 → U z ≤ Ub w) (y : ℕ → ℝ) (y0 : ℝ)
    (hy : Tendsto y atTop (𝓝 y0)) (hfin : ∫⁻ d, Ub (y0 - d) ∂μ ≠ ⊤)
    (hlim : ∀ d, Tendsto (fun k => F k (y k - d)) atTop (𝓝 (G (y0 - d)))) :
    Tendsto (fun k => ∫⁻ d, F k (y k - d) ∂μ) atTop (𝓝 (∫⁻ d, G (y0 - d) ∂μ)) := by
  apply tendsto_lintegral_filter_of_dominated_convergence (fun d => Ub (y0 - d))
  · exact Eventually.of_forall fun k => (hFm k).comp (measurable_const.sub measurable_id)
  · have : ∀ᶠ k in atTop, |y k - y0| ≤ 1 := by
      have := (Metric.tendsto_nhds.mp hy) 1 one_pos
      filter_upwards [this] with k hk
      rw [Real.dist_eq] at hk; exact hk.le
    filter_upwards [this] with k hk
    exact Eventually.of_forall fun d => (hbd k _).trans (hUb _ _ (by
      have : (y k - d) - (y0 - d) = y k - y0 := by ring
      rw [this]; exact hk))
  · exact hfin
  · exact Eventually.of_forall hlim

lemma beta_facts (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβs : alphaStar D < (β : EReal)) :
    mDisc (inventoryMDP D) β ≠ ⊤ ∧
    Measurable (uRel (inventoryMDP D) β) ∧ (∀ x, uRel (inventoryMDP D) β x ≠ ⊤) ∧
    (∀ x (a : ℝ≥0), ENNReal.ofReal (1 - β) * mDisc (inventoryMDP D) β + uRel (inventoryMDP D) β x ≤
      (inventoryMDP D).cost x a + ENNReal.ofReal β * ∫⁻ d, uRel (inventoryMDP D) β (x + a - d) ∂D.μ) ∧
    (∀ s S : ℝ, IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β → ∀ x,
      ENNReal.ofReal (1 - β) * mDisc (inventoryMDP D) β + uRel (inventoryMDP D) β x =
      (inventoryMDP D).cost x (sSPolicy s S x) +
        ENNReal.ofReal β * ∫⁻ d, uRel (inventoryMDP D) β (x + sSPolicy s S x - d) ∂D.μ) := by
  obtain ⟨hvf, hvc, -, hdcoe, -⟩ := inventory_discounted_structure D β hβ hβs
  obtain ⟨hcm, hker, -⟩ := inventory_basic D
  have hvm := (meas_cont_of_fin _ hvf hvc).1
  have hm : mDisc (inventoryMDP D) β ≠ ⊤ := ne_top_of_le_ne_top (hvf 0) (iInf_le _ 0)
  have hvu : ∀ x, vOpt (inventoryMDP D) β x = uRel (inventoryMDP D) β x + mDisc (inventoryMDP D) β :=
    fun x => (tsub_add_cancel_of_le (iInf_le _ x)).symm
  have hum : Measurable (uRel (inventoryMDP D) β) := hvm.sub measurable_const
  refine ⟨hm, hum, fun x => ne_top_of_le_ne_top (hvf x) tsub_le_self, ?_, ?_⟩
  · intro x a
    have h := hdcoe x a
    rw [hker x a _ hvm] at h
    simp only [hvu] at h
    exact conv_le β hβ D.μ _ _ _ _ hm h
  · intro s S hopt x
    have h := (vDisc_stationary_eq (inventoryMDP D) hcm (sSPolicy s S) (measurable_sSPolicy s S) β hβ.1).2 x
    have hopt' : ∀ y, _ = _ := hopt
    simp only [hopt'] at h
    rw [hker x _ _ hvm] at h
    simp only [hvu] at h
    exact conv_eq β hβ D.μ _ _ _ _ hm h

lemma lim_eq {f c g I : ℕ → ℝ≥0∞} {A B J : ℝ≥0∞} (hf : Tendsto f atTop (𝓝 A))
    (hc : Tendsto c atTop (𝓝 B)) (hI : Tendsto I atTop (𝓝 J)) (hg : Tendsto g atTop (𝓝 1))
    (heq : ∀ᶠ k in atTop, f k = c k + g k * I k) : A = B + J := by
  have h : Tendsto (fun k => c k + g k * I k) atTop (𝓝 (B + 1 * J)) :=
    hc.add (ENNReal.Tendsto.mul hg (Or.inl one_ne_zero) hI (Or.inr ENNReal.one_ne_top))
  rw [one_mul] at h
  exact tendsto_nhds_unique hf (h.congr' (heq.mono fun k hk => hk.symm))

lemma cost_eq (D : InventoryData) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a = ENNReal.ofReal
      (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + ∫ d, D.h (x + a - d) ∂D.μ) := rfl

lemma pol_pos {s S y : ℝ} (h : y < s) : sSPolicy s S y = Real.toNNReal (S - y) := by
  simp [sSPolicy, h]

lemma pol_neg {s S y : ℝ} (h : ¬ y < s) : sSPolicy s S y = 0 := by
  simp [sSPolicy, h]

lemma tlu_comp {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (h : TendstoLocallyUniformly F f atTop)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    TendstoLocallyUniformly (fun k => F (σ k)) f atTop :=
  fun u hu x => let ⟨t, ht, h'⟩ := h u hu x; ⟨t, ht, hσ.eventually h'⟩

theorem main (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (ℓ : ℝ≥0∞)
    (hℓ : ℓ ≠ ⊤)
    (hℓt : Tendsto (fun k => ENNReal.ofReal (1 - α (ψ k)) * mDisc (inventoryMDP D) (α (ψ k)))
      atTop (𝓝 ℓ))
    (ũ : ℝ → ℝ≥0∞) (hũf : ∀ x, ũ x ≠ ⊤) (hũc : Continuous (fun x => (ũ x).toReal))
    (hconv : ∀ C : Set ℝ, IsCompact C →
      TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
        (fun x => (ũ x).toReal) atTop C) :
    (∀ x (a : ℝ≥0), ℓ + ũ x ≤ (inventoryMDP D).cost x a +
        ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, a))) ∧
    ∀ s' S' : ℝ → ℝ,
      (∀ β ∈ Set.Ico (0 : ℝ) 1, alphaStar D < (β : EReal) →
        s' β ≤ S' β ∧
        IsDiscOptimal (inventoryMDP D)
          (Policy.ofStationary (sSPolicy (s' β) (S' β)) (measurable_sSPolicy _ _)) β) →
      (∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ sS : ℝ × ℝ,
        Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS)) ∧
      ∀ ψ' : ℕ → ℕ, StrictMono ψ' → ∀ sS : ℝ × ℝ,
        Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS) →
        sS.1 ≤ sS.2 ∧ ∀ x, ℓ + ũ x = (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) +
          ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x)) := by
  obtain ⟨b, U, Ub, hb0, hUm, hUbm, hUf, hUbf, hUbint, hUUb, huU, hmb, hthr⟩ :=
    inventory_uniform_bounds D (α 0) (hα.1 0) hα0
  obtain ⟨hcm, hker, hLc, -, hLnn, -⟩ := inventory_basic D
  have hβ : ∀ n, α n ∈ Set.Ico (α 0) 1 := fun n => ⟨hα.2.1 (Nat.zero_le n), (hα.1 n).2⟩
  have hβ' : ∀ n, α n ∈ Set.Ico (0 : ℝ) 1 := hα.1
  have hβs : ∀ n, alphaStar D < (α n : EReal) :=
    fun n => lt_of_lt_of_le hα0 (EReal.coe_le_coe_iff.mpr (hβ n).1)
  have F := fun n => beta_facts D (α n) (hβ' n) (hβs n)
  obtain ⟨hũm, hũcc⟩ := meas_cont_of_fin ũ hũf hũc
  have hloc : TendstoLocallyUniformly (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
      (fun x => (ũ x).toReal) atTop :=
    (tendstoLocallyUniformly_iff_forall_isCompact).mpr hconv
  have hjoint : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ (z : ℕ → ℝ) (z0 : ℝ),
      Tendsto z atTop (𝓝 z0) →
      Tendsto (fun k => uRel (inventoryMDP D) (α (ψ (σ k))) (z k)) atTop (𝓝 (ũ z0)) := by
    intro σ hσ z z0 hz
    have h1 := (tlu_comp hloc σ hσ).tendsto_comp hũc.continuousAt hz
    have h2 := ENNReal.tendsto_ofReal h1
    simp only [ENNReal.ofReal_toReal ((F _).2.2.1 _), ENNReal.ofReal_toReal (hũf _)] at h2
    exact h2
  have hint : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ (yk : ℕ → ℝ) (y0 : ℝ),
      Tendsto yk atTop (𝓝 y0) →
      Tendsto (fun k => ∫⁻ d, uRel (inventoryMDP D) (α (ψ (σ k))) (yk k - d) ∂D.μ) atTop
        (𝓝 (∫⁻ d, ũ (y0 - d) ∂D.μ)) := by
    intro σ hσ yk y0 hy
    exact joint_conv D.μ (fun k => uRel (inventoryMDP D) (α (ψ (σ k)))) ũ U Ub
      (fun k => (F _).2.1) (fun k z => huU _ (hβ _) z) hUUb yk y0 hy (hUbint y0)
      (fun d => hjoint σ hσ (fun k => yk k - d) (y0 - d) (hy.sub_const d))
  have hgam : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop →
      Tendsto (fun k => ENNReal.ofReal (α (ψ (σ k)))) atTop (𝓝 1) := by
    intro σ hσ
    have := ENNReal.tendsto_ofReal (hα.2.2.comp (hψ.tendsto_atTop.comp hσ))
    simpa using this
  have hũU : ∀ x, ũ x ≤ U x := fun x =>
    le_of_tendsto' (hjoint id tendsto_id (fun _ => x) x tendsto_const_nhds)
      (fun k => huU _ (hβ _) x)
  refine ⟨?_, ?_⟩
  · intro x a
    have hL : Tendsto (fun k => ENNReal.ofReal (1 - α (ψ k)) * mDisc (inventoryMDP D) (α (ψ k)) +
        uRel (inventoryMDP D) (α (ψ k)) x) atTop (𝓝 (ℓ + ũ x)) :=
      hℓt.add (hjoint id tendsto_id (fun _ => x) x tendsto_const_nhds)
    have hR : Tendsto (fun k => (inventoryMDP D).cost x a + ENNReal.ofReal (α (ψ k)) *
        ∫⁻ d, uRel (inventoryMDP D) (α (ψ k)) (x + a - d) ∂D.μ) atTop
        (𝓝 ((inventoryMDP D).cost x a + 1 * ∫⁻ d, ũ (x + a - d) ∂D.μ)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul (hgam id tendsto_id) (Or.inl one_ne_zero)
        (hint id tendsto_id (fun _ => x + a) (x + a) tendsto_const_nhds)
        (Or.inr ENNReal.one_ne_top))
    have := le_of_tendsto_of_tendsto' hL hR (fun k => (F (ψ k)).2.2.2.1 x a)
    rwa [one_mul, ← hker x a ũ hũm] at this
  · intro s' S' hopt
    have hb : ∀ n, -b ≤ s' (α n) ∧ S' (α n) ≤ b ∧ s' (α n) ≤ S' (α n) := by
      intro n
      obtain ⟨hle, hon⟩ := hopt (α n) (hβ' n) (hβs n)
      obtain ⟨h1, h2⟩ := hthr (α n) (hβ n) _ _ hle hon
      exact ⟨h1, h2, hle⟩
    refine ⟨?_, ?_⟩
    · have hs : Bornology.IsBounded (Set.Icc (-b) b ×ˢ Set.Icc (-b) b) :=
        (Metric.isBounded_Icc _ _).prod (Metric.isBounded_Icc _ _)
      obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hs
        (x := fun n => (s' (α (ψ n)), S' (α (ψ n)))) (fun n =>
          ⟨⟨(hb _).1, (hb _).2.2.trans (hb _).2.1⟩,
           ⟨(hb _).1.trans (hb _).2.2, (hb _).2.1⟩⟩)
      exact ⟨φ, hφ, a, hlim⟩
    · intro ψ' hψ' sS hsS
      have hσ : Tendsto ψ' atTop atTop := hψ'.tendsto_atTop
      have hs1 : Tendsto (fun k => s' (α (ψ (ψ' k)))) atTop (𝓝 sS.1) :=
        (continuous_fst.tendsto _).comp hsS
      have hS1 : Tendsto (fun k => S' (α (ψ (ψ' k)))) atTop (𝓝 sS.2) :=
        (continuous_snd.tendsto _).comp hsS
      have hle : sS.1 ≤ sS.2 :=
        le_of_tendsto_of_tendsto' hs1 hS1 (fun k => (hb _).2.2)
      refine ⟨hle, ?_⟩
      have hℓσ := hℓt.comp hσ
      have claim : ∀ x (ak : ℕ → ℝ≥0) (as : ℝ≥0), Tendsto ak atTop (𝓝 as) →
          Tendsto (fun k => (inventoryMDP D).cost x (ak k)) atTop
            (𝓝 ((inventoryMDP D).cost x as)) →
          (∀ᶠ k in atTop, sSPolicy (s' (α (ψ (ψ' k)))) (S' (α (ψ (ψ' k)))) x = ak k) →
          ℓ + ũ x = (inventoryMDP D).cost x as + ∫⁻ d, ũ (x + as - d) ∂D.μ := by
        intro x ak as hak hc hev
        have hL : Tendsto (fun k => ENNReal.ofReal (1 - α (ψ (ψ' k))) *
            mDisc (inventoryMDP D) (α (ψ (ψ' k))) + uRel (inventoryMDP D) (α (ψ (ψ' k))) x)
            atTop (𝓝 (ℓ + ũ x)) :=
          hℓσ.add (hjoint ψ' hσ (fun _ => x) x tendsto_const_nhds)
        have hy : Tendsto (fun k => x + ((ak k : ℝ≥0) : ℝ)) atTop (𝓝 (x + (as : ℝ))) :=
          tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto _).comp hak)
        refine lim_eq hL hc (hint ψ' hσ _ _ hy) (hgam ψ' hσ) ?_
        filter_upwards [hev] with k hk
        have := (F (ψ (ψ' k))).2.2.2.2 _ _ (hopt _ (hβ' _) (hβs _)).2 x
        rw [hk] at this
        exact this
      have case2 : ∀ y, sS.1 < y → ℓ + ũ y = (inventoryMDP D).cost y 0 +
          ∫⁻ d, ũ (y - d) ∂D.μ := by
        intro y hy
        have := claim y (fun _ => 0) 0 tendsto_const_nhds tendsto_const_nhds (by
          filter_upwards [hs1.eventually (gt_mem_nhds hy)] with k hk
          exact pol_neg (not_lt.mpr hk.le))
        simpa using this
      intro x
      rw [hker x _ ũ hũm]
      rcases lt_trichotomy x sS.1 with hx | hx | hx
      · rw [pol_pos hx]
        have hpos : 0 < sS.2 - x := by linarith
        have hak : Tendsto (fun k => Real.toNNReal (S' (α (ψ (ψ' k))) - x)) atTop
            (𝓝 (Real.toNNReal (sS.2 - x))) :=
          (continuous_real_toNNReal.tendsto _).comp (hS1.sub_const x)
        apply claim x _ _ hak
        ·
          have hg : Continuous (fun r : ℝ => ENNReal.ofReal (D.K * 1 + D.cbar * r +
              ∫ d, D.h (x + r - d) ∂D.μ)) := by
            apply ENNReal.continuous_ofReal.comp
            exact (continuous_const.add (continuous_const.mul continuous_id)).add
              (hLc.comp (continuous_const.add continuous_id))
          have hr : Tendsto (fun k => ((Real.toNNReal (S' (α (ψ (ψ' k))) - x) : ℝ≥0) : ℝ)) atTop
              (𝓝 ((Real.toNNReal (sS.2 - x) : ℝ≥0) : ℝ)) :=
            (NNReal.continuous_coe.tendsto _).comp hak
          have hev : ∀ᶠ k in atTop, 0 < S' (α (ψ (ψ' k))) - x :=
            (hS1.sub_const x).eventually (lt_mem_nhds hpos)
          have hpos' : 0 < Real.toNNReal (sS.2 - x) := Real.toNNReal_pos.mpr hpos
          rw [cost_eq, if_pos hpos']
          refine ((hg.tendsto _).comp hr).congr' ?_
          filter_upwards [hev] with k hk
          rw [cost_eq, if_pos (Real.toNNReal_pos.mpr hk)]
          rfl
        · filter_upwards [hs1.eventually (lt_mem_nhds hx)] with k hk
          exact pol_pos hk
      ·
        rw [pol_neg (by rw [hx]; exact lt_irrefl _)]
        have hxj : Tendsto (fun j : ℕ => x + 1 / ((j : ℝ) + 1)) atTop (𝓝 x) := by
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          simpa using tendsto_const_nhds.add this
        have heqj : ∀ j : ℕ, ℓ + ũ (x + 1 / ((j : ℝ) + 1)) =
            (inventoryMDP D).cost (x + 1 / ((j : ℝ) + 1)) 0 +
              ∫⁻ d, ũ (x + 1 / ((j : ℝ) + 1) - d) ∂D.μ := by
          intro j
          apply case2
          have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          linarith
        have hL : Tendsto (fun j : ℕ => ℓ + ũ (x + 1 / ((j : ℝ) + 1))) atTop (𝓝 (ℓ + ũ x)) :=
          tendsto_const_nhds.add ((hũcc.tendsto x).comp hxj)
        have hc : Tendsto (fun j : ℕ => (inventoryMDP D).cost (x + 1 / ((j : ℝ) + 1)) 0) atTop
            (𝓝 ((inventoryMDP D).cost x 0)) := by
          have hg : Continuous (fun y : ℝ => (inventoryMDP D).cost y 0) := by
            have : (fun y : ℝ => (inventoryMDP D).cost y 0) =
                fun y => ENNReal.ofReal (∫ d, D.h (y - d) ∂D.μ) := by
              funext y; rw [cost_eq]; simp
            rw [this]; exact ENNReal.continuous_ofReal.comp hLc
          exact (hg.tendsto x).comp hxj
        have hI : Tendsto (fun j : ℕ => ∫⁻ d, ũ (x + 1 / ((j : ℝ) + 1) - d) ∂D.μ) atTop
            (𝓝 (∫⁻ d, ũ (x - d) ∂D.μ)) :=
          joint_conv D.μ (fun _ => ũ) ũ U Ub (fun _ => hũm) (fun _ z => hũU z) hUUb _ x hxj
            (hUbint x) (fun d => (hũcc.tendsto _).comp (hxj.sub_const d))
        have := tendsto_nhds_unique hL ((hc.add hI).congr (fun j => (heqj j).symm))
        simpa using this
      · rw [pol_neg (not_lt.mpr hx.le)]
        simpa using case2 x hx

end FLA_LIM

theorem solution (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (ℓ : ℝ≥0∞)
    (hℓ : ℓ ≠ ⊤)
    (hℓt : Tendsto (fun k => ENNReal.ofReal (1 - α (ψ k)) * mDisc (inventoryMDP D) (α (ψ k)))
      atTop (𝓝 ℓ))
    (ũ : ℝ → ℝ≥0∞) (hũf : ∀ x, ũ x ≠ ⊤) (hũc : Continuous (fun x => (ũ x).toReal))
    (hconv : ∀ C : Set ℝ, IsCompact C →
      TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
        (fun x => (ũ x).toReal) atTop C) :
    (∀ x (a : ℝ≥0), ℓ + ũ x ≤ (inventoryMDP D).cost x a +
        ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, a))) ∧
    ∀ s' S' : ℝ → ℝ,
      (∀ β ∈ Set.Ico (0 : ℝ) 1, alphaStar D < (β : EReal) →
        s' β ≤ S' β ∧
        IsDiscOptimal (inventoryMDP D)
          (Policy.ofStationary (sSPolicy (s' β) (S' β)) (measurable_sSPolicy _ _)) β) →
      (∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ sS : ℝ × ℝ,
        Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS)) ∧
      ∀ ψ' : ℕ → ℕ, StrictMono ψ' → ∀ sS : ℝ × ℝ,
        Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS) →
        sS.1 ≤ sS.2 ∧ ∀ x, ℓ + ũ x = (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) +
          ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x)) :=
  FLA_LIM.main D α hα hα0 ψ hψ ℓ hℓ hℓt ũ hũf hũc hconv
