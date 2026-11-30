-- Prove2me | solution 1 for crossings_of_resonances
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:18:49.457231+00:00
-- url     : https://prove2.me/submissions/a2e8cc54-3a2c-405b-a744-fab00b2ce12d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7a.hex_c4.Thm_eigenphases_near_resonance
public import Theorems.hex_58.hex_da.Thm_exists_finset_of_le_crossingCount
public import Theorems.hex_87.hex_5a.Thm_countable_crossing_times_holU
public import Theorems.hex_7e.hex_5e.Thm_exists_resonance_radius
public import Theorems.hex_c6.hex_d9.Thm_countable_resonant_radii
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_7a.hex_72.Thm_crossings_of_arc
public import Theorems.hex_65.hex_c6.Thm_dirichletEigenvalue_mono
public import Theorems.hex_4c.hex_7c.Thm_exists_eigen_gap_below_two_pi
public import Theorems.hex_7c.hex_dd.Thm_exists_mem_Ioo_not_mem_of_countable
public import Theorems.hex_80.hex_8b.Thm_holonomy_path


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {m : ℕ}
    (hlam : dirichletEigenvalue (F '' ball 0 1) m ≤ ENNReal.ofReal (k ^ 2)) :
    ∃ α₀ < 2 * π, ∀ α ∈ Ioo α₀ (2 * π),
      (m : ℕ∞) ≤ crossingCount (holU F k) α (Ioo 0 1) := by
  classical
  have hball : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hG := hF.mono hball
  have hinj' := hinj.mono hball
  set c := ENNReal.ofReal (k ^ 2) with hcdef
  -- the resonance radii of the first `m` eigenvalues
  have hρ : ∀ j ∈ Finset.Icc 1 m, ∃ r ∈ Ioc (0 : ℝ) 1,
      dirichletEigenvalue (F '' ball 0 r) j = c := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
    exact exists_resonance_radius F U hU hDU hF hinj hj1
      ((dirichletEigenvalue_mono _ hjm).trans hlam)
  choose! ρ hρmem hρv using hρ
  set R := (Finset.Icc 1 m).image ρ with hR
  set J : ℝ → Finset ℕ := fun r => (Finset.Icc 1 m).filter (fun j => ρ j = r) with hJ
  have hsum : m = ∑ r ∈ R, (J r).card := by
    have := Finset.card_eq_sum_card_image ρ (Finset.Icc 1 m)
    simpa using this
  have hRmem : ∀ r ∈ R, r ∈ Ioc (0 : ℝ) 1 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    exact hρmem j hj
  -- the previous resonant radius
  set p : ℝ → ℝ := fun r =>
    (insert 0 (R.filter (· < r))).max' (Finset.insert_nonempty _ _) with hp
  have hp_lt : ∀ r ∈ R, p r < r := by
    intro r hr
    rw [hp, Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (hRmem r hr).1
    · exact (Finset.mem_filter.1 hy).2
  have hp_ge : ∀ r ∈ R, ∀ r' ∈ R, r < r' → r ≤ p r' := by
    intro r hr r' hr' hlt
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, hlt⟩))
  have hp_nonneg : ∀ r, 0 ≤ p r := fun r => Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  -- resonant radii
  set Sres := {r ∈ Ioc (0 : ℝ) 1 | ∃ j : ℕ, 1 ≤ j ∧
    dirichletEigenvalue (F '' ball 0 r) j = c} with hSresdef
  have hSres : Sres.Countable := countable_resonant_radii F U hDU hF hinj k
  -- nonresonant radii `a_r` between consecutive resonant radii
  have ha : ∀ r ∈ R, ∃ a ∈ Ioo (p r) r, a ∉ Sres := fun r hr =>
    exists_mem_Ioo_not_mem_of_countable hSres (hp_lt r hr)
  choose! a ha_mem ha_res using ha
  have ha0 : ∀ r ∈ R, 0 < a r := fun r hr => lt_of_le_of_lt (hp_nonneg r) (ha_mem r hr).1
  -- gaps below `2π` at the radii `a_r`
  have hgap : ∀ r ∈ R, ∃ α₁ < 2 * π, ∀ θ ∈ Ioo α₁ (2 * π), ∀ x : L2N,
      holU F k (a r) x = exp (θ * I) • x → x = 0 := by
    intro r hr
    have ha1 : a r < 1 := lt_of_lt_of_le (ha_mem r hr).2 (hRmem r hr).2
    exact exists_eigen_gap_below_two_pi (holonomy_path k hG hinj' hk (ha0 r hr) ha1).1
      ⟨(ha0 r hr).le, le_rfl⟩
  choose! α₁ hα₁ hα₁gap using hgap
  refine ⟨(insert π (R.image α₁)).max' (Finset.insert_nonempty _ _), ?_, ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith [pi_pos]
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
      exact hα₁ r hr
  intro α hα
  have hπα : π < α := lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) hα.1
  have hα₁α : ∀ r ∈ R, α₁ r < α := fun r hr =>
    lt_of_le_of_lt (Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))) hα.1
  have hα0 : 0 < α := by linarith [pi_pos]
  set Scr := {t ∈ Ioo 0 1 | ∃ x : L2N, x ≠ 0 ∧ holU F k t x = exp (α * I) • x} with hScrdef
  have hScr : Scr.Countable := countable_crossing_times_holU hG hinj' hk hα0 hα.2
  -- crossings in `(a_r, r)` for each resonant radius `r`
  have hloc : ∀ r ∈ R, ∃ s : Finset ℝ, ↑s ⊆ Ioo (a r) r ∧
      ((J r).card : ℕ∞) ≤ ∑ t ∈ s, crossingMult (holU F k) α t := by
    intro r hr
    have hJr : ∀ j ∈ J r, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 r) j = c := by
      intro j hj
      obtain ⟨hjI, hjr⟩ := Finset.mem_filter.1 hj
      exact ⟨(Finset.mem_Icc.1 hjI).1, hjr ▸ hρv j hjI⟩
    have hnear := eigenphases_near_resonance F U hU hDU hF hinj hk (hRmem r hr) (J r) hJr
      ⟨hπα, hα.2⟩
    obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hnear
    obtain ⟨b₁, hb₁, hb₁S⟩ := exists_mem_Ioo_not_mem_of_countable (hSres.union hScr)
      (max_lt (ha_mem r hr).2 hl : max (a r) l < r)
    have hb₁a : a r < b₁ := lt_of_le_of_lt (le_max_left _ _) hb₁.1
    have hb₁l : l < b₁ := lt_of_le_of_lt (le_max_right _ _) hb₁.1
    have hb₁1 : b₁ < 1 := lt_of_lt_of_le hb₁.2 (hRmem r hr).2
    have hnonres : ∀ j : ℕ, 1 ≤ j → dirichletEigenvalue (F '' ball 0 b₁) j ≠ c := by
      intro j hj hjv
      exact hb₁S (Or.inl ⟨⟨(ha0 r hr).trans hb₁a, hb₁1.le⟩, j, hj, hjv⟩)
    obtain ⟨u, θ, hu, hθ, heig⟩ := hlsub ⟨hb₁l, hb₁.2⟩ hnonres
    have hpath := (holonomy_path k hG hinj' hk ((ha0 r hr).trans hb₁a) hb₁1).1
    have hcr := crossings_of_arc hpath (ha0 r hr) hb₁a le_rfl hα0 hα.2
      (fun θ' hθ' x hx => hα₁gap r hr θ' ⟨lt_of_lt_of_le (hα₁α r hr) hθ'.1, hθ'.2⟩ x hx)
      (fun x hx => by
        by_contra hx0
        exact hb₁S (Or.inr ⟨⟨(ha0 r hr).trans hb₁a, hb₁1⟩, x, hx0, hx⟩))
      u hu θ hθ heig
    obtain ⟨s, hs, hsc⟩ := exists_finset_of_le_crossingCount hcr
    exact ⟨s, hs.trans (Ioo_subset_Ioo_right hb₁.2.le), hsc⟩
  choose! s hs hsc using hloc
  have hdisj : (R : Set ℝ).PairwiseDisjoint s := by
    intro r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    have h1 := hs r hr ht
    have h2 := hs r' hr' ht'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hp_ge r hr r' hr' hlt
      have := (ha_mem r' hr').1
      linarith [h1.2, h2.1]
    · have := hp_ge r' hr' r hr hlt
      have := (ha_mem r hr).1
      linarith [h1.1, h2.2]
  have hsub : ↑(R.biUnion s) ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    rw [Finset.coe_biUnion] at ht
    simp only [Set.mem_iUnion, Finset.mem_coe] at ht
    obtain ⟨r, hr, htr⟩ := ht
    have h1 := hs r hr htr
    exact ⟨(ha0 r hr).trans h1.1, lt_of_lt_of_le h1.2 (hRmem r hr).2⟩
  calc (m : ℕ∞) = ∑ r ∈ R, ((J r).card : ℕ∞) := by
        conv_lhs => rw [hsum]
        push_cast; rfl
    _ ≤ ∑ r ∈ R, ∑ t ∈ s r, crossingMult (holU F k) α t := Finset.sum_le_sum hsc
    _ = ∑ t ∈ R.biUnion s, crossingMult (holU F k) α t := (Finset.sum_biUnion hdisj).symm
    _ ≤ crossingCount (holU F k) α (Ioo 0 1) := le_iSup₂_of_le (R.biUnion s) hsub le_rfl
