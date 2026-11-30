-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_wLower_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:22:31.987109+00:00
-- url     : https://prove2.me/submissions/d683b500-84b2-4424-b399-152da1337dbf

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_e3.hex_e7.Thm_FeinbergLiang_ACOE_inventory_relvalue_subseq
import Theorems.hex_2a.hex_7f.Thm_FeinbergLiang_ACOE_inventory_acoe_limit_policy
import Theorems.hex_ea.hex_b7.Thm_FeinbergLiang_ACOE_avgCost_stationary_le_of_super
import Theorems.hex_4e.hex_40.Thm_FeinbergLiang_ACOE_limsup_vDisc_le_avgCost
import Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
import Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_MAIN_G0


lemma family (D : InventoryData) : ∃ p : ℝ → ℝ × ℝ, ∀ β ∈ Set.Ico (0 : ℝ) 1,
    alphaStar D < (β : EReal) → (p β).1 ≤ (p β).2 ∧ IsDiscOptimal (inventoryMDP D)
      (Policy.ofStationary (sSPolicy (p β).1 (p β).2) (measurable_sSPolicy _ _)) β := by
  have hex : ∀ β : ℝ, ∃ p : ℝ × ℝ, β ∈ Set.Ico (0 : ℝ) 1 → alphaStar D < (β : EReal) →
      p.1 ≤ p.2 ∧ IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy p.1 p.2) (measurable_sSPolicy _ _)) β := by
    intro β
    by_cases h : β ∈ Set.Ico (0 : ℝ) 1 ∧ alphaStar D < (β : EReal)
    · obtain ⟨-, -, -, -, s, S, hsS, hopt⟩ := inventory_discounted_structure D β h.1 h.2
      exact ⟨(s, S), fun _ _ => ⟨hsS, hopt⟩⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p hp using hex
  exact ⟨p, hp⟩


lemma limsup_le (D : InventoryData) (β : ℕ → ℝ) (hβ : IsDiscountSeq β)
    (hβ0 : alphaStar D < (β 0 : EReal)) (w : ℝ≥0∞)
    (hwt : Tendsto (fun n => ENNReal.ofReal (1 - β n) * mDisc (inventoryMDP D) (β n)) atTop (𝓝 w)) :
    limsup (fun α : ℝ => ENNReal.ofReal (1 - α) * mDisc (inventoryMDP D) α) (𝓝[<] 1) ≤ w := by
  obtain ⟨hcm, -⟩ := inventory_basic D
  obtain ⟨ψ, hψ, ℓ, hℓ, hℓt, hfin, hpt, hunif, hcont, -⟩ := inventory_relvalue_subseq D β hβ hβ0
  have hℓw : ℓ = w := tendsto_nhds_unique hℓt (hwt.comp hψ.tendsto_atTop)
  subst hℓw
  set ũ := uTilde (inventoryMDP D) (β ∘ ψ)
  obtain ⟨-, hfam⟩ := inventory_acoe_limit_policy D β hβ hβ0 ψ hψ ℓ hℓ hℓt ũ hfin hcont hunif
  obtain ⟨p, hp⟩ := family D
  obtain ⟨⟨ψ', hψ', sS, hsS⟩, hlim⟩ := hfam (fun β => (p β).1) (fun β => (p β).2) hp
  obtain ⟨-, hACOE⟩ := hlim ψ' hψ' sS hsS
  have hũm : Measurable ũ := by
    have : ũ = fun x => ENNReal.ofReal (ũ x).toReal :=
      funext fun x => (ENNReal.ofReal_toReal (hfin x)).symm
    rw [this]; exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hϕ := measurable_sSPolicy sS.1 sS.2
  have h3 := avgCost_stationary_le_of_super (inventoryMDP D) hcm (sSPolicy sS.1 sS.2) hϕ ũ hũm ℓ
    (fun x => (hACOE x).symm.le) 0 (hfin 0)
  have h5 := (limsup_vDisc_le_avgCost (inventoryMDP D) hcm (Policy.ofStationary _ hϕ) 0).1
  refine le_trans ?_ (h5.trans h3)
  refine limsup_le_limsup (Eventually.of_forall fun α => ?_)
  refine mul_le_mul_right ?_ _
  exact (iInf_le _ (0 : ℝ)).trans (iInf_le _ _)

end FLA_MAIN_G0

open FLA_MAIN_G0

theorem solution (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) :
    wLower (inventoryMDP D) ≠ ⊤ ∧
    Tendsto (fun n => ENNReal.ofReal (1 - α n) * mDisc (inventoryMDP D) (α n)) atTop
      (𝓝 (wLower (inventoryMDP D))) := by
  set F : ℝ → ℝ≥0∞ := fun α => ENNReal.ofReal (1 - α) * mDisc (inventoryMDP D) α with hF
  have hα0I : α 0 ∈ Set.Ico (0 : ℝ) 1 := hα.1 0
  obtain ⟨b, -, -, -, -, -, -, -, -, -, -, hmb, -⟩ := inventory_uniform_bounds D (α 0) hα0I hα0
  have hev : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  -- finiteness
  have hlsb : limsup F (𝓝[<] (1 : ℝ)) ≤ ENNReal.ofReal b := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with β hβ
    exact hmb β ⟨hβ.1.le, hβ.2⟩
  have hliminf_le : wLower (inventoryMDP D) ≤ limsup F (𝓝[<] (1 : ℝ)) := liminf_le_limsup
  have hw : wLower (inventoryMDP D) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hliminf_le.trans hlsb)
  -- a sequence realising the liminf
  obtain ⟨x, hxF, hx⟩ := exists_seq_tendsto_liminf (f := 𝓝[<] (1 : ℝ)) (u := F)
  have hx1 : Tendsto x atTop (𝓝 1) := tendsto_nhdsWithin_iff.1 hx |>.1
  have hxlt : ∀ᶠ n in atTop, x n < 1 := tendsto_nhdsWithin_iff.1 hx |>.2
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq' (· ≤ ·) x
  have hgx : Tendsto (fun n => x (g n)) atTop (𝓝 1) := hx1.comp g.strictMono.tendsto_atTop
  have hglt : ∀ᶠ n in atTop, x (g n) < 1 := g.strictMono.tendsto_atTop.eventually hxlt
  have hmono : ∀ n, x (g n) ≤ x (g (n + 1)) := by
    rcases hg with hg | hg
    · exact hg
    · exfalso
      obtain ⟨N, hN⟩ := eventually_atTop.1 hglt
      have h0 := hN N le_rfl
      have hev2 : ∀ᶠ n in atTop, x (g N) < x (g n) := hgx.eventually (lt_mem_nhds h0)
      obtain ⟨M, hM⟩ := eventually_atTop.1 hev2
      have := hM (max M (N + 1)) (le_max_left _ _)
      exact hg N (max M (N + 1)) (by omega) this.le
  have hgm : Monotone (fun n => x (g n)) := monotone_nat_of_le_succ hmono
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hgx.eventually (lt_mem_nhds hα0I.2)).and hglt)
  set β : ℕ → ℝ := fun j => x (g (j + N)) with hβdef
  have hβge : ∀ j, α 0 < β j := fun j => (hN (j + N) (by omega)).1
  have hβ : IsDiscountSeq β := by
    refine ⟨fun j => ⟨hα0I.1.trans (hβge j).le, (hN (j + N) (by omega)).2⟩, ?_, ?_⟩
    · intro i j hij; exact hgm (by omega)
    · exact hgx.comp (tendsto_add_atTop_nat N)
  have hβ0 : alphaStar D < (β 0 : EReal) :=
    lt_of_lt_of_le hα0 (EReal.coe_le_coe_iff.2 (hβge 0).le)
  have hβF : Tendsto (fun n => ENNReal.ofReal (1 - β n) * mDisc (inventoryMDP D) (β n)) atTop
      (𝓝 (wLower (inventoryMDP D))) :=
    (hxF.comp g.strictMono.tendsto_atTop).comp (tendsto_add_atTop_nat N)
  have hls := limsup_le D β hβ hβ0 _ hβF
  have hTend : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (wLower (inventoryMDP D))) :=
    tendsto_of_liminf_eq_limsup rfl (le_antisymm hls hliminf_le)
  have hα1 : Tendsto α atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hα.2.2, Eventually.of_forall fun n => (hα.1 n).2⟩
  exact ⟨hw, hTend.comp hα1⟩
