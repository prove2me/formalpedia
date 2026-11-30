-- Prove2me | solution 1 for phase_cost_finiteDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:41.753919+00:00
-- url     : https://prove2.me/submissions/ff2ef7b9-bd5a-4267-9621-281a497bf8ee

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c9.hex_a9.Thm_kyFan_mono
public import Theorems.hex_e0.hex_8f.Thm_kyFan_ne_top
public import Theorems.hex_5e.hex_29.Thm_lipschitzWith_kyFan_toReal
public import Theorems.hex_29.hex_47.Thm_exists_phaseLift
public import Theorems.hex_39.hex_d3.Thm_crossingMult_eq_card
public import Theorems.hex_e4.hex_84.Thm_mul_card_le_of_strictMonoOn
public import Theorems.hex_63.hex_6d.Thm_exists_finset_card_le_sum
public import Theorems.hex_a4.hex_52.Thm_P2M_IsPhaseLift_strictMonoOn__42566f9f4bb1
public import Theorems.hex_92.hex_24.Thm_IsPhaseLift_sum_le_integral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
theorem _root_.solution {V A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t)) (hAc : ContinuousOn A (Icc 0 b))
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hAsp : ∀ t ∈ Ioo 0 b, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A t x⟫_ℂ)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.pi) :
    crossingCount V α (Ioo 0 b) < ⊤ ∧
      ∀ m : ℕ, (m : ℕ∞) ≤ crossingCount V α (Ioo 0 b) →
        ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (A t) := by
  classical
  obtain ⟨lam, hl⟩ := exists_phaseLift (n := finrank ℂ F) rfl hb hVu hV0 hVc hVd hAs
  have hmono := fun k => hl.strictMonoOn' rfl hApos hAsp k
  set P : Fin (finrank ℂ F) → ℝ → Prop := fun k t => exp (lam k t * I) = exp (α * I)
  -- the crossing count of a finite set of times, branch by branch
  have hsum : ∀ s : Finset ℝ, ↑s ⊆ Ioo 0 b →
      ∑ t ∈ s, crossingMult V α t = ((∑ k, (s.filter (P k)).card : ℕ) : ℕ∞) := by
    intro s hs
    have h1 : ∀ t ∈ s, crossingMult V α t =
        ((Finset.univ.filter fun k => P k t).card : ℕ∞) := by
      intro t ht
      obtain ⟨e, he⟩ := hl.2.2.1 t (Ioo_subset_Icc_self (hs ht))
      exact crossingMult_eq_card e (fun k => lam k t) he
    rw [Finset.sum_congr rfl h1, ← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hbranch : ∀ s : Finset ℝ, ↑s ⊆ Ioo 0 b → ∀ k,
      α * (s.filter (P k)).card ≤ lam k b := by
    intro s hs k
    refine mul_card_le_of_strictMonoOn hb (hmono k) (hl.1 k) hα0 hα _ fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    exact ⟨hs ht1, ht2⟩
  set B : ℕ := ∑ k, ⌊lam k b / α⌋₊ with hB
  have hbound : ∀ s : Finset ℝ, ↑s ⊆ Ioo 0 b → ∑ k, (s.filter (P k)).card ≤ B := by
    intro s hs
    refine Finset.sum_le_sum fun k _ => Nat.le_floor ?_
    rw [le_div_iff₀ hα0, mul_comm]
    exact hbranch s hs k
  have hfin : crossingCount V α (Ioo 0 b) ≤ B := by
    refine iSup₂_le fun s hs => ?_
    rw [hsum s hs]
    exact_mod_cast hbound s hs
  refine ⟨hfin.trans_lt (ENat.coe_lt_top _), fun m hm => ?_⟩
  -- a finite set of times carrying at least `m` crossings
  obtain ⟨s, hs, hms⟩ : ∃ s : Finset ℝ, ↑s ⊆ Ioo 0 b ∧ m ≤ ∑ k, (s.filter (P k)).card := by
    by_contra hcon
    push_neg at hcon
    have hle : crossingCount V α (Ioo 0 b) ≤ ((m - 1 : ℕ) : ℕ∞) := by
      refine iSup₂_le fun s hs => ?_
      rw [hsum s hs]
      exact_mod_cast Nat.le_sub_one_of_lt (hcon s hs)
    have h1 : m ≤ m - 1 := by exact_mod_cast hm.trans hle
    have h0 : m = 0 := by omega
    have := hcon ∅ (by simp)
    simp [h0] at this
  obtain ⟨J, hJm, hJ⟩ := exists_finset_card_le_sum (fun k => (s.filter (P k)).card) hms
  have hcost : α * m ≤ ∫ t in (0 : ℝ)..b, (kyFan J.card (A t)).toReal := by
    calc α * m ≤ α * ((∑ k ∈ J, (s.filter (P k)).card : ℕ) : ℝ) := by
          gcongr
      _ = ∑ k ∈ J, α * (s.filter (P k)).card := by push_cast; rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ J, lam k b := Finset.sum_le_sum fun k _ => hbranch s hs k
      _ ≤ _ := hl.sum_le_integral rfl hb hApos hAc J
  have hgc : ContinuousOn (fun t => (kyFan J.card (A t)).toReal) (Icc 0 b) :=
    (lipschitzWith_kyFan_toReal _).continuous.comp_continuousOn hAc
  have hint : ENNReal.ofReal (∫ t in (0 : ℝ)..b, (kyFan J.card (A t)).toReal) =
      ∫⁻ t in Icc 0 b, kyFan J.card (A t) := by
    rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hgc.integrableOn_Icc
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun t => ENNReal.ofReal_toReal (kyFan_ne_top _ _)
  calc ENNReal.ofReal (α * m) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..b,
        (kyFan J.card (A t)).toReal) := ENNReal.ofReal_le_ofReal hcost
    _ = ∫⁻ t in Icc 0 b, kyFan J.card (A t) := hint
    _ ≤ ∫⁻ t in Icc 0 b, kyFan m (A t) := lintegral_mono fun t => kyFan_mono hJm _
