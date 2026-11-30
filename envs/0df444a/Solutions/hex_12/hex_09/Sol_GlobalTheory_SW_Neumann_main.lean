-- Prove2me | solution 1 for GlobalTheory.SW.Neumann.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:06.376532+00:00
-- url     : https://prove2.me/submissions/2664e289-c300-4890-911b-6090e5721819

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Theorems.hex_ba.hex_82.Thm_GlobalTheory_SW_Neumann_diffOn_tsum
import Theorems.hex_1a.hex_ad.Thm_GlobalTheory_SW_Neumann_isOpen_frames
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_SW_Neumann_fac_pos
import Theorems.hex_30.hex_b5.Thm_GlobalTheory_SW_Neumann_fac_cont
import Theorems.hex_a0.hex_c8.Thm_GlobalTheory_SW_Neumann_pnorm_le_iff
import Theorems.hex_76.hex_09.Thm_GlobalTheory_SW_Neumann_op_bound
import Theorems.hex_67.hex_92.Thm_GlobalTheory_SW_Neumann_op_form
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical Topology
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Neumann
namespace GlobalTheory.SW.Neumann
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Δ : Subgroup (GL (Fin r) E)) (𝓛 : Set (Lt E r)) (μ : GL (Fin r) E → Lt E r → ℂ) (la : Wt X.Ψ r) (C : Lt E r → Lt E r → ℂ) (a θ : ℝ), 0 < a → θ < 1 → (∀ γ ∈ Δ, ∀ L ∈ 𝓛, mapL γ L ∈ 𝓛 ∧ ‖μ γ L‖ = 1) → (∀ γ ∈ Δ, ∀ x ∈ X.dom, lact γ x ∈ X.dom) → (∀ L ∈ 𝓛, C L L = a ∧ Summable (fun L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L} => ‖C L L'.1‖) ∧ ∑' L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}, ‖C L L'.1‖ ≤ θ * a) → (∀ γ ∈ Δ, ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, C (mapL γ L) (mapL γ L') * μ γ L * conj (μ γ L') = C L L') → ∀ F, IsForm X Δ 𝓛 μ la F → ∃ F', IsForm X Δ 𝓛 μ la F' ∧ ∀ L ∈ 𝓛, ∀ x ∈ X.dom, F L x = ∑' L' : 𝓛, C L L'.1 * F' L'.1 x := by
  intro E _ _ _ r X Δ 𝓛 μ la C a θ₀ ha hθ₀ hμ _ hC₀ hinv F hF
  set θ : ℝ := max θ₀ 0 with hθ
  have hθ0 : 0 ≤ θ := le_max_right _ _
  have hθ1 : θ < 1 := max_lt hθ₀ one_pos
  have hC : ∀ L ∈ 𝓛, Summable (fun L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L} => ‖C L L'.1‖) ∧
      ∑' L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}, ‖C L L'.1‖ ≤ θ * a := fun L hL =>
    ⟨(hC₀ L hL).2.1, (hC₀ L hL).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)⟩
  obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → Lt E r → Frame X.Ψ r → ℂ, G 0 = F ∧
      ∀ k, G (k + 1) = op X 𝓛 C a (G k) :=
    ⟨fun k => (op X 𝓛 C a)^[k] F, rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
  have hGf : ∀ k, IsForm X Δ 𝓛 μ la (G k) := by
    intro k
    induction k with
    | zero => rwa [hG0]
    | succ k ih => rw [hGs]; exact op_form ha hμ hC hinv ih
  obtain ⟨B₀, hB₀⟩ := hF.bdd
  set B : ℝ := max B₀ 0 with hBd
  have hB0 : 0 ≤ B := le_max_right _ _
  have hw : ∀ x ∈ X.dom, 0 ≤ (fac X la x)⁻¹ := fun x hx => (inv_pos.2 (fac_pos X la hx)).le
  have hGb : ∀ k, ∀ x ∈ X.dom, ∀ L ∈ 𝓛, ‖G k L x‖ ≤ θ ^ k * B * (fac X la x)⁻¹ := by
    intro k x hx
    induction k with
    | zero =>
      intro L hL
      rw [hG0, pow_zero, one_mul]
      exact (pnorm_le_iff X la _ hx _).1 ((hB₀ L hL x hx).trans (le_max_left _ _))
    | succ k ih =>
      intro L hL
      rw [hGs]
      refine (op_bound ha hC (mul_nonneg (by positivity) (hw x hx)) ih hL).trans (le_of_eq ?_)
      ring
  have hgeo : Summable fun k : ℕ => θ ^ k * B :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_right B
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine ⟨fun L x => (a : ℂ)⁻¹ * ∑' k, G k L x, ⟨fun L hL => ?_, fun L hL x hx b hb => ?_,
    fun γ hγ L hL x hx => ?_, ‖(a : ℂ)⁻¹‖ * ∑' k : ℕ, θ ^ k * B, fun L hL x hx => ?_⟩,
    fun L hL x hx => ?_⟩
  · exact (diffOn_tsum (isOpen_frames X) (fac_cont X la) (fun k => (hGf k).hol L hL) hgeo
      (fun k => by positivity) fun k x hx => hGb k x hx L hL).const_mul _
  · rw [mul_left_comm, ← tsum_mul_left (a := bchar la b)]
    congr 1
    exact tsum_congr fun k => (hGf k).bor L hL x hx b hb
  · rw [mul_left_comm, ← tsum_mul_left (a := (μ γ L)⁻¹)]
    congr 1
    exact tsum_congr fun k => (hGf k).aut γ hγ L hL x hx
  · rw [pnorm_le_iff X la _ hx, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (hgeo.hasSum.mul_right _)
      fun k => hGb k x hx L hL) (norm_nonneg _)
  · have hs : Summable fun k => G k L x :=
      Summable.of_norm_bounded (hgeo.mul_right _) fun k => hGb k x hx L hL
    have hp : Summable fun p : {L' // L' ∈ 𝓛 ∧ L' ≠ L} × ℕ =>
        (a : ℂ)⁻¹ * (C L p.1.1 * G p.2 p.1.1 x) := by
      refine Summable.mul_left _ (Summable.of_norm_bounded
        (Summable.mul_of_nonneg (hC L hL).1 (hgeo.mul_right (fac X la x)⁻¹)
          (fun _ => norm_nonneg _) fun k => mul_nonneg (by positivity) (hw x hx)) fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hGb _ x hx _ p.1.2.1) (norm_nonneg _)
    have hcomm := Summable.tsum_comm (f := fun (L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}) (k : ℕ) =>
      (a : ℂ)⁻¹ * (C L L'.1 * G k L'.1 x)) hp
    have hterm : ∀ L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}, ∑' k, (a : ℂ)⁻¹ * (C L L'.1 * G k L'.1 x) =
        C L L'.1 * ((a : ℂ)⁻¹ * ∑' k, G k L'.1 x) := by
      intro L'
      rw [tsum_mul_left, tsum_mul_left]; ring
    have hk : ∀ k, ∑' L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}, (a : ℂ)⁻¹ * (C L L'.1 * G k L'.1 x) =
        -G (k + 1) L x := by
      intro k
      rw [tsum_mul_left, hGs, op]; ring
    have hsum : HasSum (fun L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L} =>
        C L L'.1 * ((a : ℂ)⁻¹ * ∑' k, G k L'.1 x)) (-∑' k, G (k + 1) L x) := by
      have h := hp.prod.hasSum
      simp only at h
      rw [← hcomm] at h
      simp only [hterm, hk, tsum_neg] at h
      exact h
    have hall : ∀ s : Set (Lt E r), s = {L} ∪ {L' | L' ∈ 𝓛 ∧ L' ≠ L} →
        HasSum (fun L' : s => C L L'.1 * ((a : ℂ)⁻¹ * ∑' k, G k L'.1 x))
          (C L L * ((a : ℂ)⁻¹ * ∑' k, G k L x) + -∑' k, G (k + 1) L x) := by
      rintro s rfl
      exact HasSum.add_disjoint (f := fun L' => C L L' * ((a : ℂ)⁻¹ * ∑' k, G k L' x))
        (by simp) (hasSum_singleton L fun L' => C L L' * ((a : ℂ)⁻¹ * ∑' k, G k L' x)) hsum
    rw [(hall 𝓛 ?_).tsum_eq, (hC₀ L hL).1, mul_inv_cancel_left₀ hac, hs.tsum_eq_zero_add, hG0]
    · ring
    · ext L'
      by_cases h : L' = L <;> simp [h, hL]
end GlobalTheory.SW.Neumann
