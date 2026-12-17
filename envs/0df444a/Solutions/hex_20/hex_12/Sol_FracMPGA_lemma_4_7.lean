-- Prove2me | solution 1 for FracMPGA.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:44:28.206932+00:00
-- url     : https://prove2.me/submissions/17511866-7b29-4ab2-b802-6c77dc6653b5

import Mathlib
import Definitions.hex_af.hex_1f.Def_FracMPGA_liftedRatio
import Definitions.hex_03.hex_da.Def_FracMPGA_Problem
import Definitions.hex_62.hex_01.Def_FracMPGA_Assumption1
import Definitions.hex_92.hex_30.Def_FracMPGA_setS
set_option autoImplicit false
open scoped InnerProductSpace
namespace FracMPGA

lemma le_phi' {n : ℕ} (g : Vec n → ℝ) (x y : Vec n) :
    ((⟪x, y⟫_ℝ - g x : ℝ) : EReal) ≤ ConvexOptimization.fenchelConjugate g y :=
  le_iSup (fun x : Vec n => ((⟪x, y⟫_ℝ - g x : ℝ) : EReal)) x

lemma phi_le_iff' {n : ℕ} (g : Vec n → ℝ) (y : Vec n) (b : ℝ) :
    ConvexOptimization.fenchelConjugate g y ≤ (b : EReal) ↔ ∀ x, ⟪x, y⟫_ℝ - g x ≤ b := by
  unfold ConvexOptimization.fenchelConjugate
  rw [iSup_le_iff]
  simp only [EReal.coe_le_coe_iff]

lemma sub_real {n : ℕ} (g : Vec n → ℝ) (z y : Vec n)
    (h : y ∈ ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z) (x : Vec n) :
    g z + ⟪y, x - z⟫_ℝ ≤ g x := by
  have := h.2 x
  simp only [] at this
  rw [← EReal.coe_add] at this
  exact_mod_cast this

lemma conj_of_sub {n : ℕ} (g : Vec n → ℝ) (z y : Vec n)
    (h : y ∈ ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z) :
    ConvexOptimization.fenchelConjugate g y = ((⟪z, y⟫_ℝ - g z : ℝ) : EReal) := by
  apply le_antisymm
  · rw [phi_le_iff']
    intro x
    have h1 := sub_real g z y h x
    rw [inner_sub_right] at h1
    have e1 : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm _ _
    have e2 : ⟪z, y⟫_ℝ = ⟪y, z⟫_ℝ := real_inner_comm _ _
    linarith
  · exact le_phi' g z y

lemma sub_bound {n : ℕ} (g : Vec n → ℝ) (hg : ConvexOn ℝ Set.univ g) (h0 : ∀ x, 0 ≤ g x)
    (R : ℝ) (hR : 0 ≤ R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Vec n, ‖z‖ ≤ R → ∀ y,
      y ∈ ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z → ‖y‖ ≤ M := by
  have hc : ContinuousOn g (Metric.closedBall (0 : Vec n) (R + 1)) :=
    (hg.continuousOn isOpen_univ).mono (Set.subset_univ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Vec n) (R + 1)).bddAbove_image hc
  have hB0 : g 0 ≤ B := by
    apply hB
    refine ⟨0, ?_, rfl⟩
    simp; linarith
  refine ⟨B, le_trans (h0 0) hB0, ?_⟩
  intro z hz y hy
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]; exact le_trans (h0 0) hB0
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set u : Vec n := ‖y‖⁻¹ • y with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
  have hw : ‖z + u‖ ≤ R + 1 := by
    calc ‖z + u‖ ≤ ‖z‖ + ‖u‖ := norm_add_le _ _
      _ ≤ R + 1 := by rw [hun]; linarith
  have h1 := sub_real g z y hy (z + u)
  rw [add_sub_cancel_left] at h1
  have h2 : ⟪y, u⟫_ℝ = ‖y‖ := by
    rw [hu, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h3 : g (z + u) ≤ B := by
    apply hB
    refine ⟨z + u, ?_, rfl⟩
    simpa using hw
  have := h0 z
  linarith

lemma a_lip {n : ℕ} (g : Vec n → ℝ) (y1 y2 z2 : Vec n) (a1 a2 R : ℝ)
    (h1 : ConvexOptimization.fenchelConjugate g y1 = (a1 : EReal))
    (h2 : a2 = ⟪z2, y2⟫_ℝ - g z2) (hz : ‖z2‖ ≤ R) : a2 - a1 ≤ R * ‖y1 - y2‖ := by
  have := le_phi' g z2 y1
  rw [h1] at this
  have h3 : ⟪z2, y1⟫_ℝ - g z2 ≤ a1 := by exact_mod_cast this
  have h4 : ⟪z2, y2 - y1⟫_ℝ ≤ ‖z2‖ * ‖y2 - y1‖ := real_inner_le_norm _ _
  rw [inner_sub_right] at h4
  rw [norm_sub_rev] at h4
  have h5 : ‖z2‖ * ‖y1 - y2‖ ≤ R * ‖y1 - y2‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  linarith

lemma pair_sub {n : ℕ} (p q : Pair n) :
    ‖p.ofLp.1 - q.ofLp.1‖ ≤ ‖p - q‖ ∧ ‖p.ofLp.2 - q.ofLp.2‖ ≤ ‖p - q‖ := by
  have h : ‖p - q‖ = Real.sqrt (‖p.ofLp.1 - q.ofLp.1‖ ^ 2 + ‖p.ofLp.2 - q.ofLp.2‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    rfl
  rw [h]
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg ‖p.ofLp.2 - q.ofLp.2‖]
  · apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg ‖p.ofLp.1 - q.ofLp.1‖]


lemma memX {n N : ℕ} (P : Problem n N) (x0 x : Vec n) (hx0 : P.F x0 ≠ ⊤)
    (hx : x ∈ P.levelX x0) : P.g x ≠ 0 ∧ P.f x ≠ ⊤ := by
  by_contra hnc
  have : P.F x = ⊤ := by unfold Problem.F; rw [if_neg hnc]
  have h2 : P.F x ≤ P.F x0 := hx
  rw [this] at h2
  exact hx0 (top_le_iff.1 h2)

lemma data {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x0 : Vec n)
    (hA2 : IsCompact (P.levelX x0)) (gbar αlo : ℝ) (hgbar : 0 < gbar) (hαlo : 0 < αlo) :
    ∃ R0 R M : ℝ, 0 ≤ R0 ∧ 0 ≤ R ∧ 0 ≤ M ∧ (∀ x ∈ P.levelX x0, ‖x‖ ≤ R0) ∧
      ∀ y ∈ P.setY x0 gbar αlo, ‖y‖ ≤ M ∧ ∃ (z : Vec n) (a : ℝ), ‖z‖ ≤ R ∧
        ConvexOptimization.fenchelConjugate P.g y = (a : EReal) ∧ a = ⟪z, y⟫_ℝ - P.g z := by
  obtain ⟨-, -, -, -, -, -, hconv, hg0, -⟩ := hA1
  have hne : (P.levelX x0).Nonempty := ⟨x0, (le_refl (P.F x0) : P.F x0 ≤ P.F x0)⟩
  obtain ⟨R0', hR0'⟩ := hA2.isBounded.exists_norm_le
  set R0 := max R0' 0 with hR0
  have hR0b : ∀ x ∈ P.levelX x0, ‖x‖ ≤ R0 := fun x hx => le_trans (hR0' x hx) (le_max_left _ _)
  set R := R0 + 1 + gbar / αlo with hR
  have hRnn : 0 ≤ R := by
    have : 0 ≤ gbar / αlo := div_nonneg hgbar.le hαlo.le
    have : 0 ≤ R0 := le_max_right _ _
    linarith
  obtain ⟨M, hM0, hM⟩ := sub_bound P.g hconv hg0 R hRnn
  refine ⟨R0, R, M, le_max_right _ _, hRnn, hM0, hR0b, ?_⟩
  intro y hy
  simp only [Problem.setY, Set.mem_iUnion] at hy
  obtain ⟨z, hz, hyz⟩ := hy
  have hzR : ‖z‖ ≤ R := by
    obtain ⟨x, hxX, hxd⟩ := hA2.exists_infDist_eq_dist hne z
    have hd : Metric.infDist z (P.levelX x0) ^ 2 ≤ gbar / αlo := hz
    set d := Metric.infDist z (P.levelX x0)
    have h1 : d ≤ 1 + gbar / αlo := by nlinarith [sq_nonneg (d - 1)]
    have h2 : ‖z‖ ≤ ‖x‖ + dist z x := by
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x‖ + dist z x := by rw [dist_eq_norm]; ring
    rw [← hxd] at h2
    have := hR0b x hxX
    linarith
  exact ⟨hM z hzR y hyz, z, ⟪z, y⟫_ℝ - P.g z, hzR, conj_of_sub P.g z y hyz, rfl⟩

lemma part2 {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x0 : Vec n)
    (hA2 : IsCompact (P.levelX x0)) (gbar αlo : ℝ) (hgbar : 0 < gbar) (hαlo : 0 < αlo) :
    (∀ x ∈ P.levelX x0, ∀ y ∈ P.setY x0 gbar αlo, P.eta x y ≠ ⊥ ∧ P.eta x y ≠ ⊤) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ P.levelX x0, ∀ y₁ ∈ P.setY x0 gbar αlo,
      ∀ x₂ ∈ P.levelX x0, ∀ y₂ ∈ P.setY x0 gbar αlo,
        |(P.eta x₁ y₁).toReal - (P.eta x₂ y₂).toReal| ≤ L * ‖pair x₁ y₁ - pair x₂ y₂‖) := by
  obtain ⟨R0, R, M, hR0, hR, hM, hX, hY⟩ := data P hA1 x0 hA2 gbar αlo hgbar hαlo
  have hetaval : ∀ x y (a : ℝ), ConvexOptimization.fenchelConjugate P.g y = (a : EReal) →
      P.eta x y = ((⟪x, y⟫_ℝ - a : ℝ) : EReal) := by
    intro x y a ha
    unfold Problem.eta liftDen
    rw [ha, EReal.coe_sub]
  refine ⟨?_, R0 + R + M, by linarith, ?_⟩
  · intro x hx y hy
    obtain ⟨-, z, a, -, ha, -⟩ := hY y hy
    rw [hetaval x y a ha]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
    obtain ⟨hy1n, z1, a1, hz1, ha1, ha1'⟩ := hY y₁ hy₁
    obtain ⟨hy2n, z2, a2, hz2, ha2, ha2'⟩ := hY y₂ hy₂
    rw [hetaval x₁ y₁ a1 ha1, hetaval x₂ y₂ a2 ha2, EReal.toReal_coe, EReal.toReal_coe]
    have hp := pair_sub (pair x₁ y₁) (pair x₂ y₂)
    have hpx : ‖x₁ - x₂‖ ≤ ‖pair x₁ y₁ - pair x₂ y₂‖ := hp.1
    have hpy : ‖y₁ - y₂‖ ≤ ‖pair x₁ y₁ - pair x₂ y₂‖ := hp.2
    have l1 := a_lip P.g y₁ y₂ z2 a1 a2 R ha1 ha2' hz2
    have l2 := a_lip P.g y₂ y₁ z1 a2 a1 R ha2 ha1' hz1
    rw [norm_sub_rev y₂ y₁] at l2
    have e : ⟪x₁, y₁⟫_ℝ - ⟪x₂, y₂⟫_ℝ = ⟪x₁, y₁ - y₂⟫_ℝ + ⟪x₁ - x₂, y₂⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left]; ring
    have i1 : |⟪x₁, y₁ - y₂⟫_ℝ| ≤ ‖x₁‖ * ‖y₁ - y₂‖ := abs_real_inner_le_norm _ _
    have i2 : |⟪x₁ - x₂, y₂⟫_ℝ| ≤ ‖x₁ - x₂‖ * ‖y₂‖ := abs_real_inner_le_norm _ _
    have n1 := hX x₁ hx₁
    have b1 : ‖x₁‖ * ‖y₁ - y₂‖ ≤ R0 * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
    have b2 : ‖x₁ - x₂‖ * ‖y₂‖ ≤ ‖x₁ - x₂‖ * M := mul_le_mul_of_nonneg_left hy2n (norm_nonneg _)
    have c1 : (R0 + R) * ‖y₁ - y₂‖ ≤ (R0 + R) * ‖pair x₁ y₁ - pair x₂ y₂‖ :=
      mul_le_mul_of_nonneg_left hpy (by linarith)
    have c2 : M * ‖x₁ - x₂‖ ≤ M * ‖pair x₁ y₁ - pair x₂ y₂‖ := mul_le_mul_of_nonneg_left hpx hM
    have i1' := abs_le.1 i1
    have i2' := abs_le.1 i2
    rw [abs_le]
    constructor <;> nlinarith [mul_comm M ‖x₁ - x₂‖]


lemma zr_cont {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x0 : Vec n) (hx0 : P.F x0 ≠ ⊤) :
    ContinuousOn (fun x => (P.zeta x).toReal) (P.levelX x0) := by
  obtain ⟨-, -, hfc, -, hhd, -, -, -, hzeta⟩ := hA1
  have hfbot : ∀ x, P.f x ≠ ⊤ → P.f x ≠ ⊥ := by
    intro x hf hb
    have := hzeta x hf
    unfold Problem.zeta at this
    rw [hb] at this
    simp at this
  have hfr : ∀ x ∈ P.levelX x0, ContinuousWithinAt (fun x => (P.f x).toReal) (P.levelX x0) x := by
    intro x hx
    have hf := (memX P x0 x hx0 hx).2
    have h1 : ContinuousWithinAt P.f {x | P.f x ≠ ⊤} x := hfc x hf
    have h2 : ContinuousWithinAt P.f (P.levelX x0) x :=
      h1.mono (fun y hy => (memX P x0 y hx0 hy).2)
    exact (show ContinuousAt EReal.toReal (P.f x) from EReal.tendsto_toReal hf (hfbot x hf)).comp_continuousWithinAt h2
  have hh : ContinuousOn P.h (P.levelX x0) :=
    hhd.continuousOn.mono (fun y hy => (memX P x0 y hx0 hy).1)
  have hsum : ContinuousOn (fun x => (P.f x).toReal + P.h x) (P.levelX x0) :=
    (show ContinuousOn (fun x => (P.f x).toReal) (P.levelX x0) from hfr).add hh
  refine hsum.congr ?_
  intro x hx
  have hf := (memX P x0 x hx0 hx).2
  have hc : P.f x = (((P.f x).toReal : ℝ) : EReal) := (EReal.coe_toReal hf (hfbot x hf)).symm
  show (P.zeta x).toReal = (P.f x).toReal + P.h x
  unfold Problem.zeta
  rw [hc, ← EReal.coe_add, EReal.toReal_coe]
  simp

lemma part3 {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x0 : Vec n)
    (hx0 : P.F x0 ≠ ⊤) (hA2 : IsCompact (P.levelX x0)) (gbar αlo : ℝ) (hgbar : 0 < gbar)
    (hαlo : 0 < αlo) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ x₁ ∈ P.levelX x0, ∀ y₁ ∈ P.setY x0 gbar αlo,
      ∀ x₂ ∈ P.levelX x0, ∀ y₂ ∈ P.setY x0 gbar αlo,
        |(P.eta x₁ y₁).toReal - (P.eta x₂ y₂).toReal| ≤ L * ‖pair x₁ y₁ - pair x₂ y₂‖)
    (hfin : ∀ x ∈ P.levelX x0, ∀ y ∈ P.setY x0 gbar αlo, P.eta x y ≠ ⊥ ∧ P.eta x y ≠ ⊤) :
    ContinuousOn P.Qp (P.setS x0 gbar αlo) := by
  have hzc := zr_cont P hA1 x0 hx0
  have hfst : Continuous (fun p : Pair n => p.ofLp.1) := by
    have : LipschitzWith 1 (fun p : Pair n => p.ofLp.1) := by
      refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      simpa using (pair_sub p q).1
    exact this.continuous
  have hzS : ContinuousOn (fun p : Pair n => (P.zeta p.ofLp.1).toReal) (P.setS x0 gbar αlo) :=
    hzc.comp hfst.continuousOn (fun p hp => hp.1)
  have heS : ContinuousOn (fun p : Pair n => (P.eta p.ofLp.1 p.ofLp.2).toReal)
      (P.setS x0 gbar αlo) := by
    have : LipschitzOnWith (Real.toNNReal L) (fun p : Pair n => (P.eta p.ofLp.1 p.ofLp.2).toReal)
        (P.setS x0 gbar αlo) := by
      refine LipschitzOnWith.of_dist_le_mul (fun p hp q hq => ?_)
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0]
      exact hL _ hp.1 _ hp.2.1 _ hq.1 _ hq.2.1
    exact this.continuousOn
  have hdiv : ContinuousOn (fun p : Pair n =>
      (P.zeta p.ofLp.1).toReal / (P.eta p.ofLp.1 p.ofLp.2).toReal) (P.setS x0 gbar αlo) := by
    refine hzS.div heS ?_
    intro p hp
    have hpos := hp.2.2
    have hne := hfin _ hp.1 _ hp.2.1
    have : 0 < (P.eta p.ofLp.1 p.ofLp.2).toReal := by
      rw [← EReal.coe_toReal hne.2 hne.1] at hpos
      exact_mod_cast hpos
    exact this.ne'
  have hco : ContinuousOn (fun p : Pair n =>
      (((P.zeta p.ofLp.1).toReal / (P.eta p.ofLp.1 p.ofLp.2).toReal : ℝ) : EReal))
      (P.setS x0 gbar αlo) :=
    continuous_coe_real_ereal.comp_continuousOn hdiv
  refine hco.congr ?_
  intro p hp
  obtain ⟨hpx, hpy, hpos⟩ := hp
  have hne := hfin _ hpx _ hpy
  have hf := (memX P x0 _ hx0 hpx).2
  have hzt : P.zeta p.ofLp.1 ≠ ⊤ := by
    intro h
    have hfb : P.f p.ofLp.1 ≠ ⊥ := by
      intro hb
      have := hA1.2.2.2.2.2.2.2.2 _ hf
      unfold Problem.zeta at this
      rw [hb] at this
      simp at this
    have hc : P.f p.ofLp.1 = (((P.f p.ofLp.1).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hf hfb).symm
    unfold Problem.zeta at h
    rw [hc, ← EReal.coe_add] at h
    exact EReal.coe_ne_top _ h
  obtain ⟨R0, R, M, hR0, hR, hM, hX, hY⟩ := data P hA1 x0 hA2 gbar αlo hgbar hαlo
  obtain ⟨-, z, a, -, ha, -⟩ := hY _ hpy
  unfold Problem.Qp Problem.Q liftedRatio
  rw [if_pos ⟨hzt, by rw [ha]; exact EReal.coe_ne_top _, hpos⟩]
  rfl

theorem main {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x0 : Vec n)
    (hx0 : P.F x0 ≠ ⊤) (hA2 : IsCompact (P.levelX x0)) (gbar : ℝ) (hgbar : 0 < gbar)
    (hgX : ∀ z ∈ P.levelX x0, P.g z ≤ gbar) (αlo : ℝ) (hαlo : 0 < αlo) :
    (∀ x ∈ P.levelX x0, ∀ y ∈ P.setY x0 gbar αlo, P.eta x y ≠ ⊥ ∧ P.eta x y ≠ ⊤) ∧
    (∃ L : ℝ, ∀ x₁ ∈ P.levelX x0, ∀ y₁ ∈ P.setY x0 gbar αlo,
      ∀ x₂ ∈ P.levelX x0, ∀ y₂ ∈ P.setY x0 gbar αlo,
        |(P.eta x₁ y₁).toReal - (P.eta x₂ y₂).toReal| ≤ L * ‖pair x₁ y₁ - pair x₂ y₂‖) ∧
    ContinuousOn P.Qp (P.setS x0 gbar αlo) := by
  obtain ⟨h1, L, hL0, hL⟩ := part2 P hA1 x0 hA2 gbar αlo hgbar hαlo
  exact ⟨h1, ⟨L, hL⟩, part3 P hA1 x0 hx0 hA2 gbar αlo hgbar hαlo L hL0 hL h1⟩

end FracMPGA

theorem solution {n N : ℕ} (P : FracMPGA.Problem n N) (hA1 : FracMPGA.Assumption1 P)
    (x0 : FracMPGA.Vec n)
    (hx0 : P.F x0 ≠ ⊤) (hA2 : IsCompact (P.levelX x0)) (gbar : ℝ) (hgbar : 0 < gbar)
    (hgX : ∀ z ∈ P.levelX x0, P.g z ≤ gbar) (αlo : ℝ) (hαlo : 0 < αlo) :
    (∀ x ∈ P.levelX x0, ∀ y ∈ P.setY x0 gbar αlo, P.eta x y ≠ ⊥ ∧ P.eta x y ≠ ⊤) ∧
    (∃ L : ℝ, ∀ x₁ ∈ P.levelX x0, ∀ y₁ ∈ P.setY x0 gbar αlo,
      ∀ x₂ ∈ P.levelX x0, ∀ y₂ ∈ P.setY x0 gbar αlo,
        |(P.eta x₁ y₁).toReal - (P.eta x₂ y₂).toReal| ≤ L * ‖FracMPGA.pair x₁ y₁ - FracMPGA.pair x₂ y₂‖) ∧
    ContinuousOn P.Qp (P.setS x0 gbar αlo) :=
  FracMPGA.main P hA1 x0 hx0 hA2 gbar hgbar hgX αlo hαlo
