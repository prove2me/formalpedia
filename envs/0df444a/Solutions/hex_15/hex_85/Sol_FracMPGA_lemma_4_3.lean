-- Prove2me | solution 1 for FracMPGA.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:28:07.363218+00:00
-- url     : https://prove2.me/submissions/83611b30-ab07-464e-b877-b655968f40c8

import Mathlib
import Definitions.hex_b4.hex_f3.Def_fenchelConjugate
import Definitions.hex_59.hex_7c.Def_FracMPGA_proxSet
import Definitions.hex_f9.hex_57.Def_ProxAlg_FixedPoint_Basic
import Definitions.hex_03.hex_da.Def_FracMPGA_Problem
import Definitions.hex_62.hex_01.Def_FracMPGA_Assumption1
set_option autoImplicit false
open scoped InnerProductSpace
namespace FracMPGA

lemma le_phi {n : ℕ} (g : Vec n → ℝ) (x y : Vec n) :
    ((⟪x, y⟫_ℝ - g x : ℝ) : EReal) ≤ ConvexOptimization.fenchelConjugate g y :=
  le_iSup (fun x : Vec n => ((⟪x, y⟫_ℝ - g x : ℝ) : EReal)) x

lemma phi_ne_bot {n : ℕ} (g : Vec n → ℝ) (y : Vec n) :
    ConvexOptimization.fenchelConjugate g y ≠ ⊥ := by
  intro h
  have := le_phi g 0 y
  rw [h] at this
  exact absurd this (by simp)

lemma phi_le_iff {n : ℕ} (g : Vec n → ℝ) (y : Vec n) (b : ℝ) :
    ConvexOptimization.fenchelConjugate g y ≤ (b : EReal) ↔ ∀ x, ⟪x, y⟫_ℝ - g x ≤ b := by
  unfold ConvexOptimization.fenchelConjugate
  rw [iSup_le_iff]
  simp only [EReal.coe_le_coe_iff]

lemma phi_exists_ne_top {n : ℕ} (g : Vec n → ℝ) (hg : ConvexOn ℝ Set.univ g) :
    ∃ y0, ConvexOptimization.fenchelConjugate g y0 ≠ ⊤ := by
  have hc : ContinuousOn g Set.univ := hg.continuousOn isOpen_univ
  have hl : LowerSemicontinuousOn g Set.univ := hc.lowerSemicontinuousOn
  obtain ⟨l, c, hlc, -⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (s := (Set.univ : Set (Vec n)))
    (φ := g) (x := 0) (a := g 0 - 1) (Set.mem_univ _) (by linarith) isClosed_univ hl hg
  refine ⟨(InnerProductSpace.toDual ℝ (Vec n)).symm l, ?_⟩
  have : ConvexOptimization.fenchelConjugate g ((InnerProductSpace.toDual ℝ (Vec n)).symm l)
      ≤ ((-c : ℝ) : EReal) := by
    rw [phi_le_iff]
    intro x
    have h1 := hlc ⟨x, Set.mem_univ _⟩
    simp at h1
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    linarith
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this

lemma key {n : ℕ} (g : Vec n → ℝ) (α : ℝ) (hα : 0 < α) (v yp : Vec n)
    (hyp : yp ∈ proxSet α (ConvexOptimization.fenchelConjugate g) v) (a b : ℝ)
    (ha : ConvexOptimization.fenchelConjugate g yp = a) (z : Vec n)
    (hb : ConvexOptimization.fenchelConjugate g z = b) :
    α * a + ⟪v - yp, z - yp⟫_ℝ ≤ α * b := by
  have hK : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ t * (α * (b - a) - ⟪v - yp, z - yp⟫_ℝ) + t ^ 2 / 2 * ‖z - yp‖ ^ 2 := by
    intro t ht0 ht1
    set zt : Vec n := yp + t • (z - yp) with hzt
    have hle : ConvexOptimization.fenchelConjugate g zt ≤ (((1 - t) * a + t * b : ℝ) : EReal) := by
      rw [phi_le_iff]
      intro x
      have h1 := le_phi g x yp
      have h2 := le_phi g x z
      rw [ha] at h1
      rw [hb] at h2
      have h1' : ⟪x, yp⟫_ℝ - g x ≤ a := by exact_mod_cast h1
      have h2' : ⟪x, z⟫_ℝ - g x ≤ b := by exact_mod_cast h2
      have : ⟪x, zt⟫_ℝ - g x = (1 - t) * (⟪x, yp⟫_ℝ - g x) + t * (⟪x, z⟫_ℝ - g x) := by
        rw [hzt, inner_add_right, inner_smul_right, inner_sub_right]; ring
      rw [this]
      nlinarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ConvexOptimization.fenchelConjugate g zt = r := by
      refine ⟨(ConvexOptimization.fenchelConjugate g zt).toReal, ?_⟩
      exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
        (phi_ne_bot g zt)).symm
    rw [hr] at hle
    have hr' : r ≤ (1 - t) * a + t * b := by exact_mod_cast hle
    have hp := hyp zt
    rw [ha, hr] at hp
    have hp' : α * a + ‖yp - v‖ ^ 2 / 2 ≤ α * r + ‖zt - v‖ ^ 2 / 2 := by
      have : (((α * a + ‖yp - v‖ ^ 2 / 2 : ℝ)) : EReal) ≤ ((α * r + ‖zt - v‖ ^ 2 / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add] at hp
        exact hp
      exact_mod_cast this
    have hn : ‖zt - v‖ ^ 2 = ‖yp - v‖ ^ 2 + 2 * t * ⟪yp - v, z - yp⟫_ℝ + t ^ 2 * ‖z - yp‖ ^ 2 := by
      have : zt - v = (yp - v) + t • (z - yp) := by rw [hzt]; abel
      rw [this, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hi : ⟪yp - v, z - yp⟫_ℝ = - ⟪v - yp, z - yp⟫_ℝ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [hn, hi] at hp'
    nlinarith [mul_le_mul_of_nonneg_left hr' hα.le]
  by_contra hcon
  push Not at hcon
  set K := α * (b - a) - ⟪v - yp, z - yp⟫_ℝ with hKdef
  have hKneg : K < 0 := by rw [hKdef]; linarith
  set M := ‖z - yp‖ ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set t := min 1 (-K / (M + 1)) with ht
  have htpos : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ -K / (M + 1) := min_le_right _ _
  have h := hK t htpos ht1
  have h3 : t * (M + 1) ≤ -K := by
    have := mul_le_mul_of_nonneg_right ht2 (by linarith : (0:ℝ) ≤ M + 1)
    rwa [div_mul_cancel₀ _ (by linarith : M + 1 ≠ 0)] at this
  nlinarith [mul_pos htpos htpos]

theorem main {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x y : Vec n) (α : ℝ)
    (hα : 0 < α) (yp : Vec n)
    (hyp : yp ∈ proxSet α (ConvexOptimization.fenchelConjugate P.g) (y + α • x)) :
    α⁻¹ • (y - yp) + x ∈ ProxAlg.FixedPoint.subdifferential (ConvexOptimization.fenchelConjugate P.g) yp ∧
    (P.eta x y + ((‖y - yp‖ ^ 2 / α : ℝ) : EReal) ≤ P.eta x yp ∧
      P.eta x yp ≤ (P.g x : EReal)) ∧
    (P.Q x y ≠ ⊤ → P.Q x yp ≠ ⊤ ∧ ∀ c : ℝ, P.Q x y ≤ (c : EReal) →
      P.zeta x + ((c / α * ‖y - yp‖ ^ 2 : ℝ) : EReal) ≤ (c : EReal) * P.eta x yp) := by
  obtain ⟨-, -, -, -, -, -, hconv, -, hzeta⟩ := hA1
  obtain ⟨y0, hy0⟩ := phi_exists_ne_top P.g hconv
  have hy0' : ConvexOptimization.fenchelConjugate P.g y0 = ((ConvexOptimization.fenchelConjugate P.g y0).toReal : ℝ) :=
    (EReal.coe_toReal hy0 (phi_ne_bot _ _)).symm
  have hyptop : ConvexOptimization.fenchelConjugate P.g yp ≠ ⊤ := by
    intro htop
    have h0 := hyp y0
    rw [htop, hy0'] at h0
    rw [EReal.mul_top_of_pos (by exact_mod_cast hα), ← EReal.coe_mul, ← EReal.coe_add] at h0
    simp at h0
    rw [← EReal.coe_mul, ← EReal.coe_add] at h0
    exact EReal.coe_ne_top _ h0
  set a : ℝ := (ConvexOptimization.fenchelConjugate P.g yp).toReal with hadef
  have ha : ConvexOptimization.fenchelConjugate P.g yp = a :=
    (EReal.coe_toReal hyptop (phi_ne_bot _ _)).symm
  have hreal : ∀ (z : Vec n) (b : ℝ), ConvexOptimization.fenchelConjugate P.g z = b →
      a + ⟪α⁻¹ • (y - yp) + x, z - yp⟫_ℝ ≤ b := by
    intro z b hb
    have hk := key P.g α hα (y + α • x) yp hyp a b ha z hb
    have hw : α⁻¹ • (y - yp) + x = α⁻¹ • ((y + α • x) - yp) := by
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]; abel
    rw [hw, inner_smul_left]
    simp only [conj_trivial]
    have : a + α⁻¹ * ⟪(y + α • x) - yp, z - yp⟫_ℝ = α⁻¹ * (α * a + ⟪(y + α • x) - yp, z - yp⟫_ℝ) := by
      field_simp
    rw [this]
    calc α⁻¹ * (α * a + ⟪(y + α • x) - yp, z - yp⟫_ℝ) ≤ α⁻¹ * (α * b) :=
          mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hα.le)
      _ = b := by field_simp
  have hetayp : P.eta x yp = ((⟪x, yp⟫_ℝ - a : ℝ) : EReal) := by
    unfold Problem.eta liftDen
    rw [ha, EReal.coe_sub]
  have hety : ∀ b : ℝ, ConvexOptimization.fenchelConjugate P.g y = b →
      P.eta x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) ∧
      ⟪x, y⟫_ℝ - b + ‖y - yp‖ ^ 2 / α ≤ ⟪x, yp⟫_ℝ - a := by
    intro b hb
    refine ⟨by unfold Problem.eta liftDen; rw [hb, EReal.coe_sub], ?_⟩
    have h := hreal y b hb
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, inner_sub_right] at h
    simp only [conj_trivial] at h
    have : ‖y - yp‖ ^ 2 / α = α⁻¹ * ‖y - yp‖ ^ 2 := by rw [div_eq_inv_mul]
    rw [this]
    linarith
  refine ⟨⟨by rw [ha]; exact EReal.coe_lt_top _, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro z
    by_cases hz : ConvexOptimization.fenchelConjugate P.g z = ⊤
    · rw [hz]; exact le_top
    · have hb := (EReal.coe_toReal hz (phi_ne_bot _ _)).symm
      rw [ha, hb, ← EReal.coe_add]
      exact_mod_cast hreal z _ hb
  · by_cases hz : ConvexOptimization.fenchelConjugate P.g y = ⊤
    · have : P.eta x y = ⊥ := by
        unfold Problem.eta liftDen
        rw [hz]; simp
      rw [this, hetayp]
      simp
    · obtain ⟨he, hle⟩ := hety _ (EReal.coe_toReal hz (phi_ne_bot _ _)).symm
      rw [he, hetayp, ← EReal.coe_add]
      exact_mod_cast hle
  · rw [hetayp]
    have := le_phi P.g x yp
    rw [ha] at this
    have h2 : ⟪x, yp⟫_ℝ - P.g x ≤ a := by exact_mod_cast this
    exact_mod_cast (by linarith : ⟪x, yp⟫_ℝ - a ≤ P.g x)
  · intro hQ
    have hcond : P.zeta x ≠ ⊤ ∧ ConvexOptimization.fenchelConjugate P.g y ≠ ⊤ ∧
        0 < liftDen P.g x y := by
      by_contra hnc
      apply hQ
      unfold Problem.Q liftedRatio
      rw [if_neg hnc]
    obtain ⟨hz, hy, hpos⟩ := hcond
    obtain ⟨he, hle⟩ := hety _ (EReal.coe_toReal hy (phi_ne_bot _ _)).symm
    set b : ℝ := (ConvexOptimization.fenchelConjugate P.g y).toReal with hbdef
    have hpos' : 0 < ⟪x, y⟫_ℝ - b := by
      have : liftDen P.g x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) := he
      rw [this] at hpos
      exact_mod_cast hpos
    have hd : 0 ≤ ‖y - yp‖ ^ 2 / α := by positivity
    have hpos2 : 0 < ⟪x, yp⟫_ℝ - a := by linarith
    have hQyp : P.Q x yp ≠ ⊤ := by
      unfold Problem.Q liftedRatio
      rw [if_pos]
      · exact EReal.coe_ne_top _
      · refine ⟨hz, hyptop, ?_⟩
        have : liftDen P.g x yp = ((⟪x, yp⟫_ℝ - a : ℝ) : EReal) := hetayp
        rw [this]
        exact_mod_cast hpos2
    refine ⟨hQyp, ?_⟩
    intro c hc
    have hf : P.f x ≠ ⊤ := by
      intro hf
      apply hz
      unfold Problem.zeta
      rw [hf]; simp
    have hz0 := hzeta x hf
    have hzbot : P.zeta x ≠ ⊥ := by
      intro h; rw [h] at hz0; exact absurd hz0 (by simp)
    set z : ℝ := (P.zeta x).toReal with hzdef
    have hzc : P.zeta x = z := (EReal.coe_toReal hz hzbot).symm
    have hz0' : 0 ≤ z := by rw [hzc] at hz0; exact_mod_cast hz0
    have hQx : P.Q x y = ((z / (⟪x, y⟫_ℝ - b) : ℝ) : EReal) := by
      unfold Problem.Q liftedRatio
      rw [if_pos ⟨hz, hy, hpos⟩]
      have : liftDen P.g x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) := he
      rw [this, EReal.toReal_coe]
    rw [hQx] at hc
    have hc' : z / (⟪x, y⟫_ℝ - b) ≤ c := by exact_mod_cast hc
    have hzc2 : z ≤ c * (⟪x, y⟫_ℝ - b) := (div_le_iff₀ hpos').1 hc'
    have hc0 : 0 ≤ c := le_trans (div_nonneg hz0' hpos'.le) hc'
    rw [hzc, hetayp, ← EReal.coe_add, ← EReal.coe_mul]
    have h5 := mul_le_mul_of_nonneg_left (by linarith : ⟪x, y⟫_ℝ - b + ‖y - yp‖ ^ 2 / α ≤ ⟪x, yp⟫_ℝ - a) hc0
    have h6 : c / α * ‖y - yp‖ ^ 2 = c * (‖y - yp‖ ^ 2 / α) := by ring
    exact_mod_cast (by rw [h6]; nlinarith : z + c / α * ‖y - yp‖ ^ 2 ≤ c * (⟪x, yp⟫_ℝ - a))

end FracMPGA

theorem solution {n N : ℕ} (P : FracMPGA.Problem n N) (hA1 : FracMPGA.Assumption1 P)
    (x y : FracMPGA.Vec n) (α : ℝ)
    (hα : 0 < α) (yp : FracMPGA.Vec n)
    (hyp : yp ∈ FracMPGA.proxSet α (ConvexOptimization.fenchelConjugate P.g) (y + α • x)) :
    α⁻¹ • (y - yp) + x ∈ ProxAlg.FixedPoint.subdifferential (ConvexOptimization.fenchelConjugate P.g) yp ∧
    (P.eta x y + ((‖y - yp‖ ^ 2 / α : ℝ) : EReal) ≤ P.eta x yp ∧
      P.eta x yp ≤ (P.g x : EReal)) ∧
    (P.Q x y ≠ ⊤ → P.Q x yp ≠ ⊤ ∧ ∀ c : ℝ, P.Q x y ≤ (c : EReal) →
      P.zeta x + ((c / α * ‖y - yp‖ ^ 2 : ℝ) : EReal) ≤ (c : EReal) * P.eta x yp) :=
  FracMPGA.main P hA1 x y α hα yp hyp
