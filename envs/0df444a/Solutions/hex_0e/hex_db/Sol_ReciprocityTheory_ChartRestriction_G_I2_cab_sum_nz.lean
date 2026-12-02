-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_sum_nz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:00:05.329548+00:00
-- url     : https://prove2.me/submissions/6ae7d1e3-6842-474b-ad7b-4e1491f3b28f

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Theorems.hex_06.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_uc_ne
import Theorems.hex_35.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_I2_columnVector_ne_zero
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
private theorem Hf_eq_inner_swap' {ι : Type} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    Hf v w = inner ℂ w v := by
  simp [Hf, PiLp.inner_apply, RCLike.inner_apply]
private theorem im_Hf_sum_real_smul {ι κ : Type} [Fintype ι] [Fintype κ] (x : EuclideanSpace ℂ ι) (r : κ → ℝ)
    (w : κ → EuclideanSpace ℂ ι) : (Hf x (∑ k, r k • w k)).im = ∑ k, r k * (Hf x (w k)).im := by
  rw [Hf_eq_inner_swap', sum_inner, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, ← Hf_eq_inner_swap']
  first | simp | simp [Complex.mul_im] | rfl
private theorem sum_inner_ob_smul_e {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) (a : EuclideanSpace ℂ ι)
    (ha : a ∈ K) : ∑ i, (inner ℝ ((Col.ob K) i) (⟨a, ha⟩ : K)) • (Col.e K i) = a := by
  have h := congrArg (fun w : K => (w : EuclideanSpace ℂ ι)) ((Col.ob K).sum_repr' ⟨a, ha⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h
private theorem uc_sub' {I : Submodule ℤ (Vsp X.dim)} (x y : Vsp X.dim) :
    Col.uc (IR I) (x - y) = Col.uc (IR I) x - Col.uc (IR I) y := by
  have h2 : Col.uc (IR I) (x - y + y) = Col.uc (IR I) (x - y) + Col.uc (IR I) y := Col.uc_add _ _
  rw [sub_add_cancel] at h2
  exact eq_sub_of_add_eq h2.symm
private theorem isU_uc' {I : Submodule ℤ (Vsp X.dim)} (x : Vsp X.dim) : IsU I x (Col.uc (IR I) x) := by
  refine ⟨?_, fun a ha => ?_⟩
  · simp only [Col.uc]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Col.ob (IR I) k).2
  · conv_rhs => rw [← sum_inner_ob_smul_e (IR I) a ha]
    rw [im_Hf_sum_real_smul]
    simp only [Col.uc, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Submodule.coe_inner, Col.z, Col.e]
    ring
private theorem uc_mem_IR {I : Submodule ℤ (Vsp X.dim)} (x : Vsp X.dim) : Col.uc (IR I) x ∈ IR I :=
  (isU_uc' x).1
private theorem sqrt_b0_dist_of_ne_of_isSplit {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)} (hI : IsSplit P I)
    {c c' : Col.Qc X I} (h : c ≠ c') :
    Real.sqrt (b0 (E := E) P.q P.R0) ≤
      dist (Col.uc (IR I) (cabOut c : Vsp X.dim)) (Col.uc (IR I) (cabOut c' : Vsp X.dim)) := by
  have hne : Col.uc (IR I) ((cabOut c - cabOut c' : X.L) : Vsp X.dim) ≠ 0 := by
    rw [Submodule.coe_sub, uc_sub']
    exact sub_ne_zero.mpr (cab_uc_ne h)
  have hs := hI.sep _ (cabOut c - cabOut c').2 _ (isU_uc' _) hne
  rw [dist_eq_norm, ← uc_sub', ← Submodule.coe_sub]
  calc Real.sqrt (b0 (E := E) P.q P.R0) ≤
        Real.sqrt (‖Col.uc (IR I) ((cabOut c - cabOut c' : X.L) : Vsp X.dim)‖ ^ 2) := Real.sqrt_le_sqrt hs
    _ = _ := Real.sqrt_sq (norm_nonneg _)
private theorem sqrt_b0_lower_bound_of_ne_zero {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)} (hI : IsSplit P I)
    {c : Col.Qc X I} (h : c ≠ 0) :
    Real.sqrt (b0 (E := E) P.q P.R0) ≤ ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ := by
  have hs := hI.sep _ (cabOut c).2 _ (isU_uc' _) (columnVector_ne_zero h)
  calc Real.sqrt (b0 (E := E) P.q P.R0) ≤ Real.sqrt (‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2) :=
        Real.sqrt_le_sqrt hs
    _ = _ := Real.sqrt_sq (norm_nonneg _)
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
end
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) {DF : ℕ} {P : Par X DF}
    {I : Submodule ℤ (Vsp X.dim)} (hI : IsSplit P I) :
    ∃ g' : ℕ, 2 * g' ≤ dstar (E := E) P.m ∧
      Summable (fun a : cabNZ X I =>
        Real.exp (-(Real.pi / 2 * P.q * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2))) ∧
      ∑' a : cabNZ X I, Real.exp (-(Real.pi / 2 * P.q *
          ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2)) ≤
        2 * 9 ^ g' * Real.exp (-(Real.pi / 2 * t0 (E := E) P.q P.R0)) := by
  obtain ⟨ρ, hρm, hρ⟩ := hI.rank
  obtain ⟨g, hg, hgd⟩ : ∃ g : ℕ, Col.dK (IR I) = 2 * g ∧ 2 * g ≤ dstar (E := E) P.m := by
    refine ⟨PT.f E * ρ, ?_, ?_⟩
    · rw [show Col.dK (IR I) = Module.finrank ℝ (IR I) from rfl, hρ]; ring
    · show 2 * (PT.f E * ρ) ≤ 2 * PT.f E * P.m
      rw [← mul_assoc]; gcongr
  refine ⟨g, hgd, ?_⟩
  have hq1 : (1 : ℝ) ≤ P.q := by exact_mod_cast P.hq
  have hq : (0 : ℝ) < P.q := by linarith
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have haq : 0 < Real.pi / 2 * P.q := mul_pos (by positivity) hq
  have hb : 0 < b0 (E := E) P.q P.R0 := by have := P.C2; linarith
  have hb0 : 0 < Real.pi / 2 * P.q * b0 (E := E) P.q P.R0 := mul_pos haq hb
  have ht0 : t0 (E := E) P.q P.R0 = P.q * b0 (E := E) P.q P.R0 := rfl
  have hcond : 2 * (g : ℝ) + 1 ≤ Real.pi / 2 * P.q * b0 (E := E) P.q P.R0 := by
    have hC5 := P.C5
    have hDF1 : (1 : ℝ) ≤ DF := by exact_mod_cast P.hDF
    have hlog : 0 ≤ Real.log ((P.q : ℝ) * DF) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hDF1)
    have hnn : 0 ≤ 4 * (DF : ℝ) * (7 + Real.log ((P.q : ℝ) * DF)) :=
      mul_nonneg (by positivity) (by linarith)
    have hgd' : 2 * (g : ℝ) ≤ (dstar (E := E) P.m : ℝ) := by exact_mod_cast hgd
    have ht0nn : 0 ≤ t0 (E := E) P.q P.R0 := by rw [ht0]; exact mul_nonneg hq.le hb.le
    have hmul : t0 (E := E) P.q P.R0 ≤ Real.pi / 2 * t0 (E := E) P.q P.R0 := by nlinarith
    have heq : Real.pi / 2 * P.q * b0 (E := E) P.q P.R0 = Real.pi / 2 * t0 (E := E) P.q P.R0 := by
      rw [ht0]; ring
    rw [heq]
    linarith
  have hsa : 0 < Real.sqrt (Real.pi / 2 * P.q) := Real.sqrt_pos.mpr haq
  have hsb : 0 < Real.sqrt (b0 (E := E) P.q P.R0) := Real.sqrt_pos.mpr hb
  have hsa' := hsa.ne'
  have hsb' := hsb.ne'
  have h4 : (0 : ℝ) < 4 * Real.sqrt (Real.pi / 2 * P.q) := mul_pos (by norm_num) hsa
  have hR0pos : 0 < 4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hb0)
  have hR0cond : 16 * (2 * (g : ℝ) + 1) ≤ (4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb0.le]
    linarith
  have hlow : ∀ i : cabNZ X I,
      4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0) ≤
        4 * Real.sqrt (Real.pi / 2 * P.q) * ‖Col.uc (IR I) (cabOut (i : Col.Qc X I) : Vsp X.dim)‖ := by
    intro i
    have hi : (i : Col.Qc X I) ≠ 0 := fun h0 => i.2 (by simp [h0])
    have hsq := sqrt_b0_lower_bound_of_ne_zero hI hi
    rw [Real.sqrt_mul haq.le, mul_assoc]
    gcongr
  have hpack : ∀ R : ℝ, 4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0) ≤ R →
      ∀ S : Finset (cabNZ X I),
        (∀ i ∈ S, 4 * Real.sqrt (Real.pi / 2 * P.q) *
          ‖Col.uc (IR I) (cabOut (i : Col.Qc X I) : Vsp X.dim)‖ ≤ R) →
        (S.card : ℝ) ≤ (3 * R / (4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0))) ^ (2 * g) := by
    intro R hR S hS
    let φ : cabNZ X I → EuclideanSpace ℝ (Fin (Col.dK (IR I))) :=
      fun i => (Col.ob (IR I)).repr ⟨Col.uc (IR I) (cabOut i.1 : Vsp X.dim), uc_mem_IR _⟩
    have hφ : Function.Injective φ := by
      intro i j hij
      have h1 : Col.uc (IR I) (cabOut i.1 : Vsp X.dim) = Col.uc (IR I) (cabOut j.1 : Vsp X.dim) :=
        congrArg Subtype.val ((Col.ob (IR I)).repr.injective hij)
      by_contra hne
      have hne' : (i : Col.Qc X I) ≠ j := fun h0 => hne (Subtype.ext h0)
      have h2 := sqrt_b0_dist_of_ne_of_isSplit hI hne'
      rw [h1, dist_self] at h2
      linarith
    have hδR : Real.sqrt (b0 (E := E) P.q P.R0) ≤ R / (4 * Real.sqrt (Real.pi / 2 * P.q)) := by
      rw [le_div_iff₀ h4]
      rw [Real.sqrt_mul haq.le] at hR
      nlinarith
    have hnorm : ∀ x ∈ S.image φ, ‖x‖ ≤ R / (4 * Real.sqrt (Real.pi / 2 * P.q)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      show ‖(Col.ob (IR I)).repr ⟨Col.uc (IR I) (cabOut i.1 : Vsp X.dim), uc_mem_IR _⟩‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      show ‖Col.uc (IR I) (cabOut i.1 : Vsp X.dim)‖ ≤ _
      rw [le_div_iff₀ h4]
      nlinarith [hS i hi]
    have hsep : ∀ x ∈ S.image φ, ∀ y ∈ S.image φ, x ≠ y →
        Real.sqrt (b0 (E := E) P.q P.R0) ≤ dist x y := by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hne : (i : Col.Qc X I) ≠ j := fun h0 => hxy (congrArg φ (Subtype.ext h0))
      show _ ≤ dist ((Col.ob (IR I)).repr ⟨Col.uc (IR I) (cabOut i.1 : Vsp X.dim), uc_mem_IR _⟩)
        ((Col.ob (IR I)).repr ⟨Col.uc (IR I) (cabOut j.1 : Vsp X.dim), uc_mem_IR _⟩)
      rw [LinearIsometryEquiv.dist_map]
      exact sqrt_b0_dist_of_ne_of_isSplit hI hne
    have key := hP (Col.dK (IR I)) (S.image φ) (Real.sqrt (b0 (E := E) P.q P.R0))
      (R / (4 * Real.sqrt (Real.pi / 2 * P.q))) hsb hδR hnorm hsep
    rw [Finset.card_image_of_injective _ hφ, hg] at key
    convert key using 2
    rw [Real.sqrt_mul haq.le]
    field_simp
  have hfun : (fun c : cabNZ X I =>
      Real.exp (-(4 * Real.sqrt (Real.pi / 2 * P.q) *
        ‖Col.uc (IR I) (cabOut (c : Col.Qc X I) : Vsp X.dim)‖) ^ 2 / 16)) =
      fun c : cabNZ X I => Real.exp (-(Real.pi / 2 * P.q *
        ‖Col.uc (IR I) (cabOut (c : Col.Qc X I) : Vsp X.dim)‖ ^ 2)) := by
    funext c
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt haq.le]
    ring
  have key : Summable (fun c : cabNZ X I =>
      Real.exp (-(4 * Real.sqrt (Real.pi / 2 * P.q) *
        ‖Col.uc (IR I) (cabOut (c : Col.Qc X I) : Vsp X.dim)‖) ^ 2 / 16)) ∧
      ∑' c : cabNZ X I, Real.exp (-(4 * Real.sqrt (Real.pi / 2 * P.q) *
        ‖Col.uc (IR I) (cabOut (c : Col.Qc X I) : Vsp X.dim)‖) ^ 2 / 16) ≤
        2 * 9 ^ g * Real.exp (-(4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0)) ^ 2 / 16) :=
    hA _ _ g _ hR0pos hR0cond hlow hpack
  obtain ⟨hs, ht⟩ := key
  rw [hfun] at hs ht
  refine ⟨hs, ht.trans (le_of_eq ?_)⟩
  have e1 : -(4 * Real.sqrt (Real.pi / 2 * P.q * b0 (E := E) P.q P.R0)) ^ 2 / 16 =
      -(Real.pi / 2 * t0 (E := E) P.q P.R0) := by
    rw [mul_pow, Real.sq_sqrt hb0.le, ht0]; ring
  rw [e1]
end ReciprocityTheory.ChartRestriction.G.I2
