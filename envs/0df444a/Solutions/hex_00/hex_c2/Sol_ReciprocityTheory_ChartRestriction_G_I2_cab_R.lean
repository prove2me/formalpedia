-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:11:46.041834+00:00
-- url     : https://prove2.me/submissions/a77090d5-7280-4c5c-841f-85bdbc7ae3af

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Theorems.hex_0e.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_sum_nz
import Theorems.hex_08.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_I2_translate_zero_zeroModeLift
import Theorems.hex_a7.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_expo2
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
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hI : IsSplit P I) (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound)
    {β : EuclideanSpace ℂ (Fin (Col.gB (IR I))) → ℂ} (hβ : β ∈ (Col.YB hI hP P.q).Sec P.q)
    (B : ℝ) (hB : 0 ≤ B)
    (hT1 : ∀ v, Summable (fun c => Col.Tc X I P.q β c v))
    (hT2 : ∀ c v, ‖Col.Tc X I P.q β c v‖ ≤ B * Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2) *
      Real.exp (-(P.q * Real.pi * ‖Col.uc (IR I) v - Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2)))
    (v : Vsp X.dim) :
    ‖Col.sP X I P.q β v - Col.F0 I P.q β v‖ ≤ B * ∑' a : cabNZ X I,
      Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2 - P.q * Real.pi * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2 +
        2 * P.q * Real.pi * ‖v‖ * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖) := by
  have hq : (0 : ℝ) < P.q := by
    have := P.hq
    exact_mod_cast (by omega : 0 < P.q)
  obtain ⟨g', -, hs, -⟩ := cab_sum_nz hP hA hI
  have huc : ‖Col.uc (IR I) v‖ ≤ ‖v‖ := by
    have hU := isU_uc' (I := I) v
    have h1 : ‖Col.uc (IR I) v‖ ^ 2 = (Hf v (Col.uc (IR I) v)).im := by
      rw [← real_inner_self_eq_norm_sq]
      exact hU.2 _ hU.1
    have h2 : (Hf v (Col.uc (IR I) v)).im ≤ ‖v‖ * ‖Col.uc (IR I) v‖ := by
      calc (Hf v (Col.uc (IR I) v)).im ≤ ‖Hf v (Col.uc (IR I) v)‖ := by
            first
              | exact Complex.im_le_norm _
              | exact Complex.im_le_abs _
              | exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
        _ ≤ ‖Col.uc (IR I) v‖ * ‖v‖ := by rw [Hf_eq_inner_swap']; exact norm_inner_le_norm _ _
        _ = ‖v‖ * ‖Col.uc (IR I) v‖ := mul_comm _ _
    nlinarith [norm_nonneg (Col.uc (IR I) v), norm_nonneg v]
  have hterm : ∀ c : Col.Qc X I, ‖Col.Tc X I P.q β c v‖ ≤ B * Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2 -
      P.q * Real.pi * ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2 + 2 * P.q * Real.pi * ‖v‖ * ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖) := by
    intro c
    refine (hT2 c v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hd := norm_sub_norm_le (Col.uc (IR I) (cabOut c : Vsp X.dim)) (Col.uc (IR I) v)
    have hd2 := norm_sub_norm_le (Col.uc (IR I) v) (Col.uc (IR I) (cabOut c : Vsp X.dim))
    rw [norm_sub_rev] at hd
    have hsq : ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2 - 2 * ‖Col.uc (IR I) v‖ * ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ≤
        ‖Col.uc (IR I) v - Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd2), sq_nonneg ‖Col.uc (IR I) v‖,
        norm_nonneg (Col.uc (IR I) v - Col.uc (IR I) (cabOut c : Vsp X.dim))]
    have hkey : ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2 - 2 * ‖v‖ * ‖Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ≤
        ‖Col.uc (IR I) v - Col.uc (IR I) (cabOut c : Vsp X.dim)‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left huc (norm_nonneg (Col.uc (IR I) (cabOut c : Vsp X.dim)))]
    have hqpi : 0 ≤ (P.q : ℝ) * Real.pi := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hkey hqpi]
  have hC : ∀ a : cabNZ X I, Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2 - P.q * Real.pi * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2 +
      2 * P.q * Real.pi * ‖v‖ * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖) ≤
      Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2 + 2 * P.q * Real.pi * ‖v‖ ^ 2) *
        Real.exp (-(Real.pi / 2 * P.q * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2)) := by
    intro a
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := cab_expo2 (t := ‖v‖) (u := ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖) hq
    linarith
  have hsum : Summable (fun a : cabNZ X I => Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2 -
      P.q * Real.pi * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2 + 2 * P.q * Real.pi * ‖v‖ * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hC (hs.mul_left _)
  have hnsum : Summable (fun a : cabNZ X I => ‖Col.Tc X I P.q β a v‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hterm a) (hsum.mul_left B)
  have hsplit : Col.sP X I P.q β v - Col.F0 I P.q β v = ∑' a : cabNZ X I, Col.Tc X I P.q β a v := by
    have h0 : Col.F0 I P.q β v = Col.Tc X I P.q β 0 v := by rw [translate_zero_zeroModeLift hI hP P.q hβ]
    have h1 : ∑ x ∈ ({0} : Finset (Col.Qc X I)), Col.Tc X I P.q β x v +
        ∑' x : ↥((({0} : Finset (Col.Qc X I)) : Set (Col.Qc X I))ᶜ), Col.Tc X I P.q β x v =
        ∑' x, Col.Tc X I P.q β x v := by
      first | exact sum_add_tsum_compl (hT1 v) | exact (hT1 v).sum_add_tsum_compl
    rw [Finset.sum_singleton] at h1
    rw [h0, Col.sP, ← h1]
    first | exact add_sub_cancel_left _ _ | abel | simp
  rw [hsplit]
  calc ‖∑' a : cabNZ X I, Col.Tc X I P.q β a v‖ ≤ ∑' a : cabNZ X I, ‖Col.Tc X I P.q β a v‖ :=
        norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' a : cabNZ X I, B * Real.exp (P.q * Real.pi * ‖v‖ ^ 2 / 2 -
          P.q * Real.pi * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖ ^ 2 + 2 * P.q * Real.pi * ‖v‖ * ‖Col.uc (IR I) (cabOut (a : Col.Qc X I) : Vsp X.dim)‖) := by
        first
          | exact tsum_le_tsum (fun a => hterm a) hnsum (hsum.mul_left B)
          | exact Summable.tsum_le_tsum (fun a => hterm a) hnsum (hsum.mul_left B)
    _ = _ := tsum_mul_left
end ReciprocityTheory.ChartRestriction.G.I2
