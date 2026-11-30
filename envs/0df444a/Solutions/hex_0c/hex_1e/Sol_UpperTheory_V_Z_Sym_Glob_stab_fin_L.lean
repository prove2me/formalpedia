-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_fin_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:29:36.92287+00:00
-- url     : https://prove2.me/submissions/ce85d59b-13e3-425e-921c-4c581d9c17dc

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_61.hex_5d.Thm_UpperTheory_V_Z_Sym_Glob_stab_re_int
import Theorems.hex_ed.hex_f2.Thm_UpperTheory_V_Z_Sym_Glob_stab_im_int
import Theorems.hex_0e.hex_d6.Thm_UpperTheory_V_Z_Sym_Glob_stab_cv_mem
import Theorems.hex_cf.hex_23.Thm_UpperTheory_V_Z_Sym_Glob_stab_glob_int
import Theorems.hex_f4.hex_80.Thm_UpperTheory_V_Z_Sym_Glob_stab_fin_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (N : 𝓞 F) (hN : N ≠ 0) :
    {x : Lsq F Δ | (∀ v : Pl F, IsIntegral (Ov v) (cv v (N : F) • lmap (cv v) Δ x)) ∧
      ∀ σ : F →+* ℝ, σ (x.re ^ 2 - Δ * x.im ^ 2) ≤ 1}.Finite := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let σ0 : F →+* ℝ := (InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal w)).embedding
  have hΔ : Δ ≠ 0 := by
    intro h0
    have := hneg σ0
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 F) Δ
  have hb0 : algebraMap (𝓞 F) F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (nonZeroDivisors.ne_zero hb)
  set c : F := algebraMap (𝓞 F) F b with hc
  have hcΔ : IsIntegral ℤ (c ^ 2 * Δ) := by
    have e : c ^ 2 * Δ = algebraMap (𝓞 F) F (b * a) := by
      rw [← hab, map_mul]
      field_simp
      rw [hc]
      ring
    rw [e]
    exact (b * a).isIntegral_coe
  have hN' : (N : F) ≠ 0 := by
    intro h0
    apply hN
    exact_mod_cast h0
  have hloc : ∀ t : F, IsIntegral ℤ t → ∀ v : Pl F, IsIntegral (Ov v) (cv v t) := by
    intro t ht v
    have hm : cv v t ∈ v.adicCompletionIntegers F := stab_cv_mem v ⟨t, ht⟩
    exact isIntegral_algebraMap (x := (⟨cv v t, hm⟩ : Ov v))
  have hre : ∀ x : Lsq F Δ, (∀ v : Pl F, IsIntegral (Ov v) (cv v (N : F) • lmap (cv v) Δ x)) →
      IsIntegral ℤ (2 * ((N : F) * x.re)) := by
    intro x hx
    apply stab_glob_int
    intro v
    have h1 := stab_re_int (hx v)
    have e : 2 * (cv v (N : F) • lmap (cv v) Δ x).re = cv v (2 * ((N : F) * x.re)) := by
      rw [QuadraticAlgebra.re_smul, smul_eq_mul]
      simp [lmap, map_mul, map_ofNat]
    rwa [e] at h1
  have him : ∀ x : Lsq F Δ, (∀ v : Pl F, IsIntegral (Ov v) (cv v (N : F) • lmap (cv v) Δ x)) →
      IsIntegral ℤ (2 * (c * Δ * ((N : F) * x.im))) := by
    intro x hx
    apply stab_glob_int
    intro v
    have hc2 : IsIntegral (Ov v) (cv v c ^ 2 * cv v Δ) := by
      have := hloc _ hcΔ v
      simpa [map_mul, map_pow] using this
    have h1 := stab_im_int (hx v) hc2
    have e : 2 * (cv v c * cv v Δ * (cv v (N : F) • lmap (cv v) Δ x).im) =
        cv v (2 * (c * Δ * ((N : F) * x.im))) := by
      rw [QuadraticAlgebra.im_smul, smul_eq_mul]
      simp [lmap, map_mul, map_ofNat]
    rwa [e] at h1
  let B : ℝ := ∑ σ : F →+* ℝ, (2 * |σ (N : F)| + 2 * |σ c| * |σ (N : F)| * (1 - σ Δ))
  have hterm : ∀ σ : F →+* ℝ, 2 * |σ (N : F)| + 2 * |σ c| * |σ (N : F)| * (1 - σ Δ) ≤ B := by
    intro σ
    apply Finset.single_le_sum (f := fun σ : F →+* ℝ => 2 * |σ (N : F)| + 2 * |σ c| * |σ (N : F)| * (1 - σ Δ))
      _ (Finset.mem_univ σ)
    intro τ _
    have h1 : (0 : ℝ) ≤ 1 - τ Δ := by linarith [hneg τ]
    have h2 := abs_nonneg (τ (N : F))
    have h3 := abs_nonneg (τ c)
    have h4 : 0 ≤ 2 * |τ c| * |τ (N : F)| * (1 - τ Δ) := by positivity
    linarith
  have hbd : ∀ x : Lsq F Δ, (∀ σ : F →+* ℝ, σ (x.re ^ 2 - Δ * x.im ^ 2) ≤ 1) → ∀ σ : F →+* ℝ,
      |σ (2 * ((N : F) * x.re))| ≤ B ∧ |σ (2 * (c * Δ * ((N : F) * x.im)))| ≤ B := by
    intro x hx σ
    have h1 := hx σ
    simp only [map_sub, map_mul, map_pow] at h1
    have hd := hneg σ
    set r := σ x.re
    set i := σ x.im
    set d := σ Δ
    have hr : |r| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg i], by nlinarith [sq_nonneg i]⟩
    have hdi2 : (d * i) ^ 2 ≤ -d := by nlinarith [sq_nonneg i, sq_nonneg r]
    have hdi : |d * i| ≤ 1 - d := abs_le.mpr ⟨by nlinarith [sq_nonneg (d * i + 1)], by nlinarith [sq_nonneg (d * i - 1)]⟩
    have hA := abs_nonneg (σ (N : F))
    have hC := abs_nonneg (σ c)
    have hT := hterm σ
    have hP : 0 ≤ |σ c| * |σ (N : F)| * (1 - d) := mul_nonneg (mul_nonneg hC hA) (by linarith)
    constructor
    · simp only [map_mul, map_ofNat, abs_mul, abs_two]
      have : |σ (N : F)| * |r| ≤ |σ (N : F)| := by nlinarith
      nlinarith
    · simp only [map_mul, map_ofNat, abs_mul, abs_two]
      have e : |σ c| * |d| * (|σ (N : F)| * |i|) = |σ c| * |σ (N : F)| * |d * i| := by
        rw [abs_mul]; ring
      rw [e]
      have : |σ c| * |σ (N : F)| * |d * i| ≤ |σ c| * |σ (N : F)| * (1 - d) :=
        mul_le_mul_of_nonneg_left hdi (mul_nonneg hC hA)
      nlinarith
  let S1 := {t : F | IsIntegral ℤ t ∧ ∀ σ : F →+* ℝ, |σ t| ≤ B}
  have hS1 : S1.Finite := stab_fin_bd B
  let f : Lsq F Δ → F × F := fun x => (2 * ((N : F) * x.re), 2 * (c * Δ * ((N : F) * x.im)))
  apply Set.Finite.of_finite_image (f := f)
  · apply (hS1.prod hS1).subset
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨⟨hre x hx1, fun σ => (hbd x hx2 σ).1⟩, ⟨him x hx1, fun σ => (hbd x hx2 σ).2⟩⟩
  · intro x _ y _ hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [f] at h1 h2
    have h2' : (2 * c * Δ * (N : F)) * x.im = (2 * c * Δ * (N : F)) * y.im := by linear_combination h2
    have h1' : (2 * (N : F)) * x.re = (2 * (N : F)) * y.re := by linear_combination h1
    have hne1 : (2 * (N : F)) ≠ 0 := mul_ne_zero two_ne_zero hN'
    have hne2 : (2 * c * Δ * (N : F)) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb0) hΔ) hN'
    exact QuadraticAlgebra.ext (mul_left_cancel₀ hne1 h1') (mul_left_cancel₀ hne2 h2')
end UpperTheory.V.Z.Sym.Glob
