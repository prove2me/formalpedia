-- Prove2me | Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- name    : GroundTheory_GlobalFields_TateThesis_TateMain
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:44.424863+00:00
-- url     : https://prove2.me/theorems/020ea1b7-8f1a-5245-9054-db0bc84fff89
-- title:
--   Tate Main
-- statement:
--   Definitions and structural lemmas for Tate Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Theorems.hex_4e.hex_e0.Thm_GroundTheory_Global_adelicFourier_mem_schwartzBruhat
import Theorems.hex_16.hex_8e.Thm_GroundTheory_Global_continuous_thetaIntegral
import Theorems.hex_df.hex_25.Thm_GroundTheory_Global_existsUnique_cpow_of_pos_circle
import Theorems.hex_5c.hex_76.Thm_GroundTheory_Global_exists_norm_thetaIntegral_sub_le
import Theorems.hex_af.hex_dc.Thm_GroundTheory_Global_thetaIntegral_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
def posRealChar (w : InfinitePlace K) (χ : HeckeCharacter K) : {x : ℝ // 0 < x} →ₜ* Circle where
  toMonoidHom := χ.toIdele.comp (moduleSection w)
  continuous_toFun := χ.continuous_toIdele.comp (continuous_moduleSection w)
def archExponent (w : InfinitePlace K) (χ : HeckeCharacter K) : ℝ :=
  (existsUnique_cpow_of_pos_circle (posRealChar w χ)).exists.choose
def thetaFun (w : InfinitePlace K) (F : 𝔸[K] → ℂ) (χ : HeckeCharacter K) (x : ℝ) : ℂ :=
  if hx : 0 < x then thetaIntegral w F χ ⟨x, hx⟩ else 0
theorem thetaFun_of_pos (w : InfinitePlace K) (F : 𝔸[K] → ℂ) (χ : HeckeCharacter K) {x : ℝ}
    (hx : 0 < x) : thetaFun w F χ x = thetaIntegral w F χ ⟨x, hx⟩ :=
  dif_pos hx
theorem continuousOn_thetaFun (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) : ContinuousOn (thetaFun w F χ) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Set.Ioi (0 : ℝ)).domRestrict (thetaFun w F χ) =
      thetaIntegral w F χ ∘ fun x : Set.Ioi (0 : ℝ) ↦ (⟨x.1, x.2⟩ : {r : ℝ // 0 < r}) := by
    funext x
    exact thetaFun_of_pos w F χ x.2
  rw [h]
  exact (continuous_thetaIntegral w hF χ).comp (continuous_subtype_val.subtype_mk _)
theorem thetaFun_one_div (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (x : ℝ) (hx : x ∈ Set.Ioi 0) :
    thetaFun w F χ (1 / x) = ((1 : ℂ) * ↑(x ^ (1 : ℝ))) • thetaFun w (adelicFourier K F) χ⁻¹ x := by
  have hx' : 0 < x := hx
  have hx1 : 0 < 1 / x := one_div_pos.2 hx'
  rw [thetaFun_of_pos w F χ hx1, thetaFun_of_pos w _ χ⁻¹ hx', Real.rpow_one, one_mul, smul_eq_mul]
  have h : (⟨1 / x, hx1⟩ : {r : ℝ // 0 < r}) = (⟨x, hx'⟩ : {r : ℝ // 0 < r})⁻¹ :=
    Subtype.ext (by rw [Positive.coe_inv]; exact one_div x)
  rw [h, thetaIntegral_inv w hF χ]
theorem isBigO_thetaFun_sub (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (r : ℝ) :
    (fun x ↦ thetaFun w F χ x - thetaConstant F χ) =O[atTop] (· ^ r) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-r)
  obtain ⟨M, hM⟩ := exists_norm_thetaIntegral_sub_le w hF χ N
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h := hM ⟨x, hx0⟩ hx
  rw [← thetaFun_of_pos w F χ hx0] at h
  have hpow : (x ^ N)⁻¹ ≤ x ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ (x ^ N)⁻¹ * M := (norm_nonneg _).trans h
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 (pow_pos hx0 N))).1 h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le r), mul_comm M]
  exact h.trans (mul_le_mul_of_nonneg_right hpow hM0)
def thetaPair (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) : WeakFEPair ℂ where
  f := thetaFun w F χ
  g := thetaFun w (adelicFourier K F) χ⁻¹
  k := 1
  ε := 1
  f₀ := thetaConstant F χ
  g₀ := thetaConstant (adelicFourier K F) χ⁻¹
  hf_int := (continuousOn_thetaFun w hF χ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_thetaFun w (adelicFourier_mem_schwartzBruhat hF) χ⁻¹).locallyIntegrableOn
    measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := thetaFun_one_div w hF χ
  hf_top := isBigO_thetaFun_sub w hF χ
  hg_top := isBigO_thetaFun_sub w (adelicFourier_mem_schwartzBruhat hF) χ⁻¹
open Classical in

def tateZetaAt (w : InfinitePlace K) (F : 𝔸[K] → ℂ) (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  if hF : F ∈ schwartzBruhat K then (thetaPair w hF χ).Λ (s + (archExponent w χ : ℂ) * I) else 0
section Trivial
variable {χ : HeckeCharacter K} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
end Trivial
def tateZeta (F : 𝔸[K] → ℂ) (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  tateZetaAt (Classical.arbitrary (InfinitePlace K)) F χ s
end
end GroundTheory.Global


