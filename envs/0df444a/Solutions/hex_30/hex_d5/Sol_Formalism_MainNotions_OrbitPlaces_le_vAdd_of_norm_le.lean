-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.le_vAdd_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:05:06.926299+00:00
-- url     : https://prove2.me/submissions/7e341b81-bbfd-43dd-9dcc-0c5d47d2059e

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_ec.hex_bb.Thm_Formalism_MainNotions_OrbitPlaces_p_ne
import Theorems.hex_4e.hex_c2.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_pow
import Theorems.hex_a2.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_npow
import Theorems.hex_34.hex_fd.Thm_Formalism_MainNotions_OrbitPlaces_norm_le_iff
import Theorems.hex_5e.hex_59.Thm_Formalism_MainNotions_OrbitPlaces_norm_p
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}
variable (w : D.what₂.places.Pl) (iL : D.what₂.LL →+* ℂ_[D.what₂.places.resChar w])
  (hint : ∀ x, x ∈ intW D.what₂.places w ↔ ‖iL x‖ ≤ 1)
include hint
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {b : D.what₂.LL} (hb : b ≠ 0) {B : ℝ}
    (h : ‖iL b‖ ≤ ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-B)) : ur D w B ≤ (vAdd (D.plEq w) b : ℝ) := by
  obtain ⟨k1, k2, hn⟩ : ∃ k1 k2 : ℕ, vAdd (D.plEq w) b = (k1 : ℤ) - (k2 : ℤ) :=
    ⟨(vAdd (D.plEq w) b).toNat, (-(vAdd (D.plEq w) b)).toNat, by omega⟩
  have hp0 := p_ne w
  have hP1 : (1 : ℝ) < ((D.what₂.places.resChar w : ℕ) : ℝ) := by exact_mod_cast (D.what₂.places.resChar_prime w).one_lt
  have hP0 : (0 : ℝ) < ((D.what₂.places.resChar w : ℕ) : ℝ) := lt_trans one_pos hP1
  have hX : b ^ D.what₂.places.ramIdx w * ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hp0)
  have hY : ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k1 ≠ 0 := pow_ne_zero _ hp0
  have hv : vAdd (D.plEq w) (b ^ D.what₂.places.ramIdx w * ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k2) =
      vAdd (D.plEq w) (((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k1) := by
    rw [vAdd_mul w (pow_ne_zero _ hb) (pow_ne_zero _ hp0), vAdd_npow w hb, vAdd_pow, vAdd_pow, hn]
    ring
  have hE : ‖iL (b ^ D.what₂.places.ramIdx w * ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k2)‖ =
      ‖iL (((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k1)‖ :=
    le_antisymm ((norm_le_iff w iL hint hX hY).2 hv.symm.le) ((norm_le_iff w iL hint hY hX).2 hv.le)
  rw [map_mul, map_pow, map_pow, map_pow, norm_mul, norm_pow, norm_pow, norm_pow, norm_p] at hE
  have hinv : ∀ k : ℕ, (((D.what₂.places.resChar w : ℕ) : ℝ)⁻¹) ^ k = ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-(k : ℝ)) := fun k => by
    rw [Real.rpow_neg hP0.le, Real.rpow_natCast, inv_pow]
  have hle : ‖iL b‖ ^ D.what₂.places.ramIdx w ≤
      ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-B * (D.what₂.places.ramIdx w : ℝ)) := by
    rw [Real.rpow_mul hP0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  rw [hinv, hinv] at hE
  have h3 : ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-(k1 : ℝ)) ≤
      ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-B * (D.what₂.places.ramIdx w : ℝ) + -(k2 : ℝ)) := by
    rw [Real.rpow_add hP0, ← hE]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hP0.le _)
  have h4 := (Real.rpow_le_rpow_left_iff hP1).1 h3
  have h5 : (vAdd (D.plEq w) b : ℝ) = (k1 : ℝ) - (k2 : ℝ) := by exact_mod_cast hn
  unfold ur
  rw [h5]
  linarith
end Formalism.MainNotions.OrbitPlaces
