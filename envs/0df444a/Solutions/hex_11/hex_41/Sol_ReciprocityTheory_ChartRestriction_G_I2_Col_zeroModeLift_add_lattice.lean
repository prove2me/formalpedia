-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.zeroModeLift_add_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:05:50.088569+00:00
-- url     : https://prove2.me/submissions/7beaab2f-16e3-45b9-9db6-a682642d6b2d

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Theorems.hex_6e.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_add_l
import Theorems.hex_24.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_decomp
import Theorems.hex_fb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_wmap
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_ce.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_z_im_Ip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {x : Vsp X.dim} (hx : x ∈ Ip X I) (v : Vsp X.dim) :
    F0 I q β (v + x) = (X.eps x : ℂ) ^ q * cexp (q * Real.pi * Hf v x + q * Real.pi * Hf x x / 2) * F0 I q β v := by
  unfold GT.Sec at hβ
  obtain ⟨-, hsec⟩ := hβ
  have hγ : wmap (IR I) x ∈ lat (YB hI hP q).b := by
    show wmap (IR I) x ∈ lat (bB hI hP)
    rw [lat_bB]
    exact wmap_mem_GB hx
  have h1 := hsec _ hγ (wmap (IR I) v)
  rw [show (YB hI hP q).ka = kaB X I q from rfl, kaB_wmap hI _ hx] at h1
  push_cast at h1
  have hz : ∀ k, z (IR I) k (v + x) = z (IR I) k v + z (IR I) k x := by
    intro k
    first
    | (simp only [z]; rw [Hf_add_l])
    | simp [z, Hf_add_l]
  have hzr : ∀ k, (starRingEnd ℂ) (z (IR I) k x) = z (IR I) k x := fun k =>
    Complex.conj_eq_iff_im.mpr (z_im_Ip hx k)
  have hd1 := Hf_decomp (K := IR I) (hK_of hI) v x
  have hd2 := Hf_decomp (K := IR I) (hK_of hI) x x
  unfold F0 S
  rw [map_add, h1, Hf_wmap (hK_of hI), Hf_wmap (hK_of hI), hd1, hd2]
  simp only [hz, hzr]
  have hexp : ∀ a b c d : ℂ, a + b = c + d → cexp a * cexp b = cexp c * cexp d := by
    intro a b c d h
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  have hs : ∑ k, (z (IR I) k v + z (IR I) k x) ^ 2 = ∑ k, z (IR I) k v ^ 2 +
      2 * ∑ k, z (IR I) k v * z (IR I) k x + ∑ k, z (IR I) k x * z (IR I) k x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have key := hexp ((q : ℂ) * Real.pi / 2 * ∑ k, (z (IR I) k v + z (IR I) k x) ^ 2)
    ((q : ℂ) * Real.pi * Hf (p2 (IR I) v) (p2 (IR I) x) +
      q * Real.pi * Hf (p2 (IR I) x) (p2 (IR I) x) / 2)
    ((q : ℂ) * Real.pi * (∑ k, z (IR I) k v * z (IR I) k x + Hf (p2 (IR I) v) (p2 (IR I) x)) +
      q * Real.pi * (∑ k, z (IR I) k x * z (IR I) k x + Hf (p2 (IR I) x) (p2 (IR I) x)) / 2)
    ((q : ℂ) * Real.pi / 2 * ∑ k, z (IR I) k v ^ 2) (by rw [hs]; ring)
  linear_combination ((X.eps x : ℂ) ^ q * β (wmap (IR I) v)) * key
end ReciprocityTheory.ChartRestriction.G.I2.Col
