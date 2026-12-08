-- Prove2me | solution 1 for Noba2018.Periodic.positiveSmoothFitShapeFromOriginLiminf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:05:32.265809+00:00
-- url     : https://prove2.me/submissions/4a8e6195-8953-4a08-a3de-bc2545beecc7

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (D K ρ h : ℝ → ℝ) (d s : ℝ) (hs : 0 < s)
    (hK : Tendsto K (𝓝[>] (0:ℝ)) (𝓝 d))
    (hρ : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 s))
    (hρpos : ∀ t > 0, 0 < ρ t)
    (hrel : ∀ t > 0, D t = K t + ρ t * h t)
    (hleft : ∀ x > 0, 0 < h x → ∀ y ∈ Ioo 0 x, h x ≤ h y) :
    (d : EReal) < Filter.liminf (fun t => (D t : EReal)) (𝓝[>] (0:ℝ)) ↔
      ∃ x > 0, 0 < h x := by
  have hp : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  constructor
  · intro hd
    obtain ⟨a, hda, ha⟩ := EReal.exists_between_coe_real hd
    have hD : ∀ᶠ y in 𝓝[>] (0:ℝ), a < D y := by
      filter_upwards [eventually_lt_of_lt_liminf ha] with y hy
      exact EReal.coe_lt_coe_iff.mp hy
    have hk : ∀ᶠ y in 𝓝[>] (0:ℝ), K y < a :=
      hK.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hda))
    obtain ⟨y,hy,hd',hk'⟩ := (hp.and (hD.and hk)).exists
    have hpos : 0 < ρ y * h y := by
      have hh := hrel y hy
      linarith
    exact ⟨y,hy,(mul_pos_iff_of_pos_left (hρpos y hy)).mp hpos⟩
  · rintro ⟨x,hx,hx'⟩
    let a := d+s*h x/2
    have hax : a < d+s*h x := by dsimp [a]; linarith [mul_pos hs hx']
    have hsum : ∀ᶠ y in 𝓝[>] (0:ℝ), a < K y+ρ y*h x :=
      (hK.add (hρ.mul_const (h x))).eventually (Ioi_mem_nhds hax)
    have hlt : ∀ᶠ y in 𝓝[>] (0:ℝ), y < x :=
      nhdsWithin_le_nhds (Iio_mem_nhds hx)
    have hd' : ∀ᶠ y in 𝓝[>] (0:ℝ), (a:EReal) ≤ (D y:EReal) := by
      filter_upwards [hp,hlt,hsum] with y hy hyx hh
      rw [EReal.coe_le_coe_iff,hrel y hy]
      exact hh.le.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hleft x hx hx' y ⟨hy,hyx⟩) (hρpos y hy).le) _)
    have hda : (d:EReal) < (a:EReal) := by
      rw [EReal.coe_lt_coe_iff]
      dsimp [a]
      linarith [mul_pos hs hx']
    exact hda.trans_le (le_liminf_of_le (h := hd'))

#print axioms solution
