-- Prove2me | solution 1 for Noba2021.Bridges.bvInteriorDensityCorrection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:25.83427+00:00
-- url     : https://prove2.me/submissions/ac9211f3-9441-4562-8aeb-5cffa9629cac

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Theorems.hex_22.hex_cc.Thm_Noba2021_Bridges_localDensityCorrection
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (d e : ℝ → ℝ) (a q β : ℝ)
    (hβ : 1≤β) (hC : Cline1 w d) (hd : ∀ x>0, 1≤d x ∧ d x≤β)
    (ha : ∀ x≥a, d x=1)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), generator M w d e x-q*w x=0) :
    ∃ D : ℝ → ℝ, Cline1 w D ∧ (∀ x>0, 1≤D x ∧ D x≤β) ∧ (∀ x≥a, D x=1) ∧
      ∀ x∈Ioo (0:ℝ) a, generator M w D e x-q*w x=0 := by
  classical
  let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
  let J (x : ℝ) := ∫ z, w (x+z)-w x ∂M.ν
  let G (x : ℝ) := q*w x-J x
  let S := Ioo (0:ℝ) a
  have h₀ (s : ℝ → ℝ) (x : ℝ) : generator M w s e x=b*s x+J x :=
    Noba2021.Bridges.bvGeneratorUncompensated M hBV hBig w L hw s e x
  have hJ : ContinuousOn J (Ioi 0) :=
    (Noba2021.generator_continuous P F M hM w d e hC (fun hn => (hn hBV).elim)).1 hBV
  have hG : ContinuousOn G (Ioi 0) := (hC.1.continuousOn.const_mul q).sub hJ
  have hZ : ∀ᵐ x ∂volume.restrict S, b*d x=G x := hAE.mono (fun x hx => by
    rw [h₀] at hx; unfold G; linarith)
  by_cases hb : b=0
  · have H : G =ᵐ[volume.restrict S] (fun _ => (0:ℝ)) :=
      hZ.mono (fun x hx => by rw [hb,zero_mul] at hx; exact hx.symm)
    have hEq := Measure.eqOn_open_of_ae_eq H isOpen_Ioo (hG.mono Ioo_subset_Ioi_self)
      continuousOn_const
    refine ⟨d,hC,hd,ha,fun x hx => ?_⟩
    rw [h₀,hb,zero_mul,zero_add]
    have H := hEq hx
    unfold G at H
    linarith
  · let c (x : ℝ) := G x/b
    let C (x : ℝ) := min β (max 1 (c x))
    have hc : ContinuousOn c (Ioi 0) := hG.div_const _
    have hClamp : ContinuousOn C (Ioi 0) := by
      intro x hx
      exact continuousWithinAt_const.min (continuousWithinAt_const.max (hc x hx))
    have hSame : c =ᵐ[volume.restrict S] d := hZ.mono (fun x hx => (div_eq_iff hb).mpr (by
      change G x=d x*b
      rw [mul_comm,hx]))
    have hSame' : C =ᵐ[volume.restrict S] d := by
      filter_upwards [hSame,ae_restrict_mem measurableSet_Ioo] with x hx hxs
      unfold C
      rw [hx,max_eq_right (hd x hxs.1).1,min_eq_right (hd x hxs.1).2]
    have H := Measure.eqOn_open_of_ae_eq (hSame'.trans hSame.symm) isOpen_Ioo
      (hClamp.mono Ioo_subset_Ioi_self) (hc.mono Ioo_subset_Ioi_self)
    let D := S.piecewise C d
    have hD : DensityOn w D (Ioi 0) :=
      Noba2021.Bridges.localDensityCorrection w d C a hC.2.1 hClamp hSame'
    refine ⟨D,⟨hC.1,hD,hC.2.2⟩,?_,?_,?_⟩
    · intro x hx
      by_cases h : x∈S
      · change 1≤D x ∧ D x≤β
        rw [show D x=C x by simp [D,h]]
        exact ⟨le_min hβ (le_max_left _ _),min_le_left _ _⟩
      · rw [show D x=d x by simp [D,h]]
        exact hd x hx
    · intro x hx
      have hn : x∉S := fun h => h.2.not_ge hx
      rw [show D x=d x by simp [D,hn]]
      exact ha x hx
    · intro x hx
      have hxS : x∈S := hx
      rw [h₀,show D x=C x by simp [D,hxS],H hxS]
      unfold c G
      field_simp [hb] <;> ring
