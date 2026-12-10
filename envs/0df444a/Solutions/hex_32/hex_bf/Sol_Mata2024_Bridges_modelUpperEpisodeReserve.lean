-- Prove2me | solution 1 for Mata2024.Bridges.modelUpperEpisodeReserve
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:45:08.208234+00:00
-- url     : https://prove2.me/submissions/184f7d4d-0d37-47fa-8bb5-f003cc200d17

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_91.hex_2f.Thm_Noba2021_Bridges_upperLegActualPrefix
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : 0<a) (U D : ℕ → Ω → WithTop ℝ≥0) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    U 0=firstAbove (lower M x) a →
    (∀ n, (∀ ω, U n ω=⊤ → D n ω=⊤) ∧ (∀ ω, D n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) →
    ∀ᵐ ω ∂P, ∀ n (s : ℝ≥0), U n ω=(s:WithTop ℝ≥0) →
      let p (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
      ∀ u : ℝ≥0, (u:WithTop ℝ≥0)<A p →
        reserve M x (barrier M a x) (s+u) ω = a-(LevyExtrema.SBA.runSup p u-p u) := by
  dsimp only
  intro hInit h
  let π := barrier M a x
  have hp := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have he := Noba2021.Bridges.modelCanonicalEpisodeSpecification M a x ha U D hInit h
  filter_upwards [hp.1.2.2,hp.2,he,M.levy.cadlag_ae] with ω ho hb he₀ hc
  let p (t : ℝ≥0) := M.X t ω
  let Q (t : ℝ≥0) := x+p t
  let Y (t : ℝ) := if t<0 then 0 else Q t.toNNReal
  have hY : PathHyp Y a := Noba2021.Bridges.initialAtomPathHyp p hc x a ha
  obtain ⟨L,R,hL0,hR0,hLR,hB,hL,hR,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Q _ _ a ha.le ho.1 ho.2.1 ho.2.2.1
      ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  obtain ⟨L',R',_,_,hLR',_,_,hU,_⟩ := he₀
  intro n s hs
  have hYp (t : ℝ≥0) : Y t=x+p t := by unfold Y; rw [if_neg t.coe_nonneg.not_gt,Real.toNNReal_coe]
  have hE (t : ℝ≥0) : Y t-L t+R t=reserve M x π t ω := by
    rw [hYp,(hLR t).1,(hLR t).2]; rfl
  have hStart : Y s-L s+R s=a := by
    rw [(hLR s).1,(hLR s).2,← (hLR' s).1,← (hLR' s).2]
    exact (hU n s hs).1
  let p' (u : ℝ≥0) := p (s+u)-p s
  have hShift := Noba2021.Bridges.cadlagTimeShift p hc s
  have hDriver (v : ℝ≥0) : Y ((s:ℝ)+v)=Y s+p' v := by
    rw [← NNReal.coe_add,hYp,hYp]; unfold p'; ring
  have hShiftY (t : ℝ) : Y (max (s:ℝ) t)+(-L s+R s)=a+p' (t-s).toNNReal := by
    rcases le_or_gt t (s:ℝ) with h|h
    · rw [max_eq_left h,Real.toNNReal_of_nonpos (sub_nonpos.mpr h)]
      rw [show p' 0 = 0 from hShift.2]
      linarith
    · rw [max_eq_right h.le]
      have ht : (s:ℝ)+((t-s).toNNReal:ℝ)=t := by
        rw [Real.coe_toNNReal (t-s) (sub_nonneg.mpr h.le)]; ring
      rw [← ht,hDriver]
      rw [ht]
      linarith
  intro u hu
  let T : ℝ := (s:ℝ)+u
  have hTu : (T-(s:ℝ)).toNNReal=u := by
    rw [show T-(s:ℝ)=(u:ℝ) by dsimp [T]; ring,Real.toNNReal_coe]
  have H := Noba2021.Bridges.upperLegActualPrefix Y p' hShift.1 hShift.2 a s T
    s.coe_nonneg hY L R hB hL hR hShiftY (by rwa [hTu]) T
    ⟨le_add_of_nonneg_right u.coe_nonneg,le_rfl⟩
  rw [hTu] at H
  rw [← hE,NNReal.coe_add,hDriver,H.1,H.2]
  change Y s+p' u-(L s+LevyExtrema.SBA.runSup p' u)+R s = _
  linarith
