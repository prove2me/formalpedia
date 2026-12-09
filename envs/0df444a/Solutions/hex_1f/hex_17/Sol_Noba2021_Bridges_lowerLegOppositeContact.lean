-- Prove2me | solution 1 for Noba2021.Bridges.lowerLegOppositeContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:58:06.660423+00:00
-- url     : https://prove2.me/submissions/7eaf9233-6894-49cb-a110-94fb1a62eeaf

import Theorems.hex_9f.hex_0a.Thm_Noba2021_Bridges_upperLegOppositeContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (d : ℝ≥0) (hd : 0 < d) (ha : 0 < a) (L R : StieltjesFunction ℝ)
    (hband : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=0)
    (hdriver : Y (s+d)=Y s+p d)
    (hpath : ∀ t ∈ Ico s (s+d),
      R t=R s+LevyExtrema.SBA.runSup (fun u => -p u) (t-s).toNNReal ∧ L t=L s)
    (hup : a ≤ LevyExtrema.SBA.runSup (fun u => -p u) d-(-p d)) :
    Y (s+d)-L (s+d)+R (s+d)=a ∧ R (s+d)=leftLim R (s+d) := by
  let Z (t : ℝ) := a-Y t
  let P (t : ℝ≥0) := -p t
  have hp' : IsCadlag P := by
    intro t
    obtain ⟨l,hl⟩ := (hp t).2
    exact ⟨(hp t).1.neg,⟨-l,hl.neg⟩⟩
  have h0' : P 0=0 := by simp [P,h0]
  have hE (t : ℝ) : Z t-R t+L t=a-(Y t-L t+R t) := by unfold Z; ring
  have hb (t : ℝ) : Z t-R t+L t ∈ Icc 0 a := by
    rw [hE]
    exact ⟨sub_nonneg.mpr (hband t).2,sub_le_self _ (hband t).1⟩
  have hR' : R.measure {t | Z t-R t+L t<a}=0 := by
    convert hR using 2
    ext t
    change Z t-R t+L t<a ↔ 0<Y t-L t+R t
    rw [hE]; constructor <;> intro H <;> linarith
  have hL' : L.measure {t | 0<Z t-R t+L t}=0 := by
    convert hL using 2
    ext t
    change 0<Z t-R t+L t ↔ Y t-L t+R t<a
    rw [hE]; constructor <;> intro H <;> linarith
  have ha' : Z s-R s+L s=a := by rw [hE,hstart,sub_zero]
  have hp'' : Z (s+d)=Z s+P d := by unfold Z P; rw [hdriver]; ring
  obtain ⟨he,hI⟩ := Noba2021.Bridges.upperLegOppositeContact Z P hp' h0' a s d hd ha
    R L hb hR' hL' ha' hp'' hpath hup
  exact ⟨by rw [hE] at he; linarith,hI⟩
