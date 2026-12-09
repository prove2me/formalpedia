-- Prove2me | solution 1 for Noba2021.Bridges.pairExitCashImplications
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:17:47.574515+00:00
-- url     : https://prove2.me/submissions/8cc3e567-f793-4d47-8d93-91c32f1d0b97

import Theorems.hex_42.hex_c5.Thm_Noba2021_Bridges_pairFirstExitCash
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (a e : ℝ) (ha : 0 < a)
    (hy0 : Y 0 ∈ Icc 0 a) (hz0 : Z 0 ∈ Icc 0 a)
    (hyNeg : ∀ t < 0, Y t ∈ Icc 0 a) (hzNeg : ∀ t < 0, Z t ∈ Icc 0 a)
    (hY : PathHyp Y a) (hZ : PathHyp Z a)
    (hYr : ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => Y (s:ℝ)) (Ici t) t)
    (hZr : ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => Z (s:ℝ)) (Ici t) t)
    (hshift : ∀ t ≥ 0, Z t = Y t+e)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hL₁ : ∀ t < 0, L₁ t = 0) (hR₁ : ∀ t < 0, R₁ t = 0)
    (hL₂ : ∀ t < 0, L₂ t = 0) (hR₂ : ∀ t < 0, R₂ t = 0)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-L₂ t+R₂ t ∈ Icc 0 a)
    (hU₁ : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hU₂ : L₂.measure {t | Z t-L₂ t+R₂ t < a} = 0)
    (hD₁ : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hD₂ : R₂.measure {t | 0 < Z t-L₂ t+R₂ t} = 0)
    (ho : ∀ t ≥ 0, Y t-L₁ t+R₁ t ≤ Z t-L₂ t+R₂ t)
    (hl : ∀ t ≥ 0, L₁ t ≤ L₂ t) (hr : ∀ t ≥ 0, R₂ t ≤ R₁ t) :
    let U₁ := firstAbove (fun t (_ : Unit) => Y (t:ℝ)) a ()
    let D₁ := firstBelow (fun t (_ : Unit) => Y (t:ℝ)) 0 ()
    let U₂ := firstAbove (fun t (_ : Unit) => Z (t:ℝ)) a ()
    let D₂ := firstBelow (fun t (_ : Unit) => Z (t:ℝ)) 0 ()
    ((∀ s : ℝ≥0, U₁ = (s:WithTop ℝ≥0) → U₁ < D₁ → L₂ s-L₁ s = e) ∧
     (∀ s : ℝ≥0, U₂ = (s:WithTop ℝ≥0) → U₂ < D₂ → ∀ t : ℝ≥0, t < s → L₂ t-L₁ t = 0) ∧
     (¬ U₂ < D₂ → ∀ t : ℝ≥0, L₂ t-L₁ t = 0)) ∧
    ((∀ s : ℝ≥0, D₂ = (s:WithTop ℝ≥0) → D₂ < U₂ → R₁ s-R₂ s = e) ∧
     (∀ s : ℝ≥0, D₁ = (s:WithTop ℝ≥0) → D₁ < U₁ → ∀ t : ℝ≥0, t < s → R₁ t-R₂ t = 0) ∧
     (¬ D₁ < U₁ → ∀ t : ℝ≥0, R₁ t-R₂ t = 0)) := by
  dsimp only
  let U₁ := firstAbove (fun t (_ : Unit) => Y (t:ℝ)) a ()
  let D₁ := firstBelow (fun t (_ : Unit) => Y (t:ℝ)) 0 ()
  let U₂ := firstAbove (fun t (_ : Unit) => Z (t:ℝ)) a ()
  let D₂ := firstBelow (fun t (_ : Unit) => Z (t:ℝ)) 0 ()
  obtain ⟨pY,uY,dY,cY⟩ := Noba2021.Bridges.bandExitClassification
    (fun s : ℝ≥0 => Y (s:ℝ)) a ha (by simpa using hy0) hYr
  obtain ⟨pZ,uZ,dZ,cZ⟩ := Noba2021.Bridges.bandExitClassification
    (fun s : ℝ≥0 => Z (s:ℝ)) a ha (by simpa using hz0) hZr
  have bandPrefix (W : ℝ → ℝ) (hNeg : ∀ t < 0, W t ∈ Icc 0 a)
      (U D : WithTop ℝ≥0)
      (hp : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < U → (t:WithTop ℝ≥0) < D → W (t:ℝ) ∈ Icc 0 a)
      (s : ℝ≥0) (hUs : (s:WithTop ℝ≥0) ≤ U) (hDs : (s:WithTop ℝ≥0) ≤ D) :
      ∀ t < (s:ℝ), W t ∈ Icc 0 a := by
    intro t ht
    rcases lt_or_ge t 0 with hn | hn
    · exact hNeg t hn
    · have hts : t.toNNReal < s := by
        exact_mod_cast (show (t.toNNReal:ℝ) < (s:ℝ) by rwa [Real.coe_toNNReal _ hn])
      have hh : (t.toNNReal:WithTop ℝ≥0) < (s:WithTop ℝ≥0) := by exact_mod_cast hts
      simpa only [Real.coe_toNNReal _ hn] using hp _ (hh.trans_le hUs) (hh.trans_le hDs)
  have both (s : ℝ≥0) := Noba2021.Bridges.pairFirstExitCash Y Z a e (s:ℝ) ha
    s.coe_nonneg hY hZ hshift L₁ R₁ L₂ R₂ hL₁ hR₁ hL₂ hR₂ h1 h2 hU₁ hU₂ hD₁ hD₂ ho hl hr
  have preUpY (s : ℝ≥0) (hs : U₁ = (s:WithTop ℝ≥0)) (hu : U₁ < D₁) :=
    bandPrefix Y hyNeg U₁ D₁ pY s hs.ge (hs ▸ hu.le)
  have preDnY (s : ℝ≥0) (hs : D₁ = (s:WithTop ℝ≥0)) (hd : D₁ < U₁) :=
    bandPrefix Y hyNeg U₁ D₁ pY s (hs ▸ hd.le) hs.ge
  have preUpZ (s : ℝ≥0) (hs : U₂ = (s:WithTop ℝ≥0)) (hu : U₂ < D₂) :=
    bandPrefix Z hzNeg U₂ D₂ pZ s hs.ge (hs ▸ hu.le)
  have preDnZ (s : ℝ≥0) (hs : D₂ = (s:WithTop ℝ≥0)) (hd : D₂ < U₂) :=
    bandPrefix Z hzNeg U₂ D₂ pZ s (hs ▸ hd.le) hs.ge
  constructor
  · refine ⟨fun s hs hu => ((both s).1 (preUpY s hs hu)).1 (uY _ hs), ?_, ?_⟩
    · intro s hs hu t ht
      exact ((both s).2.1 (preUpZ s hs hu)).2.1 (uZ _ hs) _ t.coe_nonneg (by exact_mod_cast ht)
    · intro hn t
      rcases cZ with ⟨hu,hd⟩ | ⟨s,hs,hu⟩ | ⟨s,hs,hd⟩
      · let s := t+1
        have hpre := bandPrefix Z hzNeg U₂ D₂ pZ s (by change U₂ = ⊤ at hu; rw [hu]; exact le_top)
          (by change D₂ = ⊤ at hd; rw [hd]; exact le_top)
        have hCash := (Noba2021.Bridges.reflectionFirstExitClip Z a (s:ℝ) hZ
          L₂ R₂ hL₂ hR₂ h2 hU₂ hD₂ hpre).1 (t:ℝ) (by simp [s])
        have hnon : 0 ≤ L₁ (t:ℝ) :=
          (hL₁ (-1) (by norm_num)).symm.trans_le (L₁.mono (by linarith [t.coe_nonneg]))
        linarith [hCash.1,hl _ t.coe_nonneg]
      · exact (hn hu).elim
      · exact ((both s).2.1 (preDnZ s hs hd)).1 (dZ _ hs) _ t.coe_nonneg
  · refine ⟨fun s hs hd => ((both s).2.1 (preDnZ s hs hd)).2.2 (dZ _ hs), ?_, ?_⟩
    · intro s hs hd t ht
      exact ((both s).1 (preDnY s hs hd)).2 (dY _ hs) _ t.coe_nonneg (by exact_mod_cast ht)
    · intro hn t
      rcases cY with ⟨hu,hd⟩ | ⟨s,hs,hu⟩ | ⟨s,hs,hd⟩
      · let s := t+1
        have hpre := bandPrefix Y hyNeg U₁ D₁ pY s (by change U₁ = ⊤ at hu; rw [hu]; exact le_top)
          (by change D₁ = ⊤ at hd; rw [hd]; exact le_top)
        have hCash := (Noba2021.Bridges.reflectionFirstExitClip Y a (s:ℝ) hY
          L₁ R₁ hL₁ hR₁ h1 hU₁ hD₁ hpre).1 (t:ℝ) (by simp [s])
        have hnon : 0 ≤ R₂ (t:ℝ) :=
          (hR₂ (-1) (by norm_num)).symm.trans_le (R₂.mono (by linarith [t.coe_nonneg]))
        linarith [hCash.2,hr _ t.coe_nonneg]
      · exact ((both s).2.2 (preUpY s hs hu)) (uY _ hs) _ t.coe_nonneg
      · exact (hn hd).elim
