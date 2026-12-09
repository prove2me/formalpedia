-- Prove2me | solution 1 for Noba2021.Bridges.canonicalAlternatingEpisodeFacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:12:04.6757+00:00
-- url     : https://prove2.me/submissions/b8ba1259-7e55-4522-9b4f-0191d980f5f1

import Theorems.hex_01.hex_a2.Thm_Noba2021_Bridges_initialUpperContact
import Theorems.hex_62.hex_3a.Thm_Noba2021_Bridges_upperLegActualComplete
import Theorems.hex_4e.hex_c6.Thm_Noba2021_Bridges_lowerLegActualComplete
import Theorems.hex_98.hex_b0.Thm_Noba2021_Bridges_chronologicalEpisodeClockArithmetic
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (x a : ℝ) (ha : 0 < a) (L R : StieltjesFunction ℝ)
    (U D : ℕ → WithTop ℝ≥0) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let V (t : ℝ≥0) := Y t-L t+R t
    let X (s t : ℝ≥0) := p (s+t)-p s
    let δ (g : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup g t-g t) a ()
    let f (t : ℝ≥0) := max x (LevyExtrema.SBA.runSup (fun u => -p u) t)+p t
    PathHyp Y a →
    (∀ t<0, L t=0) → (∀ t<0, R t=0) →
    (∀ t, Y t-L t+R t ∈ Icc 0 a) →
    L.measure {t | Y t-L t+R t<a}=0 →
    R.measure {t | 0<Y t-L t+R t}=0 →
    U 0=firstAbove (fun t (_ : Unit) => f t) a () →
    (∀ n, U n=⊤ → D n=⊤) → (∀ n, D n=⊤ → U (n+1)=⊤) →
    (∀ (n : ℕ) (s : ℝ≥0), U n=(s:WithTop ℝ≥0) → D n=(s:WithTop ℝ≥0)+δ (X s)) →
    (∀ (n : ℕ) (s : ℝ≥0), D n=(s:WithTop ℝ≥0) → U (n+1)=(s:WithTop ℝ≥0)+δ (fun t => -X s t)) →
    (∀ (n : ℕ) (s : ℝ≥0), U n=(s:WithTop ℝ≥0) →
      V s=a ∧ R s=leftLim R (s:ℝ) ∧
      ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<D n → R t=R s) ∧
    (∀ (n : ℕ) (s : ℝ≥0), D n=(s:WithTop ℝ≥0) →
      V s=0 ∧ L s=leftLim L (s:ℝ) ∧
      ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<U (n+1) → L t=L s) := by
  dsimp only
  intro hY hL0 hR0 hB hL hR hU0 hInfD hInfU hD hU
  let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
  let V (t : ℝ≥0) := Y t-L t+R t
  let X (s t : ℝ≥0) := p (s+t)-p s
  let δ (g : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup g t-g t) a ()
  have hYp (t : ℝ≥0) : Y t=x+p t := by unfold Y; rw [if_neg t.coe_nonneg.not_gt,Real.toNNReal_coe]
  have hXp (s d : ℝ≥0) : Y ((s:ℝ)+d)=Y s+X s d := by
    rw [← NNReal.coe_add,hYp,hYp]
    unfold X; ring
  have hShift (s : ℝ≥0) : IsCadlag (X s) ∧ X s 0=0 :=
    Noba2021.Bridges.cadlagTimeShift p hp s
  have hUpper (s : ℝ≥0) (hCap : V s=a) :=
    Noba2021.Bridges.upperLegActualComplete Y (X s) (hShift s).1 (hShift s).2 a s
      s.coe_nonneg hY L R hB hL hR hCap (hXp s)
  have hLower (s : ℝ≥0) (hZero : V s=0) :=
    Noba2021.Bridges.lowerLegActualComplete Y (X s) (hShift s).1 (hShift s).2 a s
      s.coe_nonneg hY L R hB hL hR hZero (hXp s)
  have hD' (n : ℕ) (s : ℝ≥0) (hu : U n=(s:WithTop ℝ≥0)) :
      D n=(s:WithTop ℝ≥0)+δ (X s) := hD n s hu
  have hU' (n : ℕ) (s : ℝ≥0) (hd : D n=(s:WithTop ℝ≥0)) :
      U (n+1)=(s:WithTop ℝ≥0)+δ (fun t => -X s t) := hU n s hd
  have hActive (n : ℕ) :
      ∀ s : ℝ≥0, U n=(s:WithTop ℝ≥0) → V s=a ∧ R s=leftLim R (s:ℝ) := by
     
    induction n with
    | zero =>
      intro s hu
      exact Noba2021.Bridges.initialUpperContact p hp h0 x a ha L R
        hY hL0 hR0 hB hL hR s (hU0.symm.trans hu)
    | succ n ih =>
      intro v hv
      have hDu : D n ≠ ⊤ := fun hh => WithTop.coe_ne_top (hv.symm.trans (hInfU n hh))
      cases hd : D n with
      | top => exact (hDu hd).elim
      | coe r =>
        have hUu : U n ≠ ⊤ := fun hh => WithTop.coe_ne_top (hd.symm.trans (hInfD n hh))
        cases hu : U n with
        | top => exact (hUu hu).elim
        | coe s =>
          have ⟨d,hδ,hv1⟩ :=
            (Noba2021.Bridges.chronologicalEpisodeClockArithmetic s (δ (X s)) (D n) (hD' n s hu)).2 r hd
          have hd0 := (hUpper s (ih s hu).1).2 d hδ
          have hr0 : V r=0 := by
            rw [hv1]
            simpa only [V,NNReal.coe_add] using hd0.2.1
          have ⟨e,hε,hv2⟩ :=
            (Noba2021.Bridges.chronologicalEpisodeClockArithmetic r (δ (fun t => -X r t))
              (U (n+1)) (hU' n r hd)).2 v hv
          have H := (hLower r hr0).2 e hε
          rw [hv2]
          exact ⟨by simpa only [V,NNReal.coe_add] using H.2.1,
            by simpa only [NNReal.coe_add] using H.2.2⟩
  have hInactive (n : ℕ) (r : ℝ≥0) (hd : D n=(r:WithTop ℝ≥0)) :
      V r=0 ∧ L r=leftLim L (r:ℝ) := by
    have hu' : U n ≠ ⊤ := fun h => WithTop.coe_ne_top (hd.symm.trans (hInfD n h))
    cases hu : U n with
    | top => exact (hu' hu).elim
    | coe s =>
      obtain ⟨d,hd',hr⟩ := (Noba2021.Bridges.chronologicalEpisodeClockArithmetic
        s (δ (X s)) (D n) (hD' n s hu)).2 r hd
      have H := (hUpper s (hActive n s hu).1).2 d hd'
      rw [hr]
      exact ⟨by simpa only [V,NNReal.coe_add] using H.2.1,
        by simpa only [NNReal.coe_add] using H.2.2⟩
  refine ⟨?_,?_⟩
  · intro n s hu
    obtain ⟨hV,hR₀⟩ := hActive n s hu
    refine ⟨hV,hR₀,fun t hst ht => ?_⟩
    have H := (Noba2021.Bridges.chronologicalEpisodeClockArithmetic
      s (δ (X s)) (D n) (hD' n s hu)).1 t hst ht
    have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
    have he : ((t:ℝ)-s).toNNReal = t-s := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst'),NNReal.coe_sub hst]
    exact (hUpper s hV).1 t hst' (by rw [he]; exact H)
  · intro n s hu
    obtain ⟨hV,hL₀⟩ := hInactive n s hu
    refine ⟨hV,hL₀,fun t hst ht => ?_⟩
    have H := (Noba2021.Bridges.chronologicalEpisodeClockArithmetic
      s (δ (fun t => -X s t)) (U (n+1)) (hU' n s hu)).1 t hst ht
    have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
    have he : ((t:ℝ)-s).toNNReal = t-s := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst'),NNReal.coe_sub hst]
    exact (hLower s hV).1 t hst' (by rw [he]; exact H)
