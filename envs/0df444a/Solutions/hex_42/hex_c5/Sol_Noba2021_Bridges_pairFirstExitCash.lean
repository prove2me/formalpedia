-- Prove2me | solution 1 for Noba2021.Bridges.pairFirstExitCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:00:50.465509+00:00
-- url     : https://prove2.me/submissions/8e208cab-91a1-4c97-831e-cdbe54f98b44

import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Theorems.hex_f0.hex_83.Thm_Noba2021_Bridges_equalReserveRestart
import Mathlib
open MeasureTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (a e s : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hY : PathHyp Y a) (hZ : PathHyp Z a)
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
    ((∀ t < s, Y t ∈ Icc 0 a) →
      (a ≤ Y s → L₂ s-L₁ s = e) ∧
      (Y s ≤ 0 → ∀ t, 0 ≤ t → t < s → R₁ t-R₂ t = 0)) ∧
    ((∀ t < s, Z t ∈ Icc 0 a) →
      (Z s ≤ 0 → ∀ t ≥ 0, L₂ t-L₁ t = 0) ∧
      (a ≤ Z s → ∀ t, 0 ≤ t → t < s → L₂ t-L₁ t = 0) ∧
      (Z s ≤ 0 → R₁ s-R₂ s = e)) ∧
    ((∀ t < s, Y t ∈ Icc 0 a) →
      (a ≤ Y s → ∀ t ≥ 0, R₁ t-R₂ t = 0)) := by
  let U (t : ℝ) := Y t-L₁ t+R₁ t
  let V (t : ℝ) := Z t-L₂ t+R₂ t
  have Δ (t : ℝ) (ht : 0 ≤ t) :
      V t-U t = e-(L₂ t-L₁ t)-(R₁ t-R₂ t) := by
    dsimp [U,V]
    rw [hshift t ht]
    ring
  have restart (he : U s = V s) (t : ℝ) (ht : s ≤ t) :
      L₁ t-L₁ s = L₂ t-L₂ s ∧ R₁ t-R₁ s = R₂ t-R₂ s :=
    Noba2021.Bridges.equalReserveRestart Y Z a e s ha hs hY.rc hY.ll hshift
      L₁ R₁ L₂ R₂ h1 h2 hU₁ hU₂ hD₁ hD₂ he t ht
  have lo (h : ∀ t < s, Y t ∈ Icc 0 a) :=
    Noba2021.Bridges.reflectionFirstExitClip Y a s hY L₁ R₁ hL₁ hR₁ h1 hU₁ hD₁ h
  have hi (h : ∀ t < s, Z t ∈ Icc 0 a) :=
    Noba2021.Bridges.reflectionFirstExitClip Z a s hZ L₂ R₂ hL₂ hR₂ h2 hU₂ hD₂ h
  have loA (h : ∀ t < s, Y t ∈ Icc 0 a) (hy : a ≤ Y s) : U s = a ∧ V s = a := by
    have hu : U s = a := (lo h).2.2.2.trans
      (min_eq_left (hy.trans (le_max_right _ _)))
    exact ⟨hu,le_antisymm (h2 s).2 (hu ▸ ho s hs)⟩
  have hi0 (h : ∀ t < s, Z t ∈ Icc 0 a) (hz : Z s ≤ 0) : U s = 0 ∧ V s = 0 := by
    have hv : V s = 0 := (hi h).2.2.2.trans
      (by rw [max_eq_left hz,min_eq_right ha.le])
    exact ⟨le_antisymm (hv ▸ ho s hs) (h1 s).1,hv⟩
  have zeroR₁ (h : ∀ t < s, Y t ∈ Icc 0 a) (hy : a ≤ Y s) : R₁ s = 0 :=
    (lo h).2.2.1.trans (max_eq_left (by linarith))
  have zeroL₂ (h : ∀ t < s, Z t ∈ Icc 0 a) (hz : Z s ≤ 0) : L₂ s = 0 :=
    (hi h).2.1.trans (max_eq_left (by linarith))
  have nL₁ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L₁ t :=
    (hL₁ (-1) (by norm_num)).symm.trans_le (L₁.mono (by linarith))
  have nR₂ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ R₂ t :=
    (hR₂ (-1) (by norm_num)).symm.trans_le (R₂.mono (by linarith))
  refine ⟨?_,?_,?_⟩
  · intro h
    constructor
    · intro hy
      have hh := loA h hy
      have hbal := Δ s hs
      rw [hh.1,hh.2,sub_self] at hbal
      have hR := zeroR₁ h hy
      linarith [hr s hs,nR₂ s hs]
    · intro _ t ht ht'
      linarith [(lo h).1 t ht' |>.2,hr t ht,nR₂ t ht]
  · intro h
    have hpre (t : ℝ) (ht : 0 ≤ t) (ht' : t < s) : L₂ t-L₁ t = 0 := by
      linarith [(hi h).1 t ht' |>.1,hl t ht,nL₁ t ht]
    refine ⟨?_,fun _ => hpre,?_⟩
    · intro hz t ht
      rcases lt_or_ge t s with hlt | hge
      · exact hpre t ht hlt
      · have hh := hi0 h hz
        have hst := restart (hh.1.trans hh.2.symm) t hge
        linarith [hst.1,zeroL₂ h hz,hl s hs,nL₁ s hs]
    · intro hz
      have hh := hi0 h hz
      have hbal := Δ s hs
      rw [hh.1,hh.2,sub_self] at hbal
      linarith [zeroL₂ h hz,hl s hs,nL₁ s hs]
  · intro h hy t ht
    rcases lt_or_ge t s with hlt | hge
    · linarith [(lo h).1 t hlt |>.2,hr t ht,nR₂ t ht]
    · have hh := loA h hy
      have hst := restart (hh.1.trans hh.2.symm) t hge
      linarith [hst.2,zeroR₁ h hy,hr s hs,nR₂ s hs]
