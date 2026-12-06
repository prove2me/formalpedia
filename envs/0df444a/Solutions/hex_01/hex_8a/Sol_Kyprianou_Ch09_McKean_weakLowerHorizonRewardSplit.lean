-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.weakLowerHorizonRewardSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:21:36.383919+00:00
-- url     : https://prove2.me/submissions/d22c6346-f05e-4f44-8a64-f621e0f05939

import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Theorems.hex_5f.hex_53.Thm_Kyprianou_Ch09_McKean_splitRunningInfimumAtPotentialStop
import Theorems.hex_f5.hex_c6.Thm_Kyprianou_Ch09_McKean_residualPathGeometry
import Mathlib.Tactic.Linarith

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- At the first weak lower contact, the path infimum through a surviving
extended horizon is the contact value plus the future-path infimum.
The statement uses an arbitrary exact measurable representative of the
finite or infinite future-path infimum. -/
theorem solution {A : Type*} [Zero A]
    (J : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hJ : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
      ∀ R : WithTop ℝ≥0, BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) →
      J (f,R) = sInf (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}))
    (f : ℝ≥0 → ℝ) (b : ℝ)
    (R : WithTop ℝ≥0) (g : ℝ → A)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hF : ∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t})
    (hB : BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R})) :
    let τ := sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, f t ≤ b ∧ u = (t : WithTop ℝ≥0)}
    let t := τ.untopD (0 : ℝ≥0)
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ R})
    (I ≤ b ↔ τ < R) →
    (if I ≤ b then g I else 0) = if τ < R then
      g (f t + J ((fun u => f (t+u)-f t),R-(t : WithTop ℝ≥0))) else 0 := by
  intro τ t I hEv
  by_cases h : τ < R
  · have hn : τ ≠ ⊤ := h.ne_top
    have ht : τ = (t : WithTop ℝ≥0) := by
      dsimp only [t]
      lift τ to ℝ≥0 using hn with s
      rw [WithTop.untopD_coe]
    have hs : (t : WithTop ℝ≥0) ≤ R := ht ▸ h.le
    have hτ' : sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, -b ≤ -f t ∧ u = (t : WithTop ℝ≥0)}
        = (t : WithTop ℝ≥0) := by
      rw [← ht]
      congr 1
      ext u
      simp only [mem_ofPred_eq, neg_le_neg_iff]
    have hc : f t ≤ b := neg_le_neg_iff.mp
      (Kyprianou.Ch09.AppellLane.finiteWeakContact (fun u => -f u) (-b) t (hR t).neg hτ')
    have hPre (s : ℝ≥0) (hPre : s < t) : f t ≤ f s := by
      suffices b < f s by exact hc.trans this.le
      by_contra! hs'
      have hh : τ ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s,hs',rfl⟩
      rw [ht, WithTop.coe_le_coe] at hh
      exact hPre.not_ge hh
    obtain ⟨h0,hRight,hComp,hBd⟩ := Kyprianou.Ch09.McKean.residualPathGeometry f t R hs hR hF hB
    have hEq := (Kyprianou.Ch09.McKean.splitRunningInfimumAtPotentialStop f t R hs hB).2.1 hPre
    rw [if_pos (hEv.mpr h), if_pos h, hJ _ h0 hRight hComp _ hBd]
    exact congrArg g hEq
  · rw [if_neg h, if_neg (fun h' => h (hEv.mp h'))]
