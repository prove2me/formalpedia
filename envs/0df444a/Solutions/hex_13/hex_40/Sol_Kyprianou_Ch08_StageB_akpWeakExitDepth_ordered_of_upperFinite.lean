-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.akpWeakExitDepth_ordered_of_upperFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:14:08.473302+00:00
-- url     : https://prove2.me/submissions/17994ced-43f3-48fe-8cf6-bff9824d1200

import Definitions.hex_e7.hex_2c.Def_Avram2004_Exit_reflected
import Mathlib.Topology.Order.Monotone

open Set
open scoped NNReal

/-- If the AKP drawdown exits a larger barrier in finite time, then both finite
weak exits attain their barriers and their sampled drawdown depths are ordered.
In particular a common upper-barrier overshoot can dominate negative-price tilts. -/
theorem solution
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x b B : ℝ)
    (hbB : b ≤ B) (q θ : ℝ) (hq : 0 ≤ q) (hθ : θ ≤ 0) (T : ℝ≥0)
    (hT : Avram2004.Exit.tau x 0 X B ω = (T : WithTop ℝ≥0)) :
    let Y := fun t : ℝ≥0 => Avram2004.Exit.refl x 0 X t ω
    (∀ t, 0 ≤ Y t) →
    (∀ t, ContinuousWithinAt Y (Ici t) t) →
    ∃ t : ℝ≥0, Avram2004.Exit.tau x 0 X b ω = (t : WithTop ℝ≥0) ∧
      t ≤ T ∧ b ≤ Y t ∧ B ≤ Y T ∧ Y t ≤ Y T ∧
      Avram2004.Exit.exitFunctional x 0 X b q θ ω ≤
        Avram2004.Exit.exitFunctional x 0 X B 0 θ ω := by
  intro Y hnonneg hrc
  have hinf (c : ℝ) : Avram2004.Exit.tau x 0 X c ω =
      ⨅ t ∈ {t : ℝ≥0 | c ≤ Y t}, (t : WithTop ℝ≥0) := by
    change (⨅ t ∈ {t : ℝ≥0 | Y t ∉ Ico 0 c}, (t : WithTop ℝ≥0)) = _
    simp only [mem_ofPred_eq, mem_Ico, hnonneg, true_and, not_lt]
  have hhit {c : ℝ} {t : ℝ≥0}
      (ht : Avram2004.Exit.tau x 0 X c ω = (t : WithTop ℝ≥0)) : c ≤ Y t := by
    let E : Set ℝ≥0 := {r | c ≤ Y r}
    have he : Avram2004.Exit.tau x 0 X c ω = ⨅ r ∈ E, (r : WithTop ℝ≥0) := hinf c
    have hne : E.Nonempty := by
      have hw : (⨅ r ∈ E, (r : WithTop ℝ≥0)) < ⊤ := by
        rw [← he, ht]
        exact WithTop.coe_lt_top t
      obtain ⟨r, hr⟩ := iInf_lt_iff.mp hw
      obtain ⟨hrE, _⟩ := iInf_lt_iff.mp hr
      exact ⟨r, hrE⟩
    have hbdd : BddBelow E := ⟨0, fun r _ => zero_le⟩
    have hInf : sInf E = t := WithTop.coe_injective <| calc
      (↑(sInf E) : WithTop ℝ≥0) = ⨅ r ∈ E, (r : WithTop ℝ≥0) := WithTop.coe_sInf hne hbdd
      _ = Avram2004.Exit.tau x 0 X c ω := he.symm
      _ = ↑t := ht
    have hsub : E ⊆ Ici t := by
      intro r hr
      rw [mem_Ici, ← hInf]
      exact csInf_le hbdd hr
    have hcl : t ∈ closure E := hInf ▸ csInf_mem_closure hne hbdd
    have hval : Y t ∈ closure (Ici c) :=
      ((hrc t).mono hsub).mem_closure hcl (fun _ hr => hr)
    simpa [isClosed_Ici.closure_eq] using hval
  have hmono : Avram2004.Exit.tau x 0 X b ω ≤ Avram2004.Exit.tau x 0 X B ω := by
    rw [hinf b, hinf B]
    refine le_iInf fun r => le_iInf fun hr => ?_
    exact iInf_le_of_le r (iInf_le _ (hbB.trans hr))
  have hfin : Avram2004.Exit.tau x 0 X b ω ≠ ⊤ := by
    intro htop
    rw [htop, hT] at hmono
    exact (WithTop.coe_lt_top T).not_ge hmono
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hle : t ≤ T := by
    apply WithTop.coe_le_coe.mp
    simpa only [← ht, hT] using hmono
  have hB := hhit hT
  have hdepth : Y t ≤ Y T := by
    rcases hle.eq_or_lt with e | hlt
    · simp [e]
    · have hbt : Y t < B := by
        by_contra! hge
        have ht' : Avram2004.Exit.tau x 0 X B ω ≤ (t : WithTop ℝ≥0) := by
          rw [hinf B]
          exact iInf_le_of_le t (iInf_le _ hge)
        rw [hT] at ht'
        exact hlt.not_ge (WithTop.coe_le_coe.mp ht')
      exact hbt.le.trans hB
  refine ⟨t, ht.symm, hle, hhit ht.symm, hB, hdepth, ?_⟩
  unfold Avram2004.Exit.exitFunctional
  rw [← ht, hT]
  change Real.exp (-q * (t : ℝ) - θ * Y t) ≤ Real.exp (-0 * (T : ℝ) - θ * Y T)
  apply Real.exp_le_exp.mpr
  have hdisc : 0 ≤ q * (t : ℝ) := mul_nonneg hq t.property
  have htilt : (-θ) * Y t ≤ (-θ) * Y T := mul_le_mul_of_nonneg_left hdepth (neg_nonneg.mpr hθ)
  linarith
