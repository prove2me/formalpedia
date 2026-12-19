-- Prove2me | solution 1 for AutobidInapprox.sbe_msafe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:00:12.197616+00:00
-- url     : https://prove2.me/submissions/d7ce1590-bfa3-465e-bd22-edf9bf6929de

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_2b.hex_17.Thm_AutobidInapprox_pacing_dominated_iff

noncomputable section
open Classical
open AutobidInapprox

namespace SBEM

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hv (ε : ℝ) (hε : 0 < ε) : ∀ i j, 0 ≤ (PI ε).val i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith

theorem pd0_iff (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (mi : ℝ) (hmi : 1 ≤ mi) :
    (PI ε).PacingDominated 0 mi ↔ mi < 1 / ε := by
  rw [pacing_dominated_iff (PI ε) 0 mi hmi (hv ε hε)]
  have hM : (PI ε).M = 2 / ε := rfl
  have h1e : 1 / ε < 2 / ε := div_lt_div_of_pos_right (by norm_num) hε
  constructor
  · rintro ⟨m', hlt, hle, H⟩
    by_contra hge
    push_neg at hge
    have hcond : ∀ i', i' ≠ (0 : Fin 2) → (PI ε).val i' 1 ≤ m' * (PI ε).val 0 1 := by
      intro i' hi'
      fin_cases i'
      · exact absurd rfl hi'
      · simp [PI]
        have : 1 / ε ≤ m' := hge.trans hlt.le
        rw [div_le_iff₀ hε] at this; linarith
    have := H 1 hcond 1 (by decide)
    simp [PI] at this
    have h2 : 2 / ε ≤ ε := this.le
    rw [div_le_iff₀ hε] at h2
    nlinarith
  · intro hlt
    refine ⟨(mi + 1 / ε) / 2, by linarith, by rw [hM]; linarith, fun j hj i' hi' => ?_⟩
    fin_cases i'
    · exact absurd rfl hi'
    fin_cases j
    · simp [PI]
    · exfalso
      have := hj 1 (by decide)
      simp [PI] at this
      have h2 : (mi + 1 / ε) / 2 < 1 / ε := by linarith
      rw [lt_div_iff₀ hε] at h2
      rw [← one_div] at this
      linarith

theorem sup0 (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    sSup {mi | 1 ≤ mi ∧ (PI ε).PacingDominated 0 mi} = 1 / ε := by
  have hset : {mi | 1 ≤ mi ∧ (PI ε).PacingDominated 0 mi} = Set.Ico 1 (1 / ε) := by
    ext mi
    simp only [Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (pd0_iff ε hε hε1 mi h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (pd0_iff ε hε hε1 mi h1).2 h2⟩
  have h1 : 1 < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
  rw [hset, csSup_Ico h1]

theorem msafe1 (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) : (PI ε).msafe μ 1 = 0 := by
  unfold Instance.msafe
  have hempty : {mi | 1 ≤ mi ∧ (PI ε).PacingDominated 1 mi} = ∅ := by
    ext mi
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 hpd
    rw [pacing_dominated_iff (PI ε) 1 mi h1 (hv ε hε)] at hpd
    obtain ⟨m', hlt, hle, H⟩ := hpd
    have hcond : ∀ i', i' ≠ (1 : Fin 2) → (PI ε).val i' 1 ≤ m' * (PI ε).val 1 1 := by
      intro i' hi'
      fin_cases i'
      · simp [PI]; linarith
      · exact absurd rfl hi'
    have := H 1 hcond 0 (by decide)
    simp [PI] at this
    rw [div_mul_cancel₀ _ hε.ne'] at this
    linarith
  rw [hempty, Real.sSup_empty, mul_zero]

end SBEM

open SBEM

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.msafe μ 0 = (1 - μ) / ε ∧ I.msafe μ 1 = 0 ∧
      (μ < 1 - ε → ∀ (T : ℕ) (α β : ℝ) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
        I.IsResponsive T α β μ m x → ∀ t ∈ Finset.Icc 1 T, m t 0 ≠ 1) := by
  intro I
  have h0 : (PI ε).msafe μ 0 = (1 - μ) / ε := by
    unfold Instance.msafe; rw [sup0 ε hε hε1]; ring
  refine ⟨h0, msafe1 ε hε hε1 μ, fun hμ T α β m x hR t ht heq => ?_⟩
  have := hR.2.1 0 t ht
  change (PI ε).msafe μ 0 ≤ m t 0 at this
  rw [h0, heq, div_le_iff₀ hε] at this
  linarith
