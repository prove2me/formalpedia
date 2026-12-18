-- Prove2me | solution 1 for IntersubjGPT.example_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:51:15.699616+00:00
-- url     : https://prove2.me/submissions/60c827ee-fe84-4436-9f06-2098208cb9d4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples

open IntersubjGPT

/-- A function on a subset of `ℝ³` given by an affine formula in the coordinates is affine. -/
private lemma ex3_affine_formula {S : Set (Fin 3 → ℝ)} (f : S → ℝ) (c₀ c₁ c₂ d : ℝ)
    (hf : ∀ s : S, f s = c₀ * (s : Fin 3 → ℝ) 0 + c₁ * (s : Fin 3 → ℝ) 1 +
      c₂ * (s : Fin 3 → ℝ) 2 + d) :
    IsAffineOn S f := by
  intro s t r θ _ _ hr
  have e0 := congrFun hr 0
  have e1 := congrFun hr 1
  have e2 := congrFun hr 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 e2
  rw [hf, hf, hf, e0, e1, e2]
  ring

private lemma ex3_mem (s : squareState) :
    -(s : Fin 3 → ℝ) 2 ≤ (s : Fin 3 → ℝ) 0 ∧ (s : Fin 3 → ℝ) 0 ≤ (s : Fin 3 → ℝ) 2 ∧
      -(s : Fin 3 → ℝ) 2 ≤ (s : Fin 3 → ℝ) 1 ∧ (s : Fin 3 → ℝ) 1 ≤ (s : Fin 3 → ℝ) 2 ∧
      (s : Fin 3 → ℝ) 2 = 1 := s.2

private lemma ex3_A0 (s : squareState) :
    squareA 0 s = (2 * (s : Fin 3 → ℝ) 2 + (s : Fin 3 → ℝ) 0 + (s : Fin 3 → ℝ) 1) / 4 := by
  simp [squareA, mixture, squareB, squareC]
  ring

private lemma ex3_A1 (s : squareState) :
    squareA 1 s = (2 * (s : Fin 3 → ℝ) 2 - (s : Fin 3 → ℝ) 0 - (s : Fin 3 → ℝ) 1) / 4 := by
  simp [squareA, mixture, squareB, squareC]
  ring

private lemma ex3_B0 (s : squareState) :
    squareB 0 s = (1 / 2) * ((s : Fin 3 → ℝ) 2 + (s : Fin 3 → ℝ) 0) := by
  simp [squareB]

private lemma ex3_B1 (s : squareState) :
    squareB 1 s = (1 / 2) * ((s : Fin 3 → ℝ) 2 - (s : Fin 3 → ℝ) 0) := by
  simp [squareB]

private lemma ex3_C0 (s : squareState) :
    squareC 0 s = (1 / 2) * ((s : Fin 3 → ℝ) 2 + (s : Fin 3 → ℝ) 1) := by
  simp [squareC]

private lemma ex3_C1 (s : squareState) :
    squareC 1 s = (1 / 2) * ((s : Fin 3 → ℝ) 2 - (s : Fin 3 → ℝ) 1) := by
  simp [squareC]

private lemma ex3_A_meas : squareA ∈ Meas (effects squareState) 1 (Fin 2) := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · refine ⟨ex3_affine_formula _ (1 / 4) (1 / 4) (1 / 2) 0 (fun s => by rw [ex3_A0]; ring),
        fun s => ?_, fun s => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show 0 ≤ squareA 0 s
        rw [ex3_A0]; linarith
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show squareA 0 s ≤ 1
        rw [ex3_A0]; linarith
    · refine ⟨ex3_affine_formula _ (-1 / 4) (-1 / 4) (1 / 2) 0 (fun s => by rw [ex3_A1]; ring),
        fun s => ?_, fun s => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show 0 ≤ squareA 1 s
        rw [ex3_A1]; linarith
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show squareA 1 s ≤ 1
        rw [ex3_A1]; linarith
  · funext s
    obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.add_apply, Pi.one_apply]
    rw [ex3_A0, ex3_A1, h5]
    ring

private lemma ex3_B_meas : squareB ∈ Meas (effects squareState) 1 (Fin 2) := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · refine ⟨ex3_affine_formula _ (1 / 2) 0 (1 / 2) 0 (fun s => by rw [ex3_B0]; ring),
        fun s => ?_, fun s => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show 0 ≤ squareB 0 s
        rw [ex3_B0]; linarith
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show squareB 0 s ≤ 1
        rw [ex3_B0]; linarith
    · refine ⟨ex3_affine_formula _ (-1 / 2) 0 (1 / 2) 0 (fun s => by rw [ex3_B1]; ring),
        fun s => ?_, fun s => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show 0 ≤ squareB 1 s
        rw [ex3_B1]; linarith
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show squareB 1 s ≤ 1
        rw [ex3_B1]; linarith
  · funext s
    obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.add_apply, Pi.one_apply]
    rw [ex3_B0, ex3_B1, h5]
    ring

private lemma ex3_C_meas : squareC ∈ Meas (effects squareState) 1 (Fin 2) := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · refine ⟨ex3_affine_formula _ 0 (1 / 2) (1 / 2) 0 (fun s => by rw [ex3_C0]; ring),
        fun s => ?_, fun s => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show 0 ≤ squareC 0 s
        rw [ex3_C0]; linarith
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show squareC 0 s ≤ 1
        rw [ex3_C0]; linarith
    · refine ⟨ex3_affine_formula _ 0 (-1 / 2) (1 / 2) 0 (fun s => by rw [ex3_C1]; ring),
        fun s => ?_, fun s => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show 0 ≤ squareC 1 s
        rw [ex3_C1]; linarith
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
        show squareC 1 s ≤ 1
        rw [ex3_C1]; linarith
  · funext s
    obtain ⟨h1, h2, h3, h4, h5⟩ := ex3_mem s
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.add_apply, Pi.one_apply]
    rw [ex3_C0, ex3_C1, h5]
    ring

/-- The key sharpness property: an effect lying below both `a₊` and `a₋` vanishes. -/
private lemma ex3_sharp (e : squareState → ℝ) (he : e ∈ effects squareState)
    (h0 : e ≤ squareA 0) (h1 : e ≤ squareA 1) : ∀ s, e s = 0 := by
  obtain ⟨haff, hnn, _⟩ := he
  let pmm : squareState := ⟨![-1, -1, 1], by simp [squareState]⟩
  let ppp : squareState := ⟨![1, 1, 1], by simp [squareState]⟩
  have hmm : e pmm = 0 := by
    refine le_antisymm ?_ (hnn pmm)
    have := h0 pmm
    rw [ex3_A0] at this
    have h' : (2 * (pmm : Fin 3 → ℝ) 2 + (pmm : Fin 3 → ℝ) 0 + (pmm : Fin 3 → ℝ) 1) / 4 = 0 := by
      simp [pmm]; norm_num
    linarith
  have hpp : e ppp = 0 := by
    refine le_antisymm ?_ (hnn ppp)
    have := h1 ppp
    rw [ex3_A1] at this
    have h' : (2 * (ppp : Fin 3 → ℝ) 2 - (ppp : Fin 3 → ℝ) 0 - (ppp : Fin 3 → ℝ) 1) / 4 = 0 := by
      simp [ppp]; norm_num
    linarith
  intro s
  obtain ⟨x, hx⟩ := s
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
  have hs'mem : (![x 1, x 0, x 2] : Fin 3 → ℝ) ∈ squareState := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have hmmem : (![(x 0 + x 1) / 2, (x 0 + x 1) / 2, 1] : Fin 3 → ℝ) ∈ squareState := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  let s' : squareState := ⟨![x 1, x 0, x 2], hs'mem⟩
  let m : squareState := ⟨![(x 0 + x 1) / 2, (x 0 + x 1) / 2, 1], hmmem⟩
  have hm1 : e m = ((2 + x 0 + x 1) / 4) * e ppp + (1 - (2 + x 0 + x 1) / 4) * e pmm := by
    refine haff ppp pmm m _ (by linarith) (by linarith) ?_
    funext i
    fin_cases i <;> simp [m, ppp, pmm] <;> ring
  have hm2 : e m = (1 / 2) * e ⟨x, ⟨hx1, hx2, hx3, hx4, hx5⟩⟩ + (1 - 1 / 2) * e s' := by
    refine haff _ s' m (1 / 2) (by norm_num) (by norm_num) ?_
    funext i
    fin_cases i <;> simp [m, s'] <;> linarith
  rw [hpp, hmm] at hm1
  have h3 := hnn ⟨x, ⟨hx1, hx2, hx3, hx4, hx5⟩⟩
  have h4 := hnn s'
  simp only [Pi.zero_apply] at h3 h4
  linarith

theorem solution :
    squareA ∈ Meas (effects squareState) 1 (Fin 2) ∧
      IsCompletelyIntersubjective (effects squareState) 1 squareA ∧
      squareA ∉ Set.extremePoints ℝ (Meas (effects squareState) 1 (Fin 2)) := by
  refine ⟨ex3_A_meas, ?_, ?_⟩
  · -- complete intersubjectivity
    intro Y _ _ B hB hcg C hC
    obtain ⟨π, hπ⟩ := hcg
    obtain ⟨hCmeas, hC1, hC2⟩ := hC
    have hBy : ∀ y, B y = (if π 0 = y then squareA 0 else 0) + (if π 1 = y then squareA 1 else 0) := by
      intro y
      rw [← hπ y, Finset.sum_filter, Fin.sum_univ_two]
    have hCnn : ∀ q, 0 ≤ C q := fun q => (hCmeas.1 q).2.1
    have hoff : ∀ y y', y ≠ y' → C (y, y') = 0 := by
      intro y y' hyy'
      have he : C (y, y') ∈ effects squareState := hCmeas.1 (y, y')
      have hle1 : C (y, y') ≤ B y := by
        rw [← hC1 y]
        exact Finset.single_le_sum (f := fun y'' => C (y, y'')) (fun i _ => hCnn (y, i))
          (Finset.mem_univ y')
      have hle2 : C (y, y') ≤ B y' := by
        rw [← hC2 y']
        exact Finset.single_le_sum (f := fun y'' => C (y'', y')) (fun i _ => hCnn (i, y'))
          (Finset.mem_univ y)
      rw [hBy] at hle1 hle2
      by_cases hc1 : π 0 = y ∧ π 1 = y'
      · obtain ⟨ha, hb⟩ := hc1
        have hb' : π 1 ≠ y := by rw [hb]; exact Ne.symm hyy'
        have ha' : π 0 ≠ y' := by rw [ha]; exact hyy'
        rw [if_pos ha, if_neg hb', add_zero] at hle1
        rw [if_neg ha', if_pos hb, zero_add] at hle2
        funext s
        exact ex3_sharp _ he hle1 hle2 s
      by_cases hc2 : π 0 = y' ∧ π 1 = y
      · obtain ⟨ha, hb⟩ := hc2
        have hb' : π 1 ≠ y' := by rw [hb]; exact hyy'
        have ha' : π 0 ≠ y := by rw [ha]; exact Ne.symm hyy'
        rw [if_neg ha', if_pos hb, zero_add] at hle1
        rw [if_pos ha, if_neg hb', add_zero] at hle2
        funext s
        exact ex3_sharp _ he hle2 hle1 s
      funext s
      have h1 := hle1 s
      have h2 := hle2 s
      have h0 := hCnn (y, y') s
      simp only [Pi.add_apply, ite_apply, Pi.zero_apply] at h1 h2 h0
      show C (y, y') s = 0
      refine le_antisymm ?_ h0
      by_cases p0y : π 0 = y
      · have p0y' : π 0 ≠ y' := by rw [p0y]; exact hyy'
        by_cases p1y' : π 1 = y'
        · exact absurd ⟨p0y, p1y'⟩ hc1
        · rw [if_neg p0y', if_neg p1y'] at h2
          linarith
      · by_cases p1y : π 1 = y
        · have p1y' : π 1 ≠ y' := by rw [p1y]; exact hyy'
          by_cases p0y' : π 0 = y'
          · exact absurd ⟨p0y', p1y⟩ hc2
          · rw [if_neg p0y', if_neg p1y'] at h2
            linarith
        · rw [if_neg p0y, if_neg p1y] at h1
          linarith
    have hdiag : ∑ y, C (y, y) = ∑ y, B y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hC1 y, Finset.sum_eq_single y (fun y' _ hy' => hoff y y' (Ne.symm hy'))
        (fun h => absurd (Finset.mem_univ y) h)]
    rw [hdiag, hB.2, one_smul]
  · -- not an extreme point: `A = ½ B + ½ C` with `B ≠ A`
    intro hext
    have hseg : squareA ∈ openSegment ℝ squareB squareC := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext x s
      obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ex3_A0, ex3_B0, ex3_C0]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ex3_A1, ex3_B1, ex3_C1]; ring
    have hBA := hext.2 ex3_B_meas ex3_C_meas hseg
    let q : squareState := ⟨![1, -1, 1], by simp [squareState]⟩
    have h := congrFun (congrFun hBA 0) q
    rw [ex3_B0, ex3_A0] at h
    simp [q] at h
    norm_num at h
