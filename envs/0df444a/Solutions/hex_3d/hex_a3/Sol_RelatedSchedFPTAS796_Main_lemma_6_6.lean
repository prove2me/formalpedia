-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:05:28.655267+00:00
-- url     : https://prove2.me/submissions/428f7b1a-1eca-4cde-9c71-e1b252e6e1bb

import Definitions.hex_11.hex_28.Def_RelatedSchedFPTAS796_Main_Lattice

set_option autoImplicit false

open RelatedSchedFPTAS796.Main

theorem solution {d : ℕ} (A : Set (Fin d → ℝ)) (hA : A.Finite)
    (hli : ∃ v : Fin d → Fin d → ℝ, LinearIndependent ℝ v ∧ ∀ i, v i ∈ A) :
    ∃ b : Fin d → Fin d → ℝ, IsBarycentricSpanner A b := by
  classical
  obtain ⟨v, hv, hvA⟩ := hli
  let candidates := Fintype.piFinset (fun _ : Fin d => hA.toFinset)
  have mem_candidates (f : Fin d → Fin d → ℝ) : f ∈ candidates ↔ ∀ i, f i ∈ A := by
    simp [candidates, Fintype.mem_piFinset, hA.mem_toFinset]
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image candidates
    (fun f => |(Matrix.of f).det|) ⟨v, (mem_candidates v).2 hvA⟩
  have hdetv : (Matrix.of v).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.of v).isUnit_iff_isUnit_det.mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hv))
  have hdet : 0 < |(Matrix.of b).det| :=
    (abs_pos.mpr hdetv).trans_le (hbmax v ((mem_candidates v).2 hvA))
  have hb' : LinearIndependent ℝ b := Matrix.linearIndependent_rows_of_det_ne_zero (abs_pos.mp hdet)
  let basis := basisOfLinearIndependentOfCardEqFinrank' b hb'
    (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hbasis : (basis : Fin d → Fin d → ℝ) = b :=
    coe_basisOfLinearIndependentOfCardEqFinrank' b _ _
  refine ⟨b, hb', (mem_candidates b).1 hb, ?_⟩
  intro a ha
  let x : Fin d → ℝ := basis.repr a
  have hrep : a = ∑ i, x i • b i := by
    simpa only [← hbasis] using (basis.sum_repr a).symm
  refine ⟨x, ?_, hrep⟩
  intro i
  let replaced := (Matrix.of b).updateRow i a
  have hreplace : (fun j => replaced j) ∈ candidates := by
    apply (mem_candidates _).2
    intro j
    by_cases h : j = i
    · subst j
      simpa [replaced] using ha
    · rw [show replaced j = b j from Matrix.updateRow_ne h]
      exact (mem_candidates b).1 hb j
  have hreplaceDet : replaced.det = x i * (Matrix.of b).det := by
    have hrep' : a = ∑ j, x j • (Matrix.of b) j := hrep
    change ((Matrix.of b).updateRow i a).det = _
    rw [hrep']
    exact Matrix.det_updateRow_sum (Matrix.of b) i x
  have hle : |replaced.det| ≤ |(Matrix.of b).det| := hbmax _ hreplace
  rw [hreplaceDet, abs_mul] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) hdet
