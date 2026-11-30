-- Prove2me | solution 1 for ExactDFT.linear_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T17:17:12.026469+00:00
-- url     : https://prove2.me/submissions/3399ca53-312f-46e0-9eb7-24093fb91ed4

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

section -- DFTLinearLower


namespace ExactDFT

/-- Dense, projectively distinct outputs of the DFT must come from
distinct charged gates when n is at least two. -/
theorem card_le_of_dftMatrix (n : ℕ) (hn : 2 ≤ n) (s : ℕ)
    (p : Circuit ℂ (Fin n) (Fin n) s) (hp : p.matrix = dftMatrix n) :
    n ≤ s := by
  classical
  let zeroCol : Fin n := ⟨0, by omega⟩
  let oneCol : Fin n := ⟨1, by omega⟩
  have hζ : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have hNonzero (j i : Fin n) : p.matrix j i ≠ 0 := by
    rw [hp]
    exact pow_ne_zero _ (hζ.ne_zero (by omega))
  have matrix_apply (j i : Fin n) : p.matrix j i = p.eval (Pi.single i 1) j := by
    simp only [Circuit.matrix]
    exact congrArg (fun x => p.eval x j) (by
      funext k
      by_cases h : k = i <;> simp [h])
  have differsFrom (i : Fin n) : ∃ k : Fin n, k ≠ i := by
    by_cases hi : i = zeroCol
    · refine ⟨oneCol, ?_⟩
      rw [hi]
      intro he
      exact Nat.one_ne_zero (congrArg Fin.val he)
    · exact ⟨zeroCol,Ne.symm hi⟩
  have hgate (j : Fin n) : ∃ c r, p.output j = .scaled c (.inr r) := by
    cases h : p.output j with
    | zero =>
      exfalso
      apply hNonzero j zeroCol
      simp [matrix_apply, Circuit.eval, h, Readout.eval]
    | scaled c w =>
      cases w with
      | inr r => exact ⟨c,r,rfl⟩
      | inl i =>
        obtain ⟨k, hk⟩ := differsFrom i
        exfalso
        apply hNonzero j k
        simp [matrix_apply, Circuit.eval, h, Readout.eval, Pi.single_apply, hk.symm]
  choose coeff wire hwire using hgate
  have hrow (j i : Fin n) :
      coeff j * p.program.value (Pi.single i 1) (wire j) =
        root n ^ (j.val * i.val) := by
    calc
      _ = p.matrix j i := by simp [matrix_apply, Circuit.eval, hwire j, Readout.eval]
      _ = _ := by rw [hp]; rfl
  have hinj : Function.Injective wire := by
    intro a b hab
    have ha := hrow a zeroCol
    have hb := hrow b zeroCol
    simp only [zeroCol, mul_zero, pow_zero] at ha hb
    rw [← hab] at hb
    have hv : p.program.value (Pi.single zeroCol 1) (wire a) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha
      exact zero_ne_one ha
    have hc := mul_right_cancel₀ hv (ha.trans hb.symm)
    have ha' := hrow a oneCol
    have hb' := hrow b oneCol
    rw [hc, hab] at ha'
    have hpows : root n ^ a.val = root n ^ b.val := by
      simpa only [oneCol, mul_one] using ha'.symm.trans hb'
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hpows)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective wire hinj

#print axioms card_le_of_dftMatrix

end ExactDFT

end

namespace ExactDFT

theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) (s : ℕ)
    (p : Circuit ℂ (Fin n) (Fin n) s) (hp : p.matrix = dftMatrix n) :
    n ≤ s := card_le_of_dftMatrix n hn s p hp

end ExactDFT
