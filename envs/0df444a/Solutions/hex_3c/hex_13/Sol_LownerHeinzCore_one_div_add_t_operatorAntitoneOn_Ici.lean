-- Prove2me | solution 1 for LownerHeinzCore.one_div_add_t_operatorAntitoneOn_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:12.142576+00:00
-- url     : https://prove2.me/submissions/d29005d4-28dd-42e1-8bc9-ccec0ce019ed

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le
attribute [local gcongr] LownerHeinzCore.cfcR_one_div_le_cfcR_one_div_of_le
section
namespace LownerHeinzCore
universe u
open CFC
section Spectrum
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- Functional calculus of the shift `x ↦ x + t` is the algebraic shift by `t`. -/
private lemma cfcR_shift_eq {t : ℝ} {X : 𝓐} (hX : IsSelfAdjoint X) :
    cfcR (fun x : ℝ ↦ x + t) X = X + algebraMap ℝ 𝓐 t := by
  dsimp [cfcR]
  simpa [cfc_id' (R := ℝ) (a := X) (ha := hX)] using
    (cfc_add_const (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (r := t)
      (f := fun x : ℝ ↦ x) (a := X) (ha := hX))
end Spectrum
end LownerHeinzCore
end

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution :
  ∀ t : ℝ, 0 < t →
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by
  intro t ht
  dsimp [OperatorAntitoneOn]
  intro A B hA_sa hB_sa BA As Bs
  let f : ℝ → ℝ := fun x => x + t
  have hne {X : 𝓐} (Xs : spectrum ℝ X ⊆ Set.Ici (0 : ℝ)) :
      ∀ x ∈ spectrum ℝ X, f x ≠ 0 := by
    intro x hx
    exact ne_of_gt (add_pos_of_nonneg_of_pos (by simpa [Set.Ici] using Xs hx) ht)
  let uA : (𝓐)ˣ :=
    cfcUnits (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) f A (hne As) (ha := hA_sa)
  let uB : (𝓐)ˣ :=
    cfcUnits (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) f B (hne Bs) (ha := hB_sa)
  have huA_val : (uA : 𝓐) = A + algebraMap ℝ (𝓐) t := by
    simp [uA, cfcUnits, f]
    simpa using cfcR_shift_eq (t := t) hA_sa
  have huB_val : (uB : 𝓐) = B + algebraMap ℝ (𝓐) t := by
    simp [uB, cfcUnits, f]
    simpa using cfcR_shift_eq (t := t) hB_sa
  have huB_nonneg : 0 ≤ (uB : 𝓐) := by
    simp only [uB, cfcUnits, f]
    refine cfc_nonneg (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (a := B) ?_
    intro x hx
    exact le_of_lt (add_pos_of_nonneg_of_pos (by simpa [Set.Ici] using Bs hx) ht)
  have hub_le_hua : (uB : 𝓐) ≤ (uA : 𝓐) := by
    simpa [huA_val, huB_val, add_assoc, add_left_comm, add_comm] using
      add_le_add_right BA (algebraMap ℝ (𝓐) t)
  simpa [uA, uB, cfcUnits, cfcR, f, one_div] using
    (CStarAlgebra.inv_le_inv (A := 𝓐) (a := uB) (b := uA) huB_nonneg hub_le_hua)
end LownerHeinzCore
