-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P50.site_impurity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:27:14.027161+00:00
-- url     : https://prove2.me/submissions/f0134e8e-e300-48b8-b17a-58f0a4ceceb6

import Definitions.hex_57.hex_5d.Def_QAlgorithms_Papers_Independent_Advance50_P50
import Theorems.hex_da.hex_fc.Thm_QAlgorithms_Papers_Independent_Advance50_P50_subsystem_impurity
noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P50

open MeasureTheory ProbabilityTheory

open scoped ComplexConjugate ENNReal

-- Exact accepted primitives; no paper-local redeclarations.

open QAlgorithms.Papers.Independent.Information100.P63 (Mat tensorPower)

open QAlgorithms.Papers.Independent.Gap48.P20 (Copies)

open QAlgorithms.Papers.Independent.Gap48.P38 (subsystemReduction)

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open QAlgorithms.Papers.Independent.Information100.P08 (IsPure)

-- Matrices carry the associative commutator bracket X*Y-Y*X.

attribute [local instance 100] LieRing.ofAssociativeRing

/-- PDF p.13, Eq.(34): the response is twice the one-site linear entropy. -/
theorem solution {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    (M : ExpectationModel (Qubits n) 2)
    (hobs : M.effective = (2 : ℂ) • (1 - subsystemSwap {j}))
    (rho : Mat (Qubits n)) (hpure : IsPure rho) :
    M.response rho = 2 * (1 - purity (subsystemReduction (fun _ => Bool) rho {j})) := by
  exact subsystem_impurity {j} ⟨j, Finset.mem_singleton_self j⟩ M hobs rho hpure

end QAlgorithms.Papers.Independent.Advance50.P50

alias solution := QAlgorithms.Papers.Independent.Advance50.P50.solution
