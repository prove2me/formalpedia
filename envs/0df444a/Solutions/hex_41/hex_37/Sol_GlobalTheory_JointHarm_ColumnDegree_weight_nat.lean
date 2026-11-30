-- Prove2me | solution 1 for GlobalTheory.JointHarm.ColumnDegree.weight_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:30.781202+00:00
-- url     : https://prove2.me/submissions/19a0d4da-623b-4308-8f89-bcd8dd471551

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimirStatement
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Theorems.hex_e3.hex_5f.Thm_GlobalTheory_JointHarm_rowOp_eq_smul_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ColumnDegree
namespace GlobalTheory.JointHarm.ColumnDegree
theorem _root_.solution {σ : Type} {k n : ℕ} (z : Fin k × Fin n → σ) (v : MvPolynomial σ ℂ)
    (hv : v ≠ 0) (a : Fin k → ℤ) (ha : ∀ i, rowOp ℂ z i i v = (a i : ℂ) • v) :
    ∃ a' : Fin k → ℕ, ∀ i, (a' i : ℤ) = a i := by
  classical
  have hne : v.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hv
  obtain ⟨m, hm⟩ := hne
  refine ⟨fun i => ∑ t, m (z (i, t)), fun i => ?_⟩
  have h := (rowOp_eq_smul_iff z i v (a i : ℂ)).1 (ha i) m hm
  exact_mod_cast h
end GlobalTheory.JointHarm.ColumnDegree
