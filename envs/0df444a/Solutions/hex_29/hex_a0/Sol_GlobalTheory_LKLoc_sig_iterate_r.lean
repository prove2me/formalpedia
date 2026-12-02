-- Prove2me | solution 1 for GlobalTheory.LKLoc.sig_iterate_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:02.012668+00:00
-- url     : https://prove2.me/submissions/19fc8f5c-407e-4290-8946-a2ae37f3a4b5

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_a9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtFrobeniusIterateDegreeEqSelfStatement
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Theorems.hex_a4.hex_c2.Thm_GlobalTheory_LKLoc_sig_iterate_apply
import Theorems.hex_fd.hex_89.Thm_GlobalTheory_T_unramifiedExtFrobenius_iterate_degree_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
open GlobalTheory GlobalTheory.LKLoc
namespace GlobalTheory.LKLoc
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)),
    FiniteDimensional ℚ_[p] K → ∀ (n r : ℕ), 0 < r → ∀ g : GL (Fin n) (Kn p K r),
    (⇑(sig p K n r))^[r] g = g := by
  intro p _ K hK n r hr g
  ext i j
  rw [sig_iterate_apply]
  rw [GlobalTheory.T.unramifiedExtFrobenius_iterate_degree_eq_self p K hK r hr]
end GlobalTheory.LKLoc
