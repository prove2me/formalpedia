-- Prove2me | solution 1 for UpperTheory.Host.exists_host_over_cyclic_two_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:58.317652+00:00
-- url     : https://prove2.me/submissions/9cb28120-9f15-4a0f-8cd2-4ba1958d9d01

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Theorems.hex_1a.hex_80.Thm_UpperTheory_Host_exists_host_of_injective
import Theorems.hex_b6.hex_fc.Thm_Formalism_HC_cyclicFrame_index
import Theorems.hex_7e.hex_72.Thm_Formalism_HC_frameCyc_h_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise
namespace UpperTheory.Host
theorem _root_.solution (R : Ranks) (hφ : R.toFrame = Formalism.HC.cyclicFrame R.e) (he : 2 ≤ R.e)
    (B N : ℕ) (TT : Finset R.A) :
    ∃ H : Host R, H.splitBound = B ∧ N < H.q ∧ N < H.d ∧ H.ccK = ⊤ ∧ H.TT = TT ∧ H.QS = 2 ^ (R.e + 2) := by
  have h : ∀ φ : Formalism.HC.Frame, ∀ e, φ = Formalism.HC.cyclicFrame e → Function.Injective φ.h ∧ φ.o = 1 := by
    rintro _ e rfl
    exact ⟨Formalism.HC.frameCyc_h_injective e 1, Formalism.HC.cyclicFrame_index e⟩
  obtain ⟨h1, h2⟩ := h _ _ hφ
  exact exists_host_of_injective R h1 (by rw [h2, one_pow]; exact Nat.one_le_two_pow) he B N TT
end UpperTheory.Host
