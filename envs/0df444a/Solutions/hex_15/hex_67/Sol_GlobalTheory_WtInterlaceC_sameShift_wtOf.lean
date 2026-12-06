-- Prove2me | solution 1 for GlobalTheory.WtInterlaceC.sameShift_wtOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:14.089482+00:00
-- url     : https://prove2.me/submissions/a5e0c67c-7b51-499c-9406-ba5df65dc14a

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_SignedHC_highestWeight_int
import Theorems.hex_6f.hex_0f.Thm_GlobalTheory_WtInterlaceC_descEnum_last
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
end GlobalTheory.FunObj
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
theorem solution {N n : ℕ} (hN : N = n + 1) (hn : 0 < n) {A B : Finset ℚ} (hA : A.card = N) (hB : B.card = n)
    (hAc : InCoset (((N : ℚ) - 1) / 2) A) (hBc : InCoset (((n : ℚ) - 1) / 2) B) {x : ℚ} (hxA : x ∈ A)
    (hAm : ∀ y ∈ A, x ≤ y) (hxB : x + 1 / 2 ∈ B) (hBm : ∀ y ∈ B, x + 1 / 2 ≤ y) :
    Formalism.L2.Col.Br.SameShift (wtOf N A) (wtOf n B) := by
  subst hN
  unfold Formalism.L2.Col.Br.SameShift DomWeight.detShift
  rw [dif_pos hn, dif_pos (Nat.succ_pos n)]
  have e1 := wtOf_cast hB hBc ⟨n - 1, by omega⟩
  have e2 := wtOf_cast hA hAc ⟨n + 1 - 1, by omega⟩
  simp only [highestWeight] at e1 e2
  rw [descEnum_last hB hn hxB hBm] at e1
  rw [descEnum_last hA (Nat.succ_pos n) hxA hAm] at e2
  have : (((wtOf n B).w ⟨n - 1, by omega⟩ : ℤ) : ℚ) = (((wtOf (n + 1) A).w ⟨n + 1 - 1, by omega⟩ : ℤ) : ℚ) := by
    rw [e1, e2]
    rw [Nat.cast_sub hn]
    push_cast
    ring
  exact_mod_cast this
