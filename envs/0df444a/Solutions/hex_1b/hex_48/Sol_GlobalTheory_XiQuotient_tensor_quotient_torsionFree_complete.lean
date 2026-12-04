-- Prove2me | solution 1 for GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:53.696122+00:00
-- url     : https://prove2.me/submissions/8c549d94-ac20-4814-8ebf-50cded5435d8

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Theorems.hex_ef.hex_41.Thm_GlobalTheory_XiQuotient_isAdicComplete_of_equiv_pi
import Theorems.hex_52.hex_09.Thm_GlobalTheory_XiQuotient_noZeroSMulDivisors_of_prime
import Theorems.hex_a1.hex_dd.Thm_GlobalTheory_XiQuotient_quotient_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
namespace GlobalTheory.XiQuotient
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l)
    (AI : LocAinf l P) (a b : ℤ), a ≤ b → ∀ (T : Type) [AddCommGroup T] [Module ℤ_[l] T]
    [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T],
    NoZeroSMulDivisors ℤ_[l] (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) ∧
      IsAdicComplete (Ideal.span {(l : ℤ_[l])})
        (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) := by
  intro l _ P AI a b hab T _ _ _ _
  classical
  obtain ⟨h1, h2⟩ := quotient_complete AI a b hab
  let β := Module.Free.chooseBasis ℤ_[l] T
  let e : TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b) ≃ₗ[ℤ_[l]]
      (Module.Free.ChooseBasisIndex ℤ_[l] T → Qab (AinfSub l) (xiU AI) a b) :=
    (TensorProduct.comm ℤ_[l] _ _).trans
      ((TensorProduct.congr (LinearEquiv.refl ℤ_[l] _) β.equivFun).trans
        (TensorProduct.piScalarRight ℤ_[l] ℤ_[l] _ _))
  refine ⟨noZeroSMulDivisors_of_prime fun x hx => ?_, isAdicComplete_of_equiv_pi _ h2 e⟩
  apply e.injective
  rw [map_zero]
  funext i
  apply h1
  have := congrFun (congrArg e hx) i
  rw [map_smul, map_zero] at this
  exact this
end GlobalTheory.XiQuotient
