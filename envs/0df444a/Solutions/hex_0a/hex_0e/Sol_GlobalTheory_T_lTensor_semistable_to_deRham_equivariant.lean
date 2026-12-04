-- Prove2me | solution 1 for GlobalTheory.T.lTensor_semistable_to_deRham_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:55:31.776574+00:00
-- url     : https://prove2.me/submissions/0706defe-7067-4632-971b-95d268ec73e2

import Mathlib
import Definitions.hex_5d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LTensorSemistableToDeRhamEquivariant
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_7c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LTensorSemistableToDeRhamEquivariantStatement
import Theorems.hex_19.hex_3d.Thm_GlobalTheory_InertiaEigenvalues_lTensor_iota_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (ι : Bst P →ₐ[ℚ_[l]] P.R.BdR), (∀ b, ι (Polynomial.C b) = P.ιB b) → (∀ (g : GQ l) (x : Bst P), ι (actSt P g x) = P.actQdR g (ι x)) → ∀ (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V), (∀ (g : ↥(GK K)) (z : V ⊗[ℚ_[l]] Bst P), LinearMap.lTensor V ι.toLinearMap (stRep P ρ g z) = actVdR (P.PD K) ρ g (LinearMap.lTensor V ι.toLinearMap z)) ∧ (∀ w : V ⊗[ℚ_[l]] P.R.B, LinearMap.lTensor V ι.toLinearMap (crisIncl P ℚ_[l] V w) = ιV (P.PD K) (LL := ℚ_[l]) (V := V) w) ∧ ∀ v : V, LinearMap.lTensor V ι.toLinearMap (v ⊗ₜ[ℚ_[l]] (1 : Bst P)) = v ⊗ₜ[ℚ_[l]] (1 : P.R.BdR) := by
  first | exact @GlobalTheory.InertiaEigenvalues.lTensor_iota_equivariant | exact GlobalTheory.InertiaEigenvalues.lTensor_iota_equivariant | (intros; apply GlobalTheory.InertiaEigenvalues.lTensor_iota_equivariant <;> assumption)
end _root_.GlobalTheory.T
