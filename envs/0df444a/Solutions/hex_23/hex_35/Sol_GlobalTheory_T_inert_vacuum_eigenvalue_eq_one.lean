-- Prove2me | solution 1 for GlobalTheory.T.inert_vacuum_eigenvalue_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:17:39.242637+00:00
-- url     : https://prove2.me/submissions/c1217cc7-b850-4347-b4fd-2d73ff8ad3a6

import Mathlib
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertVacuumEigenvalueEqOne
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertVacuumEigenvalueEqOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_SplitVacAnyPrime_eigen_eq_one
import Theorems.hex_86.hex_bd.Thm_GlobalTheory_SplitVacAny_eigen_eq_one
import Theorems.hex_bc.hex_e0.Thm_GlobalTheory_SplitVacV_eigen_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ v : Pl F, Nonempty (E →ₐ[F] Fv F v) → v ∉ X.T →
    ∀ k ∈ GlobalTheory.InertSph.KAt σ G.V' v, ∀ c : ℂ, Acts (evFin F v) (om' (k, 1)) (G.M'.vac v) (c • G.M'.vac v) → c = 1 := by
  first | exact @GlobalTheory.SplitVacAnyPrime.eigen_eq_one | exact GlobalTheory.SplitVacAnyPrime.eigen_eq_one | (intros; apply GlobalTheory.SplitVacAnyPrime.eigen_eq_one <;> assumption)
end _root_.GlobalTheory.T
