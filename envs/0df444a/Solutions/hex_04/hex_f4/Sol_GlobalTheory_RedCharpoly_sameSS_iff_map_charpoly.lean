-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.sameSS_iff_map_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:18.811314+00:00
-- url     : https://prove2.me/submissions/ca286048-d93c-4a08-860a-6553e1d80d48

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_81.hex_d4.Thm_GlobalTheory_RedCharpoly_sameSS_iff_of_surjective
import Theorems.hex_bd.hex_7b.Thm_GlobalTheory_RedCharpoly_sameSS_iff_charpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
namespace GlobalTheory.RedCharpoly
theorem _root_.solution {O k G M M' N N' : Type} [CommRing O] [Nontrivial O] [Field k] [Algebra O k]
    (hk : Function.Surjective (algebraMap O k)) [Group G] [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] [AddCommGroup M'] [Module O M'] [Module.Free O M'] [Module.Finite O M']
    [AddCommGroup N] [Module O N] [AddCommGroup N'] [Module O N']
    (π : Representation O G M) (π' : Representation O G M') (α : Representation O G N)
    (α' : Representation O G N') (e : N ≃ₗ[O] k ⊗[O] M) (e' : N' ≃ₗ[O] k ⊗[O] M')
    (he : ∀ g x, e (α g x) = (π g).baseChange k (e x)) (he' : ∀ g x, e' (α' g x) = (π' g).baseChange k (e' x)) :
    SameSS α α' ↔ ∀ g, (LinearMap.charpoly (π g)).map (algebraMap O k) =
      (LinearMap.charpoly (π' g)).map (algebraMap O k) := by
  refine ((sameSS_iff_of_surjective hk α (bcRep k π) e.toAddEquiv he
    (fun a x => by rw [algebraMap_smul]; exact map_smul e a x) α' (bcRep k π') e'.toAddEquiv he'
    (fun a x => by rw [algebraMap_smul]; exact map_smul e' a x)).trans (sameSS_iff_charpoly _ _)).trans ?_
  refine forall_congr' fun g => ?_
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange]
  rfl
end GlobalTheory.RedCharpoly
