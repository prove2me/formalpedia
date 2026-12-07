-- Prove2me | solution 1 for GlobalTheory.T.unramifiedWittEmbeddingTwisted_algebraMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:24:51.644783+00:00
-- url     : https://prove2.me/submissions/35b6b933-446e-44aa-9159-fd42f9f361cf

import Mathlib
import Definitions.hex_53.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectiv
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_cb.Thm_GlobalTheory_CrysPrism_emb_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ τ : ZMod a, Function.Injective fun c : Wq l a => algebraMap O K (emb t τ c) := by
  first | exact @GlobalTheory.CrysPrism.emb_algebraMap_injective | exact GlobalTheory.CrysPrism.emb_algebraMap_injective | (intros; apply GlobalTheory.CrysPrism.emb_algebraMap_injective <;> assumption)
end _root_.GlobalTheory.T
