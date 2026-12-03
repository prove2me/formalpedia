-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.subq_of_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:45:50.289377+00:00
-- url     : https://prove2.me/submissions/2f790498-2aac-41e6-83f0-d1042c7cf7af

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution {LL : Type} [Field LL] {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module LL V]
    [AddCommGroup W] [Module LL W] {ρ : Representation LL G V} {ρ' : Representation LL G W}
    {ιx : Type} {k : ℕ} {Ms : ιx → G → Matrix (Fin k) (Fin k) LL} (f : V →ₗ[LL] W)
    (hf : Function.Surjective f) (heq : ∀ g v, f (ρ g v) = ρ' g (f v))
    (h : Formalism.MainNotions.N.IsSubquotOfSums ρ Ms) : Formalism.MainNotions.N.IsSubquotOfSums ρ' Ms := by
  obtain ⟨m, xs, U, q, hU, hq, hqe⟩ := h
  refine ⟨m, xs, U, f ∘ₗ q, hU, fun w => ?_, fun g u hu => ?_⟩
  · obtain ⟨v, rfl⟩ := hf w
    obtain ⟨u, hu, rfl⟩ := hq v
    exact ⟨u, hu, rfl⟩
  · rw [LinearMap.comp_apply, hqe g u hu, heq, LinearMap.comp_apply]
end Formalism.MainNotions.N.KLift
