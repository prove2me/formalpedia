-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.subq_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:45:49.321933+00:00
-- url     : https://prove2.me/submissions/55219210-4b45-46a3-b30e-8e229ca00dbe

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
theorem _root_.solution {LL : Type} [Field LL] {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module LL V]
    {ρ : Representation LL G V} {ιx : Type} {k : ℕ} {Ms : ιx → G → Matrix (Fin k) (Fin k) LL}
    {m : ℕ} (xs : Fin m → ιx) (φ : V →ₗ[LL] (Fin m → Fin k → LL)) (hφ : Function.Injective φ)
    (heq : ∀ g v, φ (ρ g v) = fun a => (Ms (xs a) g).mulVec (φ v a)) : Formalism.MainNotions.N.IsSubquotOfSums ρ Ms := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ (LinearMap.ker_eq_bot.2 hφ)
  have hψv : ∀ v, ψ (φ v) = v := fun v => by rw [← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  refine ⟨m, xs, LinearMap.range φ, ψ, ?_, fun v => ⟨φ v, ⟨v, rfl⟩, hψv v⟩, ?_⟩
  · rintro g _ ⟨v, rfl⟩
    exact ⟨ρ g v, heq g v⟩
  · rintro g _ ⟨v, rfl⟩
    rw [← heq, hψv, hψv]
end Formalism.MainNotions.N.KLift
