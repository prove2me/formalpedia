-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.embAt_of_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:38.453129+00:00
-- url     : https://prove2.me/submissions/608fdf62-01ae-4fb4-a7b2-93579bc337fb

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_73.hex_c1.Thm_Formalism_MainNotions_N_KLift_fin_sel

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) {VP : Type} [AddCommGroup VP]
    [Module (FractionRing (D.nd.O i)) VP] [Module (D.nd.O i) VP] [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) VP]
    (ρVP : Representation (D.nd.O i) ↥(Γn i dc n) VP)
    [FiniteDimensional (Br.LLw (D.nbr i _ hn)) (TrV (eK (D.nbr i _ hn)) VP)] {I : Type} (xx : I → D.nd.X i)
    (Ψ : I → TrV (eK (D.nbr i _ hn)) VP →ₗ[Br.LLw (D.nbr i _ hn)] (Fin D.R.nV → Br.LLw (D.nbr i _ hn)))
    (hinj : ∀ v, (∀ a, Ψ a v = 0) → v = 0)
    (heq : ∀ a g v, Ψ a (repL (eK (D.nbr i _ hn)) ρVP (Br.iota D.nbr i _ hn) g v) =
      (MsAt i dc r hn (xx a) g).mulVec (Ψ a v)) : EmbAt i dc r hn ρVP := by
  obtain ⟨m, xs, hxs⟩ := fin_sel Ψ hinj
  refine ⟨m, xx ∘ xs, LinearMap.pi fun a => Ψ (xs a), fun v w hvw => ?_, fun g v => funext fun a => heq _ g v⟩
  rw [← sub_eq_zero]
  refine hxs _ fun a => ?_
  rw [map_sub, sub_eq_zero]
  exact congrFun hvw a
end Formalism.MainNotions.N.KLift
