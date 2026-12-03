-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.finK_of_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:43:11.078287+00:00
-- url     : https://prove2.me/submissions/b1cd6373-0055-4d9e-a708-d84df675cae8

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses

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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
  [ContinuousSMul O (FractionRing O)]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V]
    [IsScalarTower O (FractionRing O) V] {T : Submodule O V} (h : IsLatticeIn T) :
    Module.Finite (FractionRing O) V := by
  obtain ⟨S, hS⟩ := h.1
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff, ← h.2, Submodule.span_le]
  intro x hx
  rw [← hS] at hx
  exact Submodule.span_le_restrictScalars O (FractionRing O) _ hx
end Formalism.MainNotions.N.KBKa
