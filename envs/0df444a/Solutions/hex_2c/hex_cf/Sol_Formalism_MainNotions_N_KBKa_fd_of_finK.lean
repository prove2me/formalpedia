-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.fd_of_finK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:08.661481+00:00
-- url     : https://prove2.me/submissions/f9d5e4ae-cbba-4cbd-8a55-e5d13b3be480

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Theorems.hex_0a.hex_28.Thm_Formalism_MainNotions_N_KBKa_ofV_smulK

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
theorem _root_.solution {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
    [hV : Module.Finite (FractionRing O) V] : FiniteDimensional LL (TrV e V) := by
  obtain ⟨S, hS⟩ := hV.fg_top
  refine ⟨⟨S.image (ofV e), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro v _
  have hv : toV e v ∈ Submodule.span (FractionRing O) (S : Set V) := by rw [hS]; exact Submodule.mem_top
  have key : ∀ x ∈ Submodule.span (FractionRing O) (S : Set V),
      ofV e x ∈ Submodule.span LL (ofV e '' (S : Set V)) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ofV e x ∈ Submodule.span LL (ofV e '' (S : Set V)))
      (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) (Submodule.zero_mem _)
      (fun y z _ _ hy hz => Submodule.add_mem _ hy hz) (fun k y _ hy => ?_) hx
    rw [ofV_smulK]
    exact Submodule.smul_mem _ _ hy
  exact key _ hv
end Formalism.MainNotions.N.KBKa
