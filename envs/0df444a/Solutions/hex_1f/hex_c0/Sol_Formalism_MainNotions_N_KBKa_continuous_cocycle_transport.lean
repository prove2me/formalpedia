-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.continuous_cocycle_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:43.477874+00:00
-- url     : https://prove2.me/submissions/36fe561c-9ee0-415d-96db-37b617a7cb02

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Theorems.hex_b3.hex_40.Thm_Formalism_MainNotions_N_KBKa_cont_iff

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
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
  {G : Type} [Group G] [TopologicalSpace G] (ι : G →* Γ)
  {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution (ρ : Representation O Γ V) (htop : TopMatch e V) (hι : Continuous ι) (c : Z1 ρ) :
    (fun g => ofV e (c.1 (ι g))) ∈ continuousCocycles (repL e ρ ι) := by
  have hc : Continuous (c : Γ → V) ∧ ∀ g h, c.1 (g * h) = c.1 g + ρ g (c.1 h) := c.2
  refine ⟨(cont_iff e htop _).2 (hc.1.comp hι), fun g h => ?_⟩
  show c.1 (ι (g * h)) = c.1 (ι g) + ρ (ι g) (c.1 (ι h))
  rw [map_mul, hc.2]
end Formalism.MainNotions.N.KBKa
