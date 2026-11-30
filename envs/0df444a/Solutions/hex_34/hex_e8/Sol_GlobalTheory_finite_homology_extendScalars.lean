-- Prove2me | solution 1 for GlobalTheory.finite_homology_extendScalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:51.536608+00:00
-- url     : https://prove2.me/submissions/9ebae74e-a222-4170-8412-c6718ef826b6

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_Semicont_nonempty_homology_map_extendScalars_equiv
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
namespace GlobalTheory
theorem _root_.solution (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)
    [Module.Finite R (K.X i)] (A : Type w) [CommRing A] [IsNoetherianRing A] [Algebra R A] :
    Module.Finite A
      ((((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex c).obj K).homology i) := by
  obtain ⟨e⟩ := nonempty_homology_map_extendScalars_equiv A (K.sc i)
  have : Module.Finite R (K.sc i).X₂ := inferInstanceAs (Module.Finite R (K.X i))
  exact Module.Finite.equiv e.symm
end GlobalTheory
