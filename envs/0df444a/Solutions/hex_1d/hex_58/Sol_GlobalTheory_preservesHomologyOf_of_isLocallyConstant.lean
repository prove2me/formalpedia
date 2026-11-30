-- Prove2me | solution 1 for GlobalTheory.preservesHomologyOf_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:06.535062+00:00
-- url     : https://prove2.me/submissions/6eeacfb4-3c3e-4b32-a1f3-60a883e08a53

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e5.hex_d0.Thm_GlobalTheory_Semicont_preservesLeftHomologyOf_of_comp_comp_eq
import Theorems.hex_c4.hex_35.Thm_GlobalTheory_Semicont_preservesRightHomologyOf_of_comp_comp_eq
import Theorems.hex_c9.hex_c3.Thm_GlobalTheory_exists_generalizedInverse_of_isLocallyConstant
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
theorem _root_.solution [IsReduced R]
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] (i : ι)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i))
    {D : Type*} [Category* D] [Preadditive D] (F : ModuleCat.{v} R ⥤ D) [F.Additive] :
    F.PreservesLeftHomologyOf (K.sc i) ∧ F.PreservesRightHomologyOf (K.sc i) := by
  obtain ⟨⟨u, hu⟩, s, hs⟩ := exists_generalizedInverse_of_isLocallyConstant K i h
  exact ⟨preservesLeftHomologyOf_of_comp_comp_eq F (K.sc i) u hu s hs,
    preservesRightHomologyOf_of_comp_comp_eq F (K.sc i) u hu s hs⟩
end GlobalTheory
