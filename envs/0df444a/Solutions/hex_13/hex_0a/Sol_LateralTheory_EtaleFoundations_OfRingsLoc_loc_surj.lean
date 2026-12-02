-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.OfRingsLoc.loc_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:58:37.380166+00:00
-- url     : https://prove2.me/submissions/6bc40e07-c648-43e6-b963-da3647cd2d13

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ea.hex_51.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSections
import Definitions.hex_2f.hex_e8.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSectionsHolds
import Theorems.hex_0e.hex_1e.Thm_LateralTheory_EtaleFoundations_OfRingsLoc_cov_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.OfRingsLoc
variable {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R))
namespace LateralTheory.EtaleFoundations.OfRingsLoc
theorem _root_.solution {U : Scheme.{0}} (x : Sec (ofRings R M) U) (u : U) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V) (m : M.obj Γ(V, ⊤)),
      IsAffine V ∧ Etale j ∧ j v = u ∧ ofRings.sec M V m = Sec.res j x := by
  obtain ⟨V, j, v, hV, hj, hv, hS⟩ := cov_pt _
    (Presheaf.imageSieve_mem Scheme.etaleTopology (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ M))
      (U := op U) x) u
  obtain ⟨t, ht⟩ := hS
  exact ⟨V, j, v, t, hV, hj, hv, ht⟩
end LateralTheory.EtaleFoundations.OfRingsLoc
