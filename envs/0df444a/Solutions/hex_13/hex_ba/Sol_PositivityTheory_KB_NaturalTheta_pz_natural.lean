-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.pz_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:42.974348+00:00
-- url     : https://prove2.me/submissions/17478966-cbe3-4003-a2af-d962cf23db87

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
import Theorems.hex_1e.hex_d0.Thm_PositivityTheory_KB_NaturalTheta_i_cz
import Theorems.hex_56.hex_ab.Thm_PositivityTheory_KB_NaturalTheta_iCycles_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory groupHomology UpperTheory.V.KL Finsupp
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
variable (k : ℕ)
variable {G} {H : Type} [Group H] (f : G →* H)
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution (x : LinearMap.ker (Dz G k)) :
    pz H k ⟨_, map_mem_ker k f x.1 x.2⟩ = (grpHMap f (k + 1)).hom (pz G k x) := by
  simp only [pz, LinearMap.coe_comp, Function.comp_apply, grpHMap]
  have := congrArg (fun φ => φ.hom (cz G k x)) (π_map f (trivHom f) (k + 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  rw [this]
  congr 1
  apply iCycles_injective H (k + 1)
  rw [i_cz]
  have := congrArg (fun φ => φ.hom (cz G k x))
    (HomologicalComplex.cyclesMap_i (chainsMap f (trivHom f)) (k + 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  rw [this, i_cz, chainsMap_hom]
end PositivityTheory.KB.NaturalTheta
