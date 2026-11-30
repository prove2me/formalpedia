-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.evAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:14.938699+00:00
-- url     : https://prove2.me/submissions/88d60c94-703f-44da-bf11-6692b45e06ef

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFamilySaturating
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_da.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
import Theorems.hex_a8.hex_24.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_Glue_mem_glue
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_Glue_evAt_apply
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_left
import Theorems.hex_fb.hex_2c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_right
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
variable {ι : Type} [LinearOrder ι] {A : Type} [CommRing A]
  {P : Finset ι → Type} [∀ S, AddCommGroup (P S)] [∀ S, Module A (P S)]
  [∀ S, Module (MvPolynomial ι A) (P S)] [∀ S, IsScalarTower A (MvPolynomial ι A) (P S)]
  (res : ∀ S S' : Finset ι, S ⊆ S' → P S →ₗ[MvPolynomial ι A] P S')
variable {res}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
theorem _root_.solution (hcomp : ∀ S S' S'' (h : S ⊆ S') (h' : S' ⊆ S'') a,
      res S' S'' h' (res S S' h a) = res S S'' (h.trans h') a)
    {i i' : ι} {I : Finset ι} (hi : i ∈ I) (hi' : i' ∈ I) (m : glue res) :
    evAt res i I hi m = evAt res i' I hi' m := by
  have hsub : ({i, i'} : Finset ι) ⊆ I := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hi'
  have hm := (mem_glue.1 m.2) i i'
  have e1 : res {i} I (Finset.singleton_subset_iff.2 hi) (m.1 i) =
      res {i, i'} I hsub (res {i} {i, i'} (sub_pair_left i i') (m.1 i)) :=
    (hcomp _ _ _ _ _ _).symm
  have e2 : res {i'} I (Finset.singleton_subset_iff.2 hi') (m.1 i') =
      res {i, i'} I hsub (res {i'} {i, i'} (sub_pair_right i i') (m.1 i')) :=
    (hcomp _ _ _ _ _ _).symm
  rw [evAt_apply, evAt_apply, e1, e2, hm]
end GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
