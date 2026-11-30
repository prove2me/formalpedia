-- Prove2me | Definitions.hex_da.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:40:55.669135+00:00
-- url     : https://prove2.me/theorems/da595c09-2c6e-4b79-93cf-39d3ae0cf0b3
-- title:
--   Is Graded Map Glue D
-- statement:
--   Definitions and structural lemmas for Is Graded Map Glue D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsGradedMapGlueD.lean

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFamilySaturating
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_left
import Theorems.hex_fb.hex_2c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_right
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a0.hex_eb.Thm_GlobalTheory_IsGradedMap_isHomogeneous_ker
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_isGradedMap_piProj
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
variable {ι : Type} [LinearOrder ι] {A : Type} [CommRing A]
  {P : Finset ι → Type} [∀ S, AddCommGroup (P S)] [∀ S, Module A (P S)]
  [∀ S, Module (MvPolynomial ι A) (P S)] [∀ S, IsScalarTower A (MvPolynomial ι A) (P S)]
  (res : ∀ S S' : Finset ι, S ⊆ S' → P S →ₗ[MvPolynomial ι A] P S')
def glueD : (∀ i : ι, P {i}) →ₗ[MvPolynomial ι A] ∀ k : ι × ι, P {k.1, k.2} :=
  LinearMap.pi fun k => res _ _ (sub_pair_left k.1 k.2) ∘ₗ LinearMap.proj k.1 -
    res _ _ (sub_pair_right k.1 k.2) ∘ₗ LinearMap.proj k.2
def glue : Submodule (MvPolynomial ι A) (∀ i : ι, P {i}) := LinearMap.ker (glueD res)
def evAt (i : ι) (I : Finset ι) (hi : i ∈ I) : glue res →ₗ[MvPolynomial ι A] P I :=
  res {i} I (Finset.singleton_subset_iff.2 hi) ∘ₗ LinearMap.proj i ∘ₗ (glue res).subtype
def ev (I : Finset ι) (hI : I.Nonempty) : glue res →ₗ[MvPolynomial ι A] P I :=
  evAt res (I.min' hI) I (I.min'_mem hI)
variable {res}
variable [Fintype ι] (𝒢 : ∀ S, ℤ → Submodule A (P S)) [∀ S, DirectSum.Decomposition (𝒢 S)]
omit [Fintype ι] [∀ S, DirectSum.Decomposition (𝒢 S)] in
theorem isGradedMap_glueD (hgr : ∀ S S' (h : S ⊆ S'), IsGradedMap (𝒢 S) (𝒢 S') (res S S' h)) :
    IsGradedMap (grPi fun i : ι => 𝒢 {i}) (grPi fun k : ι × ι => 𝒢 {k.1, k.2}) (glueD res) := by
  unfold glueD
  refine IsGradedMap.pi fun k => ?_
  beta_reduce
  rw [sub_eq_add_neg]
  exact ((hgr _ _ _).comp (isGradedMap_piProj _ _ k.1)).add
    ((hgr _ _ _).comp (isGradedMap_piProj _ _ k.2)).neg
variable (res) in

def glueGr : ℤ → Submodule A (glue res) := grSub (grPi fun i : ι => 𝒢 {i}) (glue res)
@[instance_reducible]
def glueDec (hgr : ∀ S S' (h : S ⊆ S'), IsGradedMap (𝒢 S) (𝒢 S') (res S S' h)) :
    DirectSum.Decomposition (glueGr res 𝒢) :=
  grSubDecomposition _ (isGradedMap_glueD 𝒢 hgr).isHomogeneous_ker
omit [Fintype ι] [∀ S, DirectSum.Decomposition (𝒢 S)] in
instance glueGr.polyGradedSMul [∀ S, PolyGradedSMul ι (𝒢 S)] :
    PolyGradedSMul ι (glueGr res 𝒢) :=
  grSub.polyGradedSMul _ _
end GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue


