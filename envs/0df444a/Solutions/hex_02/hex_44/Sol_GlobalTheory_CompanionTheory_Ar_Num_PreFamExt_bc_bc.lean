-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.bc_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:55.086146+00:00
-- url     : https://prove2.me/submissions/4c2eef53-bcfa-4996-8520-5cb1ca267663

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
import Theorems.hex_61.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_span_span
import Theorems.hex_3f.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_smul
import Theorems.hex_ea.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_bcMap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω Ω' C : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Field C] [Algebra O O']
  [Algebra O Ω] [Algebra Ω Ω'] [Algebra O Ω'] [Algebra O' Ω'] [Algebra O C] [Algebra O' C] [Algebra Ω C]
  [Algebra Ω' C] [IsScalarTower O O' C] [IsScalarTower Ω Ω' C]
  {F : Type} [Zero F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
theorem _root_.solution (D : LieLatticeData Ω F n Sg r s) (R₁ : Subalgebra O Ω') (RC : Subalgebra O' C)
    (hR : ∀ a ∈ R₁, algebraMap Ω' C a ∈ RC) : (D.bc R₁).bc RC = D.bc (RC.restrictScalars O) := by
  have key1 : ∀ (ι : Type) (L : AddSubgroup (ι → Ω)),
      spanOver RC (bcMap Ω' C ι '' (spanOver R₁ (bcMap Ω Ω' ι '' (L : Set (ι → Ω))) : Set (ι → Ω'))) =
        spanOver RC (bcMap Ω C ι '' (L : Set (ι → Ω))) := by
    intro ι L
    have := span_span R₁ RC hR (bcMap Ω' C ι).toAddMonoidHom (bcMap_smul ι) (bcMap Ω Ω' ι) (L : Set (ι → Ω))
    refine this.trans ?_
    congr 2
    funext v
    exact bcMap_bcMap Ω' C ι v
  have key2 : ∀ (ι κ : Type) (L : AddSubgroup ((ι → Ω) × (κ → Ω))),
      spanOver RC (Prod.map (bcMap Ω' C ι) (bcMap Ω' C κ) ''
        (spanOver R₁ (Prod.map (bcMap Ω Ω' ι) (bcMap Ω Ω' κ) '' (L : Set ((ι → Ω) × (κ → Ω)))) :
          Set ((ι → Ω') × (κ → Ω')))) =
        spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' (L : Set ((ι → Ω) × (κ → Ω)))) := by
    intro ι κ L
    have := span_span R₁ RC hR
      ((bcMap Ω' C ι).toAddMonoidHom.prodMap (bcMap Ω' C κ).toAddMonoidHom)
      (fun a v => Prod.ext (bcMap_smul ι a v.1) (bcMap_smul κ a v.2))
      (Prod.map (bcMap Ω Ω' ι) (bcMap Ω Ω' κ)) (L : Set ((ι → Ω) × (κ → Ω)))
    refine this.trans ?_
    congr 2
    funext v
    exact Prod.ext (bcMap_bcMap Ω' C ι v.1) (bcMap_bcMap Ω' C κ v.2)
  simp only [LieLatticeData.bc, key1, key2]
  rfl
end GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
