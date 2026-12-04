-- Prove2me | solution 1 for GlobalTheory.UnifPower.expBij_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:59:15.251925+00:00
-- url     : https://prove2.me/submissions/b24b8f6a-1003-45a1-9093-5967649a0ed7

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansionStatement
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsBoxSecKOfPull
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsBis
import Definitions.hex_6d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CrossEq
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FinrankOfExpBij
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_1f.hex_08.Thm_GlobalTheory_BoxFamIndep_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_15.hex_bc.Thm_GlobalTheory_ExpFun_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_7b.hex_97.Thm_GlobalTheory_ExpUniq_main
import Theorems.hex_e6.hex_e5.Thm_GlobalTheory_ExpandsBoxPre_main
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_ExpandsFracLinear_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_50.hex_e4.Thm_GlobalTheory_GenericBoxSpan_main
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_GenericSectionBasis_exists_secK_basis
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_9e.hex_96.Thm_GlobalTheory_PowTorusCoord_main
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_PowUnif_main
import Theorems.hex_5a.hex_f8.Thm_GlobalTheory_PowerThickIso_main
import Theorems.hex_e0.hex_91.Thm_GlobalTheory_PsiEvenBox_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnifPower
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V))
namespace GlobalTheory.UnifPower
theorem _root_.solution (hL : Laws) {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal V) D A G)
    (k : ℕ) (hk : 1 ≤ k) [Module.Finite (FractionRing V) (Fam D.toPre (FractionRing V) k)]
    (hdim : Module.finrank (FractionRing V) (Fam D.toPre (FractionRing V) k) = k ^ A.g)
    (htot : ∀ s, ∃ E, U.Expands k s E) {Ix : Type} [Fintype Ix] (hIx : Fintype.card Ix = k ^ A.g)
    (B : Ix → Fam D.toPre (FractionRing V) k) (hB : LinearIndependent (FractionRing V) B)
    (hon : ∀ a, ∃ s, U.Expands k s (B a)) : U.ExpBij k := by
  have hfun := ExpFun.main hL.lemmaB V D A G U k
  obtain ⟨b, hex, huniq⟩ := GenericSectionBasis.exists_secK_basis hL.secBaseChange V _ D A G U k hk
  choose F hF using fun i => htot (b i)
  let φ : (Fin (k ^ A.g) → FractionRing V) →ₗ[FractionRing V] Fam D.toPre (FractionRing V) k :=
    Fintype.linearCombination (FractionRing V) F
  have hlin : ∀ c s, _ → U.Expands k s (φ c) :=
    fun c s hs => ExpandsFracLinear.main V _ D A G U k (k ^ A.g) c b F s hF hs
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hB.span_eq_top_of_card_eq_finrank' (hIx.trans hdim.symm),
      Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨s, hs⟩ := hon a
    obtain ⟨c, hc⟩ := (huniq s).exists
    exact ⟨c, hfun s _ _ (hlin c s hc) hs⟩
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim]; simp)).2 hsurj
  refine ⟨fun s => ?_, fun E => ?_⟩
  · obtain ⟨E, hE⟩ := htot s
    exact ⟨E, hE, fun E' hE' => hfun s _ _ hE' hE⟩
  · obtain ⟨c, rfl⟩ := hsurj E
    obtain ⟨s, hs⟩ := hex c
    refine ⟨s, hlin c s hs, fun s' hs' => SecOps.sec_ext fun j => ?_⟩
    obtain ⟨c', hc'⟩ := (huniq s').exists
    obtain rfl : c' = c := hinj (hfun s' _ _ (hlin c' s' hc') hs')
    exact (hc' j).trans (hs j).symm
end GlobalTheory.UnifPower
