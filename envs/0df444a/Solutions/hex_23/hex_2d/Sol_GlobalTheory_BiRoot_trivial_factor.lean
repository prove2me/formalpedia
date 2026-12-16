-- Prove2me | solution 1 for GlobalTheory.BiRoot.trivial_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:33:42.489174+00:00
-- url     : https://prove2.me/submissions/263cdcbd-1e13-47f6-af0f-8a6a36001d48

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertLineBundle
import Definitions.hex_ca.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismDescendsToAlgebraic
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianPullback
import Definitions.hex_3f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAppellHumbert
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFactor
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorImFormIntegralOnLattice
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierTrivialization
import Definitions.hex_4d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierIntegralImaginary
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoSymmetricBirigidifiedCompl
import Theorems.hex_f7.hex_4f.Thm_GlobalTheory_BiRoot_ahFactor_trivial_of_theta
import Theorems.hex_45.hex_2c.Thm_GlobalTheory_BiRoot_exists_theta_of_gen
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_6a.hex_76.Thm_GlobalTheory_TorusRM_ahFactor_im_int_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BiRoot
open GlobalTheory.ProdUnifSq GlobalTheory.TorusRM
namespace GlobalTheory.BiRoot
theorem _root_.solution {B : Over (Sp ℂ)} [GrpObj B] {N : LB B.left} {n : ℕ} (v : HolUnif B N n)
    {H : Matrix (Fin n) (Fin n) ℂ} {ψ : v.Λ → ℂ} (hN : N.IsLB) (hv : IsFactorAH v H ψ)
    (ht : ∃ t : N.Gen, t.IsGen) : H = 0 ∧ ∀ l, ψ l = 1 := by
  obtain ⟨θ, hθ, hθ0, hper⟩ := exists_theta_of_gen B N n v hN ht
  refine ahFactor_trivial_of_theta n v.Λ v.full H ψ θ hv.1 hθ hθ0 hv.2.1 fun l z => ?_
  obtain ⟨i, hi⟩ := ahFactor_im_int_chart N hN (v.ex z).left
  have hzl : v.ex (z + l) = v.ex z := by rw [v.ex_add, (v.ker l).2 l.2, _root_.mul_one]
  have hi' : ⊤ ≤ (v.ex (z + l)).left ⁻¹ᵁ N.U i := by rw [hzl]; exact hi
  have e1 := hper l l.2 i z hi
  have e2 := hv.2.2 l i z hi
  have hne := v.fr_ne i (z + l) hi'
  rw [e2] at e1
  apply mul_right_cancel₀ hne
  linear_combination e1
end GlobalTheory.BiRoot
