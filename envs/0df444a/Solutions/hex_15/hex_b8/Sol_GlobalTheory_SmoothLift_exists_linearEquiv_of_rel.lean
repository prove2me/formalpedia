-- Prove2me | solution 1 for GlobalTheory.SmoothLift.exists_linearEquiv_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:15:40.898674+00:00
-- url     : https://prove2.me/submissions/bde00985-af6e-4644-91c9-cdbdfe2a8828

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_e2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySmoothLiftAffineThickeningsStatement
import Definitions.hex_2e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamRelationsTotalDetectZeroStatement
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftComparisonRelationsAddSmulStatement
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonRelationsRespectCupStatement
import Definitions.hex_c0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamRelationNaturalSmoothLiftMorphiStatement
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftDegreeOneComparisonRelationStatement
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Theorems.hex_14.hex_8a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_uniq
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_4f.Thm_GlobalTheory_ChartCmp_Coord_uniq
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_85.hex_43.Thm_GlobalTheory_KS_EpsBundle_uniq
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.SmoothLift
namespace GlobalTheory.SmoothLift
theorem _root_.solution {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : M → N → Prop) (h1 : ∀ c, ∃ h, p c h) (h2 : ∀ h, ∃ c, p c h)
    (h0 : ∀ c h, p c h → (c = 0 ↔ h = 0)) (hadd : ∀ a b h h', p a h → p b h' → p (a + b) (h + h'))
    (hsmul : ∀ (r : R) a h, p a h → p (r • a) (r • h)) : ∃ e : M ≃ₗ[R] N, ∀ c h, e c = h ↔ p c h := by
  choose f hf using h1
  have uniq : ∀ c h h', p c h → p c h' → h' = h := by
    intro c h h' ph ph'
    have q := hadd _ _ _ _ ph' (hsmul (-1) _ _ ph)
    rw [neg_one_smul, neg_one_smul, add_neg_cancel] at q
    exact add_neg_eq_zero.1 ((h0 _ _ q).1 rfl)
  let g : M →ₗ[R] N :=
    { toFun := f
      map_add' := fun a b ↦ uniq _ _ _ (hadd _ _ _ _ (hf a) (hf b)) (hf (a + b))
      map_smul' := fun r a ↦ uniq _ _ _ (hsmul r _ _ (hf a)) (hf (r • a)) }
  have inj : Function.Injective g := by
    intro a b hab
    have q := hadd _ _ _ _ (hf a) (hsmul (-1) _ _ (hf b))
    rw [neg_one_smul, neg_one_smul] at q
    have hab' : f a = f b := hab
    rw [hab', add_neg_cancel] at q
    exact add_neg_eq_zero.1 ((h0 _ _ q).2 rfl)
  have surj : Function.Surjective g := by
    intro h
    obtain ⟨c, hc⟩ := h2 h
    exact ⟨c, uniq _ _ _ hc (hf c)⟩
  refine ⟨LinearEquiv.ofBijective g ⟨inj, surj⟩, fun c h ↦ ⟨?_, fun ph ↦ uniq _ _ _ ph (hf c)⟩⟩
  rintro rfl
  exact hf c
end GlobalTheory.SmoothLift
