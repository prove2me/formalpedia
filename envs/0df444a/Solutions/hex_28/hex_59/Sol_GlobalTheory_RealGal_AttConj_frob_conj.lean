-- Prove2me | solution 1 for GlobalTheory.RealGal.AttConj.frob_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T10:43:48.902524+00:00
-- url     : https://prove2.me/submissions/b246fcf6-2099-4221-a915-9712440f3e52

import Mathlib
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_aa.hex_e6.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_RealStructures_Imports
import Definitions.hex_8b.hex_62.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_ImportsBis
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_79.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AttachedRepConjugateInvariant
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_RealGal_AttConj_inv_apply_apply
import Theorems.hex_f3.hex_97.Thm_GlobalTheory_RealGal_AttConj_val_le_one_smul
import Theorems.hex_99.hex_f6.Thm_GlobalTheory_RealGal_AttConj_val_lt_one_smul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc GlobalTheory.RealGal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Pointwise
open GlobalTheory GlobalTheory.RealGal GlobalTheory.RealGal.AttConj
variable {F Ω K : Type} [Field F] [Field Ω] [Algebra F Ω] [Field K] [Algebra F K] [Algebra K Ω] [IsScalarTower F K Ω]
variable [NumberField K]
namespace GlobalTheory.RealGal.AttConj
theorem _root_.solution (g : Formalism.ConjugateSelfDual.G F Ω) (c : Formalism.ConjugateSelfDual.G K Ω →* Formalism.ConjugateSelfDual.G K Ω)
    (hc : ∀ s, res F Ω K (c s) = g * res F Ω K s * g⁻¹)
    (A : ValuationSubring Ω) (q : ℕ) (s : Formalism.ConjugateSelfDual.G K Ω) (hs : Formalism.ConjugateSelfDual.IsFrob A q s) :
    Formalism.ConjugateSelfDual.IsFrob (g • A) q (c s) := by
  have hcs : ∀ y, c s y = g (s ((g⁻¹ : Formalism.ConjugateSelfDual.G F Ω) y)) := fun y => DFunLike.congr_fun (hc s) y
  refine ⟨?_, fun x hx => ?_⟩
  · show (res F Ω K (c s)) • (g • A) = g • A
    rw [hc s, mul_smul, mul_smul, inv_smul_smul]
    show g • (s • A) = g • A
    rw [show s • A = A from hs.1]
  · rw [val_le_one_smul] at hx
    rw [val_lt_one_smul, map_sub, hcs, inv_apply_apply, map_pow]
    exact hs.2 _ hx
end GlobalTheory.RealGal.AttConj
