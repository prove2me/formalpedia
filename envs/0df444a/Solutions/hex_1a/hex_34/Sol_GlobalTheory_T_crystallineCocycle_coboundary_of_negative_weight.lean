-- Prove2me | solution 1 for GlobalTheory.T.crystallineCocycle_coboundary_of_negative_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T13:45:32.598478+00:00
-- url     : https://prove2.me/submissions/2987d3a5-f3e2-4e07-b1a2-6601ffabaaf3

import Mathlib
import Definitions.hex_7a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleCoboundaryOfNegativeWeight
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleCoboundaryOfNegativeWeightStatement
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_dc.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx5_finiteCocycles
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ce.hex_91.Thm_GlobalTheory_NegVan_crys_cocycle_coboundary_of_neg_weight
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Loc.LocalPublishedTheorems → ∀ (l : ℕ) [Fact l.Prime] (κ : GQ l →* (Qbar l)ˣ), Continuous (fun σ => (κ σ : Qbar l)) → ∀ c : Coef l, (∀ σ, (κ σ : Qbar l) ∈ c.O) → ∀ w : ℤ, w < 0 → Loc.HasWeight (MonoidHom.id (GQ l)) κ w → ∀ f ∈ Loc.finiteCocycles (MonoidHom.id (GQ l)) (Loc.chRep κ), ∃ x, ∀ σ, f σ = (κ σ : Qbar l) * x - x := by
  first | exact @GlobalTheory.NegVan.crys_cocycle_coboundary_of_neg_weight | exact GlobalTheory.NegVan.crys_cocycle_coboundary_of_neg_weight | (intros; apply GlobalTheory.NegVan.crys_cocycle_coboundary_of_neg_weight <;> assumption)
end _root_.GlobalTheory.T
