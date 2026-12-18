-- Prove2me | solution 1 for UpperTheory.Gal.W2.Wit.Sys.eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:00:35.16665+00:00
-- url     : https://prove2.me/submissions/0f0bf481-a62b-40bf-acb2-3527439bfd2f

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
import Definitions.hex_7e.hex_92.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_IntegralUnitCongrCoprimeIntMod
import Definitions.hex_71.hex_9e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FiniteFreeOfBoundedDenominatorsLattice
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
import Definitions.hex_0b.hex_a7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDivOfREqSmulCompletedLattice
import Definitions.hex_0e.hex_f2.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsIntBilinFormOfScaledForm
import Definitions.hex_82.hex_8e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormCongrModNOfUnitCongr
import Definitions.hex_10.hex_fd.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPrimeToPMultipleInRangeOfBilinForm
import Definitions.hex_8e.hex_55.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsLatticeLiftCongrModCoprime
import Definitions.hex_64.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmul
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitMain
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_af.hex_37.Thm_UpperTheory_exists_div_of_r_eq_smul_completedLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Wit UpperTheory.Gal.W2.Wit.Sys
variable {p : ℕ} [Fact p.Prime] {D : Datum p} (X : Sys D)
namespace UpperTheory.Gal.W2.Wit.Sys
theorem _root_.solution {n : ℕ} (hn : 0 < n) (hnp : n.Coprime p) (u v : X.lat) {e : AfP p ⊗[ℚ] VQ D} (he : e ∈ LaHat D)
    (h : X.r (u : VQ D) = X.r (v : VQ D) + n • e) : ∃ e' : X.lat, u = v + n • e' := by
  have hw : (u : VQ D) - v ∈ X.lat := sub_mem u.2 v.2
  have hr : X.r ((u : VQ D) - v) = n • e := by rw [map_sub, h]; abel
  obtain ⟨y, hy, ey⟩ := UpperTheory.exists_div_of_r_eq_smul_completedLattice p D X _ n e hw hn hnp he hr
  refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
  show (u : VQ D) = v + n • y
  rw [← ey]; abel
end UpperTheory.Gal.W2.Wit.Sys
