-- Prove2me | solution 1 for GlobalTheory.Triple.IsGaloisTripleWithReduction.unr_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T16:06:38.276169+00:00
-- url     : https://prove2.me/submissions/37b5df0e-40a1-4b6b-841d-19b2cb8f596b

import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_IsPotCrysAtOfMono0
import Definitions.hex_19.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GalRead
import Definitions.hex_7a.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsTripleAtOfConj
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_64.hex_0d.Thm_GlobalTheory_DatumLaw_Pat_block
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_Hk3_SplitMatch_unr
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_b3.hex_0b.Thm_GlobalTheory_SymLevelMul_block
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_ZH_FibTorus_block
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
variable {D : D7}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  {i : X.Tw} {b : Bool} {ρ : Reading X i b} {s : X.Sig i} {σ : D.what₂.FT} {π : D.naut.CG D.R.r}
  {r : GalE D →* GL (Fin D.R.r) (Qbar (X.l i))} {ν : GalE D →* (X.O0 i)ˣ} {w : D.what₂.places.Pl}
  {red : Zbar (X.l i) →+* FbAt D w}
namespace GlobalTheory.Triple
namespace IsGaloisTripleWithReduction
theorem _root_.solution (h : _root_.GlobalTheory.Triple.IsGaloisTripleWithReduction C art ρ s σ π r ν w red) {P : PlE D.host} (hS : P ∉ X.S0 i) :
    D.naut.unr (D.naut.locG π P) := h.param.unr P fun k hk => hS (X.placesOver_subset_exceptional i k hk)
end IsGaloisTripleWithReduction
end GlobalTheory.Triple
