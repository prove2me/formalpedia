-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.isDefinite_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:32.968591+00:00
-- url     : https://prove2.me/submissions/2e76d2d4-535b-4c2f-8975-dbc6a56333ee

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_71.hex_ca.Thm_GlobalTheory_BaseChangeExistsCompare_sig_pos_iff
import Theorems.hex_15.hex_79.Thm_GlobalTheory_BaseChangeExistsCompare_sig_neg_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeExistsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.BaseChangeExistsCompare
theorem _root_.solution (hc : Formalism.HermitianLatticesTheory.IsCMUnram E) (S : HSpace E) (hS : S.SigOK) :
    S.IsDefinite ↔ DefiniteFormInstances.IsDefiniteForm S := by
  have := hc.1
  exact forall_congr' fun τ =>
    or_congr (sig_pos_iff S hS τ (hc.2.1 τ)) (sig_neg_iff S hS τ (hc.2.1 τ))
end GlobalTheory.BaseChangeExistsCompare
