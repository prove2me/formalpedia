-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.isBaseChange_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:51:18.342156+00:00
-- url     : https://prove2.me/submissions/3166fd71-8818-401c-8600-958cd7a53c15

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.BaseChangeExistsCompare
theorem _root_.solution (B : NBC A) (j : ℕ) (π : B.AU j) (P : List (Part A.CG)) :
    BaseChangeInertUnramified.IsBaseChange B j π P ↔ DefiniteFormInstances.IsBaseChange B j π P := by
  constructor
  · intro h
    exact ⟨fun p hp => ⟨(h.parts.discrete p hp).1, (h.parts.discrete p hp).2, h.parts.selfDual p hp⟩,
      h.parts.distinct, h.rank, h.split, fun w hw => ⟨h.inertUnr w hw, h.inertSat w hw⟩, h.infChar⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1⟩, fun p hp => (h1 p hp).2.2, h2⟩, h3, h4,
      fun w hw => (h5 w hw).1, fun w hw => (h5 w hw).2, h6⟩
end GlobalTheory.BaseChangeExistsCompare
