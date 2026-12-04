-- Prove2me | solution 1 for GlobalTheory.Orb.IsRegSS.exists_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:32.150014+00:00
-- url     : https://prove2.me/submissions/4d0633c2-bc21-46e7-9d36-deb2672cafd5

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_Orb_exists_aeval_of_commute_fin
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {A : Type} [CommRing A] {r : ℕ}
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.Orb
namespace IsRegSS
theorem _root_.solution [IsArtinianRing A] {M N : Matrix n n A} (hM : IsRegSS M) (h : N * M = M * N) :
    ∃ p : A[X], N = aeval M p := by
  let φ := reindexAlgEquiv A A (Fintype.equivFin n)
  obtain ⟨p, hp⟩ := exists_aeval_of_commute_fin (N := φ N) (hM.reindex _) (Commute.map h φ)
  exact ⟨p, φ.injective (hp.trans (aeval_algHom_apply φ M p))⟩
end IsRegSS
end GlobalTheory.Orb
