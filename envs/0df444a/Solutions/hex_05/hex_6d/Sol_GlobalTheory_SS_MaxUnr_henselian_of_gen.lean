-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.henselian_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:04:03.182154+00:00
-- url     : https://prove2.me/submissions/cb716403-3676-4138-b425-3f812c48fc50

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_SS_MaxUnr_isLocalRing_of_isIntegral
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_gen
import Theorems.hex_a6.hex_21.Thm_GlobalTheory_SS_MaxUnr_exists_stage
import Theorems.hex_b7.hex_f4.Thm_GlobalTheory_henselianLocalRing_of_isAdicComplete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {S : Type} [CommRing S] [IsDomain S] [Algebra V S] [FaithfulSMul V S]
    (hS : Algebra.adjoin V (Teich (Nat.card (ResidueField V)) S) = ⊤) :
    HenselianLocalRing S := by
  classical
  have hI := isIntegral_of_gen hS
  have hloc : IsLocalRing S := isLocalRing_of_isIntegral (V := V) S
  refine ⟨fun P hP a h1 h2 => ?_⟩
  obtain ⟨W, _, hs, hc, -, hl, -⟩ := exists_stage hS (insert a P.coeffs)
  have haW : a ∈ W := hs (by simp)
  have hH := GlobalTheory.henselianLocalRing_of_isAdicComplete W
  have hlift : P ∈ lifts W.val.toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases h : P.coeff n = 0
    · exact ⟨0, by simp [h]⟩
    · exact ⟨⟨P.coeff n, hs (by simp [coeff_mem_coeffs h])⟩, rfl⟩
  obtain ⟨P', rfl, -, hP'⟩ := lifts_and_natDegree_eq_and_monic hlift hP
  have e : ∀ Q : W[X], (Q.map W.val.toRingHom).eval a = W.val.toRingHom (Q.eval ⟨a, haW⟩) := fun Q =>
    eval_map_apply (p := Q) W.val.toRingHom ⟨a, haW⟩
  rw [derivative_map, e] at h2
  rw [e] at h1
  obtain ⟨b, hb, hb'⟩ := HenselianLocalRing.is_henselian P' hP' ⟨a, haW⟩
    (fun h => h1 (h.map _)) (isUnit_of_map_unit _ _ h2)
  exact ⟨b, hb.map (f := W.val.toRingHom), map_nonunit W.val.toRingHom _ hb'⟩
end GlobalTheory.SS.MaxUnr
