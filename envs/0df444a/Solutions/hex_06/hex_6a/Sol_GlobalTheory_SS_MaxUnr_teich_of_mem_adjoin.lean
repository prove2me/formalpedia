-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.teich_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:33.452558+00:00
-- url     : https://prove2.me/submissions/100ca055-c47f-4648-9070-a9422e80cb7b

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
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_SS_MaxUnr_pow_pow_mul_eq
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_SS_MaxUnr_exists_prime
import Theorems.hex_63.hex_51.Thm_GlobalTheory_SS_MaxUnr_pow_card_sub_mem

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
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution [Finite (ResidueField V)] {Q : Type*} [CommRing Q] [Algebra V Q]
    (h0 : ∀ v ∈ maximalIdeal V, algebraMap V Q v = 0) {x : Q}
    (hx : x ∈ Algebra.adjoin V (Teich (Nat.card (ResidueField V)) Q)) :
    x ∈ Teich (Nat.card (ResidueField V)) Q := by
  rcases subsingleton_or_nontrivial Q with _ | _
  · exact ⟨1, le_rfl, Subsingleton.elim _ _⟩
  obtain ⟨p, n, hp, hpm, hq⟩ := exists_prime (V := V)
  have := Fact.mk hp
  have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using h0 _ hpm)
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap v =>
    refine ⟨1, le_rfl, ?_⟩
    have := h0 _ (pow_card_sub_mem v)
    rw [map_sub, map_pow, sub_eq_zero] at this
    rw [pow_one, this]
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, hx⟩ := hx
    obtain ⟨g, hg, hy⟩ := hy
    refine ⟨f * g, Nat.mul_pos hf hg, ?_⟩
    have h1 := pow_pow_mul_eq hx g
    have h2 := pow_pow_mul_eq hy f
    rw [mul_comm] at h2
    rw [hq, ← pow_mul] at h1 h2 ⊢
    rw [add_pow_char_pow, h1, h2]
  | mul x y _ _ hx hy =>
    obtain ⟨f, hf, hx⟩ := hx
    obtain ⟨g, hg, hy⟩ := hy
    refine ⟨f * g, Nat.mul_pos hf hg, ?_⟩
    have h2 := pow_pow_mul_eq hy f
    rw [mul_comm] at h2
    rw [mul_pow, pow_pow_mul_eq hx g, h2]
end GlobalTheory.SS.MaxUnr
