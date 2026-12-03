-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:32.806348+00:00
-- url     : https://prove2.me/submissions/c3ba237d-9fef-484c-a290-f6f4387a4c5f

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x) (h2 : Module.finrank F E = 2)
  (v : HeightOneSpectrum (𝓞 F))
include hsig
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution {K : Type} [Field K] [Algebra F K]
    (hfix : ∀ x, sig x = x → ∃ a, algebraMap F E a = x) (b : E) (hb0 : b ≠ 0) (hb : sig b = -b)
    (d : ℕ) (hb2 : b ^ 2 = -(d : E)) (r : K) (hr : r ^ 2 = -(d : K)) : Nonempty (E →ₐ[F] K) := by
  classical
  have hbF : b ∉ Set.range (algebraMap F E) := by
    rintro ⟨a, ha⟩
    apply hb0
    have h1 : sig b = b := by rw [← ha]; exact sig.commutes a
    have h2 : (2 : E) * b = 0 := by linear_combination hb - h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmonic : (Polynomial.X ^ 2 + Polynomial.C (d : F) : Polynomial F).Monic := by
    first
    | exact Polynomial.monic_X_pow_add_C _ two_ne_zero
    | exact Polynomial.monic_X_pow_add_C _ (by norm_num)
    | monicity!
  have haeval : Polynomial.aeval b (Polynomial.X ^ 2 + Polynomial.C (d : F) : Polynomial F) = 0 := by
    simp [hb2]
  have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.C (d : F) : Polynomial F) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_X_pow_add_C]
      decide
    · intro a ha
      apply hbF
      have ha' : a ^ 2 + (d : F) = 0 := by simpa using ha
      have hx : (algebraMap F E a) ^ 2 + (d : E) = 0 := by
        rw [← map_pow, ← map_natCast (algebraMap F E) d, ← map_add, ha', map_zero]
      have hsq : (b - algebraMap F E a) * (b + algebraMap F E a) = 0 := by
        linear_combination hb2 - hx
      rcases mul_eq_zero.mp hsq with h | h
      · exact ⟨a, (sub_eq_zero.mp h).symm⟩
      · exact ⟨-a, by rw [map_neg]; linear_combination -h⟩
  have hmin : (Polynomial.X ^ 2 + Polynomial.C (d : F) : Polynomial F) = minpoly F b :=
    minpoly.eq_of_irreducible_of_monic hirr haeval hmonic
  have hint : IsIntegral F b := ⟨_, hmonic, haeval⟩
  have htop : IntermediateField.adjoin F {b} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hA : sig ((x + sig x) / 2) = (x + sig x) / 2 := by
      rw [map_div₀, map_add, hsig, map_ofNat]
      ring
    have hB : sig ((x - sig x) / (2 * b)) = (x - sig x) / (2 * b) := by
      rw [map_div₀, map_sub, map_mul, hsig, map_ofNat, hb]
      first
      | (field_simp; ring)
      | field_simp
      | ring
    obtain ⟨a1, ha1⟩ := hfix _ hA
    obtain ⟨a2, ha2⟩ := hfix _ hB
    have hx : x = algebraMap F E a1 + algebraMap F E a2 * b := by
      rw [ha1, ha2]
      first
      | (field_simp; ring)
      | field_simp
      | ring
    rw [hx]
    exact add_mem (IntermediateField.algebraMap_mem _ a1)
      (mul_mem (IntermediateField.algebraMap_mem _ a2) (IntermediateField.mem_adjoin_simple_self F b))
  have hr' : Polynomial.aeval r (minpoly F (IntermediateField.adjoin.powerBasis hint).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, ← hmin]
    simp [hr]
  exact ⟨((IntermediateField.adjoin.powerBasis hint).lift r hr').comp
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm.toAlgHom⟩
end Formalism.BasicNotions.Examples₂
