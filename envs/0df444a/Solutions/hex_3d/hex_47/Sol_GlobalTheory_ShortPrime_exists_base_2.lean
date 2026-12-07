-- Prove2me | solution 2 for GlobalTheory.ShortPrime.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:03:15.283309+00:00
-- url     : https://prove2.me/submissions/77057efb-412d-4858-b3bc-c032668d7b09

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_67.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TorsionIsotropicCommutatorPairing
import Definitions.hex_30.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsAdaptedSimilitudeDataAtPrimeStatement
import Definitions.hex_47.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullbackStatement
import Definitions.hex_98.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernelStatement
import Definitions.hex_a3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardPrimaryTorsionTuplesKilledByMatrixStatement
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Definitions.hex_e2.hex_38.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslateMulOfCoprimeOrdersStatement
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_22.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemRangeOfIsIntegral
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_87.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsotropicGroupPrimaryDecompositionStatement
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortValueBoundOfCoprime
import Theorems.hex_36.hex_9b.Thm_GlobalTheory_ShortPrime_Un_pow
import Theorems.hex_49.hex_71.Thm_GlobalTheory_ShortPrime_comp_act_nat
import Theorems.hex_42.hex_c6.Thm_GlobalTheory_ShortPrime_nat_mul_bar
import Theorems.hex_11.hex_8d.Thm_GlobalTheory_ShortPrime_moves_comm
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_54.hex_af.Thm_GlobalTheory_CoreTrace_Rel_symm
import Theorems.hex_5d.hex_b1.Thm_GlobalTheory_CoreTrace_Rel_trans
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_LatticeIndex_HasMax_pow
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_82.hex_27.Thm_GlobalTheory_PlaceInt_TrKappa_IsExp_pow
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_PlaceInt_moves_of_pulls
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5a.hex_ea.Thm_GlobalTheory_T_symmetricTranslate_mul_of_coprime_orders
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a6.hex_78.Thm_GlobalTheory_TransUnit_LiftLaws_pull
import Theorems.hex_77.hex_73.Thm_GlobalTheory_existsUnique_moves
import Theorems.hex_b8.hex_50.Thm_GlobalTheory_existsUnique_pulls
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7b.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_H1_ClosedPointWeilPower_comp_act_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShortPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X}
namespace GlobalTheory.ShortPrime
theorem _root_.solution {N ℓ m m' : ℕ} (hN : Odd N) (s : SecN Xo x 1) (a' t : ptO Xo x ⟶ Xo.univ.t.G)
    (ha' : a' ^ (N ^ 2) = 1) (ht : t ^ (N ^ 2) = 1) (hm : Nat.Coprime m ℓ) (hm' : Nat.Coprime m' ℓ)
    (ham : a' ^ m = 1) (htm : t ^ m' = 1) :
    ∃ F₀ : SecN Xo x (N ^ 2), Reach Xo s (N ^ 2) F₀ ∧
      (∀ u : ptO Xo x ⟶ Xo.univ.t.G, (∃ j : ℕ, u ^ (ℓ ^ j) = 1) → u ^ N = 1 → Moves Xo u F₀ F₀) ∧
      ∀ (a : ptO Xo x ⟶ Xo.univ.t.G) F, (∃ j : ℕ, a ^ (ℓ ^ j) = 1) → a ^ (N ^ 2) = 1 →
        IsUUOver Xo.univ.t.G Xo.univ.t.PP N s (a * a') t F → Moves Xo a F₀ (sqN Xo N F) := by
  have hN2 : Odd (N ^ 2) := hN.pow
  obtain ⟨G₀, hG₀, hG₀u⟩ := GlobalTheory.existsUnique_pulls E H Dw l Xo S x (N : 𝓞 E) (N ^ 2) 1 (N ^ 2) (nat_mul_bar N)
    (Nat.one_mul _).symm s
  obtain ⟨F₁, hF₁, -⟩ := (GlobalTheory.existsUnique_moves E H Dw l Xo S x (N ^ 2) hN2 a' ha' G₀).1
  obtain ⟨F₀, hF₀, -⟩ := (GlobalTheory.existsUnique_moves E H Dw l Xo S x (N ^ 2) hN2 t ht F₁).1
  refine ⟨F₀, ?_, fun u hu huN => ?_, fun a F ha haN hF => ?_⟩
  · exact .move _ _ _ _ (.move _ _ _ _ (.pull 1 (N ^ 2) (N ^ 2) (N : 𝓞 E) s G₀ .base (Or.inl rfl) hN2
      (nat_mul_bar N) (Nat.one_mul _).symm hG₀) hF₁) hF₀
  · have hu2 : u ^ (N ^ 2) = 1 := by rw [pow_two, pow_mul, huN, one_pow]
    have h0 : Moves Xo u G₀ G₀ := moves_of_pulls E H Dw l Xo S x (N : 𝓞 E) (N ^ 2) 1 (N ^ 2) (nat_mul_bar N)
      (Nat.one_mul _).symm hN2 1 u ((comp_act_nat Xo u N).trans huN) hu2 s s G₀ G₀
      (GlobalTheory.existsUnique_moves E H Dw l Xo S x 1 odd_one 1 (one_pow _) s).2 hG₀ hG₀
    exact moves_comm Xo hN2 hu2 ht hm' hu htm (moves_comm Xo hN2 hu2 ha' hm hu ham h0 hF₁ hF₁) hF₀ hF₀
  · obtain ⟨G, F₂, hG, h2, h3⟩ := ((uu_through_moves E H Dw l Xo S x N hN s).1 (a * a') t F
      (by rw [mul_pow, haN, ha', _root_.one_mul]) ht).1 hF
    obtain rfl := hG₀u G hG
    obtain ⟨j, hj⟩ := ha
    have h4 := (GlobalTheory.T.symmetricTranslate_mul_of_coprime_orders E H Dw l Xo S x _ hN2 a a' (ℓ ^ j) m haN ha' (hm.pow_right j).symm hj ham
      G F₁ F₂ hF₁).2 h2
    exact moves_comm Xo hN2 haN ht hm' ⟨j, hj⟩ htm h4 hF₀ h3
end GlobalTheory.ShortPrime
