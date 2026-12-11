-- Prove2me | solution 1 for GlobalTheory.FieldPair.AdjModel.eq_of_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:00:52.217351+00:00
-- url     : https://prove2.me/submissions/13b3a47f-d651-4c5f-b5b4-13d59649f3c9

import Mathlib
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_7b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormNonneg
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFreeGenOfFormallyEtale
import Theorems.hex_f7.hex_00.Thm_GlobalTheory_FieldPair_AdjModel_mem_maximalIdeal_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff
import Theorems.hex_15.hex_af.Thm_GlobalTheory_FieldPair_Place_ring_ne_top
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_1c.hex_02.Thm_GlobalTheory_HeightUnique_exists_right_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TopForm
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.AdjModel
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.AdjModel
theorem _root_.solution {Q : Subring K} (hQ : IsLocModel c Q) {t u : Q} {S E : Place c}
    (hu : ¬ IsUnit u) (hu0 : (u : K) ≠ 0) (hd : ringKrullDim Q = 2) (hp : Prime t)
    (hS : S.IsPrimeOf Q) (ht : S.ord (t : K) = 1) (hE : E.Contains Q)
    (h1 : E.ord (t : K) ≠ 0) (h2 : E.ord (u : K) = 0) : E = S := by
  haveI := hQ.isLocalRing
  have ht0 : (t : K) ≠ 0 := fun e => hp.ne_zero (Subtype.ext e)
  let p : Ideal Q := (IsLocalRing.maximalIdeal E.ring).comap (incl hE)
  haveI hpp : p.IsPrime := Ideal.comap_isPrime _ _
  haveI hp1 : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have l1 : Ideal.span {t} ≤ p := Ideal.span_le.2 (by
    rintro _ h
    rw [h]
    exact (mem_maximalIdeal_iff E (incl hE t) ht0).2 h1)
  have l2 : p < IsLocalRing.maximalIdeal Q :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpp.ne_top) fun e =>
      (mem_maximalIdeal_iff E (incl hE u) hu0).1 (show u ∈ p from e ▸ hu) h2
  have l0 : (⊥ : Ideal Q) < Ideal.span {t} :=
    bot_lt_iff_ne_bot.2 fun e => hp.ne_zero (Ideal.span_singleton_eq_bot.1 e)
  have e1 : Ideal.span {t} = p := by
    by_contra hne
    have l1' := lt_of_le_of_ne l1 hne
    let s : LTSeries (PrimeSpectrum Q) := LTSeries.mk 3
      ![⟨⊥, inferInstance⟩, ⟨Ideal.span {t}, hp1⟩, ⟨p, hpp⟩,
        ⟨IsLocalRing.maximalIdeal Q, inferInstance⟩]
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        exacts [l0, l1', l2])
    have := Order.LTSeries.length_le_krullDim s
    change ((3 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Q at this
    rw [hd] at this
    exact absurd this (by decide)
  refine Place.ext (ValuationSubring.eq_of_le_of_ne_top S.ring (fun f hf => ?_) E.ring_ne_top).symm
  obtain ⟨a, ha, b, hb, hb0, hbo, e⟩ := hS.2 f hf
  have hbp : (⟨b, hb⟩ : Q) ∉ p := fun h => by
    rw [← e1] at h
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 h
    have hd' : b = t * d := congrArg Subtype.val hd
    have hd0 : (d : K) ≠ 0 := fun h => hb0 (by rw [hd', h, mul_zero])
    have := (S.ord_nonneg_iff hd0).2 (hS.1 _ d.2)
    rw [hd', S.ord_mul ht0 hd0] at hbo
    omega
  have hu : IsUnit (incl hE ⟨b, hb⟩) := by
    by_contra hn
    exact hbp hn
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have hg' : b * (g : K) = 1 := congrArg (fun z : E.ring => (z : K)) hg
  have : f = a * g := by rw [← e, mul_assoc, hg', mul_one]
  rw [this]
  exact E.ring.mul_mem _ _ (hE a ha) g.2
end GlobalTheory.FieldPair.AdjModel
