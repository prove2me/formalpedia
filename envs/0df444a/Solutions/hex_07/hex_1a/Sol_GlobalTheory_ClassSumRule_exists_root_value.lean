-- Prove2me | solution 1 for GlobalTheory.ClassSumRule.exists_root_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:58:03.379595+00:00
-- url     : https://prove2.me/submissions/bef7d34a-b77f-466d-b63f-aff78dceb2a0

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DatEqOfPhiHat
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitCOfCXiAt
import Definitions.hex_00.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmulEntry
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_DetRootCong_exists_idele
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_06.hex_18.Thm_GlobalTheory_GeoLevel_char_finUnit
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_GeoLevel_exists_half_elements
import Theorems.hex_25.hex_83.Thm_GlobalTheory_GeoLevel_exists_root_half
import Theorems.hex_6b.hex_95.Thm_GlobalTheory_GeoLevel_isDetRoot_of_fin
import Theorems.hex_ec.hex_83.Thm_GlobalTheory_GeoLevel_map_coe_sum
import Theorems.hex_41.hex_f9.Thm_GlobalTheory_GeoLevel_resS_sum_left
import Theorems.hex_32.hex_3b.Thm_GlobalTheory_GeoLevel_resS_sum_right
import Theorems.hex_1c.hex_a2.Thm_GlobalTheory_GeoLevel_swap_int
import Theorems.hex_ed.hex_ad.Thm_GlobalTheory_GeoLevel_unswap_swap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_RecDict_det_finHom_norm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ClassSumRule
open GlobalTheory.LevelActionPinned GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ClassSumRule
theorem _root_.solution {T0 : Type} {L : LevCh D T0} {μ0 : T0} (hL : L.Is μ0) (t : T0) {V : HSp D}
    {u : GA D V} (hu : u ∈ GfC V)
    (U : Formalism.L2.Herm.intAf D.host.F D.host.E) (hU : unswap D U = (finHom V u).1.det) {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (l : Level H)
    (hQ : ∀ P ∈ L.Q t, l.Mb ≤ P.asIdeal) (v : ∀ P : L.Q t, (kP P.1)ˣ)
    (hv : ∀ P : L.Q t, (v P : kP P.1) = resS D.host.F P.1 U) :
    ∃ x, IsDetRoot V u x ∧ ((L.xi t x : Circle) : ℂ) = ∏ P : L.Q t, ((L.xiR t P.1 (v P) : ℂˣ) : ℂ) := by
  have hM : (l.M : 𝓞 D.host.E) ∈ l.Mb := Ideal.mul_le_left (l.prod.ge (Ideal.mem_span_singleton_self _))
  have hMb : l.Mb ≠ 0 := fun e => by
    rw [e, Ideal.zero_eq_bot, Ideal.mem_bot, Nat.cast_eq_zero] at hM
    have := l.three_le
    omega
  obtain ⟨a, b, s, s', hb, hs, hs', hin, -⟩ := exists_half_elements l (Ideal.finite_factors hMb).toFinset fun P => by
    rw [Set.Finite.mem_toFinset]
    exact Ideal.dvd_iff_le
  replace hin : ∀ P ∈ L.Q t, a ∈ P.asIdeal ∧ (l.M : 𝓞 D.host.E) ∈ P.asIdeal := fun P hP =>
    hin P ((Set.Finite.mem_toFinset _).2 (Ideal.dvd_iff_le.2 (hQ P hP)))
  generalize l.M = m at hs hs' hin
  obtain ⟨z, z', hz, hz', hzz, hroot, p, hp, hzp⟩ := exists_root_half m U a b s s' hb hs hs'
    (by rw [hU]; exact GlobalTheory.RecDict.det_finHom_norm V u)
  obtain ⟨x, hx1, hx2, hx3⟩ := GlobalTheory.DetRootCong.exists_idele D z z' hzz
  refine ⟨x, isDetRoot_of_fin hu hx1 (by rw [hx2, ← hU]; exact hroot), ?_⟩
  let p' : Formalism.L2.Herm.intAf D.host.F D.host.E := ⟨Lev.swapAE D p, swap_int hp⟩
  refine char_finUnit (hL.xi t) (hL.xi_tame t) (L.Q t) (L.xiR t) (hL.xiR t) ⟨hx1, hx2 ▸ hz, hx3 ▸ hz'⟩
    (oToS _ _ a + oToS _ _ b * U + oToS _ _ m * p') ?_ _ (fun P => ?_) fun P hP => ?_
  · rw [hx2, hzp, ← unswap_swap p]
    exact map_coe_sum _ (unswap D) _ _ U _ p' m (map_natCast _ m)
  · exact (hv P).trans (resS_sum_left P.1 U p' hs (hin P.1 P.2).2 (hin P.1 P.2).1).symm
  · by_cases hun : (L.xiH t).UnrAt P
    · exact Or.inl hun
    obtain ⟨P', hP', hc⟩ := ((hL.Q_ram t P).1 hun).resolve_left hP
    obtain ⟨b', hb', eb⟩ := hc a (hin P' hP').1
    obtain ⟨m', hm', em⟩ := hc _ (hin P' hP').2
    obtain rfl : b' = b := RingOfIntegers.ext (eb.trans hb.symm)
    obtain rfl : m' = (m : 𝓞 D.host.E) := RingOfIntegers.ext (by
      rw [em]
      change star ((m : 𝓞 D.host.E) : D.host.E) = ((m : 𝓞 D.host.E) : D.host.E)
      rw [show ((m : 𝓞 D.host.E) : D.host.E) = (m : D.host.E) from
        map_natCast (algebraMap (𝓞 D.host.E) D.host.E) m, star_natCast])
    exact Or.inr (resS_sum_right P U p' hs hm' hb')
end GlobalTheory.ClassSumRule
