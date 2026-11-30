-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.trans_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:23.349245+00:00
-- url     : https://prove2.me/submissions/a7330028-f462-4de5-b1fe-07e6f849873b

import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_49.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInIInPNPowSmulSubMap
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Theorems.hex_6b.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_eq_unit
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_e4.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_resc
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_9c.hex_28.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_rescale
import Theorems.hex_77.hex_b3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_unique
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_9e.hex_49.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A__a7db08d03ea4
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (c : ZMod n)
    (δ : W.Gam) (hδ : δ ∈ W.DelF) (ζ ζ' : LL) (χ : LL) (hχ0 : χ ≠ 0)
    (hΔN : ∀ (x : ↥(W.N T)) (hx : W.γD T δ x ∈ W.N T) (k : ℤ),
      W.levN T c ζ ⟨W.γD T δ x, hx⟩ k = χ ^ k • W.levN T c ζ' x k)
    (hΔA : ∀ f : LetA O n, W.lev c ζ (W.γA δ f) = PowerSeries.rescale χ (W.lev c ζ' f))
    {w : W.DD T} (hwΔ : W.γD T δ w = w) {K : ℕ} (hK : W.Q ^ K • w ∈ W.N T)
    (u u' : PowerSeries LL) (hu : W.lev c ζ W.q = X * u) (hu' : W.lev c ζ' W.q = X * u')
    (hu0 : constantCoeff u ≠ 0)
    {dz dz' : ℤ → T.V ⊗[Qp] BdR} (hdz : ∃ m, LB m dz) (hdz' : ∃ m, LB m dz')
    (ez : W.levN T c ζ ⟨W.Q ^ K • w, hK⟩ = smulS ((X * u) ^ K) dz)
    (ez' : W.levN T c ζ' ⟨W.Q ^ K • w, hK⟩ = smulS ((X * u') ^ K) dz') :
    dz = resc χ dz' := by
  obtain ⟨m, hm⟩ := hdz
  obtain ⟨m', hm'⟩ := hdz'
  have hQ : W.Q = W.q := Q_eq_q W hs
  obtain ⟨U, hU⟩ := qp_eq_unit W hs hR
  have hxeq : Formalism.MainNotions.LiftingTheory.qp W ^ K • w = (U : LetA O n) ^ K • (W.Q ^ K • w) := by
    rw [hU, mul_pow, mul_smul]
  have hxN : Formalism.MainNotions.LiftingTheory.qp W ^ K • w ∈ W.N T := by
    rw [hxeq]; exact (W.N T).smul_mem _ hK
  have hxΔ : W.γD T δ (Formalism.MainNotions.LiftingTheory.qp W ^ K • w) = Formalism.MainNotions.LiftingTheory.qp W ^ K • w := by
    rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA', map_pow, (qp_mem_AΔ W hR) δ hδ, hwΔ]
  set x : ↥(W.N T) := ⟨Formalism.MainNotions.LiftingTheory.qp W ^ K • w, hxN⟩ with hxdef
  have hγx : W.γD T δ (x : W.DD T) ∈ W.N T := by rw [hxdef]; simp only; rw [hxΔ]; exact hxN
  have h1 : W.levN T c ζ x = resc χ (W.levN T c ζ' x) := by
    funext k
    simp only [resc]
    have hxx : (⟨W.γD T δ (x : W.DD T), hγx⟩ : ↥(W.N T)) = x := Subtype.ext hxΔ
    rw [← hΔN x hγx k, hxx]
  have hsplit : x = (U : LetA O n) ^ K • (⟨W.Q ^ K • w, hK⟩ : ↥(W.N T)) := Subtype.ext hxeq
  have h2 : ∀ (z : LL) (uz : PowerSeries LL) (dd : ℤ → T.V ⊗[Qp] BdR) (mm : ℤ), LB mm dd →
      W.levN T c z ⟨W.Q ^ K • w, hK⟩ = smulS ((X * uz) ^ K) dd →
      W.levN T c z x = smulS ((W.lev c z (U : LetA O n) * (X * uz)) ^ K) dd := by
    intro z uz dd mm hdd e
    rw [hsplit]
    have this : W.levN T c z ((U : LetA O n) ^ K • (⟨W.Q ^ K • w, hK⟩ : ↥(W.N T))) =
        smulS (W.lev c z ((U : LetA O n) ^ K)) (W.levN T c z ⟨W.Q ^ K • w, hK⟩) :=
      funext fun k => W.levN_smul T c z ((U : LetA O n) ^ K) ⟨W.Q ^ K • w, hK⟩ k
    rw [this, e, ← smulS_mul hdd, map_pow, ← mul_pow]
  have hz := h2 ζ u dz m hm ez
  have hz' := h2 ζ' u' dz' m' hm' ez'
  have hresc : PowerSeries.rescale χ (W.lev c ζ' (U : LetA O n) * (X * u')) =
      W.lev c ζ (U : LetA O n) * (X * u) := by
    have e1 : W.lev c ζ' (U : LetA O n) * (X * u') = W.lev c ζ' (Formalism.MainNotions.LiftingTheory.qp W) := by
      rw [hU, map_mul, hQ, hu']
    have e2 : W.lev c ζ (U : LetA O n) * (X * u) = W.lev c ζ (Formalism.MainNotions.LiftingTheory.qp W) := by
      rw [hU, map_mul, hQ, hu]
    rw [e1, e2, ← hΔA, (qp_mem_AΔ W hR) δ hδ]
  rw [h1, hz', ← smulS_rescale hm' χ hχ0, map_pow, hresc] at hz
  have hUc : constantCoeff (W.lev c ζ (U : LetA O n) * u) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hu0
    have hu1 : IsUnit (W.lev c ζ (U : LetA O n)) := (Units.isUnit U).map _
    exact (PowerSeries.isUnit_iff_constantCoeff.1 hu1).ne_zero
  have e3 : W.lev c ζ (U : LetA O n) * (X * u) = X * (W.lev c ζ (U : LetA O n) * u) := by ring
  rw [e3] at hz
  exact div_unique (m := min m m') (LB_mono hm (min_le_left _ _))
    (LB_mono (LB_resc hm' χ) (min_le_right _ _)) _ hUc K hz.symm
end Formalism.MainNotions.N.Pv.LocalLengthBound
