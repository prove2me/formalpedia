-- Prove2me | solution 1 for GlobalTheory.HL.TermSurj.exists_term_of_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:51:04.655618+00:00
-- url     : https://prove2.me/submissions/488619bd-f634-44ee-9c43-ac7f940e98d1

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_50.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdmissibleIntegralFrameOfLocalTermsStatement
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowEqIffMovedLatticeInnerDataEqStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_1e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesRationalWitnessesPhaseStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_36.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometries
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTermOfGlobalTermStrongApprox
import Theorems.hex_f2.hex_6c.Thm_GlobalTheory_HL_TermSurj_term_eq_map
import Theorems.hex_2d.hex_fd.Thm_P2M_GlobalTheory_HL_TermSurj_nlam_inv__f5fb18564ef9
import Theorems.hex_9a.hex_19.Thm_GlobalTheory_HL_TermSurj_nlam_rat
import Theorems.hex_19.hex_79.Thm_GlobalTheory_HL_TermSurj_rel_of_eqv
import Theorems.hex_be.hex_51.Thm_GlobalTheory_HL_TermSurj_grp_mul
import Theorems.hex_c2.hex_dc.Thm_GlobalTheory_HL_TermSurj_grp_inv
import Theorems.hex_d4.hex_ed.Thm_P2M_GlobalTheory_HL_TermSurj_lat_gmap__175ab4c03961
import Theorems.hex_54.hex_4d.Thm_GlobalTheory_HL_TermSurj_lat_inj
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f7.hex_84.Thm_GlobalTheory_FrameAct_isom
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_HL_CoordTerm_lat_inj
import Theorems.hex_71.hex_6f.Thm_GlobalTheory_HL_DatumOf_datOf_term
import Theorems.hex_bd.hex_9a.Thm_GlobalTheory_RatIsomPoint_ratLink_points
import Theorems.hex_52.hex_bd.Thm_GlobalTheory_T_exists_admissible_integralFrame_of_localTerms
import Theorems.hex_c8.hex_92.Thm_GlobalTheory_T_movedTermLattice_isGlobalTerm_phase
import Theorems.hex_5f.hex_93.Thm_GlobalTheory_T_rational_unipotent_groups_lattices_global_coordinates
import Theorems.hex_f3.hex_0b.Thm_GlobalTheory_T_termRow_eq_iff_movedLatticeInnerData_eq
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.TermSurj
namespace GlobalTheory.HL.TermSurj
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → 4 * D.R.rS + 7 ≤ D.R.k → ∀ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (FP : ∀ p : PlF D, LocNG.FPair (locH (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p) D.R.rS), ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → (∀ p, AtBase (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p F00 F'0 (Tu D u) (Tu D u') (FP p) ∧ (FP p).RelG (LocNG.theta (Y.M p))) → ∀ (G : GFrames (placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)) D.R.rS D.R.k) (c : GCoord (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) F00 F'0 FP G), ∀ (t₀ : TauC Y u u') (ρ : ((VS D).V ≃ₗ[D.host.E] (VS D).V)) (U U' : Formalism.L2.SG.PairVal.MatR D), MovesTo F00 F'0 (lf D (X.Fu u)) t₀.frame ρ U U' → ∀ Γ, G.IsTerm (G.datOf (c.lat ρ t₀.lam)) Γ → ∃ (t : TauC Y u u') (n m : ((VS D).V ≃ₗ[D.host.E] (VS D).V)), (Y.tO u u').rowOf t = (Y.tO u u').rowOf t₀ ∧ (n ∈ NRat (lf D (X.Fu u)) ∧ m ∈ NRat (lf D (X.Fu u')) ∧ t.lin = n⁻¹ * t₀.lin * m) ∧ Γ = c.lat (ρ * n) t.lam := by
  intro D X Y u u' hSt hk w F00 F'0 FP hZ hG hAt G c t₀ ρ U U' hMv Γ hΓ
  obtain ⟨hNiff, hN'iff, hlat, hsurj, -, -⟩ :=
    GlobalTheory.T.rational_unipotent_groups_lattices_global_coordinates D X Y u u' hSt hk w F00 F'0 FP hZ hG hAt G c t₀ ρ U U' hMv
  have hT0 := (GlobalTheory.T.movedTermLattice_isGlobalTerm_phase D X Y u u' hSt hk w F00 F'0 FP hZ hG hAt G c t₀ ρ U U' hMv).1
  have ht0 : Formalism.HermitianLatticesTheory.gmap t₀.lin t₀.lam' = t₀.lam := t₀.rep.2.2.2.1
  have e3 : c.lat ρ t₀.lam = c.lat (ρ * t₀.lin) t₀.lam' := by rw [← ht0, lat_gmap']
  obtain ⟨⟨x, hx, hΓx⟩, ⟨x', hx', hΓx'⟩⟩ := term_eq_map G hk hT0 hΓ
  obtain ⟨n, rfl⟩ := hsurj ρ x
  obtain ⟨m, rfl⟩ := hsurj (ρ * t₀.lin) x'
  have hn : n ∈ NRat (lf D (X.Fu u)) := (hNiff n).2 hx
  have hm : m ∈ NRat (lf D (X.Fu u')) := (hN'iff m).2 hx'
  have hΓn : Γ = c.lat (ρ * n) t₀.lam := by rw [hlat, hΓx]
  have hΓm : Γ = c.lat (ρ * t₀.lin * m) t₀.lam' := by rw [hlat, hΓx', e3]
  have hγmap : Formalism.HermitianLatticesTheory.gmap (n⁻¹ * t₀.lin * m) t₀.lam' = t₀.lam := by
    apply lat_inj c (ρ * n)
    rw [lat_gmap', ← hΓn, hΓm]
    congr 1
    group
  have hγiso : n⁻¹ * t₀.lin * m ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    (Formalism.HermitianLatticesTheory.isom _).mul_mem ((Formalism.HermitianLatticesTheory.isom _).mul_mem ((Formalism.HermitianLatticesTheory.isom _).inv_mem hn.1) t₀.rep.2.2.1) hm.1
  have hPD := GlobalTheory.T.exists_admissible_integralFrame_of_localTerms D X Y u u' hSt hk w F00 F'0 FP hZ hG hAt G c t₀ ρ U U' hMv n m hn hm hγmap
    ⟨_, hΓn ▸ hΓ⟩
  obtain ⟨xp, hxp, -⟩ := (GlobalTheory.RatIsomPoint.ratLink_points D X).1 _ hγiso
  let p : GCar X u u' (X.Fu u) (X.Fu u') t₀.lam t₀.lam' := ⟨(xp, n⁻¹ * t₀.lin * m), hxp, hγiso, hγmap, hPD⟩
  let t : TauC Y u u' := ⟨t₀.lam, t₀.mem, t₀.lam', t₀.mem', Quot.mk _ p⟩
  have hq : Relation.EqvGen (GRel X u u' (X.Fu u) (X.Fu u') t₀.lam t₀.lam') (Quot.out (Quot.mk _ p)) p :=
    Quot.eqvGen_exact (Quot.out_eq _)
  obtain ⟨a, ha, b, hb, hab⟩ := rel_of_eqv hq
  have hlin : t.lin = (n * a⁻¹)⁻¹ * t₀.lin * (m * b) := by
    show (Quot.out (Quot.mk _ p)).1.2 = _
    rw [hab]
    show a * (n⁻¹ * t₀.lin * m) * b = _
    group
  have hn₂ : n * a⁻¹ ∈ NRat (lf D (X.Fu u)) := by
    refine (hNiff _).2 ?_
    rw [grp_mul, grp_inv]
    exact G.N.mul_mem hx (G.N.inv_mem ((hNiff a).1 (nlam_rat ha)))
  have hm₂ : m * b ∈ NRat (lf D (X.Fu u')) := by
    refine (hN'iff _).2 ?_
    rw [grp_mul]
    exact G.N'.mul_mem hx' ((hN'iff b).1 (nlam_rat hb))
  have hΓ₂ : Γ = c.lat (ρ * (n * a⁻¹)) t.lam := by
    show Γ = c.lat (ρ * (n * a⁻¹)) t₀.lam
    rw [← mul_assoc, ← lat_gmap', (nlam_inv' ha).1.2, hΓn]
  have hrow := (GlobalTheory.T.termRow_eq_iff_movedLatticeInnerData_eq D X Y u u' hSt hk w F00 F'0 FP hZ hG hAt G c t₀ ρ U U' hMv t (n * a⁻¹) (m * b)
    rfl rfl ⟨hn₂, hm₂, hlin⟩).2 (by
      rw [← hΓ₂]
      funext p
      haveI := ((placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)).loc p).lf
      haveI := ((placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)).loc p).char0
      exact (GlobalTheory.HL.DatumOf.datOf_term (G.S p) (hΓ.2 p)).symm)
  exact ⟨t, n * a⁻¹, m * b, hrow, ⟨hn₂, hm₂, hlin⟩, hΓ₂⟩
end GlobalTheory.HL.TermSurj
