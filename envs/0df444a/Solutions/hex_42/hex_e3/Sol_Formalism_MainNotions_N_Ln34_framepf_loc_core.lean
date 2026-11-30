-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_loc_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:16.309575+00:00
-- url     : https://prove2.me/submissions/26ab1e56-c549-48c8-b16d-f0bbad22bb99

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_e2.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLocC
import Theorems.hex_08.hex_62.Thm_Formalism_MainNotions_N_Ln34_framepf_serC_neg
import Theorems.hex_fe.hex_aa.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_serC
import Theorems.hex_fa.hex_32.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_congr
import Theorems.hex_e2.hex_d8.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_zero
import Theorems.hex_b9.hex_5c.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_sum
import Theorems.hex_6f.hex_ec.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_cancel
import Theorems.hex_7f.hex_a1.Thm_Formalism_MainNotions_N_Ln34_framepf_levB_neg
import Theorems.hex_eb.hex_7c.Thm_Formalism_MainNotions_N_Ln34_framepf_Qpow_mem
import Theorems.hex_88.hex_86.Thm_Formalism_MainNotions_N_Ln34_framepf_span_vanish
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4c.hex_a1.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_levN_eq_serMul
import Theorems.hex_ae.hex_51.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_lev_letE
import Theorems.hex_5c.hex_9e.Thm_Formalism_MainNotions_N_Ln34_framepf_coeff_pow_lt
import Theorems.hex_81.hex_9f.Thm_Formalism_MainNotions_N_Ln34_framepf_coeff_pow_self
import Theorems.hex_90.hex_ea.Thm_Formalism_MainNotions_N_Ln34_framepf_levN_phi
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (Ct : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O)
include Ct
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hc : IsCrys PD T.ρ) (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (hQ0 : PowerSeries.constantCoeff (W.lev c ζ W.Q) = 0)
    (hQ1 : PowerSeries.coeff 1 (W.lev c ζ W.Q) ≠ 0)
    (hneg : ∀ (x : ↥(W.N T)) (k : ℤ), k < 0 → W.levN T (c - 1) 1 x k = 0) (R : ℕ) {m : ℕ}
    (a : Fin m → LetA O n) (h : Fin m → ↥(W.N T))
    (hmid : ∀ j (r : ℤ), 1 ≤ r → r < R → Ct.levB T (c - 1) 1 (h j) r = 0)
    (g : LetA O n) (hg : ∀ j < R, PowerSeries.coeff j (W.lev c ζ g) = 0) (p : W.DD T)
    (hp : p ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T)))) (u : W.DD T)
    (hu : u = ∑ j, ((letE c : LetA O n) * a j) • W.φD T (h j : W.DD T) + g • p)
    (k : ℕ) (hk : W.Q ^ k • u ∈ W.N T) (i : ℤ) (hi : i < k + R) :
    W.levN T c ζ ⟨_, hk⟩ i =
      ∑ j, serC (W.lev c ζ (W.Q ^ k) * W.lev c ζ (a j)) (valAt W T c ζ (h j : W.DD T)) i := by
  obtain ⟨m₀, hm₀⟩ := framepf_span_vanish Ct T hc c ζ hζ hQ0 hneg hp
  choose e he using fun j => W.N_φ T (h j : W.DD T) (h j).2
  set d : ℕ := m₀ + ∑ j, e j with hd
  obtain ⟨hpN, hp0⟩ := hm₀ (d + k) (by omega)
  have hj : ∀ j, W.Q ^ (d + k) • W.φD T (h j : W.DD T) ∈ W.N T := fun j =>
    framepf_Qpow_mem T (he j) (by
      have := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega)
  have heq : W.Q ^ d • (⟨_, hk⟩ : ↥(W.N T)) =
      ∑ j, ((letE c : LetA O n) * a j) • (⟨_, hj j⟩ : ↥(W.N T)) + g • ⟨_, hpN⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sum]
    rw [smul_smul, ← pow_add, hu, smul_add, Finset.smul_sum, smul_comm _ g]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  obtain ⟨m₁, hm₁⟩ := W.levN_supp T c ζ ⟨_, hk⟩
  refine framepf_serMul_cancel (W.lev c ζ (W.Q ^ d)) d
    (fun j hj => by rw [map_pow]; exact framepf_coeff_pow_lt _ hQ0 _ _ hj)
    (by rw [map_pow, framepf_coeff_pow_self _ hQ0]; exact pow_ne_zero _ hQ1)
    (W.levN T c ζ ⟨_, hk⟩)
    (fun i => ∑ j, serC (W.lev c ζ (W.Q ^ k) * W.lev c ζ (a j)) (valAt W T c ζ (h j : W.DD T)) i)
    (min m₁ 0) (fun r hr => hm₁ r (by omega))
    (fun r hr => Finset.sum_eq_zero fun j _ => framepf_serC_neg _ _ _ (by omega)) (k + R)
    (fun r hr => ?_) i hi
  rw [← ModelFPf.levN_eq_serMul, heq, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    framepf_serMul_sum, ModelFPf.levN_eq_serMul W T c ζ g,
    framepf_serMul_congr _ R hg _ (fun _ => 0) ((d + k : ℕ) : ℤ) hp0 r (by push_cast; omega),
    framepf_serMul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ModelFPf.levN_eq_serMul, framepf_serMul_congr _ 0 (fun j hj => by omega) _
    (serC (W.lev c ζ (W.Q ^ (d + k))) (valAt W T c ζ (h j : W.DD T))) (((d + k : ℕ) : ℤ) + R)
    (fun s hs => framepf_levN_phi Ct T hc c ζ ⟨1, by simpa using hζ⟩ hζ.pow_eq_one hQ0 hQ1 (h j)
      (d + k) R (hj j) (framepf_levB_neg Ct T (c - 1) hneg _) (hmid j) s hs) r (by push_cast; omega),
    framepf_serMul_serC, map_mul, ModelFPf.lev_letE, pow_add, map_mul]
  congr 1
  ring
end Formalism.MainNotions.N.Ln34
