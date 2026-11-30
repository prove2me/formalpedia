-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.reconstruct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:18.074928+00:00
-- url     : https://prove2.me/submissions/f5a17bbf-060f-4710-9e30-0aeaaaac0c2a

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Theorems.hex_5f.hex_fd.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__D_smulA_f36fb5a3786a
import Theorems.hex_d4.hex_36.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_sum__A_mem_1c37d4bd46a0
import Theorems.hex_01.hex_b7.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_sum__D_eq_15af39f9727d
import Theorems.hex_20.hex_c7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_letE_mul_self
import Theorems.hex_9f.hex_06.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__A_letE_d55449db49dd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) (hπ : W.π₀ ∈ W.AΔ)
    (w : (LetA O n)ˣ) (hw : W.q = (w : LetA O n) * Formalism.MainNotions.LiftingTheory.qp W)
    (κ : O) (hκ : κ * (W.DelF.card : O) = 1)
    {r : ℕ} (bb : Fin r → W.DD T) (hbΔ : ∀ a, bb a ∈ W.NΔ T)
    (x : W.DD T) (hx : x ∈ NDl W T i) (g : Fin r → LetA O n)
    (hg : ∑ a, g a • W.φD T ((letE (i - 1) : LetA O n) • bb a) = x) (b : ℕ) (h : Fin r → PowerSeries O)
    (hh : ∀ a, g a i = W.q₀ ^ b * h a) :
    x ∈ (PhiPullΔ W T i).map ((Formalism.MainNotions.LiftingTheory.qp W ^ b) • (LinearMap.id : W.DD T →ₗ[O] W.DD T)) := by
  have hx' : x ∈ W.N T ∧ ((letE i : LetA O n) • x = x ∧ ∀ δ ∈ W.DelF, W.γD T δ x = x) := hx
  obtain ⟨-, hxe, hxΔ⟩ := hx'
  have hb : ∀ a, bb a ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ (bb a) = bb a := hbΔ
  have hqpΔ : ∀ δ ∈ W.DelF, W.γA δ (Formalism.MainNotions.LiftingTheory.qp W) = Formalism.MainNotions.LiftingTheory.qp W := by
    have hqp : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := by
      unfold Formalism.MainNotions.LiftingTheory.qp
      exact W.AΔ.add_mem hπ (W.AΔ.natCast_mem _)
    exact hqp
  have hzN : ∀ a, (letE (i - 1) : LetA O n) • bb a ∈ NDl W T (i - 1) := by
    intro a
    show _ ∈ W.N T ∧ ((letE (i - 1) : LetA O n) • ((letE (i - 1) : LetA O n) • bb a) =
      (letE (i - 1) : LetA O n) • bb a ∧ ∀ δ ∈ W.DelF, W.γD T δ ((letE (i - 1) : LetA O n) • bb a) =
      (letE (i - 1) : LetA O n) • bb a)
    refine ⟨(W.N T).smul_mem _ (hb a).1, ?_, fun δ hδ => ?_⟩
    · rw [smul_smul, letE_mul_self]
    · rw [γD_smulA W T, γA_letE W, (hb a).2 δ hδ]
  obtain ⟨c, hc⟩ : ∃ c : Fin r → LetA O n,
      ∀ a, c a = (w : LetA O n) ^ b * ((letE i : LetA O n) * (fun _ => h a : LetA O n)) :=
    ⟨_, fun a => rfl⟩
  have hcoef : ∀ a, (letE i : LetA O n) * g a = Formalism.MainNotions.LiftingTheory.qp W ^ b * c a := by
    intro a
    rw [hc a, ← mul_assoc (Formalism.MainNotions.LiftingTheory.qp W ^ b), ← mul_pow, mul_comm (Formalism.MainNotions.LiftingTheory.qp W), ← hw]
    unfold LocWach.q
    funext j
    simp only [Pi.mul_apply, Pi.pow_apply, letE, Pi.single_apply]
    split_ifs with hj
    · subst hj
      rw [hh a]
      ring
    · simp
  have hxy : x = Formalism.MainNotions.LiftingTheory.qp W ^ b • ∑ a, c a • W.φD T ((letE (i - 1) : LetA O n) • bb a) := by
    rw [← hxe, ← hg, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [smul_smul, smul_smul, hcoef a]
  have hγ : ∀ δ ∈ W.DelF, W.γD T δ x =
      Formalism.MainNotions.LiftingTheory.qp W ^ b • ∑ a, W.γA δ (c a) • W.φD T ((letE (i - 1) : LetA O n) • bb a) := by
    intro δ hδ
    rw [hxy, γD_smulA W T, map_pow, hqpΔ δ hδ, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [γD_smulA W T, ← W.φγ_comm, γD_smulA W T, γA_letE W, (hb a).2 δ hδ]
  have hxavg : x = κ • ∑ δ ∈ W.DelF, W.γD T δ x := by
    rw [sum_γD_eq W T x hxΔ, ← Nat.cast_smul_eq_nsmul O, smul_smul, hκ, one_smul]
  have hx2 : x = Formalism.MainNotions.LiftingTheory.qp W ^ b • ∑ a, (κ • ∑ δ ∈ W.DelF, W.γA δ (c a)) •
      W.φD T ((letE (i - 1) : LetA O n) • bb a) := by
    rw [hxavg, Finset.sum_congr rfl hγ, ← Finset.smul_sum, smul_comm κ, Finset.sum_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_smul, smul_assoc]
  refine Submodule.mem_map.mpr ⟨∑ a, (κ • ∑ δ ∈ W.DelF, W.γA δ (c a)) •
      W.φD T ((letE (i - 1) : LetA O n) • bb a), ?_, ?_⟩
  · show _ ∈ Submodule.span O {y | ∃ a ∈ W.AΔ, ∃ x ∈ NDl W T (i - 1), y = a • (W.φD T) x}
    exact Submodule.sum_mem _ (fun a _ =>
      Submodule.subset_span ⟨_, W.AΔ.smul_mem (sum_γA_mem W (c a)) κ, _, hzN a, rfl⟩)
  · rw [LinearMap.smul_apply, LinearMap.id_apply, ← hx2]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
