-- Prove2me | solution 1 for Formalism.L2.Pj.cuspBC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:49:34.042003+00:00
-- url     : https://prove2.me/submissions/78504ff0-e64f-4cfb-aed9-c4ae7ed952d9

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Theorems.hex_e2.hex_7d.Thm_Formalism_L2_Pj_isBC_regroup
import Theorems.hex_6a.hex_db.Thm_Formalism_L2_Pj_rdU_unfBC
import Theorems.hex_c7.hex_37.Thm_Formalism_L2_Pj_laU_unfBC
import Theorems.hex_41.hex_db.Thm_Formalism_L2_Pj_goodEmb_ext
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
namespace Formalism.L2.Pj
theorem _root_.solution (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (hS : SecBC Xo hle) : CuspBC hle U := by
  classical
  intro a n f' hf'
  rw [mem_cusp] at hf'
  obtain ⟨hsec, hcusp⟩ := hf'
  obtain ⟨m, as, gs, hgs, hBC⟩ := hS a n f' hsec
  letI alg : Algebra c.F c'.F := (incF c c' hle).toAlgebra
  haveI : IsScalarTower ℚ c.F c'.F := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ c'.F), eq_ratCast (algebraMap ℚ c.F), map_ratCast]
  haveI := c'.fin
  haveI : FiniteDimensional c.F c'.F := Module.Finite.of_restrictScalars_finite ℚ c.F c'.F
  let B := Module.finBasis c.F c'.F
  let hs : Fin (Module.finrank c.F c'.F) → Rul Xo c := fun j => ∑ i, (B.repr (as i) j) • gs i
  have hBC' : IsBC hle f' (fun j => B j) hs := isBC_regroup hle rfl hBC B
  refine ⟨_, fun j => B j, hs, fun j => ?_, hBC'⟩
  rw [mem_cusp]
  refine ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgs i), fun σ hσ => ?_⟩
  letI : Algebra c.F ℂ := σ.toAlgebra
  have key : ∀ τ : c'.F →ₐ[c.F] ℂ,
      ∑ i, τ (B i) • rdU (U σ) (hs i) ∈ holSub (U σ).X (laU (U σ) a n) := by
    intro τ
    have hτ : τ.toRingHom.comp (incF c c' hle) = σ := RingHom.ext fun x => τ.commutes x
    have hm : ∑ i, τ.toRingHom (B i) • rdU (U (τ.toRingHom.comp (incF c c' hle))) (hs i) ∈
        holSub (U (τ.toRingHom.comp (incF c c' hle))).X (laU (U (τ.toRingHom.comp (incF c c' hle))) a n) := by
      have := hcusp τ.toRingHom (goodEmb_ext hle hσ hτ)
      rw [rdU_unfBC hle U τ.toRingHom hBC', laU_unfBC] at this
      exact this
    rw [hτ] at hm
    exact hm
  let Bd := (Algebra.traceForm c.F c'.F).dualBasis (traceForm_nondegenerate c.F c'.F) B
  have hinv : rdU (U σ) (hs j) =
      ∑ τ : c'.F →ₐ[c.F] ℂ, τ (Bd j) • ∑ i, τ (B i) • rdU (U σ) (hs i) := by
    have e1 : ∀ τ : c'.F →ₐ[c.F] ℂ, τ (Bd j) • ∑ i, τ (B i) • rdU (U σ) (hs i) =
        ∑ i, τ (Bd j * B i) • rdU (U σ) (hs i) := by
      intro τ
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, map_mul]
    rw [Finset.sum_congr rfl fun τ _ => e1 τ, Finset.sum_comm]
    have e2 : ∀ i, ∑ τ : c'.F →ₐ[c.F] ℂ, τ (Bd j * B i) • rdU (U σ) (hs i) =
        (if i = j then (1 : ℂ) else 0) • rdU (U σ) (hs i) := by
      intro i
      rw [← Finset.sum_smul, ← trace_eq_sum_embeddings (K := c.F) (L := c'.F) (E := ℂ),
        ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => e2 i]
    simp
  rw [hinv]
  exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (key τ)
end Formalism.L2.Pj
