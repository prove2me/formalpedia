-- Prove2me | Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:20:49.913161+00:00
-- url     : https://prove2.me/theorems/9788f01c-1dd6-546d-82b4-d469c4ab5154
-- title:
--   Hasse Mem HK
-- statement:
--   Definitions and structural lemmas for Hasse Mem HK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/HasseMemHK.lean

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_d9.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenPiU
import Definitions.hex_c0.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_FkFilt
import Definitions.hex_e8.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGenerators
import Definitions.hex_bc.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanLeBound
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_45.hex_84.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_HK
import Theorems.hex_1e.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_eq_zero_iff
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
import Theorems.hex_66.hex_a9.Thm_hasse_presentation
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace PoleLengthBounds
section Gr
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
abbrev JK (k : ℕ) : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF) :=
  Jid X la G.w ^ k • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF))
abbrev JKo (k : ℕ) : Submodule (Op X la G.N) ↥(HK X la G.w wF) := (JK G la k).restrictScalars (Op X la G.N)
theorem bcol_sum {N : ℕ} (jj : Fin N) (α : Fin (WeightFamilies.dimY D j) → ℕ) :
    ((bcol (D := D) (j := j) jj α).sum fun _ n => n) = ∑ i, α i := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [bcol, Fintype.sum_prod_type, Fin.sum_univ_succ]
theorem smulOp_HK (o : Op X la G.N) (x : ↥(HK X la G.w wF)) :
    o • x = (algebraMap (Op X la G.N) (Kp X la G.N) o) • x := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, algebraMap_smul]
def toWKo (a : ℕ) : ↥(HK X la G.w wF) →ₗ[Op X la G.N] WK X la G.w wF a where
  toFun := toWK X la G.w wF a
  map_add' := map_add _
  map_smul' o x := by
    rw [smulOp_HK, LinearMap.map_smul_of_tower]
    rfl
theorem hasse_mem_HK (β : Idx D j G.N →₀ ℕ) (x : ↥(HK X la G.w wF)) :
    hasse X la G.w β (x : Lw X la G.w) ∈ HK X la G.w wF :=
  (mem_HK X la G.w).2 (hasse_presentation X la G.w wF β _ ((mem_HK X la G.w).1 x.2))
def dH (β : Idx D j G.N →₀ ℕ) : ↥(HK X la G.w wF) →+ SectionSheafQuotient X la G.w wF where
  toFun x := toA0K X la G.w wF ⟨hasse X la G.w β (x : Lw X la G.w), hasse_mem_HK G la β x⟩
  map_zero' := by
    rw [← (toA0K X la G.w wF).map_zero]
    congr 1
    apply Subtype.ext
    exact (hasse X la G.w β).map_zero
  map_add' x y := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    exact (hasse X la G.w β).map_add _ _
def vals (k : ℕ) : ↥(HK X la G.w wF) →+ Vg G la :=
  AddMonoidHom.pi fun p => if p.2 ∈ mon D j k then dH G la (bcol p.1 p.2) else 0
theorem vals_apply (k : ℕ) (x : ↥(HK X la G.w wF)) (p : Fin G.N × (Fin (WeightFamilies.dimY D j) → ℕ)) :
    vals G la k x p = if p.2 ∈ mon D j k then dH G la (bcol p.1 p.2) x else 0 := by
  show (if p.2 ∈ mon D j k then dH G la (bcol p.1 p.2) else 0) x = _
  split_ifs <;> rfl
def Uk (k : ℕ) : (↥(mon D j k) → SectionSheafQuotient X la G.w wF) →ₗ[Op X la G.N] Vg G la where
  toFun b p := if h : p.2 ∈ mon D j k then uC G la p.1 p.2 • b ⟨p.2, h⟩ else 0
  map_add' b b' := by
    funext p
    simp only [Pi.add_apply]
    split_ifs
    · exact smul_add _ _ _
    · exact (add_zero 0).symm
  map_smul' o b := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · exact smul_comm _ _ _
    · exact (smul_zero o).symm
def psi (hHS : HasseSmul) (k : ℕ) : ↥(JKo G la k) →ₗ[Op X la G.N] Vg G la where
  toFun x := vals G la k x
  map_add' x y := by rw [Submodule.coe_add, map_add]
  map_smul' o x := by
    funext p
    rw [RingHom.id_apply, Pi.smul_apply, vals_apply, vals_apply]
    split_ifs with h
    · exact hHS G la k o x x.2 _ (by rw [bcol_sum]; exact Finset.Nat.mem_antidiagonalTuple.1 h) _ _
    · exact (smul_zero o).symm
theorem Fk_eq (T k : ℕ) : Fk G la T k = (JKo G la k).map (toWKo G la (a0 D j T)) := by
  rw [← Submodule.span_eq ((JKo G la k).map (toWKo G la (a0 D j T))), Submodule.map_coe]
  rfl
def tau (T k : ℕ) : ↥(JKo G la k) →ₗ[Op X la G.N] ↥(Fk G la T k) :=
  LinearMap.codRestrict _ ((toWKo G la (a0 D j T)).comp (JKo G la k).subtype) fun x => by
    rw [Fk_eq]; exact Submodule.mem_map_of_mem x.2
theorem tau_surj (T k : ℕ) : Function.Surjective (tau G la T k) := by
  rintro ⟨y, hy⟩
  rw [Fk_eq, Submodule.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, rfl⟩
theorem ker_tau_le (hHS : HasseSmul) (hHV : HasseVan) (T k : ℕ) (hk : k < a0 D j T) :
    LinearMap.ker (tau G la T k) ≤ LinearMap.ker (psi G la hHS k) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have h0 : toWK X la G.w wF (a0 D j T) (x : ↥(HK X la G.w wF)) = 0 := congrArg Subtype.val hx
  rw [toWK_eq_zero_iff] at h0
  funext p
  show vals G la k x p = 0
  rw [vals_apply]
  split_ifs with h
  · exact hHV G la (a0 D j T) x h0 _ (by rw [bcol_sum, Finset.Nat.mem_antidiagonalTuple.1 h]; exact hk) _
  · rfl
def phi (hHS : HasseSmul) (hHV : HasseVan) (T k : ℕ) : ↥(Fk G la T k) →ₗ[Op X la G.N] Vg G la :=
  if hk : k < a0 D j T then
    ((LinearMap.ker (tau G la T k)).liftQ (psi G la hHS k) (ker_tau_le G la hHS hHV T k hk)) ∘ₗ
      ((tau G la T k).quotKerEquivOfSurjective (tau_surj G la T k)).symm.toLinearMap
  else 0
end Gr
end PoleLengthBounds


