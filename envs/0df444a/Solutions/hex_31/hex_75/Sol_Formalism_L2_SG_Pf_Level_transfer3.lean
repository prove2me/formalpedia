-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Level.transfer3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:22.164545+00:00
-- url     : https://prove2.me/submissions/74bf63d6-2a5b-4427-8141-5cbaba9d0baa

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_59.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelCore
import Definitions.hex_fc.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCore
import Definitions.hex_d7.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdTraceCore
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Level
theorem _root_.solution {R : Type} [CommRing R] (ψ : X.B.I.E →+* R) (ι : (Fin X.B.I.n → X.B.I.E) →+ (Fin X.B.I.n → R))
    (hιs : ∀ (c : X.B.I.E) x, ι (c • x) = ψ c • ι x)
    (hR : (Fin X.B.I.n → R) → (Fin X.B.I.n → R) → R)
    (hRadd : ∀ x y y', hR (ι x) (y + y') = hR (ι x) y + hR (ι x) y')
    (hRsmul : ∀ x (c : R) y, hR (ι x) (c • y) = c * hR (ι x) y)
    (hh : ∀ x y, hR (ι x) (ι y) = ψ (hE X x y))
    (hsp : ∀ y, y ∈ Submodule.span R (Set.range ι))
    {N : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E} (hN : NRat (X := X) (u := u) N)
    (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) R) (hM : ∀ x, M *ᵥ ι x = ι (N *ᵥ x)) :
    ∀ y, (∀ a, hR (ι (X.eR a)) y = 0) → (M - 1) *ᵥ y ∈ Submodule.span R (Set.range fun a => ι (X.eR a)) := by
  let Q : (Fin X.B.I.n → R) → (Fin X.B.I.n → R) := fun y => y - ∑ b, hR (ι (X.eR b)) y • ι (X.fR b)
  let T : (Fin X.B.I.n → R) → (Fin X.B.I.n → R) := fun y =>
    (M - 1) *ᵥ Q y - ∑ b, hR (ι (X.fR b)) ((M - 1) *ᵥ Q y) • ι (X.eR b)
  have hQadd : ∀ y y', Q (y + y') = Q y + Q y' := fun y y' => by
    simp only [Q, hRadd, add_smul, Finset.sum_add_distrib]; abel
  have hQsmul : ∀ (c : R) y, Q (c • y) = c • Q y := fun c y => by
    simp only [Q, hRsmul, smul_sub, Finset.smul_sum, smul_smul]
  have hTadd : ∀ y y', T (y + y') = T y + T y' := fun y y' => by
    simp only [T, hQadd, mulVec_add, hRadd, add_smul, Finset.sum_add_distrib]; abel
  have hTsmul : ∀ (c : R) y, T (c • y) = c • T y := fun c y => by
    simp only [T, hQsmul, mulVec_smul, hRsmul, smul_sub, Finset.smul_sum, smul_smul]
  have hTι : ∀ x, T (ι x) = 0 := fun x => by
    set qx := x - ∑ b, hE X (X.eR b) x • X.fR b with hqx
    have hQ : Q (ι x) = ι qx := by
      simp only [Q, hqx, map_sub, map_sum, hιs, hh]
    have hperp : ∀ a, hE X (X.eR a) qx = 0 := fun a => by
      simp only [hqx, ← hEl_apply, map_sub, map_sum, map_smul]
      simp [hEl_apply, hE_e_f]
    clear_value qx
    have hs := hN.n3 qx hperp
    have hMs : (M - 1) *ᵥ ι qx = ι ((N - 1) *ᵥ qx) := by
      rw [sub_mulVec, one_mulVec, hM, sub_mulVec, one_mulVec, map_sub]
    simp only [T, hQ, hMs, hh]
    have hr : (∑ b, ψ (hE X (X.fR b) ((N - 1) *ᵥ qx)) • ι (X.eR b)) = ι ((N - 1) *ᵥ qx) := by
      conv_rhs => rw [span_repr_E X _ hs]
      rw [map_sum]
      simp only [hιs]
    rw [hr, sub_self]
  have hT0 : ∀ y, T y = 0 := fun y => by
    induction hsp y using Submodule.span_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; exact hTι x
    | zero => simpa using hTι 0
    | add y z _ _ hy hz => rw [hTadd, hy, hz, add_zero]
    | smul c y _ hy => rw [hTsmul, hy, smul_zero]
  intro y hy
  have hQy : Q y = y := by simp only [Q, hy, zero_smul, Finset.sum_const_zero, sub_zero]
  have h1 := hT0 y
  simp only [T, hQy] at h1
  rw [sub_eq_zero.mp h1]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
end Formalism.L2.SG.Pf.Level
