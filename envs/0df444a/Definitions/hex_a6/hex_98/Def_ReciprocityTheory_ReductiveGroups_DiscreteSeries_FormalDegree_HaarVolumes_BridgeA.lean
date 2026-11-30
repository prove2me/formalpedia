-- Prove2me | Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:45:00.894132+00:00
-- url     : https://prove2.me/theorems/a698a228-9a55-55be-b526-078c5412d43e
-- title:
--   Bridge A
-- statement:
--   Definitions and structural lemmas for Bridge A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/BridgeA.lean

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Finset Matrix MeasureTheory Filter Topology
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
namespace PolarCoordinateComparison
variable {N : ℕ}
abbrev eN (N : ℕ) : Fin N ⊕ Fin 0 ≃ Fin N := Equiv.sumEmpty (Fin N) (Fin 0)
lemma Jpq_zero (N : ℕ) : Formalism.UG.Jpq N 0 = 1 := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp [Formalism.UG.Jpq, Matrix.one_apply]
    · exact j.elim0
  · exact i.elim0
lemma cT_eq {m : Type} [Fintype m] (M : Matrix m m ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by
  ext i j
  simp [Formalism.UG.cT]
def psi (N : ℕ) : GL (Fin N ⊕ Fin 0) ℂ ≃* (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  Units.mapEquiv (reindexAlgEquiv ℂ ℂ (eN N)).toMulEquiv
lemma psi_val (N : ℕ) (u : GL (Fin N ⊕ Fin 0) ℂ) :
    ((psi N u : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = reindex (eN N) (eN N) u := by
  rfl
lemma psi_symm_val (N : ℕ) (u : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (((psi N).symm u : GL (Fin N ⊕ Fin 0) ℂ) : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ) =
      reindex (eN N).symm (eN N).symm u := by
  rfl
lemma mem_upq_iff (N : ℕ) (u : GL (Fin N ⊕ Fin 0) ℂ) :
    u ∈ Formalism.UG.Upq N 0 ↔ (u : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ)ᴴ * u = 1 := by
  show Formalism.UG.cT (starRingEnd ℂ) (u : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ) * Formalism.UG.Jpq N 0 * u =
    Formalism.UG.Jpq N 0 ↔ _
  rw [Jpq_zero, cT_eq, Matrix.mul_one]
lemma mem_un_iff (N : ℕ) (u : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    u ∈ UNgrp N ↔ (u : Matrix (Fin N) (Fin N) ℂ)ᴴ * u = 1 := by
  show (u : Matrix (Fin N) (Fin N) ℂ)ᴴ * Formalism.REAL.Jm (fun _ : Fin N => true) * u =
    Formalism.REAL.Jm (fun _ : Fin N => true) ↔ _
  rw [show Formalism.REAL.Jm (fun _ : Fin N => true) = 1 by simp [Formalism.REAL.Jm], Matrix.mul_one]
lemma reindex_unitary {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    (A : Matrix m m ℂ) (h : Aᴴ * A = 1) : (reindex e e A)ᴴ * reindex e e A = 1 := by
  rw [Matrix.conjTranspose_reindex]
  have hm := (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul Aᴴ A
  rw [h, map_one] at hm
  exact hm.symm
def iso (N : ℕ) : Formalism.BasicNotions.UpqT N 0 ≃* UNgrp N where
  toFun g := ⟨psi N (g : Formalism.UG.Upq N 0).1, by
    rw [mem_un_iff, psi_val]
    exact reindex_unitary _ _ ((mem_upq_iff N _).1 (g : Formalism.UG.Upq N 0).2)⟩
  invFun k := (⟨(psi N).symm k.1, by
    rw [mem_upq_iff, psi_symm_val]
    exact reindex_unitary _ _ ((mem_un_iff N _).1 k.2)⟩ : Formalism.UG.Upq N 0)
  left_inv g := Subtype.ext ((psi N).symm_apply_apply _)
  right_inv k := Subtype.ext ((psi N).apply_symm_apply _)
  map_mul' g h := Subtype.ext (map_mul (psi N) _ _)
lemma continuous_iso (N : ℕ) : Continuous (iso N) := by
  have hpsi : Continuous fun u : GL (Fin N ⊕ Fin 0) ℂ => psi N u :=
    Units.continuous_iff.2 ⟨Units.continuous_val.matrix_reindex _ _, Units.continuous_coe_inv.matrix_reindex _ _⟩
  exact (hpsi.comp continuous_subtype_val).subtype_mk _
instance instBorelUpqT (P Q : ℕ) : BorelSpace (Formalism.BasicNotions.UpqT P Q) := ⟨rfl⟩
instance instBorelLieU (P Q : ℕ) : BorelSpace (Formalism.BasicNotions.lieU P Q) := ⟨rfl⟩
instance instContMulUpqT (N : ℕ) : ContinuousMul (Formalism.BasicNotions.UpqT N 0) :=
  inferInstanceAs (ContinuousMul (Formalism.UG.Upq N 0))
lemma continuous_psi_symm (N : ℕ) : Continuous (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ => (psi N).symm u) := by
  have hv : (Units.val ∘ fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ => (psi N).symm u) =
      fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ => reindex (eN N).symm (eN N).symm (u : Matrix (Fin N) (Fin N) ℂ) := by
    funext u
    exact psi_symm_val N u
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · rw [hv]
    exact Units.continuous_val.matrix_reindex _ _
  have hf : (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ =>
      ((((psi N).symm u)⁻¹ : GL (Fin N ⊕ Fin 0) ℂ) : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ)) =
      fun u => reindex (eN N).symm (eN N).symm (((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) := by
    funext u
    rw [← map_inv, psi_symm_val]
  rw [hf]
  exact Units.continuous_coe_inv.matrix_reindex _ _
lemma continuous_iso_symm (N : ℕ) : Continuous (iso N).symm :=
  ((continuous_psi_symm N).comp continuous_subtype_val).subtype_mk _
def homeo (N : ℕ) : Formalism.BasicNotions.UpqT N 0 ≃ₜ UNgrp N where
  toEquiv := (iso N).toEquiv
  continuous_toFun := continuous_iso N
  continuous_invFun := continuous_iso_symm N
def coords {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : UCo N :=
  (fun a => (M a a).im, fun ab => M ab.1.1 ab.1.2)
end PolarCoordinateComparison
end ReciprocityTheory.ChartRestriction.DS


