-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.span_trR_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:06.951055+00:00
-- url     : https://prove2.me/submissions/af90b839-56e1-4f56-a0a2-70c4a8711d37

import Definitions.hex_0e.hex_42.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTSpan
import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Theorems.hex_a1.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_span_E_of_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bc.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_dual_vector_of_integral_pairing
import Theorems.hex_ce.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_model_exists
import Theorems.hex_7b.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_norm_psi_sq
import Theorems.hex_09.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_span_short_of_dual
import Theorems.hex_55.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_trR_dual_ge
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
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) (q : ℕ) (hq : q ≠ 0) (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L)
    (hLT : LatT S q L) :
    ∃ r : ℕ, r ≤ 2 * finrank ℚ E * S.rank ∧
      Submodule.span E {x | x ∈ L ∧ trR (S.hT x x) ≤ (3 * ((r : ℝ) / 2 /
        Real.sqrt ((finrank ℚ E : ℝ) * ((q : ℝ) * ((discr E).natAbs : ℝ) ^ 2) ^ (-(1 / (finrank ℚ E : ℝ))))
          + 1)) ^ 2} = ⊤ := by
  classical
  obtain ⟨M⟩ := model_exists S hσ hsig hpos
  have : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.2 hL.fg
  have : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  have : Module.IsTorsionFree ℤ L := Module.IsTorsionFree.of_smul_eq_zero fun n x h ↦ by
    have h' := congrArg (fun t : L ↦ (t : S.V)) h
    simp only [Submodule.coe_zero] at h'
    have h'' : (n : E) • (x : S.V) = 0 := by rw [Int.cast_smul_eq_zsmul]; simpa using h'
    rcases smul_eq_zero.1 h'' with h1 | h1
    · left; exact_mod_cast h1
    · right; exact Subtype.ext h1
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  set e := Module.Free.chooseBasis ℤ L with he
  set lam := Real.sqrt ((finrank ℚ E : ℝ) * ((q : ℝ) * ((discr E).natAbs : ℝ) ^ 2) ^ (-(1 / (finrank ℚ E : ℝ))))
    with hlamdef
  have hX : (0 : ℝ) < (q : ℝ) * ((discr E).natAbs : ℝ) ^ 2 := by
    have : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero E)
    positivity
  have hdpos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hd : ∀ y : UU M L e, y ≠ 0 → (∀ x ∈ abelian₂ S hσ hsig hpos M L e, ∃ n : ℤ, ⟪x, y⟫_ℝ = (n : ℝ)) →
      lam ≤ ‖y‖ := by
    intro y hy0 hy
    obtain ⟨z, hz, hz0, hyz⟩ := dual_vector_of_integral_pairing S hσ hsig hpos M L e y hy0 hy
    have h1 := trR_dual_ge S hσ hsig hpos q hq L hLT z hz hz0
    have h2 : ‖y‖ ^ 2 = trR (S.hT z z) := by
      rw [← norm_psi_sq M z, ← hyz]; rfl
    rw [← Real.sqrt_sq (norm_nonneg y), h2]
    exact Real.sqrt_le_sqrt h1
  have hsp := span_short_of_dual (abelian₂ S hσ hsig hpos M L e) lam hlam hd
  refine ⟨finrank ℝ (UU M L e), ?_, span_E_of_real S hσ hsig hpos M L e hL _ hsp⟩
  have h1 := Submodule.finrank_le (UU M L e)
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Embeddings.card] at h1
  linarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
