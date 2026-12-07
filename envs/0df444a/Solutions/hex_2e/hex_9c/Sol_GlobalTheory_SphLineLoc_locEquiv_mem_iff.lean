-- Prove2me | solution 1 for GlobalTheory.SphLineLoc.locEquiv_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:29:11.522345+00:00
-- url     : https://prove2.me/submissions/1a55fc06-246e-46cb-a71c-ca2e304432cf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianColumnsLinearParametrisationFinitePlac
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer
import Theorems.hex_8c.hex_5f.Thm_GlobalTheory_SphLineLoc_mem_latHat_iff_comp
import Theorems.hex_8b.hex_b3.Thm_GlobalTheory_SphLineLoc_compFin_liftVec
import Theorems.hex_6f.hex_94.Thm_GlobalTheory_SphLineLoc_liftVec_mem_iff
import Theorems.hex_66.hex_c1.Thm_GlobalTheory_SphLineLoc_mulVec_mem_iff
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_SphLine_mem_locK
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineLoc
open GlobalTheory.InertLagParam GlobalTheory.UnitaryInjAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {d : ℕ} (W : Spc F E d) (v : Pl F)
namespace GlobalTheory.SphLineLoc
theorem _root_.solution {δ : E} (hδ : δ ≠ 0) (hL : W.L.FG) (g : GlobalTheory.SphLine.locU σ W v) :
    g.1 ∈ GlobalTheory.SphLine.locK σ W v ↔ locEquiv σ hσ W v hδ g ∈ stabLoc σ (δ • W.J.map σ) W.L v := by
  have hg : At (evFin F v) (mat g.1 - 1) := g.2
  have hgi : At (evFin F v) (mat g.1⁻¹ - 1) := (g⁻¹).2
  have hiH : (mat g.1⁻¹).map (compFin F E v) * (mat g.1).map (compFin F E v) = 1 := by
    rw [← Matrix.map_mul, GlobalTheory.SphLine.mat_inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hHi : (mat g.1).map (compFin F E v) * (mat g.1⁻¹).map (compFin F E v) = 1 := by
    rw [← Matrix.map_mul, ← GlobalTheory.SphLine.mat_mul, mul_inv_cancel, GlobalTheory.SphLine.mat_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [GlobalTheory.SphLine.mem_locK, mem_stabLoc]
  change (g.1 ∈ UAt σ W (evFin F v) ∧ ∀ z ∈ latHat W, mat g.1 *ᵥ z ∈ latHat W ∧ mat g.1⁻¹ *ᵥ z ∈ latHat W) ↔
    ∀ y, y ∈ latLoc F W.L v ↔ (mat g.1).map (compFin F E v) *ᵥ y ∈ latLoc F W.L v
  constructor
  · rintro ⟨-, hK⟩ y
    constructor
    · intro hy
      have := (hK _ ((liftVec_mem_iff hL v y).2 hy)).1
      rw [mulVec_mem_iff hL hg, compFin_liftVec] at this
      exact this.2.2
    · intro hy
      have := (hK _ ((liftVec_mem_iff hL v _).2 hy)).2
      rw [mulVec_mem_iff hL hgi, compFin_liftVec, Matrix.mulVec_mulVec, hiH, Matrix.one_mulVec] at this
      exact this.2.2
  · intro hS
    refine ⟨g.2, fun z hz => ?_⟩
    obtain ⟨hi, hu⟩ := (mem_latHat_iff_comp hL z).1 hz
    refine ⟨(mulVec_mem_iff hL hg z).2 ⟨hi, fun u _ => hu u, (hS _).1 (hu v)⟩,
      (mulVec_mem_iff hL hgi z).2 ⟨hi, fun u _ => hu u, ?_⟩⟩
    refine (hS _).2 ?_
    rw [Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
    exact hu v
end GlobalTheory.SphLineLoc
