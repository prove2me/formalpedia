-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.iotaP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:59:13.85708+00:00
-- url     : https://prove2.me/submissions/15d56e19-708f-418b-ad83-3e7fefad6a4c

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_ba.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianTwistedRealReadingEntireAndInjective
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentAtTauMemStabilizer
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaximalCompactUnnComponentStandardCartanIn
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_66.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitA
import Theorems.hex_e8.hex_e1.Thm_P2M_PositivityTheory_Rg_Sw_Glob_mat_mul__d3102a9a2bb8
import Theorems.hex_56.hex_66.Thm_P2M_PositivityTheory_Rg_Sw_Glob_mat_one__52f9b00e59bf
import Theorems.hex_3b.hex_f9.Thm_PositivityTheory_Rg_Sw_Glob_up_inv
import Theorems.hex_32.hex_f8.Thm_PositivityTheory_Rg_Sw_Glob_ll_zero
import Theorems.hex_e5.hex_06.Thm_PositivityTheory_Rg_Sw_Glob_mulVec_upper
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a7.hex_d9.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_zero
import Theorems.hex_d5.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx4_up_inv
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {τ : D.what₂.Tau} {ι : GR n →* G D n} (hι : IsPlaceEmb θ τ ι)
    {q : GR n} (hq : (mR q).toBlocks₂₁ = 0) : ι q ∈ P D n := by
  rw [P, Subgroup.mem_comap]
  intro x
  change x ∈ upperHalf D n ↔ mat (ι q) *ᵥ x ∈ upperHalf D n
  refine ⟨fun hx => mulVec_upper (ll_zero hθ hι hq) hx, fun hx => ?_⟩
  have hinv : mat (ι q⁻¹) * mat (ι q) = 1 := by
    rw [← mat_mul', ← map_mul, inv_mul_cancel, map_one, mat_one']
  have := mulVec_upper (ll_zero hθ hι (up_inv hq)) hx
  rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
end PositivityTheory.Rg.Sw.Glob
