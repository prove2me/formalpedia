-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_F_Rd_LevOC_g__oc_e39b87835d9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:22:36.121665+00:00
-- url     : https://prove2.me/submissions/e1254ea2-ef91-4d78-ba4e-2e04ef58abff

import Definitions.hex_f2.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_FrameBound
import Definitions.hex_19.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MconvZeroRight
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_47.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_IwahoriPairLeMaximal
import Theorems.hex_8e.hex_ec.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_gSet_sub
import Theorems.hex_95.hex_2b.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_gSet_open
import Theorems.hex_82.hex_d3.Thm_P2M_PositivityTheory_Rg_BcB_F_Rd_LevOC_g__coe_27dad25650d1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_72.hex_aa.Thm_GlobalTheory_T_finite_kernel_compact_open
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcB.F.Tail (I2)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.LevOC
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Rd.LevOC
theorem _root_.solution (hSl : Slots) {Sec : Set (Pl E)} (hS : IsSection Sec) (d : LocData E n) (hd : d.Ok) (a : ℕ)
    (ha : a ≤ n) : IsOpen (g₂ Sec d a : Set (GL (Fin (n - a)) (Af E))) ∧
      IsCompact (g₂ Sec d a : Set (GL (Fin (n - a)) (Af E))) := by
  have ho : IsOpen (g₂ Sec d a : Set (GL (Fin (n - a)) (Af E))) := by
    rw [g₂_coe]
    exact (gSet_open hSl hS d hd a ha).preimage (continuous_const.prodMk continuous_id)
  refine ⟨ho, (GlobalTheory.T.finite_kernel_compact_open E (n - a)).2.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) ?_⟩
  intro g hg
  rw [g₂_coe] at hg
  exact (Subgroup.mem_prod.1 (gSet_sub hSl hS d hd a ha hg)).2
end PositivityTheory.Rg.BcB.F.Rd.LevOC
