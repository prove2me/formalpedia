-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdChart.mem_GF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T15:19:01.965306+00:00
-- url     : https://prove2.me/submissions/3e51cd4f-ab33-45a9-b0fd-0fc47b55fe59

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_b9.hex_78.Thm_GlobalTheory_CompanionTheory_StdChart_rx_bc
import Theorems.hex_1c.hex_7d.Thm_GlobalTheory_CompanionTheory_StdChart_mem_ratPts_of
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b6.hex_f5.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_injective
import Theorems.hex_63.hex_7f.Thm_GlobalTheory_CompanionTheory_StdChart_Psi_val
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable (D : D7) {n : ℕ} (χ : (AE D)ˣ →* Circle)
namespace GlobalTheory.CompanionTheory.StdChart
theorem _root_.solution (g : GlobalTheory.StdUnn.G D n) :
    g ∈ GlobalTheory.StdUnn.GF D n ↔ Psi D χ n g ∈ (adCM D.sp.cm.sig χ).uΓ (-1) (Fin n) := by
  constructor
  · rintro ⟨γ, hγ, e⟩
    refine ⟨rx γ, ?_⟩
    have e' : Formalism.UG.bc (inclR (F := D.host.F) (E := D.host.E) (AF D.host.F)) γ = matHom _ D.sp.cm.sig (GlobalTheory.StdUnn.Jst D n) g := e
    change Formalism.UG.bc (inclR (F := D.host.F) (E := D.host.E) (AF D.host.F)) (rx γ) = (Psi D χ n g).1
    rw [Psi_val, ← e', rx_bc]
  · rintro ⟨γ', e⟩
    refine mem_ratPts_of _ _ g (rx.symm γ') ?_
    apply rx.injective
    rw [rx_bc, MulEquiv.apply_symm_apply]
    exact e
end GlobalTheory.CompanionTheory.StdChart
