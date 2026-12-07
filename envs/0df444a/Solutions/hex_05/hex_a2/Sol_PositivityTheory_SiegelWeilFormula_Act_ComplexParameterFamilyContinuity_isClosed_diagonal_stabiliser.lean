-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity.isClosed_diagonal_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:20.860994+00:00
-- url     : https://prove2.me/submissions/5139e75c-a588-4b20-aa46-9d5f26b8387c

import Definitions.hex_f9.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IsClosedSiegelStabiliser
import Definitions.hex_9a.hex_36.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_MemStabiliserIffFrameLowerBlock
import Definitions.hex_92.hex_3f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IsClosedDiagonalStabiliser
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_b4.hex_a4.Thm_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_mem_stabiliser_iff_frame_lower_block
import Theorems.hex_4b.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_kunf_mem_stabiliser_iff_frame_lower_block
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity
theorem _root_.solution (d : SD σ) : IsClosed (par2 σ d.Y : Set d.G) := by
  have hb := d.ok.frame
  have hset : (par2 σ d.Y : Set d.G) = {p | (inFrame d.b p).toBlocks₂₁ = 0} :=
    Set.ext fun p => mem_stabiliser_iff_frame_lower_block hb p
  rw [hset]
  have hm : Continuous (mat2 (σ := σ) (Y := d.Y)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hc : Continuous fun p : d.G => inFrame d.b p :=
    (continuous_const.matrix_mul hm).matrix_mul continuous_const
  exact isClosed_eq (continuous_matrix fun i j => hc.matrix_elem (Sum.inr i) (Sum.inl j)) continuous_const
end PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity
