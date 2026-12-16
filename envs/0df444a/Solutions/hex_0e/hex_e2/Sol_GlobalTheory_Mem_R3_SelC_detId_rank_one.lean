-- Prove2me | solution 1 for GlobalTheory.Mem.R3.SelC.detId_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:14:23.500011+00:00
-- url     : https://prove2.me/submissions/a4b8c492-dc88-4738-bc29-894531ed9d82

import Mathlib
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColRecCEvBijective
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuRowSuccEqWt
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubStdL
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90USurjective
import Definitions.hex_46.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSelfDualLatticeNormOneIdealRankOne
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_81.hex_30.Thm_GlobalTheory_Mem_ChiDet_detId_stdL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Indef GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.SelC
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
namespace GlobalTheory.Mem.R3.SelC
theorem _root_.solution {R : Ranks} (H : Host R) (𝔞 : Submodule (𝓞 H.E) H.E) :
    Th.detId H (Th.stdL H 1) (Submodule.pi Set.univ fun _ : Fin 1 => 𝔞) = 𝔞 := by
  rw [GlobalTheory.Mem.ChiDet.detId_stdL]
  unfold GlobalTheory.Mem.Chr.detSub
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Matrix.det_unique]
    exact hx _ _ trivial
  · intro a ha
    exact Submodule.subset_span ⟨fun _ _ => a, fun _ _ _ => ha, by rw [Matrix.det_unique]; rfl⟩
end GlobalTheory.Mem.R3.SelC
