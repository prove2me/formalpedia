-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.Mats.mats_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:06.518716+00:00
-- url     : https://prove2.me/submissions/aaa9c1fd-db84-4cea-92de-b608a1e63714

import Mathlib
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Definitions.hex_28.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteFormsAllTuplesCoordinateLaws
import Theorems.hex_04.hex_aa.Thm_GlobalTheory_Mem_R3_Rw_Mats_zero_laws
import Theorems.hex_33.hex_f8.Thm_GlobalTheory_Mem_R3_Rw_Mats_rows_laws
import Theorems.hex_81.hex_78.Thm_GlobalTheory_Mem_R3_Rw_Mats_lifts_laws
import Theorems.hex_4a.hex_66.Thm_GlobalTheory_Mem_R3_Rw_Mats_rMat_eq
import Theorems.hex_3f.hex_e0.Thm_GlobalTheory_Mem_R3_Rw_Mats_lMat_eq
import Theorems.hex_97.hex_17.Thm_Formalism_L2_DIV_idempotent_central
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.Mats
namespace GlobalTheory.Mem.R3.Rw.Mats
theorem _root_.solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : ColIn X.B px) (hX : X.B.fields.Ok) (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px), I.Ok → (∀ χ ∈ Xg, IsAbsIrrChar χ) → (∀ b a, (mAU X I hX Xg tr b a).Laws X.toD7.what₂.embLL (idemOf Xg)) ∧ ∀ a j, (mLU X I hX Xg tr a j).Laws X.toD7.what₂.embLL (idemOf Xg) := by
  intro X px I hX Xg tr _ hirr
  refine ⟨fun b a => ?_, fun a j => ?_⟩
  · unfold mAU
    rw [rMat_eq]
    exact rows_laws (X := X.B.fields) (Pr := X.B.primes px) X.B.wts I.Ch I.sel hX (InfinitePlace.mk X.B.embLL) (tuOf I Set.univ) Xg ∅
      (xiValOf I) (σ := X.B.embLL) X.B.starLL_cx hirr _ _ (tAll I a)
  · unfold mLU
    split_ifs with h
    · rw [lMat_eq]
      exact lifts_laws (X := X.B.fields) (Pr := X.B.primes px) X.B.wts I.Ch I.sel hX (InfinitePlace.mk X.B.embLL) (tuOf I Set.univ) Xg ∅
        (xiValOf I) (σ := X.B.embLL) X.B.starLL_cx hirr _ _ _ (tAll I a)
    · have hI := idempotent_central X.B.LL (Gc X.B px) Xg hirr
      exact zero_laws _ (Subalgebra.mem_center_iff.2 hI.2) hI.1
end GlobalTheory.Mem.R3.Rw.Mats
