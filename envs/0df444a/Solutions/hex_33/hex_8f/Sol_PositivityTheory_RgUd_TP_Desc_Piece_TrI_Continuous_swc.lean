-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.Continuous.swc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:51.117258+00:00
-- url     : https://prove2.me/submissions/deb836d5-7100-4463-8167-005b90105d58

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a7.hex_47.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_continuous_sw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.PfBern.Frob
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
  {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q) (τ : Fin D.m → ℕ)
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
namespace Continuous
theorem _root_.solution {X : Type*} [TopologicalSpace X] {f : X → Fin D.a0 → Matrix (Fin N) (Fin N) k}
    {g : X → Matrix (Fin N) (Fin N) k} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => sw D (f x) (g x) := by
  refine continuous_pi fun j => ?_
  have h := (continuous_sw D j).comp (hf.prodMk hg)
  exact h
end Continuous
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
