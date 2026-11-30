-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.Ys2_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:35.117264+00:00
-- url     : https://prove2.me/submissions/91502d2b-045b-4b1d-ad6f-3e7fb082c70a

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
variable {D τ}
variable (D τ)
variable {D τ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution {x₀ : Matrix (Fin N) (Fin N) k} (hB0 : x₀ ∈ Bz Z) (hχ0 : aeval x₀ χ = 0) {y : Sp k N}
    (hy : y ∈ Ys2 D τ x₀) : y ∈ Bz (Sx D x₀) ×ˢ (Set.univ : Set (Fin N → k)) := by
  obtain ⟨hY, hs, he⟩ := hy
  have hsp := (Ys_spec hY).1
  rw [hs, he] at hsp
  refine ⟨fun a ha => ?_, Set.mem_univ _⟩
  have hle : Sx D x₀ ≤ Subalgebra.centralizer k {y.1} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    refine (Subalgebra.mem_centralizer_iff k).2 ?_
    rintro _ rfl
    exact (hsp j).symm
  have h1 := (Subalgebra.mem_centralizer_iff k).1 (hle ha) y.1 rfl
  exact h1.symm
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
