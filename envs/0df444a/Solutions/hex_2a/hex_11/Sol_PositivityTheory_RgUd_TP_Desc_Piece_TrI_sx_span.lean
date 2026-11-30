-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.sx_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:21:10.393357+00:00
-- url     : https://prove2.me/submissions/96fa273b-ea6d-46c0-8bb1-38f33027b466

import Definitions.hex_1a.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbitBaseIdempotentRank
import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q)
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution {x : Matrix (Fin N) (Fin N) k} (hx : x ∈ Bz Z) (hχ : aeval x χ = 0) :
    (Sx D x).toSubmodule = Submodule.span k (Set.range fun j => pe (D.a j) x) := by
  obtain ⟨hm, hu, -⟩ := D.spec x hx hχ
  set P := Submodule.span k (Set.range fun j => pe (D.a j) x) with hP
  have h1 : (1 : Matrix (Fin N) (Fin N) k) ∈ P := by
    rw [← hu]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hPP : P * P ≤ P := by
    rw [hP, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    change pe (D.a i) x * pe (D.a j) x ∈ P
    rw [hm i j]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hmul : ∀ a b, a ∈ P → b ∈ P → a * b ∈ P := fun a b ha hb => hPP (Submodule.mul_mem_mul ha hb)
  apply le_antisymm
  · have hle : Algebra.adjoin k (Set.range fun j => pe (D.a j) x) ≤ P.toSubalgebra h1 hmul :=
      Algebra.adjoin_le Submodule.subset_span
    exact Subalgebra.toSubmodule.monotone hle
  · rw [Submodule.span_le]
    exact Algebra.subset_adjoin
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
