-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.second_fibre_homeomorph_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:48:01.444893+00:00
-- url     : https://prove2.me/submissions/42ce71ed-a99e-4ce3-9621-8726816ef002

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
import Theorems.hex_5e.hex_40.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_second_fibre_homeomorph_val
import Theorems.hex_44.hex_93.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_ew_cj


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
variable {hOH : OrbHom k} {hZ : CR Z} {x₀ : Matrix (Fin N) (Fin N) k} {hx₀ : x₀ ∈ piece D τ}
  {e₂ : GL (Fin N) k ⧸ GzS (Sx D x₀) ≃ₜ Orb (fun j => pe (D.a j) x₀)}
  (he₂ : ∀ g : GL (Fin N) k, ((e₂ g : Orb (fun j => pe (D.a j) x₀)) : Fin D.r → _) = fun j => cj g (pe (D.a j) x₀))
include he₂
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (h : GzS (Sx D x₀)) (y : Fib (p2 D τ hOH hZ hx₀ e₂)) :
    (hY2 he₂ (fibSmul (second_orbit_map_equivariant he₂) h y)).1 = act h.1 (hY2 he₂ y).1 := by
  rw [second_fibre_homeomorph_val, second_fibre_homeomorph_val]
  show (ew D (h.1 • y.1).1.1 (h.1 • y.1).1.2.1, (h.1 • y.1).1.2.2) = _
  rw [smul_val]
  exact Prod.ext (ew_cj D _ _ _) rfl
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
