-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisJRat.dg_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:13.769793+00:00
-- url     : https://prove2.me/submissions/0114873a-bf3f-48eb-b352-4f75200df9d6

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_14.hex_6b.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_val
import Theorems.hex_54.hex_80.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisJRat
theorem _root_.solution (x : Rˣ) (i : ι) : dg ι x ∈ stab R ({Sum.inl i} : Set (ι ⊕ ι)) := by
  intro r hr c hc
  have hrc : r ≠ c := fun h => hr (h ▸ hc)
  rw [dg_inv_val, dg_val]
  exact ⟨Matrix.diagonal_apply_ne _ hrc, Matrix.diagonal_apply_ne _ hrc⟩
end GlobalTheory.CompanionTheory.RgEisJRat
