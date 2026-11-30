-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.genU_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:17:51.587588+00:00
-- url     : https://prove2.me/submissions/9d1126fe-91d3-4e73-a451-e54e9c067374

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
theorem _root_.solution (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (s : S) (l k : Fin (r s)) (h : l < k) :
    genU Ω r s l k = 0 := by
  have h1 : ¬ k < l := not_lt.2 h.le
  have h2 : l ≠ k := h.ne
  simp [genU, h1, h2]
end GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
