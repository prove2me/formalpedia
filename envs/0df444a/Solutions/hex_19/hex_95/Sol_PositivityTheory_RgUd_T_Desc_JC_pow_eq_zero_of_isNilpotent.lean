-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.JC.pow_eq_zero_of_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:16:55.366796+00:00
-- url     : https://prove2.me/submissions/2044330c-c44b-4c54-9715-a9ded95a1f42

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_e7.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.JC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] {n : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Desc.JC
theorem _root_.solution {N : Matrix (Fin n) (Fin n) k} (hN : IsNilpotent N) : N ^ n = 0 := by
  have h := isNilpotent_charpoly_sub_pow_of_isNilpotent hN
  have h0 : N.charpoly - X ^ Fintype.card (Fin n) = 0 := h.eq_zero
  rw [sub_eq_zero, Fintype.card_fin] at h0
  have := aeval_self_charpoly N
  rwa [h0, map_pow, aeval_X] at this
end PositivityTheory.RgUd.T.Desc.JC
