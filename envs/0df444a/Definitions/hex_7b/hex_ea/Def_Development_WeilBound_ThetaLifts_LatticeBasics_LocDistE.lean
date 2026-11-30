-- Prove2me | Definitions.hex_7b.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDistE
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_LocDistE
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:31:03.718936+00:00
-- url     : https://prove2.me/theorems/7bea34a8-41af-43a1-9394-fbf11af549c3
-- title:
--   Loc Dist E
-- statement:
--   Definitions and structural lemmas for Loc Dist E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocDistE.lean

import Mathlib
import Definitions.hex_34.hex_87.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDistB
import Definitions.hex_4b.hex_c4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDistD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.WeilM Matrix
namespace GlobalTheory.ThK.Dbl.LD
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k] [T2Space k] {d : ℕ}
def invT : GL (Fin d) k →* GL (Fin d) k where
  toFun x := ⟨x.invᵀ, x.valᵀ, by rw [← transpose_mul, x.val_inv, transpose_one], by rw [← transpose_mul, x.inv_val, transpose_one]⟩
  map_one' := Units.ext transpose_one
  map_mul' x y := Units.ext (transpose_mul _ _)
open Classical in

noncomputable def toGL (X : Matrix (Fin d) (Fin d) k) : GL (Fin d) k := if h : IsUnit X then h.unit else 1
variable [NonarchimedeanAddGroup k] [LocallyCompactSpace k]
end GlobalTheory.ThK.Dbl.LD


