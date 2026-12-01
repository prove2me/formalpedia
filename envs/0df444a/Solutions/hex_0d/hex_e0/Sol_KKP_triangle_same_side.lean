-- Prove2me | solution 1 for KKP.triangle_same_side
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:01.875377+00:00
-- url     : https://prove2.me/submissions/185b06cf-eac8-4f25-86c0-6beac5349024

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
namespace KKP
theorem _root_.solution {s : ℕ} {x y z : BridgeVertex s}
    (hxy : (bridgeGraph s).Adj x y) (hxz : (bridgeGraph s).Adj x z)
    (hyz : (bridgeGraph s).Adj y z) : x.isLeft = y.isLeft := by
  cases x with
  | inl p =>
    rcases p with ⟨i, a⟩
    cases y with
    | inl q => rfl
    | inr b =>
      cases z with
      | inl q =>
        rcases q with ⟨j, c⟩
        simp only [bridgeGraph, bridgeAdj] at hxy hxz hyz
        exact (hxz (Fin.ext (hxy.1.trans hyz.1.symm))).elim
      | inr c =>
        simp only [bridgeGraph, bridgeAdj] at hxy hxz hyz
        exact (hyz (Fin.ext (hxy.2.2.trans hxz.2.2.symm))).elim
  | inr b =>
    cases y with
    | inr c => rfl
    | inl p =>
      rcases p with ⟨i, a⟩
      cases z with
      | inl q =>
        rcases q with ⟨j, c⟩
        simp only [bridgeGraph, bridgeAdj] at hxy hxz hyz
        exact (hyz (Fin.ext (hxy.1.trans hxz.1.symm))).elim
      | inr c =>
        simp only [bridgeGraph, bridgeAdj] at hxy hxz hyz
        exact (hxz (Fin.ext (hxy.2.2.trans hyz.2.2.symm))).elim
end KKP
