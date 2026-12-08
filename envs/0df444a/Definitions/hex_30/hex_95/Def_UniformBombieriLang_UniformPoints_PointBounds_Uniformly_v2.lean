-- Prove2me | Definitions.hex_30.hex_95.Def_UniformBombieriLang_UniformPoints_PointBounds_Uniformly_v2
-- name    : UniformBombieriLang_UniformPoints_PointBounds_Uniformly_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:05.988783+00:00
-- url     : https://prove2.me/theorems/3095ef7c-5cec-5a76-9a4f-e48a4c64d534
-- title:
--   Uniformity over fields and parameters
-- statement:
--   Turns a property $p$ of a bound, a coordinate set and a variety into a uniform statement over algebraically closed fields of characteristic zero, finitely generated parameters, and degree-bounded varieties, with an Ackermann-type bound.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:86

import Mathlib
import Definitions.hex_91.hex_9b.Def_UniformBombieriLang_UniformBounds_GeneralPosition_CutOutInWeight_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
namespace UniformPoints.PointBounds
open MvPolynomial IntermediateField UniformBounds.GeneralPosition Set

def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X


