-- Prove2me | Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:54:11.590965+00:00
-- url     : https://prove2.me/theorems/e3afc5f8-4ec8-51b5-9b06-909a9a1486f8
-- title:
--   Supersingular
-- statement:
--   Definitions and structural lemmas for Supersingular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
section Defs
variable {F : Type u} [Field F] [DecidableEq F] (E : WeierstrassCurve F) (p : ℕ)
def IsSupersingular : Prop :=
  ∀ P : E.toAffine.Point, p • P = 0 → P = 0
def IsOrdinary : Prop :=
  ¬ IsSupersingular E p
end Defs
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [IsAlgClosed F] [E.IsElliptic] hp [CharP F p] in

theorem mem_torsionBy_natCast_iff (n : ℕ) (P : E.toAffine.Point) :
    P ∈ AddSubgroup.torsionBy E.toAffine.Point (n : ℤ) ↔ n • P = 0 :=
  AddSubgroup.torsionBy.nsmul_iff
noncomputable def torsionPowSucc (r : ℕ) :
    AddSubgroup.torsionBy E.toAffine.Point ((p ^ (r + 1) : ℕ) : ℤ) →+
      AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) where
  toFun Q := ⟨p • Q.1, by
    rw [mem_torsionBy_natCast_iff, smul_smul, ← pow_succ]
    exact (mem_torsionBy_natCast_iff E _ _).mp Q.2⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [smul_add]
end GroundTheory.Arith.Abelian


