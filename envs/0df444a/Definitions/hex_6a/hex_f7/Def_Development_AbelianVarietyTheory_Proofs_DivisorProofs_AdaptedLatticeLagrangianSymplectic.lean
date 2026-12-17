-- Prove2me | Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:04:27.825326+00:00
-- url     : https://prove2.me/theorems/6af72db9-0a75-5639-b3d2-c1ac76658547
-- title:
--   Adapted Lattice Lagrangian Symplectic
-- statement:
--   Definitions and structural lemmas for Adapted Lattice Lagrangian Symplectic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
namespace GlobalTheory.BadPt
namespace TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}
noncomputable def blk {n : ℕ} (β : LinearMap.BilinForm K H) (e : Basis (Fin n ⊕ Fin n) K H) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => β (e (Sum.inr i)) (e (Sum.inl j))
end TwoLagr
end GlobalTheory.BadPt


