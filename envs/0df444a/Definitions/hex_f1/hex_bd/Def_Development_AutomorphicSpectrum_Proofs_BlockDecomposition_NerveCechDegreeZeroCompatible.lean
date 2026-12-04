-- Prove2me | Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatible
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:56:50.682065+00:00
-- url     : https://prove2.me/theorems/f1bd91ba-7dd7-595d-9882-e7c9ffafbbf2
-- title:
--   Nerve Cech Degree Zero Compatible
-- statement:
--   Definitions and structural lemmas for Nerve Cech Degree Zero Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
namespace GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
variable {R : Type} [CommRing R]
section Chains
variable {C : Type} [Category.{0} C]
abbrev pt (a : C) : Fin (0 + 1) ⥤ C := (Functor.const _).obj a
end Chains
section Semilattice
variable {P : Type} [SemilatticeInf P] {κ : Type} (e : κ → P) (G : Pᵒᵖ ⥤ ModuleCat.{0} R)
def epsLin : NC G 0 →ₗ[R] Cube.Term (cubeOf e G) 1 where
  toFun x s hs := x (pt (op (s.1.inf' hs.down e)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev val (x : NC G 0) (a : P) : G.obj (op a) := x (pt (op a))
def Compat (x : NC G 0) : Prop :=
  ∀ ⦃a b : P⦄ (h : b ≤ a), val G x b = (G.map (homOfLE h).op).hom (val G x a)
end Semilattice
end GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero


