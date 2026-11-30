-- Prove2me | Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
-- name    : GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:06:38.066126+00:00
-- url     : https://prove2.me/theorems/8f729b0f-6ce0-53a6-8182-47e79eaea08b
-- title:
--   Finite Length Levi Block
-- statement:
--   Definitions and structural lemmas for Finite Length Levi Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
namespace Parabolic
open Matrix Iwasawa GLnLocal Topology
section Smooth
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
end Smooth
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
section Diagonal
end Diagonal
section Block
variable {δ : Fin n → ℕ}
variable (F δ) in

def blockEmb (a : Set.range δ) : GL (Fin (blockSize δ a)) F →* levi F n δ :=
  (leviEquivPi F δ).symm.toMulEquiv.toMonoidHom.comp
    (MonoidHom.mulSingle (fun b : Set.range δ => GL (Fin (blockSize δ b)) F) a)
variable (F δ) in

def blockRest (a : Set.range δ) (x : levi F n δ) : levi F n δ :=
  (leviEquivPi F δ).symm (Function.update (leviEquivPi F δ x) a 1)
variable (δ) in

def blockExtend (a : Set.range δ) (ε : Fin (blockSize δ a) → ℕ) : Fin n → ℕ := fun i =>
  if h : blockOf δ i = a then ε ((fiberFin δ a).symm ⟨i, h⟩) else 0
end Block
end Parabolic
end GroundTheory.Automorphic


