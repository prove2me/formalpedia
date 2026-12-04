-- Prove2me | Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:50:52.16863+00:00
-- url     : https://prove2.me/theorems/9444ce87-ae94-5e29-901f-f88ef67ab22b
-- title:
--   Div At Self Dual Lattice Iff Has Elementary Divisors
-- statement:
--   Definitions and structural lemmas for Div At Self Dual Lattice Iff Has Elementary Divisors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
section Local
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}
def LocBasis (O : Subring K) (x : Matrix (Fin n) (Fin n) K) (τ : Fin n → K) (g : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ z : Fin n → K, (∀ i, z i ∈ O) → ∀ i, (g *ᵥ z) i ∈ O) ∧
  (∀ w : Fin n → K, (∀ i, w i ∈ O) → ∃ z : Fin n → K, (∀ i, z i ∈ O) ∧ w = g *ᵥ z) ∧
  (∀ w : Fin n → K, (∀ i, w i ∈ O) → ∃ z : Fin n → K, (∀ i, z i ∈ O) ∧ x *ᵥ w = g *ᵥ fun i => τ i * z i) ∧
  (∀ z : Fin n → K, (∀ i, z i ∈ O) → ∃ w : Fin n → K, (∀ i, w i ∈ O) ∧ x *ᵥ w = g *ᵥ fun i => τ i * z i)
end Local
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.DivTransfer
end


