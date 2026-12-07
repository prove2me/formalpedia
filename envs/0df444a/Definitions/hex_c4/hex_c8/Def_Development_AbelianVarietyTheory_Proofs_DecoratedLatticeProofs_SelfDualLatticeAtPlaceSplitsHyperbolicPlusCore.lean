-- Prove2me | Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:00:04.807919+00:00
-- url     : https://prove2.me/theorems/c4c80227-2633-56cc-aa72-c65dde72731d
-- title:
--   Self Dual Lattice At Place Splits Hyperbolic Plus Core
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice At Place Splits Hyperbolic Plus Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IwaDecomp
variable {D : D7}
end GlobalTheory.IwaDecomp
namespace GlobalTheory.IwaDecomp
variable {D : D7}
end GlobalTheory.IwaDecomp
namespace GlobalTheory.IwaDecomp
variable {D : D7}
def lamZero {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (v : Pl D) (N : AddSubgroup (Fin S.rank → AE D)) :
    AddSubgroup (Fin S₀.rank → AE D) where
  carrier := {s | (∀ i, s i ∈ idAt D (· = v)) ∧ d.j0 *ᵥ s ∈ N}
  zero_mem' := ⟨fun _ => zero_mem _, by rw [Matrix.mulVec_zero]; exact N.zero_mem⟩
  add_mem' := fun {a b} ha hb => ⟨fun i => add_mem (ha.1 i) (hb.1 i), by
    rw [Matrix.mulVec_add]; exact N.add_mem ha.2 hb.2⟩
  neg_mem' := fun {a} ha => ⟨fun i => neg_mem (ha.1 i), by
    rw [Matrix.mulVec_neg]; exact N.neg_mem ha.2⟩
end GlobalTheory.IwaDecomp


