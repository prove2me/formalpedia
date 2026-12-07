-- Prove2me | Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T20:50:49.718903+00:00
-- url     : https://prove2.me/theorems/f9e38091-8c52-51a7-b520-9b25ddb3d10c
-- title:
--   Mul Vec Single At
-- statement:
--   Definitions and structural lemmas for Mul Vec Single At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MiTop.FirstVec
section Mat
variable {R : Type} [CommRing R] {ρ : ℕ}
def UniRow (U : Matrix (Fin ρ) (Fin ρ) R) (j : Fin ρ) : Prop := ∀ i, i ≤ j → U j i = if i = j then 1 else 0
def Keeps (U V : Matrix (Fin ρ) (Fin ρ) R) : Prop :=
  ∀ i j : Fin ρ, i < j → (∀ p q : Fin ρ, q ≤ p → U p i * V j q = 0) ∧
    ∑ p : Fin ρ, ∑ q : Fin ρ, (if q.1 = p.1 + 1 then U p i * V j q else 0) = if j.1 = i.1 + 1 then 1 else 0
end Mat
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
section Two
variable {d : HypDec S S₀ ρ} {d' : HypDec S S₁ ρ} {z : Fin S₀.rank → D.host.E} {z' : Fin S₁.rank → D.host.E}
end Two
end GlobalTheory.MiTop.FirstVec
end


