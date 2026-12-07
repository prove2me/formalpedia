-- Prove2me | Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:27:41.633017+00:00
-- url     : https://prove2.me/theorems/2a3e6955-bb45-5005-9056-3d6b9fc3a94b
-- title:
--   Split Place Local Group Elements Jacobi Bessel
-- statement:
--   Definitions and structural lemmas for Split Place Local Group Elements Jacobi Bessel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
section Witt
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (F₀ : Frame k S₀.rank Y)
def wβ : Matrix (Fin S.rank) (Y ⊕ (Fin ρ ⊕ Fin ρ)) k :=
  fromCols (d.j0.map p.π * F₀.β) (fromCols (d.jX.map p.π) (d.jY.map p.π))
def wγ : Matrix (Y ⊕ (Fin ρ ⊕ Fin ρ)) (Fin S.rank) k :=
  fromRows (F₀.γ * d.p0.map p.π) (fromRows (d.pX.map p.π) (d.pY.map p.π))
def wlev (Y : Type) (ρ : ℕ) : Y ⊕ (Fin ρ ⊕ Fin ρ) → ℕ :=
  Sum.elim (fun _ => ρ + 1) (Sum.elim (fun i => i.val + 1) fun i => 2 * ρ - i.val + 1)
def Tri (N : Matrix (Fin S.rank) (Fin S.rank) k) : Prop :=
  ∀ z z', wlev Y ρ z' ≤ wlev Y ρ z → (wγ p d F₀ * N * wβ p d F₀) z z' = 0
variable {p d F₀} {N : Matrix (Fin S.rank) (Fin S.rank) k}
end Witt
section Lin
variable {K : Type} [Field K] {Z : Type} [Fintype Z] [DecidableEq Z] {m : ℕ}
end Lin
variable {n : Type} [Fintype n] [DecidableEq n] {c ρ : ℕ}
end GlobalTheory.LocGrp


