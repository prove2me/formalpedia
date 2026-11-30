-- Prove2me | Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:39:10.756426+00:00
-- url     : https://prove2.me/theorems/d7e06286-5596-552e-b8d8-96b586146e62
-- title:
--   Lat Basis All Of
-- statement:
--   Definitions and structural lemmas for Lat Basis All Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllOf.lean

import Mathlib
import Definitions.hex_67.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplitLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
section Gen
variable {K : Type} [Field K] (O : ValuationSubring K) {n : Type} [Fintype n] [DecidableEq n]
end Gen
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
abbrev OpX : ValuationSubring (FpX X p) := p.1.adicCompletionIntegers X.B.I.F
def iota1 : X.B.I.E →+* FpX X p := (th1 X p θ).comp (inclR (FpX X p))
def iota2 : X.B.I.E →+* FpX X p := (th2 X p θ).comp (inclR (FpX X p))
def Mlat1 : Submodule (OpX X p) (Fin X.B.I.n → FpX X p) :=
  Submodule.span (OpX X p) ((fun l : Fin X.B.I.n → X.B.I.E => fun j => iota1 X p θ (l j)) ''
    (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
def Mlat2 : Submodule (OpX X p) (Fin X.B.I.n → FpX X p) :=
  Submodule.span (OpX X p) ((fun l : Fin X.B.I.n → X.B.I.E => fun j => iota2 X p θ (l j)) ''
    (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
def LatSplitP : Prop :=
  ∀ x : Fin X.B.I.n → TpX X p, x ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) ↔
    (fun j => th1 X p θ (x j)) ∈ Mlat1 X p θ ∧ (fun j => th2 X p θ (x j)) ∈ Mlat2 X p θ
def LatFreeP : Prop :=
  ∃ P : GL (Fin X.B.I.n) (FpX X p), ∀ y, y ∈ Mlat1 X p θ ↔
    ∀ i, (((P⁻¹ : GL (Fin X.B.I.n) (FpX X p)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (FpX X p)) *ᵥ y) i ∈ OpX X p
def LatDualP : Prop :=
  ∀ z, z ∈ Mlat2 X p θ ↔ ∀ y ∈ Mlat1 X p θ, z ⬝ᵥ (J1 X p θ *ᵥ y) ∈ OpX X p
end Loc
end MassDataIdxSteps


