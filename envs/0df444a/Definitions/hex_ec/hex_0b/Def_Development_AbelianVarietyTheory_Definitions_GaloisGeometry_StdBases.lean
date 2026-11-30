-- Prove2me | Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:19:07.165578+00:00
-- url     : https://prove2.me/theorems/ec0b796a-1d58-4020-b798-d22ecc90ab70
-- title:
--   Std Bases
-- statement:
--   Definitions and structural lemmas for Std Bases, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/StdBases.lean

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
namespace GlobalTheory.KerStd
def StdBases (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) : Prop :=
  (∀ τ, LocBasisW D (tauEmb D lam τ) L (P τ)) ∧
  ((IsResidueClassZero D p ∨ IsSg D p) → ∀ z : Bool × HH D,
    ((P (tauPl D (posPl D p z 1))).map D.host.conj).transpose * P (tauPl D z) = 1) ∧
  (p = D.host.d → DualB D P)
def stdSer (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ} (κ : D.what₂.Tau → ℂ_[p])
    (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E)
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) : MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p] :=
  atLin (fun k (j : (Bool × HH D) × Fin N × Fin N') =>
    κ k.1 * chgB D lam P P' k ((0 : ZMod 1), (tauPl D j.1, j.2))) (fun j => MvPowerSeries.X j) F
def StdScal (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (s : D.what₂.Tau → ℂ) (κ : D.what₂.Tau → ℂ_[p]) : Prop :=
  (∀ τ, ‖κ τ‖ = ‖lamC lam (s τ)‖) ∧ ((IsResidueClassZero D p ∨ IsSg D p) → ∀ τ, κ τ = 1)
abbrev ThFam (D : D7) : Type :=
  ∀ u μ (w : D.what₂.places.Pl) (i : ℕ), (D.chTw u μ).cls i → (D.chTw u μ).cls (i + 1) →
    MvPowerSeries ((Bool × HH D) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[D.what₂.places.resChar w]
def ThStd {D : D7} {Dx : DivX D} {Tw : TwForms D} (E : KerEnt D Dx Tw)
    (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (Th : ThFam D) : Prop :=
  ∀ u μ w, LevFree Dx u μ w →
    ∃ (P : ∀ i, (D.chTw u μ).cls i → D.what₂.Tau → Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)
      (κ : D.what₂.Tau → ℂ_[D.what₂.places.resChar w]),
      (∀ i, i ≤ D.R.m → ∀ c, StdBases D (E.lam w) ((O u μ).lat i c).1 (P i c)) ∧
      StdScal D (E.lam w) (O u μ).dgen κ ∧
      ∀ i, i < D.R.m → ∀ c c', Th u μ w i c c' =
        stdSer D (E.lam w) κ (P i c) (P (i + 1) c') (pSer D (E.lam w) ((O u μ).Th i c c'))
end GlobalTheory.KerStd


