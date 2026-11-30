-- Prove2me | Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:43:52.413935+00:00
-- url     : https://prove2.me/theorems/44ded151-3d03-57a9-b155-f1bab6971cef
-- title:
--   Integral Jets Pairing
-- statement:
--   Definitions and structural lemmas for Integral Jets Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/IntegralJetsPairing.lean

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions NumberField
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetsPairing
def HasIntJets {σ : Type} {p : ℕ} [Fact p.Prime] (f : MvPowerSeries σ ℂ_[p]) : Prop :=
  ∀ α : σ →₀ ℕ, ‖(α.prod fun _ n => (n.factorial : ℂ_[p])) * MvPowerSeries.coeff α f‖ ≤ 1
def pairForm (D : D7) {p : ℕ} [Fact p.Prime] (N N' : ℕ) (u' : HH D → ℂ_[p]) :
    MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p] :=
  ∑ t : HH D, MvPowerSeries.C (u' t) *
    ∑ a : Fin N, ∑ b : Fin N', MvPowerSeries.X (((false, t), a, b) : (Bool × HH D) × Fin N × Fin N') *
      MvPowerSeries.X (((true, t), a, b) : (Bool × HH D) × Fin N × Fin N')
def CurveTie (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) : Prop :=
  TaylorLogMetric.IsCurveIdeal D cc ∧ TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ ∧ TaylorLogMetric.IsChi D χ
def LevelTie {D : D7} (Dx : DivX D) (u : D.what₂.Word) (μ : D.what₂.Tup) (O : GL3Theta.LiftObj D (D.chTw u μ)) : Prop :=
  ∀ q ∈ O.S, q = (D.mem u).A.T ∨ q ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) ∨ q ∈ Dx.Qp μ
def DualBases (D : D7) {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {N : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : Bool × HH D → Matrix (Fin N) (Fin N) D.host.E) : Prop :=
  (∀ s, TaylorLogMetric.LocBasisW D (TaylorLogMetric.tauEmb D lam (tauPl D s)) L (P s)) ∧
  ∀ (t : HH D) (a a' : Fin N),
    ∑ k, P (false, t) k a * D.host.conj (P (true, t) k a') = if a = a' then 1 else 0
def IsLineGen (D : D7) {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (c : D.what₂.Tau → ℂ)
    (g : Bool × HH D → ℂ_[p]) : Prop :=
  ∀ s, ∃ ε : ℂ_[p], ‖ε‖ = 1 ∧ g s = ε * TaylorLogMetric.lamC lam (c (tauPl D s))
open Classical in

def chgCoef (D : D7) {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {N N' : ℕ} (g : Bool × HH D → ℂ_[p])
    (P : Bool × HH D → Matrix (Fin N) (Fin N) D.host.E) (P' : Bool × HH D → Matrix (Fin N') (Fin N') D.host.E)
    (k : D.what₂.Tau × Fin N' × Fin N) (x : (Bool × HH D) × Fin N × Fin N') : ℂ_[p] :=
  if tauPl D x.1 = k.1 then
    g x.1 * TaylorLogMetric.tauEmb D lam (tauPl D x.1) (P' x.1 k.2.1 x.2.2) *
      TaylorLogMetric.tauEmb D lam (tauPl D x.1) ((P x.1)⁻¹ x.2.1 k.2.2)
  else 0
def SeriesTie {D : D7} {Dx : DivX D} {Tw : TwForms D} (E : KerEnt D Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (O : GL3Theta.LiftObj D (D.chTw u μ)) (w : D.what₂.places.Pl) (i : ℕ) : Prop :=
  ∃ g : Bool × HH D → ℂ_[D.what₂.places.resChar w], IsLineGen D (E.lam w) O.dgen g ∧
    ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)),
      ∃ (P : Bool × HH D → Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)
        (P' : Bool × HH D → Matrix (Fin (D.R.N (i + 1))) (Fin (D.R.N (i + 1))) D.host.E),
        DualBases D (E.lam w) (O.lat i c).1 P ∧ DualBases D (E.lam w) (O.lat (i + 1) c').1 P' ∧
        E.Th u μ w i c c' = linAt (chgCoef D (E.lam w) g P P') (TaylorLogMetric.pSer D (E.lam w) (O.Th i c c'))
def Shape {D : D7} {Dx : DivX D} {Tw : TwForms D} (E : KerEnt D Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (w : D.what₂.places.Pl) (i : ℕ) : Prop :=
  ∃ S : ℂ_[D.what₂.places.resChar w], ‖S‖ ≤ Real.sqrt (D.what₂.places.resChar w : ℝ) ∧
    ∃ u' : HH D → ℂ_[D.what₂.places.resChar w], (∀ t, ‖u' t‖ ≤ 1) ∧
      ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)),
        ∃ sg' : MvPowerSeries ((Bool × HH D) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[D.what₂.places.resChar w],
          HasIntJets sg' ∧
          E.Th u μ w i c c' =
            TaylorLogMetric.expMv (-(MvPowerSeries.C S * pairForm D (D.R.N i) (D.R.N (i + 1)) u')) * sg'
def shapeD_at (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw)
    {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) : Prop :=
  GL3Theta.InducedCMType D → GL3Theta.HostFieldConditions D → CurveTie D cc δ χ →
  ∀ (u : D.what₂.Word) (μ : D.what₂.Tup) (O : GL3Theta.LiftObj D (D.chTw u μ)), LevelTie Dx u μ O →
    ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = D.host.d → LevFree Dx u μ w →
      ∀ i, i < D.R.m → GL3Theta.liftTie D (TaylorLogMetric.tor0 D cc δ) (B.eNat χ) O i → SeriesTie E u μ O w i →
        Shape E u μ w i
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetsPairing


