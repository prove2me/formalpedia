-- Prove2me | Definitions.hex_e8.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinNorm
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:45:07.67931+00:00
-- url     : https://prove2.me/theorems/e88291b7-89c0-5f93-bd67-dee8015445d4
-- title:
--   Carrier Joint Pin Norm
-- statement:
--   Definitions and structural lemmas for Carrier Joint Pin Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointPinNorm.lean

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
namespace Formalism.L2.SG.Pf.Carrier.JointPinNorm
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.EnergyFinal Formalism.L2.SG.Pf.Carrier.EnergyPlace
  Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Bessel
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
def qDiag (q : (Fin r → ℂ) × ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.diagonal (Fin.snoc (α := fun _ => ℂ) q.1 q.2)
def OrbDirac : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (γ : Formalism.FourierDecayAlt.B.Mat k r),
    γ ∈ Formalism.FourierDecayAlt.B.GV k r → ∀ F : Formalism.FourierDecayAlt.B.Mat k r → (Wq →L[ℂ] Wp),
      Formalism.FourierDecayAlt.D.orbJ D γ (Measure.dirac (Matrix.of.symm (1 : Formalism.FourierDecayAlt.B.Mat k r))) F = Formalism.FourierDecayAlt.B.JF D F γ
def HSsgs : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq)
    (F : Formalism.FourierDecayAlt.B.Mat k r → (Wq →L[ℂ] Wp)) (p : Formalism.FourierDecayAlt.B.SS k r), D.inSS p → ∀ g : Formalism.FourierDecayAlt.B.Mat k r,
      ‖Formalism.FourierDecayAlt.B.hsVec (Formalism.FourierDecayAlt.B.JF D F (Formalism.FourierDecayAlt.B.sgs p g))‖ = ‖Formalism.FourierDecayAlt.B.hsVec (Formalism.FourierDecayAlt.B.JF D F g)‖
def CosetOf : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (γ : Formalism.FourierDecayAlt.B.Mat k r),
    γ ∈ Formalism.FourierDecayAlt.B.GV k r → ∀ q ∈ Formalism.FourierDecayAlt.JF.QDom k r D.z D.z', Formalism.QuantumDeterminants.Zhat k r D.z D.z' γ = qDiag q →
      ∃ p, D.inSS p ∧ γ = Formalism.FourierDecayAlt.B.sgs p (Formalism.FourierDecayAlt.B.gq D q)
def RelDiag : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (γ : Formalism.FourierDecayAlt.B.Mat k r) (d : Fin (r + 1) → ℂ),
    γ ∈ Formalism.FourierDecayAlt.B.GV k r → (∀ a, d a ≠ 0) → Formalism.QuantumDeterminants.Zhat k r D.z D.z' γ = Matrix.diagonal d →
      Formalism.FourierDecayAlt.C6.IsRelevant D γ
end Bessel
section BesselPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end BesselPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
def StOne (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ (v : InfinitePlace X.B.I.F) (g : Formalism.REAL.UJ (X.B.I.ε v)) (cv : Fin (D.R.rS + 1) → ℂ), cv ∈ GoodV u u' →
    Zhat (X.B.I.ε v) (frm X u 1 v) (frm X u' 1 v) (uMat g) = Matrix.diagonal cv →
    StSet (NV X u v) (NV X u' v) g = {1}
def ZhatTr (P : Parts X u u') (hr : P.S.G.r = D.R.rS) : Prop :=
  P.FromX → 0 < P.S.g →
  ∀ (v : InfinitePlace X.B.I.F) (g : Formalism.REAL.UJ (X.B.I.ε v)) (cv : Fin (D.R.rS + 1) → ℂ), cv ∈ GoodV u u' →
    Zhat (X.B.I.ε v) (frm X u 1 v) (frm X u' 1 v) (uMat g) = Matrix.diagonal cv →
    trG (P.Q v) (P.Qi v) g ∈ Formalism.FourierDecayAlt.B.GV P.S.G.k P.S.G.r ∧
    Formalism.QuantumDeterminants.Zhat P.S.G.k P.S.G.r (P.T (P.τ.symm v)).base.z (P.T (P.τ.symm v)).base.z' (trG (P.Q v) (P.Qi v) g) =
      qDiag (phiQ P hr cv) ∧
    phiQ P hr cv ∈ Formalism.FourierDecayAlt.JF.QDom P.S.G.k P.S.G.r (P.T (P.τ.symm v)).base.z (P.T (P.τ.symm v)).base.z'
end Formalism.L2.SG.Pf.Carrier.JointPinNorm


