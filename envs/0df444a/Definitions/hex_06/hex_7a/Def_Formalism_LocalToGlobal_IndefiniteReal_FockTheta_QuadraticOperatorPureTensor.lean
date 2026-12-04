-- Prove2me | Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:58.843323+00:00
-- url     : https://prove2.me/theorems/067a7c4a-c5d8-5073-a6ea-62b921d157e8
-- title:
--   Quadratic Operator Pure Tensor
-- statement:
--   Definitions and structural lemmas for Quadratic Operator Pure Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
namespace Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Defs
variable {m n : ℕ}
def dzPol (τ : D.what₂.Tau) (BS : Matrix (Fin n) (Fin n) ℂ) (BT : Matrix (Fin m) (Fin m) ℂ) (pS pT : ℕ)
    (z : Matrix (Fin m) (Fin n) ℂ) (P : MvPolynomial (FVar D m n) ℂ) : MvPolynomial (FVar D m n) ℂ :=
  MvPolynomial.C ((fockScale D τ : ℂ) / 2) * ∑ k : Fin m × Fin n,
    (MvPolynomial.C (fCoord BS BT pS pT z k) * MvPolynomial.X (τ, k.1, k.2) * P -
      MvPolynomial.C (starRingEnd ℂ (fCoord BS BT pS pT z k)) * MvPolynomial.pderiv (τ, k.1, k.2) P)
def dOm {S T : HSp D} (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (τ : D.what₂.Tau)
    (XS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (XT : Matrix (Fin T.rank) (Fin T.rank) ℂ) (F : WO S T → ℂ) :
    WO S T → ℂ :=
  fun x => deriv (fun t : ℝ => om (oneP θ S τ XS t, oneP θ T τ XT t) F x) 0
def IsVacTh (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (sT : Matrix (Fin T.rank) (Fin T.rank) ℂ) (τ : D.what₂.Tau) (f : WO S T → ℂ) : Prop :=
  IsThetaFunO ψ S T f ∧ IsFockVacAt (heisO ψ S T) θ τ (cplxO sS sT) f
end Defs
section Steps
def QuadCommPol (D : D7) : Prop :=
  ∀ (m n pS pT : ℕ) (τ : D.what₂.Tau) (GS sS BS XS : Matrix (Fin n) (Fin n) ℂ) (GT sT BT XT : Matrix (Fin m) (Fin m) ℂ),
    IsONBasis GS sS BS pS → IsONBasis GT sT BT pT → XSᴴ * GS + GS * XS = 0 → XTᴴ * GT + GT * XT = 0 →
    ∀ (z : Matrix (Fin m) (Fin n) ℂ) (P : MvPolynomial (FVar D m n) ℂ),
      quadOp τ sS BS XS sT BT XT pS pT (dzPol τ BS BT pS pT z P) -
          dzPol τ BS BT pS pT z (quadOp τ sS BS XS sT BT XT pS pT P) =
        dzPol τ BS BT pS pT (adX XS XT z) P
def FCoordFacts : Prop :=
  ∀ (m n pS pT : ℕ) (GS sS BS : Matrix (Fin n) (Fin n) ℂ) (GT sT BT : Matrix (Fin m) (Fin m) ℂ),
    IsONBasis GS sS BS pS → IsONBasis GT sT BT pT →
    (∀ (z : Matrix (Fin m) (Fin n) ℂ) (k : Fin m × Fin n),
      fCoord BS BT pS pT (cplxO sS sT z) k = Complex.I * fCoord BS BT pS pT z k) ∧
    ∀ (i : Fin m) (c : Fin n) (k : Fin m × Fin n), fCoord BS BT pS pT (unitMap BS BT i c) k = if k = (i, c) then 1 else 0
def DRhoPoly (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) sS sT BS BT (pS pT : D.what₂.Tau → ℕ),
    PairSetup ψ θ S T sS sT BS BT pS pT →
    ∀ (τ : D.what₂.Tau) (f : WO S T → ℂ), IsThetaFunO ψ S T f → IsFockVacAt (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) f →
      ∀ (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (P : MvPolynomial (FVar D T.rank S.rank) ℂ),
        dRho (heisO ψ S T) θ τ z (pureTensorO ψ θ S T sS sT BS BT f P) =
          pureTensorO ψ θ S T sS sT BS BT f (dzPol τ (BS τ) (BT τ) (pS τ) (pT τ) z P)
def HeisFarDRho (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsStdChar D ψ (-1) → IsInfFam θ → LineAtExists D →
    ∀ (S T : HSp D) (τ : D.what₂.Tau) (w : WO S T), compAt θ τ w = 0 →
      ∀ (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (F : WO S T → ℂ), IsThetaFunO ψ S T F →
        dRho (heisO ψ S T) θ τ z (heisO ψ S T w F) = heisO ψ S T w (dRho (heisO ψ S T) θ τ z F)
def OmSmoothO (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsInfFam θ → IsWeilDatumO ψ S T χS χT om →
    ∀ (τ : D.what₂.Tau) (XS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (XT : Matrix (Fin T.rank) (Fin T.rank) ℂ),
      XS ∈ lieAt S τ → XT ∈ lieAt T τ → ∀ F : WO S T → ℂ, IsThetaFunO ψ S T F →
        (∀ x, DifferentiableAt ℝ (fun t : ℝ => om (oneP θ S τ XS t, oneP θ T τ XT t) F x) 0) ∧
          IsThetaFunO ψ S T (dOm om θ τ XS XT F)
open Classical in

def OmDerDRho (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsInfFam θ → IsWeilDatumO ψ S T χS χT om →
    ∀ (τ : D.what₂.Tau) (XS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (XT : Matrix (Fin T.rank) (Fin T.rank) ℂ),
      XS ∈ lieAt S τ → XT ∈ lieAt T τ →
      ∀ (τ' : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (F : WO S T → ℂ), IsThetaFunO ψ S T F →
        dOm om θ τ XS XT (dRho (heisO ψ S T) θ τ' z F) - dRho (heisO ψ S T) θ τ' z (dOm om θ τ XS XT F) =
          if τ' = τ then dRho (heisO ψ S T) θ τ (adX XS XT z) F else 0
def OmDerFar (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsInfFam θ → IsWeilDatumO ψ S T χS χT om →
    ∀ (τ : D.what₂.Tau) (XS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (XT : Matrix (Fin T.rank) (Fin T.rank) ℂ),
      XS ∈ lieAt S τ → XT ∈ lieAt T τ → ∀ w : WO S T, compAt θ τ w = 0 →
        ∀ F : WO S T → ℂ, IsThetaFunO ψ S T F →
          dOm om θ τ XS XT (heisO ψ S T w F) = heisO ψ S T w (dOm om θ τ XS XT F)
def OmDerSkew (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsInfFam θ → IsWeilDatumO ψ S T χS χT om →
    ∀ (τ : D.what₂.Tau) (XS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (XT : Matrix (Fin T.rank) (Fin T.rank) ℂ),
      XS ∈ lieAt S τ → XT ∈ lieAt T τ →
      ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
        ∀ F G : WO S T → ℂ, IsThetaFunO ψ S T F → IsThetaFunO ψ S T G →
          ∫ w in 𝓕, dOm om θ τ XS XT F w * starRingEnd ℂ (G w) ∂μ =
            -∫ w in 𝓕, F w * starRingEnd ℂ (dOm om θ τ XS XT G w) ∂μ
def VacSchur (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) sS sT BS BT (pS pT : D.what₂.Tau → ℕ),
    PairSetup ψ θ S T sS sT BS BT pS pT → ∀ (τ : D.what₂.Tau) (Φ : (WO S T → ℂ) → (WO S T → ℂ)),
      (∀ f, IsVacTh ψ θ S T (sS τ) (sT τ) τ f → IsVacTh ψ θ S T (sS τ) (sT τ) τ (Φ f)) →
      (∀ f g (c : ℂ), IsVacTh ψ θ S T (sS τ) (sT τ) τ f → IsVacTh ψ θ S T (sS τ) (sT τ) τ g →
        Φ (f + c • g) = Φ f + c • Φ g) →
      (∀ w : WO S T, compAt θ τ w = 0 → ∀ f, IsVacTh ψ θ S T (sS τ) (sT τ) τ f →
        Φ (heisO ψ S T w f) = heisO ψ S T w (Φ f)) →
      (∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
        ∀ f g, IsVacTh ψ θ S T (sS τ) (sT τ) τ f → IsVacTh ψ θ S T (sS τ) (sT τ) τ g →
          ∫ w in 𝓕, Φ f w * starRingEnd ℂ (g w) ∂μ = -∫ w in 𝓕, f w * starRingEnd ℂ (Φ g w) ∂μ) →
      ∃ c : ℂ, ∀ f, IsVacTh ψ θ S T (sS τ) (sT τ) τ f → Φ f = c • f
end Steps
section Help
open Formalism.IndefR.Fock.Alg
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
end Help
section PolHelp
variable {m n : ℕ}
end PolHelp
section Assembly
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
def q1Op (aP : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)) (τ : D.what₂.Tau)
    (N : Fin m × Fin n → Fin m × Fin n → ℂ) (F : Mx D m n → ℂ) : Mx D m n → ℂ :=
  ∑ p : (Fin m × Fin n) × (Fin m × Fin n), (N p.1 p.2 / 2) • aP (τ, p.1.1, p.1.2) (aP (τ, p.2.1, p.2.2) F)
def ipF {X : Type} [MeasurableSpace X] (μ : Measure X) (𝓕 : Set X) (F G : X → ℂ) : ℂ :=
  ∫ w in 𝓕, F w * starRingEnd ℂ (G w) ∂μ
section Gen
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}
end Gen
end Assembly
section FCoordPf
end FCoordPf
section Coords
variable {m n : ℕ}
def twF (pS pT : ℕ) (k : Fin m × Fin n) (c : ℂ) : ℂ := if PosF pS pT k.1 k.2 then c else starRingEnd ℂ c
end Coords
section QuadGen
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]
def qGen (ι : K → σ) (M N : K → K → ℂ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ k, ∑ l, (MvPolynomial.C (M k l) * MvPolynomial.X (ι k) * MvPolynomial.pderiv (ι l) P +
    MvPolynomial.C (N k l / 2) * MvPolynomial.X (ι k) * MvPolynomial.X (ι l) * P -
    MvPolynomial.C (starRingEnd ℂ (N k l) / 2) * MvPolynomial.pderiv (ι k) (MvPolynomial.pderiv (ι l) P))
def dGen (ι : K → σ) (c d : K → ℂ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ k, (MvPolynomial.C (c k) * MvPolynomial.X (ι k) * P - MvPolynomial.C (d k) * MvPolynomial.pderiv (ι k) P)
end QuadGen
section QuadPf
variable {m n : ℕ}
end QuadPf
section DRhoPf
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
end DRhoPf
section HeisFar
open Formalism.IndefR.Fock.DRho
end HeisFar
section OmFar
open Formalism.IndefR.Fock.DRho
open scoped TensorProduct
def AtOnly (V : HSp D) (τ : D.what₂.Tau) (g : GA D V) : Prop :=
  g ∈ GinfC V ∧ ∀ ρ, ρ ≠ τ → compAt (Eqv.thetaC D) ρ (Formalism.L2.Theta.mt V g) = 1
end OmFar
end Formalism.IndefR.Fock.Der
end


