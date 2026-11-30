-- Prove2me | Definitions.hex_de.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfSt
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfSt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:50:45.633062+00:00
-- url     : https://prove2.me/theorems/dea2c7fa-b9e5-53ec-adcd-c83817a951d6
-- title:
--   Chain Of St
-- statement:
--   Definitions and structural lemmas for Chain Of St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ChainOfSt.lean

import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
namespace PositivityTheory.RgBcC.LfSt.ChainPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def DC {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (ε : Mat n →ₗ[ℝ] (V →L[ℂ] V)) (Fr : Mat n → (V →L[ℂ] V))
    (f : Mat n → V) : Mat n → V :=
  fun x => ∑ p, ε (hb p) (Rd (hb p) f x + fderiv ℝ Fr 1 (hb p) (f x))
def kapL {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (ε : Mat n →ₗ[ℝ] (V →L[ℂ] V)) (Fr k : Mat n → (V →L[ℂ] V))
    (y : Mat n) : V →L[ℂ] V :=
  ∑ p, ε (hb p) * (Ld (hb p) k y + fderiv ℝ Fr 1 (hb p) * k y)
def kapR {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (ε : Mat n →ₗ[ℝ] (V →L[ℂ] V)) (Fr k : Mat n → (V →L[ℂ] V))
    (y : Mat n) : V →L[ℂ] V :=
  ∑ p, (-(Rd (hb p) k y) * ε (hb p) + k y * ε (hb p) * fderiv ℝ Fr 1 (hb p))
def DCinCE : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ) E Fr ε ι S Γ T, CxData lam E Fr ε ι S Γ T → ∀ f ∈ CE E, DC ε Fr f ∈ CE E
def DCwave : Prop :=
  GelComm → ∀ (n : ℕ) (lam : Fin n → ℤ) E Fr ε ι S Γ T, CxData lam E Fr ε ι S Γ T → ∀ u, IsWave E u →
    IsWave E fun t => DC ε Fr (u t)
def ParamInt : Prop :=
  ∀ (n : ℕ) (E : KMod n) (u : ℝ → Mat n → E.V), IsWave E u → ∀ (g : ℝ → ℝ) (T : ℝ), IsBump g T →
    ContDiffOn ℝ ∞ (fun x => ∫ t, (g t : ℂ) • u t x) (GLs n) ∧
    ∀ X, ∀ x ∈ GLs n, Rd X (fun x' => ∫ t, (g t : ℂ) • u t x') x = ∫ t, (g t : ℂ) • Rd X (u t) x
def ZopDC : Prop :=
  GelComm → ∀ (n : ℕ) (lam : Fin n → ℤ) E Fr ε ι S Γ T, CxData lam E Fr ε ι S Γ T →
    ∀ (h : Mat n → E.V), ContDiffOn ℝ ∞ h (GLs n) → ∀ w : List (Bool × ℕ),
      ContDiffOn ℝ ∞ (zOp w h) (GLs n) ∧ ∀ x ∈ GLs n, zOp w (DC ε Fr h) x = DC ε Fr (zOp w h) x
def ActDer : Prop :=
  Unimod → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n)
    (k : Mat n → (E.V →L[ℂ] E.V)) (f : Mat n → E.V), ContDiffOn ℝ ∞ k (GLs n) → PositivityTheory.RgBcC.Cpt k → ContDiffOn ℝ ∞ f (GLs n) →
    ContDiffOn ℝ ∞ (act μ E k f) (GLs n) ∧
    ∀ X, ∀ x ∈ GLs n, Rd X (act μ E k f) x = ∫ y : G n, Ld X k y.val (f (x * y.val)) ∂μ
def IBPAct : Prop :=
  Unimod → RCalc → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n)
    (k : Mat n → (E.V →L[ℂ] E.V)) (f : Mat n → E.V), ContDiffOn ℝ ∞ k (GLs n) → PositivityTheory.RgBcC.Cpt k → ContDiffOn ℝ ∞ f (GLs n) →
    ∀ X, ∀ x ∈ GLs n, ∫ y : G n, k y.val (Rd X f (x * y.val)) ∂μ = -∫ y : G n, Rd X k y.val (f (x * y.val)) ∂μ
def KapEquiv : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ) E Fr ε ι S Γ T, CxData lam E Fr ε ι S Γ T → ∀ (k : Mat n → (E.V →L[ℂ] E.V)),
    ContDiffOn ℝ ∞ k (GLs n) → (∀ y ∈ GLs n, ∀ k₂ : Matrix.unitaryGroup (Fin n) ℂ, k (y * k₂.1) = k y * E.ρ k₂) →
    ContinuousOn (kapL ε Fr k) (GLs n) ∧ ContinuousOn (kapR ε Fr k) (GLs n) ∧
    ∀ y ∈ GLs n, ∀ k₂ : Matrix.unitaryGroup (Fin n) ℂ,
      kapL ε Fr k (y * k₂.1) = kapL ε Fr k y * E.ρ k₂ ∧ kapR ε Fr k (y * k₂.1) = kapR ε Fr k y * E.ρ k₂
def ChainAsm : Prop :=
  DCinCE → DCwave → ParamInt → ZopDC → ActDer → IBPAct → KapEquiv → KerZero → Unimod → RCalc → LgFacts → ChainOf
end PositivityTheory.RgBcC.LfSt.ChainPf


