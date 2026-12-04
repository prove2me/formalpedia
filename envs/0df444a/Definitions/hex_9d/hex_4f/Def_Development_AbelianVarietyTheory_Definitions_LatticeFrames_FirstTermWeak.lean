-- Prove2me | Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FirstTermWeak
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_FirstTermWeak
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:01:59.581542+00:00
-- url     : https://prove2.me/theorems/9d4fc465-c681-513e-823d-9f5e0ed82f0a
-- title:
--   First Term Weak
-- statement:
--   Definitions and structural lemmas for First Term Weak, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FirstTermWeak.lean

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_e5.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalVolumeLift
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RegSW
def FirstTermWeak : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A T T' : HSp D) (t : ℕ) (d : HypDec T T' t), T.rank + T'.rank = 2 * A.rank → T'.rank < T.rank → 0 < T'.rank →
  ∀ (χ : (AE D)ˣ →* Circle) (ω : GA D (dblSp A) × GA D T →* Module.End ℂ (WO (dblSp A) T → ℂ)) (ω' : GA D (dblSp A) × GA D T' →* Module.End ℂ (WO (dblSp A) T' → ℂ)), IsWeilDatumO ψ (dblSp A) T 1 χ ω → IsWeilDatumO ψ (dblSp A) T' 1 χ ω' →
  ∀ (a : GL (Fin A.rank) (AE D)) (b : GL (Fin T.rank) (AE D)), IsMaj A a → IsMaj T b → HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a) → HasIw d (Kmax T b) →
  ∀ (μ₀ : Measure (WO A T)) (𝓕₀ : Set (WO A T)), IsCovolOne (ratL T A) μ₀ 𝓕₀ →
  ∀ m : Measure (GA D T'), m.IsHaarMeasure →
  ∀ θ : InfFam D, IsInfFam θ →
  ∀ (sS : RealMat (dblSp A)) (sT : RealMat T), (∀ τ, IsCartanInv (gramAt D (dblSp A) τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → (∀ k ∈ Khat A a, ∀ τ, compAt θ τ (Formalism.L2.Theta.mt (dblSp A) k) * sS τ = sS τ * compAt θ τ (Formalism.L2.Theta.mt (dblSp A) k)) → (IsAniso T' ∨ ∃ (T₀ : HSp D) (r' : ℕ) (d₀ : HypDec T' T₀ r') (b' : GL (Fin T'.rank) (AE D)), IsAniso T₀ ∧ 0 < r' ∧ IsMaj T' b' ∧ HasIw d₀ (Kmax T' b')) →
  ∀ φ, IsFockVec ψ θ (dblSp A) T sS sT φ → IsKFinVec ω (Khat A a) φ →
    ∃ (Ψ : WO (dblSp A) T' → ℂ) (B : GA D (dblSp A) → ℂ), IsThetaFunO ψ (dblSp A) T' Ψ ∧ IsKFinVec ω' (Khat A a) Ψ ∧ (∃ (E : GA D T' → ℂ → ℂ) (c : ℂ → ℂ) (s₀ : ℂ) (σ : ℝ), (∀ s : ℂ, σ < s.re →
  ∀ g, ThetaPairConv ω' m Ψ (fun h => E h s) g) ∧
      ∀ g, ResidueAt (fun s => c s * thetaPair ω' m Ψ (fun h => E h s) g) s₀ (B g)) ∧
      EisCoeffAt A (flat A a (swSec A T ω μ₀ 𝓕₀ φ) (sZero A T)) (sZero A T) (-1) B
end GlobalTheory.RegSW
end


