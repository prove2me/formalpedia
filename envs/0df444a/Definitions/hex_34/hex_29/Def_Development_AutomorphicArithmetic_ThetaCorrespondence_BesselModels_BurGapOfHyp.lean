-- Prove2me | Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:57.047227+00:00
-- url     : https://prove2.me/theorems/3429b1e2-e5aa-5cbb-af94-0e5021265d12
-- title:
--   Bur Gap Of Hyp
-- statement:
--   Definitions and structural lemmas for Bur Gap Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BurGapOfHyp.lean

import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants GlobalTheory.SmVec Matrix GlobalTheory.RealBessel
namespace UpperTheory.Lit.Bur
def IsGapDS {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : Matrix (Fin n) (Fin n) ℂ)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (h : ℝ) : Prop :=
  ∃ (ε : Fin n → Bool) (lam : Fin n → ℝ) (fr : Matrix (Fin n) (Fin n) ℂ), IsUnit fr ∧
    frᴴ * Formalism.REAL.Jm ε * fr = J ∧ Formalism.QuantumDeterminants.IsHCParam lam ∧ Formalism.QuantumDeterminants.GapAtLeast ε lam h ∧
    Formalism.MainNotions.S.IsDS ε lam (fun g => σ (fr⁻¹ * g * fr))
def IsCompactCfg {n m : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (J₀ : Matrix (Fin m) (Fin m) ℂ) (z : Fin n → ℂ) : Prop :=
  1 ≤ m ∧
    (((Formalism.QuantumDeterminants.herm J z z).re < 0 ∧ ∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re) ∨
      (0 < (Formalism.QuantumDeterminants.herm J z z).re ∧ ∀ x : Fin m → ℂ, x ≠ 0 → (Formalism.QuantumDeterminants.herm J₀ x x).re < 0))
def BurGap : Prop :=
  ∀ (n m r : ℕ) (J : Matrix (Fin n) (Fin n) ℂ) (J₀ : Matrix (Fin m) (Fin m) ℂ) (F : Matrix (Fin n) (Fin m) ℂ)
    (e : Matrix (Fin n) (Fin r) ℂ) (z : Fin n → ℂ), IsFrame J J₀ F e z → IsCompactCfg J J₀ z →
    ∀ χ : Matrix (Fin n) (Fin n) ℂ → ℂ, IsGeneric J e z χ →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UH J) σ →
      IsIrredOn (UH J) σ → ∀ h : ℝ, 120 * (n : ℝ) ^ 3 ≤ h → IsGapDS J σ h →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (π₀ : Matrix (Fin m) (Fin m) ℂ → Module.End ℂ W), IsContIrred (UH J₀) π₀ →
      Module.rank ℂ (besselForms J J₀ F e χ σ π₀ (smSub J σ)) ≤ 1
def BurGapPos : Prop :=
  ∀ (n m r : ℕ) (J : Matrix (Fin n) (Fin n) ℂ) (J₀ : Matrix (Fin m) (Fin m) ℂ) (F : Matrix (Fin n) (Fin m) ℂ)
    (e : Matrix (Fin n) (Fin r) ℂ) (z : Fin n → ℂ), IsFrame J J₀ F e z → 1 ≤ m → (Formalism.QuantumDeterminants.herm J z z).re < 0 →
    (∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re) →
    ∀ χ : Matrix (Fin n) (Fin n) ℂ → ℂ, IsGeneric J e z χ →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UH J) σ →
      IsIrredOn (UH J) σ → ∀ h : ℝ, 120 * (n : ℝ) ^ 3 ≤ h → IsGapDS J σ h →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (π₀ : Matrix (Fin m) (Fin m) ℂ → Module.End ℂ W), IsContIrred (UH J₀) π₀ →
      Module.rank ℂ (besselForms J J₀ F e χ σ π₀ (smSub J σ)) ≤ 1
end UpperTheory.Lit.Bur


