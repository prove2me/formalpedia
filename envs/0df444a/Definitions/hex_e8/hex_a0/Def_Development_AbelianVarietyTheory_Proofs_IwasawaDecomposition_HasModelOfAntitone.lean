-- Prove2me | Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:41:06.067361+00:00
-- url     : https://prove2.me/theorems/e8a064f6-dd90-5da4-ace3-f4549b41f85c
-- title:
--   Has Model Of Antitone
-- statement:
--   Definitions and structural lemmas for Has Model Of Antitone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
namespace GlobalTheory.CompactDS
variable {N : ℕ}
section Abstract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def compress (T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E)) (S : Submodule ℂ E) (g : Matrix (Fin N) (Fin N) ℂ) :
    S →L[ℂ] S := (S.orthogonalProjectionOnto.comp (T g)).comp S.subtypeL
end Abstract
def torus (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)
def chr (μ θ : Fin N → ℝ) : ℂ := Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I)
def HasModel (Λ : Fin N → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : Matrix (Fin N) (Fin N) ℂ → Matrix ι ι ℂ)
    (wt : ι → Fin N → ℝ) (v : ι → ℂ),
    ρ 1 = 1 ∧ (∀ a b, ρ (a * b) = ρ a * ρ b) ∧ (∀ g, ρ gᴴ = (ρ g)ᴴ) ∧
    (∀ i j, ContinuousOn (fun g => ρ g i j) (Matrix.unitaryGroup (Fin N) ℂ : Set _)) ∧
    (∀ θ, ρ (torus θ) = Matrix.diagonal fun i => chr (wt i) θ) ∧ v ≠ 0 ∧
    (∀ θ, ρ (torus θ) *ᵥ v = chr Λ θ • v) ∧ ∀ g i, (ρ g *ᵥ v) i ≠ 0 → CDom (allPos N) (wt i) Λ
end GlobalTheory.CompactDS


