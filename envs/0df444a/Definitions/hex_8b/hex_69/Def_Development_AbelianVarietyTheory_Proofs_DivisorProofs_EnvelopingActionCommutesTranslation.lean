-- Prove2me | Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T21:03:51.663007+00:00
-- url     : https://prove2.me/theorems/8b692a79-f333-5c66-bbef-f637b73e1a43
-- title:
--   Enveloping Action Commutes Translation
-- statement:
--   Definitions and structural lemmas for Enveloping Action Commutes Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingActionCommutesTranslation.lean

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
namespace GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
section Abstract
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
def JointSm (σ : 𝔸 →ₗ[ℝ] 𝔸) (s : 𝔸 → G) (Ψ : ℝ → G → ℂ) : Prop :=
  ∀ (g : G) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (c : P → 𝔸), ContDiff ℝ ∞ c →
    (∀ p, σ (c p) * c p = 1) → ContDiff ℝ ∞ fun q : ℝ × P => Ψ q.1 (g * s (c q.2))
def GoodOp (σ : 𝔸 →ₗ[ℝ] 𝔸) (j : L →ₗ[ℝ] 𝔸) (s : 𝔸 → G) (A : Module.End ℂ (smSub (expMap j s))) : Prop :=
  ∀ Ψ Ψ' : ℝ → smSub (expMap j s), JointSm σ s (fun t => (Ψ t).1) → JointSm σ s (fun t => (Ψ' t).1) →
    (∀ t x, HasDerivAt (fun t => (Ψ t).1 x) ((Ψ' t).1 x) t) →
    JointSm σ s (fun t => (A (Ψ t)).1) ∧ JointSm σ s (fun t => (A (Ψ' t)).1) ∧
      ∀ t x, HasDerivAt (fun t => (A (Ψ t)).1 x) ((A (Ψ' t)).1 x) t
end Abstract
section Concrete
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
end Concrete
end GlobalTheory.EnvCommLie


