-- Prove2me | Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:31:13.238989+00:00
-- url     : https://prove2.me/theorems/5d595e64-2e56-5dd1-b50e-a550b67a97d9
-- title:
--   Theta CD
-- statement:
--   Definitions and structural lemmas for Theta CD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCD.lean

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def RapidInt (D : D7) : Prop := ∀ (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), μ.IsHaarMeasure →
  IsFundamentalDomain (GQ V) 𝓕 μ → ∀ f F : GA D V → ℂ, IsAutFun V f →
    (∃ N : ℕ, ∀ x, ∃ C : ℝ, ∀ g ∈ GinfC V, ‖f (x * g)‖ ≤ C * (1 + normInf (th0 D) V g) ^ N) →
    IsAutFunSm (th0 D) V F → IsCuspFun V F → IntegrableOn (fun h => f h * F h) 𝓕 μ
def CuspBdd (D : D7) : Prop := ∀ (V : HSp D) (F : GA D V → ℂ), IsAutFunSm (th0 D) V F → IsCuspFun V F → ∃ C, ∀ g, ‖F g‖ ≤ C
variable {D : D7}
section Gen
end Gen
section Emb
variable {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (hι : HSpace.IsIsomEmb B A ι) {s : GA D B → GA D A}
  (hs : ∀ h, EmbRel A B ι (s h) h)
include hι hs
end Emb
end Formalism.L2.Fam.ThC
end


