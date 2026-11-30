-- Prove2me | solution 1 for GlobalTheory.Doubling.mem_degPS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:43.623209+00:00
-- url     : https://prove2.me/submissions/4d018369-4fcd-4a30-88f0-8bc910277cc0

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_d3.hex_b4.Thm_GlobalTheory_Doubling_mem_degPSH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable (a : GL (Fin V.rank) (AE D))
namespace GlobalTheory.Doubling
theorem _root_.solution {μ : (AE D)ˣ →* Circle} {s : ℂ} {Φ : GA D (dblSp V) → ℂ} : Φ ∈ degPS V a μ s ↔
    (∀ (p : siegel V) (g : GA D (dblSp V)),
      Φ (p * g) = μ (aP V p) * npow (absA D (aP V p)) (s + (V.rank : ℂ) / 2) * Φ g) ∧
      Continuous Φ ∧ IsKFinite (Khat V a) Φ := mem_degPSH
end GlobalTheory.Doubling
