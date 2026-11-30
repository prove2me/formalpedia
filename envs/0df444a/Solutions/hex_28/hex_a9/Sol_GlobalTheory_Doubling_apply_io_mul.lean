-- Prove2me | solution 1 for GlobalTheory.Doubling.apply_io_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:23:00.592134+00:00
-- url     : https://prove2.me/submissions/66bd87b7-d9ac-4ef5-8c2b-2d03924747c8

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_05.hex_21.Thm_GlobalTheory_Doubling_apply_ioH_mul
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl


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
theorem _root_.solution {μ : (AE D)ˣ →* Circle} {s : ℂ} {Φ : GA D (dblSp V) → ℂ} (hΦ : Φ ∈ degPS V a μ s)
    (x g g' : GA D V) : Φ (io V (x * g, x * g')) = μ (detA V x) * Φ (io V (g, g')) :=
  apply_ioH_mul (gram_hdbl V) (absE_conjUnit _) (isHermND_gram V).2 hΦ x g g'
end GlobalTheory.Doubling
