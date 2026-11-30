-- Prove2me | solution 1 for GlobalTheory.Doubling.matHom_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:27.062139+00:00
-- url     : https://prove2.me/submissions/6c0c5627-0503-4ae1-a52c-9da88eacdf36

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing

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
theorem _root_.solution (g g' : GA D V) : Formalism.L2.Theta.matHom (dblSp V) (io V (g, g')) =
    blkGL finSumFinEquiv (Formalism.L2.Theta.matHom V g, Formalism.L2.Theta.matHom V g') := rfl
end GlobalTheory.Doubling
