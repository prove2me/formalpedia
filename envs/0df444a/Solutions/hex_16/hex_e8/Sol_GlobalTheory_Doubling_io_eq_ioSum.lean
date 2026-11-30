-- Prove2me | solution 1 for GlobalTheory.Doubling.io_eq_ioSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:38.114997+00:00
-- url     : https://prove2.me/submissions/6541a2df-712d-453a-ada8-967abab44b2f

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_14.hex_d0.Thm_GlobalTheory_Doubling_matHom_io
import Theorems.hex_82.hex_61.Thm_GlobalTheory_Doubling_matHom_ioSum
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective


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
theorem _root_.solution (g : GA D V) (g' : GA D (negSp V)) : ioSum V (negSp V) (g, g') = io V (g, negEquiv V g') :=
  matHom_injective _ D.sp.cm.sig (dblSp V).gram ((matHom_ioSum V (negSp V) g g').trans (matHom_io V g (negEquiv V g')).symm)
end GlobalTheory.Doubling
