-- Prove2me | solution 1 for GlobalTheory.AdelicU.Supp.isPlaceIdem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:06:04.059136+00:00
-- url     : https://prove2.me/submissions/f12cf88b-9679-4d35-ae20-c70e4a3c021e

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Theorems.hex_6d.hex_9c.Thm_GlobalTheory_AdelicU_Supp_isPlaceIdem_placeIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {σ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult GlobalTheory.IdemModTwo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.AdelicU.Supp
theorem _root_.solution {ε : AF D.host.F} : IsPlaceIdem D v ε ↔ ε = placeIdem v := by
  refine ⟨?_, fun e => e ▸ isPlaceIdem_placeIdem D v⟩
  rintro ⟨α, rfl, h1, h2⟩
  refine congrArg (pairA _ 0) (af_ext fun u => ?_)
  by_cases e : u = v
  · subst e; rw [h1, evalV_singleFin_self]
  · rw [h2 u e, evalV_singleFin_ne e]
end GlobalTheory.AdelicU.Supp
