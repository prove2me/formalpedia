-- Prove2me | solution 1 for GlobalTheory.AdelicU.Supp.splitIdemAd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:04:50.488756+00:00
-- url     : https://prove2.me/submissions/d0801dbc-c440-4043-8507-eb944b06d473

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Theorems.hex_91.hex_70.Thm_GlobalTheory_AdelicU_Supp_singleTens_mul
import Theorems.hex_f3.hex_9b.Thm_GlobalTheory_AdelicU_Supp_splitIdem_mul_eq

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
namespace GlobalTheory.AdelicU.Supp
theorem _root_.solution (h : IsCMExt F E σ) {v : HeightOneSpectrum (𝓞 F)} (τ : E →ₐ[F] Fv F v) (z : AF F ⊗[F] E) :
    splitIdemAd h τ * z = singleTens E v (splitProj τ (compFin F E v z) ⊗ₜ[F] (1 : E)) * splitIdemAd h τ := by
  rw [splitIdemAd, singleTens_mul, splitIdem_mul_eq, map_mul]
end GlobalTheory.AdelicU.Supp
