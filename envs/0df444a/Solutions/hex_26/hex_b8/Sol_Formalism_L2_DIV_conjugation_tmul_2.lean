-- Prove2me | solution 2 for Formalism.L2.DIV.conjugation_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:58.154364+00:00
-- url     : https://prove2.me/submissions/2c614de4-1dd4-43ae-868d-216a89ad7bab

import Mathlib
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Formalism.UG Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.UG.P
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
theorem solution (σ : E →ₐ[F] E) (e : E) (a : 𝔸) : sigR σ 𝔸 (e ⊗ₜ[F] a) = σ e ⊗ₜ[F] a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
