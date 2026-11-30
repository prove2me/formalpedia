-- Prove2me | solution 1 for Formalism.IndefR.NX.intLift_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:46:34.827216+00:00
-- url     : https://prove2.me/submissions/b8883800-880c-4f58-b489-0389fa8c9754

import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX Formalism.L2.Col
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable {F : Type} [CommRing F]
namespace Formalism.IndefR.NX
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L⁺)) (y : v.adicCompletion L⁺)
    (h : y ∈ v.adicCompletionIntegers L⁺) : intLift v y = ⟨y, h⟩ := by
  unfold intLift
  rw [dif_pos h]
end Formalism.IndefR.NX
