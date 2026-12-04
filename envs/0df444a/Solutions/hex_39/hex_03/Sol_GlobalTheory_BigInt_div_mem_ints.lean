-- Prove2me | solution 1 for GlobalTheory.BigInt.div_mem_ints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:34:36.072467+00:00
-- url     : https://prove2.me/submissions/1bbbce7b-96a3-47a2-82f7-f82ac9c4e116

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Theorems.hex_3b.hex_e1.Thm_GlobalTheory_BigInt_mem_ints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {C : Type} [NormedField C] [IsUltrametricDist C]
variable {F : Subfield C}
namespace GlobalTheory.BigInt
theorem _root_.solution {x y : C} (hx : x ∈ F) (hy : y ∈ F) (h : ‖x‖ ≤ ‖y‖) : x / y ∈ ints F :=
  mem_ints.2 ⟨div_mem hx hy, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩
end GlobalTheory.BigInt
