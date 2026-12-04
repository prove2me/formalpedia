-- Prove2me | solution 1 for GlobalTheory.BigInt.irreducible_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:56.903257+00:00
-- url     : https://prove2.me/submissions/e827997f-429b-4c90-aaaa-2481f91f451e

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Theorems.hex_3b.hex_e1.Thm_GlobalTheory_BigInt_mem_ints
import Theorems.hex_05.hex_d0.Thm_GlobalTheory_BigInt_not_isUnit_iff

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
variable {π : ints F} (h0 : (π : C) ≠ 0) (h1 : ‖(π : C)‖ < 1)
  (hπ : ∀ y ∈ F, ‖y‖ < 1 → ‖y‖ ≤ ‖(π : C)‖)
include h0 h1 hπ
namespace GlobalTheory.BigInt
theorem _root_.solution : Irreducible π := by
  refine ⟨not_isUnit_iff.2 h1, fun a b hab => ?_⟩
  by_contra hc
  rw [not_or, not_isUnit_iff, not_isUnit_iff] at hc
  have ha := hπ a (mem_ints.1 a.2).1 hc.1
  have e : ‖(π : C)‖ = ‖(a : C)‖ * ‖(b : C)‖ := by rw [hab, Subring.coe_mul, norm_mul]
  have hp := norm_pos_iff.2 h0
  have := hc.2
  have hb := norm_nonneg (b : C)
  nlinarith
end GlobalTheory.BigInt
