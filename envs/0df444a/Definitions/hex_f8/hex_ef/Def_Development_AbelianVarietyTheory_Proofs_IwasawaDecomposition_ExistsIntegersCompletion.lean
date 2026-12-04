-- Prove2me | Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:34:39.385067+00:00
-- url     : https://prove2.me/theorems/f8ef6a9f-ee22-54d6-9e65-d3a76d0a561b
-- title:
--   Exists Integers Completion
-- statement:
--   Definitions and structural lemmas for Exists Integers Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace GlobalTheory.BigInt
section General
variable {C : Type} [NormedField C] [IsUltrametricDist C]
def ints (F : Subfield C) : Subring C := F.toSubring ⊓ (NormedField.valuation (K := C)).integer
variable {F : Subfield C}
variable {π : ints F} (h0 : (π : C) ≠ 0) (h1 : ‖(π : C)‖ < 1)
  (hπ : ∀ y ∈ F, ‖y‖ < 1 → ‖y‖ ≤ ‖(π : C)‖)
include h0 h1 hπ
omit h0 h1 hπ
end General
variable {l : ℕ} [Fact l.Prime]
open Loc
def img (LL : FinExt l) : Subfield ℂ_[l] :=
  (LL.1 ⊔ MaximalUnramifiedExtension l).toSubfield.map (algebraMap (Om l) ℂ_[l])
end GlobalTheory.BigInt


