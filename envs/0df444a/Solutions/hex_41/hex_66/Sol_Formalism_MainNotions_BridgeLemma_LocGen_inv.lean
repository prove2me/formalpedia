-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.LocGen.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:01:19.475229+00:00
-- url     : https://prove2.me/submissions/6e863e82-feee-4d6d-a289-9028f2b04551

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_b1.hex_c3.Thm_Formalism_MainNotions_BridgeLemma_memLocalizedAt_inv
import Theorems.hex_1e.hex_71.Thm_Formalism_MainNotions_BridgeLemma_LocGen_self
import Theorems.hex_28.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_mul
import Theorems.hex_fd.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
omit H
namespace Formalism.MainNotions.BridgeLemma
namespace LocGen
theorem _root_.solution {p : HeightOneSpectrum (𝓞 F)} {I : FractionalIdeal (𝓞 E)⁰ E} {c : E} (hI : I ≠ 0) (h : LocGen p I c) :
    LocGen p I⁻¹ c⁻¹ := by
  refine ⟨inv_ne_zero h.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := memLocalization_mul hx h.self
    rwa [inv_mul_cancel₀ hI, ← div_inv_eq_mul] at this
  · have h1 : atP p I⁻¹ c⁻¹ := memLocalizedAt_inv p I hI _ fun y hy => by
      rw [← div_eq_mul_inv]; exact (h.2 y).1 (memLocalization_of_mem hy)
    have := memLocalization_mul hx h1
    rwa [one_mul, div_inv_eq_mul, mul_assoc, mul_inv_cancel₀ h.1, mul_one] at this
end LocGen
end Formalism.MainNotions.BridgeLemma
