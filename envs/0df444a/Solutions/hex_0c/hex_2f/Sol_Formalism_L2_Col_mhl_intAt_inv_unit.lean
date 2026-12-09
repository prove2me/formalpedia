-- Prove2me | solution 1 for Formalism.L2.Col.mhl_intAt_inv_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:37:18.41609+00:00
-- url     : https://prove2.me/submissions/7f2927ef-8a42-4ec4-987d-ea5e22479be5

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution {Q : Pl E} {w : 𝓞 E} (hw : w ∉ Q.asIdeal) {u : E ⊗[F] Formalism.L2.Herm.Af F} (h : IntAtA Q u) :
    IntAtA Q (iA F E ((algebraMap (𝓞 E) E w)⁻¹) * u) := by
  obtain ⟨s, hs, hm⟩ := h
  have hw0 : algebraMap (𝓞 E) E w ≠ 0 := by
    intro h0
    apply hw
    rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)] at h0
    rw [h0]
    exact Submodule.zero_mem _
  refine ⟨w * s, fun hm' => (Q.isPrime.mem_or_mem hm').elim hw hs, ?_⟩
  have e : iA F E (algebraMap (𝓞 E) E (w * s)) * (iA F E ((algebraMap (𝓞 E) E w)⁻¹) * u) =
      iA F E (algebraMap (𝓞 E) E s) * u := by
    rw [map_mul, map_mul, mul_comm (iA F E (algebraMap (𝓞 E) E w)), mul_assoc, ← mul_assoc (iA F E (algebraMap (𝓞 E) E w)),
      ← map_mul, mul_inv_cancel₀ hw0, map_one, one_mul]
  rw [e]
  exact hm
end Formalism.L2.Col
