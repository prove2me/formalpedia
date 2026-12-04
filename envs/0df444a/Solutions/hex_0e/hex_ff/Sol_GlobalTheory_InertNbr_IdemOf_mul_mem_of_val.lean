-- Prove2me | solution 1 for GlobalTheory.InertNbr.IdemOf.mul_mem_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:09:17.229529+00:00
-- url     : https://prove2.me/submissions/f3a1deeb-2d17-42b2-a744-ffed7f2612df

import Mathlib
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_29.hex_41.Def_Formalism_LocalToGlobal_Columns_TwQCmp
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ad.hex_29.Thm_Formalism_L2_Col_qsp_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.InertNbr.IdemOf
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F} (h : IdemOf F Q ε)
include h
namespace GlobalTheory.InertNbr.IdemOf
theorem _root_.solution {x : E} (hx : Q.valuation E x ≤ 1) : ε * iA F E x ∈ Formalism.L2.Herm.intAf F E := by
  obtain ⟨a, t, ht, e⟩ := qsp_frac Q x hx
  have t0 : (t : E) ≠ 0 := fun h0 => ht (by rw [RingOfIntegers.coe_eq_zero_iff.1 h0]; exact zero_mem _)
  have e2 : x = (t : E)⁻¹ * algebraMap (𝓞 E) E a := by
    rw [← e]; field_simp
  rw [e2, map_mul, ← mul_assoc]
  exact mul_mem (h.div_mem ht) (iA_mem a)
end GlobalTheory.InertNbr.IdemOf
