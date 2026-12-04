-- Prove2me | solution 1 for GlobalTheory.Hk3.MinuscTop.minorLe_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:48:33.424208+00:00
-- url     : https://prove2.me/submissions/a10a29f5-a440-44a7-a544-153c60a07319

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Theorems.hex_c4.hex_bb.Thm_GlobalTheory_Hk3_MinuscTop_mem_intL_iff
import Theorems.hex_bb.hex_be.Thm_GlobalTheory_Hk3_MinuscTop_det_submatrix_mul_expand
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
local notation "Γ" => WithZero (Multiplicative ℤ)
namespace GlobalTheory.Hk3.MinuscTop
theorem _root_.solution {c : Γ} {r : ℕ} {A M : Matrix (Fin n) (Fin n) L}
    (hA : ∀ i j, A i j ∈ Formalism.UG.intL L) (h : MinorLe c r M) : MinorLe c r (A * M) := by
  intro I J
  rw [det_submatrix_mul_expand]
  refine Valuation.map_sum_le _ fun f _ => ?_
  rw [map_mul]
  have h1 : Valued.v (∏ i, A (I i) (f i)) ≤ 1 :=
    mem_intL_iff.1 (prod_mem fun i _ => hA _ _)
  calc _ ≤ 1 * c := mul_le_mul' h1 (h f J)
    _ = c := one_mul c
end GlobalTheory.Hk3.MinuscTop
