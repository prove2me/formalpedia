-- Prove2me | solution 1 for GlobalTheory.DoubleCosetAdjoint.finsum_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:12:15.552136+00:00
-- url     : https://prove2.me/submissions/df897809-5453-4694-8116-63c3280551a8

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightedFibreSumsEq
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.DoubleCosetAdjoint
variable {G : Type} [Group G]
omit [Group G]
namespace GlobalTheory.DoubleCosetAdjoint
theorem _root_.solution {Q : Type} {P : Q → Prop} (s : Set {z // P z}) (A : Finset G) (m : G → Q)
    (hm : Set.InjOn m (A : Set G)) (hs : Subtype.val '' s = m '' (A : Set G)) (φ : Q → ℂ) :
    s.Finite ∧ ∑ᶠ z ∈ s, φ z.1 = ∑ a ∈ A, φ (m a) := by
  constructor
  · refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    rw [hs]; exact A.finite_toSet.image _
  · rw [← finsum_mem_image Subtype.val_injective.injOn, hs, finsum_mem_image hm,
      finsum_mem_coe_finset]
end GlobalTheory.DoubleCosetAdjoint
