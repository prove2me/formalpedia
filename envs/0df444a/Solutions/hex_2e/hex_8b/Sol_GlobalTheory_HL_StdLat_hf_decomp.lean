-- Prove2me | solution 1 for GlobalTheory.HL.StdLat.hf_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T18:05:51.141951+00:00
-- url     : https://prove2.me/submissions/17b4e393-d93d-4d1d-849a-eaa93602692b

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerIsometry
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Theorems.hex_c9.hex_f5.Thm_GlobalTheory_HL_StdLat_hf_sum_l
import Theorems.hex_5f.hex_a5.Thm_GlobalTheory_HL_StdLat_pr_e
import Theorems.hex_86.hex_f4.Thm_GlobalTheory_HL_StdLat_pr_es
import Theorems.hex_9e.hex_bd.Thm_GlobalTheory_HL_StdLat_hf_pr_r
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6d.hex_86.Thm_GlobalTheory_HL_Eichler_hf_cj
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_HL_Eichler_hf_sub_l
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.StdLat
open GlobalTheory.HL.Eichler
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E) {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E)
variable {L Hm} {r : ℕ} {e es : Fin r → Fin n → E} (hH : IsHerm L Hm)
  (hee : ∀ i j, hf L Hm (e i) (e j) = 0) (hss : ∀ i j, hf L Hm (es i) (es j) = 0)
  (hes : ∀ i j, hf L Hm (e i) (es j) = if i = j then 1 else 0)
include hH hes
include hee hss
namespace GlobalTheory.HL.StdLat
theorem _root_.solution (x y : Fin n → E) :
    hf L Hm x y = ∑ j, hf L Hm x (es j) * L.cj (hf L Hm y (e j)) +
      ∑ j, hf L Hm x (e j) * L.cj (hf L Hm y (es j)) +
      hf L Hm (pr L Hm e es x) (pr L Hm e es y) := by
  rw [hf_pr_r (pr_e hH hee hes x) (pr_es hss hes x)]
  simp only [pr, hf_sub_l, hf_sum_l, hf_smul_l, hf_cj L hH]
  ring
end GlobalTheory.HL.StdLat
