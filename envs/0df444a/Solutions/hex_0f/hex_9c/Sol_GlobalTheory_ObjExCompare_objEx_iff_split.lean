-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.objEx_iff_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:22:44.192779+00:00
-- url     : https://prove2.me/submissions/0fdc9bd7-050a-40bc-9acd-d1063cf5f08d

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_bb.hex_b3.Thm_GlobalTheory_EX_fc_large_of_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution (P : HostProp) (Q : PtProp) :
    ObjEx Q ↔ ObjOn P Q ∧ ObjOn (fun s R H q0 => ¬ P s R H q0) Q := by
  have one : ∀ P : HostProp, ObjEx Q → ObjOn P Q := by
    rintro P ⟨ε0, h0, h⟩
    refine ⟨ε0, h0, fun eps C8 C5 c6 Cb h1 h2 h3 h4 => ?_⟩
    obtain ⟨K0, h⟩ := h eps C8 C5 c6 Cb h1 h2 h3 h4
    refine ⟨K0, fun C hC h8 hL => ?_⟩
    obtain ⟨c1, h⟩ := h C hC h8 hL
    refine ⟨c1, fun cD hcD => ?_⟩
    obtain ⟨c2, h⟩ := h cD hcD
    refine ⟨c2, fun ch hch => ?_⟩
    obtain ⟨Cdg, x0, h⟩ := h ch hch
    exact ⟨Cdg, x0, fun s R H q0 a b M c u0 hs hx hR hT hH _ => h s R H q0 a b M c u0 hs hx hR hT hH⟩
  refine ⟨fun h => ⟨one _ h, one _ h⟩, fun ⟨⟨ε0, h0, h⟩, ⟨ε0', h0', h'⟩⟩ =>
    ⟨min ε0 ε0', lt_min h0 h0', fun eps C8 C5 c6 Cb h1 h2 h3 h4 => ?_⟩⟩
  obtain ⟨K0, h⟩ := h eps C8 C5 c6 Cb h1 (h2.trans (min_le_left _ _)) h3 h4
  obtain ⟨K0', h'⟩ := h' eps C8 C5 c6 Cb h1 (h2.trans (min_le_right _ _)) h3 h4
  refine ⟨K0.sup K0', fun C hC h8 hL => ?_⟩
  obtain ⟨hL, hL'⟩ := fc_large_of_sup hL
  obtain ⟨c1, h⟩ := h C hC h8 hL
  obtain ⟨c1', h'⟩ := h' C hC h8 hL'
  refine ⟨max c1 c1', fun cD hcD => ?_⟩
  obtain ⟨c2, h⟩ := h cD ((le_max_left _ _).trans hcD)
  obtain ⟨c2', h'⟩ := h' cD ((le_max_right _ _).trans hcD)
  refine ⟨max c2 c2', fun ch hch => ?_⟩
  obtain ⟨Cdg, x0, h⟩ := h ch ((le_max_left _ _).trans hch)
  obtain ⟨Cdg', x0', h'⟩ := h' ch ((le_max_right _ _).trans hch)
  refine ⟨max Cdg Cdg', max x0 x0', fun s R H q0 a b M c u0 hs hx hR hT hH hW hM hc hu => ?_⟩
  have mono : ∀ (D : D7) {c c' : ℝ}, c ≤ c' → FactDGam D c → FactDGam D c' := fun D c c' hc h u => by
    refine (h u).trans ?_
    have h1 : 0 ≤ Real.log ((D.R.f : ℝ) * D.R.N D.R.m) := by
      rw [← Nat.cast_mul]
      exact Real.log_natCast_nonneg _
    gcongr
  by_cases hP : P s R H q0
  · obtain ⟨p, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
      h s R H q0 a b M c u0 hs ((le_max_left _ _).trans hx) hR hT hH hP hW hM hc hu
    exact ⟨p, a1, a2, a3, a4, a5, a6, a7, a8, a9, mono _ (le_max_left _ _) a10⟩
  · obtain ⟨p, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
      h' s R H q0 a b M c u0 hs ((le_max_right _ _).trans hx) hR hT hH hP hW hM hc hu
    exact ⟨p, a1, a2, a3, a4, a5, a6, a7, a8, a9, mono _ (le_max_right _ _) a10⟩
end GlobalTheory.ObjExCompare
