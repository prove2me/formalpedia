-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:43.036172+00:00
-- url     : https://prove2.me/submissions/de7cd7e2-0008-467e-84d7-1c8f33f2726a

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Theorems.hex_8f.hex_60.Thm_GroundTheory_Arith_Abelian_notScalable_vc
import Theorems.hex_db.hex_93.Thm_GroundTheory_Arith_Abelian_knBound_cusp_origin
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc
import Theorems.hex_6c.hex_d9.Thm_GroundTheory_Arith_Abelian_knBound_one
import Theorems.hex_1e.hex_5a.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_iff
import Theorems.hex_72.hex_1b.Thm_GroundTheory_Arith_Abelian_origin_vc
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : W.Δ ≠ 0) (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    (hc₄ : π ∣ W.c₄) : KNBound K W 4 := by
  by_cases hall : ∀ P, P ∈ E0Set K W
  · exact (knBound_one K W hall).mono K (by norm_num)
  push Not at hall
  obtain ⟨P, hP⟩ := hall
  obtain ⟨x₀, y₀, h₀, -, hs⟩ := (notMem_E0Set_iff K W P).1 hP
  have e₀ := equation_of_map K W h₀.1
  obtain ⟨h6, h3, h4⟩ := origin_vc W hπ e₀ hs
  refine KNBound.of_vc K W ⟨1, x₀, 0, y₀⟩ ?_
  refine knBound_cusp_origin K _ hπ (by rwa [vc_Δ_one]) (notScalable_vc hmin _) h3 h4
    (by rw [h6]; exact dvd_zero _) ?_
  have hc : π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).c₄ := by
    rw [variableChange_c₄]; simpa using hc₄
  apply hπ.prime.dvd_of_dvd_pow (n := 2)
  have hb4 : π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).b₄ := by
    rw [WeierstrassCurve.b₄]
    exact dvd_add (dvd_mul_of_dvd_right h4 2) (dvd_mul_of_dvd_right h3 _)
  have : ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).b₂ ^ 2 =
      ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).c₄ +
        24 * ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).b₄ := by
    rw [WeierstrassCurve.c₄]; ring
  rw [this]
  exact dvd_add hc (dvd_mul_of_dvd_right hb4 24)
end GroundTheory.Arith.Abelian
