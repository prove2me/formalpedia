-- Prove2me | solution 1 for GlobalTheory.UseLoc.InstPoly.dvd_of_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:20.651495+00:00
-- url     : https://prove2.me/submissions/736bf6a8-b938-43e5-86e5-6bff3d8ddfb3

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.UseLoc.InstPoly
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) {lam y : ↥(OL LL)} (hl : Irreducible lam)
    (hy : ¬ IsUnit y) : lam ∣ y := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact dvd_zero lam
  have hl0 : (lam : ↥LL.1) ≠ 0 := fun e => hl.ne_zero (Subtype.ext e)
  have hy0' : (y : ↥LL.1) ≠ 0 := fun e => hy0 (Subtype.ext e)
  have hu0 : (y : ↥LL.1) / lam ≠ 0 := div_ne_zero hy0' hl0
  have key : 0 ≤ P.v LL ((y : ↥LL.1) / lam) ∨ 0 ≤ P.v LL ((y : ↥LL.1) / lam)⁻¹ := by
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have hs : P.v LL ((y : ↥LL.1) / lam) + P.v LL ((y : ↥LL.1) / lam)⁻¹ = 0 := by
      rw [← AddValuation.map_mul, mul_inv_cancel₀ hu0, AddValuation.map_one]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h2)
    rw [← ha] at h1 hs
    rw [← hb] at h2 hs
    have hab : a + b = 0 := by exact_mod_cast hs
    have ha' : a < 0 := by exact_mod_cast h1
    have hb' : b < 0 := by exact_mod_cast h2
    linarith
  rcases key with h | h
  · refine ⟨⟨(y : ↥LL.1) / lam, (P.v_O LL _).1 h⟩, Subtype.ext ?_⟩
    show (y : ↥LL.1) = lam * ((y : ↥LL.1) / lam)
    field_simp
  · have hlam : lam = y * ⟨((y : ↥LL.1) / lam)⁻¹, (P.v_O LL _).1 h⟩ := Subtype.ext (by
      show (lam : ↥LL.1) = y * ((y : ↥LL.1) / lam)⁻¹
      rw [inv_div]; field_simp)
    obtain ⟨z, hz⟩ : ∃ z : ↥(OL LL), lam = y * z := ⟨_, hlam⟩
    rcases hl.isUnit_or_isUnit hz with h' | h'
    · exact absurd h' hy
    · exact ⟨((h'.unit⁻¹ : (↥(OL LL))ˣ) : ↥(OL LL)), by rw [hz, mul_assoc, h'.mul_val_inv, mul_one]⟩
end GlobalTheory.UseLoc.InstPoly
