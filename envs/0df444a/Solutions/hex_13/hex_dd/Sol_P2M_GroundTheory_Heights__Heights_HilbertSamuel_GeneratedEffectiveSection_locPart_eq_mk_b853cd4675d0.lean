-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_locPart_eq_mk_b853cd4675d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:02.9473+00:00
-- url     : https://prove2.me/submissions/3ac59565-5404-4861-bfd8-658c3368370a

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_80.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
import Theorems.hex_63.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_one_f1be184c786e
import Theorems.hex_9f.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_quotPart_mul_0d74d13f87cd
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver F ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
theorem _root_.solution {T : Submonoid (MRingOver F ι)} {c : K → ℤ}
    {x : LocalizedModule T (MRingOver F ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart F V) T c) :
    ∃ (m : MRingOver F ι ⧸ V) (t : T) (β : K → ℕ), IsMultiHomog (t : MRingOver F ι) β ∧
      m ∈ KH.quotPart F V (c + fun k => (β k : ℤ)) ∧ x = LocalizedModule.mk m t := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    exact ⟨0, 1, 0, GenTwistGenerated.isMultiHomog_one 0 fun _ => rfl, Submodule.zero_mem _,
      (LocalizedModule.zero_mk 1).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, t, β, ht, hm, rfl⟩ := hx
    obtain ⟨m', t', β', ht', hm', rfl⟩ := hy
    refine ⟨t' • m + t • m', t * t', β + β', GenTwistGenerated.isMultiHomog_mul ht ht', ?_,
      LocalizedModule.mk_add_mk⟩
    have deg : ∀ (s : T) (γ : K → ℕ), IsMultiHomog (s : MRingOver F ι) γ →
        Ideal.Quotient.mk V (s : MRingOver F ι) ∈ KH.quotPart F V (fun k => (γ k : ℤ)) := by
      intro s γ hs
      exact Submodule.subset_span ⟨s, ⟨fun k => Int.natCast_nonneg _, by simpa using hs⟩, rfl⟩
    have h1 := GenTwistGenerated.quotPart_mul hm (deg t' β' ht')
    have h2 := GenTwistGenerated.quotPart_mul hm' (deg t β ht)
    have e1 : ((c + fun k => (β k : ℤ)) + fun k => (β' k : ℤ)) = c + fun k => ((β + β') k : ℤ) := by
      funext k
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    have e2 : ((c + fun k => (β' k : ℤ)) + fun k => (β k : ℤ)) = c + fun k => ((β + β') k : ℤ) := by
      funext k
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    rw [e1] at h1
    rw [e2] at h2
    rw [Submonoid.smul_def, Submonoid.smul_def, smul_quot, smul_quot, mul_comm _ m, mul_comm _ m']
    exact add_mem h1 h2
  | smul r x _ hx =>
    obtain ⟨m, t, β, ht, hm, rfl⟩ := hx
    exact ⟨r • m, t, β, ht, Submodule.smul_mem _ r hm, LocalizedModule.smul'_mk r m t⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
