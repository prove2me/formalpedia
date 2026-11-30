-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_isPsh_two_mul_sub_log_nz_edaaa3b5c128
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:28:26.873222+00:00
-- url     : https://prove2.me/submissions/51853dba-a649-4805-bd0a-9eb2ecc508d9

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Theorems.hex_ef.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_log_det_gramVec_sum_2e514be13812
import Theorems.hex_5e.hex_34.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a
import Theorems.hex_02.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25
import Theorems.hex_b2.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_9d969d47b79d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace HermDatum
theorem _root_.solution (A : HermDatum Em Ψ N j) (hj : j ≤ N) {d : ℕ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (per : (Fin d → ℂ) → Ψ → Matrix (Fin N) (Fin N) ℂ)
    (I : Submodule (𝓞 Em) (Fin N → Em)) (φ : (Fin d → ℂ) → ℝ) (hI : ∃ ρ v, IsNzFamily I ρ v)
    (hH : HodgeAlong A hj per I φ U) :
    IsPsh U fun w => 2 * φ w - Real.log (A.nz hj (per w) I) := by
  classical
  have key : ∃ (ρ : ℕ) (v : Fin ρ → Fin N → Em), IsNzFamily I ρ v ∧ ∀ P : Ψ → Matrix (Fin N) (Fin N) ℂ,
      A.nz hj P I = (∏ τ, (A.gramLie hj (P τ) τ v).det.re) /
        ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) :=
    ⟨hI.choose, hI.choose_spec.choose, hI.choose_spec.choose_spec, fun P => by
      rw [HermDatum.nz, dif_pos hI]⟩
  obtain ⟨ρ, v, hv, hnz⟩ := key
  obtain ⟨m, u, G, hG, hfr, htie, hB⟩ := hH ρ v hv
  have hidx : (0 : ℝ) < ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero hv.2.2.2)
  refine isPsh_congr' (fun w hw => ?_) (isPsh_add_re_add_const hU hB (hG.const_mul 2)
    (Real.log ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ)))
  have hsplit := fun τ => log_det_gramVec_sum (A.lieFam hj (per w τ) τ v)
    (fun b => A.lieVec hj (per w τ) τ (u τ b)) (hfr w hw τ)
  have hprod : Real.log (∏ τ, (A.gramLie hj (per w τ) τ v).det.re) =
      ∑ τ, Real.log (gramVec (A.lieFam hj (per w τ) τ v)).det.re := by
    rw [Real.log_prod]
    · simp only [HermDatum.gramLie_eq]
    · intro τ _
      rw [HermDatum.gramLie_eq]
      exact (hsplit τ).1.ne'
  have hsum : ∑ τ, Real.log (gramVec (Sum.elim (A.lieFam hj (per w τ) τ v)
      fun b => A.lieVec hj (per w τ) τ (u τ b))).det.re =
      ∑ τ, Real.log (gramVec (A.lieFam hj (per w τ) τ v)).det.re +
        ∑ τ, Real.log (quotGram (A.lieFam hj (per w τ) τ v) fun b => A.lieVec hj (per w τ) τ (u τ b)).det.re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => (hsplit τ).2
  have hpos : (0 : ℝ) < ∏ τ, (A.gramLie hj (per w τ) τ v).det.re := by
    refine Finset.prod_pos fun τ _ => ?_
    rw [HermDatum.gramLie_eq]
    exact (hsplit τ).1
  show _ = 2 * φ w - Real.log (A.nz hj (per w) I)
  rw [htie w hw, hnz, Real.log_div hpos.ne' hidx.ne', hprod, hsum]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring
end HermDatum
end GroundTheory.Heights₂.Heights.NineStatements
