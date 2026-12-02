-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_covolZ_eq_of_family_b0383648b6ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:54:42.472163+00:00
-- url     : https://prove2.me/submissions/27ce5b03-f15e-4aa6-9f44-40704ca96624

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Theorems.hex_a7.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_det_gram_tower_eq_31ad5ed28e30
import Theorems.hex_08.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_det_gram_tower_ec60af0d2c80
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_55.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_eq_re_abe907d3df01
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
namespace GroundTheory.Heights₂.Heights.NineStatements.FullerData
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {ρ : ℕ} {v : Fin ρ → Fin D.N → Em} (hv : IsNzFamily I ρ v)
    (hex : ∃ m, ∃ b : Fin m → Fin D.N → Em, IsZBasis I b) :
    D.covolZ z I =
      (∏ τ, (D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re) /
          ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) *
        |(discr Em : ℝ)| ^ ((ρ : ℝ) / 2) := by
  classical
  unfold covolZ
  rw [dif_pos hex]
  have hb := hex.choose_spec.choose_spec
  have h1 := det_gram_tower_eq (D.hodgeAdd z) hv hb
  simp only [hodgeAdd_apply] at h1
  rw [D.det_gram_tower hz hI hv.2.1 hv.2.2.1] at h1
  have hidx : ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) ≠ 0 := by
    exact_mod_cast hv.2.2.2
  have hr : ∀ τ, 0 ≤ (D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re := fun τ =>
    (D.herm.det_gramLie_eq_re _ _ τ v).2
  have hd : (|(discr Em : ℝ)| ^ ((ρ : ℝ) / 2)) ^ 2 = |(discr Em : ℝ)| ^ ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hdet : (Matrix.of fun k l => D.hodgeInner z (hex.choose_spec.choose k) (hex.choose_spec.choose l)).det =
      ((∏ τ, (D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re) /
          ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) *
        |(discr Em : ℝ)| ^ ((ρ : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, div_pow, hd, ← Finset.prod_pow]
    field_simp
    linarith [h1]
  rw [hdet, Real.sqrt_sq]
  exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun τ _ => hr τ) (Nat.cast_nonneg _))
    (Real.rpow_nonneg (abs_nonneg _) _)
end GroundTheory.Heights₂.Heights.NineStatements.FullerData
