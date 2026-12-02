-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_det_gram_tower_ec60af0d2c80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:43:37.461457+00:00
-- url     : https://prove2.me/submissions/46fddca7-9184-4cb1-ae46-3ccf5ffdc23d

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Theorems.hex_d7.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_gram_tower_4772cca7bf9b
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_55.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_eq_re_abe907d3df01
import Theorems.hex_50.hex_33.Thm_P2M_GroundTheory_Heights__Heights_det_basisMatrix_sq_9d2569546e77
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
open Classical
namespace GroundTheory.Heights₂.Heights.NineStatements.FullerData
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {ρ : ℕ} {v : Fin ρ → Fin D.N → Em} (hv : ∀ a, v a ∈ I)
    (hli : LinearIndependent (𝓞 Em) v) :
    (Matrix.of fun p q =>
        D.hodgeInner z (towerZBasis hli p : Fin D.N → Em) (towerZBasis hli q : Fin D.N → Em)).det =
      |(discr Em : ℝ)| ^ ρ *
        ∏ τ, ((D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  have hG := congrArg Matrix.det (D.gram_tower hz hI hv hli)
  rw [← RingHom.map_det, Complex.ofRealHom_eq_coe] at hG
  rw [hG, det_mul, det_mul, det_conjTranspose, det_kronecker, det_one, one_pow, one_mul,
    det_transpose, det_blockDiagonal]
  have hB : star (basisMatrix Em).det * (basisMatrix Em).det = ((|(discr Em : ℝ)| : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← norm_pow, det_basisMatrix_sq]
    simp
  have hP : ∏ σ, (D.gramLieAll z v σ).det =
      ((∏ τ, ((D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re) ^ 2 : ℝ) : ℂ) := by
    rw [← D.herm.embEquiv.prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [gramLieAll, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
      (D.herm.det_gramLie_eq_re (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).1, Complex.conj_ofReal]
    simp only [Complex.ofReal_re]
    ring
  rw [hP, Fintype.card_fin, star_pow]
  have key : star (basisMatrix Em).det ^ ρ * (basisMatrix Em).det ^ ρ =
      ((|(discr Em : ℝ)| : ℝ) : ℂ) ^ ρ := by
    rw [← mul_pow, hB]
  push_cast at key ⊢
  linear_combination
    (∏ τ, ((D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re : ℂ) ^ 2) * key
end GroundTheory.Heights₂.Heights.NineStatements.FullerData
