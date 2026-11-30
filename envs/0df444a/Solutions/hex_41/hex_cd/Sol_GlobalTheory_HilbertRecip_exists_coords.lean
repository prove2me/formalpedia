-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:25:12.300787+00:00
-- url     : https://prove2.me/submissions/149df008-7738-4b77-8270-336ec8efceba

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
import Definitions.hex_1f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModLocalSquares
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_02.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberField
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitValuationEqOfAdm
import Definitions.hex_24.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissibleSupersetFinitePlaces
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_9f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQuadraticSqrtExtensionOfNotSquare
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsQuadraticSqrtExtensionBasicFacts
import Definitions.hex_35.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupUnitsLocalNormsSqrtNeTop
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_d7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAuxiliaryPlacesSquarePatternsSUnits
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupLocalSquaresEqTop
import Definitions.hex_a6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfSUnitLocalSquareFiniteRealPlaces
import Definitions.hex_18.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemGlobalNormOfMemLocalNorms
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_30.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IndexUnitsLocalSquaresFiniteRealPlacesLe
import Definitions.hex_92.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenCardOfNotLone
import Theorems.hex_bf.hex_f1.Thm_GlobalTheory_HilbertRecip_hs_eq_one_iff
import Theorems.hex_b8.hex_06.Thm_GlobalTheory_HilbertRecip_hs_eq_neg_one_iff
import Theorems.hex_25.hex_71.Thm_GlobalTheory_HilbertRecip_mem_sqr_of_isSquare
import Theorems.hex_71.hex_41.Thm_GlobalTheory_HilbertRecip_hs_mul_right
import Theorems.hex_61.hex_66.Thm_GlobalTheory_HilbertRecip_exists_not_mem_nrm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2c.hex_20.Thm_GlobalTheory_QNorm_IsQuad_coord_indep
import Theorems.hex_2d.hex_09.Thm_GlobalTheory_QNorm_exists_isQuad
import Theorems.hex_7e.hex_e3.Thm_GlobalTheory_QNorm_exists_ringHom_adicCompletion_under
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt
import Theorems.hex_fc.hex_32.Thm_GlobalTheory_QNorm_mem_normSub
import Theorems.hex_5d.hex_6f.Thm_GlobalTheory_QNorm_mem_sqSub
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
namespace GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
private lemma exists_vec_one_smul_mem_of_first_coord {p : Place F} {a δ b : Fˣ} (hb : b ∉ sqr p) :
    ∃ n₁ n₂ : Fˣ, a = n₁ * n₂ ∧ n₁ ∈ nrm p δ ∧ n₂ ∈ nrm p (b * δ) := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  by_cases h1 : a ∈ nrm p δ
  · exact ⟨a, 1, (mul_one a).symm, h1, one_mem _⟩
  by_cases h2 : a ∈ nrm p (b * δ)
  · exact ⟨1, a, (one_mul a).symm, one_mem _, h2⟩
  by_cases h3 : ∃ c, c ∈ nrm p δ ∧ c ∉ nrm p (b * δ)
  · obtain ⟨c, hc1, hc2⟩ := h3
    exact ⟨c⁻¹, c * a, (inv_mul_cancel_left c a).symm, inv_mem hc1, mul_mem_nrm_of_not hc2 h2⟩
  push_neg at h3
  exfalso
  obtain ⟨x, hx⟩ := exists_not_mem_nrm hb
  have key : ∀ c : Fˣ, hs p c b = -1 → hs p c δ = -1 := by
    intro c hc
    by_contra hcd
    have hcd' : c ∈ nrm p δ := hs_eq_one_iff.1 ((Int.units_eq_one_or _).resolve_right hcd)
    have e : hs p c (b * δ) = 1 := hs_eq_one_iff.2 (h3 c hcd')
    rw [hs_mul_right, hc, hs_eq_one_iff.2 hcd', mul_one] at e
    exact hne e.symm
  have hxb : hs p x b = -1 := hs_eq_neg_one_iff.2 hx
  have hxd := key x hxb
  have had : hs p a δ = -1 := hs_eq_neg_one_iff.2 h1
  have habd : hs p a (b * δ) = -1 := hs_eq_neg_one_iff.2 h2
  have hab : hs p a b = 1 := by
    rw [hs_mul_right, had] at habd
    rcases Int.units_eq_one_or (hs p a b) with h | h
    · exact h
    · rw [h, neg_one_mul, neg_neg] at habd
      exact absurd habd hne
  have hh := key (a * x) (by rw [hs_mul_left, hab, hxb, one_mul])
  rw [hs_mul_left, had, hxd, neg_one_mul, neg_neg] at hh
  exact hne hh
end GlobalTheory.HilbertRecip
namespace GlobalTheory.QuadSymbol
open GlobalTheory.HilbertRecip
end GlobalTheory.QuadSymbol
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
open GlobalTheory GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertRecip
theorem _root_.solution {p : Place F} {a δ b : Fˣ} (hb : b ∉ sqr p)
    (h : ∀ q, q ≠ p → a ∈ nrm q δ) : ∃ x₀ x₁ y₀ y₁ : F,
      (a : F) = x₀ ^ 2 - δ * y₀ ^ 2 + b * (x₁ ^ 2 - δ * y₁ ^ 2) ∧ x₀ * x₁ - δ * (y₀ * y₁) = 0 := by
  have hbF : ¬ IsSquare (b : F) := fun h' => hb (mem_sqr_of_isSquare p h')
  obtain ⟨E, _, _, _, θ, σ, hq⟩ := exists_isQuad F (b : F) hbF
  obtain ⟨n₁, n₂, hn, hn₁, hn₂⟩ := exists_vec_one_smul_mem_of_first_coord (a := a) (δ := δ) hb
  have hδ0 : algebraMap F E (δ : F) ≠ 0 := by simp
  have ha0 : algebraMap F E (a : F) ≠ 0 := by simp
  have hreal : ∀ τ : E →+* ℝ, ∃ A B : ℝ,
      τ (algebraMap F E a) = A ^ 2 - τ (algebraMap F E δ) * B ^ 2 := by
    intro τ
    have hne : (Sum.inr (τ.comp (algebraMap F E)) : Place F) ≠ p := by
      intro hp
      apply hb
      rw [← hp]
      show b ∈ sqSub (τ.comp (algebraMap F E))
      rw [mem_sqSub]
      refine ⟨τ θ, ?_⟩
      rw [RingHom.comp_apply, ← hq.sq, map_pow, sq]
    obtain ⟨A, B, hAB⟩ := (mem_normSub (τ.comp (algebraMap F E)) (δ : F) a).1 (h _ hne)
    exact ⟨A, B, hAB⟩
  have hfin : ∀ w : HeightOneSpectrum (𝓞 E), ∃ A B : w.adicCompletion E,
      algebraMap E (w.adicCompletion E) (algebraMap F E a) =
        A ^ 2 - algebraMap E (w.adicCompletion E) (algebraMap F E δ) * B ^ 2 := by
    intro w
    obtain ⟨ψ, hψ⟩ := exists_ringHom_adicCompletion_under F E w
    by_cases hqp : (Sum.inl (w.under (𝓞 F)) : Place F) = p
    · subst hqp
      obtain ⟨A, B, hAB⟩ := (mem_normSub _ _ n₁).1 hn₁
      obtain ⟨C, D, hCD⟩ := (mem_normSub _ _ n₂).1 hn₂
      have ht : (algebraMap E (w.adicCompletion E) θ) ^ 2 =
          ψ (algebraMap F ((w.under (𝓞 F)).adicCompletion F) (b : F)) := by
        rw [hψ, ← hq.sq, map_pow]
      refine ⟨ψ A * ψ C + ψ (algebraMap F _ (δ : F)) * ψ B * algebraMap E (w.adicCompletion E) θ * ψ D,
        ψ A * algebraMap E (w.adicCompletion E) θ * ψ D + ψ B * ψ C, ?_⟩
      rw [← hψ, ← hψ, hn, Units.val_mul, map_mul, map_mul, hAB, hCD]
      simp only [map_sub, map_mul, map_pow, Units.val_mul]
      linear_combination (ψ A ^ 2 - ψ (algebraMap F _ (δ : F)) * ψ B ^ 2) *
        ψ (algebraMap F _ (δ : F)) * ψ D ^ 2 * ht
    · obtain ⟨A, B, hAB⟩ := (mem_normSub _ _ a).1 (h _ hqp)
      refine ⟨ψ A, ψ B, ?_⟩
      rw [← hψ, ← hψ, hAB]
      simp only [map_sub, map_mul, map_pow]
  obtain ⟨X, Y, hXY⟩ := hasseNormSt E (algebraMap F E δ) (algebraMap F E a) hδ0 ha0 hreal hfin
  obtain ⟨x₀, x₁, hX⟩ := hq.span X
  obtain ⟨y₀, y₁, hY⟩ := hq.span Y
  have e := hq.coord_indep ((x₀ ^ 2 - δ * y₀ ^ 2 + b * (x₁ ^ 2 - δ * y₁ ^ 2)) - a)
    (2 * (x₀ * x₁ - δ * (y₀ * y₁))) (by
      rw [hX, hY] at hXY
      have hθ := hq.sq
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      linear_combination (-1 : E) * hXY - ((algebraMap F E x₁) ^ 2 -
        algebraMap F E (δ : F) * (algebraMap F E y₁) ^ 2) * hθ)
  refine ⟨x₀, x₁, y₀, y₁, by linear_combination -e.1, ?_⟩
  exact (mul_eq_zero.1 e.2).resolve_left two_ne_zero
end GlobalTheory.HilbertRecip
