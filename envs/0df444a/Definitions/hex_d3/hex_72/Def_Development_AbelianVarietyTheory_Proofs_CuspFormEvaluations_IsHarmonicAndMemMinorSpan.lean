-- Prove2me | Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:21:03.953942+00:00
-- url     : https://prove2.me/theorems/d3729518-1f1e-5ae0-84d7-95bad13cd00d
-- title:
--   Is Harmonic And Mem Minor Span
-- statement:
--   Definitions and structural lemmas for Is Harmonic And Mem Minor Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Theorems.hex_27.hex_e9.Thm_GlobalTheory_HyperbolicCusp_isIso_one
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_ThFr_Gauss_isSympl_bas
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_41.hex_c2.Thm_GlobalTheory_bijective_standardAltForm_one
import Theorems.hex_31.hex_33.Thm_GlobalTheory_exists_symplectic_coordinates_adapted
import Theorems.hex_88.hex_dc.Thm_GlobalTheory_isAlt_standardAltForm
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_8c.hex_9e.Thm_GlobalTheory_standardAltForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_2e.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_conj
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_7a.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_left
import Theorems.hex_b0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_right
import Theorems.hex_7d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hermC_smul_left
import Theorems.hex_93.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hermC_smul_right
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
import Theorems.hex_ec.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_conj
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
import Theorems.hex_ea.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_left
import Theorems.hex_29.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_right
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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


set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
theorem nonempty_type : Nonempty X.Ψ := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  by_cases h : τ ∈ X.Ψ
  · exact ⟨⟨τ, h⟩⟩
  · exact ⟨⟨_, not_not.1 (mt (X.cmType τ).2 h)⟩⟩
theorem conj_emb_herm (τ : E →+* ℂ) (u v : Fin r → E) :
    conj (τ (herm X.Gm u v)) = τ (herm X.Gm v u) := by
  rw [← hermC_emb, ← hermC_emb, hermC_conj τ X.Gm_herm]
theorem herm_eq_zero_symm {u v : Fin r → E} (h : herm X.Gm u v = 0) : herm X.Gm v u = 0 := by
  obtain ⟨τ⟩ := nonempty_type X
  have := conj_emb_herm X τ.1 u v
  rw [h, map_zero, map_zero] at this
  exact (map_eq_zero τ.1).1 this.symm
theorem EF_eq_zero_of_herm {v w : Fin r → E} (h : herm X.Gm w v = 0) : EF X v w = 0 := by
  rw [EF_def, herm_eq_zero_symm X h, mul_zero, map_zero]
open Classical in

def perLt (x : Frame X.Ψ r) (v : Fin r → E) (τ : X.Ψ) : X.Ψ × Fin r → ℂ := fun p =>
  if p.1 = τ ∧ (p.2 : ℕ) < X.p0 then per X x v p else 0
open Classical in

def perGe (x : Frame X.Ψ r) (v : Fin r → E) (τ : X.Ψ) : X.Ψ × Fin r → ℂ := fun p =>
  if p.1 = τ ∧ X.p0 ≤ (p.2 : ℕ) then per X x v p else 0
section Flow
variable (ξ : Fin r → E)
variable {X ξ} (hξ : herm X.Gm ξ ξ = 0)
include hξ
end Flow
section Modes
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (ξ : Fin r → E)
def IsAdapted (S : Finset (Fin g)) : Prop :=
  ∀ v : X.Λ, (v : Fin r → E) ∈ Submodule.span E {ξ} ↔
    v ∈ Submodule.span ℤ ((fun k => bas (Pi.single (Sum.inl k) 1)) '' (S : Set (Fin g)))
def cuspLin (τ : X.Ψ) (j : Fin g) : ℂ := τ.1 (herm X.Gm (bas (Pi.single (Sum.inr j) 1)) ξ)
def cuspMat (τ : X.Ψ) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k => X.c τ ^ 2 * (cuspLin X bas ξ τ j * conj (cuspLin X bas ξ τ k)).re
def cuspNu (u : Fin g → ℝ) (τ : X.Ψ) : ℝ :=
  X.c τ ^ 2 / 4 * ‖∑ j, (u j : ℂ) * cuspLin X bas ξ τ j‖ ^ 2
variable {X bas ξ}
variable (hs : IsSympl X bas)
include hs
theorem EF_bas_inr (v : X.Λ) (j : Fin g) :
    EF X v (bas (Pi.single (Sum.inr j) 1)) = -(bas.symm v (Sum.inl j) : ℤ) := by
  conv_lhs => rw [← bas.apply_symm_apply v]
  rw [hs]
  simp [omegaStd, Pi.single_apply]
variable {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
omit hs in

theorem IsAdapted.symm_apply_eq_zero {v : X.Λ} (hv : (v : Fin r → E) ∈ Submodule.span E {ξ})
    {t : Fin g ⊕ Fin g} (ht : ∀ k ∈ S, t ≠ Sum.inl k) : bas.symm v t = 0 := by
  have h := (hA v).1 hv
  clear hv
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, hk, rfl⟩ := hv
    rw [LinearEquiv.symm_apply_apply, Pi.single_eq_of_ne (ht k hk)]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, Pi.add_apply, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, Pi.smul_apply, hu, smul_zero]
omit hs in

theorem IsAdapted.symm_smul_eq_zero (hξ : ξ ∈ X.Λ) (α : 𝓞 E) {t : Fin g ⊕ Fin g}
    (ht : ∀ k ∈ S, t ≠ Sum.inl k) : bas.symm (α • ⟨ξ, hξ⟩) t = 0 :=
  hA.symm_apply_eq_zero (Submodule.mem_span_singleton.2 ⟨α, rfl⟩) ht
theorem IsAdapted.cuspLin_ne_zero (hξ : X.IsIso ξ) (τ : X.Ψ) : cuspLin X bas ξ τ ≠ 0 := by
  intro h
  have h1 : bas.symm ⟨ξ, hξ.1⟩ = 0 := by
    funext t
    rcases t with j | j
    · have h2 := EF_bas_inr hs ⟨ξ, hξ.1⟩ j
      rw [EF_eq_zero_of_herm X ((map_eq_zero τ.1).1 (congrFun h j))] at h2
      simpa using h2
    · simpa using hA.symm_smul_eq_zero hξ.1 1 (t := Sum.inr j) (by simp)
  exact hξ.2.2 (congrArg Subtype.val (bas.symm.map_eq_zero_iff.1 h1))
variable (idx : Fin g ≃ X.Ψ × Fin r)
end Modes
section Complement
variable {X} {ξ : Fin r → E}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (hs : IsSympl X bas) {S : Finset (Fin g)}
  (hA : IsAdapted X bas ξ S) (idx : Fin g ≃ X.Ψ × Fin r)
include hs hA
end Complement
section Expansion
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
def splitTerm {n : ℕ} (a b : Fin n → Fin g → ℝ) (y : Frame X.Ψ r) (m : Fin n → Fin g → ℤ)
    (z : Fin n → Fin g → ℂ) : ℂ :=
  (∏ k, cexp (Real.pi / 2 * (z k ⬝ᵥ splitMat X bas idx y *ᵥ z k))) *
    ∏ k, CanTh.thTerm (tauMat X bas idx y) (a k) (b k) (hMat X bas idx y *ᵥ z k) (m k)
def flowCoeff (n : ℕ) (a b : Fin n → Fin g → ℝ) (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n))
    (y : Frame X.Ψ r) (m : Fin n → Fin g → ℤ) : ℂ :=
  (hMat X bas idx y).det ^ (n / 2) * polyDeriv P (letterDir X hr idx) (splitTerm X bas idx a b y m) 0
variable {X bas} (hs : IsSympl X bas)
include hs
variable {ξ : Fin r → E} {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
end Expansion
variable {X} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
theorem exists_isAdapted (hs : IsSympl X bas) {ξ : Fin r → E} (hξ : herm X.Gm ξ ξ = 0) :
    ∃ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (S : Finset (Fin g)),
      IsSympl X bas' ∧ IsAdapted X bas' ξ S := by
  let J : Submodule ℤ (Fin g ⊕ Fin g → ℤ) :=
    { carrier := {m | (bas m : Fin r → E) ∈ Submodule.span E {ξ}}
      add_mem' := fun {u v} hu hv => by
        rw [Set.mem_setOf_eq, map_add]; exact add_mem hu hv
      zero_mem' := by simp
      smul_mem' := fun k u hu => by
        rw [Set.mem_setOf_eq, map_zsmul, AddSubgroupClass.coe_zsmul]; exact zsmul_mem hu k }
  have hJ (m) : m ∈ J ↔ (bas m : Fin r → E) ∈ Submodule.span E {ξ} := Iff.rfl
  have hω (u v : Fin g ⊕ Fin g → ℤ) :
      standardAltForm (fun _ : Fin g => (1 : ℤ)) u v = omegaStd u v := by
    simp [standardAltForm_apply, omegaStd]
  obtain ⟨g', e, S, h₁, h₂, h₃⟩ := exists_symplectic_coordinates_adapted
    (isAlt_standardAltForm fun _ : Fin g => (1 : ℤ)) bijective_standardAltForm_one (I := J)
    (fun k m hk h => by
      rw [hJ, map_zsmul, AddSubgroupClass.coe_zsmul, ← Int.cast_smul_eq_zsmul E] at h
      exact (hJ m).2 ((Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hk : (k : E) ≠ 0)).1 h))
    (fun u hu v hv => by
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 ((hJ u).1 hu)
      obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 ((hJ v).1 hv)
      obtain ⟨τ⟩ := nonempty_type X
      have h := hs u v
      rw [← hα, ← hβ, EF_eq_zero_of_herm X ((map_eq_zero τ.1).1 ?_)] at h
      · rw [hω]; simpa using h
      · have h1 (γ : E) : Data.emb τ.1 (γ • ξ) = τ.1 γ • Data.emb τ.1 ξ := by
          funext a; simp [Data.emb]
        rw [← hermC_emb, h1, h1, hermC_smul_left, hermC_smul_right, hermC_emb, hξ]
        simp) (Or.inl rfl)
  obtain rfl : g' = g := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h₃
    omega
  refine ⟨e.trans bas, S, fun u v => ?_, fun v => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hs, ← hω, h₁, one_mul]
  · obtain ⟨m, rfl⟩ := bas.surjective v
    rw [← hJ, h₂, ← Submodule.apply_mem_span_image_iff_mem_span (f := bas.toLinearMap) bas.injective,
      Set.image_image]
    rfl
example : ∃ (bas : (Fin 2 ⊕ Fin 2 → ℤ) ≃ₗ[ℤ] HyperbolicCusp.flagData.Λ) (S : Finset (Fin 2)),
    IsSympl _ bas ∧ HyperbolicCusp.flagData.IsIso ![1, 1] ∧ IsAdapted _ bas ![1, 1] S ∧
      Gauss.one ∈ HyperbolicCusp.flagData.dom ∧ ∀ τ, cuspLin _ bas ![1, 1] τ ≠ 0 := by
  obtain ⟨bas, S, h₁, h₂⟩ := exists_isAdapted Gauss.isSympl_bas HyperbolicCusp.isIso_one.2.1
  exact ⟨bas, S, h₁, HyperbolicCusp.isIso_one, h₂, Gauss.one_mem,
    h₂.cuspLin_ne_zero h₁ HyperbolicCusp.isIso_one⟩
end
end GlobalTheory.ThFr


