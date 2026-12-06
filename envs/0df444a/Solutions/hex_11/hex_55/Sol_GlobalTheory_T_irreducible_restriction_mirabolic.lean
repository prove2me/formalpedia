-- Prove2me | solution 1 for GlobalTheory.T.irreducible_restriction_mirabolic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:47.485261+00:00
-- url     : https://prove2.me/submissions/748066e4-ef8e-49d3-b7ec-b1869bc774f3

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolic
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_cd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicStatement
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_JacInj_jacMap_injective
import Theorems.hex_7d.hex_70.Thm_GlobalTheory_LeftEndJacquet_exists_injective_of_eigen
import Theorems.hex_d5.hex_3a.Thm_GlobalTheory_LeftEndJacquet_exists_injective_of_extTensor
import Theorems.hex_86.hex_73.Thm_GlobalTheory_LeftEndJacquet_ext_scalar
import Theorems.hex_99.hex_31.Thm_GlobalTheory_LeftEndJacquet_isIrreducible_of_injective
import Theorems.hex_f8.hex_97.Thm_GlobalTheory_LeftEndJacquet_scalar_comm
import Theorems.hex_41.hex_87.Thm_GlobalTheory_SmGL_IrrQuot_exists_irreducible_smooth_quotient
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_a1.hex_eb.Thm_GlobalTheory_T_filtration_central_character_isolate
import Theorems.hex_40.hex_4b.Thm_GlobalTheory_T_jacquet_mirabolic_induction_character
import Theorems.hex_bf.hex_9d.Thm_P2M_GlobalTheory_LeftEndJacquet_aeval_jac__eq_zero_of_surjective_89b64581e3ff
import Theorems.hex_10.hex_ae.Thm_P2M_GlobalTheory_LeftEndJacquet_exists_injective_ind__82fb0998f117
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
namespace GlobalTheory.LeftEndJacquet
theorem isIrreducible : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : Fin 1 ⊕ m ≃ n) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [Nontrivial V'] (π : Representation ℂ (GL n k) V) (π' : Representation ℂ (GL m k) V') (hπ : IsSmooth π) (hirr : π.IsIrreducible) (hπ' : IsSmooth π') (hfl : HasFiniteLength π') (ξ : kˣ →* ℂˣ) (hξ : IsSmoothChar ξ) (ϖ : kˣ) (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e π)) (hS : Monotone S) (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤) (t₀ : Fin N) (φ : (subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (detRep (Fin 1) ξ) π')) (hother : ∀ t, t ≠ t₀ → ∃ c : ℂ, c ≠ (ξ ϖ : ℂ) ∧ ∀ w ∈ (S t.succ).toSubmodule, jac₂ e π (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) w - c • w ∈ (S t.castSucc).toSubmodule) (hii : ∀ (m' : Type) [Fintype m'] [DecidableEq m'] (e' : Fin 1 ⊕ m' ≃ m), ∃ q : Polynomial ℂ, q.eval (ξ ϖ : ℂ) ≠ 0 ∧ Polynomial.aeval (jac₂ e' π' (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q = 0), π'.IsIrreducible := by
  intro k _ _ _ _ hG n m _ _ _ _ e V V' _ _ _ _ _ π π' hπ hirr hπ' hfl ξ hξ ϖ N S hS h0 hN t₀ φ hother hii
  have hzc : ∀ g : GL (Fin 1) k × GL m k,
      g * (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) = (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) * g :=
    fun g => Prod.ext (scalar_comm ϖ g.1) (by simp)
  have hoth : ∀ t, t ≠ t₀ → ∃ q : Polynomial ℂ, q.eval (ξ ϖ : ℂ) ≠ 0 ∧ ∀ w ∈ (S t.succ).toSubmodule,
      Polynomial.aeval (jac₂ e π (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q w ∈
        (S t.castSucc).toSubmodule := by
    intro t ht
    obtain ⟨c, hc, hw⟩ := hother t ht
    refine ⟨Polynomial.X - Polynomial.C c, by simpa [sub_eq_zero] using hc.symm, fun w hw' => ?_⟩
    simpa [Module.algebraMap_end_apply] using hw w hw'
  obtain ⟨p, hpsurj, hpinj⟩ := GlobalTheory.T.filtration_central_character_isolate (jac₂ e π) (extTensor (detRep (Fin 1) ξ) π') N S hS h0 hN
    _ hzc t₀ (ξ ϖ) ⟨φ⟩ (ext_scalar π' ξ ϖ) hoth
  obtain ⟨Y, _, _, τ, hτs, hτirr, qτ, hqτ⟩ :=
    IrrQuot.exists_irreducible_smooth_quotient π' hπ' hfl inferInstance
  haveI : Nontrivial Y := Model.nontrivial_of_isIrreducible hτirr
  let T : (extTensor (detRep (Fin 1) ξ) π').IntertwiningMap (extTensor (detRep (Fin 1) ξ) τ) :=
    ⟨TensorProduct.map LinearMap.id qτ.toLinearMap, fun g => by
      apply TensorProduct.ext'
      intro x y
      simp [extTensor_tmul, qτ.isIntertwining]⟩
  have hT : Function.Surjective T := TensorProduct.map_surjective Function.surjective_id hqτ
  obtain ⟨y, hy⟩ := exists_ne (0 : ℂ ⊗[ℂ] Y)
  obtain ⟨x, rfl⟩ := hT y
  obtain ⟨v, -, rfl⟩ := hpsurj x
  obtain ⟨ι₀, hι₀⟩ := exists_injective_ind₂ e π (extTensor (detRep (Fin 1) ξ) τ) hπ hirr (T.comp p) ⟨v, hy⟩
  let ι : (jac₂ e π).IntertwiningMap (jac₂ e (ind₂ e (extTensor (detRep (Fin 1) ξ) τ))) :=
    ⟨(jacMap (two e) ι₀).toLinearMap, fun g => (jacMap (two e) ι₀).isIntertwining' _⟩
  have hι : Function.Injective ι :=
    JacInj.jacMap_injective k Bool n _ (two e) V _ π _ ι₀ (isSmooth_parInd _ _) hι₀
  have hkill : ∀ (m' : Type) [Fintype m'] [DecidableEq m'] (e' : Fin 1 ⊕ m' ≃ m), ∃ q : Polynomial ℂ,
      q.eval (ξ ϖ : ℂ) ≠ 0 ∧ Polynomial.aeval (jac₂ e' τ (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q = 0 := by
    intro m' _ _ e'
    obtain ⟨q, hq, hq0⟩ := hii m' e'
    exact ⟨q, hq, aeval_jac₂_eq_zero_of_surjective π' τ qτ hqτ e' _ q hq0⟩
  obtain ⟨N₂, S₂, hS₂, h0₂, hN₂, t₂, ⟨φ₂⟩, hoth₂⟩ := GlobalTheory.T.jacquet_mirabolic_induction_character hG e τ hτs ξ hξ ϖ hkill
  obtain ⟨p₂, -, hp₂⟩ := GlobalTheory.T.filtration_central_character_isolate _ (extTensor (detRep (Fin 1) ξ) τ) N₂ S₂ hS₂ h0₂ hN₂
    _ hzc t₂ (ξ ϖ) ⟨φ₂⟩ (ext_scalar τ ξ ϖ) hoth₂
  obtain ⟨ψ, hψ⟩ := exists_injective_of_eigen _ _ _ _ _ hzc (ξ ϖ) p hpsurj hpinj ι hι p₂ hp₂
  obtain ⟨ψ', hψ'⟩ := exists_injective_of_extTensor _ π' τ ψ hψ
  exact isIrreducible_of_injective π' τ hτirr ψ' hψ'
end GlobalTheory.LeftEndJacquet
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : Fin 1 ⊕ m ≃ n) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [Nontrivial V'] (π : Representation ℂ (GL n k) V) (π' : Representation ℂ (GL m k) V') (hπ : IsSmooth π) (hirr : π.IsIrreducible) (hπ' : IsSmooth π') (hfl : HasFiniteLength π') (ξ : kˣ →* ℂˣ) (hξ : IsSmoothChar ξ) (ϖ : kˣ) (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e π)) (hS : Monotone S) (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤) (t₀ : Fin N) (φ : (subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (detRep (Fin 1) ξ) π')) (hother : ∀ t, t ≠ t₀ → ∃ c : ℂ, c ≠ (ξ ϖ : ℂ) ∧ ∀ w ∈ (S t.succ).toSubmodule, jac₂ e π (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) w - c • w ∈ (S t.castSucc).toSubmodule) (hii : ∀ (m' : Type) [Fintype m'] [DecidableEq m'] (e' : Fin 1 ⊕ m' ≃ m), ∃ q : Polynomial ℂ, q.eval (ξ ϖ : ℂ) ≠ 0 ∧ Polynomial.aeval (jac₂ e' π' (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) q = 0), π'.IsIrreducible := by
  first | exact @GlobalTheory.LeftEndJacquet.isIrreducible | exact GlobalTheory.LeftEndJacquet.isIrreducible | (intros; apply GlobalTheory.LeftEndJacquet.isIrreducible <;> assumption)
