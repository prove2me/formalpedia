-- Prove2me | Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
-- name    : GroundTheory_AutomorphicForms_FiniteLengthPieces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:00.575805+00:00
-- url     : https://prove2.me/theorems/83131549-962a-50e4-905a-6b4f70c7661c
-- title:
--   Finite Length Pieces
-- statement:
--   Definitions and structural lemmas for Finite Length Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_af.hex_37.Thm_GroundTheory_Automorphic_Parabolic_exists_diagPow_eq
import Theorems.hex_ff.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_levJacquetAction_mk
import Theorems.hex_cf.hex_ef.Thm_GroundTheory_Automorphic_Parabolic_leviProj_mem_integralGL
import Theorems.hex_7f.hex_61.Thm_GroundTheory_Automorphic_Parabolic_leviProj_of_mem_levi
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical
import Theorems.hex_19.hex_c1.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_cellInnerHom_diagPow
import Theorems.hex_89.hex_a4.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_leviPar_diagPow
import Theorems.hex_f4.hex_f3.Thm_GroundTheory_Automorphic_Parabolic_normLeviParSqrtModular_eq_one
import Theorems.hex_c2.hex_50.Thm_GroundTheory_Automorphic_Parabolic_permGL_mem_integralGL
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_70.hex_74.Thm_GroundTheory_Automorphic_mem_indSpace
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
namespace Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
section Conj
variable {w : Equiv.Perm (Fin n)}
theorem permGL_conj_mem_levi (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) {m : GL (Fin n) F}
    (hm : m ∈ levi F n δ) : permGL F w * m * (permGL F w)⁻¹ ∈ levi F n β := by
  rw [mem_levi]
  intro i j hij
  rw [permGL_conj_apply]
  refine (mem_levi.1 hm) _ _ fun e => hij ?_
  simpa using (h _ _).1 e
theorem permGL_inv_conj_mem_levi (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) {m : GL (Fin n) F}
    (hm : m ∈ levi F n β) : (permGL F w)⁻¹ * m * permGL F w ∈ levi F n δ := by
  rw [mem_levi]
  intro i j hij
  have e1 : (permGL F w)⁻¹ * m * permGL F w =
      permGL F w⁻¹ * m * (permGL F w⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
  rw [e1, permGL_conj_apply, inv_inv]
  exact (mem_levi.1 hm) _ _ fun e => hij ((h _ _).2 e)
def leviConj (w : Equiv.Perm (Fin n)) (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    levi F n δ ≃ₜ* levi F n β where
  toFun m := ⟨permGL F w * m * (permGL F w)⁻¹, permGL_conj_mem_levi h m.2⟩
  invFun m := ⟨(permGL F w)⁻¹ * m * permGL F w, permGL_inv_conj_mem_levi h m.2⟩
  left_inv m := Subtype.ext (by simp [mul_assoc])
  right_inv m := Subtype.ext (by simp [mul_assoc])
  map_mul' m m' := Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul
    continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul
    continuous_const).subtype_mk _
end Conj
section Matching
open MeasureTheory Measure
variable {w : Equiv.Perm (Fin n)}
theorem mem_cellLeviSub (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) (m : levi F n δ) :
    m ∈ cellLeviSub F β δ w := by
  refine Subgroup.mem_subgroupOf.2 ⟨m.2, fun i j hij => ?_⟩
  refine (mem_levi.1 m.2) i j fun e => ?_
  have := (h i j).1 e
  simp only [Function.comp_apply] at hij
  rw [this] at hij
  exact lt_irrefl _ hij
theorem leviUnipotent_eq_one (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b))
    (u : leviUnipotent F n β (δ ∘ ⇑w⁻¹)) : (u : levi F n β) = 1 := by
  have hu : (((u : levi F n β) : GL (Fin n) F)) ∈ unipotentRadical F n (δ ∘ ⇑w⁻¹) :=
    Subgroup.mem_subgroupOf.1 u.2
  obtain ⟨-, hu1⟩ := mem_unipotentRadical.1 hu
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  by_cases hb : β i = β j
  · exact hu1 i j ((h (w⁻¹ i) (w⁻¹ j)).2 (by simpa using hb))
  · have hij : i ≠ j := fun e => hb (e ▸ rfl)
    rw [(mem_levi.1 (u : levi F n β).2) i j hb]
    simp [Matrix.one_apply_ne hij]
theorem innerMk_injective (σ : Representation ℂ (levi F n β) W)
    (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    Function.Injective
      (Representation.Coinvariants.mk (σ.comp (leviUnipotent F n β (δ ∘ ⇑w⁻¹)).subtype)) := by
  intro x y hxy
  rw [Representation.Coinvariants.mk_eq_iff] at hxy
  have hker : Representation.Coinvariants.ker
      (σ.comp (leviUnipotent F n β (δ ∘ ⇑w⁻¹)).subtype) = ⊥ := by
    refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨u, v⟩, rfl⟩
    simp [leviUnipotent_eq_one h u]
  rw [hker] at hxy
  exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hxy)
def innerEquiv (σ : Representation ℂ (levi F n β) W) (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    W ≃ₗ[ℂ] innerJacquetSpace β δ w σ :=
  LinearEquiv.ofBijective (Representation.Coinvariants.mk _)
    ⟨innerMk_injective σ h, Representation.Coinvariants.mk_surjective _⟩
theorem innerEquiv_apply (σ : Representation ℂ (levi F n β) W)
    (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) (v : W) :
    innerEquiv σ h v = Representation.Coinvariants.mk _ v :=
  rfl
theorem permConj_mem_integralGL (w : Equiv.Perm (Fin n)) {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    permGL F w * k * (permGL F w)⁻¹ ∈ integralGL F n :=
  (integralGL F n).mul_mem ((integralGL F n).mul_mem (permGL_mem_integralGL w) hk)
    ((integralGL F n).inv_mem (permGL_mem_integralGL w))
theorem normScalarHom_eq_one (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    normScalarHom F β δ w = 1 := by
  ext b
  obtain ⟨μ, hμ⟩ := exists_diagPow_eq (γ := δ) (δ := β ∘ w) b
  rw [hμ (normScalarHom F β δ w) fun k hk => ?_, hμ (1 : leviPar F n δ (β ∘ w) →* ℂ)
    fun _ _ => rfl]
  · have hA := modularCharacter_leviPar_diagPow (F := F) (γ := δ) (δ := β ∘ w) μ
    have hB := modularCharacter_cellInnerHom_diagPow (F := F) (β := β) (γ := δ) (w := w) μ
    have hA1 : ∏ s : {ij : Fin n × Fin n // δ ij.1 = δ ij.2 ∧ (β ∘ w) ij.1 < (β ∘ w) ij.2},
        Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
          Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2) = 1 :=
      Finset.prod_eq_one fun s _ => absurd s.2.2 (by
        rw [show (β ∘ w) s.1.1 = (β ∘ w) s.1.2 from (h _ _).1 s.2.1]
        exact lt_irrefl _)
    have hB1 : ∏ s : {p : Fin n × Fin n // (β ∘ w) p.1 = (β ∘ w) p.2 ∧ δ p.1 < δ p.2},
        Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
          Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2) = 1 :=
      Finset.prod_eq_one fun s _ => absurd s.2.2 (by
        rw [show δ s.1.1 = δ s.1.2 from (h _ _).2 s.2.1]
        exact lt_irrefl _)
    rw [hA1] at hA
    rw [hB1] at hB
    show ((NNReal.sqrt (modularCharacter (⟨Cartan.diagPow F n μ, diagPow_mem_leviPar μ⟩ :
        leviPar F n δ (β ∘ w))) : ℝ) : ℂ) *
      (((NNReal.sqrt (modularCharacter (cellInnerHom β δ w ⟨Cartan.diagPow F n μ,
        diagPow_mem_levi μ, diagPow_mem_blockUpper' (β ∘ w) μ⟩)) : ℝ) : ℂ))⁻¹ = 1
    rw [hA, hB]
    simp
  · change normLeviParSqrtModular F δ (β ∘ w) k *
      (normLeviParSqrtModular F β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w k))⁻¹ = 1
    rw [normLeviParSqrtModular_eq_one hk, normLeviParSqrtModular_eq_one
      (leviProj_mem_integralGL (p := permConj F β w
        (Subgroup.inclusion cellLeviParabolic_le_blockUpper k))
          (permConj_mem_integralGL w hk))]
    simp
theorem normInducing_eq_levJacquetAction (σ : Representation ℂ (levi F n β) W)
    (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) (b : cellLeviSub F β δ w)
    (x : innerJacquetSpace β δ w σ) :
    normInducing σ δ w b x =
      levJacquetAction β σ (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) x := by
  have h1 := congrArg (fun ψ : leviPar F n δ (β ∘ w) →* ℂ => ψ (cellLeviSubIncl F β δ w b))
    (normScalarHom_eq_one (F := F) h)
  have h2 : normLeviParSqrtModular F δ (β ∘ w) (cellLeviSubIncl F β δ w b) *
      normLeviParInvSqrtModular F β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) =
      1 := h1
  change normLeviParSqrtModular F δ (β ∘ w) (cellLeviSubIncl F β δ w b) •
    (normLeviParInvSqrtModular F β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) •
      levJacquetAction β σ (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) x) = _
  rw [smul_smul, h2, one_smul]
theorem leviInfIncl_cellInnerHom (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b))
    (b : cellLeviSub F β δ w) :
    leviInfIncl β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) =
      leviConj w h (b : levi F n δ) := by
  apply Subtype.ext
  have hm := permGL_conj_mem_levi h (b : levi F n δ).2
  have e1 : permConj F β w (Subgroup.inclusion cellLeviParabolic_le_blockUpper
      (cellLeviSubIncl F β δ w b)) = ⟨_, levi_le_blockUpper hm⟩ := Subtype.ext rfl
  show ((leviProj F n β (permConj F β w (Subgroup.inclusion cellLeviParabolic_le_blockUpper
      (cellLeviSubIncl F β δ w b))) : levi F n β) : GL (Fin n) F) = _
  rw [e1, leviProj_of_mem_levi hm]
  rfl
theorem piece_apply_eq (σ : Representation ℂ (levi F n β) W)
    (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b))
    (f : indSpace (cellLeviSub F β δ w) (normInducing σ δ w)) (g : levi F n δ) :
    (f : levi F n δ → innerJacquetSpace β δ w σ) g =
      innerEquiv σ h (σ (leviConj w h g)
        ((innerEquiv σ h).symm ((f : levi F n δ → innerJacquetSpace β δ w σ) 1))) := by
  have hf := ((mem_indSpace).1 f.2).1 ⟨g, mem_cellLeviSub h g⟩ 1
  rw [mul_one] at hf
  change (f : levi F n δ → innerJacquetSpace β δ w σ) g = _ at hf
  rw [hf, normInducing_eq_levJacquetAction σ h]
  conv_lhs => rw [← (innerEquiv σ h).apply_symm_apply
    ((f : levi F n δ → innerJacquetSpace β δ w σ) 1)]
  rw [innerEquiv_apply, innerEquiv_apply, levJacquetAction_mk, leviInfIncl_cellInnerHom h]
variable (w) in

def pieceEval (σ : Representation ℂ (levi F n β) W) (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    Representation.IntertwiningMap (indRep (cellLeviSub F β δ w) (normInducing σ δ w))
      (σ.comp (leviConj w h).toMulEquiv.toMonoidHom) where
  toLinearMap := (innerEquiv σ h).symm.toLinearMap ∘ₗ
    evalOne (cellLeviSub F β δ w) (normInducing σ δ w)
  isIntertwining' g := LinearMap.ext fun f => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, evalOne_apply]
    rw [coe_indRep_apply, one_mul, piece_apply_eq σ h f g, LinearEquiv.symm_apply_apply]
    rfl
end Matching
section Count
end Count
end Parabolic
end GroundTheory.Automorphic


