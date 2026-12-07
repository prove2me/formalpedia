-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalSignInert.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:25.385972+00:00
-- url     : https://prove2.me/submissions/e70efd95-abd6-4021-aab5-2f1d8eea0b8d

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSignatureRealisation
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNonsplitSignTotallyPositiveEqOne
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
import Definitions.hex_73.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassFirst
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_47.hex_c8.Thm_GlobalTheory_ClassParam_charpoly_dvd_of_aeval
import Theorems.hex_e3.hex_4e.Thm_GlobalTheory_CompanionTheory_TorusCh_CyclicVector_exists_cyclic_vector
import Theorems.hex_47.hex_30.Thm_GlobalTheory_DefU_AU_mk_eq_mk
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalSignInert
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (Q : SelfRecip E r)
namespace GlobalTheory.CompanionTheory.LocalSignInert
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) E) (hs : A.charpoly.Separable) (hQ : Q.1 ∣ A.charpoly) :
    ∃ ψ : Fld Q →ₗ[E] (Fin n → E), Function.Injective ψ ∧ (∀ y, ψ (alpha Q * y) = A *ᵥ ψ y) ∧
      LinearMap.range ψ = LinearMap.ker (Matrix.toLin' (aeval A Q.1)) := by
  obtain ⟨v, hv⟩ := GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_cyclic_vector E n A hs
  have hann : ∀ h : E[X], aeval A h *ᵥ v = 0 → A.charpoly ∣ h := by
    intro h hh
    refine GlobalTheory.ClassParam.charpoly_dvd_of_aeval A hs h ?_
    have h1 : ∀ y, aeval A h *ᵥ y = 0 := by
      intro y
      obtain ⟨g, rfl⟩ := hv y
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hh, Matrix.mulVec_zero]
    have h2 : Matrix.toLin' (aeval A h) = 0 := LinearMap.ext fun y => by
      rw [Matrix.toLin'_apply, h1 y]; rfl
    exact Matrix.toLin'.injective (by rw [h2, map_zero])
  obtain ⟨R, hR⟩ := hQ
  have hP0 : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hQ0 : Q.1 ≠ 0 := fun h => hP0 (by rw [hR, h, zero_mul])
  have hR0 : R ≠ 0 := fun h => hP0 (by rw [hR, h, mul_zero])
  obtain ⟨e₀, he₀⟩ : ∃ e : Fin n → E, e = aeval A R *ᵥ v := ⟨_, rfl⟩
  have hkill : ∀ u : E[X], aeval A (Q.1 * u) *ᵥ e₀ = 0 := by
    intro u
    rw [he₀, Matrix.mulVec_mulVec, ← map_mul, show Q.1 * u * R = u * (Q.1 * R) by ring, ← hR, map_mul,
      Matrix.aeval_self_charpoly, mul_zero, Matrix.zero_mulVec]
  have hmk : ∀ g g' : E[X], AdjoinRoot.mk Q.1 g = AdjoinRoot.mk Q.1 g' → aeval A g *ᵥ e₀ = aeval A g' *ᵥ e₀ := by
    intro g g' h
    obtain ⟨u, hu⟩ : Q.1 ∣ g - g' := AdjoinRoot.mk_eq_mk.1 h
    have h1 := hkill u
    rw [← hu, map_sub, Matrix.sub_mulVec, sub_eq_zero] at h1
    exact h1
  let rep : Fld Q → E[X] := fun y => (AdjoinRoot.mk_surjective (g := Q.1) y).choose
  have hrep : ∀ y : Fld Q, AdjoinRoot.mk Q.1 (rep y) = y := fun y =>
    (AdjoinRoot.mk_surjective (g := Q.1) y).choose_spec
  have hsm : ∀ (c : E) (g : E[X]), AdjoinRoot.mk Q.1 (c • g) = (c • (AdjoinRoot.mk Q.1 g : Fld Q) : Fld Q) := by
    intro c g
    rw [Polynomial.smul_eq_C_mul, map_mul, AdjoinRoot.mk_C, Algebra.smul_def]
    rfl
  let ψ : Fld Q →ₗ[E] (Fin n → E) :=
    { toFun := fun y => aeval A (rep y) *ᵥ e₀
      map_add' := fun y y' => by
        rw [← Matrix.add_mulVec, ← map_add]
        refine hmk _ _ ?_
        rw [map_add, hrep, hrep, hrep]
        rfl
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← Matrix.smul_mulVec, ← map_smul]
        refine hmk _ _ ?_
        rw [hsm, hrep, hrep]
        rfl }
  have hψ : ∀ g : E[X], ψ (AdjoinRoot.mk Q.1 g) = aeval A g *ᵥ e₀ := fun g => hmk _ _ (hrep _)
  refine ⟨ψ, (injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := Q.1) y
    rw [hψ, he₀, Matrix.mulVec_mulVec, ← map_mul] at hy
    have h1 : A.charpoly ∣ g * R := hann _ hy
    rw [hR] at h1
    exact AdjoinRoot.mk_eq_zero.2 ((mul_dvd_mul_iff_right hR0).1 h1)
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := Q.1) y
    have h1 : ∀ z : Fld Q, z = AdjoinRoot.mk Q.1 g → alpha Q * z = AdjoinRoot.mk Q.1 (X * g) := by
      intro z hz
      rw [hz, map_mul, AdjoinRoot.mk_X]
      rfl
    rw [h1 _ rfl, hψ, hψ, map_mul, aeval_X, ← Matrix.mulVec_mulVec]
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := Q.1) z
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, hψ, Matrix.mulVec_mulVec, ← map_mul]
      exact hkill g
    · intro hy
      obtain ⟨h, rfl⟩ := hv y
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← map_mul] at hy
      have h1 : A.charpoly ∣ Q.1 * h := hann _ hy
      rw [hR] at h1
      obtain ⟨g, hg⟩ := (mul_dvd_mul_iff_left hQ0).1 h1
      refine ⟨AdjoinRoot.mk Q.1 g, ?_⟩
      rw [hψ, he₀, Matrix.mulVec_mulVec, ← map_mul, hg, mul_comm]
end GlobalTheory.CompanionTheory.LocalSignInert
