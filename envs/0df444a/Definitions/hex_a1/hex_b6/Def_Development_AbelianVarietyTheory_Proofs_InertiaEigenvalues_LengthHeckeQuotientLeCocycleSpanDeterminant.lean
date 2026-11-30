-- Prove2me | Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T00:54:01.836701+00:00
-- url     : https://prove2.me/theorems/a1b65377-04dd-55b6-a85e-4ce7ba48ecfc
-- title:
--   Length Hecke Quotient Le Cocycle Span Determinant
-- statement:
--   Definitions and structural lemmas for Length Hecke Quotient Le Cocycle Span Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_19.hex_c3.Thm_GlobalTheory_DetGen_matKO_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
namespace GlobalTheory.CutDet
section Abs
open scoped Kronecker
variable {O : Type} [CommRing O] [IsDomain O]
theorem matKO_mk {k : ℕ} (A : Matrix (Fin k) (Fin k) O) (v : Fin k → FractionRing O) :
    matKO A (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((A.map (algebraMap O (FractionRing O))).mulVec v) := rfl
def matHom (k : ℕ) : Matrix (Fin k) (Fin k) O →ₐ[O] Module.End O (KOG O k) :=
  AlgHom.ofLinearMap
    { toFun := matKO
      map_add' := fun A B => LinearMap.ext fun x => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [LinearMap.add_apply, matKO_mk, matKO_mk, matKO_mk, ← Submodule.Quotient.mk_add,
          Matrix.map_add _ (map_add _), Matrix.add_mulVec]
      map_smul' := fun c A => LinearMap.ext fun x => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [LinearMap.smul_apply, matKO_mk, matKO_mk, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        funext j
        rw [Pi.smul_apply, Algebra.smul_def c (Matrix.mulVec _ _ _)]
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
    (LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change matKO 1 _ = _
      rw [matKO_mk, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      rfl)
    (fun A B => LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change matKO (A * B) (Submodule.Quotient.mk v) = matKO A (matKO B (Submodule.Quotient.mk v))
      rw [matKO_mk, matKO_mk, matKO_mk, Matrix.map_mul, Matrix.mulVec_mulVec])
end Abs
section Abs2
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
end Abs2
section Span
variable {O X Γ M : Type} [CommRing O] [Ring M] [Algebra O M] [Monoid Γ]
def spanAlg (T : Subalgebra O (X → O)) (rep : X → (Γ →* M)) : Subalgebra O (X → M) where
  carrier := {a | ∃ (m : ℕ) (f : Fin m → X → O) (g : Fin m → Γ), (∀ k, f k ∈ T) ∧
      a = ∑ k, fun x => f k x • rep x (g k)}
  mul_mem' := by
    rintro _ _ ⟨m, f, g, hf, rfl⟩ ⟨m', f', g', hf', rfl⟩
    let e := (finProdFinEquiv (m := m) (n := m')).symm
    refine ⟨m * m', fun k => f (e k).1 * f' (e k).2, fun k => g (e k).1 * g' (e k).2,
      fun k => T.mul_mem (hf _) (hf' _), ?_⟩
    rw [e.sum_comp (fun k => fun x => (f k.1 * f' k.2) x • rep x (g k.1 * g' k.2)), Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    funext x
    simp [smul_smul, mul_comm]
  add_mem' := by
    rintro _ _ ⟨m, f, g, hf, rfl⟩ ⟨m', f', g', hf', rfl⟩
    refine ⟨m + m', Fin.append f f', Fin.append g g', fun k => ?_, ?_⟩
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simpa using hf k
      · simpa using hf' k
    · rw [Fin.sum_univ_add]
      simp
  algebraMap_mem' := fun c => ⟨1, fun _ => algebraMap O _ c, fun _ => 1, fun _ => T.algebraMap_mem c, by
    funext x
    simp [Algebra.algebraMap_eq_smul_one]⟩
@[reducible] def blockDim (r : ℕ) {τ : Type} : Option τ → ℕ
  | none => r
  | some _ => 1
def blockHom {A τ : Type} [Ring A] [Algebra O A] {r : ℕ} (f : A →ₐ[O] Matrix (Fin r) (Fin r) O)
    (χ : τ → (A →ₐ[O] O)) : ∀ j : Option τ, A →ₐ[O] Matrix (Fin (blockDim r j)) (Fin (blockDim r j)) O
  | none => f
  | some c => (Algebra.ofId O (Matrix (Fin 1) (Fin 1) O)).comp (χ c)
end Span
end GlobalTheory.CutDet
end


