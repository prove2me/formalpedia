-- Prove2me | Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
-- name    : GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:23.651227+00:00
-- url     : https://prove2.me/theorems/102f45c5-fbe7-5b7c-8e1e-ac5113ea3ffe
-- title:
--   Strong Approximation SLDouble Coset
-- statement:
--   Definitions and structural lemmas for Strong Approximation SLDouble Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDoubleCoset.lean

import Mathlib
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_43.hex_d1.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClass
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Theorems.hex_49.hex_5c.Thm_GroundTheory_Automorphic_AdelicGLn_det_finiteDiagonal
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_Automorphic_AdelicGLn_exists_finiteDiagonal_mem_nhds
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_01.hex_09.Thm_GroundTheory_Global_IdeleGroup_mem_finiteLevel
import Theorems.hex_27.hex_9e.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup_iff_toFinite_mem
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
namespace GroundTheory.Automorphic
noncomputable section
namespace AdelicGLn
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
def rationalFiniteGL : Subgroup (FiniteAdelicGL K n) :=
  (finiteDiagonal K n).range
def detClassSubgroup (U : Subgroup (FiniteAdelicGL K n)) :
    Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔
    U.map (Matrix.GeneralLinearGroup.det : FiniteAdelicGL K n →* (FiniteAdeleRing (𝓞 K) K)ˣ)
abbrev DetClassGroup (U : Subgroup (FiniteAdelicGL K n)) : Type _ :=
  (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ detClassSubgroup K n U
abbrev DoubleCosetSpace (U : Subgroup (FiniteAdelicGL K n)) : Type _ :=
  DoubleCoset.Quotient (rationalFiniteGL K n : Set (FiniteAdelicGL K n))
    (U : Set (FiniteAdelicGL K n))
variable {K n}
def detDoubleCoset (U : Subgroup (FiniteAdelicGL K n)) :
    DoubleCosetSpace K n U → DetClassGroup K n U :=
  Quotient.lift (fun g => (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g) : DetClassGroup K n U))
    (by
      intro a b hab
      obtain ⟨_, ⟨γ, rfl⟩, u, hu, rfl⟩ := DoubleCoset.rel_iff.1 hab
      refine (QuotientGroup.eq.2 ?_)
      have : (Matrix.GeneralLinearGroup.det a)⁻¹ *
          Matrix.GeneralLinearGroup.det (finiteDiagonal K n γ * a * u) =
          FiniteAdeleRing.unitEmbedding (𝓞 K) K (Matrix.GeneralLinearGroup.det γ) *
            Matrix.GeneralLinearGroup.det u := by
        rw [map_mul, map_mul, det_finiteDiagonal, mul_comm _ (Matrix.GeneralLinearGroup.det a),
          mul_assoc, inv_mul_cancel_left]
      rw [this]
      exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ⟨u, hu, rfl⟩))
@[simp]
theorem detDoubleCoset_mk (U : Subgroup (FiniteAdelicGL K n)) (g : FiniteAdelicGL K n) :
    detDoubleCoset U (DoubleCoset.mk _ _ g) = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g) :=
  rfl
theorem det_diagonalGL {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    Matrix.GeneralLinearGroup.det (diagonalGL d) = ∏ k, d k := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_diagonalGL, det_diagonal, Units.coe_prod]
theorem det_diagonalGL_mulSingle {R : Type*} [CommRing R] (hn : 0 < n) (a : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagonalGL (Pi.mulSingle (⟨0, hn⟩ : Fin n) a)) = a := by
  rw [det_diagonalGL, Finset.prod_pi_mulSingle', if_pos (Finset.mem_univ _)]
theorem exists_eq_finiteDiagonal_mul_mul (hn : 0 < n) {U : Subgroup (FiniteAdelicGL K n)}
    (hU : IsOpen (U : Set (FiniteAdelicGL K n))) {g g' : FiniteAdelicGL K n}
    (h : (Matrix.GeneralLinearGroup.det g)⁻¹ * Matrix.GeneralLinearGroup.det g' ∈
      detClassSubgroup K n U) :
    ∃ γ : GL (Fin n) K, ∃ u ∈ U, g' = finiteDiagonal K n γ * g * u := by
  obtain ⟨_, ⟨κ, rfl⟩, _, ⟨u₀, hu₀, rfl⟩, hκ⟩ := Subgroup.mem_sup.1 h
  set δ : GL (Fin n) K := diagonalGL (Pi.mulSingle (⟨0, hn⟩ : Fin n) κ)
  set g₁ : FiniteAdelicGL K n := finiteDiagonal K n δ * g * u₀
  have hg₁ : Matrix.GeneralLinearGroup.det g₁ = Matrix.GeneralLinearGroup.det g' := by
    simp only [g₁, map_mul, det_finiteDiagonal, δ, det_diagonalGL_mulSingle hn]
    rw [mul_comm _ (Matrix.GeneralLinearGroup.det g), mul_assoc, hκ, mul_inv_cancel_left]
  set x : FiniteAdelicGL K n := g' * g₁⁻¹
  have hx : Matrix.GeneralLinearGroup.det x = 1 := by
    rw [map_mul, map_inv, ← hg₁, mul_inv_cancel]
  have hcont : Continuous fun h : FiniteAdelicGL K n => g₁⁻¹ * h⁻¹ * x * g₁ :=
    ((continuous_const.mul continuous_inv).mul continuous_const).mul continuous_const
  have hx1 : g₁⁻¹ * x⁻¹ * x * g₁ = 1 := by group
  have hO : (fun h : FiniteAdelicGL K n => g₁⁻¹ * h⁻¹ * x * g₁) ⁻¹' (U : Set (FiniteAdelicGL K n)) ∈
      𝓝 x :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hx1]; exact U.one_mem))
  obtain ⟨γ, -, hγ⟩ := exists_finiteDiagonal_mem_nhds K n hx hO
  refine ⟨γ * δ, u₀ * (g₁⁻¹ * (finiteDiagonal K n γ)⁻¹ * x * g₁), mul_mem hu₀ hγ, ?_⟩
  simp only [x, g₁, map_mul]
  group
theorem detDoubleCoset_bijective (hn : 0 < n) {U : Subgroup (FiniteAdelicGL K n)}
    (hU : IsOpen (U : Set (FiniteAdelicGL K n))) : Function.Bijective (detDoubleCoset U) := by
  constructor
  · intro p q hpq
    rw [← DoubleCoset.out_eq' (rationalFiniteGL K n) U p,
      ← DoubleCoset.out_eq' (rationalFiniteGL K n) U q] at hpq ⊢
    rw [detDoubleCoset_mk, detDoubleCoset_mk, QuotientGroup.eq] at hpq
    obtain ⟨γ, u, hu, heq⟩ := exists_eq_finiteDiagonal_mul_mul hn hU hpq
    exact (DoubleCoset.eq _ _ _ _).2 ⟨finiteDiagonal K n γ, ⟨γ, rfl⟩, u, hu, heq⟩
  · intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨DoubleCoset.mk _ _ (diagonalGL (Pi.mulSingle (⟨0, hn⟩ : Fin n) a)), by
      rw [detDoubleCoset_mk, det_diagonalGL_mulSingle hn]⟩
def doubleCosetEquiv (hn : 0 < n) {U : Subgroup (FiniteAdelicGL K n)}
    (hU : IsOpen (U : Set (FiniteAdelicGL K n))) : DoubleCosetSpace K n U ≃ DetClassGroup K n U :=
  Equiv.ofBijective _ (detDoubleCoset_bijective hn hU)
@[simp]
theorem doubleCosetEquiv_mk (hn : 0 < n) {U : Subgroup (FiniteAdelicGL K n)}
    (hU : IsOpen (U : Set (FiniteAdelicGL K n))) (g : FiniteAdelicGL K n) :
    doubleCosetEquiv hn hU (DoubleCoset.mk _ _ g) =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.det g) :=
  rfl
open GroundTheory.Global GroundTheory.Global.IdeleGroup
variable (K)
theorem toFinite_diagonal (a : Kˣ) :
    toFinite K (IdeleGroup.diagonal K a) = FiniteAdeleRing.unitEmbedding (𝓞 K) K a :=
  Units.ext rfl
theorem comap_toFinite_sup (L : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ L).comap (toFinite K) =
      (IdeleGroup.diagonal K).range ⊔ L.comap (toFinite K) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨_, ⟨a, rfl⟩, l, hl, hal⟩ := Subgroup.mem_sup.1 (Subgroup.mem_comap.1 hx)
    refine Subgroup.mem_sup.2 ⟨IdeleGroup.diagonal K a, ⟨a, rfl⟩, (IdeleGroup.diagonal K a)⁻¹ * x,
      ?_, mul_inv_cancel_left _ _⟩
    rw [Subgroup.mem_comap, map_mul, map_inv, toFinite_diagonal, ← hal, inv_mul_cancel_left]
    exact hl
  · refine sup_le ?_ (Subgroup.comap_mono le_sup_right)
    rintro _ ⟨a, rfl⟩
    rw [Subgroup.mem_comap, toFinite_diagonal]
    exact Subgroup.mem_sup_left ⟨a, rfl⟩
def toFiniteQuotient (L : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    IdeleGroup K →* (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ L) :=
  (QuotientGroup.mk' _).comp (toFinite K)
theorem toFiniteQuotient_surjective (L : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    Function.Surjective (toFiniteQuotient K L) :=
  (QuotientGroup.mk'_surjective _).comp fun x => ⟨ofFinite x, toFinite_ofFinite x⟩
theorem ker_toFiniteQuotient (L : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (toFiniteQuotient K L).ker = (IdeleGroup.diagonal K).range ⊔ L.comap (toFinite K) := by
  rw [toFiniteQuotient, ← MonoidHom.comap_ker, QuotientGroup.ker_mk', comap_toFinite_sup]
def finiteQuotientEquiv (L : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ L) ≃*
      IdeleGroup K ⧸ ((IdeleGroup.diagonal K).range ⊔ L.comap (toFinite K)) :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_toFiniteQuotient K L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toFiniteQuotient_surjective K L))).symm
@[simp]
theorem finiteQuotientEquiv_mk (L : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ)
    (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteQuotientEquiv K L (QuotientGroup.mk a) = QuotientGroup.mk (ofFinite a) := by
  rw [finiteQuotientEquiv, MulEquiv.symm_apply_eq]
  change _ = QuotientGroup.mk (toFinite K (ofFinite a))
  rw [toFinite_ofFinite]
theorem positiveAt_empty : positiveAt (∅ : Set {w : InfinitePlace K // w.IsReal}) = ⊤ :=
  eq_top_iff.2 fun _ _ w hw => absurd hw (Set.notMem_empty w)
def finiteModulus (𝔪 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ ⊥) : Modulus K :=
  ⟨𝔪, h𝔪, ∅⟩
def finiteQuotientEquivRayClassGroup (𝔪 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ ⊥) :
    (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ idealLevel 𝔪) ≃*
      (finiteModulus K 𝔪 h𝔪).RayClassGroup :=
  (finiteQuotientEquiv K (idealLevel 𝔪)).trans (QuotientGroup.quotientMulEquivOfEq (by
    rw [Modulus.rayGroup, Modulus.congruenceSubgroup, finiteModulus, positiveAt_empty, inf_top_eq]))
def finiteQuotientEquivClassGroup :
    (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ finiteLevel 0) ≃*
      ClassGroup (𝓞 K) :=
  (finiteQuotientEquiv K (finiteLevel 0)).trans
    ((QuotientGroup.quotientMulEquivOfEq (by
      congr 1
      ext x
      exact (mem_standardOpenSubgroup_iff_toFinite_mem x).symm)).trans
      IdeleGroup.quotientEquivClassGroup)
variable {K}
def doubleCosetEquivRayClassGroup (hn : 0 < n) {U : Subgroup (FiniteAdelicGL K n)}
    (hU : IsOpen (U : Set (FiniteAdelicGL K n))) (𝔪 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ ⊥)
    (hdet : U.map (Matrix.GeneralLinearGroup.det : FiniteAdelicGL K n →* (FiniteAdeleRing (𝓞 K) K)ˣ) =
      idealLevel 𝔪) :
    DoubleCosetSpace K n U ≃ (finiteModulus K 𝔪 h𝔪).RayClassGroup :=
  (doubleCosetEquiv hn hU).trans
    ((QuotientGroup.quotientMulEquivOfEq (by rw [detClassSubgroup, hdet])).toEquiv.trans
      (finiteQuotientEquivRayClassGroup K 𝔪 h𝔪).toEquiv)
theorem det_mem_of_forall_mem {R : Type*} [CommRing R] (T : Subring R) {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ a b, M a b ∈ T) : M.det ∈ T := by
  have : M = T.subtype.mapMatrix (Matrix.of fun a b => (⟨M a b, hM a b⟩ : T)) := by
    ext a b
    rfl
  rw [this, ← RingHom.map_det]
  exact SetLike.coe_mem _
theorem map_det_integralFiniteGL (hn : 0 < n) :
    (integralFiniteGL K n).map
        (Matrix.GeneralLinearGroup.det : FiniteAdelicGL K n →* (FiniteAdeleRing (𝓞 K) K)ˣ) =
      finiteLevel 0 := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_integralFiniteGL_iff] at hg
    have h1 := det_mem_of_forall_mem (GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) hg.1
    have h2 := det_mem_of_forall_mem (GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) hg.2
    rw [← Matrix.GeneralLinearGroup.val_det_apply] at h1 h2
    rw [mem_finiteLevel]
    intro v
    rw [Pi.zero_apply, unitsLevel_zero, Submonoid.mem_units_iff]
    refine ⟨h1 v, ?_⟩
    have : ((finiteComponent v (Matrix.GeneralLinearGroup.det g))⁻¹ : (v.adicCompletion K)ˣ) =
        finiteComponent v (Matrix.GeneralLinearGroup.det g⁻¹) := by
      rw [map_inv, map_inv]
    rw [this]
    exact h2 v
  · intro a ha
    rw [mem_finiteLevel] at ha
    have hv : ∀ v, (a : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K ∧
        ((a⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v ∈
          v.adicCompletionIntegers K := by
      intro v
      have := ha v
      rw [Pi.zero_apply, unitsLevel_zero, Submonoid.mem_units_iff] at this
      refine ⟨this.1, ?_⟩
      have h := this.2
      rwa [← map_inv] at h
    refine ⟨diagonalGL (Pi.mulSingle (⟨0, hn⟩ : Fin n) a), ?_, det_diagonalGL_mulSingle hn a⟩
    rw [SetLike.mem_coe, mem_integralFiniteGL_iff, ← map_inv]
    have key : ∀ b : (FiniteAdeleRing (𝓞 K) K)ˣ,
        (∀ v, (b : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K) →
        ∀ i j, ((diagonalGL (Pi.mulSingle (⟨0, hn⟩ : Fin n) b) : FiniteAdelicGL K n) :
          Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) i j ∈
            GroundTheory.Global.integralFiniteAdeles (𝓞 K) K := by
      intro b hb i j
      rw [coe_diagonalGL, Matrix.diagonal_apply]
      split_ifs with hij
      · rw [Pi.mulSingle_apply]
        split_ifs
        · exact hb
        · exact one_mem _
      · exact zero_mem _
    refine ⟨key a fun v => (hv v).1, ?_⟩
    rw [← Pi.mulSingle_inv]
    exact key a⁻¹ fun v => (hv v).2
def doubleCosetEquivClassGroup (hn : 0 < n) :
    DoubleCosetSpace K n (integralFiniteGL K n) ≃ ClassGroup (𝓞 K) :=
  (doubleCosetEquiv hn (isOpen_integralFiniteGL K n)).trans
    ((QuotientGroup.quotientMulEquivOfEq (by rw [detClassSubgroup, map_det_integralFiniteGL hn])).toEquiv.trans
      (finiteQuotientEquivClassGroup K).toEquiv)
end AdelicGLn
end
end GroundTheory.Automorphic


