-- Prove2me | Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
-- name    : GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T17:49:19.413275+00:00
-- url     : https://prove2.me/theorems/e42750f1-07a1-5eb3-9ce7-d24599f07e2a
-- title:
--   Characters
-- statement:
--   Definitions and structural lemmas for Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_19.hex_a0.Thm_GroundTheory_Global_IdeleGroup_toFractionalIdeal_mem_idealsPrimeTo
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


set_option autoImplicit false
noncomputable section
namespace GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  ComplexConjugate WithZero
open GroundTheory.Global
open scoped nonZeroDivisors
section Objects
variable (E : Type*) [Field E] [NumberField E]
def IsOneModTimes (𝔪 : Ideal (𝓞 E)) (α : E) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 →
    v.valuation E (α - 1) ≤ exp (-(multiplicity v.asIdeal 𝔪 : ℤ))
variable (LL : Type*) [Field LL] (ι : LL →+* ℂ)
structure AlgHeckeCharacter where

  modulus : Ideal (𝓞 E)
  modulus_ne_bot : modulus ≠ ⊥

  toHom : idealsPrimeTo modulus →* LLˣ

  infType : (E →+* ℂ) → ℤ

  map_principal : ∀ (α : Eˣ) (I : idealsPrimeTo modulus),
    ((I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (α : E) →
    IsOneModTimes E modulus (α : E) →
    ι (toHom I : LL) = ∏ σ : E →+* ℂ, σ (α : E) ^ (-infType σ)
namespace AlgHeckeCharacter
variable {E LL ι} (ch : AlgHeckeCharacter E LL ι)
def HasWeight (w : ℤ) : Prop :=
  ∀ σ : E →+* ℂ, ch.infType σ + ch.infType (ComplexEmbedding.conjugate σ) = -w
def IsDefinedModulo (𝔣 : Ideal (𝓞 E)) : Prop :=
  𝔣 ∣ ch.modulus ∧ ∀ (α : Eˣ) (I : idealsPrimeTo ch.modulus),
    ((I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (α : E) →
    IsOneModTimes E 𝔣 (α : E) →
    ι (ch.toHom I : LL) = ∏ σ : E →+* ℂ, σ (α : E) ^ (-ch.infType σ)
def conductor : Ideal (𝓞 E) :=
  sSup {𝔣 | ch.IsDefinedModulo 𝔣}
def IsAttached (w : ℤ) (χ : HeckeCharacter E) : Prop :=
  (∀ (x : IdeleGroup E) (hx : x ∈ IdeleGroup.primeToLevel ch.modulus),
    ((χ.toIdele x : Circle) : ℂ) =
      ι (ch.toHom ⟨IdeleGroup.toFractionalIdeal x,
          IdeleGroup.toFractionalIdeal_mem_idealsPrimeTo hx⟩ : LL) *
        (((FractionalIdeal.absNorm ((IdeleGroup.toFractionalIdeal x :
          (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) : ℚ) : ℝ) ^
            (-(w : ℝ) / 2) : ℝ)) ∧
  ∀ σ : E →+* ℂ, HasAngularType χ σ (ch.infType σ - ch.infType (ComplexEmbedding.conjugate σ))
end AlgHeckeCharacter
end Objects
section Norm
variable {E : Type*} [Field E] [NumberField E]
theorem prod_embeddings_eq_norm (x : E) :
    ∏ σ : E →+* ℂ, σ x = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [eq_ratCast] at h
  rw [h]
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ) (fun σ ↦ σ x) (fun σ ↦ σ x)
    fun _ ↦ rfl)
omit [NumberField E] in

theorem conjugate_conjugate_embedding (φ : E →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ :=
  RingHom.ext fun x ↦ by simp
theorem algebraNorm_pos [IsTotallyComplex E] {x : E} (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x := by
  classical
  have hfib : ∀ w : InfinitePlace E,
      ∏ σ ∈ Finset.univ.filter (fun σ : E →+* ℂ ↦ InfinitePlace.mk σ = w), σ x =
        ((Complex.normSq (w.embedding x) : ℝ) : ℂ) := by
    intro w
    have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun h ↦
      IsTotallyComplex.complexEmbedding_not_isReal w.embedding h.symm
    have hset : Finset.univ.filter (fun σ : E →+* ℂ ↦ InfinitePlace.mk σ = w) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      conv_lhs => rw [← mk_embedding w]
      rw [mk_eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · right
          rw [← h, conjugate_conjugate_embedding]
      · rintro (h | h)
        · exact Or.inl h
        · right
          rw [h, conjugate_conjugate_embedding]
    rw [hset, Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]
  have key : ∏ σ : E →+* ℂ, σ x =
      ((∏ w : InfinitePlace E, Complex.normSq (w.embedding x) : ℝ) : ℂ) := by
    rw [← Finset.prod_fiberwise Finset.univ (fun σ : E →+* ℂ ↦ InfinitePlace.mk σ) (fun σ ↦ σ x),
      Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun w _ ↦ hfib w
  rw [prod_embeddings_eq_norm, ← Complex.ofReal_ratCast] at key
  have hre : ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ w : InfinitePlace E, Complex.normSq (w.embedding x) :=
    Complex.ofReal_injective key
  have hpos : 0 < ∏ w : InfinitePlace E, Complex.normSq (w.embedding x) :=
    Finset.prod_pos fun w _ ↦ Complex.normSq_pos.2 ((map_ne_zero w.embedding).2 hx)
  rw [← hre] at hpos
  exact_mod_cast hpos
end Norm
section NormCharacter
variable (E : Type*) [Field E] [NumberField E] [IsTotallyComplex E]
variable (LL : Type*) [Field LL] [CharZero LL] (ι : LL →+* ℂ)
def absNormUnits : (FractionalIdeal (𝓞 E)⁰ E)ˣ →* ℚˣ :=
  Units.map (FractionalIdeal.absNorm : FractionalIdeal (𝓞 E)⁰ E →*₀ ℚ).toMonoidHom
omit [IsTotallyComplex E] in
theorem absNormUnits_apply (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    ((absNormUnits E I : ℚˣ) : ℚ) = FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 E)⁰ E) :=
  rfl
def normCharacter : AlgHeckeCharacter E LL ι where
  modulus := ⊤
  modulus_ne_bot := top_ne_bot
  toHom := (Units.map (algebraMap ℚ LL).toMonoidHom).comp
    ((absNormUnits E).comp (idealsPrimeTo (⊤ : Ideal (𝓞 E))).subtype)
  infType := fun _ ↦ -1
  map_principal := by
    intro α I hI _
    simp only [neg_neg, zpow_one]
    rw [prod_embeddings_eq_norm]
    change ι (algebraMap ℚ LL ((absNormUnits E (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : ℚˣ) : ℚ)) = _
    rw [absNormUnits_apply, hI, FractionalIdeal.absNorm_span_singleton, eq_ratCast, map_ratCast,
      abs_of_pos (algebraNorm_pos α.ne_zero)]
variable {E LL ι}
end NormCharacter
end GroundTheory.Heights₂.Theta


