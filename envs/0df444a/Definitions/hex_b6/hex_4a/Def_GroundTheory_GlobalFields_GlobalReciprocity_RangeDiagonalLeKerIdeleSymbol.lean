-- Prove2me | Definitions.hex_b6.hex_4a.Def_GroundTheory_GlobalFields_GlobalReciprocity_RangeDiagonalLeKerIdeleSymbol
-- name    : GroundTheory_GlobalFields_GlobalReciprocity_RangeDiagonalLeKerIdeleSymbol
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:51.571645+00:00
-- url     : https://prove2.me/theorems/b64ad5d6-8ac9-52f9-8348-da850366c819
-- title:
--   Range Diagonal Le Ker Idele Symbol
-- statement:
--   Definitions and structural lemmas for Range Diagonal Le Ker Idele Symbol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RangeDiagonalLeKerIdeleSymbol.lean

import Mathlib
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Theorems.hex_d4.hex_ff.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_surjective
import Theorems.hex_b9.hex_a6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_ideleNorm
import Theorems.hex_fb.hex_a1.Thm_GroundTheory_Global_CyclotomicSymbol_range_diagonal_le_ker_ideleSymbol
import Theorems.hex_83.hex_f5.Thm_GroundTheory_Global_IdeleClassGroup_mk_diagonal
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_6c.hex_b3.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_apply
import Theorems.hex_68.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm_eq_one
import Theorems.hex_8c.hex_96.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_finiteEmbedding
import Theorems.hex_dc.hex_71.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_infiniteEmbedding
import Theorems.hex_e1.hex_09.Thm_GroundTheory_Global_IdeleClassLimit_normClass_ideleClassNorm
import Theorems.hex_99.hex_03.Thm_GroundTheory_Global_IdeleGroup_exists_mem_localEmbeddingSubgroup_inv_mul_mem
import Theorems.hex_0e.hex_b4.Thm_GroundTheory_Global_IdeleGroup_isOpen_units_adicCompletionIntegers
import Theorems.hex_5f.hex_3d.Thm_GroundTheory_Global_IdeleGroup_isTopologicalBasis
import Theorems.hex_7a.hex_25.Thm_GroundTheory_Global_IdeleNorm_eventually_map_integerUnitsOver_eq
import Theorems.hex_c7.hex_d7.Thm_GroundTheory_Global_IdeleNorm_isOpen_range_finiteLocalNorm
import Theorems.hex_a8.hex_5f.Thm_GroundTheory_Global_IdeleNorm_isOpen_range_infiniteLocalNorm
import Theorems.hex_6a.hex_62.Thm_GroundTheory_Global_IdeleNorm_mem_range_ideleNorm_of_forall
import Theorems.hex_04.hex_45.Thm_GroundTheory_Global_RestrictedProduct_isTopologicalBasis
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding


set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup Filter Topology
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleNorm
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
theorem range_ideleNorm_mem_nhds_one :
    ((ideleNorm K L).range : Set (IdeleGroup K)) ∈ 𝓝 1 := by
  classical
  let V : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ := fun v ↦
    ((finiteLocalNorm L v).range : Set (v.adicCompletion K)ˣ) ∩
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)
  have hV : ∀ᶠ v in cofinite, V v =
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) := by
    filter_upwards [eventually_map_integerUnitsOver_eq (K := K) L] with v hv
    refine Set.inter_eq_right.2 ?_
    intro u hu
    have hu' : u ∈ (integerUnitsOver L v).map (finiteLocalNorm L v) := by
      rw [hv]
      exact hu
    obtain ⟨y, -, rfl⟩ := hu'
    exact ⟨y, rfl⟩
  have hopen := (IdeleGroup.isTopologicalBasis K).isOpen
    ⟨fun w ↦ ((infiniteLocalNorm L w).range : Set (w.Completion)ˣ), V,
      fun w ↦ isOpen_range_infiniteLocalNorm w,
      fun v ↦ (isOpen_range_finiteLocalNorm v).inter (isOpen_units_adicCompletionIntegers K v),
      hV, rfl⟩
  refine mem_of_superset (hopen.mem_nhds ⟨fun w ↦ ?_, fun v ↦ ⟨?_, ?_⟩⟩) ?_
  · rw [map_one]
    exact one_mem _
  · rw [map_one]
    exact one_mem (finiteLocalNorm L v).range
  · rw [map_one]
    exact one_mem (Submonoid.ofClass (v.adicCompletionIntegers K)).units
  · rintro x ⟨hinf, hfin⟩
    exact mem_range_ideleNorm_of_forall x (fun v ↦ (hfin v).1) hinf
end IdeleNorm
theorem Abelianization.of_injective_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G] :
    Function.Injective (Abelianization.of : G →* Abelianization G) := by
  rw [← MonoidHom.ker_eq_bot_iff, Abelianization.ker_of, commutator_eq_bot]
namespace IdeleClassLimit
open FiniteSubfield
section Main
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem abstractSymbol_mk (x : IdeleGroup K.1) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 x) = Abelianization.of (ideleSymbol K.1 L.1 x) := by
  set f : IdeleGroup K.1 →* Abelianization (L.1 ≃ₐ[K.1] L.1) :=
    (abstractSymbol K L).comp (IdeleClassGroup.mk K.1) with hf
  set g : IdeleGroup K.1 →* Abelianization (L.1 ≃ₐ[K.1] L.1) :=
    Abelianization.of.comp (ideleSymbol K.1 L.1) with hg
  have hle : localEmbeddingSubgroup K.1 ≤ f.eqLocus g :=
    sup_le (iSup_le fun v ↦ by
        rintro _ ⟨a, rfl⟩
        change abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding v a)) =
          Abelianization.of (ideleSymbol K.1 L.1 (finiteEmbedding v a))
        rw [abstractSymbol_mk_finiteEmbedding, ideleSymbol_finiteEmbedding])
      (iSup_le fun w ↦ by
        rintro _ ⟨a, rfl⟩
        change abstractSymbol K L (IdeleClassGroup.mk K.1 (infiniteEmbedding w a)) =
          Abelianization.of (ideleSymbol K.1 L.1 (infiniteEmbedding w a))
        rw [abstractSymbol_mk_infiniteEmbedding, ideleSymbol_infiniteEmbedding])
  have hfN : ∀ y : IdeleGroup L.1, f (ideleNorm K.1 L.1 y) = 1 := fun y ↦
    abstractSymbol_ideleClassNorm_eq_one K L (IdeleClassGroup.mk L.1 y)
  have hgN : ∀ y : IdeleGroup L.1, g (ideleNorm K.1 L.1 y) = 1 := fun y ↦ by
    change Abelianization.of (ideleSymbol K.1 L.1 (ideleNorm K.1 L.1 y)) = 1
    rw [ideleSymbol_ideleNorm, map_one]
  obtain ⟨h, hh, ⟨y, hy⟩⟩ :=
    exists_mem_localEmbeddingSubgroup_inv_mul_mem (IdeleNorm.range_ideleNorm_mem_nhds_one L.1) x
  have hx : x = h * ideleNorm K.1 L.1 y := by rw [hy, mul_inv_cancel_left]
  change f x = g x
  rw [hx, map_mul, map_mul, hfN, hgN, (hle hh : f h = g h)]
theorem ideleSymbol_diagonal (a : K.1ˣ) : ideleSymbol K.1 L.1 (diagonal K.1 a) = 1 := by
  apply Abelianization.of_injective_of_isMulCommutative
  rw [← abstractSymbol_mk, IdeleClassGroup.mk_diagonal, map_one, map_one]
theorem range_diagonal_le_ker_ideleSymbol :
    (diagonal K.1).range ≤ (ideleSymbol K.1 L.1).ker := by
  rintro _ ⟨a, rfl⟩
  exact ideleSymbol_diagonal K L a
abbrev classSymbol : IdeleClassGroup K.1 →* (L.1 ≃ₐ[K.1] L.1) :=
  CyclotomicSymbol.ideleClassSymbol L.1 (range_diagonal_le_ker_ideleSymbol K L)
theorem abstractSymbol_eq_classSymbol :
    abstractSymbol K L = Abelianization.of.comp (classSymbol K L) := by
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K.1 c
  exact abstractSymbol_mk K L x
theorem classSymbol_surjective : Function.Surjective (classSymbol K L) :=
  CyclotomicSymbol.ideleClassSymbol_surjective _
theorem ker_abstractSymbol :
    (abstractSymbol K L).ker = (FiniteSubfield.ideleClassNorm hKL.out).range := by
  ext c
  rw [MonoidHom.mem_ker, abstractSymbol_apply]
  have hinj : Function.Injective (Abelianization.map (quotientGaloisEquiv K L).toMonoidHom) :=
    fun a b hab ↦ (quotientGaloisEquiv K L).abelianizationCongr.injective hab
  rw [← map_one (Abelianization.map (quotientGaloisEquiv K L).toMonoidHom), hinj.eq_iff,
    ← map_one (reciprocityEquiv K L).symm, (reciprocityEquiv K L).symm.injective.eq_iff]
  constructor
  · intro h
    change (QuotientGroup.mk (fixedEquiv K c) : GroundTheory.LocalField.Abstract.tateZero IdeleClassLimit
      (K.openSubgroup : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) L.openSubgroup) = 1 at h
    rw [QuotientGroup.eq_one_iff] at h
    obtain ⟨b, hb⟩ := h
    obtain ⟨d, rfl⟩ := (fixedEquiv L).surjective b
    refine ⟨d, (fixedEquiv K).injective ?_⟩
    rw [← norm_fixedEquiv hKL.out d]
    exact hb
  · rintro ⟨d, rfl⟩
    exact normClass_ideleClassNorm K L d
theorem ker_classSymbol :
    (classSymbol K L).ker = (FiniteSubfield.ideleClassNorm hKL.out).range := by
  ext c
  rw [← ker_abstractSymbol K L, MonoidHom.mem_ker, MonoidHom.mem_ker, abstractSymbol_eq_classSymbol K L,
    MonoidHom.comp_apply, ← map_one Abelianization.of,
    Abelianization.of_injective_of_isMulCommutative.eq_iff]
def classSymbolEquiv :
    IdeleClassGroup K.1 ⧸ (FiniteSubfield.ideleClassNorm hKL.out).range ≃* (L.1 ≃ₐ[K.1] L.1) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_classSymbol K L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (classSymbol_surjective K L))
end Main
end IdeleClassLimit
end
end GroundTheory.Global


