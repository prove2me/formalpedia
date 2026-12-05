-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_comp_finiteEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:11:01.18838+00:00
-- url     : https://prove2.me/submissions/7418cc4e-67a4-444b-b77a-8b4d7398f7f4

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Theorems.hex_08.hex_ac.Thm_GroundTheory_Global_Cyclotomic_exists_mem_stabilizer_toPadicInt_ne_zero
import Theorems.hex_89.hex_96.Thm_GroundTheory_Global_Cyclotomic_exists_pnat_forall_dvd
import Theorems.hex_10.hex_05.Thm_GroundTheory_Global_Cyclotomic_fixingSubgroup_zhatField
import Theorems.hex_ef.hex_f1.Thm_GroundTheory_Global_FiniteSubfield_exists_liesOver_prime
import Theorems.hex_65.hex_9d.Thm_GroundTheory_Global_FiniteSubfield_exists_mem_stabilizer_restrictHom_eq
import Theorems.hex_d9.hex_04.Thm_GroundTheory_Global_FiniteSubfield_exists_placeBelow_eq
import Theorems.hex_4a.hex_35.Thm_GroundTheory_Global_FiniteSubfield_restrictHom_mem_stabilizer
import Theorems.hex_1c.hex_dd.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm
import Theorems.hex_68.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm_eq_one
import Theorems.hex_6a.hex_78.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_of_le_sup_zhatField
import Theorems.hex_18.hex_ef.Thm_GroundTheory_Global_IdeleClassLimit_fixingSubgroup_layerField
import Theorems.hex_51.hex_c7.Thm_GroundTheory_Global_IdeleClassLimit_fixingSubgroup_powerField
import Theorems.hex_46.hex_6a.Thm_GroundTheory_Global_IdeleClassLimit_isMulCommutative_of_le_sup_zhatField
import Theorems.hex_e7.hex_05.Thm_GroundTheory_Global_IdeleClassLimit_le_layerField
import Theorems.hex_1f.hex_9f.Thm_GroundTheory_Global_IdeleClassLimit_le_powerField
import Theorems.hex_64.hex_c0.Thm_GroundTheory_Global_IdeleClassLimit_mem_powerGroup_self
import Theorems.hex_bc.hex_9f.Thm_GroundTheory_Global_IdeleClassLimit_normal_of_le_sup_zhatField
import Theorems.hex_93.hex_86.Thm_GroundTheory_Global_IdeleClassLimit_powerField_le_layerField
import Theorems.hex_32.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_restrictNormal_restrictScalars_restrictHom
import Theorems.hex_c3.hex_ce.Thm_GroundTheory_Global_exists_localSymbol_eq
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_a2.hex_b7.Thm_GroundTheory_Global_ker_localSymbol
import Theorems.hex_2d.hex_c3.Thm_GroundTheory_Global_localSymbol_mem_stabilizer
import Theorems.hex_e0.hex_80.Thm_GroundTheory_Global_mk_finiteEmbedding_normUnits
import Theorems.hex_ce.hex_11.Thm_GroundTheory_Global_restrictNormal_localSymbol_norm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false

section
namespace GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace FiniteSubfield
variable {F E : FiniteSubfield} [hFE : Fact (F ≤ E)]
  [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]
end FiniteSubfield
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace FiniteSubfield
variable {F E : FiniteSubfield} [hFE : Fact (F ≤ E)]
  [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]
end FiniteSubfield
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
end IdeleClassLimit
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
section Fields
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] (m : ℕ+) (s : Gal(ℚ̄/ℚ))
  (hs : s ∈ K.1.fixingSubgroup)
theorem layerField_le_sup_zhatField {g : ℕ}
    (hm : ∀ k : ℤ, proj m ((k : ℤ̂) * Multiplicative.toAdd (degree s)) = 0 → (g : ℤ) ∣ k)
    (hg : ∀ k : ℤ, (g : ℤ) ∣ k → s ^ k ∈ L.1.fixingSubgroup) :
    (layerField L m).1 ≤ (powerField K L m s hs).1 ⊔ zhatField := by
  have hle : (powerField K L m s hs).1.fixingSubgroup ⊓ degree.ker ≤
      (layerField L m).1.fixingSubgroup := by
    rintro τ ⟨hτS, hτ⟩
    rw [SetLike.mem_coe, fixingSubgroup_powerField] at hτS
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s ^ k * τ ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ)) := by
      obtain ⟨k, u, hu, hτu⟩ := hτS
      refine ⟨-k, ?_⟩
      rw [hτu, zpow_neg, inv_mul_cancel_left]
      exact hu
    rw [fixingSubgroup_layerField]
    have hd : degree (s ^ k * τ) = degree s ^ k := by
      rw [map_mul, MonoidHom.mem_ker.1 hτ, mul_one, map_zpow]
    have hk0 : proj m ((k : ℤ̂) * Multiplicative.toAdd (degree s)) = 0 := by
      have := mem_degreeLevel.1 hk.2
      rwa [hd, toAdd_zpow, zsmul_eq_mul] at this
    have hsk : s ^ k ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ)) := by
      refine ⟨hg k (hm k hk0), mem_degreeLevel.2 ?_⟩
      rwa [map_zpow, toAdd_zpow, zsmul_eq_mul]
    have := mul_mem (inv_mem hsk) hk
    rwa [inv_mul_cancel_left] at this
  rw [← fixingSubgroup_zhatField, ← IntermediateField.fixingSubgroup_sup] at hle
  rw [← InfiniteGalois.fixedField_fixingSubgroup ((powerField K L m s hs).1 ⊔ zhatField)]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff]
  intro τ hτ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hle hτ) x hx
end Fields
end IdeleClassLimit
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
section Main
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem exists_abstractSymbol_eq_localSymbol (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
    (s : Gal(ℚ̄/ℚ)) (hsK : s ∈ K.1.fixingSubgroup) (hsP : s ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P)
    (hh : ∀ q : Nat.Primes, toPadicInt q (Multiplicative.toAdd (degree s)) ≠ 0) :
    ∃ y : ((FiniteSubfield.placeBelow P hP K).adicCompletion K.1)ˣ,
      abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding _ y)) =
        Abelianization.of (restrictHom (E := L) (⟨s, hsK⟩ : K.1.fixingSubgroup)) ∧
      localSymbol L.1 _ y = restrictHom (E := L) (⟨s, hsK⟩ : K.1.fixingSubgroup) := by

  set g := Nat.card (L.1 ≃ₐ[K.1] L.1) with hgdef
  have hg0 : 0 < g := Nat.card_pos
  obtain ⟨m, hm⟩ := exists_pnat_forall_dvd _ hh hg0
  have hgs : ∀ k : ℤ, (g : ℤ) ∣ k → s ^ k ∈ L.1.fixingSubgroup := by
    rintro k ⟨j, rfl⟩
    have h1 : restrictHom (E := L) ((⟨s, hsK⟩ : K.1.fixingSubgroup) ^ ((g : ℤ) * j)) = 1 := by
      rw [map_zpow, zpow_mul, zpow_natCast, hgdef, pow_card_eq_one', one_zpow]
    rw [← MonoidHom.mem_ker, ker_restrictHom, Subgroup.mem_subgroupOf] at h1
    simpa using h1

  set M := layerField L m with hMdef
  set S := powerField K L m s hsK with hSdef
  have : Fact (L ≤ M) := ⟨le_layerField L m⟩
  have : Fact (S ≤ M) := ⟨powerField_le_layerField K L m s hsK⟩
  have hKS : Fact (K ≤ S) := ⟨le_powerField K L m s hsK⟩
  have : Fact (K ≤ M) := ⟨hKL.out.trans (le_layerField L m)⟩
  have hMsup : M.1 ≤ S.1 ⊔ zhatField := layerField_le_sup_zhatField K L m s hsK hm hgs
  have : (M.1.fixingSubgroup.subgroupOf S.1.fixingSubgroup).Normal :=
    normal_of_le_sup_zhatField S M (Fact.out) hMsup
  have : IsMulCommutative (M.1 ≃ₐ[S.1] M.1) := isMulCommutative_of_le_sup_zhatField S M hMsup
  have hsS : s ∈ S.1.fixingSubgroup := by
    rw [hSdef, fixingSubgroup_powerField]
    exact mem_powerGroup_self K L m s hsK

  have hsbar : restrictHom (E := M) (⟨s, hsS⟩ : S.1.fixingSubgroup) ∈
      MulAction.stabilizer (M.1 ≃ₐ[S.1] M.1) (FiniteSubfield.placeBelow P hP M).asIdeal :=
    restrictHom_mem_stabilizer hP _ hsP
  let wM : PlacesOver M.1 (FiniteSubfield.placeBelow P hP S) :=
    ⟨FiniteSubfield.placeBelow P hP M, inferInstance⟩
  obtain ⟨y, hy⟩ := exists_localSymbol_eq (FiniteSubfield.placeBelow P hP S) wM hsbar

  have ha : abstractSymbol S M
      (IdeleClassGroup.mk S.1 (finiteEmbedding (FiniteSubfield.placeBelow P hP S) y)) =
        Abelianization.of (restrictHom (E := M) (⟨s, hsS⟩ : S.1.fixingSubgroup)) := by
    rw [abstractSymbol_mk_of_le_sup_zhatField S M hMsup, ideleSymbol_finiteEmbedding, hy]

  have hb := abstractSymbol_ideleClassNorm (K := K) (L := L) (K' := S) (L' := M) hKS.out
    (le_layerField L m) _ _ ha

  have hc := mk_finiteEmbedding_normUnits (K := K.1) (L := S.1) (FiniteSubfield.placeBelow P hP K)
    ⟨FiniteSubfield.placeBelow P hP S, inferInstance⟩ y

  have hd := restrictNormal_localSymbol_norm (K := K.1) (K' := S.1) (L := L.1) (L' := M.1)
    (FiniteSubfield.placeBelow P hP K) (FiniteSubfield.placeBelow P hP S) y
  rw [hy, restrictNormal_restrictScalars_restrictHom] at hd
  refine ⟨_, ?_, hd.symm⟩
  rw [hc]
  exact hb
end Main
end IdeleClassLimit
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
section Main
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem abstractSymbol_mk_finiteEmbedding (v : HeightOneSpectrum (𝓞 K.1))
    (x : (v.adicCompletion K.1)ˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding v x)) =
      Abelianization.of (localSymbol L.1 v x) := by
  obtain ⟨P, hPp, hP, rfl⟩ := exists_placeBelow_eq K v
  set σ := localSymbol L.1 (FiniteSubfield.placeBelow P hP K) x with hσdef

  let wL : PlacesOver L.1 (FiniteSubfield.placeBelow P hP K) :=
    ⟨FiniteSubfield.placeBelow P hP L, inferInstance⟩
  have hσw : σ ∈ MulAction.stabilizer (L.1 ≃ₐ[K.1] L.1) (FiniteSubfield.placeBelow P hP L).asIdeal :=
    localSymbol_mem_stabilizer L.1 _ wL x

  obtain ⟨τ, hτ⟩ := restrictHom_surjective (F := K) (E := L) σ
  obtain ⟨σ₀, hσ₀P, hσ₀⟩ := exists_mem_stabilizer_restrictHom_eq hP τ (by rw [hτ]; exact hσw)
  obtain ⟨p, hp, hpP⟩ := exists_liesOver_prime P hP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, hhP, hhL, hh⟩ := exists_mem_stabilizer_toPadicInt_ne_zero P p L (σ₀ : Gal(ℚ̄/ℚ))
  have hhK : h ∈ K.1.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (show K.1 ≤ L.1 from hKL.out) hhL
  have hsK : (σ₀ : Gal(ℚ̄/ℚ)) * h ∈ K.1.fixingSubgroup := mul_mem σ₀.2 hhK
  have hsσ : restrictHom (E := L) (⟨(σ₀ : Gal(ℚ̄/ℚ)) * h, hsK⟩ : K.1.fixingSubgroup) = σ := by
    have h1 : restrictHom (E := L) (⟨h, hhK⟩ : K.1.fixingSubgroup) = 1 := by
      rw [← MonoidHom.mem_ker, ker_restrictHom]
      exact Subgroup.mem_subgroupOf.2 hhL
    rw [show (⟨(σ₀ : Gal(ℚ̄/ℚ)) * h, hsK⟩ : K.1.fixingSubgroup) = σ₀ * ⟨h, hhK⟩ from rfl, map_mul,
      h1, mul_one, hσ₀, hτ]
  obtain ⟨y, hy1, hy2⟩ := exists_abstractSymbol_eq_localSymbol K L P hP _ hsK (mul_mem hσ₀P hhP) hh
  rw [hsσ] at hy1 hy2

  have he : x * y⁻¹ ∈ (localSymbol L.1 (FiniteSubfield.placeBelow P hP K)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy2, hσdef, mul_inv_cancel]
  rw [ker_localSymbol L.1 _ wL] at he
  obtain ⟨z, hz⟩ := he
  have hx : x = y * LocalField.normUnits ((FiniteSubfield.placeBelow P hP K).adicCompletion K.1)
      (wL.1.adicCompletion L.1) z := by
    rw [hz, mul_left_comm, mul_inv_cancel, mul_one]
  have h2 : abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding
      (FiniteSubfield.placeBelow P hP K) (LocalField.normUnits
        ((FiniteSubfield.placeBelow P hP K).adicCompletion K.1) (wL.1.adicCompletion L.1) z))) = 1 := by
    rw [mk_finiteEmbedding_normUnits (K := K.1) (L := L.1) (FiniteSubfield.placeBelow P hP K) wL z]
    exact abstractSymbol_ideleClassNorm_eq_one K L _
  rw [hx, map_mul, map_mul, map_mul, hy1, h2, mul_one]
end Main
end IdeleClassLimit
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem solution (v : HeightOneSpectrum (𝓞 K.1)) :
    ((abstractSymbol K L).comp (IdeleClassGroup.mk K.1)).comp (finiteEmbedding v) =
      Abelianization.of.comp (localSymbol L.1 v) := by
  exact MonoidHom.ext fun x ↦ abstractSymbol_mk_finiteEmbedding K L v x
