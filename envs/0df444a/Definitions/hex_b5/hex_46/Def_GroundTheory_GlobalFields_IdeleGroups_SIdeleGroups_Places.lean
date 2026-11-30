-- Prove2me | Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
-- name    : GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:25.835045+00:00
-- url     : https://prove2.me/theorems/b546e4ff-e8cd-5b77-a406-05036689f5b5
-- title:
--   Places
-- statement:
--   Definitions and structural lemmas for Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Theorems.hex_93.hex_69.Thm_GroundTheory_Global_AdeleBaseChange_comapPrime_eq_inv_smul
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_48.hex_0f.Thm_GroundTheory_Global_AdeleBaseChange_smul_snd
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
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
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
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
namespace GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace AdeleBaseChange
end AdeleBaseChange
namespace IdeleGroup
section Finite
variable (v : HeightOneSpectrum (𝓞 K))
theorem finite_setOf_liesOver :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.LiesOver v.asIdeal}.Finite :=
  (Set.finite_range (Subtype.val : PlacesOver L v → HeightOneSpectrum (𝓞 L))).subset
    fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
open Classical in

def finiteAdeleAboveFun (a : (w : PlacesOver L v) → w.1.adicCompletion L)
    (w : HeightOneSpectrum (𝓞 L)) : w.adicCompletion L :=
  if h : w.asIdeal.LiesOver v.asIdeal then a ⟨w, h⟩ else 1
omit [NumberField K] in
theorem finiteAdeleAboveFun_apply (a : (w : PlacesOver L v) → w.1.adicCompletion L)
    (w : PlacesOver L v) : finiteAdeleAboveFun v a w.1 = a w := by
  rw [finiteAdeleAboveFun, dif_pos w.2]
omit [NumberField K] in
theorem finiteAdeleAboveFun_apply_of_not (a : (w : PlacesOver L v) → w.1.adicCompletion L)
    {w : HeightOneSpectrum (𝓞 L)} (h : ¬ w.asIdeal.LiesOver v.asIdeal) :
    finiteAdeleAboveFun v a w = 1 := by
  rw [finiteAdeleAboveFun, dif_neg h]
theorem finiteAdeleAboveFun_eventually (a : (w : PlacesOver L v) → w.1.adicCompletion L) :
    ∀ᶠ w in Filter.cofinite, finiteAdeleAboveFun v a w ∈ w.adicCompletionIntegers L := by
  refine Filter.eventually_cofinite.2 ((finite_setOf_liesOver (L := L) v).subset fun w hw ↦ ?_)
  by_contra h
  apply hw
  rw [finiteAdeleAboveFun_apply_of_not v a h]
  exact (w.adicCompletionIntegers L).one_mem
omit [NumberField K] in
theorem finiteAdeleAboveFun_one :
    finiteAdeleAboveFun v (1 : (w : PlacesOver L v) → w.1.adicCompletion L) = 1 := by
  funext w
  by_cases h : w.asIdeal.LiesOver v.asIdeal
  · exact finiteAdeleAboveFun_apply v 1 ⟨w, h⟩
  · exact finiteAdeleAboveFun_apply_of_not v 1 h
omit [NumberField K] in
theorem finiteAdeleAboveFun_mul (a b : (w : PlacesOver L v) → w.1.adicCompletion L) :
    finiteAdeleAboveFun v (a * b) = finiteAdeleAboveFun v a * finiteAdeleAboveFun v b := by
  funext w
  rw [Pi.mul_apply]
  by_cases h : w.asIdeal.LiesOver v.asIdeal
  · rw [finiteAdeleAboveFun_apply v _ ⟨w, h⟩, finiteAdeleAboveFun_apply v _ ⟨w, h⟩,
      finiteAdeleAboveFun_apply v _ ⟨w, h⟩, Pi.mul_apply]
  · rw [finiteAdeleAboveFun_apply_of_not v _ h, finiteAdeleAboveFun_apply_of_not v _ h,
      finiteAdeleAboveFun_apply_of_not v _ h, mul_one]
def finiteAdeleAbove : ((w : PlacesOver L v) → w.1.adicCompletion L) →* FiniteAdeleRing (𝓞 L) L where
  toFun a := (⟨finiteAdeleAboveFun v a, finiteAdeleAboveFun_eventually v a⟩ :
    Πʳ w : HeightOneSpectrum (𝓞 L), [w.adicCompletion L, w.adicCompletionIntegers L])
  map_one' := Subtype.ext (finiteAdeleAboveFun_one v)
  map_mul' a b := Subtype.ext (finiteAdeleAboveFun_mul v a b)
theorem finiteAdeleAbove_apply (a : (w : PlacesOver L v) → w.1.adicCompletion L)
    (w : PlacesOver L v) : finiteAdeleAbove v a w.1 = a w :=
  finiteAdeleAboveFun_apply v a w
def finiteEmbedAbove : ((w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) →* IdeleGroup L :=
  (Units.map (MonoidHom.prod 1 (finiteAdeleAbove v) :
      ((w : PlacesOver L v) → w.1.adicCompletion L) →*
        InfiniteAdeleRing L × FiniteAdeleRing (𝓞 L) L)).comp
    (MulEquiv.piUnits (M := fun w : PlacesOver L v ↦ w.1.adicCompletion L)).symm.toMonoidHom
theorem coe_finiteEmbedAbove_snd (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ)
    (w : PlacesOver L v) :
    ((finiteEmbedAbove v y : IdeleGroup L) : 𝔸[L]).2 w.1 = y w :=
  finiteAdeleAbove_apply v _ w
def finiteProjAbove : IdeleGroup L →* ((w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) :=
  MonoidHom.pi fun w ↦ finiteProj w.1
omit [NumberField K] in
@[simp]
theorem coe_finiteProjAbove_apply (x : IdeleGroup L) (w : PlacesOver L v) :
    ((finiteProjAbove v x w : (w.1.adicCompletion L)ˣ) : w.1.adicCompletion L) =
      (x : 𝔸[L]).2 w.1 :=
  rfl
theorem finiteProjAbove_finiteEmbedAbove (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) :
    finiteProjAbove v (finiteEmbedAbove v y) = y :=
  funext fun w ↦ Units.ext (coe_finiteEmbedAbove_snd v y w)
omit [NumberField K] [NumberField L] in
theorem comapPrime_liesOver (σ : L ≃ₐ[K] L) (w : PlacesOver L v) :
    (comapPrime (σ : L ≃+* L) w.1).asIdeal.LiesOver v.asIdeal := by
  rw [comapPrime_eq_inv_smul]
  exact (σ⁻¹ • w).2
omit [NumberField K] in

theorem finiteProjAbove_smul_congr (σ : L ≃ₐ[K] L) {x y : IdeleGroup L}
    (h : finiteProjAbove v x = finiteProjAbove v y) :
    finiteProjAbove v (σ • x) = finiteProjAbove v (σ • y) := by
  funext u
  refine Units.ext ?_
  rw [coe_finiteProjAbove_apply, coe_finiteProjAbove_apply, coe_smul_idele, coe_smul_idele,
    smul_snd, smul_snd]
  congr 1
  have := congrArg (fun f : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ ↦
    ((f ⟨comapPrime (σ : L ≃+* L) u.1, comapPrime_liesOver v σ u⟩ : _) :
      (comapPrime (σ : L ≃+* L) u.1).adicCompletion L)) h
  exact this
instance finiteUnitsAboveAction :
    MulDistribMulAction (L ≃ₐ[K] L) ((w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) where
  smul σ y := finiteProjAbove v (σ • finiteEmbedAbove v y)
  one_smul y := by
    change finiteProjAbove v ((1 : L ≃ₐ[K] L) • finiteEmbedAbove v y) = y
    rw [one_smul, finiteProjAbove_finiteEmbedAbove]
  mul_smul σ τ y := by
    change finiteProjAbove v ((σ * τ) • finiteEmbedAbove v y) =
      finiteProjAbove v (σ • finiteEmbedAbove v (finiteProjAbove v (τ • finiteEmbedAbove v y)))
    rw [mul_smul]
    exact finiteProjAbove_smul_congr v σ (finiteProjAbove_finiteEmbedAbove v _).symm
  smul_mul σ y z := by
    change finiteProjAbove v (σ • finiteEmbedAbove v (y * z)) =
      finiteProjAbove v (σ • finiteEmbedAbove v y) * finiteProjAbove v (σ • finiteEmbedAbove v z)
    rw [map_mul, smul_mul', map_mul]
  smul_one σ := by
    change finiteProjAbove v (σ • finiteEmbedAbove v 1) = 1
    rw [map_one, smul_one, map_one]
end Finite
end IdeleGroup
end
end GroundTheory.Global


