-- Prove2me | Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:07:13.255534+00:00
-- url     : https://prove2.me/theorems/309c3abe-af76-5e07-bc21-048a72fde9da
-- title:
--   Tup Of One Mem Lab T
-- statement:
--   Definitions and structural lemmas for Tup Of One Mem Lab T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_0f.hex_e7.Thm_Formalism_CyclotomicNorms_Sqf_monic_monicOf
import Theorems.hex_f0.hex_1d.Thm_Formalism_CyclotomicNorms_Sqf_natDegree_monicOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_e8.hex_28.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_ESer_sum
import Theorems.hex_a6.hex_81.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_monicOf_inj
import Theorems.hex_e9.hex_4b.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_sum_tens
import Theorems.hex_16.hex_21.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_tens_coeff
import Theorems.hex_27.hex_6e.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_tens_mul
import Theorems.hex_e3.hex_06.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_tens_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
namespace GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
def tupOf (a : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))) : Tup2 D :=
  haveI : ∀ k, Fact (D.host.g k).Prime := fun k => ⟨D.host.g_prime k⟩
  fun k v => Formalism.CyclotomicNorms.monicOf (a ⟨k, v⟩)
def ES (S : Set (Tup2 D)) : MonoidAlgebra ℂ (G0g D.nd) :=
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  haveI : ∀ k, Fact (D.host.g k).Prime := fun k => ⟨D.host.g_prime k⟩
  MonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm fun g : G0g D.nd =>
    ∑ᶠ a : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))),
      (open Classical in if tupOf D a ∈ S then
        ∏ kv : (Σ k : Fin 2, D.nd.PlG k), (D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf (a kv))).coeff (g kv) else 0)
open Classical in

def labT : Finset (Tup2 D) :=
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  (Finset.univ.image (tupOf D)).filter fun t => ∀ k v, IsLabel D k (t k v)
def zTup (t : Tup2 D) : MonoidAlgebra ℂ (G0g D.nd) :=
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  tensAlg (ι := Σ k : Fin 2, D.nd.PlG k) (G := fun kv => GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
    fun kv => D.ntypes.eSer kv.1 (t kv.1 kv.2)
local instance factTypePrime (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroTypePrime (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
variable {D}
theorem tupOf_injective : Function.Injective (tupOf D) := fun a b h =>
  funext fun kv => PrimeDegreeVariant.Ten.monicOf_inj _ _ (congrFun (congrFun h kv.1) kv.2)
theorem mem_range_tupOf {t : Tup2 D} :
    t ∈ Set.range (tupOf D) ↔ ∀ k v, (t k v).Monic ∧ (t k v).natDegree = D.R.r := by
  constructor
  · rintro ⟨a, rfl⟩ k v
    exact ⟨Formalism.CyclotomicNorms.Sqf.monic_monicOf _, Formalism.CyclotomicNorms.Sqf.natDegree_monicOf _⟩
  · intro h
    exact ⟨fun kv i => (t kv.1 kv.2).coeff i, funext fun k => funext fun v =>
      Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ (h k v).1 (h k v).2⟩
theorem mem_labT {t : Tup2 D} : t ∈ labT D ↔ ∀ k v, IsLabel D k (t k v) := by
  classical
  unfold labT
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha⟩ := mem_range_tupOf.2 fun k v => ⟨(h k v).1, (h k v).2.1⟩
  exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
theorem zTup_coeff (t : Tup2 D) (g : G0g D.nd) :
    (zTup D t).coeff g = ∏ kv : (Σ k : Fin 2, D.nd.PlG k), (D.ntypes.eSer kv.1 (t kv.1 kv.2)).coeff (g kv) := rfl
theorem zTup_eq_zero {t : Tup2 D} (h : t ∉ labT D) : zTup D t = 0 := by
  rw [mem_labT] at h
  push Not at h
  obtain ⟨k, v, h⟩ := h
  ext g
  rw [zTup_coeff]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, v⟩ : Σ k : Fin 2, D.nd.PlG k)) ?_
  rw [D.ntypes.eSer_zero k (t k v) h]
  rfl
theorem zTup_mul_self (t : Tup2 D) : zTup D t * zTup D t = zTup D t :=
  (PrimeDegreeVariant.Ten.tens_mul _ _).trans (congrArg PrimeDegreeVariant.Ten.tens (funext fun _ => D.ntypes.eSer_idem _ _))
theorem zTup_mul_of_ne {t t' : Tup2 D} (h : t ≠ t') : zTup D t * zTup D t' = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hk
  refine (PrimeDegreeVariant.Ten.tens_mul _ _).trans ?_
  ext g
  rw [PrimeDegreeVariant.Ten.tens_coeff]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, v⟩ : Σ k : Fin 2, D.nd.PlG k)) ?_
  rw [D.ntypes.eSer_orth k _ _ hv]
  rfl
open Classical in

theorem ES_coeff (S : Set (Tup2 D)) (g : G0g D.nd) :
    (ES D S).coeff g = ∑ a : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))),
      if tupOf D a ∈ S then
        ∏ kv : (Σ k : Fin 2, D.nd.PlG k), (D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf (a kv))).coeff (g kv) else 0 :=
  finsum_eq_sum_of_fintype _
theorem ES_good : ES D {t | D.ntypes.goodTuple t} = D.ntypes.e0 := rfl
open Classical in

theorem ES_eq_sum_coef (S : Set (Tup2 D)) :
    ES D S = ∑ a : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))),
      if tupOf D a ∈ S then zTup D (tupOf D a) else 0 := by
  ext g
  rw [ES_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl
open Classical in

theorem ES_eq_sum (S : Set (Tup2 D)) : ES D S = ∑ t ∈ (labT D).filter (· ∈ S), zTup D t := by
  rw [ES_eq_sum_coef, ← Finset.sum_image (s := Finset.univ) (g := tupOf D)
    (f := fun t => if t ∈ S then zTup D t else 0) fun _ _ _ _ h => tupOf_injective h, Finset.sum_filter]
  symm
  refine Finset.sum_subset (by unfold labT; exact Finset.filter_subset _ _) fun t _ ht => ?_
  rw [zTup_eq_zero ht, ite_self]
theorem ES_eq_finsum (S : Set (Tup2 D)) : ES D S = ∑ᶠ t ∈ S, zTup D t := by
  classical
  rw [ES_eq_sum]
  symm
  refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun t => ?_)
  simp only [Set.mem_inter_iff, Finset.coe_filter, Set.mem_setOf_eq, Function.mem_support]
  exact ⟨fun h => ⟨⟨by_contra fun h' => h.2 (zTup_eq_zero h'), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
theorem ES_coe (S : Finset (Tup2 D)) : ES D (S : Set (Tup2 D)) = ∑ t ∈ S, zTup D t := by
  rw [ES_eq_finsum, finsum_mem_coe_finset]
theorem ES_singleton (t : Tup2 D) : ES D {t} = zTup D t := by
  rw [ES_eq_finsum, finsum_mem_singleton]
theorem ES_empty : ES D ∅ = 0 := by
  rw [ES_eq_finsum, finsum_mem_empty]
theorem ES_congr {S T : Set (Tup2 D)} (h : ∀ t ∈ labT D, t ∈ S ↔ t ∈ T) : ES D S = ES D T := by
  classical
  rw [ES_eq_sum, ES_eq_sum, Finset.filter_congr h]
theorem ES_univ : ES D Set.univ = 1 := by
  classical
  rw [ES_eq_sum_coef]
  simp only [Set.mem_univ, if_true]
  refine (PrimeDegreeVariant.Ten.sum_tens (PrimeDegreeVariant.Ten.ESer D)).trans ?_
  simp only [PrimeDegreeVariant.Ten.ESer_sum]
  exact PrimeDegreeVariant.Ten.tens_one
theorem sum_zTup : ∑ t ∈ labT D, zTup D t = 1 := by
  rw [← ES_coe, ← ES_univ]
  exact ES_congr fun _ ht => ⟨fun _ => trivial, fun _ => ht⟩
open Classical in

theorem ES_mul_zTup (S : Set (Tup2 D)) (t : Tup2 D) :
    ES D S * zTup D t = if t ∈ S then zTup D t else 0 := by
  rw [ES_eq_sum, Finset.sum_mul]
  by_cases hl : t ∈ labT D
  · split_ifs with h
    · rw [Finset.sum_eq_single_of_mem t (Finset.mem_filter.2 ⟨hl, h⟩) fun _ _ => zTup_mul_of_ne, zTup_mul_self]
    · exact Finset.sum_eq_zero fun s hs => zTup_mul_of_ne fun e => h (e ▸ (Finset.mem_filter.1 hs).2)
  · simp [zTup_eq_zero hl]
theorem ES_mul (S T : Set (Tup2 D)) : ES D S * ES D T = ES D (S ∩ T) := by
  classical
  rw [ES_eq_sum T, Finset.mul_sum, ES_eq_sum (S ∩ T), Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ES_mul_zTup]
  by_cases h : t ∈ S <;> by_cases h' : t ∈ T <;> simp [h, h']
theorem ES_mul_self (S : Set (Tup2 D)) : ES D S * ES D S = ES D S := by
  rw [ES_mul, Set.inter_self]
theorem ES_union_add_inter (S T : Set (Tup2 D)) : ES D (S ∪ T) + ES D (S ∩ T) = ES D S + ES D T := by
  classical
  simp only [ES_eq_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t ∈ S <;> by_cases h' : t ∈ T <;> simp [h, h']
theorem ES_union {S T : Set (Tup2 D)} (h : Disjoint S T) : ES D (S ∪ T) = ES D S + ES D T := by
  rw [← ES_union_add_inter, Set.disjoint_iff_inter_eq_empty.1 h, ES_empty, add_zero]
theorem ES_compl (S : Set (Tup2 D)) : ES D Sᶜ = 1 - ES D S := by
  rw [eq_sub_iff_add_eq', ← ES_union disjoint_compl_right, Set.union_compl_self, ES_univ]
theorem ES_bad : ES D {t | ¬ D.ntypes.goodTuple t} = 1 - D.ntypes.e0 :=
  ES_compl {t | D.ntypes.goodTuple t}
example : ∃ t ∈ labT D, ES D {t} ≠ 0 := by
  by_contra h
  push Not at h
  refine one_ne_zero (α := MonoidAlgebra ℂ (G0g D.nd)) ?_
  rw [← sum_zTup]
  exact Finset.sum_eq_zero fun t ht => by rw [← ES_singleton, h t ht]
example (hr : 0 < D.R.r) (k : Fin 2) (v : D.nd.PlG k) : ES D {t | t k v = X ^ D.R.r} = 0 := by
  rw [← ES_empty]
  refine ES_congr fun t ht => ⟨fun h => (mem_labT.1 ht k v).2.2 ?_, False.elim⟩
  rw [show t k v = X ^ D.R.r from h, coeff_X_pow, if_neg hr.ne]
example (S₁ : Set (Tup D 0)) (S₂ : Set (Tup D 1)) :
    ES D (cyl D 0 S₁) * ES D (cyl D 1 S₂) = ES D {t | t 0 ∈ S₁ ∧ t 1 ∈ S₂} := ES_mul _ _
example : D.ntypes.e0 * ES D {t | ¬ D.ntypes.goodTuple t} = 0 := by
  rw [ES_bad, mul_sub, mul_one, ← ES_good, ES_mul_self, sub_self]
end GlobalTheory.RowLev


