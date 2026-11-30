-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.measure_box_eq_relIndex_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:13.817645+00:00
-- url     : https://prove2.me/submissions/18936e70-346a-4497-ab15-ac122a453ccc

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_b4.hex_45.Thm_GroundTheory_Automorphic_Parabolic_patCoord_patUnip
import Theorems.hex_83.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_patUnip_mem
import Theorems.hex_e7.hex_88.Thm_GroundTheory_Automorphic_Parabolic_patCoord_injOn
import Theorems.hex_19.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_mem_integralGL_iff_patCoord
import Theorems.hex_36.hex_22.Thm_GroundTheory_Automorphic_Parabolic_patCoord_mul
import Theorems.hex_fa.hex_08.Thm_GroundTheory_Automorphic_Parabolic_distribHaarChar_patLeftEquiv
import Theorems.hex_a1.hex_ff.Thm_GroundTheory_Automorphic_Parabolic_continuous_patCoord
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_54.hex_e2.Thm_GroundTheory_Automorphic_Measures_mem_box
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU
variable (hTt : ∀ i j k, T i j → T j k → T i k)
include hTt
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [MeasurableSpace F] [BorelSpace F]
    (μ : Measure (PatIdx T → F)) [μ.IsAddHaarMeasure] [μ.Regular] {L : Subgroup (GL (Fin n) F)}
    (hL : L ≤ U ⊓ integralGL F n) (hLc : IsCompact (L : Set (GL (Fin n) F)))
    (hfin : L.relIndex (U ⊓ integralGL F n) ≠ 0) :
    μ (Measures.box F (PatIdx T)) = (L.relIndex (U ⊓ integralGL F n) : ℝ≥0∞) *
      μ (patCoord T '' (L : Set (GL (Fin n) F))) := by
  classical
  set U₀ := U ⊓ integralGL F n
  set S : Subgroup U₀ := L.subgroupOf U₀
  have hSi : S.index = L.relIndex U₀ := rfl
  have : S.FiniteIndex := ⟨by rw [hSi]; exact hfin⟩
  let _ := Fintype.ofFinite (U₀ ⧸ S)
  set piece : U₀ ⧸ S → Set (PatIdx T → F) := fun q =>
    patCoord T '' ((fun l => ((Quotient.out q : U₀) : GL (Fin n) F) * l) '' (L : Set (GL (Fin n) F)))
  have hbox : Measures.box F (PatIdx T) = ⋃ q, piece q := by
    ext X
    simp only [mem_iUnion]
    constructor
    · intro hX
      have hgU : patUnip F hT X ∈ U := patUnip_mem hT hU X
      have hcoord : patCoord T (patUnip F hT X) = X := patCoord_patUnip hT X
      have hg0 : patUnip F hT X ∈ U₀ := Subgroup.mem_inf.2 ⟨hgU,
        (mem_integralGL_iff_patCoord hT hU hgU).2 (by rw [hcoord]; exact Measures.mem_box.1 hX)⟩
      obtain ⟨q, hq⟩ : ∃ q : U₀ ⧸ S, q = QuotientGroup.mk ⟨_, hg0⟩ := ⟨_, rfl⟩
      have hq' : (Quotient.out q : U₀)⁻¹ * ⟨_, hg0⟩ ∈ S :=
        QuotientGroup.eq.1 ((QuotientGroup.out_eq' q).trans hq)
      refine ⟨q, patUnip F hT X, ⟨_, Subgroup.mem_subgroupOf.1 hq', ?_⟩, hcoord⟩
      show ((Quotient.out q : U₀) : GL (Fin n) F) *
        (((Quotient.out q : U₀)⁻¹ * ⟨_, hg0⟩ : U₀) : GL (Fin n) F) = patUnip F hT X
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    · rintro ⟨q, _, ⟨l, hl, rfl⟩, rfl⟩
      have hmem : ((Quotient.out q : U₀) : GL (Fin n) F) * l ∈ U₀ :=
        U₀.mul_mem (Quotient.out q).2 (hL hl)
      exact Measures.mem_box.2 ((mem_integralGL_iff_patCoord hT hU hmem.1).1 hmem.2)
  have hpiece : ∀ q, μ (piece q) = μ (patCoord T '' (L : Set (GL (Fin n) F))) := by
    intro q
    set k : GL (Fin n) F := ((Quotient.out q : U₀) : GL (Fin n) F)
    have hk : k ∈ U₀ := (Quotient.out q).2
    have hk1 : k ∈ U := (Subgroup.mem_inf.1 hk).1
    have heq : piece q = (fun X => patCoord T k + X) ''
        (patLeftEquiv T hT hU hTt hk1 '' (patCoord T '' (L : Set (GL (Fin n) F)))) := by
      ext X
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨_, ⟨patCoord T l, ⟨l, hl, rfl⟩, rfl⟩,
          (patCoord_mul hT hU hTt ((hL hl).1)).symm⟩
      · rintro ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
        exact ⟨k * l, ⟨l, hl, rfl⟩, patCoord_mul hT hU hTt ((hL hl).1)⟩
    rw [heq, Set.image_add_left, measure_preimage_add]
    have hsm : (⇑(patLeftEquiv T hT hU hTt hk1) '' (patCoord T '' (L : Set (GL (Fin n) F)))) =
        patLeftEquiv T hT hU hTt hk1 • (patCoord T '' (L : Set (GL (Fin n) F))) := rfl
    rw [hsm, ← distribHaarChar_mul μ (patLeftEquiv T hT hU hTt hk1),
      distribHaarChar_patLeftEquiv hT hU hTt hk, ENNReal.coe_one, one_mul]
  have hmeas : ∀ q, MeasurableSet (piece q) := fun q =>
    (((hLc.image (continuous_const_mul _)).image (continuous_patCoord (T := T)))).isClosed.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro q q' hqq'
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ ⟨_, ⟨l', hl', rfl⟩, he⟩
    apply hqq'
    have h1 := patCoord_injOn hT hU (U₀.mul_mem (Quotient.out q').2 (hL hl')).1
      (U₀.mul_mem (Quotient.out q).2 (hL hl)).1 he
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    apply Subgroup.mem_subgroupOf.2
    have : (((Quotient.out q : U₀)⁻¹ * Quotient.out q' : U₀) : GL (Fin n) F) = l * l'⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, mul_assoc, h1,
        inv_mul_cancel_left]
    rw [this]
    exact L.mul_mem hl (L.inv_mem hl')
  rw [hbox, measure_iUnion hdisj hmeas, tsum_fintype]
  simp only [hpiece, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hSi, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
end GroundTheory.Automorphic.Parabolic
