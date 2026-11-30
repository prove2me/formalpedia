-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.card_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:10:48.145366+00:00
-- url     : https://prove2.me/submissions/55890cee-a0a1-42e1-bc35-cdb980177aa5

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (S : Finset (Fin n)) :
    Fintype.card (Pairs S) = ∑ b ∈ S, ((Finset.Ioi b).filter fun a => a ∉ S).card := by
  classical
  rw [show Fintype.card (Pairs S) = (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2).card from Fintype.card_subtype _]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ S)]
  have h0 : ∑ b ∈ Finset.univ.filter (fun b => b ∉ S),
      ∑ a, (if b ∈ S ∧ a ∉ S ∧ b < a then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a _ => by
      rw [if_neg fun h => (Finset.mem_filter.1 hb).2 h.1]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.card_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => b < a)]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬ b < a),
      (if b ∈ S ∧ a ∉ S ∧ b < a then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => by rw [if_neg fun h => (Finset.mem_filter.1 ha).2 h.2.2]
  rw [h1, add_zero]
  have : Finset.univ.filter (fun a => b < a) = Finset.Ioi b := by
    ext a
    simp
  rw [this]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hba : b < a := Finset.mem_Ioi.1 ha
  by_cases haS : a ∈ S
  · rw [if_neg fun h => h.2.1 haS, if_neg fun h => h haS]
  · rw [if_pos ⟨hb, haS, hba⟩, if_pos haS]
end GroundTheory.Automorphic.Spherical
