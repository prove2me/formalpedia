-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sum_card_filter_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:10:49.490402+00:00
-- url     : https://prove2.me/submissions/560bafb2-9be3-4274-9569-fc3116c85ee7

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
    ∑ b ∈ S, (S.filter fun a => b < a).card = S.card.choose 2 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T haT ih =>
    have ha : a ∉ T := fun h => lt_irrefl a (haT a h)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.choose_succ_succ', Nat.choose_one_right]
    have h1 : ((insert a T).filter fun x => a < x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hx)
      · exact lt_irrefl _
      · exact fun h => lt_asymm h (haT x hx)
    have h2 : ∀ b ∈ T, ((insert a T).filter fun x => b < x) =
        insert a (T.filter fun x => b < x) := by
      intro b hb
      rw [Finset.filter_insert, if_pos (haT b hb)]
    rw [h1, Finset.card_empty, zero_add, Finset.sum_congr rfl fun b hb => by
      rw [h2 b hb, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).1)],
      Finset.sum_add_distrib, ih, Finset.sum_const, smul_eq_mul, mul_one]
    ring
end GroundTheory.Automorphic.Spherical
