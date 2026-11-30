-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.isIntegral_yElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:30:29.844795+00:00
-- url     : https://prove2.me/submissions/567dbd82-311a-4dac-b042-f5ca003996e0

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_9d.hex_20.Thm_GroundTheory_Automorphic_Spherical_esymm_yElt_mem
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
theorem _root_.solution (i : Fin n) : IsIntegral (satakeHom μ (F := F) (n := n)).range (yElt F i) := by
  classical
  set A := (satakeHom μ (F := F) (n := n)).range
  set s : Multiset (LaurentRing n) := Finset.univ.val.map (yElt F (n := n))
  set p : (LaurentRing n)[X] := (s.map fun t => X - C t).prod
  have hmonic : p.Monic := monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hlifts : p ∈ lifts (algebraMap A (LaurentRing n)) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    by_cases hk : k ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hk]
      have hmem : (-1 : LaurentRing n) ^ (Multiset.card s - k) * s.esymm (Multiset.card s - k) ∈ A :=
        Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
          (esymm_yElt_mem _)
      exact ⟨⟨_, hmem⟩, rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlifts hmonic
  refine ⟨q, hqm, ?_⟩
  rw [eval₂_eq_eval_map, hq, eval_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  exact ⟨yElt F i, Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩, by simp⟩
end GroundTheory.Automorphic.Spherical
