-- Prove2me | solution 1 for SphereOddDegree.kroneckerMap_naturality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:02:20.592075+00:00
-- url     : https://prove2.me/submissions/f4743da9-a493-487f-9c7c-023f76fcc503

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Theorems.hex_14.hex_ec.Thm_SphereOddDegree_cocycleClass_surjective
import Theorems.hex_b3.hex_ec.Thm_SphereOddDegree_cohPullback_cocycleClass
import Theorems.hex_2f.hex_8c.Thm_SphereOddDegree_kroneckerMap_cocycleClass


set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (f : X ⟶ Y) (n : ℕ) :
    cohPullback f n ≫ kroneckerMap X n = kroneckerMap Y n ≫ homologyDualMap f n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨φ, hφ, rfl⟩ := cocycleClass_surjective Y n a
  show (kroneckerMap X n).hom ((cohPullback f n).hom (cocycleClass Y n φ hφ))
    = (homologyDualMap f n).hom ((kroneckerMap Y n).hom (cocycleClass Y n φ hφ))
  rw [cohPullback_cocycleClass, kroneckerMap_cocycleClass, kroneckerMap_cocycleClass, homologyDualMap_hom_apply]
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((chainCxZMod2 X).homologyπ n)).1 inferInstance z
  have h_lhs := kroneckerFunctional_apply X n (cochainPullback f n φ) (cochainPullback_cocycle f n φ hφ) c
  have h_push : (homologyPushZMod2 f n).hom (((chainCxZMod2 X).homologyπ n).hom c)
      = ((chainCxZMod2 Y).homologyπ n).hom ((HomologicalComplex.cyclesMap (chainMapZMod2 f) n).hom c) := by
    have h_nat := HomologicalComplex.homologyπ_naturality (chainMapZMod2 f) n
    have := congrArg (fun (m : (chainCxZMod2 X).cycles n ⟶ homologyZMod2 Y n) => m.hom c) h_nat
    exact this
  have h_rhs := kroneckerFunctional_apply Y n φ hφ ((HomologicalComplex.cyclesMap (chainMapZMod2 f) n).hom c)
  rw [LinearMap.comp_apply, h_push, h_rhs, h_lhs]
  have h_cyc : ((chainCxZMod2 Y).iCycles n).hom ((HomologicalComplex.cyclesMap (chainMapZMod2 f) n).hom c)
      = ((chainMapZMod2 f).f n).hom (((chainCxZMod2 X).iCycles n).hom c) := by
    have h_i := HomologicalComplex.cyclesMap_i (chainMapZMod2 f) n
    have := congrArg (fun (m : (chainCxZMod2 X).cycles n ⟶ (chainCxZMod2 Y).X n) => m.hom c) h_i
    exact this
  rw [h_cyc]
  rfl
end SphereOddDegree
