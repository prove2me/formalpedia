-- Prove2me | Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
-- name    : GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:26:34.831639+00:00
-- url     : https://prove2.me/theorems/bbd837db-67d7-5d56-b6d5-c08fd21679fb
-- title:
--   Cone Homotopy
-- statement:
--   Definitions and structural lemmas for Cone Homotopy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
namespace mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
noncomputable def homotopyShiftF (h : Homotopy (f ≫ β) (α ≫ f')) :
    ∀ n, K.X n ⟶ shiftNegOneX L' n
  | 0 => 0
  | n + 1 => h.hom (n + 1) n
noncomputable def mapOfHomotopyF (h : Homotopy (f ≫ β) (α ≫ f')) (n : ℕ) :
    (mappingCoconeNat f).X n ⟶ (mappingCoconeNat f').X n :=
  ModuleCat.ofHom (((α.f n).hom.comp (LinearMap.fst k _ _)).prod
    ((shiftNegOneMapF β n).hom.comp (LinearMap.snd k _ _) -
      (homotopyShiftF h n).hom.comp (LinearMap.fst k _ _)))
theorem mapOfHomotopyF_comm (h : Homotopy (f ≫ β) (α ≫ f')) (n : ℕ) :
    mapOfHomotopyF h n ≫ (mappingCoconeNat f').d n (n + 1) =
      (mappingCoconeNat f).d n (n + 1) ≫ mapOfHomotopyF h (n + 1) := by
  have hβ : ∀ y : shiftNegOneX L n, (shiftNegOneMapF β (n + 1)).hom ((shiftNegOneD L n).hom y) =
      (shiftNegOneD L' n).hom ((shiftNegOneMapF β n).hom y) := fun y =>
    (hom_apply_hom_apply_eq_of_comp_eq (shiftNegOneMapF_comm β n) y).symm

  have hcomm : ∀ x : K.X n, shiftNegOneSucc L' n ((β.f n).hom ((f.f n).hom x)) =
      shiftNegOneSucc L' n ((h.hom (n + 1) n).hom ((K.d n (n + 1)).hom x)) -
        (shiftNegOneD L' n).hom ((homotopyShiftF h n).hom x) +
          shiftNegOneSucc L' n ((f'.f n).hom ((α.f n).hom x)) := fun x => by
    have e := congrArg (fun φ => φ.hom x) (h.comm n)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_add, LinearMap.add_apply] at e
    rw [shiftNegOneSucc_apply, shiftNegOneSucc_apply, shiftNegOneSucc_apply]
    cases n with
    | zero =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex] at e
      change (β.f 0).hom ((f.f 0).hom x) = (h.hom 1 0).hom ((K.d 0 1).hom x) - 0 +
        (f'.f 0).hom ((α.f 0).hom x)
      rw [e]
      simp
    | succ n =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at e
      change (β.f (n + 1)).hom ((f.f (n + 1)).hom x) =
        (h.hom (n + 1 + 1) (n + 1)).hom ((K.d (n + 1) (n + 1 + 1)).hom x) -
          -(L'.d n (n + 1)).hom ((h.hom (n + 1) n).hom x) + (f'.f (n + 1)).hom ((α.f (n + 1)).hom x)
      rw [e]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      abel
  rw [mappingCoconeNat_d, mappingCoconeNat_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun (p : K.X n × shiftNegOneX L n) => Prod.ext ?_ ?_)
  · exact hom_apply_hom_apply_eq_of_comp_eq (α.comm n (n + 1)) p.1
  · change shiftNegOneSucc L' n ((f'.f n).hom ((α.f n).hom p.1)) +
        (shiftNegOneD L' n).hom ((shiftNegOneMapF β n).hom p.2 - (homotopyShiftF h n).hom p.1) =
      (shiftNegOneMapF β (n + 1)).hom (shiftNegOneSucc L n ((f.f n).hom p.1) +
        (shiftNegOneD L n).hom p.2) -
          shiftNegOneSucc L' n ((h.hom (n + 1) n).hom ((K.d n (n + 1)).hom p.1))
    rw [map_add, shiftNegOneMapF_succ_apply, hβ, map_sub, hcomm p.1]
    abel
noncomputable def mapOfHomotopy (h : Homotopy (f ≫ β) (α ≫ f')) :
    mappingCoconeNat f ⟶ mappingCoconeNat f' :=
  CochainComplex.ofHom (mapOfHomotopyF h) (mapOfHomotopyF_comm h)
section FiveLemma
open HomologicalComplex
end FiveLemma
end mappingCoconeNat
end GroundTheory.ProfCoh


