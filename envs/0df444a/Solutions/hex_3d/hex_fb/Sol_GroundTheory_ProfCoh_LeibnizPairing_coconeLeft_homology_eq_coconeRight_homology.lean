-- Prove2me | solution 1 for GroundTheory.ProfCoh.LeibnizPairing.coconeLeft_homology_eq_coconeRight_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:47.771138+00:00
-- url     : https://prove2.me/submissions/312846c2-2c72-4af5-94c9-130c73fe59cc

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
import Theorems.hex_f2.hex_de.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__sub_coconeRight__eq_d_f29439cf568b
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {LA LB LC : CochainComplex (ModuleCat.{u} k) ℕ} (μLL : LeibnizPairing LA LB LC)
variable {KA KB KC LA' LB' : CochainComplex (ModuleCat.{u} k) ℕ} {fA : KA ⟶ LA} {fB : KB ⟶ LB}
  (ρA : KA ⟶ LA') (ρB : KB ⟶ LB') (μL : LeibnizPairing LA LB' LC) (μR : LeibnizPairing LA' LB LC)
  (hLL : ∀ {r s n : ℕ} (h : r + s = n) (u : LA.X r) (y : KB.X s),
    μL.μ h u ((ρB.f s).hom y) = μLL.μ h u ((fB.f s).hom y))
  (hRR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (w : LB.X s),
    μR.μ h ((ρA.f r).hom x) w = μLL.μ h ((fA.f r).hom x) w)
variable {fC : KC ⟶ LC} (μK : LeibnizPairing KA KB KC)
  (hL : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (y : KB.X s),
    (fC.f n).hom (μK.μ h x y) = μL.μ h ((fA.f r).hom x) ((ρB.f s).hom y))
  (hR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (y : KB.X s),
    (fC.f n).hom (μK.μ h x y) = μR.μ h ((ρA.f r).hom x) ((fB.f s).hom y))
include hLL hRR
namespace GroundTheory.ProfCoh.LeibnizPairing
theorem _root_.solution {r s n : ℕ} (h : r + s = n)
    (x : (mappingCoconeNat fA).homology r) (y : (mappingCoconeNat fB).homology s) :
    (coconeLeft μL ρB μK hL).homology h x
        ((HomologicalComplex.homologyMap (mappingCoconeNat.fst fB) s).hom y) =
      (coconeRight μR ρA μK hR).homology h
        ((HomologicalComplex.homologyMap (mappingCoconeNat.fst fA) r).hom x) y := by
  obtain ⟨x, rfl⟩ := homologyπ_hom_surjective _ r x
  obtain ⟨y, rfl⟩ := homologyπ_hom_surjective _ s y
  rw [homologyMap_homologyπ_apply, homologyMap_homologyπ_apply, homology_homologyπ,
    homology_homologyπ]
  rw [← sub_eq_zero, ← map_sub]
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := ⟨by omega, by omega⟩
    have e : (coconeLeft μL ρB μK hL).cycles h x
        ((HomologicalComplex.cyclesMap (mappingCoconeNat.fst fB) 0).hom y) -
      (coconeRight μR ρA μK hR).cycles h
        ((HomologicalComplex.cyclesMap (mappingCoconeNat.fst fA) 0).hom x) y = 0 := by
      apply iCycles_hom_injective
      rw [map_sub, iCycles_cycles, iCycles_cycles, iCycles_cyclesMap_apply,
        iCycles_cyclesMap_apply, map_zero, sub_eq_zero]
      exact Prod.ext rfl rfl
    rw [e, map_zero]
  | succ m =>
    have hX := iCycles_d_apply (mappingCoconeNat fA) r (r + 1) x
    have hY := iCycles_d_apply (mappingCoconeNat fB) s (s + 1) y
    rw [mappingCoconeNat_d] at hX hY
    obtain ⟨W, hW⟩ := coconeLeftμ_sub_coconeRightμ_eq_d μLL ρA ρB μL μR hLL hRR μK h _ _ hX hY
    have e : (coconeLeft μL ρB μK hL).cycles h x
        ((HomologicalComplex.cyclesMap (mappingCoconeNat.fst fB) s).hom y) -
      (coconeRight μR ρA μK hR).cycles h
        ((HomologicalComplex.cyclesMap (mappingCoconeNat.fst fA) r).hom x) y =
        ((mappingCoconeNat fC).toCycles m (m + 1)).hom W := by
      apply iCycles_hom_injective
      rw [map_sub, iCycles_cycles, iCycles_cycles, iCycles_cyclesMap_apply,
        iCycles_cyclesMap_apply, iCycles_toCycles_hom_apply, mappingCoconeNat_d]
      exact hW
    rw [e, homologyπ_toCycles_hom_apply]
end GroundTheory.ProfCoh.LeibnizPairing
