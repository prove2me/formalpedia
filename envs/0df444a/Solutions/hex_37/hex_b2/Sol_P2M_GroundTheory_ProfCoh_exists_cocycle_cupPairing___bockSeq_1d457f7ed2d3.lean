-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_exists_cocycle_cupPairing___bockSeq_1d457f7ed2d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:45:04.898954+00:00
-- url     : https://prove2.me/submissions/2d25dfb2-e571-4fd4-9639-62143732bc93

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Theorems.hex_a5.hex_d3.Thm_GroundTheory_ProfCoh_cochainOf_d_one_apply
import Theorems.hex_d3.hex_c4.Thm_GroundTheory_ProfCoh_intMulPairing_tmul
import Theorems.hex_6f.hex_af.Thm_GroundTheory_ProfCoh_zmodCocycleHom_mul
import Theorems.hex_4b.hex_79.Thm_GroundTheory_ProfCoh_isLocallyConstant_zmodCocycleHom
import Theorems.hex_96.hex_c8.Thm_GroundTheory_ProfCoh_natCast_mul_bockInt
import Theorems.hex_5d.hex_3c.Thm_GroundTheory_ProfCoh_cochainOf_cochainsMap_f
import Theorems.hex_f8.hex_93.Thm_GroundTheory_ProfCoh_exists_cocycle_H0Iso_inv
import Theorems.hex_56.hex_b2.Thm_GroundTheory_ProfCoh_exists_cocycle_map_f_eq_d
import Theorems.hex_e4.hex_0f.Thm_P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56
import Theorems.hex_a3.hex_97.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_cupCocycles_ffd21c55798a
import Theorems.hex_0b.hex_04.Thm_P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
variable {G n}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hn : n ≠ 0) (A : Rep.{0} (ULift.{0} ℤ) G)
    [IsDiscreteRep A] (z : cocycles (zmodRep.{0} G n) 1) (a : A.ρ.invariants) :
    ∃ w : cocycles A 2, cohomologyπ A 2 w =
        cupPairing (intMulPairing G A) (show 2 + 0 = 2 from rfl)
          ((δ (bockSeq_shortExact G n hn) 1 2 rfl).hom (cohomologyπ _ 1 z)) ((H0Iso A).inv.hom a) ∧
      ∀ g h : G, cochainOf A (cocycleι A 2 w) ![g, h] = bockInt (zmodCocycleHom z) g h • (a : A) := by
  have : NeZero n := ⟨hn⟩
  have hS := bockSeq_shortExact G n hn
  have hχ : ∀ g h : G, zmodCocycleHom z (g * h) = zmodCocycleHom z g + zmodCocycleHom z h :=
    zmodCocycleHom_mul z
  have hlc : IsLocallyConstant fun v : Fin 1 → G =>
      (ULift.up ((zmodCocycleHom z (v 0)).val : ℤ) : intRepTriv G) :=
    IsLocallyConstant.comp ((isLocallyConstant_zmodCocycleHom z).comp_continuous (continuous_apply 0))
      (fun c : ZMod n => (ULift.up (c.val : ℤ) : ULift.{0} ℤ))
  let x₂ : (cochainsComplex (bockSeq G n).X₂).X 1 :=
    mkCochain (bockSeq G n).X₂ (fun v : Fin 1 → G =>
      (ULift.up ((zmodCocycleHom z (v 0)).val : ℤ) : intRepTriv G)) hlc
  have hx₂ : (cochainsMap (bockSeq G n).g).f 1 x₂ = cocycleι (bockSeq G n).X₃ 1 z := by
    apply cochainOf_injective
    rw [cochainOf_cochainsMap_f]
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    change (zmodReduction G n).hom (ULift.up ((zmodCocycleHom z (v 0)).val : ℤ)) =
      cochainOf _ (cocycleι _ 1 z) v
    rw [zmodReduction_hom_apply]
    apply ULift.ext
    change (((zmodCocycleHom z (v 0)).val : ℤ) : ZMod n) = (cochainOf _ (cocycleι _ 1 z) v).down
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    conv_rhs => rw [hv]
    rfl
  obtain ⟨x₁, hx₁⟩ := exists_cocycle_map_f_eq_d hS 2 z x₂ hx₂
  have hδ := δ_cohomologyπ_of_lift hS rfl z x₂ hx₂ x₁ hx₁
  have hx₁v : ∀ g h : G, (cochainOf _ (cocycleι _ 2 x₁) ![g, h]).down =
      bockInt (zmodCocycleHom z) g h := by
    intro g h
    have e : cochainOf (bockSeq G n).X₂ ((cochainsMap (bockSeq G n).f).f 2 (cocycleι _ 2 x₁)) ![g, h] =
        cochainOf (bockSeq G n).X₂ (((cochainsComplex (bockSeq G n).X₂).d 1 2).hom x₂) ![g, h] :=
      congrArg (fun c => cochainOf (bockSeq G n).X₂ c ![g, h]) hx₁
    rw [cochainOf_cochainsMap_f, cochainOf_d_one_apply] at e
    have e2 := congrArg ULift.down e
    change n • (cochainOf _ (cocycleι _ 2 x₁) ![g, h]).down =
      ((zmodCocycleHom z h).val : ℤ) - ((zmodCocycleHom z (g * h)).val : ℤ) +
        ((zmodCocycleHom z g).val : ℤ) at e2
    have e3 := natCast_mul_bockInt (zmodCocycleHom z) hχ g h
    rw [nsmul_eq_mul] at e2
    apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn)
    rw [e2, e3]
    ring
  obtain ⟨z0, hz0, hz0c⟩ := exists_cocycle_H0Iso_inv A a
  refine ⟨HomologicalComplex.cyclesMap (cochainsMap (intMulPairing G A)) 2
    (cupCocycles (show 2 + 0 = 2 from rfl) x₁ z0), ?_, fun g h => ?_⟩
  · rw [← hz0, hδ, cupPairing_cohomologyπ]
  · rw [cochainOf_cocycleι_cyclesMap_cupCocycles, hz0c]
    have e1 : cochainOf _ (cocycleι _ 2 x₁) (fun i : Fin 2 => (![g, h] : Fin 2 → G) ⟨i, by omega⟩) =
        (ULift.up (bockInt (zmodCocycleHom z) g h) : intRepTriv G) := by
      rw [← hx₁v]
    have e2 : A.ρ (Fin.partialProd (![g, h] : Fin 2 → G) ⟨2, by omega⟩) (a : A) = a :=
      (Representation.mem_invariants _ _).1 a.2 _
    rw [e1, e2]
    exact intMulPairing_tmul G A _ a
end GroundTheory.ProfCoh
