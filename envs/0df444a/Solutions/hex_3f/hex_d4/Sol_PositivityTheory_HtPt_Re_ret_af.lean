-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.ret_af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:15.383456+00:00
-- url     : https://prove2.me/submissions/4a1f2358-d675-4ed6-acee-ce399a8d14ad

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Theorems.hex_2c.hex_5d.Thm_PositivityTheory_HtPt_Re_hasLen_equiv
import Theorems.hex_a8.hex_54.Thm_PositivityTheory_HtPt_Re_hasLen_prod
import Theorems.hex_8d.hex_17.Thm_PositivityTheory_HtPt_Re_split_equiv
import Theorems.hex_f2.hex_94.Thm_PositivityTheory_HtPt_Re_mem_pFun
import Theorems.hex_11.hex_2d.Thm_PositivityTheory_HtPt_Re_linFun_comp
import Theorems.hex_05.hex_88.Thm_PositivityTheory_HtPt_Re_afp_comp
import Theorems.hex_11.hex_7d.Thm_PositivityTheory_HtPt_Re_addFun_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
namespace PositivityTheory.HtPt.Re
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ AA : HopfOrder (C := C) R N, ∀ (N₁ : Type) [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁], ∀ (N₂ : Type) [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂], ∀ (ι₁ : N₁ →+ N) (π₁ : N →+ N₁) (ι₂ : N₂ →+ N) (π₂ : N →+ N₂), (∀ y, π₁ (ι₁ y) = y) → (∀ y, π₂ (ι₂ y) = y) → (∀ x, ι₁ (π₁ x) + ι₂ (π₂ x) = x) → (∀ y, π₁ (ι₂ y) = 0) → (∀ y, π₂ (ι₁ y) = 0) → (∀ g ∈ AA.carrier, (fun x => g (ι₁ (π₁ x))) ∈ AA.carrier) → (∀ g ∈ AA.carrier, (fun x => g (ι₂ (π₂ x))) ∈ AA.carrier) → ∀ a b, HasLen v R (AFQuot p (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N)))) a → HasLen v R (AFQuot p (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N)))) b → HasLen v R (AFQuot p AA.carrier) (a * b) := by
  intro p _ C _ _ _ v R _ _ hv hp N _ _ _ AA N₁ _ _ _ N₂ _ _ _ ι₁ π₁ ι₂ π₂ h11 h22 hsum h12 h21
    hs₁ hs₂ a b ha hb
  obtain ⟨e⟩ := split_equiv ι₁ π₁ ι₂ π₂ (linFun (C := C) R p N) (afFun p AA.carrier ⊔ pFun R p N)
    (linFun (C := C) R p N₁)
    (afFun p (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N))) ⊔ pFun R p N₁)
    (linFun (C := C) R p N₂)
    (afFun p (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N))) ⊔ pFun R p N₂) h11 h22
    (fun g hg => linFun_comp ι₁ hg) (fun g hg => linFun_comp ι₂ hg)
    (afp_comp ι₁ fun g hg => ⟨g, hg, rfl⟩) (afp_comp ι₂ fun g hg => ⟨g, hg, rfl⟩)
    (fun g hg => linFun_comp π₁ hg) (fun g hg => linFun_comp π₂ hg)
    (afp_comp π₁ (by rintro _ ⟨g, hg, rfl⟩; exact hs₁ g hg))
    (afp_comp π₂ (by rintro _ ⟨g, hg, rfl⟩; exact hs₂ g hg))
    (fun h hh => Submodule.mem_sup_right (mem_pFun.2 fun y => by
      simp only [h21]; exact addFun_zero hh.2))
    (fun h hh => Submodule.mem_sup_right (mem_pFun.2 fun y => by
      simp only [h12]; exact addFun_zero hh.2))
    (fun g hg => Submodule.mem_sup_right (mem_pFun.2 fun x => by
      have := hg.2 (ι₁ (π₁ x)) (ι₂ (π₂ x))
      rwa [hsum] at this))
  exact hasLen_equiv e (hasLen_prod hv ha hb)
end PositivityTheory.HtPt.Re
