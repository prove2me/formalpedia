-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.ret_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:02.798517+00:00
-- url     : https://prove2.me/submissions/d118e756-70e7-4c7b-926c-cfd0712171f2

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
import Theorems.hex_16.hex_66.Thm_PositivityTheory_HtPt_Re_aug_comp
import Theorems.hex_91.hex_ce.Thm_PositivityTheory_HtPt_Re_sq_comp
import Theorems.hex_77.hex_29.Thm_PositivityTheory_HtPt_Re_aug_dec
import Theorems.hex_0b.hex_ed.Thm_ReciprocityTheory_PGsh_Up_mem_aug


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
theorem _root_.solution {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
    (hv : v.Integers R) {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {N₁ : Type} [AddCommGroup N₁] {N₂ : Type} [AddCommGroup N₂]
    (ι₁ : N₁ →+ N) (π₁ : N →+ N₁) (ι₂ : N₂ →+ N) (π₂ : N →+ N₂) (h11 : ∀ y, π₁ (ι₁ y) = y)
    (h22 : ∀ y, π₂ (ι₂ y) = y) (hsum : ∀ x, ι₁ (π₁ x) + ι₂ (π₂ x) = x) (h12 : ∀ y, π₁ (ι₂ y) = 0)
    (h21 : ∀ y, π₂ (ι₁ y) = 0) (hs₁ : ∀ g ∈ AA.carrier, (fun x => g (ι₁ (π₁ x))) ∈ AA.carrier)
    (hs₂ : ∀ g ∈ AA.carrier, (fun x => g (ι₂ (π₂ x))) ∈ AA.carrier) (a b : NNReal)
    (ha : HasLen v R (OmAA (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N)))) a)
    (hb : HasLen v R (OmAA (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N)))) b) :
    HasLen v R (OmAA AA.carrier) (a * b) := by
  have k₁ : ∀ h ∈ AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N)),
      (fun x => h (π₁ x)) ∈ AA.carrier := by rintro _ ⟨g, hg, rfl⟩; exact hs₁ g hg
  have k₂ : ∀ h ∈ AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N)),
      (fun x => h (π₂ x)) ∈ AA.carrier := by rintro _ ⟨g, hg, rfl⟩; exact hs₂ g hg
  obtain ⟨e⟩ := split_equiv ι₁ π₁ ι₂ π₂ (augIdeal AA.carrier) (sqIdeal (augIdeal AA.carrier))
    (augIdeal (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N))))
    (sqIdeal (augIdeal (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N)))))
    (augIdeal (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N))))
    (sqIdeal (augIdeal (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N))))) h11 h22
    (aug_comp ι₁ fun g hg => ⟨g, hg, rfl⟩) (aug_comp ι₂ fun g hg => ⟨g, hg, rfl⟩)
    (sq_comp ι₁ fun g hg => ⟨g, hg, rfl⟩) (sq_comp ι₂ fun g hg => ⟨g, hg, rfl⟩)
    (aug_comp π₁ k₁) (aug_comp π₂ k₂) (sq_comp π₁ k₁) (sq_comp π₂ k₂)
    (fun h hh => by
      simp only [h21, ((mem_aug _ _).1 hh).2]; exact Submodule.zero_mem _)
    (fun h hh => by
      simp only [h12, ((mem_aug _ _).1 hh).2]; exact Submodule.zero_mem _)
    (fun g hg => by
      have := aug_dec AA (ι₁.comp π₁) (ι₂.comp π₂) hs₁ hs₂ hg
      simpa only [AddMonoidHom.comp_apply, hsum] using this)
  exact hasLen_equiv e (hasLen_prod hv ha hb)
end PositivityTheory.HtPt.Re
