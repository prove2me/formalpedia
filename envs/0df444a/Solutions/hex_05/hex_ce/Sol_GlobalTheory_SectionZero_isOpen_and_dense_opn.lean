-- Prove2me | solution 1 for GlobalTheory.SectionZero.isOpen_and_dense_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:56:44.067334+00:00
-- url     : https://prove2.me/submissions/1256afda-8f6b-401b-9812-b1ce132ed0fd

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
import Theorems.hex_73.hex_ca.Thm_GlobalTheory_SectionZero_continuousAt_of_holoOn
import Theorems.hex_ba.hex_f2.Thm_GlobalTheory_SectionZero_ne_zero_iff
import Theorems.hex_2b.hex_d9.Thm_GlobalTheory_SectionZero_dense_coord_ne_zero
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.SectionZero
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.SectionZero
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y]
    (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (L : ReciprocityTheory.AnForm.M.LocPot Y) (s : Y → Y → ℂ)
    (m : ℕ) (W : Fin m → Set Y), GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.IsBoundary A L s W →
    IsOpen (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) ∧ Dense (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) := by
  intro D Y _ A L s m W hB
  have hs : IsSection A L s := hB.2.1
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro y₀ hy₀
    have hy₀' : s y₀ y₀ ≠ 0 := hy₀
    have hc := continuousAt_of_holoOn A (hs.1 y₀) (L.mem_U y₀)
    filter_upwards [(L.isOpen_U y₀).mem_nhds (L.mem_U y₀), hc.eventually_ne hy₀'] with y hyU hy
    exact (ne_zero_iff A hs hyU).mpr hy
  · rw [dense_iff_inter_open]
    rintro O hO ⟨y₁, hy₁⟩
    obtain ⟨ψ, -, hψ₁, hψU, σ, -, -, u, -, hu, hprod⟩ := hB.2.2.1 y₁
    have hOpen : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (O ∩ ψ.source)) :=
      ψ.isOpen_inter_preimage_symm (hO.inter ψ.open_source)
    have hmem : ψ y₁ ∈ ψ.target ∩ ψ.symm ⁻¹' (O ∩ ψ.source) :=
      ⟨ψ.map_source hψ₁, by simpa [ψ.left_inv hψ₁] using And.intro hy₁ hψ₁⟩
    obtain ⟨z, ⟨hzt, hzO, hzs⟩, hz⟩ := dense_coord_ne_zero.inter_open_nonempty _ hOpen ⟨_, hmem⟩
    refine ⟨ψ.symm z, hzO, ?_⟩
    show s (ψ.symm z) (ψ.symm z) ≠ 0
    rw [ne_zero_iff A hs (hψU hzs), hprod _ hzs]
    refine mul_ne_zero (hu _ hzs) (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
    rcases σ k with _ | i
    · exact one_ne_zero
    · simpa [ψ.right_inv hzt] using pow_ne_zero 1 (hz i)
end GlobalTheory.SectionZero
