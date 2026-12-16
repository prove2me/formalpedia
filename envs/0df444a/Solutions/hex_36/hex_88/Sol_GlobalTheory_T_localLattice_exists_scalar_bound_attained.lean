-- Prove2me | solution 1 for GlobalTheory.T.localLattice_exists_scalar_bound_attained
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:15:12.653995+00:00
-- url     : https://prove2.me/submissions/36190d4c-ed2d-4c96-b970-6f9a2cce8c41

import Mathlib
import Definitions.hex_00.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalLatticeExistsScalarBoundAttained
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalLatticeExistsScalarBoundAttainedStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
open IsLocalRing
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : Type) [Fintype n] (L : Submodule 𝒪[k] (n → k)), L.IsLattice k → Nonempty n → ∃ c : k, c ≠ 0 ∧ (∀ x ∈ L, ∀ j, c⁻¹ * x j ∈ 𝒪[k]) ∧ ∃ x ∈ L, ∃ j, x j = c := by
  intro k _ _ _ _ n _ L hL hn
  classical
  obtain ⟨s, hs⟩ := hL.fg
  let v := ValuativeRel.valuation k
  have hsne : ∃ g ∈ s, ∃ j, g j ≠ 0 := by
    by_contra hcon
    have hL0 : L = ⊥ := by
      rw [← hs, Submodule.span_eq_bot]; intro g hg; funext j
      by_contra hgj; exact hcon ⟨g, hg, j, hgj⟩
    have h2 := hL.span_eq_top
    rw [hL0] at h2
    obtain ⟨j1⟩ := hn
    have h3 : (Pi.single j1 (1:k) : n → k) ∈ (⊤ : Submodule k (n → k)) := Submodule.mem_top
    rw [← h2] at h3
    simp at h3
  obtain ⟨⟨g0, j0⟩, hmem, hmax⟩ := (s ×ˢ (Finset.univ : Finset n)).exists_max_image
    (fun p => v (p.1 p.2)) (by obtain ⟨g, hg, j, _⟩ := hsne; exact ⟨(g, j), by simp [hg]⟩)
  have hbound : ∀ x ∈ L, ∀ j, v (x j) ≤ v (g0 j0) := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => intro j; exact hmax (y, j) (by simpa using Finset.mem_coe.1 hy)
    | zero => intro j; simp
    | add a b _ _ ha hb =>
        intro j; simp only [Pi.add_apply]
        exact (Valuation.map_add v _ _).trans (max_le (ha j) (hb j))
    | smul r a _ ha =>
        intro j
        have hr : v (r : k) ≤ 1 := r.2
        simp only [Pi.smul_apply]
        rw [show r • a j = (r:k) * a j from rfl, map_mul]
        exact (mul_le_of_le_one_left' hr).trans (ha j)
  have hc0 : g0 j0 ≠ 0 := by
    obtain ⟨g, hg, j, hgj⟩ := hsne
    intro h0
    have h1 := hmax (g, j) (by simp [hg])
    simp only [h0, map_zero] at h1
    exact hgj ((Valuation.zero_iff v).1 (le_antisymm h1 zero_le))
  refine ⟨g0 j0, hc0, ?_, g0, hs ▸ Submodule.subset_span (by simpa using (Finset.mem_product.1 hmem).1), j0, rfl⟩
  intro x hx j
  have hvc : v (g0 j0) ≠ 0 := (Valuation.ne_zero_iff v).2 hc0
  change v ((g0 j0)⁻¹ * x j) ≤ 1
  rw [map_mul, map_inv₀]
  calc (v (g0 j0))⁻¹ * v (x j) ≤ (v (g0 j0))⁻¹ * v (g0 j0) := by gcongr; exact hbound x hx j
    _ = 1 := inv_mul_cancel₀ hvc
