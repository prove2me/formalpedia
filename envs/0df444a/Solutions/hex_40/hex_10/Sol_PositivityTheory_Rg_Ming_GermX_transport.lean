-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:40.193525+00:00
-- url     : https://prove2.me/submissions/1563f9b0-97b4-48e2-9c4d-cdab52638dc8

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution {r t : ℕ} {c : kˣ} (hc : valuation k (c : k) < 1) {x : Matrix (Fin (r + t)) (Fin r) k}
    (hx : x ∈ ballM c (GlobalTheory.GodementJacquet.eMat k r t)) :
    ∃ h : GL (Fin (r + t)) k, h ∈ KO k (Fin (r + t)) ∧ h.val ∈ ballM c (1 : Matrix (Fin (r + t)) (Fin (r + t)) k) ∧
      h.val * GlobalTheory.GodementJacquet.eMat k r t = x := by
  set e := GlobalTheory.GodementJacquet.eMat k r t with he_def
  set D : Matrix (Fin (r + t)) (Fin (r + t)) k := (x - e) * e.transpose with hD
  have he01 : ∀ i j, valuation k (e i j) ≤ 1 := by
    intro i j
    simp only [he_def, GlobalTheory.GodementJacquet.eMat, Matrix.of_apply]
    split_ifs <;> simp
  have hDc : ∀ i j, valuation k (D i j) ≤ valuation k (c : k) := by
    intro i j
    rw [hD, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, Matrix.sub_apply, Matrix.transpose_apply]
    exact (mul_le_mul' (hx i l) (he01 j l)).trans_eq (mul_one _)
  have hD1 : ∀ i j, valuation k (D i j) ≤ 1 := fun i j => (hDc i j).trans hc.le
  have heTe : e.transpose * e = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, he_def, GlobalTheory.GodementJacquet.eMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castAdd t j)]
    · simp [Fin.ext_iff]
    · intro b _ hb
      have hbj : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
      simp [hbj]
    · simp
  let D' : Matrix (Fin (r + t)) (Fin (r + t)) 𝒪[k] := fun i j => ⟨D i j, hD1 i j⟩
  let M : Matrix (Fin (r + t)) (Fin (r + t)) 𝒪[k] := 1 + D'
  have hres : M.map (IsLocalRing.residue 𝒪[k]) = 1 := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, map_add]
    have h0 : IsLocalRing.residue 𝒪[k] (D' i j) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      exact (hDc i j).trans_lt hc
    rw [h0, add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hdet : IsUnit M.det := by
    apply isUnit_of_map_unit (IsLocalRing.residue 𝒪[k])
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, Matrix.det_one]
    exact isUnit_one
  let g : GL (Fin (r + t)) 𝒪[k] := ((Matrix.isUnit_iff_isUnit_det M).2 hdet).unit
  have hgv : (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k) g).val = 1 + D := by
    ext i j
    change algebraMap 𝒪[k] k ((1 + D') i j) = (1 + D) i j
    rw [Matrix.add_apply, Matrix.add_apply, map_add]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k) g, ⟨g, rfl⟩, ?_, ?_⟩
  · rw [hgv]
    intro i j
    simpa [Matrix.add_apply] using hDc i j
  · rw [hgv, Matrix.add_mul, Matrix.one_mul, hD, Matrix.mul_assoc, heTe, Matrix.mul_one, add_sub_cancel]
end PositivityTheory.Rg.Ming.GermX
