-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.Wf_rmul_not_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:38.957548+00:00
-- url     : https://prove2.me/submissions/df4c1729-75ff-48d5-9737-d43f8c40bff4

import Definitions.hex_bb.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfH
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_a8.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfI
import Theorems.hex_ea.hex_2f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_invF_mem__0cc67cfea2e1
import Theorems.hex_10.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_rmul_invF
import Theorems.hex_92.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_dmin_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
private lemma mem_dom_rmul {y b : Frame X.Ψ r} (hy : y ∈ X.dom) (hb : b ∈ Bor X.Ψ r) :
    rmul y b ∈ X.dom := by
  simp only [Data.dom, GG, Set.mem_setOf_eq] at hy ⊢
  simp only [Bor, Set.mem_setOf_eq] at hb
  intro τ
  obtain ⟨hdet, hpos⟩ := hy τ
  obtain ⟨hbdet, hbup⟩ := hb τ
  have hup : (mat b τ).BlockTriangular id := fun a c h => hbup a c h
  have hdiag : ∀ a, mat b τ a a ≠ 0 := by
    have h := hbdet
    rw [Matrix.det_of_upperTriangular hup] at h
    exact fun a => Finset.prod_ne_zero_iff.1 h a (Finset.mem_univ a)
  refine ⟨?_, fun i => ?_⟩
  · show (mat y τ * mat b τ).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero hdet hbdet
  · have hb2 : b ∈ Bor X.Ψ r := fun τ' => hb τ'
    rw [dmin_rmul (X := X) y hb2 τ i]
    set p := ∏ j : Fin i, mat b τ (Fin.castLE (Nat.le_of_lt_succ i.isLt) j)
      (Fin.castLE (Nat.le_of_lt_succ i.isLt) j) with hp
    have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hdiag _
    have e : p * dmin X.Gm y τ i * conj p = (Complex.normSq p : ℂ) * dmin X.Gm y τ i := by
      rw [← Complex.mul_conj]
      ring
    rw [e, Complex.re_ofReal_mul]
    have hn : 0 < Complex.normSq p := Complex.normSq_pos.2 hp0
    have h3 := hpos i
    nlinarith
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution {y b : Frame X.Ψ r} (hy : y ∉ X.dom) (hb : b ∈ Bor X.Ψ r) : Wf X (rmul y b) = 0 := by
  unfold Wf
  have h : rmul y b ∉ SW X := by
    rintro ⟨h1, -⟩
    apply hy
    have h2 := mem_dom_rmul X h1 (invF_mem' X hb)
    rwa [rmul_invF X hb] at h2
  simp [Set.indicator_apply, h]
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
