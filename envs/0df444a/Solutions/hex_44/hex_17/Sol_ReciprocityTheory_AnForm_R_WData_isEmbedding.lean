-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.isEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:11:17.44806+00:00
-- url     : https://prove2.me/submissions/a8302498-c6c6-45a7-a380-d3dace654899

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_71.hex_24.Thm_ReciprocityTheory_AnForm_R_WData_trans_strong
import Theorems.hex_06.hex_d3.Thm_ReciprocityTheory_AnForm_R_AffPres_existsUnique_closed_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (c : w.Idx) : Topology.IsEmbedding fun y : w.src c => w.coord c y := by
  have hcont : Continuous fun y : w.src c => w.coord c y := by
    rw [continuous_def]
    intro O hO
    have h1 : IsOpen (w.src c ∩ w.coord c ⁻¹' O) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨c, O, hO, rfl⟩
    exact isOpen_induced_iff.mpr ⟨_, h1, Set.ext fun y => ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩⟩
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp hcont) ?_⟩, ?_⟩
  · show TopologicalSpace.induced _ _ ≤ TopologicalSpace.induced Subtype.val
      (TopologicalSpace.generateFrom _)
    rw [induced_generateFrom_eq]
    apply le_generateFrom
    rintro _ ⟨S, ⟨c', O', hO', rfl⟩, rfl⟩
    have hloc : ∀ y : w.src c, y.1 ∈ w.src c' ∩ w.coord c' ⁻¹' O' →
        ∃ U : Set (Fin (w.pres c.1 c.2).n → ℂ), IsOpen U ∧ w.coord c y.1 ∈ U ∧
          ∀ z : w.src c, w.coord c z.1 ∈ U → z.1 ∈ w.src c' ∩ w.coord c' ⁻¹' O' := by
      rintro y ⟨hy1, hy2⟩
      obtain ⟨q, F, hq, hF⟩ := w.trans_strong c c' y.1 ⟨y.2, hy1⟩
      let g : (Fin (w.pres c.1 c.2).n → ℂ) → (Fin (w.pres c'.1 c'.2).n → ℂ) :=
        fun a l => eval a (F l) / eval a q
      have hg : ContinuousOn g {a | eval a q ≠ 0} := continuousOn_pi.mpr fun l =>
        (MvPolynomial.continuous_eval _).continuousOn.div (MvPolynomial.continuous_eval _).continuousOn
          fun a ha => ha
      have hU : IsOpen ({a | eval a q ≠ 0} ∩ g ⁻¹' O') :=
        hg.isOpen_inter_preimage (isOpen_ne_fun (MvPolynomial.continuous_eval q) continuous_const) hO'
      have hval : ∀ z ∈ w.src c, eval (w.coord c z) q ≠ 0 →
          z ∈ w.src c' ∧ w.coord c' z = g (w.coord c z) := by
        intro z hz hzq
        obtain ⟨h1, h2⟩ := hF z hz hzq
        exact ⟨h1, funext fun l => eq_div_of_mul_eq hzq (h2 l)⟩
      refine ⟨{a | eval a q ≠ 0} ∩ g ⁻¹' O', hU, ⟨hq, ?_⟩, fun z hz => ?_⟩
      · obtain ⟨-, h2⟩ := hval y.1 y.2 hq
        show g (w.coord c y.1) ∈ O'
        rw [← h2]
        exact hy2
      · obtain ⟨hz1, hz2⟩ := hz
        obtain ⟨h1, h2⟩ := hval z.1 z.2 hz1
        refine ⟨h1, ?_⟩
        show w.coord c' z.1 ∈ O'
        rw [h2]
        exact hz2
    choose U hUo hyU hUS using hloc
    refine isOpen_induced_iff.mpr ⟨⋃ (y : w.src c) (hy : y.1 ∈ w.src c' ∩ w.coord c' ⁻¹' O'), U y hy,
      isOpen_iUnion fun y => isOpen_iUnion fun hy => hUo y hy, ?_⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      exact hUS y hy z hz
    · intro hz
      exact ⟨z, hz, hyU z hz⟩
  · intro y y' h
    have hy : w.coord c y.1 = w.coord c y'.1 := h
    rw [w.coord_of_mem c y.1 y.2, w.coord_of_mem c y'.1 y'.2] at hy
    have hzero : ∀ h ∈ (w.pres c.1 c.2).K, eval ((w.pres c.1 c.2).coord y.1.1 y.2) h = 0 :=
      (w.pres c.1 c.2).eval_coord_eq_zero y.1.1 y.2 y.1.2
    obtain ⟨x0, -, huniq⟩ := (w.pres c.1 c.2).existsUnique_closed_coord _ hzero
    have e1 := huniq y.1.1 ⟨y.2, y.1.2, rfl⟩
    have e2 := huniq y'.1.1 ⟨y'.2, y'.1.2, hy.symm⟩
    exact Subtype.ext (Subtype.ext (e1.trans e2.symm))
end ReciprocityTheory.AnForm.R.WData
