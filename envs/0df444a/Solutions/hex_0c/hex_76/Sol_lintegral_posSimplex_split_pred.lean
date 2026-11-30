-- Prove2me | solution 1 for lintegral_posSimplex_split_pred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:18.986315+00:00
-- url     : https://prove2.me/submissions/67fb105f-3d98-4fd3-8c29-6d79ca01b474

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Theorems.hex_5a.hex_05.Thm_MeasureTheory_setLIntegral_prod_slices
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex


set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (r : ℝ)
    (G : ({a : α // p a} → ℝ) × ({a : α // ¬p a} → ℝ) → ENNReal) (hG : Measurable G) :
    ∫⁻ x in posSimplex α r, G (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ↦ ℝ) p x) =
      ∫⁻ u in posSimplex {a : α // p a} r,
        ∫⁻ v in posSimplex {a : α // ¬p a} (r - ∑ i, u i), G (u, v) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ↦ ℝ) p
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : α ↦ ℝ) p
  let T : Set (({a : α // p a} → ℝ) × ({a : α // ¬p a} → ℝ)) :=
    {q | (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.1 i + ∑ i, q.2 i ≤ r}
  have himage : e '' posSimplex α r = T := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx0, hxs⟩, rfl⟩
      refine ⟨fun i ↦ hx0 i.1, fun i ↦ hx0 i.1, ?_⟩
      have hsum := Fintype.sum_subtype_add_sum_subtype p x
      simpa [e] using (hsum ▸ hxs)
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rcases hq with ⟨hu0, hv0, hsum⟩
      refine ⟨?_, ?_⟩
      · intro a
        by_cases ha : p a
        · simpa [e, ha] using hu0 ⟨a, ha⟩
        · simpa [e, ha] using hv0 ⟨a, ha⟩
      · have h1 : (fun i : {a : α // p a} ↦ e.symm q i) = q.1 := by
          funext i
          change (if h : p i.1 then q.1 ⟨i.1, h⟩ else q.2 ⟨i.1, h⟩) = q.1 i
          simp [i.property]
        have h2 : (fun i : {a : α // ¬p a} ↦ e.symm q i) = q.2 := by
          funext i
          change (if h : p i.1 then q.1 ⟨i.1, h⟩ else q.2 ⟨i.1, h⟩) = q.2 i
          simp [i.property]
        calc
          ∑ a, e.symm q a
              = (∑ i : {a : α // p a}, e.symm q i) +
                  ∑ i : {a : α // ¬p a}, e.symm q i :=
                (Fintype.sum_subtype_add_sum_subtype p (e.symm q)).symm
          _ = ∑ i, q.1 i + ∑ i, q.2 i := by rw [h1, h2]
          _ ≤ r := hsum
  have hT : MeasurableSet T := by
    rw [← himage]
    exact e.measurableEmbedding.measurableSet_image.2 (measurableSet_posSimplex α r)
  have hsection (u : {a : α // p a} → ℝ) :
      Prod.mk u ⁻¹' T =
        if u ∈ posSimplex {a : α // p a} r then
          posSimplex {a : α // ¬p a} (r - ∑ i, u i)
        else (∅ : Set ({a : α // ¬p a} → ℝ)) := by
    ext v
    by_cases hu : u ∈ posSimplex {a : α // p a} r
    · simp only [hu, ↓reduceIte]
      simp only [T, posSimplex, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu0, hv0, hs⟩
        exact ⟨hv0, by linarith⟩
      · rintro ⟨hv0, hvs⟩
        exact ⟨hu.1, hv0, by linarith⟩
    · simp only [hu, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
      intro hv
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq] at hv
      rcases hv with ⟨hu0, hv0, hs⟩
      exact hu ⟨hu0, by
        have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ ↦ hv0 i
        linarith⟩
  calc
    ∫⁻ x in posSimplex α r, G (e x) =
        ∫⁻ q in T, G q ∂volume.prod volume := by
      rw [← himage]
      exact (hmp.restrict_image_emb e.measurableEmbedding
        (posSimplex α r)).lintegral_comp_emb e.measurableEmbedding G
    _ = ∫⁻ u, ∫⁻ v in Prod.mk u ⁻¹' T, G (u, v) :=
      setLIntegral_prod_slices T hT G hG.aemeasurable
    _ = ∫⁻ u in posSimplex {a : α // p a} r,
        ∫⁻ v in posSimplex {a : α // ¬p a} (r - ∑ i, u i), G (u, v) := by
      rw [← lintegral_indicator (measurableSet_posSimplex _ r)]
      apply lintegral_congr
      intro u
      rw [hsection]
      by_cases hu : u ∈ posSimplex {a : α // p a} r
      · simp [hu]
      · simp [hu]
