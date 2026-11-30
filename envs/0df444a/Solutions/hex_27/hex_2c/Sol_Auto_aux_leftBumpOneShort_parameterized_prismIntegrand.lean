-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_parameterized_prismIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:13.020795+00:00
-- url     : https://prove2.me/submissions/a7509976-4c3b-4404-987e-13f5f8fd9b44

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_a8.hex_4b.Thm_Auto_aux_measurable_prismPullback
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
public import Theorems.hex_aa.hex_73.Thm_Auto_aux_measurePreserving_prismPullbackSkew
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℕ) (μ : Measure ℝ) [SFinite μ]
    (K : ℝ → KKernel 1)
    (hKmeas : Measurable (Function.uncurry K))
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (hcore : Integrable (fun q : ℝ ×
      ((RealVector 1 × ℝ) × RealVector (d + 1)) =>
      K q.1 q.2.1 *
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega)
          (0 : Fin (d + 1))) q.2.2)
      (μ.prod volume)) :
    Integrable (fun q : ℝ ×
      ((RealVector 1 × RealVector 1) × RealVector (d + 1)) =>
      K q.1 (q.2.1.2 - q.2.1.1,
        coordinateSum q.2.1.1 + coordinateSum q.2.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega)
              q.2.1 q.2.2 h i))
      (μ.prod volume) := by
  classical
  let n : ℕ := d + 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  let I := (Fin 1 → Fin 2) × Fin n
  let a : I := (fun _ => 0, 0)
  let P : I → (RealVector 1 × ℝ) × RealVector n → ℝ := fun hi w =>
    F (prismIndex (n := n) (k := 1) (by omega) hn hi.2)
      (aux_prismPullback n 1 hn hi.1 hi.2 w.1.1 w.1.2 w.2)
  let D : ℝ × ((RealVector 1 × ℝ) × RealVector n) → ℝ := fun q =>
    K q.1 q.2.1 * P a q.2
  let R : (RealVector 1 × ℝ) × RealVector n → ℝ := fun w =>
    ∏ hi ∈ (Finset.univ.erase a), P hi w
  let C : ℝ := ∏ hi ∈ (Finset.univ.erase a),
    SchwartzMap.seminorm ℝ 0 0 (F (prismIndex (n := n) (k := 1) (by omega) hn hi.2))
  let H : ℝ × ((RealVector 1 × ℝ) × RealVector n) → ℝ := fun q =>
    K q.1 q.2.1 * ∏ hi : I, P hi q.2
  have hPmeas (hi : I) : Measurable (P hi) := by
    dsimp [P]
    exact (F (prismIndex (n := n) (k := 1) (by omega) hn hi.2)).continuous.measurable.comp
      (aux_measurable_prismPullback n 1 hn hi.1 hi.2)
  have hRbound (w : (RealVector 1 × ℝ) × RealVector n) : ‖R w‖ ≤ C := by
    dsimp [R, C]
    calc
      ‖∏ hi ∈ Finset.univ.erase a, P hi w‖ ≤
          ∏ hi ∈ Finset.univ.erase a, ‖P hi w‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ hi ∈ Finset.univ.erase a,
          SchwartzMap.seminorm ℝ 0 0
            (F (prismIndex (n := n) (k := 1) (by omega) hn hi.2)) := by
          gcongr with hi hhi
          exact (F (prismIndex (n := n) (k := 1) (by omega) hn hi.2)).norm_le_seminorm ℝ _
  have hfactor (q : ℝ × ((RealVector 1 × ℝ) × RealVector n)) : H q = D q * R q.2 := by
    dsimp [H, D, R]
    rw [← Finset.mul_prod_erase Finset.univ (fun hi => P hi q.2)
      (Finset.mem_univ a)]
    ring
  have hbound (q : ℝ × ((RealVector 1 × ℝ) × RealVector n)) :
      ‖H q‖ ≤ C * ‖D q‖ := by
    rw [hfactor]
    calc
      ‖D q * R q.2‖ = ‖D q‖ * ‖R q.2‖ := norm_mul _ _
      _ ≤ ‖D q‖ * C := mul_le_mul_of_nonneg_left (hRbound q.2) (norm_nonneg _)
      _ = C * ‖D q‖ := mul_comm _ _
  let skew : (RealVector 1 × ℝ) × RealVector n →
      (RealVector 1 × ℝ) × RealVector n :=
    fun w => (w.1, aux_prismPullback n 1 hn a.1 a.2 w.1.1 w.1.2 w.2)
  have hskew : MeasurePreserving skew volume volume := by
    dsimp [skew]
    exact aux_measurePreserving_prismPullbackSkew n 1 hn a.1 a.2
  let liftSkew : ℝ × ((RealVector 1 × ℝ) × RealVector n) →
      ℝ × ((RealVector 1 × ℝ) × RealVector n) :=
    Prod.map id skew
  have hliftSkew : MeasurePreserving liftSkew (μ.prod volume) (μ.prod volume) := by
    dsimp [liftSkew]
    exact (MeasurePreserving.id μ).prod hskew
  have hcore' : Integrable (fun q : ℝ × ((RealVector 1 × ℝ) × RealVector n) =>
      K q.1 q.2.1 *
        F (prismIndex (n := n) (k := 1) (by omega) hn a.2) q.2.2)
      (μ.prod volume) := by
    simpa [a] using hcore
  have hD : Integrable D (μ.prod volume) := by
    have hcomp := hliftSkew.integrable_comp_of_integrable hcore'
    simpa [D, liftSkew, P, Function.comp_def] using hcomp
  have hKsource : Measurable (fun q : ℝ × ((RealVector 1 × ℝ) × RealVector n) =>
      K q.1 q.2.1) := by
    exact hKmeas.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hHmeas : Measurable H := by
    dsimp [H]
    apply hKsource.mul
    apply Finset.measurable_fun_prod Finset.univ
    intro hi _
    exact (hPmeas hi).comp measurable_snd
  have hH : Integrable H (μ.prod volume) := by
    have hDom : Integrable (fun q => C * ‖D q‖) (μ.prod volume) := hD.norm.const_mul C
    exact hDom.mono' hHmeas.aestronglyMeasurable (ae_of_all _ hbound)
  let assoc : RealVector 1 × (ℝ × RealVector n) ≃ᵐ
      (RealVector 1 × ℝ) × RealVector n := MeasurableEquiv.prodAssoc.symm
  have hassoc : MeasurePreserving assoc volume volume := by
    dsimp [assoc]
    exact (MeasureTheory.volume_preserving_prodAssoc).symm _
  let liftAssoc : ℝ × (RealVector 1 × (ℝ × RealVector n)) ≃ᵐ
      ℝ × ((RealVector 1 × ℝ) × RealVector n) :=
    (MeasurableEquiv.refl ℝ).prodCongr assoc
  have hliftAssoc : MeasurePreserving liftAssoc (μ.prod volume) (μ.prod volume) := by
    dsimp [liftAssoc]
    exact (MeasurePreserving.id μ).prod hassoc
  let G : ℝ × ((RealVector 1 × RealVector 1) × RealVector n) → ℝ := fun q =>
    K q.1 (q.2.1.2 - q.2.1.1, coordinateSum q.2.1.1 + coordinateSum q.2.2) *
      ∏ h : Fin 1 → Fin 2, ∏ i : Fin n,
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (prismPoint (n := n) (k := 1) (by omega) hn q.2.1 q.2.2 h i)
  let liftCoords : ℝ × (RealVector 1 × (ℝ × RealVector n)) →
      ℝ × ((RealVector 1 × RealVector 1) × RealVector n) :=
    Prod.map id (aux_prismCoordinates n 1 hn)
  have hliftCoords : MeasurePreserving liftCoords (μ.prod volume) (μ.prod volume) := by
    dsimp [liftCoords]
    exact (MeasurePreserving.id μ).prod (aux_measurePreserving_prismCoordinates n 1 hn)
  have hGH : G ∘ liftCoords = H ∘ liftAssoc := by
    funext q
    dsimp [G, H, liftCoords, liftAssoc, assoc, P]
    rw [aux_prismCoordinates_kernelArguments n 1 hn q.2.1 q.2.2.1 q.2.2.2]
    congr 1
    change
      (∏ h : Fin 1 → Fin 2, ∏ i : Fin n,
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (prismPoint (n := n) (k := 1) (by omega) hn
            (aux_prismCoordinates n 1 hn q.2).1
            (aux_prismCoordinates n 1 hn q.2).2 h i)) =
      ∏ hi : (Fin 1 → Fin 2) × Fin n,
        F (prismIndex (n := n) (k := 1) (by omega) hn hi.2)
          (aux_prismPullback n 1 hn hi.1 hi.2
            q.2.1 q.2.2.1 q.2.2.2)
    rw [← Fintype.prod_prod_type']
    apply Finset.prod_congr rfl
    intro hi _
    exact congrArg (F (prismIndex (n := n) (k := 1) (by omega) hn hi.2))
      (aux_prismPoint_eq_prismPullbackCoordinates n 1 (by omega) hn
        q.2.1 q.2.2.1 q.2.2.2 hi.1 hi.2)
  have hGcomp : Integrable (G ∘ liftCoords) (μ.prod volume) := by
    rw [hGH]
    exact hliftAssoc.integrable_comp_of_integrable hH
  have hGmeas : Measurable G := by
    dsimp [G]
    have harg : Measurable (fun q : ℝ ×
        ((RealVector 1 × RealVector 1) × RealVector n) =>
        (q.1, (q.2.1.2 - q.2.1.1,
          coordinateSum q.2.1.1 + coordinateSum q.2.2))) := by
      exact measurable_fst.prodMk
        (((measurable_snd.fst.snd.sub measurable_snd.fst.fst).prodMk
        (((aux_continuous_coordinateSum 1).measurable.comp measurable_snd.fst.fst).add
          ((aux_continuous_coordinateSum n).measurable.comp measurable_snd.snd))))
    have hkernel : Measurable (fun q : ℝ ×
        ((RealVector 1 × RealVector 1) × RealVector n) =>
        K q.1 (q.2.1.2 - q.2.1.1,
          coordinateSum q.2.1.1 + coordinateSum q.2.2)) := by
      simpa [Function.comp_def] using hKmeas.comp harg
    refine hkernel.mul ?_
    apply Finset.measurable_fun_prod Finset.univ
    intro h _
    apply Finset.measurable_fun_prod Finset.univ
    intro i _
    have hpointCont : Continuous (fun q : ℝ ×
        ((RealVector 1 × RealVector 1) × RealVector n) =>
        prismPoint (n := n) (k := 1) (by omega) hn q.2.1 q.2.2 h i) := by
      apply continuous_pi
      intro j
      unfold prismPoint concatVector
      split_ifs with hj
      · unfold cubeCorner
        split_ifs <;> fun_prop
      · unfold eraseVector
        fun_prop
    exact (F (prismIndex (n := n) (k := 1) (by omega) hn i)).continuous.measurable.comp
      hpointCont.measurable
  have hG := (hliftCoords.integrable_comp hGmeas.aestronglyMeasurable).mp hGcomp
  simpa [G] using hG
end Auto
