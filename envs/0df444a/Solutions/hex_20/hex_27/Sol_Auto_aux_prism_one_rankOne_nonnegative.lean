-- Prove2me | solution 1 for Auto.aux_prism_one_rankOne_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:39.176298+00:00
-- url     : https://prove2.me/submissions/c51ef11a-3a2e-4ccf-953f-e61a43c962cc

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_e1.hex_04.Thm_Auto_aux_integral_product_square_nonnegative
public import Theorems.hex_e7.hex_6e.Thm_Auto_aux_baseReorderOne_apply
public import Theorems.hex_40.hex_00.Thm_Auto_aux_measurePreserving_baseReorderOne
public import Theorems.hex_3f.hex_61.Thm_Auto_aux_prism_one_integrand_eq_rankOneRaw
public import Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 ≤ c) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (K : KKernel 1) (hKmem : MemW0 K)
    (hK : ∀ u : RealVector 1 × ℝ,
      K u = c * phi (u.1 0 + u.2) * phi u.2) :
    0 ≤ prismBrascampLiebForm n 1 (by omega) hn K (fun i x => F i x) := by
  let A : RealVector (n - 1 + 1) → ℝ → ℝ :=
    fun x r => Real.sqrt c * aux_rankOneFactor n hn phi F x r
  let G : RealVector (n - 1 + 1) × (ℝ × ℝ) → ℝ :=
    fun q => A q.1 q.2.1 * A q.1 q.2.2
  let H : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1) → ℝ :=
    fun p => K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin 1 → Fin 2, ∏ i : Fin (n - 1 + 1),
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (prismPoint (n := n) (k := 1) (by omega) hn p.1 p.2 h i)
  have hH : Integrable H := by
    simpa [H] using aux_integrable_prismIntegrand n 1 (by omega) hn K hKmem F
  have hpoint (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
      H p = G (aux_baseReorderOne n p) := by
    dsimp [H]
    rw [aux_prism_one_integrand_eq_rankOneRaw n hn c phi F K hK p]
    rw [aux_baseReorderOne_apply]
    dsimp [aux_rankOneRawIntegrand, G, A]
    have hsqrt : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    nth_rewrite 1 [← hsqrt]
    ring
  have hGcomp : Integrable (G ∘ aux_baseReorderOne n) := by
    refine hH.congr ?_
    filter_upwards [] with p
    exact hpoint p
  have hG : Integrable G := by
    let e := aux_baseReorderOne n
    have hinv : MeasurePreserving e.symm volume volume :=
      (aux_measurePreserving_baseReorderOne n).symm e
    have h := hinv.integrable_comp_of_integrable hGcomp
    refine h.congr ?_
    filter_upwards [] with q
    simp [e, Function.comp_def]
  have hGprod : Integrable (fun q : RealVector (n - 1 + 1) × (ℝ × ℝ) =>
      A q.1 q.2.1 * A q.1 q.2.2)
      ((volume : Measure (RealVector (n - 1 + 1))).prod volume) := by
    simpa only [G, Measure.volume_eq_prod] using hG
  have hnonneg :
      0 ≤ ∫ q : RealVector (n - 1 + 1) × (ℝ × ℝ),
        A q.1 q.2.1 * A q.1 q.2.2 := by
    simpa only [Measure.volume_eq_prod] using
      aux_integral_product_square_nonnegative (volume : Measure (RealVector (n - 1 + 1))) A hGprod
  change 0 ≤ ∫ y : RealVector 1 × RealVector 1,
    ∫ x : RealVector (n - 1 + 1), H (y, x)
  calc
    (∫ y : RealVector 1 × RealVector 1,
      ∫ x : RealVector (n - 1 + 1), H (y, x)) =
        ∫ p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1), H p := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod H hH).symm
    _ = ∫ p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1),
        G (aux_baseReorderOne n p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          exact hpoint p
    _ = ∫ q : RealVector (n - 1 + 1) × (ℝ × ℝ), G q :=
      (aux_measurePreserving_baseReorderOne n).integral_comp' G
    _ ≥ 0 := by simpa only [G] using hnonneg
end Auto
