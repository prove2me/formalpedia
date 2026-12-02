-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_comparison_of_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:24.685026+00:00
-- url     : https://prove2.me/submissions/1960f120-5dd5-4e96-9973-6a7794a570ae

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
public import Theorems.hex_29.hex_5b.Thm_UnitaryProducts_PaperProof_thm_unitary_products
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_a5.hex_80.Thm_UnitaryProducts_Paper_evolution_eqOn
public import Theorems.hex_b5.hex_28.Thm_UnitaryProducts_Paper_hasWidth_iff
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_97.hex_48.Thm_UnitaryProducts_Paper_roundedEvolution_endpoint
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_06.hex_1d.Thm_UnitaryProducts_stepProduct_eq_pieceProduct
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℕ) (hT : 0 < T)
    (W H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hcH : ContDiffOn ℝ 2 H K)
    (hlog : ∀ s ∈ K, evol (H s) 1 = W s)
    (hwidth : ∀ s (hs : s ∈ K) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    ‖evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2)) - U T‖ ≤
      walkEnergy w W / T := by
  have hb := (thm_unitary_products T hT H hH hw hcH ((hasWidth_iff hH).2 hwidth)).1
  rw [roundedEvolution_endpoint hT hH,
    ← evolution_eqOn (Nat.cast_pos.mpr hT) hH
      (UnitaryProducts.Prose.regulated_of_continuousOn hcH.continuousOn)
      hU (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩)] at hb
  have hprod0 : (walk (fun s ↦ evol (H s) 1) T).2 = (unitProduct H T).1 :=
    UnitaryProducts.stepProduct_eq_pieceProduct (fun _ _ ↦ rfl) T le_rfl
  rw [← hprod0] at hb
  have hw0 : 0 ≤ w := (abs_nonneg _).trans
    (hwidth 0 (by norm_num) (0 : Fin d) (0 : Fin d))
  have hfirst : EqOn (derivWithin (fun s ↦ evol (H s) 1) K) (derivWithin W K) K :=
    fun s hs ↦ derivWithin_congr hlog (hlog s hs)
  have hsecond : EqOn (derivWithin (derivWithin (fun s ↦ evol (H s) 1) K) K)
      (derivWithin (derivWithin W K) K) K :=
    fun s hs ↦ derivWithin_congr hfirst (hfirst hs)
  have hsup {f g : ℝ → 𝕄} (he : EqOn f g K) : unitSupNorm f = unitSupNorm g := by
    unfold unitSupNorm
    congr 1
    apply Set.image_congr
    intro s hs
    exact congrArg norm (he hs)
  have hprod : (walk (fun s ↦ evol (H s) 1) T).2 = (walk W T).2 := by
    have ha := stepProduct_eq_pieceProduct
      (fun j hj ↦ hlog _ (walkCubic_sample hj.le)) T le_rfl
    have hb := stepProduct_eq_pieceProduct (W := fun s ↦ evol (H s) 1) (G := H)
      (fun (_j : ℕ) (_hj : _j < T) ↦ rfl :
        ∀ j : ℕ, j < T → evol (H (j / T)) 1 = evol (H (j / T)) 1) T le_rfl
    exact hb.trans ha.symm
  simpa only [walkEnergy, paperWalkSquare, hprod, hfirst (show (0 : ℝ) ∈ K by norm_num),
    hfirst (show (1 : ℝ) ∈ K by norm_num), hsup hfirst, hsup hsecond,
    paperFrameMult_eq_series hw0 hw,
    paperFrameMult_eq_series (w := 0) le_rfl (by positivity),
    paperFrameMult_deriv_eq_series hw0 hw] using hb
end UnitaryProducts.PaperProof
