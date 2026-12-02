-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unit_rounded_clock_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:04.351886+00:00
-- url     : https://prove2.me/submissions/b2e6e04f-6af4-41c1-9c2b-f8895be57c86

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Theorems.hex_85.hex_0d.Thm_UnitaryProducts_Paper_regulated_evolution_rounded
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {d : ℕ} (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hH : UnitaryProducts.Paper.IsTimeDepHamiltonian H)
    (T : ℕ) (hT : 1 ≤ T) (V : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hV : UnitaryProducts.Paper.IsEvolution
      (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) V 0 T) :
    V T = UnitaryProducts.evol (H 1) (1 / 2) *
      (UnitaryProducts.Paper.unitProduct H T).1 *
        UnitaryProducts.evol (H 0) (-(1 / 2)) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hn : (T : ℝ) ≠ 0 := ne_of_gt hTr
  have hclock : (fun t : ℝ ↦ H ((⌊(T : ℝ) * t / T + 1 / 2⌋ : ℝ) / T)) =
      (fun t : ℝ ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) := by
    funext t
    have h : (T : ℝ) * t / T = t := by field_simp
    rw [h]
  have hhalf : (T : ℝ) / (2 * T) = 1 / 2 := by field_simp
  have h := (UnitaryProducts.Paper.regulated_evolution_rounded (d := d)).2 H hH T T hTr hT V
    (by rw [hclock]; exact hV)
  simpa only [hhalf, div_self hn, one_smul] using h
end UnitaryProducts.PaperProof
