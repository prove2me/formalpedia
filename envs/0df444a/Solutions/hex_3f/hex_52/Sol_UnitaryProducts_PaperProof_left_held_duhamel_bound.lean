-- Prove2me | solution 1 for UnitaryProducts.PaperProof.left_held_duhamel_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:54.036714+00:00
-- url     : https://prove2.me/submissions/87cd052e-df7c-43f8-a344-65e067e2a77d

module
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_36.hex_ba.Def_UnitaryProducts_PaperProof_LeftHeld
public import Theorems.hex_c3.hex_6a.Thm_UnitaryProducts_PaperProof_left_held_error_integral
public import Theorems.hex_02.hex_1c.Thm_UnitaryProducts_PaperProof_duhamel_bound


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd U V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    (hKr : IsRegulated (fun t ↦ H (t / T)) 0 T)
    (hGr : IsRegulated (fun t ↦ H ((⌊t⌋ : ℝ) / T)) 0 T)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H ((⌊t⌋ : ℝ) / T)) V 0 T) :
    ‖V T - U T‖ ≤ ∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖ ∧
    (∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖) ≤ D := by
  exact ⟨duhamel_bound (Nat.cast_nonneg T) hKr hGr hU hV, left_held_error_integral hT hd hD⟩
end UnitaryProducts.PaperProof
