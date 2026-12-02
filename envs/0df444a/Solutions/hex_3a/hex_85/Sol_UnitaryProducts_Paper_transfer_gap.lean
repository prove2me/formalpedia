-- Prove2me | solution 1 for UnitaryProducts.Paper.transfer_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:07.705158+00:00
-- url     : https://prove2.me/submissions/cfb98168-0440-439c-a21e-dba5484e3a89

module
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Theorems.hex_31.hex_3d.Thm_UnitaryProducts_Paper_transfer_spectral_gap
section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem endpoint_gap_form {p e γ δ : ℝ} (he0 : 0 ≤ e) (he : e < γ / 2)
    (hδ : (1 - e / γ) * γ ≤ δ) (hp : p ≤ e / δ) : p ≤ e/(γ-e) ∧ e/(γ-e) ≤ 2*e/γ := by
  have hγ : 0 < γ := by linarith
  rw [sub_mul, one_mul, div_mul_cancel₀ e hγ.ne'] at hδ
  refine ⟨hp.trans (div_le_div_of_nonneg_left he0 (by linarith) hδ), ?_⟩
  calc e/(γ-e) ≤ e/(γ / 2) := div_le_div_of_nonneg_left he0 (half_pos hγ) (by linarith)
    _ = 2*e/γ := by rw [div_div_eq_mul_div, mul_comm e 2]
end UnitaryProducts.Paper
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T γ₀ γ₁ m₀ r₀ m₁ r₁ : ℝ}
    (hT : 0 < T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hg₀ : UnitaryProducts.HasGap (hH 0 ⟨le_rfl, hT.le⟩) m₀ r₀ γ₀)
    (hg₁ : UnitaryProducts.HasGap (hH T ⟨hT.le, le_rfl⟩) m₁ r₁ γ₁)
    (D₀ D₁ : 𝕄) (hd₀ : D₀.IsHermitian) (hd₁ : D₁.IsHermitian)
    (he₀ : ‖H 0 - D₀‖ < γ₀ / 2) (he₁ : ‖H T - D₁‖ < γ₁ / 2)
    (hn₀ : (UnitaryProducts.endpointComplement hd₀ m₀ r₀ γ₀).Nonempty)
    (hn₁ : (UnitaryProducts.endpointComplement hd₁ m₁ r₁ γ₁).Nonempty) (W : 𝕄) :
    let P := UnitaryProducts.windowProj m₀ r₀ (H 0)
    let Q := UnitaryProducts.windowProj m₁ r₁ (H T)
    let P' := UnitaryProducts.windowProj m₀ (r₀+γ₀ / 2) D₀
    let Q' := UnitaryProducts.windowProj m₁ (r₁+γ₁ / 2) D₁
    ‖(1-Q')*W*P'-(1-Q)*U T*P‖ ≤ ‖W-U T‖+‖P-P'‖+‖Q-Q'‖ ∧
    (‖P-P'‖ ≤ ‖H 0 - D₀‖/(γ₀-‖H 0 - D₀‖) ∧ ‖H 0 - D₀‖/(γ₀-‖H 0 - D₀‖) ≤ 2*‖H 0 - D₀‖/γ₀) ∧
    (‖Q-Q'‖ ≤ ‖H T - D₁‖/(γ₁-‖H T - D₁‖) ∧ ‖H T - D₁‖/(γ₁-‖H T - D₁‖) ≤ 2*‖H T - D₁‖/γ₁) := by
  have hb := transfer_spectral_gap hT hH hU hr₀ hr₁ hg₀ hg₁ D₀ D₁ hd₀ hd₁ he₀ he₁ hn₀ hn₁ W
  exact ⟨hb.1, endpoint_gap_form (norm_nonneg _) he₀ hb.2.1.1 hb.2.1.2.2,
    endpoint_gap_form (norm_nonneg _) he₁ hb.2.2.1 hb.2.2.2.2⟩
end UnitaryProducts.Paper
