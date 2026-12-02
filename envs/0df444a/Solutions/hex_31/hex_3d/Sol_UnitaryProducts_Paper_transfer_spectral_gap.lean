-- Prove2me | solution 1 for UnitaryProducts.Paper.transfer_spectral_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:11.192476+00:00
-- url     : https://prove2.me/submissions/a2d6f2b5-85d7-4315-aea9-493220bb1cfa

module
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
public import Theorems.hex_76.hex_ec.Thm_UnitaryProducts_endpoint_projector_bound
public import Theorems.hex_2d.hex_d5.Thm_UnitaryProducts_isStarProjection_windowProj
public import Theorems.hex_71.hex_01.Thm_UnitaryProducts_norm_le_one_of_star_mul_self
public import Theorems.hex_b8.hex_b3.Thm_UnitaryProducts_norm_leak_sub_le_of_contraction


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
    let δ₀ := UnitaryProducts.endpointSeparation hd₀ m₀ r₀ γ₀ hn₀
    let δ₁ := UnitaryProducts.endpointSeparation hd₁ m₁ r₁ γ₁ hn₁
    ‖(1-Q')*W*P'-(1-Q)*U T*P‖ ≤ ‖W-U T‖+‖P-P'‖+‖Q-Q'‖ ∧
    ((1-‖H 0 - D₀‖/γ₀)*γ₀ ≤ δ₀ ∧ γ₀/2 < δ₀ ∧ ‖P-P'‖ ≤ ‖H 0 - D₀‖/δ₀) ∧
    ((1-‖H T - D₁‖/γ₁)*γ₁ ≤ δ₁ ∧ γ₁/2 < δ₁ ∧ ‖Q-Q'‖ ≤ ‖H T - D₁‖/δ₁) := by
  have hp := UnitaryProducts.endpoint_projector_bound (hH 0 ⟨le_rfl, hT.le⟩) hd₀ hr₀ hg₀ he₀ hn₀
  have hq := UnitaryProducts.endpoint_projector_bound (hH T ⟨hT.le, le_rfl⟩) hd₁ hr₁ hg₁ he₁ hn₁
  refine ⟨?_, hp, hq⟩
  exact (UnitaryProducts.norm_leak_sub_le_of_contraction
    (UnitaryProducts.isStarProjection_windowProj m₀ r₀ (H 0))
    (UnitaryProducts.isStarProjection_windowProj m₀ (r₀+γ₀ / 2) D₀)
    (UnitaryProducts.isStarProjection_windowProj m₁ (r₁+γ₁ / 2) D₁)
    (UnitaryProducts.norm_le_one_of_star_mul_self (hU.2.2.1 T ⟨hT.le, le_rfl⟩))
    (Pₜ := UnitaryProducts.windowProj m₁ r₁ (H T)) (U' := W)).trans_eq
    (by rw [norm_sub_rev (UnitaryProducts.windowProj m₀ (r₀+γ₀ / 2) D₀)]; ring)
end UnitaryProducts.Paper
