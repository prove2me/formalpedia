-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_midpointProductOver_truncation_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:52.628144+00:00
-- url     : https://prove2.me/submissions/51e9b447-2e39-4a67-bedd-57beb3aef2a8

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_0e.hex_9b.Thm_UnitaryProducts_Prose_bounded_truncation_error_tendsto
public import Theorems.hex_d7.hex_ce.Thm_UnitaryProducts_Paper_entry_truncation_bounds
public import Theorems.hex_65.hex_9d.Thm_UnitaryProducts_Paper_path_midpoint_product_error_and_infimum
public import Theorems.hex_69.hex_34.Thm_UnitaryProducts_exists_pieces_of_regulated
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_72.hex_4f.Thm_UnitaryProducts_switchTime_mono
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H U : ℝ → 𝕄} {T ε : ℝ}
    (hT : 0 < T) (hreg : Paper.IsRegulated H 0 1)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, (H x).IsHermitian)
    (hU : Paper.IsEvolution (fun t ↦ H (t / T)) U 0 T) (hε : 0 < ε) :
    ∃ (k n : ℕ) (s : ℕ → ℝ), (Paper.variationCheckpoints H 1 n).2.1 s ∧
      ‖Paper.midpointProductOver (fun x ↦ truncHerm k (H x)) T n s - U T‖ < ε := by
  classical
  let osc := fun (n : ℕ) (s : ℕ → ℝ) ↦
    ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), ‖H x - H ((s j + s (j + 1)) / 2)‖
  let E := {x : ℝ | ∃ (n : ℕ) (s : ℕ → ℝ),
    (Paper.variationCheckpoints H 1 n).2.1 s ∧ x = osc n s}
  obtain ⟨hb, hinf⟩ := Paper.path_midpoint_product_error_and_infimum hT hreg hH hU
  have hne : E.Nonempty := by
    obtain ⟨n, τ, c, hτ, hsw, _, _⟩ :=
      exists_pieces_of_regulated zero_le_one hreg one_pos
    exact ⟨_, n, switchTime τ,
      ⟨switchTime_mono fun j ↦ (hτ j).le, switchTime_zero τ, hsw⟩, rfl⟩
  have htol : 0 < ε / (2 * T) := div_pos hε (by positivity)
  obtain ⟨_, ⟨n, s, hs, rfl⟩, hosc⟩ :=
    exists_lt_of_csInf_lt hne (show sInf E < ε / (2 * T) by rw [hinf]; exact htol)
  have htend : Tendsto (fun k : ℕ ↦ Real.sqrt 2 * d * ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) :=
    bounded_truncation_error_tendsto (fun _ ↦ d) d fun _ ↦ le_rfl
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 _ htol).exists
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by simpa [hn, hs.2.1] using hs.2.2
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsamp : ∀ j : Fin n, (s j + s (j + 1)) / 2 ∈ Icc (0 : ℝ) 1 := by
    intro j
    have h0 := hs.2.1 ▸ hs.1 (Nat.zero_le j.val)
    have h1 := hs.2.2 ▸ hs.1 (Nat.succ_le_of_lt j.isLt)
    have hj := hs.1 (Nat.le_succ j.val)
    constructor <;> linarith
  have he : (⨆ j : Fin n,
      ‖H ((s j + s (j + 1)) / 2) - truncHerm k (H ((s j + s (j + 1)) / 2))‖) ≤
      Real.sqrt 2 * d * ((2 : ℝ)^k)⁻¹ := by
    refine ciSup_le fun j ↦ ?_
    apply (Paper.entry_truncation_bounds (d := d) k).2.2.2 _ d (hH _ (hsamp j))
    intro i
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hbound := hb (truncBits k) (Paper.entry_truncation_bounds (d := d) k).1.1 n s hs
  refine ⟨k, n, s, hs, hbound.trans_lt ?_⟩
  change T * (osc n s + _) < ε
  have hsum := add_lt_add hosc (he.trans_lt hk)
  have hmul := mul_lt_mul_of_pos_left hsum hT
  have hid : T * (ε / (2 * T) + ε / (2 * T)) = ε := by field_simp; ring
  rwa [hid] at hmul
end UnitaryProducts.Prose
