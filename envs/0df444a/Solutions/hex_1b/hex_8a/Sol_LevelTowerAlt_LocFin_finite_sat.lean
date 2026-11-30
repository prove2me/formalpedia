-- Prove2me | solution 1 for LevelTowerAlt.LocFin.finite_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:14.763757+00:00
-- url     : https://prove2.me/submissions/2d16a911-0131-4fd7-ba73-512420d37305

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
import Theorems.hex_3e.hex_a4.Thm_LevelTowerAlt_LocFin_exists_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}
namespace LevelTowerAlt.LocFin
theorem _root_.solution (e : Module.Basis (Fin N) ℤ Λ) (T : ℤ) :
    {A : Set Λ | ∃ (m : ℕ) (v : Fin m → Λ), (∀ x, x ∈ A ↔ ∃ y : Fin m → ℤ, ∑ i, y i • v i = x) ∧
      (∀ (x : Λ) (n : ℤ), n ≠ 0 → n • x ∈ A → x ∈ A) ∧ 0 < (coords e v * (coords e v)ᵀ).det ∧
      (coords e v * (coords e v)ᵀ).det ≤ T}.Finite := by
  have h1 : {Q : Fin N → Fin N → ℤ | ∀ i, Q i ∈ {r : Fin N → ℤ | ∀ j, r j ∈ Set.Icc (-T) T}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  have h2 := ((Set.finite_Icc 0 T).prod h1).image
    (fun p : ℤ × (Fin N → Fin N → ℤ) =>
      {x : Λ | (Matrix.of p.2) *ᵥ (fun k => e.repr x k) = p.1 • fun k => e.repr x k})
  refine h2.subset ?_
  rintro A ⟨m, v, hA, hsat, hd, hT⟩
  obtain ⟨Q, hQ, hAQ⟩ := exists_proj e hA hsat hd
  refine ⟨(_, Matrix.of.symm Q), ⟨⟨hd.le, hT⟩, fun i j => ?_⟩, hAQ.symm⟩
  exact abs_le.1 ((hQ i j).trans hT)
end LevelTowerAlt.LocFin
