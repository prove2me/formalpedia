-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_piecewise_recursive_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:29.365988+00:00
-- url     : https://prove2.me/submissions/0de52774-4e5f-412f-8d22-0e9dd32f92a8

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_72.hex_4f.Thm_UnitaryProducts_switchTime_mono
public import Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {τ : ℕ → ℝ} {G : ℕ → 𝕄}
    (hτ : ∀ j, 0 < τ j) (n : ℕ) (hG : ∀ j < n, (G j).IsHermitian)
    (hp : ∀ j < n, ∀ t ∈ Ioo (switchTime τ j) (switchTime τ (j + 1)), H t = G j) :
    ∃ U : ℝ → 𝕄, Continuous U ∧ U 0 = 1 ∧
      (∀ t, star (U t) * U t = 1) ∧ U (switchTime τ n) = pieceProduct τ G n ∧
      (∀ j < n, ∀ t ∈ Icc (switchTime τ j) (switchTime τ (j + 1)),
        U t = evol (G j) (t - switchTime τ j) * U (switchTime τ j)) ∧
      (∀ t ∈ Icc 0 (switchTime τ n),
        (∀ j ≤ n, t ≠ switchTime τ j) → HasDerivAt U (-I • (H t * U t)) t) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 1, continuous_const, rfl, ?_, rfl, ?_, ?_⟩
    · intro t; simp
    · intro j hj; omega
    · intro t ht hn
      exact False.elim (hn 0 le_rfl (le_antisymm ht.2 (by rw [switchTime_zero]; exact ht.1)))
  | succ n ih =>
    obtain ⟨U, hUc, hU0, hUu, hUn, hrec, hd⟩ :=
      ih (fun j hj ↦ hG j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hp j (Nat.lt_succ_of_lt hj))
    let c := switchTime τ n
    let e := switchTime τ (n + 1)
    have hc0 : 0 ≤ c := by
      simpa only [switchTime_zero] using switchTime_mono (fun j ↦ (hτ j).le) (Nat.zero_le n)
    have hce : c < e := by dsimp [c, e]; rw [switchTime_succ]; exact lt_add_of_pos_right _ (hτ n)
    let W : ℝ → 𝕄 := fun t ↦ evol (G n) (t - c) * U c
    have hWd : ∀ t, HasDerivAt W (-I • (G n * W t)) t := by
      intro t
      have hh := ((hasDerivAt_evol (G n) (t - c)).scomp t
        ((hasDerivAt_id t).sub_const c)).mul_const (U c)
      simpa only [W, Function.comp_def, id_eq, one_smul, one_mul, mul_one, smul_mul_assoc,
        mul_assoc] using hh
    have hWc : Continuous W := continuous_iff_continuousAt.mpr (fun t ↦ (hWd t).continuousAt)
    have hjoin : U c = W c := by simp only [W, sub_self, evol_zero, one_mul]
    let V : ℝ → 𝕄 := fun t ↦ if t ≤ c then U t else W t
    have hVc : Continuous V := hUc.if (fun t ht ↦ by
      have htc : t = c := by simpa only [show {x : ℝ | x ≤ c} = Iic c from rfl,
        frontier_Iic, mem_singleton_iff] using ht
      exact htc ▸ hjoin) hWc
    have hV0 : V 0 = 1 := by simpa only [V, if_pos hc0] using hU0
    have hVe : V e = pieceProduct τ G (n + 1) := by
      have hec : e - c = τ n := by dsimp [e, c]; rw [switchTime_succ, add_sub_cancel_left]
      rw [show V e = W e from if_neg (not_le.mpr hce)]
      change evol (G n) (e - c) * U c = _
      rw [hec, hUn, pieceProduct]
    refine ⟨V, hVc, hV0, ?_, hVe, ?_, ?_⟩
    · intro t
      dsimp only [V]
      split_ifs with ht
      · exact hUu t
      · dsimp only [W]
        rw [star_mul, mul_assoc, ← mul_assoc (star (evol (G n) (t - c))),
          star_evol_mul_self (hG n (Nat.lt_succ_self n)), one_mul, hUu]
    · intro j hj t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn | rfl
      · have hjc : switchTime τ (j + 1) ≤ c :=
          switchTime_mono (fun k ↦ (hτ k).le) hjn
        have hj0 : switchTime τ j ≤ c :=
          switchTime_mono (fun k ↦ (hτ k).le) hjn.le
        simpa only [V, if_pos (ht.2.trans hjc), if_pos hj0] using hrec j hjn t ht
      · have hVc0 : V c = U c := if_pos le_rfl
        change V t = evol (G j) (t - c) * V c
        rw [hVc0]
        by_cases htc : t ≤ c
        · have heq : t = c := le_antisymm htc ht.1
          subst t
          simp only [V, if_pos le_rfl, sub_self, evol_zero, one_mul]
        · exact if_neg htc
    · intro t ht hn
      have htc : t ≠ c := hn n (Nat.le_succ n)
      have hte : t ≠ e := hn (n + 1) le_rfl
      rcases lt_or_gt_of_ne htc with hlt | hgt
      · have hEq : V =ᶠ[𝓝 t] U := Filter.eventually_of_mem (Iio_mem_nhds hlt)
          (fun x hx ↦ if_pos (le_of_lt hx))
        have hdt := hd t ⟨ht.1, hlt.le⟩ (fun j hj ↦ hn j (hj.trans (Nat.le_succ n)))
        rw [show V t = U t from if_pos hlt.le]
        exact hdt.congr_of_eventuallyEq hEq
      · have hEq : V =ᶠ[𝓝 t] W := Filter.eventually_of_mem (Ioi_mem_nhds hgt)
          (fun x hx ↦ if_neg (not_le.mpr hx))
        have hHt : H t = G n := hp n (Nat.lt_succ_self n) t ⟨hgt, lt_of_le_of_ne ht.2 hte⟩
        rw [hHt, show V t = W t from if_neg (not_le.mpr hgt)]
        exact (hWd t).congr_of_eventuallyEq hEq
end UnitaryProducts.Prose
