-- Prove2me | solution 1 for PiNormality.ClearedMinor.selectedMinor_normalized_lower_exact
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:32:56.981883+00:00
-- url     : https://prove2.me/submissions/b3458875-cd55-4002-9364-e36522aa04f5

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_b8.hex_f6.Thm_PiNormality_ClearedMinor_cheap_cost
import Theorems.hex_bc.hex_e7.Thm_PiNormality_ClearedMinor_selectedMinor_log_lower
import Theorems.hex_77.hex_91.Thm_PiNormality_TaylorDenominator_log_product_le
open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix



































theorem labels_card {m : ℕ} (w : Fin m → ℝ) (H : ℝ) :
    (labels w H).card = (realWeightedSimplex w H).card := Finset.card_map _









open MatrixArithmetic



end PiNormality.ClearedRows

namespace OAI

namespace PiExponent.Arithmetic

















































theorem column_log_cost_le {ι : Type*} (s : Finset ι) (a q : ι → ℕ) :
    (∑ i ∈ s, (a i : ℝ) * Real.log (q i)) ≤
      ∑ i ∈ s, (a i : ℝ) * (⌈Real.log (q i)⌉₊ : ℝ) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)







end PiExponent.Arithmetic

end OAI

namespace OAI

open scoped BigOperators

namespace PiExponent.InterpolationMatrix

























theorem column_mem_iff {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (a : Fin (m + 1) → ℕ) :
    a ∈ PiExponent.realWeightedSimplex (columnWeights w0 w) H ↔
      w0 * (a 0 : ℝ) + ∑ i, w i * (a i.succ : ℝ) ≤ H := by
  have hp : ∀ i, 0 < columnWeights w0 w i := by
    intro i
    refine Fin.cases hw0 (fun j => hw j) i
  rw [PiExponent.mem_realWeightedSimplex hp, Fin.sum_univ_succ]
  rfl

theorem row_mem_iff {m : ℕ} {v0 θ H : ℝ} {w : Fin m → ℝ}
    (hv0 : 0 < v0) (hθ : 0 < θ) (hw : ∀ i, 0 < w i) (b : Fin (m + 1) → ℕ) :
    b ∈ PiExponent.strictWeightedSimplex (rowWeights v0 θ w) H ↔
      v0 * (b 0 : ℝ) + (∑ i, w i * (b i.succ : ℝ)) / θ < H := by
  have hp : ∀ i, 0 < rowWeights v0 θ w i := by
    intro i
    refine Fin.cases hv0 (fun j => div_pos (hw j) hθ) i
  rw [PiExponent.mem_strictWeightedSimplex hp, Fin.sum_univ_succ]
  simp only [rowWeights, Fin.cases_zero, Fin.cases_succ, div_mul_eq_mul_div,
    Finset.sum_div]

theorem column_weight_le {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    w0 * (c.1 0 : ℝ) + ∑ i, w i * (c.1 i.succ : ℝ) ≤ H :=
  (column_mem_iff hw0 hw c.1).mp c.2





















end PiExponent.InterpolationMatrix

end OAI

namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix











end InterpolationMatrix

namespace MatrixArithmetic



































theorem actual_row_card_pos {m K : ℕ} {v0 θ H : ℝ} {q : Fin m → ℕ}
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hw : ∀ i, 0 < logWeights q i) :
    0 < Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) := by
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨⟨0, hK⟩, ⟨fun _ => 0, ?_⟩⟩⟩
  apply (InterpolationMatrix.row_mem_iff hv0 hθ hw _).mpr
  simpa using hH

theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)



theorem column_log_cost_le_H {m : ℕ} {w0 H : ℝ} (q : Fin m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (c : PiExponent.InterpolationMatrix.Column w0
      (fun i => (⌈Real.log (q i : ℝ)⌉₊ : ℝ)) H) :
    (∑ i, (c.1 i.succ : ℝ) * Real.log (q i : ℝ)) ≤ H := by
  have hb := PiExponent.InterpolationMatrix.column_weight_le hw0
    (fun i => ceil_log_weight_pos (hq i)) c
  have hc := PiExponent.Arithmetic.column_log_cost_le Finset.univ
    (fun i => c.1 i.succ) q
  have h0 : 0 ≤ w0 * (c.1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, (c.1 i.succ : ℝ) * (⌈Real.log (q i : ℝ)⌉₊ : ℝ) := hc
    _ = ∑ i, (⌈Real.log (q i : ℝ)⌉₊ : ℝ) * (c.1 i.succ : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ ≤ H := by linarith

theorem selected_column_log_cost_le {m K : ℕ} {w0 v0 θ H : ℝ}
    (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : PiExponent.InterpolationMatrix.Row K v0 θ
        (fun i => (⌈Real.log (q i : ℝ)⌉₊ : ℝ)) H →
      PiExponent.InterpolationMatrix.Column w0
        (fun i => (⌈Real.log (q i : ℝ)⌉₊ : ℝ)) H) :
    (∑ ρ, ∑ i, ((selection ρ).1 i.succ : ℝ) * Real.log (q i : ℝ)) ≤
      (Fintype.card (PiExponent.InterpolationMatrix.Row K v0 θ
        (fun i => (⌈Real.log (q i : ℝ)⌉₊ : ℝ)) H) : ℝ) * H := by
  calc
    _ ≤ ∑ ρ, H := Finset.sum_le_sum (fun ρ hρ => column_log_cost_le_H q hq hw0 (selection ρ))
    _ = _ := by simp























end MatrixArithmetic

end PiExponent

end OAI

open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic

namespace PiNormality.ClearedMinor

noncomputable section





























/-- Every cheap tag injects into the product of the smaller simplex and the
two finite horizontal coordinates. -/
theorem cheap_card {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (w0 H U : ℝ) :
    (cheap K w w0 H U).card ≤ K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex w U).card := by
  classical
  let f (t : ↥(cheap K w w0 H U)) : Fin K × ↥(labels w U) × Fin (⌊H / w0⌋₊ + 1) :=
    (t.1.1, ⟨t.1.2.1.1, (Finset.mem_filter.mp t.2).2⟩, t.1.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨⟨j,⟨a,ha⟩,l⟩,hx⟩ ⟨⟨j',⟨a',ha'⟩,l'⟩,hy⟩ hh
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl,rfl⟩
    rfl
  have h := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, labels_card, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h







end
end PiNormality.ClearedMinor
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedMinor
open PiNormality.ClearedMinor
theorem solution {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (TaylorDenominator.logConstant * F * m / v0 + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  let I := Row K v0 θ (logWeights q) H
  let R := Fintype.card I
  let B := cheap K (logWeights q) w0 H (A * H)
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let X := ⌈(A * H - H / wmin) / Real.log (b : ℝ)⌉₊
  let E := TaylorDenominator.logConstant * F * m / v0
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hR : 0 < (R : ℝ) := by exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hB : (B.card : ℝ) ≤ η * R := (by exact_mod_cast cheap_card K (logWeights q) w0 H (A * H) :
    (B.card : ℝ) ≤ ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ)).trans hcount
  have he := selectedMinor_log_lower (F := F) p b hb n q hqn hq hw0 selection X B
    (fun t ht => cheap_cost b hb n q hqn hq hmin hwm t ht) hdet
  have hD : Real.log D ≤ H * E := by
    simpa [D, denominator, truncationOrders, E] using
      TaylorDenominator.log_product_le Finset.univ (logWeights q) F v0 H hF hv0 hH.le (fun i _ => hw i)
  have hC := selected_column_log_cost_le q hq hw0 selection
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hX : A * H - H / wmin ≤ (X : ℝ) * Real.log b :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  have hkeep : ((R - B.card : ℕ) : ℝ) ≥ (1 - η) * R := by
    have hdiff : (R : ℝ) - B.card ≤ ((R - B.card : ℕ) : ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : R ≤ (R - B.card) + B.card)
    linarith
  have hkeep' : ((R - B.card : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le _ _
  have hLX := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (R - B.card) : (0 : ℝ) ≤ _)
  have hAX := mul_le_mul_of_nonneg_right hkeep (mul_nonneg hA hH.le)
  have hMX := mul_le_mul_of_nonneg_right hkeep' (div_nonneg hH.le hmin.le)
  have hDX := mul_le_mul_of_nonneg_left hD hR.le
  change (((R - B.card) * X : ℕ) : ℝ) * Real.log b - (R : ℝ) * Real.log D -
    columnCost q selection ≤ _ at he
  rw [Nat.cast_mul] at he
  apply (le_div_iff₀ (mul_pos hR hH)).mpr
  change (-1 + (1 - η) * A - (E + 1 / wmin)) * ((R : ℝ) * H) ≤ _
  change columnCost q selection ≤ (R : ℝ) * H at hC
  ring_nf at he hLX hAX hMX hDX hC ⊢
  linarith only [he, hLX, hAX, hMX, hDX, hC]
