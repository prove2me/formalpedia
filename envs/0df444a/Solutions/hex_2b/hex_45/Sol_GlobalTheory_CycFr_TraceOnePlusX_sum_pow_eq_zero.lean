-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.sum_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:19.726515+00:00
-- url     : https://prove2.me/submissions/376a8a5a-0ef0-4b28-9ea3-d5db371a1358

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_63.hex_73.Thm_GlobalTheory_CycFr_TraceOnePlusX_mem_of_torsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) (i : ℕ) (hi : i ≠ 0) (hi2 : i < l - 1) :
    ∑ δ ∈ D, (δ : ℤ_[l]) ^ i = 0 := by
  classical
  let G : Subgroup ℤ_[l]ˣ := CommGroup.torsion ℤ_[l]ˣ
  have hG : ∀ x, x ∈ D ↔ x ∈ G := fun x => ⟨hD x, mem_of_torsion D hl hc hD x⟩
  letI : Fintype G := Fintype.ofFinset D (fun x => hG x)
  have hcard : Fintype.card G = D.card := Fintype.card_of_subtype D hG
  rw [Finset.sum_subtype D hG (F := inferInstance) (fun δ : ℤ_[l]ˣ => (δ : ℤ_[l]) ^ i)]
  exact FiniteField.sum_subgroup_pow_eq_zero hi (by omega)
end GlobalTheory.CycFr.TraceOnePlusX
