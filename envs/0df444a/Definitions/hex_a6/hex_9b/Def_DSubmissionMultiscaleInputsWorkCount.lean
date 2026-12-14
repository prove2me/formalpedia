-- Prove2me | Definitions.hex_a6.hex_9b.Def_DSubmissionMultiscaleInputsWorkCount
-- name    : DSubmissionMultiscaleInputsWorkCount
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:33:03.357176+00:00
-- url     : https://prove2.me/theorems/a69beed0-0d63-59e4-bbfe-075d8b1244c3
-- title:
--   D module Submission.Multiscale.InputsWorkCount
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_15.hex_1a.Def_DSubmissionMultiscaleInputsWeight
import Definitions.hex_cc.hex_71.Def_DSubmissionMultiscaleKeyFacts3
import Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_43.hex_0d.Def_DSubmissionMultiscaleEndpointPlain2
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_7d.hex_86.Def_DSubmissionAdaptiveEnvelopeLocalKernel

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Plan-size counting for the bank work bound (`Inputs.bank_work_le`)

Sharp(ish) counts of the plan tables that enter `Shape.boundaryWork`:

* `egressFold_inc_le`: the fold of egress level `i+1` has exactly one incidence per child,
  so at most `|level (i+1)|` incidences.
* `freeDirectory_inc_le`: per egress leaf `(w, states)` the realized keys with
  `keyStates σ = states` and `Dst σ w` are determined by `σ.D`, so the directory has at most
  `|level d| · 2^L` incidences.
* `groups_of_label_le`: a label agrees with at most one group `(J, a)` per position set `J`,
  hence at most `2^L` groups. Consequences: `chargedDirectory_inc_le`, `members_sum_le`.
* The free volume `Σ_σ 2^(ell σ)` itself is bounded in `FreeVolume.FV_le_nat`
  (`≤ W · P^(2d) · 3^L`, coset coordinates); `freeVol_gen_le` passes it to any smaller exponent.
* Concrete level sizes: `|level ok j| ≤ W · P^(7d) · 17^L` for `j ≤ d`. -/

namespace Multiscale.InputsWork
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount entries)
open Multiscale.Shape (BState srcOK dstOK)

/-! ## Generic list facts -/

theorem incidence_tab_eq (n : ℕ) (F : ℕ → Tape (ℕ × ℕ)) :
    incidenceCount (Tape.tab n F) = ∑ l ∈ range n, (F l).len := by
  unfold incidenceCount entries
  rw [Tape.len_tab]
  apply sum_congr rfl
  intro l hl
  rw [mem_range] at hl
  simp [Tape.look_tab, hl]

theorem filterMap_length_le {α β γ : Type*} (l : List (α × β)) (g : α × β → Option γ)
    (Q : α → Bool) (h : ∀ x ∈ l, (g x).isSome → Q x.1 = true) :
    (l.filterMap g).length ≤ ((l.map Prod.fst).filter Q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.filterMap_cons, List.map_cons, List.filter_cons]
    rcases hg : g x with _ | c
    · simp only
      split_ifs <;> simp <;> omega
    · have hq := h x List.mem_cons_self (by simp [hg])
      simp [hq]
      omega

theorem length_le_of_injOn {α β : Type*} [Fintype β] (l : List α) (hl : l.Nodup) (φ : α → β)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, φ x = φ y → x = y) : l.length ≤ Fintype.card β := by
  have := (hl.map_on hinj).length_le_card
  rwa [List.length_map] at this

theorem length_le_one {α : Type*} (l : List α) (hl : l.Nodup) (h : ∀ x ∈ l, ∀ y ∈ l, x = y) :
    l.length ≤ 1 := by
  match l, hl, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hl, h =>
    exfalso
    have hab := h a (by simp) b (by simp)
    subst hab
    simp at hl

theorem kids_sum_le (n N : ℕ) (g : ℕ → ℕ) :
    ∑ e ∈ range n, ((List.range N).filter fun c => g c == e).length ≤ N := by
  simp_rw [CountingLabels.length_filter_eq_sum, CountingLabels.list_range_sum]
  rw [Finset.sum_comm]
  calc ∑ c ∈ range N, ∑ e ∈ range n, (if (g c == e) = true then 1 else 0)
      ≤ ∑ _c ∈ range N, 1 := by
        apply sum_le_sum
        intro c _
        simp only [beq_iff_eq]
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = N := by simp

/-! ## The egress fold -/

section Fold
variable {S : Shape} (B : S.Banks)

theorem egressFold_inc_le (i : ℕ) :
    incidenceCount (S.egressFold B i) ≤ (S.level B (dstOK S B) (i + 1)).length := by
  unfold Shape.egressFold
  rw [incidence_tab_eq]
  simp only [Tape.len_tab]
  rw [← Shape.parents_length]
  exact kids_sum_le _ _ _

end Fold

/-! ## The free directory -/

section Free
variable {S : Shape} (B : S.Banks)

theorem key_determined (n : S.Node) (σ τ : S.Key) (hσ : σ ∈ S.keyList B) (hτ : τ ∈ S.keyList B)
    (h1 : S.keyStates σ = n.2 ∧ B.Dst σ n.1) (h2 : S.keyStates τ = n.2 ∧ B.Dst τ n.1)
    (hD : σ.D = τ.D) : σ = τ := by
  have hvσ := Shape.keyList_valid B σ hσ
  have hvτ := Shape.keyList_valid B τ hτ
  have hst : S.keyStates σ = S.keyStates τ := h1.1.trans h2.1.symm
  unfold Shape.keyStates at hst
  have hft := List.map_inj_left.mp hst
  have hc : σ.common = τ.common := by
    funext p
    by_cases hp : p ∈ σ.D
    · rw [hvσ.2 p hp, hvτ.2 p (hD ▸ hp)]
    · rw [← h1.2.1 p hp, ← h2.2.1 p (hD ▸ hp)]
  have hf : σ.form = τ.form := funext fun i => by
    have := hft i (List.mem_finRange i)
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  have hφ : σ.flip = τ.flip := funext fun i => by
    have := hft i (List.mem_finRange i)
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  cases σ
  cases τ
  simp only at hD hc hf hφ
  subst hD hc hf hφ
  rfl

open Classical in
/-- Each egress leaf receives at most `2^L` rectangles. -/
theorem freeDirectory_inc_le :
    incidenceCount (S.freeDirectory B) ≤ (S.level B (dstOK S B) S.d).length * 2 ^ S.L := by
  unfold Shape.freeDirectory
  rw [incidence_tab_eq]
  calc ∑ e ∈ range (S.level B (dstOK S B) S.d).length, _
      ≤ ∑ _e ∈ range (S.level B (dstOK S B) S.d).length, 2 ^ S.L := by
        apply sum_le_sum
        intro e _
        dsimp only
        rw [Tape.len_tab]
        set n := (S.level B (dstOK S B) S.d).getD e (S.labelOf 0, [])
        refine (filterMap_length_le _ _
          (fun σ => decide (S.keyStates σ = n.2 ∧ B.Dst σ n.1)) ?_).trans ?_
        · rintro ⟨σ, k⟩ _ h
          simp only at h ⊢
          split_ifs at h with hc
          · exact decide_eq_true hc
          · simp at h
        · rw [List.zipIdx_map_fst]
          have hnd := (Shape.keyList_nodup B).filter
            (fun σ => decide (S.keyStates σ = n.2 ∧ B.Dst σ n.1))
          have := length_le_of_injOn _ hnd (fun σ => σ.D) (by
            intro x hx y hy hxy
            rw [List.mem_filter] at hx hy
            exact key_determined B n x y hx.1 hy.1 (of_decide_eq_true hx.2)
              (of_decide_eq_true hy.2) hxy)
          simpa [Fintype.card_finset, Fintype.card_fin] using this
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

end Free

/-! ## Charged groups -/

section Charged
variable (S : Shape)

open Classical in
/-- A label agrees with at most `2^L` charged groups. -/
theorem groups_of_label_le (w : S.Label) :
    ((S.chargedGroups).filter fun g => decide (S.Agree g.1 w g.2)).length ≤ 2 ^ S.L := by
  unfold Shape.chargedGroups
  rw [List.filter_flatMap]
  refine (InputsWidth.flatMap_length_le _ _ 1 ?_).trans ?_
  · intro J _
    rw [List.filter_map, List.length_map]
    apply length_le_one
    · exact ((S.labels_nodup_of_code).filter _).filter _
    · intro x hx y hy
      simp only [List.mem_filter, Function.comp, decide_eq_true_eq] at hx hy
      unfold Shape.Agree at hx hy
      funext p
      by_cases hp : p ∈ J
      · rw [← hx.2 p hp, ← hy.2 p hp]
      · rw [hx.1.2 p hp, hy.1.2 p hp]
  · rw [mul_one]
    unfold Shape.chargedSets
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map, List.length_range]

open Classical in
/-- Each label is listed in at most `2^L` charged groups. -/
theorem chargedDirectory_inc_le :
    incidenceCount (S.chargedDirectory) ≤ 2 ^ S.labelBits * 2 ^ S.L := by
  unfold Shape.chargedDirectory
  rw [incidence_tab_eq]
  calc ∑ l ∈ range (2 ^ S.labelBits), _ ≤ ∑ _l ∈ range (2 ^ S.labelBits), 2 ^ S.L := by
        apply sum_le_sum
        intro l _
        dsimp only
        rw [Tape.len_tab]
        refine (filterMap_length_le _ _
          (fun g => decide (S.Agree g.1 (S.labelOf l) g.2)) ?_).trans ?_
        · rintro ⟨g, k⟩ _ h
          simp only at h ⊢
          split_ifs at h with hc
          · unfold Shape.members at hc
            rw [List.mem_filter] at hc
            exact decide_eq_true (of_decide_eq_true hc.2)
          · simp at h
        · rw [List.zipIdx_map_fst]
          exact groups_of_label_le S _
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

open Classical in
/-- The charged groups have at most `W · 2^L` members in total. -/
theorem members_sum_le :
    ((S.chargedGroups).map fun g => (S.members g).length).sum ≤ 2 ^ S.labelBits * 2 ^ S.L := by
  have h1 : ∀ g : Finset (Fin S.L) × S.Label,
      (S.members g).length = ∑ v, (fun g v => if S.Agree g.1 v g.2 then 1 else 0) g v := by
    intro g
    unfold Shape.members
    rw [CountingLabels.length_filter_eq_sum, CountingLabels.labels_sum]
    simp
  rw [List.map_congr_left (fun g _ => h1 g)]
  rw [← CountingLabels.sum_list_comm]
  calc ∑ v, ((S.chargedGroups).map fun g => if S.Agree g.1 v g.2 then 1 else 0).sum
      ≤ ∑ _v : S.Label, 2 ^ S.L := by
        apply sum_le_sum
        intro v _
        have := groups_of_label_le S v
        rw [CountingLabels.length_filter_eq_sum] at this
        simpa using this
    _ = _ := by rw [sum_const, card_univ, CountingLabels.card_label, smul_eq_mul]

theorem chargedGroups_le : (S.chargedGroups).length ≤ 2 ^ S.labelBits * 2 ^ S.L := by
  rw [Nat.mul_comm]; exact InputsWidth.chargedGroups_length_le S

end Charged

/-! ## The free volume -/

section FreeVol
variable {S : Shape} (B : S.Banks)

theorem key_ext (σ τ : S.Key) (hD : σ.D = τ.D) (hc : σ.common = τ.common) (hf : σ.form = τ.form)
    (hφ : σ.flip = τ.flip) : σ = τ := by
  cases σ; cases τ; simp only at hD hc hf hφ; subst hD hc hf hφ; rfl

theorem card_block_inter (D : Finset (Fin S.L)) :
    ∑ i : Fin S.d, (D ∩ S.block i).card = D.card := by
  rw [card_eq_sum_card_fiberwise (f := fun p => (⟨S.blk p, S.blk_lt p⟩ : Fin S.d))
    (t := univ) (fun p _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  congr 1
  ext p
  simp only [mem_inter, Shape.block, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Fin.ext h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]⟩

/-- The free volume is monotone in the exponent. -/
theorem freeVol_gen_le (e : S.Key → ℕ) (he : ∀ σ ∈ S.keyList B, e σ ≤ S.ell σ) :
    ((S.keyList B).map fun σ => 2 ^ e σ).sum ≤ ((S.keyList B).map fun σ => 2 ^ S.ell σ).sum :=
  List.sum_le_sum fun σ hσ => Nat.pow_le_pow_right (by norm_num) (he σ hσ)

end FreeVol

end Multiscale.InputsWork


