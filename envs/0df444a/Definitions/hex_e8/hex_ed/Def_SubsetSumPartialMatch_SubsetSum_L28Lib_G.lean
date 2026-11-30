-- Prove2me | Definitions.hex_e8.hex_ed.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_G
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:32:07.874228+00:00
-- url     : https://prove2.me/theorems/e8edeb34-1d2d-50a3-9028-624af57dd60d
-- title:
--   L28 library G: locating and printing the solution
-- statement:
--   Scanning the right strings of the found key bucket for a partner of the left record isolated by bisection, using the pairwise-sum loop to test that the two records add up to a $0/1$ vector, and writing the output $1, a+b$ to the output frame. Proves the triple of the whole solution-printing block.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_62.hex_6e.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_F

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

abbrev rOB := 82
abbrev rRA := 83
abbrev rRB := 84
abbrev rFB := 85
abbrev rJ := 86
abbrev rJR := 87
abbrev rRB0 := 88
abbrev rLB0 := 89
abbrev rFA := 90

theorem sq_nonneg' (s : ℤ) : 0 ≤ s * (s - 1) := by
  rcases le_or_gt s 0 with h | h <;> nlinarith

theorem sq1_nonneg (σ : St) (b1 b2 u : ℕ) : 0 ≤ sq1 σ b1 b2 u := sq_nonneg' _

theorem sq1_le (σ : St) (b1 b2 u : ℕ) (h1 : |σ 2 (b1 + u)| ≤ 1) (h2 : |σ 2 (b2 + u)| ≤ 1) :
    sq1 σ b1 b2 u ≤ 6 := by
  unfold sq1
  rw [abs_le] at h1 h2
  nlinarith

theorem sq1_eq_zero (σ : St) (b1 b2 u : ℕ) :
    sq1 σ b1 b2 u = 0 ↔ σ 2 (b1 + u) + σ 2 (b2 + u) = 0 ∨ σ 2 (b1 + u) + σ 2 (b2 + u) = 1 := by
  unfold sq1; rw [mul_eq_zero, sub_eq_zero]

def Bin (σ : St) (b1 b2 m : ℕ) : Prop := ∀ u < m, sq1 σ b1 b2 u = 0

theorem sum_sq1_nonneg (σ : St) (b1 b2 m : ℕ) : 0 ≤ ∑ u ∈ Finset.range m, sq1 σ b1 b2 u :=
  Finset.sum_nonneg fun u _ => sq1_nonneg σ b1 b2 u

theorem sum_sq1_le (σ : St) (b1 b2 m t : ℕ) (ht : t ≤ m)
    (h : ∀ u < m, |σ 2 (b1 + u)| ≤ 1 ∧ |σ 2 (b2 + u)| ≤ 1) :
    ∑ u ∈ Finset.range t, sq1 σ b1 b2 u ≤ 6 * t := by
  have : ∑ u ∈ Finset.range t, sq1 σ b1 b2 u ≤ ∑ u ∈ Finset.range t, (6 : ℤ) :=
    Finset.sum_le_sum fun u hu => sq1_le σ b1 b2 u (h u (by simp at hu; omega)).1
      (h u (by simp at hu; omega)).2
  simpa [mul_comm] using this

theorem bin_iff (σ : St) (b1 b2 m : ℕ) :
    ∑ u ∈ Finset.range m, sq1 σ b1 b2 u ≤ 0 ↔ Bin σ b1 b2 m := by
  constructor
  · intro h u hu
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq1_nonneg σ b1 b2 u)).1
      (le_antisymm h (sum_sq1_nonneg σ b1 b2 m))
    exact h0 u (Finset.mem_range.2 hu)
  · intro h
    rw [Finset.sum_eq_zero fun u hu => h u (Finset.mem_range.1 hu)]

theorem Bin_congr {σ σ' : St} (h : σ 2 = σ' 2) (b1 b2 m : ℕ) : Bin σ b1 b2 m ↔ Bin σ' b1 b2 m := by
  unfold Bin sq1; rw [h]

section Out
variable {K : ℕ} {low : ℕ → ℤ}

theorem VT_sumLoopS (Wb V : ℕ) (σ₁ : St) (b1 b2 wt wp m : ℕ)
    (e1 : σ₁ 1 rTI = 2) (e2 : σ₁ 1 rBASE = b1) (e3 : σ₁ 1 rBASE2 = b2) (e4 : σ₁ 1 rWT = wt)
    (e5 : σ₁ 1 rWP = wp) (e6 : σ₁ 1 rT = 0) (e7 : σ₁ 1 rTR = m) (e8 : σ₁ 1 rONE = 1)
    (e9 : σ₁ 1 rACC = 0) (hK : 2 < K) (hwK : wt < K) (hw1 : wt ≠ 1) (hw2 : wt ≠ 2)
    (hX : ∀ u < m, |σ₁ 2 (b1 + u)| ≤ 1 ∧ |σ₁ 2 (b2 + u)| ≤ 1)
    (v1 : b1 + m ≤ V) (v2 : b2 + m ≤ V) (v3 : wp + m ≤ V) (v4 : 6 * m + 6 ≤ V) (v5 : wt ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) :
    VT K low sumLoop (fun σ => σ = σ₁)
      (fun _ σ' => Agr (sumF σ₁ wt wp b1 b2 m) σ' [rA, rX, rY, rACC, rT, rTR] ∧
        σ' 1 rACC = ∑ u ∈ Finset.range m, sq1 σ₁ b1 b2 u)
      (fun _ => m * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  have wl : ∀ x : ℤ, |x| ≤ V → wordLen x ≤ Wb := fun x h => wl_le (by
    rw [abs_le] at h; omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wl _ (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast h)
  refine VT_last (VT_sumLoop (K := K) (low := low) Wb b1 b2 wt wp m) ⟨e1, e2, e3, e4, e5, e6, e7,
    e8, hK, hwK, hw1, hw2, wl _ (by norm_num; omega), wn _ (by omega), wn _ (by omega),
    wn _ v5, wn _ (by omega), wn _ (by omega), wl _ (by norm_num; omega),
    fun t ht => ⟨wn _ (by omega), wn _ (by omega), wn _ (by omega), ?_⟩,
    fun t ht => ?_⟩ (fun σ' h => ?_)
  · rw [e9, zero_add]
    have h1 := sum_sq1_nonneg σ₁ b1 b2 t
    have h2 := sum_sq1_le σ₁ b1 b2 m t ht hX
    exact wl _ (by rw [abs_of_nonneg h1]; push_cast at h2 ⊢; omega)
  · obtain ⟨a1, a2⟩ := hX t ht
    have s0 := sq1_nonneg σ₁ b1 b2 t
    have s6 := sq1_le σ₁ b1 b2 t a1 a2
    rw [abs_le] at a1 a2
    refine ⟨wl _ (by rw [abs_le]; omega), wl _ (by rw [abs_le]; omega),
      wl _ (by rw [abs_le]; omega), wl _ (by rw [abs_le]; omega),
      wl _ (by rw [abs_le]; omega)⟩
  · rw [e9, zero_add] at h; exact h

def fa : List Op := [.mul rTMPc rFK rL, .add rTMPc rTMPc rBL, .set rTMPd 12, .rd rFA rTMPd rTMPc,
  .mul rRA rFA rN, .add rRA rRA rLB0, .set rTMPd 11, .rd rJR rTMPd rFK, .set rJ 0, .set rFB 0,
  .set rRB 0]
def fb1 : List Op := [.mul rTMPc rFK rL, .add rTMPc rTMPc rJ, .set rTMPd 13, .rd rOB rTMPd rTMPc,
  .mul rBASE2 rOB rN, .add rBASE2 rBASE2 rRB0, .add rBASE rRA rZERO, .set rWT 14, .set rWP 0,
  .set rT 0, .add rTR rN rZERO, .set rACC 0]
def fb2 : List Op := [.add rRB rBASE2 rZERO, .set rFB 1]
def fbBody : Block := opsB fb1 ;; sumLoop ;; vIte rACC Block.skip (opsB fb2)
def findLoop : Block := vFor rJ rJR rONE fbBody

abbrev Efb : List ℕ := [rTMPc, rTMPd, rOB, rBASE, rBASE2, rWT, rWP, rT, rTR, rACC, rA, rX, rY, rRB,
  rFB, rJ, rJR]

def FBI (σ₀ : St) (ra rb0 n : ℕ) (ob : ℕ → ℕ) (k : ℕ) (σ : St) : Prop :=
  (∀ t i, t ≠ 1 → t ≠ 14 → σ t i = σ₀ t i) ∧ (∀ r, r ∉ Efb → σ 1 r = σ₀ 1 r) ∧
  (σ 1 rFB = 0 ∨ σ 1 rFB = 1) ∧
  (σ 1 rFB = 1 → ∃ j < k, σ 1 rRB = rb0 + ob j * n ∧ Bin σ₀ ra (rb0 + ob j * n) n) ∧
  ((∃ j < k, Bin σ₀ ra (rb0 + ob j * n) n) → σ 1 rFB = 1)

theorem FBI_upd {σ₀ σ : St} {ra rb0 n k : ℕ} {ob : ℕ → ℕ} {r : ℕ} (hr : r = rJ ∨ r = rJR) (v : ℤ)
    (h : FBI σ₀ ra rb0 n ob k σ) : FBI σ₀ ra rb0 n ob k (vupd σ 1 r v) := by
  obtain ⟨G1, G2, G3, G4, G5⟩ := h
  have rr : ∀ x, x ≠ r → vupd σ 1 r v 1 x = σ 1 x := fun x hx => vupd_reg_ne _ _ _ _ hx
  have n1 : rFB ≠ r := by rcases hr with rfl | rfl <;> decide
  have n2 : rRB ≠ r := by rcases hr with rfl | rfl <;> decide
  refine ⟨fun t i ht h14 => by rw [vupd_ne_t _ _ _ _ _ _ ht]; exact G1 t i ht h14,
    fun x hx => ?_, by rw [rr _ n1]; exact G3, by rw [rr _ n1, rr _ n2]; exact G4,
    by rw [rr _ n1]; exact G5⟩
  have : x ≠ r := by rintro rfl; rcases hr with rfl | rfl <;> exact hx (by decide)
  rw [rr _ this]; exact G2 x hx

theorem toNat_lin (a b c : ℕ) : ((a : ℤ) * b + c).toNat = a * b + c := by
  rw [show ((a : ℤ) * b + c) = ((a * b + c : ℕ) : ℤ) by push_cast; ring]; exact Int.toNat_natCast _

set_option maxHeartbeats 4000000 in
theorem VT_findLoop (Wb V : ℕ) (σ₀ : St) (n ra rb0 cb fk L : ℕ) (ob : ℕ → ℕ)
    (e0 : σ₀ 1 rJ = 0) (eR : σ₀ 1 rJR = cb) (eO : σ₀ 1 rONE = 1) (eZ : σ₀ 1 rZERO = 0)
    (eTI : σ₀ 1 rTI = 2) (eFK : σ₀ 1 rFK = fk) (eL : σ₀ 1 rL = L) (eN : σ₀ 1 rN = n)
    (eRA : σ₀ 1 rRA = ra) (eRB0 : σ₀ 1 rRB0 = rb0) (eFB : σ₀ 1 rFB = 0) (hK : 14 < K)
    (hob : ∀ j < cb, σ₀ 13 (fk * L + j) = ob j)
    (hX : ∀ u < n, |σ₀ 2 (ra + u)| ≤ 1)
    (hY : ∀ j < cb, ∀ u < n, |σ₀ 2 (rb0 + ob j * n + u)| ≤ 1)
    (v1 : fk * L + cb ≤ V) (v2 : ra + n ≤ V) (v3 : ∀ j < cb, rb0 + ob j * n + n ≤ V)
    (v4 : 6 * n + 20 ≤ V) (v5 : cb ≤ V) (v6 : fk ≤ V) (v7 : L ≤ V) (v8 : ∀ j < cb, ob j ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) :
    VT K low findLoop (fun σ => σ = σ₀)
      (fun _ σ' => FBI σ₀ ra rb0 n ob cb σ' ∧ σ' 1 rJ = cb ∧ σ' 1 rJR = 0 ∧ σ' 1 rONE = 1)
      (fun _ => cb * ((12 * U K Wb + (n * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (U K Wb + 2 * U K Wb)) + oFor K Wb) + 2 * oFor K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have wl : ∀ x : ℤ, 0 ≤ x → x ≤ V → wordLen x ≤ Wb := fun x h0 h1 => wl_le (by omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wl _ (by positivity)
    (by exact_mod_cast h)
  unfold findLoop
  refine (VT_for (rt := rJ) (rr := rJR) (r1 := rONE) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) cb Wb
    (fun σs k σ => σs 1 rJ = 0 ∧ FBI σ₀ ra rb0 n ob k σ)
    (12 * U K Wb + (n * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + (U K Wb + 2 * U K Wb))
    (by positivity) ?_ ?_).conseq ?_ ?_ ?_
  · rintro σs k σ v w ⟨a, b⟩
    exact ⟨a, FBI_upd (Or.inr rfl) w (FBI_upd (Or.inl rfl) v b)⟩
  · intro σs k hk
    refine VT_pt ?_
    rintro σ ⟨⟨hs, G⟩, eRk, eJk, eOk⟩
    have G' := G
    obtain ⟨G1, G2, G3, G4, G5⟩ := G
    have eJ : σ 1 rJ = k := by rw [eJk, hs]; simp
    have gr : ∀ r, r ∉ Efb → σ 1 r = σ₀ 1 r := G2
    have hobk := hob k hk
    have hv3 := v3 k hk
    have w0 : wordLen (0 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
    have w13 : wordLen (13 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
    have w14 : wordLen (14 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
    have w1 : wordLen (1 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
    have wfk : wordLen (fk : ℤ) ≤ Wb := wn _ v6
    have wk : wordLen (k : ℤ) ≤ Wb := wn _ (by omega)
    have wL : wordLen (L : ℤ) ≤ Wb := wn _ v7
    have wn' : wordLen (n : ℤ) ≤ Wb := wn _ (by omega)
    have wra : wordLen (ra : ℤ) ≤ Wb := wn _ (by omega)
    have wrb0 : wordLen (rb0 : ℤ) ≤ Wb := wn _ (by omega)
    have wobk : wordLen ((ob k : ℕ) : ℤ) ≤ Wb := wn _ (v8 k hk)
    have wfl : wordLen ((fk : ℤ) * L) ≤ Wb := by
      have := wn (fk * L) (by omega); push_cast at this; exact this
    have wflk : wordLen ((fk : ℤ) * L + k) ≤ Wb := by
      have := wn (fk * L + k) (by omega); push_cast at this; exact this
    have wobn : wordLen (((ob k : ℕ) : ℤ) * n) ≤ Wb := by
      have := wn (ob k * n) (by omega); push_cast at this; exact this
    have h13 : σ 13 (fk * L + k) = ob k := by
      rw [G1 13 _ (by norm_num) (by norm_num), hobk]
    have nn : (0 : ℤ) ≤ (fk : ℤ) * L + k := by positivity
    refine VT.costc (c := ((fb1.length : ℕ) : ℝ) * U K Wb + ((n * (10 * U K Wb + oFor K Wb) +
      2 * oFor K Wb) + (U K Wb + 2 * U K Wb))) ?_ (le_of_eq (by simp [fb1]; ring))
    refine VT_stepG (VT_ops (K := K) (low := low) Wb fb1 (by unfold fb1; decide)) ?_
      (fun σ1 hσ1 => ?_)
    · simp only [fb1, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [gr rFK (by decide), gr rL (by decide), gr rN (by decide), gr rRA (by decide),
        gr rRB0 (by decide), gr rZERO (by decide), eFK, eL, eN, eRA, eRB0, eZ, eJ, toNat_lin, h13]
      and_intros
      all_goals first | assumption | omega
    have f1 : ∀ t, t ≠ 1 → σ1 t = σ t := fun t ht => funext fun i => by
      rw [hσ1]; exact runOps_frame low fb1 (by unfold fb1; decide) σ ht i
    have r1 : ∀ r, r ∉ [rTMPc, rTMPd, rOB, rBASE2, rBASE, rWT, rWP, rT, rTR, rACC] →
        σ1 1 r = σ 1 r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hσ1]; simp only [fb1, runOps, Op.sem, vupd_apply]; simp [hr]
    have q : ∀ r, σ1 1 r = (runOps low fb1 σ) 1 r := fun r => by rw [hσ1]
    have s2 : σ1 1 rTI = 2 := by rw [r1 rTI (by decide), gr rTI (by decide), eTI]
    have s3 : σ1 1 rBASE = ra := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]
      norm_num [gr rRA (by decide), gr rZERO (by decide), eRA, eZ]
    have s4 : σ1 1 rBASE2 = ((rb0 + ob k * n : ℕ) : ℤ) := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]
      norm_num [gr rFK (by decide), gr rL (by decide), gr rN (by decide), gr rRB0 (by decide),
        eFK, eL, eN, eRB0, eJ, toNat_lin, h13]; ring
    have s5 : σ1 1 rWT = 14 := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]; norm_num
    have s6 : σ1 1 rWP = 0 := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]; norm_num
    have s7 : σ1 1 rT = 0 := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]; norm_num
    have s8 : σ1 1 rTR = n := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]
      norm_num [gr rN (by decide), gr rZERO (by decide), eN, eZ]
    have s9 : σ1 1 rACC = 0 := by
      rw [q]; simp only [fb1, runOps, Op.sem, vupd_apply]; norm_num
    have s10 : σ1 1 rONE = 1 := by rw [r1 rONE (by decide), gr rONE (by decide), eO]
    have c2 : σ1 2 = σ₀ 2 := funext fun i => by rw [f1 2 (by norm_num), G1 2 i (by norm_num) (by norm_num)]
    have hXY : ∀ u < n, |σ1 2 (ra + u)| ≤ 1 ∧ |σ1 2 (rb0 + ob k * n + u)| ≤ 1 := fun u hu => by
      rw [c2]; exact ⟨hX u hu, hY k hk u hu⟩
    have hbin : Bin σ1 ra (rb0 + ob k * n) n ↔ Bin σ₀ ra (rb0 + ob k * n) n := Bin_congr c2 _ _ _
    refine VT_stepG (VT_sumLoopS (K := K) (low := low) Wb V σ1 ra (rb0 + ob k * n) 14 0 n
      s2 s3 s4 s5 s6 s7 s8 s10 s9 (by omega) hK (by norm_num) (by norm_num) hXY (by omega)
      (by omega) (by omega) (by omega) (by omega) hVW) rfl (fun σ2 h2 => ?_)
    obtain ⟨hA2, hacc⟩ := h2
    have f2 : ∀ t i, t ≠ 1 → t ≠ 14 → σ2 t i = σ t i := fun t i h1 h14 => by
      rw [hA2 t i (fun h => absurd h h1), sumF_ne _ _ _ _ _ _ _ h14, f1 t h1]
    have r2 : ∀ r, r ∉ Efb → σ2 1 r = σ 1 r := fun r hr => by
      have a1 : r ∉ [rA, rX, rY, rACC, rT, rTR] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h <;> simp [h])
      have a2 : r ∉ [rTMPc, rTMPd, rOB, rBASE2, rBASE, rWT, rWP, rT, rTR, rACC] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h])
      rw [hA2 1 r (fun _ => a1), sumF_ne _ _ _ _ _ _ _ (by norm_num), r1 r a2]
    have hacc0 : 0 ≤ σ2 1 rACC := by rw [hacc]; exact sum_sq1_nonneg _ _ _ _
    have waccV : σ2 1 rACC ≤ V := by
      rw [hacc]; have := sum_sq1_le σ1 ra (rb0 + ob k * n) n n le_rfl hXY; push_cast at this; omega
    have ekeep : ∀ σ3 : St, (∀ r, r ∉ Efb → σ3 1 r = σ2 1 r) → (∀ t i, t ≠ 1 → σ3 t i = σ2 t i) →
        (∀ r, r ∉ Efb → σ3 1 r = σ₀ 1 r) ∧ ∀ t i, t ≠ 1 → t ≠ 14 → σ3 t i = σ₀ t i := by
      intro σ3 h1 h2
      exact ⟨fun r hr => by rw [h1 r hr, r2 r hr, G2 r hr],
        fun t i ht h14 => by rw [h2 t i ht, f2 t i ht h14, G1 t i ht h14]⟩
    have eRB2 : σ2 1 rRB = σ 1 rRB := by
      rw [hA2 1 rRB (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num),
        r1 rRB (by decide)]
    have eFB2 : σ2 1 rFB = σ 1 rFB := by
      rw [hA2 1 rFB (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num),
        r1 rFB (by decide)]
    have eJ2 : σ2 1 rJ = σ 1 rJ := by
      rw [hA2 1 rJ (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num),
        r1 rJ (by decide)]
    have eJR2 : σ2 1 rJR = σ 1 rJR := by
      rw [hA2 1 rJR (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num),
        r1 rJR (by decide)]
    have eO2 : σ2 1 rONE = 1 := by rw [r2 rONE (by decide), gr rONE (by decide), eO]
    have eB2 : σ2 1 rBASE2 = ((rb0 + ob k * n : ℕ) : ℤ) := by
      rw [hA2 1 rBASE2 (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num), s4]
    have eZ2 : σ2 1 rZERO = 0 := by rw [r2 rZERO (by decide), gr rZERO (by decide), eZ]
    refine VT_iteC Wb (r := rACC) (by norm_num) ?_ ?_ (fun σ' e => by
      rw [e]; exact wl _ hacc0 waccV)
    · refine VT_pt (fun σ' ⟨e, hpos⟩ => ?_)
      subst σ'
      refine VT.costc (c := 0) ?_ (by linarith)
      refine VT_done ?_
      obtain ⟨k1, k2⟩ := ekeep σ2 (fun _ _ => rfl) (fun _ _ _ => rfl)
      refine ⟨⟨hs, k2, k1, by rw [eFB2]; exact G3, fun h => ?_, fun ⟨j, hj, hb⟩ => ?_⟩,
        eJR2, eJ2, eO2⟩
      · rw [eFB2] at h; obtain ⟨j, hj, h1, h2⟩ := G4 h
        exact ⟨j, by omega, by rw [eRB2]; exact h1, h2⟩
      · rw [eFB2]
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact G5 ⟨j, hjk, hb⟩
        · have : j = k := by omega
          rw [this] at hb
          have := (bin_iff σ1 ra (rb0 + ob k * n) n).2 (hbin.2 hb)
          rw [hacc] at hpos; exact absurd this (not_le.2 hpos)
    · refine VT_pt (fun σ' ⟨e, hneg⟩ => ?_)
      subst σ'
      refine VT.costc (c := ((fb2.length : ℕ) : ℝ) * U K Wb) ?_ (by simp [fb2] <;> linarith)
      refine VT_last (VT_ops (K := K) (low := low) Wb fb2 (by unfold fb2; decide)) ?_
        (fun σ3 hσ3 => ?_)
      · simp only [fb2, okOps, Op.ok, Op.sem, vupd_apply]
        have := wn (rb0 + ob k * n) (by omega); push_cast at this
        norm_num [eB2, eZ2]
        and_intros
        all_goals first | assumption | omega | (norm_num at w0 w1 ⊢; omega)
      have k3 : ∀ r, r ∉ Efb → σ3 1 r = σ2 1 r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hσ3]; simp only [fb2, runOps, Op.sem, vupd_apply]; simp [hr]
      have k4 : ∀ t i, t ≠ 1 → σ3 t i = σ2 t i := fun t i ht => by
        rw [hσ3]; exact runOps_frame low fb2 (by unfold fb2; decide) σ2 ht i
      obtain ⟨k1, k2⟩ := ekeep σ3 k3 k4
      have t1 : σ3 1 rFB = 1 := by rw [hσ3]; simp only [fb2, runOps, Op.sem, vupd_apply]; norm_num
      have t2 : σ3 1 rRB = ((rb0 + ob k * n : ℕ) : ℤ) := by
        rw [hσ3]; simp only [fb2, runOps, Op.sem, vupd_apply]; norm_num [eB2, eZ2]
      have t3 : ∀ r, r ≠ rRB → r ≠ rFB → σ3 1 r = σ2 1 r := fun r h1 h2 => by
        rw [hσ3]; simp only [fb2, runOps, Op.sem, vupd_apply]; simp [h1, h2]
      have hb : Bin σ₀ ra (rb0 + ob k * n) n := hbin.1 ((bin_iff σ1 _ _ n).1 (by rw [← hacc]; exact hneg))
      refine ⟨⟨hs, k2, k1, Or.inr t1, fun _ => ⟨k, by omega, by rw [t2]; push_cast; ring, hb⟩,
        fun _ => t1⟩, by rw [t3 rJR (by decide) (by decide), eJR2],
        by rw [t3 rJ (by decide) (by decide), eJ2], by rw [t3 rONE (by decide) (by decide), eO2]⟩
  · rintro σ rfl
    refine ⟨⟨e0, fun t i _ _ => rfl, fun r _ => rfl, Or.inl eFB, fun h => by rw [eFB] at h; simp at h,
      fun ⟨j, hj, _⟩ => absurd hj (by omega)⟩, eR, eO, by rw [e0],
      by rw [e0, zero_add]; exact wn _ v5, wn _ v5⟩
  · rintro σ σ' rfl ⟨⟨-, hG⟩, h1, h2, h3⟩
    exact ⟨hG, by rw [h2, e0]; simp, h1, h3⟩
  · intro _ _; exact le_rfl

def bs : List Op := [.set rBL 0, .set rTMPd 10, .rd rBH rTMPd rFK, .set rBT 0, .add rBTR rM3 rM3]
def oy : List Op := [.add rTMPc rN rONE, .wr rZERO rZERO rTMPc, .wr rZERO rONE rONE,
  .add rBASE rRA rZERO, .add rBASE2 rRB rZERO, .set rWT 0, .set rWP 2, .set rT 0,
  .add rTR rN rZERO, .set rACC 0]
def onO : List Op := [.wr rZERO rZERO rONE, .wr rZERO rONE rZERO]
def yesB (Q : Program) : Block := opsB bs ;; bisLoop Q ;; opsB fa ;; findLoop ;; opsB oy ;; sumLoop

def yesCost (K Wb m3 ca cb n2 n : ℕ) (Tmax : ℝ) : ℝ :=
  5 * U K Wb + (((m3 + m3 : ℕ) : ℝ) * ((11 * U K Wb + mkCost K Wb ca cb n2 Tmax) + oFor K Wb) +
    2 * oFor K Wb) + (11 * U K Wb + ((cb * ((12 * U K Wb + (n * (10 * U K Wb + oFor K Wb) +
    2 * oFor K Wb) + (U K Wb + 2 * U K Wb)) + oFor K Wb) + 2 * oFor K Wb) +
    (10 * U K Wb + (n * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb))))

set_option maxHeartbeats 8000000 in
theorem VT_yes {Q : Program} (hQ : Deterministic Q) (Wb V : ℕ) (σ₀ : St)
    (NF0 m3 ky ca cb n2 L n lb0 rb0 : ℕ) (oa ob : ℕ → ℕ) (Tmax : ℝ) (hTm : 0 ≤ Tmax)
    (eFK : σ₀ 1 rFK = ky) (eM3 : σ₀ 1 rM3 = m3) (eN : σ₀ 1 rN = n) (eL : σ₀ 1 rL = L)
    (eLB0 : σ₀ 1 rLB0 = lb0) (eRB0 : σ₀ 1 rRB0 = rb0) (eNF : σ₀ 1 rNF = NF0)
    (eO : σ₀ 1 rONE = 1) (eZ : σ₀ 1 rZERO = 0) (eTI : σ₀ 1 rTI = 2) (eTH : σ₀ 1 rTHREE = 3)
    (eN2 : σ₀ 1 rN2 = n2)
    (hN : 20 ≤ NF0) (hK : NF0 + (m3 + m3) < K) (hfz : ∀ t i, NF0 ≤ t → σ₀ t i = 0)
    (hca : σ₀ 10 ky = ca) (hcb : σ₀ 11 ky = cb) (hcaT : ca ≤ 2 ^ (m3 + m3))
    (hoa : ∀ j < ca, σ₀ 12 (ky * L + j) = oa j) (hob : ∀ j < cb, σ₀ 13 (ky * L + j) = ob j)
    (hAc : ∀ u < ca * n2, σ₀ 8 (ky * L + u) = 0 ∨ σ₀ 8 (ky * L + u) = 1)
    (hBc : ∀ u < cb * n2, σ₀ 9 (ky * L + u) = 0 ∨ σ₀ 9 (ky * L + u) = 1 ∨ σ₀ 9 (ky * L + u) = 2)
    (s1 : ca * n2 ≤ L) (s2 : cb * n2 ≤ L) (s3 : ca ≤ L) (s4 : cb ≤ L) (s5 : ky ≤ V)
    (s6 : ky * L + L ≤ V)
    (hn2L : n2 ≤ L) (hV2 : 4 + 2 * L ≤ V) (hV3 : NF0 + (m3 + m3) + 1 ≤ V) (hV4 : 11 ≤ V)
    (hV5 : 6 * n + 20 ≤ V) (hV6 : lb0 ≤ V) (hV7 : rb0 ≤ V) (hV8 : m3 + m3 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPM : ∀ lo hi, lo ≤ hi → hi ≤ ca → Outputs Q blankTape
        (pmWords (Aof σ₀ (ky * L + lo * n2) n2 (hi - lo)) (Bof σ₀ (ky * L) n2 cb))
        (decisionWords (Mt σ₀ ky lo hi cb n2 L)) ∧
      CostWithin Q blankTape
        (pmWords (Aof σ₀ (ky * L + lo * n2) n2 (hi - lo)) (Bof σ₀ (ky * L) n2 cb)) Tmax)
    (hM : Mt σ₀ ky 0 ca cb n2 L)
    (hLink : ∀ lo < ca, Mt σ₀ ky lo (lo + 1) cb n2 L →
      ∃ j < cb, Bin σ₀ (lb0 + oa lo * n) (rb0 + ob j * n) n)
    (hXA : ∀ j < ca, ∀ u < n, |σ₀ 2 (lb0 + oa j * n + u)| ≤ 1)
    (hXB : ∀ j < cb, ∀ u < n, |σ₀ 2 (rb0 + ob j * n + u)| ≤ 1)
    (vA : ∀ j < ca, lb0 + oa j * n + n ≤ V ∧ oa j ≤ V)
    (vB : ∀ j < cb, rb0 + ob j * n + n ≤ V ∧ ob j ≤ V) :
    VT K low (yesB Q) (fun σ => σ = σ₀)
      (fun _ σ' => σ' 0 0 = n + 1 ∧ σ' 0 1 = 1 ∧ (∀ i, n + 2 ≤ i → σ' 0 i = σ₀ 0 i) ∧
        σ' 1 rN = n ∧ σ' 1 rZERO = 0 ∧
        ∃ lo < ca, ∃ j < cb, Bin σ₀ (lb0 + oa lo * n) (rb0 + ob j * n) n ∧
          ∀ t < n, σ' 0 (2 + t) = σ₀ 2 (lb0 + oa lo * n + t) + σ₀ 2 (rb0 + ob j * n + t))
      (fun _ => yesCost K Wb m3 ca cb n2 n Tmax) := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have wl : ∀ x : ℤ, 0 ≤ x → x ≤ V → wordLen x ≤ Wb := fun x h0 h1 => wl_le (by omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wl _ (by positivity)
    (by exact_mod_cast h)
  have w0 : wordLen (0 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
  have w1 : wordLen (1 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
  have w2 : wordLen (2 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
  have w10 : wordLen (10 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
  have w11 : wordLen (11 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
  have w12 : wordLen (12 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
  have wky : wordLen (ky : ℤ) ≤ Wb := wn _ s5
  have wm3 : wordLen (m3 : ℤ) ≤ Wb := wn _ (by omega)
  have wca : wordLen (ca : ℤ) ≤ Wb := wn _ (by omega)
  have wcb : wordLen (cb : ℤ) ≤ Wb := wn _ (by omega)
  have wL : wordLen (L : ℤ) ≤ Wb := wn _ (by omega)
  have wn' : wordLen (n : ℤ) ≤ Wb := wn _ (by omega)
  have wn1 : wordLen ((n : ℤ) + 1) ≤ Wb := by have := wn (n + 1) (by omega); push_cast at this; exact this
  have wlb : wordLen (lb0 : ℤ) ≤ Wb := wn _ hV6
  have wkl : wordLen ((ky : ℤ) * L) ≤ Wb := by
    have := wn (ky * L) (by omega); push_cast at this; exact this
  have wmm : wordLen ((m3 : ℤ) + m3) ≤ Wb := by
    have := wn (m3 + m3) hV8; push_cast at this; exact this
  have hcaP : 0 < ca := by
    rcases Nat.eq_zero_or_pos ca with h | h
    · rw [h] at hM; exact absurd hM (Mt_empty _ _ _ _ _ _)
    · exact h
  unfold yesB
  refine VT.costc (c := ((bs.length : ℕ) : ℝ) * U K Wb + (((m3 + m3 : ℕ) : ℝ) *
      ((11 * U K Wb + mkCost K Wb ca cb n2 Tmax) + oFor K Wb) + 2 * oFor K Wb +
      (((fa.length : ℕ) : ℝ) * U K Wb + ((cb * ((12 * U K Wb + (n * (10 * U K Wb + oFor K Wb) +
      2 * oFor K Wb) + (U K Wb + 2 * U K Wb)) + oFor K Wb) + 2 * oFor K Wb) +
      (((oy.length : ℕ) : ℝ) * U K Wb + (n * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb)))))) ?_
    (le_of_eq (by simp [bs, fa, oy, yesCost]; ring))

  refine VT_stepG (VT_ops (K := K) (low := low) Wb bs (by unfold bs; decide)) ?_
    (fun σ1 hσ1 => ?_)
  · simp only [bs, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [eFK, eM3, hca]
    and_intros
    all_goals first | assumption | omega | (norm_num at w0 w1 ⊢; omega)
  have f1 : ∀ t, t ≠ 1 → σ1 t = σ₀ t := fun t ht => funext fun i => by
    rw [hσ1]; exact runOps_frame low bs (by unfold bs; decide) σ₀ ht i
  have r1 : ∀ r, r ∉ [rBL, rTMPd, rBH, rBT, rBTR] → σ1 1 r = σ₀ 1 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hσ1]; simp only [bs, runOps, Op.sem, vupd_apply]; simp [hr]
  have q1 : ∀ r, σ1 1 r = (runOps low bs σ₀) 1 r := fun r => by rw [hσ1]
  have c8 : σ1 8 = σ₀ 8 := f1 8 (by norm_num)
  have c9 : σ1 9 = σ₀ 9 := f1 9 (by norm_num)
  have hMt : ∀ lo hi, Mt σ1 ky lo hi cb n2 L ↔ Mt σ₀ ky lo hi cb n2 L := fun lo hi => by
    unfold Mt; rw [Aof_congr c8, Bof_congr c9]
  refine VT_stepG (VT_bisLoop (K := K) (low := low) hQ Wb V σ1 NF0 (m3 + m3) ky ca cb n2 L Tmax hTm
    (by rw [q1]; simp only [bs, runOps, Op.sem, vupd_apply]; norm_num)
    (by rw [q1]; simp only [bs, runOps, Op.sem, vupd_apply]; norm_num [eM3])
    (by rw [r1 _ (by decide), eO]) (by rw [r1 _ (by decide), eZ]) (by rw [r1 _ (by decide), eTI])
    (by rw [r1 _ (by decide), eTH]) (by rw [r1 _ (by decide), eN2]) (by rw [r1 _ (by decide), eL])
    (by rw [r1 _ (by decide), eNF]) (by rw [r1 _ (by decide), eFK]) hN hK
    (fun t i h => by rw [f1 t (by omega)]; exact hfz t i h)
    (by rw [f1 11 (by norm_num), hcb])
    (fun u hu => by rw [c8]; exact hAc u hu) (fun u hu => by rw [c9]; exact hBc u hu)
    s1 s2 s3 s4 s5 s6 hn2L hV2 hV3 hV4 hVW
    (fun lo hi h1 h2 => by
      rw [Aof_congr c8, Bof_congr c9, propext (hMt lo hi)]; exact hPM lo hi h1 h2)
    ⟨0, ca, by rw [q1]; simp only [bs, runOps, Op.sem, vupd_apply]; norm_num,
      by rw [q1]; simp only [bs, runOps, Op.sem, vupd_apply]; norm_num [eFK, hca],
      hcaP, le_rfl, by simpa using hcaT, (hMt 0 ca).2 hM⟩) rfl (fun σ2 h2 => ?_)
  obtain ⟨⟨B1, B2, B3, B4, lo, hi, hlo, hhi, hlh, hhc, hsz, hMb⟩, -, -, eO2⟩ := h2
  have hhi1 : hi = lo + 1 := by simp at hsz; omega
  subst hhi1
  have hMlo : Mt σ₀ ky lo (lo + 1) cb n2 L := (hMt _ _).1 hMb
  obtain ⟨jB, hjB, hbinB⟩ := hLink lo hhc hMlo
  have g2 : ∀ r, r ∉ Ebis → r ∉ [rBL, rTMPd, rBH, rBT, rBTR] → σ2 1 r = σ₀ 1 r := fun r h h' => by
    rw [B3 r h, r1 r h']
  have f2 : ∀ t i, t ≠ 1 → t < NF0 → σ2 t i = σ₀ t i := fun t i h1 h2 => by
    rw [B1 t i h1 h2, f1 t h1]
  have hoal := hoa lo (by omega)
  obtain ⟨vA1, vA2⟩ := vA lo (by omega)
  have woa : wordLen ((oa lo : ℕ) : ℤ) ≤ Wb := wn _ vA2
  have wlo : wordLen (lo : ℤ) ≤ Wb := wn _ (by omega)
  have wkll : wordLen ((ky : ℤ) * L + lo) ≤ Wb := by
    have := wn (ky * L + lo) (by omega); push_cast at this; exact this
  have woan : wordLen (((oa lo : ℕ) : ℤ) * n) ≤ Wb := by
    have := wn (oa lo * n) (by omega); push_cast at this; exact this
  have h12 : σ2 12 (ky * L + lo) = oa lo := by rw [f2 12 _ (by norm_num) (by omega), hoal]
  have h11 : σ2 11 ky = cb := by rw [f2 11 _ (by norm_num) (by omega), hcb]
  have eFK2 : σ2 1 rFK = ky := by rw [g2 _ (by decide) (by decide), eFK]
  have eL2 : σ2 1 rL = L := by rw [g2 _ (by decide) (by decide), eL]
  have eN2' : σ2 1 rN = n := by rw [g2 _ (by decide) (by decide), eN]
  have eLB2 : σ2 1 rLB0 = lb0 := by rw [g2 _ (by decide) (by decide), eLB0]
  refine VT_stepG (VT_ops (K := K) (low := low) Wb fa (by unfold fa; decide)) ?_
    (fun σ3 hσ3 => ?_)
  · simp only [fa, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [eFK2, eL2, eN2', eLB2, hlo, toNat_lin, h12, h11]
    have := wn (oa lo * n + lb0) (by omega); push_cast at this
    and_intros
    all_goals first | assumption | omega | (norm_num at w0 w1 ⊢; omega)
  have f3 : ∀ t, t ≠ 1 → σ3 t = σ2 t := fun t ht => funext fun i => by
    rw [hσ3]; exact runOps_frame low fa (by unfold fa; decide) σ2 ht i
  have r3 : ∀ r, r ∉ [rTMPc, rTMPd, rFA, rRA, rJR, rJ, rFB, rRB] → σ3 1 r = σ2 1 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hσ3]; simp only [fa, runOps, Op.sem, vupd_apply]; simp [hr]
  have q3 : ∀ r, σ3 1 r = (runOps low fa σ2) 1 r := fun r => by rw [hσ3]
  have ra3 : σ3 1 rRA = ((lb0 + oa lo * n : ℕ) : ℤ) := by
    rw [q3]; simp only [fa, runOps, Op.sem, vupd_apply]
    norm_num [eFK2, eL2, eN2', eLB2, hlo, toNat_lin, h12]; ring
  have c2 : σ3 2 = σ₀ 2 := funext fun i => by
    rw [f3 2 (by norm_num), f2 2 i (by norm_num) (by omega)]
  have g3 : ∀ r, r ∉ Ebis → r ∉ [rBL, rTMPd, rBH, rBT, rBTR] →
      r ∉ [rTMPc, rTMPd, rFA, rRA, rJR, rJ, rFB, rRB] → σ3 1 r = σ₀ 1 r := fun r h h' h'' => by
    rw [r3 r h'', g2 r h h']
  have wrb : wordLen (rb0 : ℤ) ≤ Wb := wn _ hV7
  refine VT_stepG (VT_findLoop (K := K) (low := low) Wb V σ3 n (lb0 + oa lo * n) rb0 cb ky L ob
    (by rw [q3]; simp only [fa, runOps, Op.sem, vupd_apply]; norm_num)
    (by rw [q3]; simp only [fa, runOps, Op.sem, vupd_apply]; norm_num [eFK2, h11])
    (by rw [g3 _ (by decide) (by decide) (by decide), eO])
    (by rw [g3 _ (by decide) (by decide) (by decide), eZ])
    (by rw [g3 _ (by decide) (by decide) (by decide), eTI])
    (by rw [g3 _ (by decide) (by decide) (by decide), eFK])
    (by rw [g3 _ (by decide) (by decide) (by decide), eL])
    (by rw [g3 _ (by decide) (by decide) (by decide), eN]) ra3
    (by rw [g3 _ (by decide) (by decide) (by decide), eRB0])
    (by rw [q3]; simp only [fa, runOps, Op.sem, vupd_apply]; norm_num) (by omega)
    (fun j hj => by rw [f3 13 (by norm_num), f2 13 _ (by norm_num) (by omega)]; exact hob j hj)
    (fun u hu => by rw [c2]; exact hXA lo hhc u hu)
    (fun j hj u hu => by rw [c2]; exact hXB j hj u hu)
    (by omega) (by omega) (fun j hj => (vB j hj).1) hV5 (by omega) s5 (by omega)
    (fun j hj => (vB j hj).2) hVW) rfl (fun σ4 h4 => ?_)
  obtain ⟨⟨F1, F2, F3, F4, F5⟩, -, -, -⟩ := h4
  have hb3 : ∀ x y, Bin σ3 x y n ↔ Bin σ₀ x y n := fun x y => Bin_congr c2 x y n
  have hFB : σ4 1 rFB = 1 := F5 ⟨jB, hjB, (hb3 _ _).2 hbinB⟩
  obtain ⟨j, hj, hRB, hbin⟩ := F4 hFB
  obtain ⟨vB1, vB2⟩ := vB j hj
  have g4 : ∀ r, r ∉ Efb → r ∉ Ebis → r ∉ [rBL, rTMPd, rBH, rBT, rBTR] →
      r ∉ [rTMPc, rTMPd, rFA, rRA, rJR, rJ, rFB, rRB] → σ4 1 r = σ₀ 1 r := fun r h0 h h' h'' => by
    rw [F2 r h0, g3 r h h' h'']
  have eN4 : σ4 1 rN = n := by rw [g4 _ (by decide) (by decide) (by decide) (by decide), eN]
  have eO4 : σ4 1 rONE = 1 := by rw [g4 _ (by decide) (by decide) (by decide) (by decide), eO]
  have eZ4 : σ4 1 rZERO = 0 := by rw [g4 _ (by decide) (by decide) (by decide) (by decide), eZ]
  have eTI4 : σ4 1 rTI = 2 := by rw [g4 _ (by decide) (by decide) (by decide) (by decide), eTI]
  have eRA4 : σ4 1 rRA = ((lb0 + oa lo * n : ℕ) : ℤ) := by rw [F2 rRA (by decide), ra3]
  have f4 : ∀ t i, t ≠ 1 → t ≠ 14 → t < NF0 → σ4 t i = σ₀ t i := fun t i h1 h14 h2 => by
    rw [F1 t i h1 h14, f3 t h1, f2 t i h1 h2]
  have wra : wordLen (((lb0 + oa lo * n : ℕ) : ℤ)) ≤ Wb := wn _ (by omega)
  have wrbb : wordLen (((rb0 + ob j * n : ℕ) : ℤ)) ≤ Wb := wn _ (by omega)
  refine VT_stepG (VT_ops (K := K) (low := low) Wb oy (by unfold oy; decide)) ?_
    (fun σ5 hσ5 => ?_)
  · simp only [oy, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [eN4, eO4, eZ4, eRA4, hRB]
    and_intros
    all_goals first | assumption | omega | (norm_num at w0 w1 w2 ⊢; omega)
  have q5 : ∀ t i, σ5 t i = (runOps low oy σ4) t i := fun t i => by rw [hσ5]
  have z5 : ∀ t i, t ≠ 0 → t ≠ 1 → σ5 t i = σ4 t i := fun t i h0 h1 => by
    rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [h0, h1, eZ4, eO4, eN4]
  have z5' : ∀ i, 2 ≤ i → σ5 0 i = σ4 0 i := fun i hi => by
    rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]
    simp [eZ4, eO4, eN4, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have o50 : σ5 0 0 = n + 1 := by
    rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4]
  have o51 : σ5 0 1 = 1 := by
    rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4]
  have rr5 : ∀ r, r ∉ [rTMPc, rBASE, rBASE2, rWT, rWP, rT, rTR, rACC] → σ5 1 r = σ4 1 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [hr, eZ4, eO4, eN4]
  have c5 : σ5 2 = σ₀ 2 := funext fun i => by
    rw [z5 2 i (by norm_num) (by norm_num), f4 2 i (by norm_num) (by norm_num) (by omega)]
  refine VT_last (VT_sumLoopS (K := K) (low := low) Wb V σ5 (lb0 + oa lo * n) (rb0 + ob j * n) 0 2 n
    (by rw [rr5 _ (by decide), eTI4])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4, eRA4])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4, hRB])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4])
    (by rw [rr5 _ (by decide), eO4])
    (by rw [q5]; simp only [oy, runOps, Op.sem, vupd_apply]; simp [eZ4, eO4, eN4])
    (by omega) (by omega) (by norm_num) (by norm_num)
    (fun u hu => by rw [c5]; exact ⟨hXA lo hhc u hu, hXB j hj u hu⟩)
    (by omega) (by omega) (by omega) (by omega) (by omega) hVW) rfl (fun σ6 h6 => ?_)
  obtain ⟨hA6, -⟩ := h6
  have s6 : ∀ i, σ6 0 i = sumF σ5 0 2 (lb0 + oa lo * n) (rb0 + ob j * n) n 0 i := fun i =>
    hA6 0 i (by norm_num)
  refine ⟨by rw [s6]; simp [sumF, o50], by rw [s6]; simp [sumF, o51], fun i hi => ?_, ?_, ?_,
    lo, hhc, j, hj, (hb3 _ _).1 hbin, fun t ht => ?_⟩
  · rw [s6]; simp only [sumF]
    rw [if_neg (by omega), z5' i (by omega), f4 0 i (by norm_num) (by norm_num) (by omega)]
  · rw [hA6 1 rN (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num), rr5 _ (by decide), eN4]
  · rw [hA6 1 rZERO (fun _ => by decide), sumF_ne _ _ _ _ _ _ _ (by norm_num), rr5 _ (by decide),
      eZ4]
  · rw [s6]; simp only [sumF]
    rw [if_pos (by refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega), c5]
    simp

end Out
end L28
end SubsetSumPartialMatch.SubsetSum


