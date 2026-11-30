-- Prove2me | Definitions.hex_2e.hex_cd.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U3
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:20.253947+00:00
-- url     : https://prove2.me/theorems/2ecd3cf5-e2ae-5a93-99e5-f5c91556d18a
-- title:
--   L28 library U3: input copy, setup registers, pass word bounds
-- statement:
--   Straight-line setup of the parameter registers and the copy of the input into the input frame, with their triples. Bounds on all words occurring in one bucketing pass (keys, codes, products and addresses) in terms of a single bound $M$, giving the word-length side conditions of the pass loop.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_3e.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U1
section SProC

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28
section Ops
variable {K : ℕ} {low : ℕ → ℤ}
def pcopyBody (rOff : ℕ) : Block := opsB [.add 24 rOff 21, .phys 23 24, .wr 12 21 23]

def pcopy (rOff : ℕ) : Block := vFor 21 22 11 (pcopyBody rOff)

theorem VT_pcopy (rOff : ℕ) (hr : rOff < 100) (h21 : rOff ≠ 21) (h22 : rOff ≠ 22)
    (h23 : rOff ≠ 23) (h24 : rOff ≠ 24) (td off a n V Wb : ℕ) (htd : 1 < td) (htdK : td < K)
    (hrng : ∀ i, a ≤ i → i < a + n → 10 ≤ off + i ∧ off + i < K ∧ (low (off + i)).natAbs ≤ V)
    (hV1 : off + a + n ≤ V) (hV2 : td ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) :
    VT K low (pcopy rOff)
      (fun σ => σ 1 12 = td ∧ σ 1 rOff = off ∧ σ 1 21 = a ∧ σ 1 22 = n ∧ σ 1 11 = 1)
      (fun σ σ' => (∀ i, a ≤ i → i < a + n → σ' td i = low (off + i)) ∧
        (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + n) → σ' t i = σ t i) ∧
        RAgr σ σ' [21, 22, 23, 24] ∧ σ' 1 21 = a + n ∧ σ' 1 22 = 0)
      (fun _ => n * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  have hU := U_nonneg (K := K) Wb
  let I : St → ℕ → St → Prop := fun σ₀ k σ =>
    σ₀ 1 12 = td ∧ σ₀ 1 rOff = off ∧ σ₀ 1 21 = a ∧ σ₀ 1 22 = n ∧
    (∀ i, a ≤ i → i < a + k → σ td i = low (off + i)) ∧
    (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + k) → σ t i = σ₀ t i) ∧
    RAgr σ₀ σ [21, 22, 23, 24]
  have hfor := VT_for (K := K) (low := low) (rt := 21) (rr := 22) (r1 := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (B := pcopyBody rOff) n Wb I (3 * U K Wb) (by linarith) ?hI ?hB
  · refine hfor.conseq ?_ ?_ ?_
    · rintro σ ⟨e1, e2, e3, e4, e5⟩
      refine ⟨⟨e1, e2, e3, e4, fun i h1 h2 => by omega, fun _ _ _ _ => rfl, RAgr.refl _ _⟩,
        e4, e5, by rw [e3]; positivity, ?_, ?_⟩
      · rw [e3]; exact wl_le (by omega) hVW
      · exact wl_le (by simp; omega) hVW
    · rintro σ σ' ⟨e1, e2, e3, e4, e5⟩ ⟨⟨_, _, _, _, hcp, hfr, hag⟩, hrr, hrt, _⟩
      exact ⟨hcp, hfr, hag, by rw [hrt, e3], hrr⟩
    · intro _ _; exact le_rfl
  case hI =>
    rintro σ₀ k σ v w ⟨e1, e2, e3, e4, hcp, hfr, hag⟩
    refine ⟨e1, e2, e3, e4, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩
    · rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact hcp i h1 h2
    · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact hfr t i ht hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1]; exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
  case hB =>
    intro σ₀ k hk
    have hops := VT_ops (K := K) (low := low) Wb [.add 24 rOff 21, .phys 23 24, .wr 12 21 23]
      (by simp [Op.regs]; omega)
    refine hops.conseq (P' := fun σ => I σ₀ k σ ∧ σ 1 22 = ((n - k : ℕ) : ℤ) ∧
        σ 1 21 = σ₀ 1 21 + k ∧ σ 1 11 = 1) ?_ ?_ (fun _ _ => by norm_num)
    · rintro σ ⟨⟨e1, e2, e3, e4, hcp, hfr, hag⟩, hrr, hrc, hr1⟩
      have r12 : σ 1 12 = td := by rw [hag 12 (by simp)]; exact e1
      have rOf : σ 1 rOff = off := by rw [hag rOff (by simp [h21, h22, h23, h24])]; exact e2
      have r21 : σ 1 21 = ((a + k : ℕ) : ℤ) := by rw [hrc, e3]; push_cast; ring
      obtain ⟨g1, g2, g3⟩ := hrng (a + k) (by omega) (by omega)
      simp only [okOps, Op.ok, Op.sem, vupd_apply, rOf, r21, r12]
      simp only [true_and, show ¬ ((24 : ℕ) = 23) by decide, show ¬ ((12 : ℕ) = 23) by decide,
        show ¬ ((12 : ℕ) = 24) by decide, show ¬ ((21 : ℕ) = 23) by decide,
        show ¬ ((21 : ℕ) = 24) by decide, if_false, if_true, and_true, and_self]
      have e : ((off : ℤ) + ((a + k : ℕ) : ℤ)).toNat = off + (a + k) := by omega
      rw [e]
      refine ⟨⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW⟩,
        ⟨by omega, by omega, wl_le (by omega) hVW, wl_le g3 hVW⟩, by omega, by omega, by omega,
        wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, wl_le g3 hVW⟩
    · rintro σ σ' ⟨⟨e1, e2, e3, e4, hcp, hfr, hag⟩, hrr, hrc, hr1⟩ rfl
      have r12 : σ 1 12 = td := by rw [hag 12 (by simp)]; exact e1
      have rOf : σ 1 rOff = off := by rw [hag rOff (by simp [h21, h22, h23, h24])]; exact e2
      have r21 : σ 1 21 = ((a + k : ℕ) : ℤ) := by rw [hrc, e3]; push_cast; ring
      have e : ((off : ℤ) + ((a + k : ℕ) : ℤ)).toNat = off + (a + k) := by omega
      have hform : runOps low [.add 24 rOff 21, .phys 23 24, .wr 12 21 23] σ =
          vupd (vupd (vupd σ 1 24 ((off : ℤ) + ((a + k : ℕ) : ℤ))) 1 23 (low (off + (a + k))))
            td (a + k) (low (off + (a + k))) := by
        simp only [runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 23 by decide),
          vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 24 by decide),
          vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 23 by decide),
          vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 24 by decide),
          vupd_reg_ne _ _ _ _ (show (24 : ℕ) ≠ 23 by decide), vupd_same, rOf, r21, r12, e,
          Int.toNat_natCast]
      rw [hform]
      have h1td : (1 : ℕ) ≠ td := by omega
      refine ⟨⟨e1, e2, e3, e4, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩,
        ?_, ?_, ?_⟩
      · rw [vupd_apply]
        split_ifs with h
        · rw [h.2]
        · rw [vupd_ne_t _ _ _ _ _ _ h1td.symm, vupd_ne_t _ _ _ _ _ _ h1td.symm]
          exact hcp i h1 (by omega)
      · rw [vupd_apply]
        split_ifs with h
        · exact absurd ⟨h.1, by omega, by omega⟩ hn
        · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]
          exact hfr t i ht (fun ⟨h1, h2, h3⟩ => hn ⟨h1, h2, by omega⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2]
        exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]; exact hr1

end Ops

def kregList : List ℕ := [10, 11, 12, 13, 14, 45, 46, 43, 51, 15, 48, 49, 41, 44]

def Kregs (L : ℕ) (σ : St) : Prop :=
  σ 1 10 = L ∧ σ 1 11 = 1 ∧ σ 1 12 = 2 ∧ σ 1 13 = 3 ∧ σ 1 14 = 4 ∧ σ 1 45 = 5 ∧ σ 1 46 = 6 ∧
  σ 1 43 = 7 ∧ σ 1 51 = 9 ∧ σ 1 15 = 8 * (L : ℤ) - 1 ∧ σ 1 48 = (L : ℤ) + 1 ∧
  σ 1 49 = (L : ℤ) + 2 ∧ σ 1 41 = (L : ℤ) + 3 ∧ σ 1 44 = 0

theorem Kregs.agr {L : ℕ} {σ σ' : St} {E : List ℕ} (h : Kregs L σ) (hA : RAgr σ σ' E)
    (hE : ∀ r ∈ kregList, r ∉ E) : Kregs L σ' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h
  have g : ∀ r ∈ kregList, σ' 1 r = σ 1 r := fun r hr => hA r (hE r hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [g _ (by simp [kregList])]; assumption)

theorem Kregs.upd {L : ℕ} {σ : St} (h : Kregs L σ) {r : ℕ} (hr : r ∉ kregList) (v : ℤ) :
    Kregs L (vupd σ 1 r v) :=
  h.agr (E := [r]) (fun x hx => by rw [vupd_reg_ne]; simpa using hx)
    (fun x hx h' => by simp at h'; subst h'; exact hr hx)

theorem Kregs.updF {L : ℕ} {σ : St} (h : Kregs L σ) {t : ℕ} (ht : t ≠ 1) (i : ℕ) (v : ℤ) :
    Kregs L (vupd σ t i v) :=
  h.agr (E := []) (fun x _ => vupd_ne_t _ _ _ _ _ _ (Ne.symm ht)) (fun _ _ h' => by simp at h')

theorem Kregs.reg {L : ℕ} {σ : St} (h : Kregs L σ) :
    σ 1 10 = L ∧ σ 1 11 = 1 ∧ σ 1 12 = 2 ∧ σ 1 13 = 3 ∧ σ 1 14 = 4 ∧ σ 1 45 = 5 ∧ σ 1 46 = 6 ∧
    σ 1 43 = 7 ∧ σ 1 51 = 9 ∧ σ 1 15 = 8 * (L : ℤ) - 1 ∧ σ 1 48 = (L : ℤ) + 1 ∧
    σ 1 49 = (L : ℤ) + 2 ∧ σ 1 41 = (L : ℤ) + 3 ∧ σ 1 44 = 0 := h

def setupR : List Op := [.set 11 1, .set 12 2, .set 13 3, .set 14 4, .set 45 5, .set 46 6,
  .set 43 7, .set 51 9, .set 40 8, .mul 15 40 10, .sub 15 15 11, .add 48 10 11, .add 49 48 11,
  .add 41 49 11]

def setupOps : List Op := setupR ++ [.wr 12 44 10]

section Phases
variable {K : ℕ} {low : ℕ → ℤ}

theorem VT_setup (L V Wb : ℕ) (hL : 2 ≤ L) (hK : 100 ≤ K) (hV : 8 * L + 8 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low (opsB setupOps)
      (fun σ => σ 1 10 = L ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
      (fun _ σ' => Kregs L σ' ∧ σ' 2 0 = L ∧
        ∀ t i, t ≠ 1 → ¬ (t = 2 ∧ i = 0) → σ' t i = 0)
      (fun _ => 16 * U K Wb) := by
  refine (VT_ops (K := K) (low := low) Wb setupOps (by decide)).conseq ?_ ?_
    (fun _ _ => by norm_num [setupOps, setupR]; have := U_nonneg (K := K) Wb; linarith)
  · rintro σ ⟨h10, h44, _⟩
    simp only [setupOps, setupR, List.cons_append, List.nil_append, okOps, Op.sem, Op.ok, vupd_apply]
    norm_num [h10, h44]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [and_assoc]) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
      (try refine ⟨?_, ?_⟩) <;>
      first | omega | exact wl_le (by simp; omega) hVW | exact wl_le (by omega) hVW
  · rintro σ σ' ⟨h10, h44, h0⟩ rfl
    rw [setupOps, runOps_append]
    have hY : Kregs L (runOps low setupR σ) := by
      simp only [Kregs, setupR, runOps, Op.sem, vupd_apply]
      norm_num [h10, h44]
      constructor <;> ring
    have hF : ∀ t i, t ≠ 1 → runOps low setupR σ t i = 0 := fun t i ht => by
      rw [runOps_frame low setupR (by decide) σ ht i]; exact h0 t ht i
    obtain ⟨y10, y11, y12, -, -, y45, -, -, -, -, -, -, -, y44⟩ := hY.reg
    generalize runOps low setupR σ = Y at hY hF y10 y11 y12 y45 y44
    have e : runOps low [.wr 12 44 10] Y = vupd Y 2 0 L := by
      simp only [runOps, Op.sem, y10, y11, y12, y45, y44, Int.reduceToNat]
    rw [e]
    refine ⟨hY.updF (by decide) _ _, by simp [vupd_apply], fun t i ht h2 => ?_⟩
    rw [vupd_apply, if_neg h2]; exact hF t i ht

def inA : List Op := [.set 21 1, .set 22 9]
def inB : List Op := [.add 22 10 44]
def P_in : Block := (((opsB inA).seq (pcopy 15)).seq (opsB inB)).seq (pcopy 44)

theorem VT_in (inp : List ℤ) (V Wb : ℕ) (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 ≤ K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V)
    (hV : 8 * inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low P_in
      (fun σ => Kregs inp.length σ ∧ σ 2 0 = inp.length ∧ ∀ i, i ≠ 0 → σ 2 i = 0)
      (fun σ σ' => Kregs inp.length σ' ∧ (∀ i, σ' 2 i = initMem inp i) ∧
        ∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = σ t i)
      (fun _ => (inp.length + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb) := by
  set L := inp.length with hLdef
  have hU := U_nonneg (K := K) Wb
  have hoF : 0 ≤ oFor K Wb := by unfold oFor; positivity

  have ha := (VT_ops (K := K) (low := low) Wb inA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ σ 2 0 = L ∧ ∀ i, i ≠ 0 → σ 2 i = 0) (fun σ _ => by
      simp only [inA, okOps, Op.ok]; refine ⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, trivial⟩)

  have hp1 := (VT_pcopy (K := K) (low := low) 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 (8 * L - 1) 1 9 V Wb (by norm_num) (by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [hlowA i h1 (by omega)]; exact hinp i⟩)
    (by omega) (by omega) hVW)
  have hs1 := VT_seq ha hp1 (fun σ σ' hP e => by
    rw [e.2]; obtain ⟨hk, _⟩ := hP
    simp only [inA, runOps, Op.sem]
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, k15, -⟩ := hk
    simp only [vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (15 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (15 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 21 by decide), vupd_same, k12, k11, k15]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; omega) | norm_num)
    (fun _ => 2 * U K Wb + (9 * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [inA, List.length_cons, List.length_nil]; push_cast; linarith)
  have hs1' := hs1.conseq (fun σ h => h) (Q' := fun σ σ' => Kregs L σ' ∧ σ' 1 21 = 10 ∧
      (∀ i, 1 ≤ i → i < 10 → σ' 2 i = initMem inp i) ∧ σ' 2 0 = L ∧
      (∀ i, 10 ≤ i → σ' 2 i = 0) ∧
      (∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = σ t i)) (by
    rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hcp, hfr, hag, h21, -⟩
    subst e
    obtain ⟨hk, h20, h2z⟩ := hP
    have hk' : Kregs L (runOps low inA σ) := (hk.upd (by decide) _).upd (by decide) _
    refine ⟨hk'.agr hag (by decide), by rw [h21]; norm_num, fun i h1 h2 => ?_, ?_, fun i hi => ?_,
      fun t i ht ht2 => ?_⟩
    · rw [hcp i h1 (by omega), ← hlowA i h1 (by omega)]
    · rw [hfr 2 0 (by decide) (by omega)]
      rw [runOps_frame low inA (by decide) σ (by decide)]; exact h20
    · rw [hfr 2 i (by decide) (by omega), runOps_frame low inA (by decide) σ (by decide)]
      exact h2z i (by omega)
    · rw [hfr t i ht (by omega), runOps_frame low inA (by decide) σ ht])
    (fun _ _ => le_rfl)

  have hb := (VT_ops (K := K) (low := low) Wb inB (by decide))
  have hs2 := VT_seq hs1' hb (fun σ σ' _ h => by
    obtain ⟨⟨k10, -, -, -, -, -, -, -, -, -, -, -, -, k44⟩, -⟩ := h
    simp only [inB, okOps, Op.ok, k10, k44]
    exact ⟨⟨wl_le (by simp; omega) hVW, wl_le (by simp) hVW⟩, trivial⟩)
    (fun _ => 2 * U K Wb + (9 * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + U K Wb)
    (fun _ _ _ _ => by simp only [inB, List.length_cons, List.length_nil]; push_cast; linarith)

  have hp2 := (VT_pcopy (K := K) (low := low) 44 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 0 10 L V Wb (by norm_num) (by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [Nat.zero_add, hlowB i h1 (by omega)]; exact hinp i⟩)
    (by omega) (by omega) hVW)
  have hs3 := VT_seq hs2 hp2 (fun σ σ'' _ h => by
    obtain ⟨σ', ⟨hk, h21, -⟩, e⟩ := h
    subst e
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, -, -, -, -, k44⟩ := hk
    simp only [inB, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide), vupd_same, k10, k11, k12, k44, h21]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; omega) | norm_num)
    (fun _ => (L + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb)
    (fun _ _ _ _ => by push_cast; nlinarith)
  refine hs3.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ''' hP ⟨σ'', ⟨σ', ⟨hk, h21, hA, h20, hB, hfr⟩, e⟩, hcp, hfr2, hag, -, -⟩
  subst e
  have hk' : Kregs L (runOps low inB σ') := hk.upd (by decide) _
  refine ⟨hk'.agr hag (by decide), fun i => ?_, fun t i ht ht2 => ?_⟩
  · rcases Nat.lt_or_ge i 10 with hi | hi
    · rw [hfr2 2 i (by decide) (by omega), runOps_frame low inB (by decide) σ' (by decide)]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [h20]; rfl
      · exact hA i h0 hi
    · rcases Nat.lt_or_ge i (10 + L) with hi2 | hi2
      · rw [hcp i hi (by omega), Nat.zero_add, hlowB i hi hi2]
      · rw [hfr2 2 i (by decide) (by omega), runOps_frame low inB (by decide) σ' (by decide),
          hB i hi]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        show (0 : ℤ) = inp.getD j 0
        rw [List.getD_eq_default _ _ (by omega)]
  · rw [hfr2 t i ht (by omega), runOps_frame low inB (by decide) σ' ht, hfr t i ht ht2]

end Phases

end L28
end SubsetSumPartialMatch.SubsetSum

end SProC
section SMainA

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

theorem PInv_init (p : PassP) (σ : St) (hTC : ∀ k, σ p.TC k = 0) (hTD : ∀ x, σ p.TD x = 0)
    (hnk : p.ko = 0 → σ 1 rNK = 0) : PInv p σ 0 σ := by
  refine ⟨fun _ _ _ _ _ _ _ _ => rfl, fun hko => ⟨0, le_rfl, hnk hko, ?_, ?_, ?_⟩, fun _ => ⟨rfl,
    fun _ => rfl⟩, fun k => ⟨by rw [hTC], by rw [hTC]; simp, ?_, ?_, ?_⟩, fun x => ⟨Or.inl (hTD x), ?_⟩⟩
  · intro e he; omega
  · intro e he; omega
  · intro k hk; rw [hTC] at hk; omega
  · intro j hj; rw [hTC] at hj; simp at hj
  · intro j hj; rw [hTC] at hj; simp at hj
  · intro i' hi'; omega
  · rw [hTD]; simp

theorem dotv_abs (X : ℕ → ℤ) (n b t : ℕ) (ht : t ≤ n) (h1 : ∀ u < n, |X (b + u)| ≤ 1) :
    |dotv X t b| ≤ ∑ u ∈ Finset.range n, |X (3 + u)| := by
  unfold dotv
  calc |∑ u ∈ Finset.range t, X (b + u) * X (3 + u)| ≤ ∑ u ∈ Finset.range t, |X (b + u) * X (3 + u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Finset.range t, |X (3 + u)| := Finset.sum_le_sum fun u hu => by
        rw [abs_mul]
        have := h1 u (by simp at hu; omega)
        have := abs_nonneg (X (3 + u))
        nlinarith
    _ ≤ ∑ u ∈ Finset.range n, |X (3 + u)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
          (fun u _ _ => abs_nonneg _)

theorem abs_le_sum (X : ℕ → ℤ) (n u : ℕ) (hu : u < n) :
    |X (3 + u)| ≤ ∑ u ∈ Finset.range n, |X (3 + u)| :=
  Finset.single_le_sum (f := fun u => |X (3 + u)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hu)

set_option maxHeartbeats 4000000 in
theorem PassW_of (Wb V M : ℕ) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 5 * M * M ≤ V) (hM : 1 ≤ M)
    (p : PassP) (X : ℕ → ℤ) (i c nk : ℕ) (v10 vD : ℤ)
    (h1 : p.b0 + i * p.n + p.n ≤ M) (hi : i ≤ M) (hc : c ≤ M) (hnk : nk + 1 ≤ M)
    (h2 : 3 + p.n ≤ M) (hm3 : p.m3 ≤ p.n) (h3m : 3 ^ p.m3 ≤ M)
    (hX : ∀ u < p.n, |X (p.b0 + i * p.n + u)| ≤ 1)
    (hZ : ∑ u ∈ Finset.range p.n, |X (3 + u)| ≤ M)
    (hks : |p.ks| ≤ M) (hsg : |p.sg| ≤ 1) (hδ : 0 ≤ p.δ ∧ p.δ ≤ 2) (hgl : 0 ≤ p.gl ∧ p.gl ≤ 1)
    (hko : 0 ≤ p.ko ∧ p.ko ≤ 1) (hkey : 0 ≤ keyOf p X i)
    (hL : p.L ≤ M) (hn2 : p.n2 ≤ M) (hd : p.d ≤ M) (hTD : p.TD ≤ M) (hTC : p.TC ≤ M)
    (hTM : p.TM ≤ M) (hTO : p.TO ≤ M) (hv10 : |v10| ≤ M) (hvD : vD = 0 ∨ vD = 1) :
    PassW Wb p X i c nk v10 vD := by
  have wa : ∀ x : ℤ, |x| ≤ V → wordLen x ≤ Wb := fun x h => wl_le (by
    rw [abs_le] at h; omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wa _ (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast h)
  have MM : M ≤ M * M := Nat.le_mul_of_pos_left M hM
  have e5 : 5 * M * M = 5 * (M * M) := by ring
  have hV2 : 2 * M + 2 ≤ V := by rw [e5] at hV; generalize M * M = mm at hV MM; omega
  have VM : (M : ℤ) ≤ V := by exact_mod_cast (show M ≤ V by rw [e5] at hV; generalize M * M = mm at hV MM; omega)
  have VMM : (M : ℤ) * M ≤ V := by exact_mod_cast (show M * M ≤ V by rw [e5] at hV; generalize M * M = mm at hV MM; omega)
  have hMVn : M ≤ V := by rw [e5] at hV; generalize M * M = mm at hV MM; omega
  have hMMVn : 5 * (M * M) ≤ V := by rw [e5] at hV; exact hV
  have hV5 : (5 : ℤ) * M ≤ V := by
    have : 5 * M ≤ V := by generalize M * M = mm at hMMVn MM; omega
    exact_mod_cast this
  have hVMM2 : (5 : ℤ) * (M * M) ≤ V := by exact_mod_cast hMMVn
  have hM0 : (0 : ℤ) ≤ M := by positivity
  set b := p.b0 + i * p.n with hb
  have hZ' : ∀ t ≤ p.n, |dotv X t b| ≤ M := fun t ht => le_trans (dotv_abs X p.n b t ht hX) hZ
  have hz : ∀ u < p.n, |X (3 + u)| ≤ M := fun u hu => le_trans (abs_le_sum X p.n u hu) hZ
  have hkeyM : keyOf p X i ≤ 2 * M := by
    unfold keyOf
    have a := hZ' p.n le_rfl
    have : |p.sg * dotv X p.n b| ≤ M := by
      rw [abs_mul]; have := mul_le_mul hsg a (abs_nonneg _) zero_le_one; linarith
    rw [abs_le] at this hks; linarith
  have h3 : ∀ t ≤ p.m3, (3 : ℤ) ^ t ≤ M := fun t ht => by
    have : 3 ^ t ≤ 3 ^ p.m3 := Nat.pow_le_pow_right (by norm_num) ht
    exact_mod_cast le_trans this h3m
  have hcode : ∀ t ≤ p.m3, 0 ≤ codev X t b p.δ ∧ codev X t b p.δ ≤ M := fun t ht => by
    have := codev_bounds X t b p.δ; have := h3 t ht; constructor <;> linarith
  have hkeyN : ((keyOf p X i).toNat : ℤ) = keyOf p X i := Int.toNat_of_nonneg hkey
  have hkp : keyOf p X i * 3 ^ p.m3 ≤ 2 * M * M := by
    have := pow_pos (show (0:ℤ) < 3 by norm_num) p.m3
    have e1 := mul_le_mul_of_nonneg_right hkeyM this.le
    have e2 := mul_le_mul_of_nonneg_left (h3 p.m3 le_rfl) (show (0:ℤ) ≤ 2 * M by positivity)
    linarith
  have hdi : ((diOf p X i : ℕ) : ℤ) ≤ 3 * M * M := by
    unfold diOf
    have c1 := hcode p.m3 le_rfl
    have c2 := h3 p.m3 le_rfl
    have c3 : 0 ≤ keyOf p X i * 3 ^ p.m3 + codeOf p X i := by
      unfold codeOf; have := pow_pos (show (0:ℤ) < 3 by norm_num) p.m3
      have := mul_nonneg hkey this.le; linarith [c1.1]
    rw [Int.toNat_of_nonneg c3]
    unfold codeOf
    have := hkp
    linarith
  have hkn : (keyOf p X i).toNat ≤ 2 * M := by omega
  have k1 : (keyOf p X i).toNat * p.L ≤ 2 * (M * M) :=
    le_trans (Nat.mul_le_mul hkn hL) (le_of_eq (by ring))
  have k2 : c * p.n2 ≤ M * M := Nat.mul_le_mul hc hn2
  have k3 : i * p.n ≤ M := by omega
  refine ⟨wn _ (by omega), wn _ (by generalize (keyOf p X i).toNat * p.L = A at k1 ⊢; generalize c * p.n2 = B at k2 ⊢; generalize i * p.n = C at k3 ⊢; generalize M * M = D at hMMVn k1 k2; omega), ?_, ?_, ?_, ?_, ?_, wa _ (by linarith), ?_, ?_, ?_⟩
  ·
    refine ⟨wn _ (by omega), wn _ (by omega), wa _ (by linarith), wa _ (by linarith),
      wa _ (by linarith [hZ' p.n le_rfl]), wa _ (by
        rw [abs_mul]; have := mul_le_mul hsg (hZ' p.n le_rfl) (abs_nonneg _) zero_le_one
        linarith), fun t ht => ⟨wn _ (by omega),
        wn _ (by omega), wa _ (by linarith [hZ' t ht])⟩, fun t ht => ⟨wa _ (by linarith [hX t ht]),
        wa _ (by linarith [hz t ht]), wa _ (by
          rw [abs_mul]; have := mul_le_mul (hX t ht) (hz t ht) (abs_nonneg _) zero_le_one
          linarith)⟩⟩
  ·
    refine ⟨wn _ (by omega), wa _ (by rw [abs_le]; constructor <;> linarith), wn _ (by omega),
      fun t ht => ⟨wn _ (by omega), wa _ (by rw [abs_of_nonneg (by positivity)]; linarith [h3 t ht]),
        wa _ (by rw [abs_of_nonneg (hcode t ht).1]; linarith [(hcode t ht).2])⟩, fun t ht => ?_⟩
    have hx := hX t (by omega)
    have d0 := dig_nonneg (X (b + t)) p.δ
    have d3 := dig_lt (X (b + t)) p.δ
    have p3 := h3 t ht.le
    rw [abs_le] at hx
    refine ⟨wa _ (by rw [abs_le]; constructor <;> linarith), wa _ (by rw [abs_le]; constructor <;> linarith),
      wa _ (by rw [abs_le]; constructor <;> linarith), wa _ (by
        rw [abs_of_nonneg (by positivity)]
        have : dig (X (b + t)) p.δ * 3 ^ t ≤ 3 * M := by
          have := pow_pos (show (0:ℤ) < 3 by norm_num) t
          exact mul_le_mul (by linarith) p3 this.le (by norm_num)
        linarith)⟩
  · exact wa _ (by rw [abs_of_nonneg hkey]; linarith)
  · exact wa _ (by
      rw [abs_of_nonneg (by have := pow_pos (show (0:ℤ) < 3 by norm_num) p.m3; positivity)]
      have := hkp
      linarith)
  · exact wa _ (by unfold codeOf; rw [abs_of_nonneg (hcode p.m3 le_rfl).1]; linarith [(hcode p.m3 le_rfl).2])
  · exact wa _ (by rw [abs_le] at hv10 ⊢; constructor <;> linarith)
  · exact wa _ (by rcases hvD with rfl | rfl <;> simp <;> linarith)
  ·
    refine ⟨wn _ (by omega), wn _ (by omega), wn _ (by omega), wn _ (by omega), wn _ (by
        have : ((diOf p X i : ℕ) : ℤ) ≤ V := by linarith
        exact_mod_cast this), wn _ (by generalize (keyOf p X i).toNat * p.L = A at k1 ⊢; generalize c * p.n2 = B at k2 ⊢; generalize i * p.n = C at k3 ⊢; generalize M * M = D at hMMVn k1 k2; omega), wn _ (by omega),
      wa _ (by rw [abs_le]; constructor <;> linarith), wa _ (by rw [abs_le]; constructor <;> linarith),
      wn _ (by omega), wa _ (by
        rw [abs_of_nonneg (by positivity)]; have : ((nk : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast hnk
        linarith), wn _ (by omega), wn _ (by omega), wn _ (by generalize (keyOf p X i).toNat * p.L = A at k1 ⊢; generalize c * p.n2 = B at k2 ⊢; generalize i * p.n = C at k3 ⊢; generalize M * M = D at hMMVn k1 k2; omega), wn _ (by generalize (keyOf p X i).toNat * p.L = A at k1 ⊢; generalize c * p.n2 = B at k2 ⊢; generalize i * p.n = C at k3 ⊢; generalize M * M = D at hMMVn k1 k2; omega),
      wn _ (by omega), wn _ (by omega), wn _ (by omega), wn _ (by omega), wn _ (by generalize (keyOf p X i).toNat * p.L = A at k1 ⊢; generalize c * p.n2 = B at k2 ⊢; generalize i * p.n = C at k3 ⊢; generalize M * M = D at hMMVn k1 k2; omega),
      wn _ (by omega), fun t ht => wn _ (by generalize (keyOf p X i).toNat * p.L = A at k1 ⊢; generalize c * p.n2 = B at k2 ⊢; generalize i * p.n = C at k3 ⊢; generalize M * M = D at hMMVn k1 k2; omega), fun t ht => wn _ (by omega),
      fun t ht => wn _ (by omega)⟩

def pLof (n w L : ℕ) (S : ℤ) : PassP :=
  ⟨n, n / 3, n / 3 - 2 * w, (n / 3 - 2 * w) + n / 3, L, n + 7, 0, 1, S, 1, 0, 4, 10, 8, 12⟩

def pRof (n w L NL : ℕ) (S τ : ℤ) : PassP :=
  ⟨n, n / 3, n / 3 - 2 * w, (n / 3 - 2 * w) + n / 3, L, n + 7 + NL * n, 2, -1, S + τ, 0, 1, 5, 11, 9,
    13⟩

def pa1 : List Op := [.set rONE 1, .set rTI 2, .set rTHREE 3, .set rZERO 0, .set rC6 6, .set rTCA 10,
  .rd rN rTI rONE, .rd rTAU rTI rTI, .rd rL rTI rZERO,
  .add rTMP rN rTHREE, .rd rW rTI rTMP,
  .add rTMP rTMP rTI, .rd rNL rTI rTMP,
  .add rTMP rTMP rONE, .rd rNR rTI rTMP,
  .div rM3 rN rTHREE, .add rTMP rW rW, .sub rD rM3 rTMP, .add rN2 rD rM3,
  .add rLB0 rN rTHREE, .add rLB0 rLB0 rTHREE, .add rLB0 rLB0 rONE,
  .mul rTMP rNL rN, .add rRB0 rLB0 rTMP,
  .add rBASE rTHREE rZERO, .add rBASE2 rTHREE rZERO, .set rT 0, .add rTR rN rZERO, .set rACC 0]

def pa2 : List Op := [.mul rTMP rTAU rTAU, .add rACC rACC rTMP, .add rACC rACC rONE,
  .add rKS rACC rZERO, .add rB0 rLB0 rZERO, .set rDEL 0, .set rSG 1, .set rGL 1, .set rKO 0,
  .set rTD 4, .set rTC 10, .set rTM 8, .set rTO 12, .set rI 0, .add rIR rNL rZERO, .set rNK 0]

def phA : Block := opsB setupOps ;; P_in ;; opsB pa1 ;; dotLoop ;; opsB pa2

def Ssh (X : ℕ → ℤ) (n : ℕ) (τ : ℤ) : ℤ := ∑ u ∈ Finset.range n, X (3 + u) * X (3 + u) + τ * τ + 1

end L28
end SubsetSumPartialMatch.SubsetSum

end SMainA


