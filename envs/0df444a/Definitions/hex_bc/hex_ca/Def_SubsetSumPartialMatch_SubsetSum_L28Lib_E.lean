-- Prove2me | Definitions.hex_bc.hex_ca.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_E
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:43:31.018796+00:00
-- url     : https://prove2.me/theorems/bcca5f9f-ceb2-5cf4-99b4-612a61a57e6c
-- title:
--   L28 library E: calling the partial-match decider on a bucket
-- statement:
--   Builds, in a fresh frame, the partial-match input $(n_2, |A|, |B|, A, B)$ from the stored strings of one key bucket (a contiguous sub-range of the left strings and all right strings), calls a deterministic program on it, and reads the one-word answer. Proves the triple with the called program's output and cost.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_64.hex_1f.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_D
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction
import Definitions.hex_5f.hex_b6.Def_SubsetSumPartialMatch_SubsetSum_PartialMatch


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

/-! ## The input of a partial-match call -/

def qOf (v : ℤ) : Option Bool := if v = 2 then none else some (decide (v = 1))

def qw : Option Bool → ℤ
  | some true => 1
  | some false => 0
  | none => 2

theorem qw_qOf {v : ℤ} (h : v = 0 ∨ v = 1 ∨ v = 2) : qw (qOf v) = v := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem bw_of {v : ℤ} (h : v = 0 ∨ v = 1) : (if decide (v = 1) = true then (1 : ℤ) else 0) = v := by
  rcases h with rfl | rfl <;> rfl

/-- The strings `A` read from frame `8` (`na` strings of length `n2` from `base`). -/
def Aof (σ : St) (base n2 na : ℕ) : List (BinStr n2) :=
  List.ofFn fun j : Fin na => fun t : Fin n2 => decide (σ 8 (base + j * n2 + t) = 1)

/-- The queries `B` read from frame `9`. -/
def Bof (σ : St) (base n2 nb : ℕ) : List (QueryStr n2) :=
  List.ofFn fun j : Fin nb => fun t : Fin n2 => qOf (σ 9 (base + j * n2 + t))

theorem Aof_get (σ : St) (base n2 na j t : ℕ) (h : j < (Aof σ base n2 na).length)
    (ht : t < n2) : (Aof σ base n2 na)[j] ⟨t, ht⟩ = decide (σ 8 (base + j * n2 + t) = 1) := by
  unfold Aof at h ⊢
  rw [List.getElem_ofFn (f := fun (j : Fin na) (t : Fin n2) => decide (σ 8 (base + j * n2 + t) = 1))
    (i := j) h]

theorem Bof_get (σ : St) (base n2 nb j t : ℕ) (h : j < (Bof σ base n2 nb).length)
    (ht : t < n2) : (Bof σ base n2 nb)[j] ⟨t, ht⟩ = qOf (σ 9 (base + j * n2 + t)) := by
  unfold Bof at h ⊢
  rw [List.getElem_ofFn (f := fun (j : Fin nb) (t : Fin n2) => qOf (σ 9 (base + j * n2 + t)))
    (i := j) h]

theorem getD_flatMap_const {α : Type} (f : α → List ℤ) (m : ℕ) (hf : ∀ a, (f a).length = m) :
    ∀ (l : List α) (j t : ℕ) (hj : j < l.length), t < m →
      (l.flatMap f).getD (j * m + t) 0 = (f l[j]).getD t 0
  | [], j, t, hj, _ => absurd hj (by simp)
  | a :: l, 0, t, _, ht => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [hf]; exact ht)]
  | a :: l, j + 1, t, hj, ht => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show (j + 1) * m + t = (j * m + t) + (f a).length by rw [hf]; ring,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
    exact getD_flatMap_const f m hf l j t (by simpa using hj) ht

theorem length_flatMap_const {α : Type} (f : α → List ℤ) (m : ℕ) (hf : ∀ a, (f a).length = m)
    (l : List α) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; ring

/-- A frame holding the header and the strings is the initial memory of the call input. -/
theorem frame_eq_initMem (F : ℕ → ℤ) (n2 na nb : ℕ) (A : List (BinStr n2))
    (B : List (QueryStr n2)) (hA : A.length = na) (hB : B.length = nb)
    (h0 : F 0 = 3 + n2 * (na + nb)) (h1 : F 1 = n2) (h2 : F 2 = na) (h3 : F 3 = nb)
    (hAc : ∀ j (hj : j < na), ∀ t (ht : t < n2),
      F (4 + j * n2 + t) = if (A[j]'(by omega)) ⟨t, ht⟩ then 1 else 0)
    (hBc : ∀ j (hj : j < nb), ∀ t (ht : t < n2),
      F (4 + na * n2 + j * n2 + t) = qw ((B[j]'(by omega)) ⟨t, ht⟩))
    (hrest : ∀ i, 4 + n2 * (na + nb) ≤ i → F i = 0) :
    ∀ i, F i = initMem (pmWords A B) i := by
  have lA : (A.flatMap binWords).length = na * n2 :=
    by rw [length_flatMap_const _ n2 (fun x => by simp [binWords]), hA]
  have lB : (B.flatMap queryWords).length = nb * n2 :=
    by rw [length_flatMap_const _ n2 (fun x => by simp [queryWords]), hB]
  intro i
  rcases i with _ | k
  · simp only [initMem, pmWords, List.length_cons, List.length_append, lA, lB, h0]; push_cast; ring
  · simp only [initMem, pmWords]
    rcases k with _ | _ | _ | m
    · simp [h1]
    · simp [h2, hA]
    · simp [h3, hB]
    · simp only [List.getD_cons_succ]
      rw [show m + 1 + 1 + 1 + 1 = 4 + m by ring]
      by_cases hm : m < na * n2
      · rw [List.getD_append _ _ _ _ (by rw [lA]; exact hm)]
        have hn2 : 0 < n2 := by rcases Nat.eq_zero_or_pos n2 with h | h <;> [simp [h] at hm; exact h]
        have hj : m / n2 < na := by rw [Nat.div_lt_iff_lt_mul hn2]; exact hm
        have ht : m % n2 < n2 := Nat.mod_lt _ hn2
        have em : m = m / n2 * n2 + m % n2 := by rw [mul_comm]; exact (Nat.div_add_mod m n2).symm
        rw [em, getD_flatMap_const _ n2 (fun x => by simp [binWords]) A _ _ (by omega) ht,
          ← add_assoc, hAc _ hj _ ht]
        simp [binWords, List.getD_eq_getElem?_getD, ht]
      · rw [List.getD_append_right _ _ _ _ (by rw [lA]; omega), lA]
        by_cases hm2 : m - na * n2 < nb * n2
        · have hn2 : 0 < n2 := by
            rcases Nat.eq_zero_or_pos n2 with h | h <;> [simp [h] at hm2; exact h]
          set m' := m - na * n2 with hm'
          have hj : m' / n2 < nb := by rw [Nat.div_lt_iff_lt_mul hn2]; exact hm2
          have ht : m' % n2 < n2 := Nat.mod_lt _ hn2
          have em : m' = m' / n2 * n2 + m' % n2 := by
            rw [mul_comm]; exact (Nat.div_add_mod m' n2).symm
          rw [em, getD_flatMap_const _ n2 (fun x => by simp [queryWords]) B _ _ (by omega) ht]
          have : 4 + m = 4 + na * n2 + m' / n2 * n2 + m' % n2 := by omega
          rw [this, hBc _ hj _ ht]
          simp only [queryWords, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
          simp only [List.ofFnNthVal, dif_pos ht, Option.getD_some]
          generalize B[m' / n2] ⟨m' % n2, ht⟩ = o
          rcases o with _ | _ | _ <;> rfl
        · rw [List.getD_eq_default _ _ (by rw [lB]; omega)]
          have e9 : n2 * (na + nb) = na * n2 + nb * n2 := by ring
          exact hrest _ (by omega)

/-! ## The call block -/

abbrev rKEYc := 64
abbrev rLO := 65
abbrev rHI := 66
abbrev rG := 67
abbrev rNA := 68
abbrev rNB := 69
abbrev rLEN := 70
abbrev rRES := 71
abbrev rTMPc := 72
abbrev rTMPd := 73

def mk1 : List Op := [.add rG rNF rZERO, .add rNF rNF rONE, .sub rNA rHI rLO, .set rTMPd 11,
  .rd rNB rTMPd rKEYc, .add rTMPc rNA rNB, .mul rTMPc rTMPc rN2, .add rLEN rTMPc rTHREE]
def mk2 : List Op := [.wr rG rZERO rLEN, .wr rG rONE rN2, .wr rG rTI rNA, .wr rG rTHREE rNB]
def mk3 : List Op := [.mul rKL rKEYc rL, .mul rTMPc rLO rN2, .add rCB rKL rTMPc, .set rCT 8,
  .add rWT rG rZERO, .set rWP 4, .set rDELTA 0, .set rT 0, .mul rTR rNA rN2]
def mk4 : List Op := [.set rCT 9, .add rCB rKL rZERO, .mul rTMPc rNA rN2, .set rTMPd 4,
  .add rWP rTMPd rTMPc, .set rT 0, .mul rTR rNB rN2]
def mk5 : List Op := [.rd rRES rG rONE]

def mkCall (Q : Program) : Block :=
  opsB mk1 ;; opsB mk2 ;; opsB mk3 ;; mapLoop ;; opsB mk4 ;; mapLoop ;; vCall Q rG ;; opsB mk5

abbrev Emk : List ℕ := [rG, rNF, rNA, rTMPd, rNB, rTMPc, rLEN, rKL, rCB, rCT, rWT, rWP, rDELTA, rT,
  rTR, rA, rX, rRES]

def mkCost (K Wb na nb n2 : ℕ) (T : ℝ) : ℝ :=
  30 * U K Wb + (((na * n2 : ℕ) : ℝ) * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
    (((nb * n2 : ℕ) : ℝ) * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
    200 * (2 * wordLen (K : ℤ) + 20) * T

/-- Frames other than `f` and registers outside `E` agree. -/
def AgF (σ₀ σ : St) (f : ℕ) (E : List ℕ) : Prop :=
  ∀ t i, t ≠ f → (t = 1 → i ∉ E) → σ t i = σ₀ t i


theorem AgF.trans {σ₀ σ σ' : St} {f : ℕ} {E : List ℕ} (h : AgF σ₀ σ f E) (h' : AgF σ σ' f E) :
    AgF σ₀ σ' f E := fun t i a b => (h' t i a b).trans (h t i a b)

theorem AgF.of {σ σ' : St} {f : ℕ} {E : List ℕ} (h1 : ∀ t, t ≠ 1 → t ≠ f → σ' t = σ t)
    (h2 : ∀ r, r ∉ E → σ' 1 r = σ 1 r) : AgF σ σ' f E := by
  intro t i ht hE
  by_cases h : t = 1
  · subst h; exact h2 i (hE rfl)
  · rw [h1 t h ht]

theorem mod3_of {c : ℤ} (h : c = 0 ∨ c = 1 ∨ c = 2) : (c + 0) % 3 = c := by
  rcases h with rfl | rfl | rfl <;> rfl

section Call
variable {K : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem VT_mkCall {Q : Program} (hQ : Deterministic Q) (Wb V : ℕ) (σ₀ : St)
    (key lo hi f n2 L nb : ℕ) (out : List ℤ) (T : ℝ)
    (e1 : σ₀ 1 rKEYc = key) (e2 : σ₀ 1 rLO = lo) (e3 : σ₀ 1 rHI = hi) (e4 : σ₀ 1 rNF = f)
    (e5 : σ₀ 1 rN2 = n2) (e6 : σ₀ 1 rL = L) (e7 : σ₀ 1 rZERO = 0) (e8 : σ₀ 1 rONE = 1)
    (e9 : σ₀ 1 rTI = 2) (e10 : σ₀ 1 rTHREE = 3)
    (hlh : lo ≤ hi) (hf : 20 ≤ f) (hfK : f < K) (h11K : 11 < K) (hfz : ∀ i, σ₀ f i = 0)
    (hnb : σ₀ 11 key = nb)
    (hAc : ∀ u < (hi - lo) * n2, σ₀ 8 (key * L + lo * n2 + u) = 0 ∨
      σ₀ 8 (key * L + lo * n2 + u) = 1)
    (hBc : ∀ u < nb * n2, σ₀ 9 (key * L + u) = 0 ∨
      σ₀ 9 (key * L + u) = 1 ∨ σ₀ 9 (key * L + u) = 2)
    (hhi : hi * n2 ≤ L) (hnbL : nb * n2 ≤ L) (hhi' : hi ≤ L) (hnb' : nb ≤ L) (hkV : key ≤ V)
    (hn2L : n2 ≤ L)
    (hV1 : key * L + L ≤ V) (hV2 : 4 + 2 * L ≤ V) (hV3 : f + 1 ≤ V) (hV4 : 11 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (ho : Outputs Q blankTape
      (pmWords (Aof σ₀ (key * L + lo * n2) n2 (hi - lo)) (Bof σ₀ (key * L) n2 nb)) out)
    (hct : CostWithin Q blankTape
      (pmWords (Aof σ₀ (key * L + lo * n2) n2 (hi - lo)) (Bof σ₀ (key * L) n2 nb)) T)
    (v : ℤ) (hout : out = [v]) (hv : wordLen v ≤ Wb) :
    VT K low (mkCall Q) (fun σ => σ = σ₀)
      (fun _ σ' => ∃ qm : ℕ → ℤ, AgF σ₀ σ' f Emk ∧ σ' f = qm ∧ outputOf ⟨0, qm, 0, 0⟩ = out ∧
        σ' 1 rRES = v ∧ σ' 1 rNF = f + 1)
      (fun _ => mkCost K Wb (hi - lo) nb n2 T) := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have hT0 := costWithin_nonneg hct
  have wl : ∀ x : ℤ, 0 ≤ x → x ≤ V → wordLen x ≤ Wb := fun x h0 h1 => wl_le (by omega) hVW
  set na := hi - lo with hna
  have hnaz : ((na : ℕ) : ℤ) = (hi : ℤ) - lo := by rw [hna]; push_cast [Nat.cast_sub hlh]; ring
  have p1 : lo * n2 ≤ hi * n2 := Nat.mul_le_mul_right _ hlh
  have p2 : na * n2 + lo * n2 = hi * n2 := by rw [← add_mul, hna, Nat.sub_add_cancel hlh]
  have z1 : ((key : ℤ) * L + L ≤ V) := by exact_mod_cast hV1
  have z2 : (4 + 2 * (L : ℤ) ≤ V) := by exact_mod_cast hV2
  have z3 : ((f : ℤ) + 1 ≤ V) := by exact_mod_cast hV3
  have z4 : ((11 : ℤ) ≤ V) := by exact_mod_cast hV4
  have z5 : ((hi : ℤ) * n2 ≤ L) := by exact_mod_cast hhi
  have z6 : ((nb : ℤ) * n2 ≤ L) := by exact_mod_cast hnbL
  have z7 : ((lo : ℤ) * n2 ≤ (hi : ℤ) * n2) := by exact_mod_cast p1
  have z8 : (((na : ℕ) : ℤ) * n2 + (lo : ℤ) * n2 = (hi : ℤ) * n2) := by exact_mod_cast p2
  have z9 : (0 : ℤ) ≤ (key : ℤ) * L := by positivity
  have z10 : (0 : ℤ) ≤ (lo : ℤ) * n2 := by positivity
  have z11 : (0 : ℤ) ≤ (nb : ℤ) * n2 := by positivity
  have z12 : (0 : ℤ) ≤ ((na : ℕ) : ℤ) * n2 := by positivity
  have z13 : (lo : ℤ) ≤ hi := by exact_mod_cast hlh
  have q1 : (1 : ℕ) ≠ f := by omega
  have z14 : (hi : ℤ) ≤ L := by exact_mod_cast hhi'
  have z15 : (nb : ℤ) ≤ L := by exact_mod_cast hnb'
  have z16 : (key : ℤ) ≤ V := by exact_mod_cast hkV
  have hW2 : 2 ≤ Wb := by have := wl 1 (by norm_num) (by linarith); simpa using this
  have z17 : (n2 : ℤ) ≤ L := by exact_mod_cast hn2L
  have wf : wordLen (f : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have wna : wordLen (na : ℤ) ≤ Wb := wl _ (by positivity) (by rw [hnaz]; linarith)
  have wnb : wordLen (nb : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have wn2 : wordLen (n2 : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have wL : wordLen (L : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have wkey : wordLen (key : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have wlo : wordLen (lo : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have whi : wordLen (hi : ℤ) ≤ Wb := wl _ (by positivity) (by linarith)
  have wlen : wordLen (3 + (n2 : ℤ) * ((na : ℤ) + nb)) ≤ Wb :=
    wl _ (by positivity) (by linarith)
  have wKL : wordLen ((key : ℤ) * L) ≤ Wb := wl _ (by positivity) (by linarith)
  have wlon : wordLen ((lo : ℤ) * n2) ≤ Wb := wl _ (by positivity) (by linarith)
  have wCB : wordLen ((key : ℤ) * L + lo * n2) ≤ Wb := wl _ (by positivity) (by linarith)
  have wm1 : wordLen ((na : ℤ) * n2) ≤ Wb := wl _ (by positivity) (by linarith)
  have wm2 : wordLen ((nb : ℤ) * n2) ≤ Wb := wl _ (by positivity) (by linarith)
  have wWP : wordLen (4 + (na : ℤ) * n2) ≤ Wb := wl _ (by positivity) (by linarith)
  have wnab : wordLen ((hi : ℤ) - lo + nb) ≤ Wb := wl _ (by linarith) (by linarith)
  have wnabn : wordLen (((hi : ℤ) - lo + nb) * n2) ≤ Wb := by
    rw [show ((hi : ℤ) - lo + nb) * n2 = (na : ℤ) * n2 + nb * n2 by rw [hnaz]; ring]
    exact wl _ (by positivity) (by linarith)
  have wc : ∀ c : ℕ, c ≤ 11 → wordLen (c : ℤ) ≤ Wb := fun c hc =>
    wl _ (by positivity) (by have : (c : ℤ) ≤ 11 := by exact_mod_cast hc
                             linarith)
  refine VT.costc (c := ((mk1.length : ℕ) : ℝ) * U K Wb + (((mk2.length : ℕ) : ℝ) * U K Wb +
    (((mk3.length : ℕ) : ℝ) * U K Wb + ((((na * n2 : ℕ) : ℝ) * (6 * U K Wb + oFor K Wb) +
    2 * oFor K Wb) + (((mk4.length : ℕ) : ℝ) * U K Wb + ((((nb * n2 : ℕ) : ℝ) *
    (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + ((3 * Pc K (wordLen (f : ℤ)) +
    200 * (2 * wordLen (K : ℤ) + 20) * T) + ((mk5.length : ℕ) : ℝ) * U K Wb))))))) ?_ ?_
  rotate_left
  · have h3 : (3 * Pc K (wordLen (f : ℤ)) : ℝ) ≤ U K Wb := by
      have := wl f (by positivity) (by linarith)
      exact_mod_cast Pc_le_U (K := K) (by omega) 3 (by norm_num)
    unfold mkCost; simp only [mk1, mk2, mk3, mk4, mk5, List.length_cons, List.length_nil]
    push_cast; linarith
  refine VT_stepG (VT_ops (K := K) (low := low) Wb mk1 (by unfold mk1; decide)) ?_
    (fun σ1 hσ1 => ?_)
  · simp only [mk1, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hnb]
    and_intros
    all_goals first | (exact wl _ (by positivity) (by linarith)) |
      (exact wl _ (by linarith) (by linarith)) | omega

  -- step 1: registers
  have f1 : ∀ t, t ≠ 1 → σ1 t = σ₀ t := fun t ht => funext fun i => by
    rw [hσ1]; exact runOps_frame low mk1 (by unfold mk1; decide) σ₀ ht i
  have r1 : ∀ r, r ∉ Emk → σ1 1 r = σ₀ 1 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hσ1]; simp only [mk1, runOps, Op.sem, vupd_apply]; simp [hr]
  have g1 : σ1 1 rG = f := by
    rw [hσ1]; simp only [mk1, runOps, Op.sem, vupd_apply]; norm_num [e4, e7]
  have g2 : σ1 1 rNF = f + 1 := by
    rw [hσ1]; simp only [mk1, runOps, Op.sem, vupd_apply]; norm_num [e4, e8]
  have g3 : σ1 1 rNA = (na : ℤ) := by
    rw [hσ1, hnaz]; simp only [mk1, runOps, Op.sem, vupd_apply]; norm_num [e2, e3]
  have g4 : σ1 1 rNB = nb := by
    rw [hσ1]; simp only [mk1, runOps, Op.sem, vupd_apply]; norm_num [e1, hnb]
  have g5 : σ1 1 rLEN = 3 + (n2 : ℤ) * ((na : ℤ) + nb) := by
    rw [hσ1, hnaz]; simp only [mk1, runOps, Op.sem, vupd_apply]
    norm_num [e1, e2, e3, e5, e10, hnb]; ring
  -- step 2: header
  refine VT_stepG (VT_ops (K := K) (low := low) Wb mk2 (by unfold mk2; decide)) ?_
    (fun σ2 hσ2 => ?_)
  · simp only [mk2, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [g1, g3, g4, g5, r1 rZERO (by decide), r1 rONE (by decide), r1 rTI (by decide),
      r1 rTHREE (by decide), r1 rN2 (by decide), e5, e7, e8, e9, e10, q1]
    exact ⟨⟨hfK, wf, by omega, wlen⟩, ⟨hfK, wf, by omega, wn2⟩, ⟨hfK, wf, wc 2 (by norm_num), wna⟩,
      hfK, wf, wc 3 (by norm_num), wnb⟩
  have e2' : σ2 = vupd (vupd (vupd (vupd σ1 f 0 (3 + (n2 : ℤ) * ((na : ℤ) + nb))) f 1 n2) f 2 na)
      f 3 nb := by
    have hv1 : ∀ (σ : St) (i i' : ℕ) (v : ℤ), vupd σ f i v 1 i' = σ 1 i' :=
      fun σ i i' v => vupd_ne_t σ f i 1 i' v q1
    rw [hσ2]
    simp only [mk2, runOps, Op.sem, hv1, g1, g3, g4, g5,
      r1 rZERO (by decide), r1 rONE (by decide), r1 rTI (by decide), r1 rTHREE (by decide),
      r1 rN2 (by decide), e5, e7, e8, e9, e10, Int.toNat_natCast, toNat_lit0, toNat_lit1,
      toNat_lit2, toNat_lit3]
  have f2 : ∀ t, t ≠ f → σ2 t = σ1 t := fun t ht => funext fun i => by
    rw [e2']; simp only [vupd_apply]; simp [ht]
  have h2f : ∀ i, σ2 f i = if i = 3 then (nb : ℤ) else if i = 2 then (na : ℤ) else
      if i = 1 then (n2 : ℤ) else if i = 0 then 3 + (n2 : ℤ) * ((na : ℤ) + nb) else 0 := by
    intro i
    rw [e2']; simp only [vupd_apply, true_and, f1 f (by omega), hfz]
  have r2 : ∀ r, σ2 1 r = σ1 1 r := fun r => by rw [f2 1 q1]
  have w0' : wordLen (0 : ℤ) ≤ Wb := by simpa using wc 0 (by norm_num)
  have w1' : wordLen (1 : ℤ) ≤ Wb := by simpa using wc 1 (by norm_num)
  have w2' : wordLen (2 : ℤ) ≤ Wb := by simpa using wc 2 (by norm_num)
  have w3' : wordLen (3 : ℤ) ≤ Wb := by simpa using wc 3 (by norm_num)
  have w4' : wordLen (4 : ℤ) ≤ Wb := by simpa using wc 4 (by norm_num)
  have w8' : wordLen (8 : ℤ) ≤ Wb := by simpa using wc 8 (by norm_num)
  have w9' : wordLen (9 : ℤ) ≤ Wb := by simpa using wc 9 (by norm_num)
  have k2 : ∀ r, r ∉ Emk → σ2 1 r = σ₀ 1 r := fun r hr => by rw [r2, r1 r hr]
  -- step 3: setup of the first copy
  refine VT_stepG (VT_ops (K := K) (low := low) Wb mk3 (by unfold mk3; decide)) ?_
    (fun σ3 hσ3 => ?_)
  · simp only [mk3, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [r2, g1, g3, r1 rKEYc (by decide), r1 rL (by decide), r1 rLO (by decide),
      r1 rN2 (by decide), r1 rZERO (by decide), e1, e2, e5, e6, e7]
    and_intros <;> assumption
  have f3 : ∀ t, t ≠ 1 → σ3 t = σ2 t := fun t ht => funext fun i => by
    rw [hσ3]; exact runOps_frame low mk3 (by unfold mk3; decide) σ2 ht i
  have r3 : ∀ r, r ∉ Emk → σ3 1 r = σ2 1 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; simp [hr]
  have g31 : σ3 1 rKL = (key : ℤ) * L := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]
    norm_num [r2, r1 rKEYc (by decide), r1 rL (by decide), e1, e6]
  have g32 : σ3 1 rCB = (key : ℤ) * L + lo * n2 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]
    norm_num [r2, r1 rKEYc (by decide), r1 rL (by decide), r1 rLO (by decide), r1 rN2 (by decide),
      e1, e2, e5, e6]
  have g33 : σ3 1 rCT = 8 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num
  have g34 : σ3 1 rWT = f := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num [r2, g1, r1 rZERO (by decide), e7]
  have g35 : σ3 1 rWP = 4 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num
  have g36 : σ3 1 rDELTA = 0 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num
  have g37 : σ3 1 rT = 0 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num
  have g38 : σ3 1 rTR = (na : ℤ) * n2 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]
    norm_num [r2, g3, r1 rN2 (by decide), e5]
  have g39 : σ3 1 rNA = na := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num [r2, g3]
  have g3a : σ3 1 rNB = nb := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num [r2, g4]
  have g3b : σ3 1 rG = f := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num [r2, g1]
  have g3c : σ3 1 rNF = f + 1 := by
    rw [hσ3]; simp only [mk3, runOps, Op.sem, vupd_apply]; norm_num [r2, g2]
  have k3 : ∀ r, r ∉ Emk → σ3 1 r = σ₀ 1 r := fun r hr => by rw [r3 r hr, k2 r hr]
  have c8 : ∀ u, σ3 8 u = σ₀ 8 u := fun u => by
    rw [f3 8 (by norm_num), f2 8 (by omega), f1 8 (by norm_num)]
  -- step 4: copy the left strings
  refine VT_stepG (VT_mapLoop (K := K) (low := low) Wb 8 (key * L + lo * n2) f 4 (na * n2) 0) ?_
    (fun σ4 hσ4 => ?_)
  · refine ⟨by simp [g33], by rw [g32]; push_cast; ring, by rw [g34], by simp [g35],
      by simp [g37], by rw [g38]; push_cast; ring, by rw [k3 rONE (by decide), e8],
      by simp [g36], by rw [k3 rTHREE (by decide), e10], by norm_num, by omega, by omega,
      hfK, by omega, by simpa using w8', by push_cast; exact wCB, wf, by simpa using w4',
      by push_cast; exact wm1, w0', w3', fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · have : (t : ℤ) ≤ (na : ℤ) * n2 := by exact_mod_cast ht
      exact wl _ (by positivity) (by push_cast; linarith)
    · have : (t : ℤ) ≤ (na : ℤ) * n2 := by exact_mod_cast ht
      exact wl _ (by positivity) (by push_cast; linarith)
    · rw [c8]; rcases hAc t ht with h | h <;> rw [h] <;> simp [w0', w1'] <;> omega
  have f4 : ∀ t, t ≠ 1 → t ≠ f → σ4 t = σ3 t := fun t ht htf => funext fun i => by
    rw [hσ4.frame ht, mapF_ne _ _ _ _ _ _ _ _ htf]
  have r4' : ∀ r, r ∉ [rA, rX, rT, rTR] → σ4 1 r = σ3 1 r := fun r hr => by
    rw [hσ4.reg hr]; exact mapF_ne _ _ _ _ _ _ _ _ q1 _
  have r4 : ∀ r, r ∉ Emk → σ4 1 r = σ3 1 r := fun r hr => r4' r (fun h => hr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h <;> simp [h]))
  have h4f : ∀ i, σ4 f i = if 4 ≤ i ∧ i < 4 + na * n2 then
      (σ₀ 8 (key * L + lo * n2 + (i - 4)) + 0) % 3 else σ2 f i := fun i => by
    rw [hσ4.frame (by omega)]; simp only [mapF, true_and, c8]
    rw [f3 f (by omega)]
  -- step 5: setup of the second copy
  refine VT_stepG (VT_ops (K := K) (low := low) Wb mk4 (by unfold mk4; decide)) ?_
    (fun σ5 hσ5 => ?_)
  · simp only [mk4, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [r4' rKL (by decide), r4' rNA (by decide), r4' rNB (by decide),
      r4' rN2 (by decide), r4' rZERO (by decide), g31, g39, g3a,
      k3 rN2 (by decide), k3 rZERO (by decide), e5, e7]
    and_intros <;> assumption
  have f5 : ∀ t, t ≠ 1 → σ5 t = σ4 t := fun t ht => funext fun i => by
    rw [hσ5]; exact runOps_frame low mk4 (by unfold mk4; decide) σ4 ht i
  have r5 : ∀ r, r ∉ Emk → σ5 1 r = σ4 1 r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; simp [hr]
  have k4 : ∀ r, r ∉ Emk → σ5 1 r = σ₀ 1 r := fun r hr => by rw [r5 r hr, r4 r hr, k3 r hr]
  have g51 : σ5 1 rCT = 9 := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; norm_num
  have g52 : σ5 1 rCB = (key : ℤ) * L := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]
    norm_num [r4' rKL (by decide), r4' rZERO (by decide), g31, k3 rZERO (by decide), e7]
  have g53 : σ5 1 rWT = f := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; norm_num [r4' rWT (by decide), g34]
  have g54 : σ5 1 rWP = 4 + (na : ℤ) * n2 := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]
    norm_num [r4' rNA (by decide), r4' rN2 (by decide), g39, k3 rN2 (by decide), e5]
  have g55 : σ5 1 rDELTA = 0 := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; norm_num [r4' rDELTA (by decide), g36]
  have g56 : σ5 1 rT = 0 := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; norm_num
  have g57 : σ5 1 rTR = (nb : ℤ) * n2 := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]
    norm_num [r4' rNB (by decide), r4' rN2 (by decide), g3a, k3 rN2 (by decide), e5]
  have g58 : σ5 1 rG = f := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; norm_num [r4' rG (by decide), g3b]
  have g59 : σ5 1 rNF = f + 1 := by
    rw [hσ5]; simp only [mk4, runOps, Op.sem, vupd_apply]; norm_num [r4' rNF (by decide), g3c]
  have c9 : ∀ u, σ5 9 u = σ₀ 9 u := fun u => by
    rw [f5 9 (by norm_num), f4 9 (by norm_num) (by omega), f3 9 (by norm_num), f2 9 (by omega),
      f1 9 (by norm_num)]
  -- step 6: copy the right strings
  refine VT_stepG (VT_mapLoop (K := K) (low := low) Wb 9 (key * L) f (4 + na * n2) (nb * n2) 0)
    ?_ (fun σ6 hσ6 => ?_)
  · refine ⟨by simp [g51], by rw [g52]; push_cast; ring, by rw [g53],
      by rw [g54]; push_cast; ring, by simp [g56], by rw [g57]; push_cast; ring,
      by rw [k4 rONE (by decide), e8], by simp [g55], by rw [k4 rTHREE (by decide), e10],
      by norm_num, by omega, by omega, hfK, by omega, by simpa using w9', by push_cast; exact wKL,
      wf, by push_cast; exact wWP, by push_cast; exact wm2, w0', w3', fun t ht => ⟨?_, ?_⟩,
      fun t ht => ?_⟩
    · have : (t : ℤ) ≤ (nb : ℤ) * n2 := by exact_mod_cast ht
      exact wl _ (by positivity) (by push_cast; linarith)
    · have : (t : ℤ) ≤ (nb : ℤ) * n2 := by exact_mod_cast ht
      exact wl _ (by positivity) (by push_cast; linarith)
    · rw [c9]; rcases hBc t ht with h | h | h <;> rw [h] <;> simp [w0', w1', w2'] <;> omega
  have f6 : ∀ t, t ≠ 1 → t ≠ f → σ6 t = σ5 t := fun t ht htf => funext fun i => by
    rw [hσ6.frame ht, mapF_ne _ _ _ _ _ _ _ _ htf]
  have r6 : ∀ r, r ∉ [rA, rX, rT, rTR] → σ6 1 r = σ5 1 r := fun r hr => by
    rw [hσ6.reg hr]; exact mapF_ne _ _ _ _ _ _ _ _ q1 _
  have h6f : ∀ i, σ6 f i = if 4 + na * n2 ≤ i ∧ i < 4 + na * n2 + nb * n2 then
      (σ₀ 9 (key * L + (i - (4 + na * n2))) + 0) % 3 else σ4 f i := fun i => by
    rw [hσ6.frame (by omega)]; simp only [mapF, true_and, c9]
    rw [f5 f (by omega)]
  have h6G : σ6 1 rG = f := by rw [r6 rG (by decide), g58]
  -- the call input
  have hfr : ∀ i, σ6 f i =
      initMem (pmWords (Aof σ₀ (key * L + lo * n2) n2 na) (Bof σ₀ (key * L) n2 nb)) i := by
    refine frame_eq_initMem (σ6 f) n2 na nb _ _ (by simp [Aof]) (by simp [Bof]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h6f, if_neg (by omega), h4f, if_neg (by omega), h2f]; simp
    · rw [h6f, if_neg (by omega), h4f, if_neg (by omega), h2f]; simp
    · rw [h6f, if_neg (by omega), h4f, if_neg (by omega), h2f]; simp
    · rw [h6f, if_neg (by omega), h4f, if_neg (by omega), h2f]; simp
    · intro j hj t ht
      have hu : j * n2 + t < na * n2 := lt_blk hj ht le_rfl
      rw [h6f, if_neg (by omega), h4f, if_pos ⟨by omega, by omega⟩,
        show 4 + j * n2 + t - 4 = j * n2 + t by omega]
      have hv := hAc _ hu
      rw [show key * L + lo * n2 + (j * n2 + t) = key * L + lo * n2 + j * n2 + t by ring] at hv ⊢
      rw [mod3_of (by rcases hv with h | h <;> simp [h])]
      rw [Aof_get]
      exact (bw_of hv).symm
    · intro j hj t ht
      have hu : j * n2 + t < nb * n2 := lt_blk hj ht le_rfl
      rw [h6f, if_pos ⟨by omega, by omega⟩,
        show 4 + na * n2 + j * n2 + t - (4 + na * n2) = j * n2 + t by omega]
      have hv := hBc _ hu
      rw [show key * L + (j * n2 + t) = key * L + j * n2 + t by ring] at hv ⊢
      rw [mod3_of hv]
      rw [Bof_get]
      exact (qw_qOf hv).symm
    · intro i hi
      have e9 : n2 * (na + nb) = na * n2 + nb * n2 := by ring
      rw [h6f, if_neg (by omega), h4f, if_neg (by omega), h2f]
      simp only [show ¬ i = 3 by omega, show ¬ i = 2 by omega, show ¬ i = 1 by omega,
        show ¬ i = 0 by omega, if_false]
  -- step 7: the call
  refine VT_stepG ((VT_from (VT_call (K := K) (low := low) hQ ho hct (rg := rG) (by norm_num)) σ6
    ⟨by rw [h6G]; push_cast; omega, by rw [h6G]; exact_mod_cast hfK,
      by rw [h6G, Int.toNat_natCast]; exact hfr⟩).costc
    (c' := 3 * Pc K (wordLen (f : ℤ)) + 200 * (2 * wordLen (K : ℤ) + 20) * T)
    (le_of_eq (by rw [h6G]))) rfl (fun σ7 hσ7 => ?_)
  obtain ⟨qm, e7', hq⟩ := hσ7
  rw [h6G, Int.toNat_natCast] at e7'
  have hq1 : qm 1 = v := by
    have := (outputOf_cells hq).2 0 (by rw [hout]; simp)
    rw [this]; simp [hout]
  have s71 : σ7 1 = σ6 1 := by rw [e7', Function.update_of_ne q1]
  have s7f : σ7 f = qm := by rw [e7', Function.update_self]
  -- step 8: read the answer
  refine VT_last (VT_ops (K := K) (low := low) Wb mk5 (by unfold mk5; decide)) ?_
    (fun σ8 hσ8 => ?_)
  · simp only [mk5, okOps, Op.ok, s71, h6G, Int.toNat_natCast, s7f]
    rw [r6 rONE (by decide), k4 rONE (by decide), e8]
    and_intros
    all_goals first | assumption | positivity | (exact_mod_cast hfK) | omega |
      (simp only [toNat_lit1, hq1, Int.toNat_one]; exact hv) | trivial | (norm_num; done)
  rw [hσ8]
  simp only [mk5, runOps, Op.sem, s71, h6G, Int.toNat_natCast, s7f, r6 rONE (by decide),
    k4 rONE (by decide), e8, toNat_lit1]
  refine ⟨qm, ?_, ?_, hq, by rw [vupd_apply]; simp [hq1, s71, h6G], ?_⟩
  · refine AgF.of (fun t ht htf => ?_) (fun r hr => ?_)
    · funext i
      rw [vupd_ne_t _ _ _ _ _ _ ht, e7', Function.update_of_ne htf, f6 t ht htf, f5 t ht,
        f4 t ht htf, f3 t ht, f2 t htf, f1 t ht]
    · have : r ≠ rRES := fun e => hr (by rw [e]; decide)
      rw [vupd_reg_ne _ _ _ _ this, s71, r6 r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h <;> simp [h])), k4 r hr]
  · funext i; rw [vupd_ne_t _ _ _ _ _ _ (Ne.symm q1), s7f]
  · rw [vupd_reg_ne _ _ _ _ (by decide), s71, r6 rNF (by decide), g59]

end Call

end L28
end SubsetSumPartialMatch.SubsetSum


