-- Prove2me | Definitions.hex_64.hex_1f.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_D
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:26:51.331926+00:00
-- url     : https://prove2.me/theorems/641f8f86-c4aa-4567-952b-1af33c868e8c
-- title:
--   L28 library D: pass invariant and straight-line micro-ops
-- statement:
--   The invariant of the bucketing pass of library C after $i$ records (bucket contents are the translated strings of distinct-code records of each key, every record with a live key is represented by a record with the same code, the key list enumerates the nonempty buckets), its preservation, and the full pass-loop triple. Also a small language of register micro-operations with functional semantics and a triple for running a list of them.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_5a.hex_ad.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_C


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

/-! ## Arithmetic of codes and dedupe indices -/

theorem dig_nonneg (x δ : ℤ) : 0 ≤ dig x δ := Int.emod_nonneg _ (by norm_num)
theorem dig_lt (x δ : ℤ) : dig x δ < 3 := Int.emod_lt_of_pos _ (by norm_num)

theorem codev_bounds (X : ℕ → ℤ) (m b : ℕ) (δ : ℤ) :
    0 ≤ codev X m b δ ∧ codev X m b δ < 3 ^ m := by
  induction m with
  | zero => simp [codev]
  | succ m ih =>
    simp only [codev, Finset.sum_range_succ] at ih ⊢
    have h1 := dig_nonneg (X (b + m)) δ
    have h2 := dig_lt (X (b + m)) δ
    have h3 : (0 : ℤ) < 3 ^ m := by positivity
    constructor
    · nlinarith
    · rw [pow_succ]; nlinarith

theorem di_inj {k k' c c' P : ℤ} (hk : 0 ≤ k) (hk' : 0 ≤ k') (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hcP : c < P) (hcP' : c' < P) (h : (k * P + c).toNat = (k' * P + c').toNat) :
    k = k' ∧ c = c' := by
  have hP : 0 < P := lt_of_le_of_lt hc hcP
  have e : k * P + c = k' * P + c' := by
    have h1 : 0 ≤ k * P + c := by positivity
    have h2 : 0 ≤ k' * P + c' := by positivity
    omega
  have q1 : (k * P + c) / P = k := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hP.ne', Int.ediv_eq_zero_of_lt hc hcP, zero_add]
  have q2 : (k' * P + c') / P = k' := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hP.ne', Int.ediv_eq_zero_of_lt hc' hcP', zero_add]
  have hkk : k = k' := by rw [← q1, ← q2, e]
  subst hkk
  exact ⟨rfl, by linarith⟩

/-! ## The pass invariant -/

def keyN (p : PassP) (X : ℕ → ℤ) (i : ℕ) : ℕ := (keyOf p X i).toNat

def wordOf (p : PassP) (X : ℕ → ℤ) (i t : ℕ) : ℤ :=
  if t < p.d then 1 else dig (X (p.b0 + i * p.n + (t - p.d))) p.δ

/-- The guard of record `i` (the right pass only keeps keys present on the left). -/
def gd (p : PassP) (σ₀ : St) (i : ℕ) : Prop := 0 < σ₀ 10 (keyN p (σ₀ 2) i) + p.gl

def KSInv (σ : St) (TC nk : ℕ) : Prop :=
  (∀ e < nk, 0 ≤ σ 6 e ∧ 0 < σ TC (σ 6 e).toNat) ∧
  (∀ e < nk, ∀ e' < nk, σ 6 e = σ 6 e' → e = e') ∧
  (∀ k, 0 < σ TC k → ∃ e < nk, σ 6 e = k)

/-- Origin of the `j`-th string of key group `k`. -/
def orig (p : PassP) (σ : St) (k j : ℕ) : ℕ := (σ p.TO (k * p.L + j)).toNat

def GroupInv (p : PassP) (σ₀ σ : St) (i k : ℕ) : Prop :=
  (∀ j < (σ p.TC k).toNat, 0 ≤ σ p.TO (k * p.L + j) ∧ orig p σ k j < i ∧
    keyN p (σ₀ 2) (orig p σ k j) = k ∧ gd p σ₀ (orig p σ k j) ∧
    ∀ t < p.n2, σ p.TM (k * p.L + j * p.n2 + t) = wordOf p (σ₀ 2) (orig p σ k j) t) ∧
  (∀ j < (σ p.TC k).toNat, ∀ j' < (σ p.TC k).toNat,
    codeOf p (σ₀ 2) (orig p σ k j) = codeOf p (σ₀ 2) (orig p σ k j') → j = j') ∧
  (∀ i' < i, gd p σ₀ i' → keyN p (σ₀ 2) i' = k →
    ∃ j < (σ p.TC k).toNat, codeOf p (σ₀ 2) (orig p σ k j) = codeOf p (σ₀ 2) i')

def PInv (p : PassP) (σ₀ : St) (i : ℕ) (σ : St) : Prop :=
  (∀ t j, (t = 1 → j ∉ Ebody ∧ j ≠ rI ∧ j ≠ rIR) → t ≠ p.TD → t ≠ p.TC → t ≠ p.TM →
    t ≠ p.TO → t ≠ 6 → σ t j = σ₀ t j) ∧
  (p.ko = 0 → ∃ nk ≤ i, σ 1 rNK = nk ∧ KSInv σ p.TC nk) ∧
  (p.ko ≠ 0 → σ 1 rNK = σ₀ 1 rNK ∧ ∀ j, σ 6 j = σ₀ 6 j) ∧
  (∀ k, 0 ≤ σ p.TC k ∧ σ p.TC k ≤ i ∧ GroupInv p σ₀ σ i k) ∧
  (∀ x, (σ p.TD x = 0 ∨ σ p.TD x = 1) ∧
    (σ p.TD x ≠ 0 ↔ ∃ i' < i, gd p σ₀ i' ∧ x = diOf p (σ₀ 2) i'))

/-! ## Evaluating `appG` -/

section AppG
variable (σ : St) (TD TC TM TO di key c L n2 d m3 b i nk : ℕ) (δ : ℤ) (new : Prop) [Decidable new]

structure Tags (TD TC TM TO : ℕ) : Prop where
  dc : TD ≠ TC
  dm : TD ≠ TM
  do' : TD ≠ TO
  d6 : TD ≠ 6
  cm : TC ≠ TM
  co : TC ≠ TO
  c6 : TC ≠ 6
  mo : TM ≠ TO
  m6 : TM ≠ 6
  o6 : TO ≠ 6
  d7 : TD ≠ 7
  m7 : TM ≠ 7
  d2 : TD ≠ 2
  c2 : TC ≠ 2
  m2 : TM ≠ 2
  o2 : TO ≠ 2
  c7 : TC ≠ 7
  o7 : TO ≠ 7
  d1 : TD ≠ 1
  c1 : TC ≠ 1
  m1 : TM ≠ 1
  o1 : TO ≠ 1

variable {TD TC TM TO} (hT : Tags TD TC TM TO)
include hT

theorem appG_TC (j : ℕ) : appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new TC j =
    if j = key then (c : ℤ) + 1 else σ TC j := by
  unfold appG
  simp only [vupd_apply, mapF, hT.co.symm, hT.co, hT.cm, false_and, if_false, true_and]
  split_ifs <;> simp_all [vupd_apply, hT.dc.symm, hT.c6]

theorem appG_TO (j : ℕ) : appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new TO j =
    if j = key * L + c then (i : ℤ) else σ TO j := by
  unfold appG
  simp only [vupd_apply, mapF, hT.co.symm, hT.mo.symm, false_and, if_false, true_and]
  split_ifs <;> simp_all [vupd_apply, hT.do'.symm, hT.o6]

theorem appG_TD (j : ℕ) : appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new TD j =
    if j = di then 1 else σ TD j := by
  unfold appG
  simp only [vupd_apply, mapF, hT.dc, hT.do', hT.dm, false_and, if_false]
  split_ifs <;> simp_all [vupd_apply, hT.d6]

theorem appG_6 (j : ℕ) : appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new 6 j =
    if new ∧ j = nk then (key : ℤ) else σ 6 j := by
  unfold appG
  simp only [vupd_apply, mapF, hT.c6.symm, hT.o6.symm, hT.m6.symm, false_and, if_false]
  split_ifs <;> simp_all [vupd_apply, hT.d6.symm]

theorem appG_TM (hz : ∀ x, σ 7 x = 0) (j : ℕ) : appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new TM j =
    if key * L + c * n2 ≤ j ∧ j < key * L + c * n2 + d then 1
    else if key * L + c * n2 + d ≤ j ∧ j < key * L + c * n2 + d + m3 then
      dig (σ 2 (b + (j - (key * L + c * n2 + d)))) δ
    else σ TM j := by
  have e7 : ∀ x, (if new then vupd (vupd σ TD di 1) 6 nk key else vupd σ TD di 1) 7 x = σ 7 x := by
    intro x; split_ifs <;> simp [vupd_apply, hT.d7.symm]
  have e2 : ∀ x, (if new then vupd (vupd σ TD di 1) 6 nk key else vupd σ TD di 1) 2 x = σ 2 x := by
    intro x; split_ifs <;> simp [vupd_apply, hT.d2.symm]
  have eM : ∀ x, (if new then vupd (vupd σ TD di 1) 6 nk key else vupd σ TD di 1) TM x = σ TM x := by
    intro x; split_ifs <;> simp [vupd_apply, hT.dm.symm, hT.m6]
  unfold appG
  simp only [vupd_apply, hT.cm.symm, hT.mo, false_and, if_false]
  simp only [mapF, true_and, hT.m2.symm, hT.m7.symm, false_and, if_false, e7, e2, eM, hz, zero_add]
  split_ifs <;> first | rfl | omega | (simp [dig]) | skip

theorem appG_other (t j : ℕ) (h1 : t ≠ TD) (h2 : t ≠ TC) (h3 : t ≠ TM) (h4 : t ≠ TO)
    (h5 : t ≠ 6) : appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new t j = σ t j := by
  unfold appG
  simp only [vupd_apply, mapF, h2, h4, h3, false_and, if_false]
  split_ifs <;> simp [vupd_apply, h1, h5]

end AppG

theorem blk_ne {L k k' x y : ℕ} (hx : x < L) (hy : y < L) (hk : k ≠ k') : k * L + x ≠ k' * L + y := by
  intro h
  have h1 : (k * L + x) / L = k := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
  have h2 : (k' * L + y) / L = k' := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  exact hk (by rw [← h1, ← h2, h])

theorem lt_blk {N n2 L j t : ℕ} (hj : j < N) (ht : t < n2) (h : N * n2 ≤ L) : j * n2 + t < L := by
  have : (j + 1) * n2 ≤ N * n2 := Nat.mul_le_mul_right _ hj
  nlinarith

/-- Equal dedupe indices mean equal keys and codes. -/
theorem diOf_inj (p : PassP) (X : ℕ → ℤ) {i i' : ℕ} (hk : 0 ≤ keyOf p X i) (hk' : 0 ≤ keyOf p X i')
    (h : diOf p X i = diOf p X i') : keyOf p X i = keyOf p X i' ∧ codeOf p X i = codeOf p X i' :=
  di_inj hk hk' (codev_bounds _ _ _ _).1 (codev_bounds _ _ _ _).1 (codev_bounds _ _ _ _).2
    (codev_bounds _ _ _ _).2 h

theorem blk_eq {L k k' x : ℕ} (hx : x < L) (h1 : k' * L ≤ k * L + x) (h2 : k * L + x < k' * L + L) :
    k = k' := by
  by_contra hne
  exact blk_ne (x := x) (y := k * L + x - k' * L) hx (by omega) hne (by omega)

/-- Static hypotheses of a pass. -/
structure PassH (p : PassP) (σ₀ : St) (N : ℕ) : Prop where
  tags : Tags p.TD p.TC p.TM p.TO
  side : (p.gl = 1 ∧ p.ko = 0 ∧ p.TC = 10 ∧ ∀ k, σ₀ 10 k = 0) ∨
    (p.gl = 0 ∧ p.ko = 1 ∧ p.TD ≠ 10 ∧ p.TC ≠ 10 ∧ p.TM ≠ 10 ∧ p.TO ≠ 10)
  hd : p.n2 = p.d + p.m3
  hNL : N * p.n2 ≤ p.L
  hNL' : N ≤ p.L
  hz : ∀ x, σ₀ 7 x = 0
  hkey : ∀ i < N, 0 ≤ keyOf p (σ₀ 2) i

theorem keyN_eq {p : PassP} {X : ℕ → ℤ} {i i' : ℕ} (h : 0 ≤ keyOf p X i) (h' : 0 ≤ keyOf p X i')
    (e : keyN p X i = keyN p X i') : keyOf p X i = keyOf p X i' := by
  unfold keyN at e; omega

theorem diOf_of_eq {p : PassP} {X : ℕ → ℤ} {i i' : ℕ} (hk : keyOf p X i = keyOf p X i')
    (hc : codeOf p X i = codeOf p X i') : diOf p X i = diOf p X i' := by
  unfold diOf; rw [hk, hc]

/-- Facts shared by both cases of a step. -/
theorem PInv.basic {p : PassP} {σ₀ σ : St} {i N : ℕ} (H : PassH p σ₀ N) (hI : PInv p σ₀ i σ) :
    σ 2 = σ₀ 2 ∧ (∀ x, σ 7 x = 0) ∧
    (0 < σ 10 (keyN p (σ₀ 2) i) + p.gl ↔ gd p σ₀ i) := by
  obtain ⟨P1, -, -, P4, -⟩ := hI
  have hT := H.tags
  refine ⟨funext fun j => P1 2 j (by norm_num) hT.d2.symm hT.c2.symm hT.m2.symm hT.o2.symm
    (by norm_num), fun x => by
      rw [P1 7 x (by norm_num) hT.d7.symm hT.c7.symm hT.m7.symm hT.o7.symm (by norm_num), H.hz],
    ?_⟩
  unfold gd
  rcases H.side with ⟨g1, -, tc, h0⟩ | ⟨-, -, a, b, c, d⟩
  · have := (P4 (keyN p (σ₀ 2) i)).1
    rw [tc] at this
    rw [g1, h0]; constructor <;> intro <;> omega
  · rw [P1 10 _ (by norm_num) (Ne.symm a) (Ne.symm b) (Ne.symm c) (Ne.symm d) (by norm_num)]

theorem PInv_stepA {p : PassP} {σ₀ σ σ' : St} {i N nk : ℕ} (H : PassH p σ₀ N) (hi : i < N)
    (hI : PInv p σ₀ i σ) (hnk : σ 1 rNK = nk)
    (hcase : ¬(0 < σ 10 (keyN p (σ₀ 2) i) + p.gl ∧ σ p.TD (diOf p (σ₀ 2) i) ≤ 0))
    (hA : Agr σ σ' Ebody) (hnk' : σ' 1 rNK = nk) : PInv p σ₀ (i + 1) σ' := by
  obtain ⟨hX, h7, hg⟩ := hI.basic H
  obtain ⟨P1, P3, P3', P4, P5⟩ := hI
  have hT := H.tags
  have fr : ∀ t, t ≠ 1 → σ' t = σ t := fun t ht => funext fun j => hA.frame ht j
  -- if the guard holds, the record is a duplicate
  have hdup : gd p σ₀ i → ∃ i'' < i, gd p σ₀ i'' ∧ diOf p (σ₀ 2) i = diOf p (σ₀ 2) i'' := by
    intro hgi
    have h1 := hg.mpr hgi
    have h2 : σ p.TD (diOf p (σ₀ 2) i) ≠ 0 := by
      intro h0; exact hcase ⟨h1, by rw [h0]⟩
    exact (P5 _).2.mp h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t j h1 h2 h3 h4 h5 h6
    by_cases ht : t = 1
    · subst ht; rw [hA.reg (h1 rfl).1]; exact P1 1 j h1 h2 h3 h4 h5 h6
    · rw [fr t ht]; exact P1 t j h1 h2 h3 h4 h5 h6
  · intro hko
    obtain ⟨nk0, hle, e, ks⟩ := P3 hko
    refine ⟨nk0, by omega, by rw [hnk', ← hnk, e], ?_⟩
    unfold KSInv; rw [fr 6 (by norm_num), fr p.TC hT.c1]; exact ks
  · intro hko
    obtain ⟨e, e6⟩ := P3' hko
    exact ⟨by rw [hnk', ← hnk, e], fun j => by rw [fr 6 (by norm_num)]; exact e6 j⟩
  · intro k
    obtain ⟨q1, q2, ⟨g1, g2, g3⟩⟩ := P4 k
    have eC := fr p.TC hT.c1
    have eO := fr p.TO hT.o1
    have eM := fr p.TM hT.m1
    refine ⟨by rw [eC]; exact q1, by rw [eC]; omega, ?_, ?_, ?_⟩
    · intro j hj
      rw [eC] at hj
      obtain ⟨a1, a2, a3, a4, a5⟩ := g1 j hj
      unfold orig at *
      rw [eO, eM]
      exact ⟨a1, by omega, a3, a4, a5⟩
    · intro j hj j' hj'
      rw [eC] at hj hj'
      unfold orig at *; rw [eO]; exact g2 j hj j' hj'
    · intro i' hi' hgd hk
      unfold orig at *; rw [eC, eO]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
      · exact g3 i' hlt hgd hk
      · obtain ⟨i'', hi'', hgd'', hdi⟩ := hdup hgd
        obtain ⟨ek, ec⟩ := diOf_inj p _ (H.hkey _ hi) (H.hkey _ (by omega)) hdi
        obtain ⟨j, hj, hcj⟩ := g3 i'' hi'' hgd'' (by unfold keyN; rw [← ek]; exact hk)
        exact ⟨j, hj, by rw [hcj, ec]⟩
  · intro x
    rw [fr p.TD hT.d1]
    refine ⟨(P5 x).1, ?_⟩
    rw [(P5 x).2]
    constructor
    · rintro ⟨i', hi', h⟩; exact ⟨i', by omega, h⟩
    · rintro ⟨i', hi', hgd, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
      · exact ⟨i', hlt, hgd, rfl⟩
      · obtain ⟨i'', hi'', hgd'', hdi⟩ := hdup hgd
        exact ⟨i'', hi'', hgd'', hdi⟩

theorem PInv_stepB {p : PassP} {σ₀ σ σ' : St} {i N nk : ℕ} (H : PassH p σ₀ N) (hi : i < N)
    (hI : PInv p σ₀ i σ) (hnk : σ 1 rNK = nk)
    (hcase : 0 < σ 10 (keyN p (σ₀ 2) i) + p.gl ∧ σ p.TD (diOf p (σ₀ 2) i) ≤ 0)
    (hA : Agr (appG σ p.TD p.TC p.TM p.TO (diOf p (σ₀ 2) i) (keyN p (σ₀ 2) i)
      (σ p.TC (keyN p (σ₀ 2) i)).toNat p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ
      (((σ p.TC (keyN p (σ₀ 2) i)).toNat : ℤ) + p.ko ≤ 0)) σ' Ebody)
    (hnk' : σ' 1 rNK = if ((σ p.TC (keyN p (σ₀ 2) i)).toNat : ℤ) + p.ko ≤ 0
      then (nk : ℤ) + 1 else nk) : PInv p σ₀ (i + 1) σ' := by
  obtain ⟨hX, h7, hg⟩ := hI.basic H
  obtain ⟨P1, P3, P3', P4, P5⟩ := hI
  have hT := H.tags
  set X := σ₀ 2 with hXd
  set key := keyN p X i with hkeyd
  set di := diOf p X i with hdid
  set c := (σ p.TC key).toNat with hcd
  have hc0 := (P4 key).1
  have hcle := (P4 key).2.1
  have hc : σ p.TC key = c := by rw [hcd]; exact (Int.toNat_of_nonneg hc0).symm
  have hci : c ≤ i := by omega
  set A := appG σ p.TD p.TC p.TM p.TO di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ
    ((c : ℤ) + p.ko ≤ 0) with hAd
  have fr : ∀ t j, t ≠ 1 → σ' t j = A t j := fun t j ht => hA.frame ht j
  have gdi : gd p σ₀ i := hg.mp hcase.1
  have di0 : σ p.TD di = 0 := by rcases (P5 di).1 with h | h <;> [exact h; (rw [h] at hcase; linarith [hcase.2])]
  have hfresh : ∀ i' < i, gd p σ₀ i' → diOf p X i' ≠ di := by
    intro i' hi' hgd e
    exact ((P5 di).2.mpr ⟨i', hi', hgd, e.symm⟩) di0
  have hL : c < p.L := by have := H.hNL'; omega
  have eC : ∀ k, σ' p.TC k = if k = key then (c : ℤ) + 1 else σ p.TC k := fun k => by
    rw [fr _ _ hT.c1]; exact appG_TC σ di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ ((c : ℤ) + p.ko ≤ 0) hT k
  have eO : ∀ x, σ' p.TO x = if x = key * p.L + c then (i : ℤ) else σ p.TO x := fun x => by
    rw [fr _ _ hT.o1]; exact appG_TO σ di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ ((c : ℤ) + p.ko ≤ 0) hT x
  have eD : ∀ x, σ' p.TD x = if x = di then 1 else σ p.TD x := fun x => by
    rw [fr _ _ hT.d1]; exact appG_TD σ di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ ((c : ℤ) + p.ko ≤ 0) hT x
  have e6 : ∀ x, σ' 6 x = if (c : ℤ) + p.ko ≤ 0 ∧ x = nk then (key : ℤ) else σ 6 x := fun x => by
    rw [fr _ _ (by norm_num)]; exact appG_6 σ di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ ((c : ℤ) + p.ko ≤ 0) hT x
  have eM : ∀ x, σ' p.TM x =
      if key * p.L + c * p.n2 ≤ x ∧ x < key * p.L + c * p.n2 + p.d then 1
      else if key * p.L + c * p.n2 + p.d ≤ x ∧ x < key * p.L + c * p.n2 + p.d + p.m3 then
        dig (X (p.b0 + i * p.n + (x - (key * p.L + c * p.n2 + p.d)))) p.δ
      else σ p.TM x := fun x => by
    rw [fr _ _ hT.m1, ← hX]; exact appG_TM σ di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ ((c : ℤ) + p.ko ≤ 0) hT h7 x
  have hpos_hi : key * p.L + c * p.n2 + p.n2 ≤ key * p.L + p.L := by
    have := lt_blk (j := c) (t := 0) (N := N) (n2 := p.n2) (L := p.L) (by omega)
    by_cases h0 : p.n2 = 0
    · simp [h0]
    · have := lt_blk (j := c) (t := p.n2 - 1) (N := N) (L := p.L) (by omega) (by omega) H.hNL
      omega
  have hd := H.hd
  have hNL' := H.hNL'
  have eCk : σ' p.TC key = (c : ℤ) + 1 := by rw [eC]; exact if_pos rfl
  have eCo : ∀ k, k ≠ key → σ' p.TC k = σ p.TC k := fun k hk => by rw [eC]; exact if_neg hk
  have eOc : σ' p.TO (key * p.L + c) = i := by rw [eO]; exact if_pos rfl
  have eOo : ∀ x, x ≠ key * p.L + c → σ' p.TO x = σ p.TO x := fun x hx => by
    rw [eO]; exact if_neg hx
  have e6' : ∀ x, x ≠ nk → σ' 6 x = σ 6 x := fun x hx => by
    rw [e6]; exact if_neg (fun h => hx h.2)
  have hM_old : ∀ x, ¬(key * p.L + c * p.n2 ≤ x ∧ x < key * p.L + c * p.n2 + p.n2) →
      σ' p.TM x = σ p.TM x := by
    intro x hx
    have h1 : ¬(key * p.L + c * p.n2 ≤ x ∧ x < key * p.L + c * p.n2 + p.d) := by
      rintro ⟨a, b⟩; exact hx ⟨by omega, by omega⟩
    have h2 : ¬(key * p.L + c * p.n2 + p.d ≤ x ∧ x < key * p.L + c * p.n2 + p.d + p.m3) := by
      rintro ⟨a, b⟩; exact hx ⟨by omega, by omega⟩
    rw [eM, if_neg h1, if_neg h2]
  have hTCpos : ∀ k, 0 < σ p.TC k → 0 < σ' p.TC k := by
    intro k h
    by_cases hk : k = key
    · rw [hk, eCk]; positivity
    · rw [eCo k hk]; exact h
  have hTCback : ∀ k, 0 < σ' p.TC k → k = key ∨ 0 < σ p.TC k := by
    intro k h
    by_cases hk : k = key
    · exact Or.inl hk
    · rw [eCo k hk] at h; exact Or.inr h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t j h1 h2 h3 h4 h5 h6
    have eA : A t j = σ t j := appG_other σ di key c p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ
      ((c : ℤ) + p.ko ≤ 0) hT t j h2 h3 h4 h5 h6
    by_cases ht : t = 1
    · subst ht; rw [hA.reg (h1 rfl).1, eA]; exact P1 1 j h1 h2 h3 h4 h5 h6
    · rw [fr t j ht, eA]; exact P1 t j h1 h2 h3 h4 h5 h6
  · intro hko
    obtain ⟨nk0, hle, e, ks⟩ := P3 hko
    have hnk0 : nk0 = nk := by
      have : (nk0 : ℤ) = nk := e.symm.trans hnk
      exact_mod_cast this
    subst nk0
    obtain ⟨k1, k2, k3⟩ := ks
    by_cases hc0' : c = 0
    · have hn : (c : ℤ) + p.ko ≤ 0 := by rw [hko, hc0']; norm_num
      have e6n : σ' 6 nk = key := by rw [e6]; exact if_pos ⟨hn, rfl⟩
      have hv : ∀ e < nk, σ 6 e ≠ key := fun e he h => by
        have := (k1 e he).2
        rw [h, Int.toNat_natCast, hc, hc0'] at this; norm_num at this
      refine ⟨nk + 1, by omega, by rw [hnk', if_pos hn]; norm_num, ?_, ?_, ?_⟩
      · intro e he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
        · rw [e6' e (by omega)]
          exact ⟨(k1 e hlt).1, hTCpos _ (k1 e hlt).2⟩
        · rw [heq, e6n, Int.toNat_natCast, eCk]; exact ⟨by positivity, by positivity⟩
      · intro e he e' he' hee
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with h1 | h1 <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp he' with h2 | h2
        · rw [e6' e (by omega), e6' e' (by omega)] at hee; exact k2 e h1 e' h2 hee
        · rw [e6' e (by omega), h2, e6n] at hee; exact absurd hee (hv e h1)
        · rw [e6' e' (by omega), h1, e6n] at hee; exact absurd hee.symm (hv e' h2)
        · omega
      · intro k hk
        rcases hTCback k hk with h | h
        · exact ⟨nk, by omega, by rw [e6n, h]⟩
        · obtain ⟨e, he, hek⟩ := k3 k h
          exact ⟨e, by omega, by rw [e6' e (by omega)]; exact hek⟩
    · have hn : ¬((c : ℤ) + p.ko ≤ 0) := by rw [hko]; omega
      refine ⟨nk, by omega, by rw [hnk', if_neg hn], ?_, ?_, ?_⟩
      · intro e he
        rw [e6' e (by omega)]
        exact ⟨(k1 e he).1, hTCpos _ (k1 e he).2⟩
      · intro e he e' he' hee
        rw [e6' e (by omega), e6' e' (by omega)] at hee; exact k2 e he e' he' hee
      · intro k hk
        have hk' : 0 < σ p.TC k := by
          rcases hTCback k hk with h | h
          · rw [h, hc]; omega
          · exact h
        obtain ⟨e, he, hek⟩ := k3 k hk'
        exact ⟨e, he, by rw [e6' e (by omega)]; exact hek⟩
  · intro hko
    obtain ⟨e, e6o⟩ := P3' hko
    have hko1 : p.ko = 1 := by
      rcases H.side with ⟨-, h, -⟩ | ⟨-, h, -⟩
      · exact absurd h hko
      · exact h
    have hn : ¬((c : ℤ) + p.ko ≤ 0) := by rw [hko1]; omega
    refine ⟨by rw [hnk', if_neg hn, ← hnk, e], fun j => ?_⟩
    rw [e6]; exact (if_neg (fun h => hn h.1)).trans (e6o j)
  · intro k
    obtain ⟨q1, q2, ⟨g1, g2, g3⟩⟩ := P4 k
    by_cases hk : k = key
    · subst hk
      have eCn : (σ' p.TC key).toNat = c + 1 := by rw [eCk]; omega
      have origj : ∀ j < c, orig p σ' key j = orig p σ key j := fun j hj => by
        unfold orig; rw [eOo _ (by omega)]
      have origc : orig p σ' key c = i := by unfold orig; rw [eOc]; simp
      refine ⟨by rw [eCk]; positivity, by rw [eCk]; push_cast; omega, ?_, ?_, ?_⟩
      · intro j hj
        rw [eCn] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hjc
        · obtain ⟨a1, a2, a3, a4, a5⟩ := g1 j hj
          rw [origj j hj, eOo _ (by omega)]
          refine ⟨a1, by omega, a3, a4, fun t ht => ?_⟩
          have : j * p.n2 + t < c * p.n2 := by nlinarith
          rw [hM_old _ (by omega)]; exact a5 t ht
        · subst j
          rw [origc, eOc]
          refine ⟨by positivity, by omega, rfl, gdi, fun t ht => ?_⟩
          unfold wordOf
          by_cases htd : t < p.d
          · have hh : key * p.L + c * p.n2 ≤ key * p.L + c * p.n2 + t ∧
                key * p.L + c * p.n2 + t < key * p.L + c * p.n2 + p.d := ⟨by omega, by omega⟩
            rw [eM, if_pos hh, if_pos htd]
          · have hh1 : ¬(key * p.L + c * p.n2 ≤ key * p.L + c * p.n2 + t ∧
                key * p.L + c * p.n2 + t < key * p.L + c * p.n2 + p.d) := by
              rintro ⟨-, b⟩; omega
            have hh2 : key * p.L + c * p.n2 + p.d ≤ key * p.L + c * p.n2 + t ∧
                key * p.L + c * p.n2 + t < key * p.L + c * p.n2 + p.d + p.m3 := ⟨by omega, by omega⟩
            rw [eM, if_neg hh1, if_pos hh2, if_neg htd,
              show key * p.L + c * p.n2 + t - (key * p.L + c * p.n2 + p.d) = t - p.d by omega]
      · intro j hj j' hj' hcode
        rw [eCn] at hj hj'
        have hneq : ∀ j < c, codeOf p X (orig p σ key j) ≠ codeOf p X i := by
          intro j hj e
          obtain ⟨a1, a2, a3, a4, a5⟩ := g1 j hj
          have hk1 := keyN_eq (H.hkey _ (by omega)) (H.hkey _ hi) a3
          exact hfresh _ a2 a4 (diOf_of_eq hk1 e)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1 <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h2 | h2
        · rw [origj j h1, origj j' h2] at hcode; exact g2 j h1 j' h2 hcode
        · rw [origj j h1, h2, origc] at hcode; exact absurd hcode (hneq j h1)
        · rw [origj j' h2, h1, origc] at hcode; exact absurd hcode.symm (hneq j' h2)
        · omega
      · intro i' hi' hgd hk'
        rw [eCn]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · obtain ⟨j, hj, hcj⟩ := g3 i' hlt hgd hk'
          exact ⟨j, by omega, by rw [origj j hj]; exact hcj⟩
        · exact ⟨c, by omega, by rw [origc, heq]⟩
    · have hci' : (σ p.TC k).toNat ≤ i := by omega
      have hout : ∀ y < p.L, σ' p.TO (k * p.L + y) = σ p.TO (k * p.L + y) ∧
          σ' p.TM (k * p.L + y) = σ p.TM (k * p.L + y) := by
        intro y hy
        refine ⟨eOo _ (blk_ne hy hL hk), hM_old _ ?_⟩
        rintro ⟨h1, h2⟩
        exact hk (blk_eq hy (by omega) (by omega))
      have origk : ∀ j < (σ p.TC k).toNat, orig p σ' k j = orig p σ k j := fun j hj => by
        unfold orig; rw [(hout j (by omega)).1]
      refine ⟨by rw [eCo k hk]; exact q1, by rw [eCo k hk]; omega, ?_, ?_, ?_⟩
      · intro j hj
        rw [eCo k hk] at hj
        obtain ⟨a1, a2, a3, a4, a5⟩ := g1 j hj
        rw [origk j hj, (hout j (by omega)).1]
        refine ⟨a1, by omega, a3, a4, fun t ht => ?_⟩
        have hlt := lt_blk (N := N) (L := p.L) (by omega : j < N) ht H.hNL
        rw [add_assoc, (hout _ hlt).2, ← add_assoc]; exact a5 t ht
      · intro j hj j' hj' hcode
        rw [eCo k hk] at hj hj'
        rw [origk j hj, origk j' hj'] at hcode; exact g2 j hj j' hj' hcode
      · intro i' hi' hgd hk'
        rw [eCo k hk]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · obtain ⟨j, hj, hcj⟩ := g3 i' hlt hgd hk'
          exact ⟨j, hj, by rw [origk j hj]; exact hcj⟩
        · subst i'; exact absurd hk'.symm hk
  · intro x
    rw [eD]
    by_cases hx : x = di
    · rw [if_pos hx]
      refine ⟨Or.inr rfl, ⟨fun _ => ⟨i, by omega, gdi, hx⟩, fun _ => one_ne_zero⟩⟩
    · rw [if_neg hx]; refine ⟨(P5 x).1, ?_⟩
      rw [(P5 x).2]; constructor
      · rintro ⟨i', hi', h⟩; exact ⟨i', by omega, h⟩
      · rintro ⟨i', hi', hgd, hxe⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact ⟨i', hlt, hgd, hxe⟩
        · subst i'; exact absurd hxe hx

/-! ## The pass loop -/

theorem PInv_upd {p : PassP} {σ₀ σ : St} {k r : ℕ} (v : ℤ) (hr : r = rI ∨ r = rIR)
    (hT : Tags p.TD p.TC p.TM p.TO) (h : PInv p σ₀ k σ) : PInv p σ₀ k (vupd σ 1 r v) := by
  obtain ⟨P1, P3, P3', P4, P5⟩ := h
  have fr : ∀ t, t ≠ 1 → vupd σ 1 r v t = σ t := fun t ht => funext fun j => by
    rw [vupd_apply]; exact if_neg (fun h => ht h.1)
  have hnk : vupd σ 1 r v 1 rNK = σ 1 rNK := by
    rw [vupd_apply]
    refine if_neg (fun h => ?_)
    rcases hr with e | e <;> rw [e] at h <;> exact absurd h.2 (by decide)
  have e1 := fr _ hT.c1
  have e2 := fr _ hT.o1
  have e3 := fr _ hT.m1
  have e4 := fr _ hT.d1
  have e5 := fr 6 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t j h1 h2 h3 h4 h5 h6
    by_cases ht : t = 1
    · subst ht
      have hj := h1 rfl
      rw [vupd_apply]
      exact (if_neg (fun h : (1 : ℕ) = 1 ∧ j = r => Or.elim hr (fun e => hj.2.1 (h.2.trans e))
        (fun e => hj.2.2 (h.2.trans e)))).trans (P1 1 j h1 h2 h3 h4 h5 h6)
    · rw [fr t ht]; exact P1 t j h1 h2 h3 h4 h5 h6
  · intro hko
    obtain ⟨nk, a, b, c⟩ := P3 hko
    refine ⟨nk, a, by rw [hnk]; exact b, ?_⟩
    unfold KSInv at c ⊢; rw [e1, e5]; exact c
  · intro hko
    obtain ⟨a, b⟩ := P3' hko
    exact ⟨by rw [hnk]; exact a, fun j => by rw [e5]; exact b j⟩
  · intro k'
    unfold GroupInv orig; rw [e1, e2, e3]; exact P4 k'
  · intro x; rw [e4]; exact P5 x

/-- Word-length obligations of one iteration of a pass. -/
def PassW (Wb : ℕ) (p : PassP) (X : ℕ → ℤ) (i c nk : ℕ) (v10 vD : ℤ) : Prop :=
  wordLen (i : ℤ) ≤ Wb ∧ wordLen ((i * p.n : ℕ) : ℤ) ≤ Wb ∧
  DotW Wb X p.n (p.b0 + i * p.n) p.sg p.ks ∧ CodeW Wb X p.m3 (p.b0 + i * p.n) p.δ ∧
  wordLen (keyOf p X i) ≤ Wb ∧ wordLen (keyOf p X i * 3 ^ p.m3) ≤ Wb ∧
  wordLen (codeOf p X i) ≤ Wb ∧ wordLen v10 ≤ Wb ∧ wordLen (v10 + p.gl) ≤ Wb ∧
  wordLen vD ≤ Wb ∧
  AppW Wb p.TD p.TC p.TM p.TO (diOf p X i) (keyOf p X i).toNat c p.L p.n2 p.d p.m3
    (p.b0 + i * p.n) i nk p.ko

section Loop
variable {K : ℕ} {low : ℕ → ℤ}

theorem VT_passLoop (p : PassP) (N Wb : ℕ) (σ₀ : St) (H : PassH p σ₀ N) (hR : PassRegs p σ₀)
    (hI0 : PInv p σ₀ 0 σ₀) (hrI : σ₀ 1 rI = 0) (hrIR : σ₀ 1 rIR = N) (hnk0 : 0 ≤ σ₀ 1 rNK)
    (hK : 14 < K) (hTD : 2 ≤ p.TD ∧ p.TD < K) (hTC : 2 ≤ p.TC ∧ p.TC < K)
    (hTM : 2 ≤ p.TM ∧ p.TM < K) (hTO : 2 ≤ p.TO ∧ p.TO < K)
    (w0 : wordLen (0 : ℤ) ≤ Wb) (w1 : wordLen (1 : ℤ) ≤ Wb) (w2 : wordLen (2 : ℤ) ≤ Wb)
    (w3 : wordLen (3 : ℤ) ≤ Wb) (w6 : wordLen (6 : ℤ) ≤ Wb) (w7 : wordLen (7 : ℤ) ≤ Wb)
    (w10 : wordLen (10 : ℤ) ≤ Wb) (wN : wordLen (N : ℤ) ≤ Wb)
    (wb0 : wordLen (p.b0 : ℤ) ≤ Wb) (wg : wordLen p.gl ≤ Wb)
    (hW : ∀ i < N, ∀ c ≤ i, ∀ nk ≤ i + (σ₀ 1 rNK).toNat, ∀ v10 vD : ℤ,
      (v10 = σ₀ 10 (keyN p (σ₀ 2) i) ∨ (0 ≤ v10 ∧ v10 ≤ i)) → (vD = 0 ∨ vD = 1) →
      PassW Wb p (σ₀ 2) i c nk v10 vD) :
    VT K low passLoop (fun σ => σ = σ₀)
      (fun _ σ' => PInv p σ₀ N σ' ∧ σ' 1 rI = N ∧ σ' 1 rIR = 0)
      (fun _ => N * (bodyCost K Wb p.n p.m3 p.d + oFor K Wb) + 2 * oFor K Wb) := by
  have hT := H.tags
  have hB0 : 0 ≤ bodyCost K Wb p.n p.m3 p.d := by
    unfold bodyCost loopC oFor U; positivity
  unfold passLoop
  refine (VT_for (rt := rI) (rr := rIR) (r1 := rONE) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N Wb (fun σs k σ => σs 1 rI = 0 ∧ PInv p σ₀ k σ)
    (bodyCost K Wb p.n p.m3 p.d) hB0 ?_ ?_).conseq ?_ ?_ ?_
  · rintro σs k σ v w ⟨a, b⟩
    exact ⟨a, PInv_upd w (Or.inr rfl) hT (PInv_upd v (Or.inl rfl) hT b)⟩
  · intro σs k hk
    refine VT_pt ?_
    rintro σ₁ ⟨⟨hs, hI⟩, e1, e2, e3⟩
    have ei : σ₁ 1 rI = k := by rw [e2, hs]; simp
    obtain ⟨hX, h7, hg⟩ := hI.basic H
    have g : ∀ r, r ∉ Ebody → r ≠ rI → r ≠ rIR → σ₁ 1 r = σ₀ 1 r := fun r a b c =>
      hI.1 1 r (fun _ => ⟨a, b, c⟩) (Ne.symm hT.d1) (Ne.symm hT.c1) (Ne.symm hT.m1)
        (Ne.symm hT.o1) (by norm_num)
    have hR1 : PassRegs p σ₁ := by
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21⟩ := hR
      exact ⟨(g rN (by decide) (by decide) (by decide)).trans r1,
        (g rM3 (by decide) (by decide) (by decide)).trans r2,
        (g rD (by decide) (by decide) (by decide)).trans r3,
        (g rN2 (by decide) (by decide) (by decide)).trans r4,
        (g rL (by decide) (by decide) (by decide)).trans r5,
        (g rB0 (by decide) (by decide) (by decide)).trans r6,
        (g rDEL (by decide) (by decide) (by decide)).trans r7,
        (g rSG (by decide) (by decide) (by decide)).trans r8,
        (g rKS (by decide) (by decide) (by decide)).trans r9,
        (g rGL (by decide) (by decide) (by decide)).trans r10,
        (g rKO (by decide) (by decide) (by decide)).trans r11,
        (g rTD (by decide) (by decide) (by decide)).trans r12,
        (g rTC (by decide) (by decide) (by decide)).trans r13,
        (g rTM (by decide) (by decide) (by decide)).trans r14,
        (g rTO (by decide) (by decide) (by decide)).trans r15,
        (g rTCA (by decide) (by decide) (by decide)).trans r16,
        (g rC6 (by decide) (by decide) (by decide)).trans r17,
        (g rZERO (by decide) (by decide) (by decide)).trans r18,
        (g rTI (by decide) (by decide) (by decide)).trans r19,
        (g rONE (by decide) (by decide) (by decide)).trans r20,
        (g rTHREE (by decide) (by decide) (by decide)).trans r21⟩
    obtain ⟨nk, hnkle, enk⟩ : ∃ nk : ℕ, nk ≤ k + (σ₀ 1 rNK).toNat ∧ σ₁ 1 rNK = nk := by
      by_cases hko : p.ko = 0
      · obtain ⟨nk, a, b, -⟩ := hI.2.1 hko
        exact ⟨nk, by omega, b⟩
      · refine ⟨(σ₀ 1 rNK).toNat, by omega, ?_⟩
        rw [(hI.2.2.1 hko).1]; omega
    have P4k := hI.2.2.2.1 (keyN p (σ₀ 2) k)
    have hv10 : σ₁ 10 (keyN p (σ₀ 2) k) = σ₀ 10 (keyN p (σ₀ 2) k) ∨
        (0 ≤ σ₁ 10 (keyN p (σ₀ 2) k) ∧ σ₁ 10 (keyN p (σ₀ 2) k) ≤ k) := by
      rcases H.side with ⟨-, -, tc, -⟩ | ⟨-, -, a, b, c, d⟩
      · rw [tc] at P4k; exact Or.inr ⟨P4k.1, P4k.2.1⟩
      · exact Or.inl (hI.1 10 _ (by norm_num) (Ne.symm a) (Ne.symm b) (Ne.symm c) (Ne.symm d)
          (by norm_num))
    obtain ⟨wi, win, hD, hC, wk, wkp, wc, wct, wctg, wdl, hA⟩ :=
      hW k hk (σ₁ p.TC (keyN p (σ₀ 2) k)).toNat (by have := P4k.2.1; omega) nk hnkle _ _ hv10
        (hI.2.2.2.2 (diOf p (σ₀ 2) k)).1
    refine (VT_passBody (K := K) (low := low) Wb p σ₁ k nk hR1 ei enk hK hTD hTC hTM hTO
      (Ne.symm hT.dc) hT.d7 hT.d2 hT.m7 hT.m2 hT.d6 H.hd (by rw [hX]; exact H.hkey k hk) h7
      (by rw [hX]; exact P4k.1) (by unfold codeOf; exact (codev_bounds _ _ _ _).1)
      w0 w1 w2 w3 w6 w7 w10 wi win wb0 (by rw [hX]; exact hD) (by rw [hX]; exact hC)
      (by rw [hX]; exact wk) wg (by rw [hX]; exact wkp) (by rw [hX]; exact wc)
      (by rw [hX]; exact wct) (by rw [hX]; exact wctg) (by rw [hX]; exact wdl)
      (by rw [hX]; exact hA)).conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
    rintro σ σ' - ⟨hA1, hB1⟩
    by_cases hcase : 0 < σ₁ 10 (keyOf p (σ₁ 2) k).toNat + p.gl ∧
        σ₁ p.TD (diOf p (σ₁ 2) k) ≤ 0
    · obtain ⟨hAg, hnk'⟩ := hB1 hcase
      have hr : ∀ r, r ∉ Ebody → σ' 1 r = σ₁ 1 r := fun r hr => by
        rw [hAg.reg hr]
        exact appG_other _ _ _ _ _ _ _ _ _ _ _ _ _ hT 1 r (Ne.symm hT.d1) (Ne.symm hT.c1)
          (Ne.symm hT.m1) (Ne.symm hT.o1) (by norm_num)
      rw [hX] at hcase hAg hnk'
      exact ⟨⟨hs, PInv_stepB H hk hI enk hcase hAg hnk'⟩, hr rIR (by decide), hr rI (by decide),
        (hr rONE (by decide)).trans e3⟩
    · obtain ⟨hAg, hnk'⟩ := hA1 hcase
      rw [hX] at hcase
      exact ⟨⟨hs, PInv_stepA H hk hI enk hcase hAg hnk'⟩, hAg.reg (by decide),
        hAg.reg (by decide), (hAg.reg (by decide)).trans e3⟩
  · rintro σ rfl
    exact ⟨⟨hrI, hI0⟩, hrIR, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hrI],
      by rw [hrI, zero_add]; exact wN, wN⟩
  · rintro σ σ' rfl ⟨⟨-, hP⟩, h1, h2, -⟩
    exact ⟨hP, by rw [h2, hrI]; simp, h1⟩
  · intro _ _; exact le_rfl

end Loop

end L28
end SubsetSumPartialMatch.SubsetSum


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

@[simp] theorem vupd_reg_ne (σ : St) (r x : ℕ) (v : ℤ) (h : x ≠ r) : vupd σ 1 r v 1 x = σ 1 x := by
  rw [vupd_apply]; simp [h]

@[simp] theorem vupd_same (σ : St) (t i : ℕ) (v : ℤ) : vupd σ t i v t i = v := by
  rw [vupd_apply]; simp

theorem vupd_ne_t (σ : St) (t i t' i' : ℕ) (v : ℤ) (h : t' ≠ t) : vupd σ t i v t' i' = σ t' i' := by
  rw [vupd_apply]; simp [h]

/-! ## Straight-line register micro-ops with functional semantics (after the TOP fork) -/

inductive Op where
  | set (r : ℕ) (v : ℤ)
  | add (r a b : ℕ)
  | sub (r a b : ℕ)
  | mul (r a b : ℕ)
  | div (r a b : ℕ)
  | rd (r x y : ℕ)
  | wr (x y s : ℕ)
  | phys (r x : ℕ)

def Op.code : Op → List Instr
  | .set r v => pSet r v
  | .add r a b => pAdd r a b
  | .sub r a b => pSub r a b
  | .mul r a b => pMul r a b
  | .div r a b => pDiv r a b
  | .rd r x y => pRd r x y
  | .wr x y s => pWr x y s
  | .phys r x => pPhys r x

def Op.regs : Op → Prop
  | .set r _ => r < 100
  | .add r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .sub r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .mul r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .div r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .rd r x y => r < 100 ∧ x < 100 ∧ y < 100
  | .wr x y s => x < 100 ∧ y < 100 ∧ s < 100
  | .phys r x => r < 100 ∧ x < 100

instance (o : Op) : Decidable o.regs := by cases o <;> unfold Op.regs <;> infer_instance

def Op.sem (low : ℕ → ℤ) : Op → St → St
  | .set r v, σ => vupd σ 1 r v
  | .add r a b, σ => vupd σ 1 r (σ 1 a + σ 1 b)
  | .sub r a b, σ => vupd σ 1 r (σ 1 a - σ 1 b)
  | .mul r a b, σ => vupd σ 1 r (σ 1 a * σ 1 b)
  | .div r a b, σ => vupd σ 1 r (σ 1 a / σ 1 b)
  | .rd r x y, σ => vupd σ 1 r (σ (σ 1 x).toNat (σ 1 y).toNat)
  | .wr x y s, σ => vupd σ (σ 1 x).toNat (σ 1 y).toNat (σ 1 s)
  | .phys r x, σ => vupd σ 1 r (low (σ 1 x).toNat)

def Op.ok (K Wb : ℕ) (low : ℕ → ℤ) : Op → St → Prop
  | .set _ v, _ => wordLen v ≤ Wb
  | .add _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .sub _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .mul _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .div _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .rd _ x y, σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (σ 1 y) ≤ Wb ∧ wordLen (σ (σ 1 x).toNat (σ 1 y).toNat) ≤ Wb
  | .wr x y s, σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (σ 1 y) ≤ Wb ∧ wordLen (σ 1 s) ≤ Wb
  | .phys _ x, σ => 10 ≤ σ 1 x ∧ σ 1 x < K ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (low (σ 1 x).toNat) ≤ Wb

def opsB : List Op → Block
  | [] => Block.skip
  | o :: os => (S1 o.code).seq (opsB os)

def runOps (low : ℕ → ℤ) : List Op → St → St
  | [], σ => σ
  | o :: os, σ => runOps low os (o.sem low σ)

def okOps (K Wb : ℕ) (low : ℕ → ℤ) : List Op → St → Prop
  | [], _ => True
  | o :: os, σ => o.ok K Wb low σ ∧ okOps K Wb low os (o.sem low σ)

def Op.isReg : Op → Bool
  | .wr _ _ _ => false
  | _ => true

theorem runOps_append (low : ℕ → ℤ) (a b : List Op) (σ : St) :
    runOps low (a ++ b) σ = runOps low b (runOps low a σ) := by
  induction a generalizing σ with
  | nil => rfl
  | cons o os ih => exact ih _

theorem runOps_frame (low : ℕ → ℤ) (os : List Op) (h : ∀ o ∈ os, o.isReg = true) (σ : St)
    {t : ℕ} (ht : t ≠ 1) (i : ℕ) : runOps low os σ t i = σ t i := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    simp only [runOps]
    rw [ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have ho := h o List.mem_cons_self
    cases o <;> simp_all [Op.isReg, Op.sem, vupd_ne_t _ _ _ _ _ _ ht]

section Ops
variable {K : ℕ} {low : ℕ → ℤ} 

theorem VT_op (Wb : ℕ) (o : Op) (ho : o.regs) :
    VT K low (S1 o.code) (o.ok K Wb low) (fun σ σ' => σ' = o.sem low σ) (fun _ => U K Wb) := by
  cases o with
  | set r v =>
    by_cases hv : wordLen v ≤ Wb
    · exact VT_set Wb r v ho hv |>.conseq (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    · intro P b _ c _ ⟨_, hp⟩; exact absurd hp hv
  | add r a b => exact VT_add Wb r a b ho.1 ho.2.1 ho.2.2
  | sub r a b => exact VT_sub Wb r a b ho.1 ho.2.1 ho.2.2
  | mul r a b => exact VT_mul Wb r a b ho.1 ho.2.1 ho.2.2
  | div r a b => exact VT_div Wb r a b ho.1 ho.2.1 ho.2.2
  | rd r x y => exact VT_rd Wb r x y ho.1 ho.2.1 ho.2.2
  | wr x y s => exact VT_wr Wb x y s ho.1 ho.2.1 ho.2.2
  | phys r x =>
    refine (VT_pPhys r x ho.1 ho.2).conseq (fun _ ⟨a, b, _⟩ => ⟨a, b⟩) (fun _ _ _ h => h) ?_
    rintro σ ⟨_, _, h1, h2⟩
    exact_mod_cast Pc_le_U (K := K) (by omega) 7 (by norm_num)

theorem VT_ops (Wb : ℕ) : ∀ os : List Op, (∀ o ∈ os, o.regs) →
    VT K low (opsB os) (okOps K Wb low os) (fun σ σ' => σ' = runOps low os σ)
      (fun _ => os.length * U K Wb)
  | [], _ => VT_skip.conseq (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => by simp)
  | o :: os, h => by
    have h1 := (VT_op (K := K) (low := low) Wb o (h o List.mem_cons_self)).conseq
      (P' := okOps K Wb low (o :: os)) (fun σ hp => hp.1) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have h2 := VT_ops Wb os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine (VT_seq h1 h2 (fun σ σ' hp e => e ▸ hp.2) (fun _ => ((os.length + 1 : ℕ) : ℝ) * U K Wb)
      ?_).conseq (fun σ hp => hp) ?_ ?_
    · intro σ σ' _ _; push_cast; linarith
    · rintro σ σ'' _ ⟨σ', e1, e2⟩; rw [e2, e1]; rfl
    · intro σ _; simp only [List.length_cons]; exact le_rfl


theorem wl_le {x : ℤ} {V Wb : ℕ} (h : x.natAbs ≤ V) (hV : wordLen (V : ℤ) ≤ Wb) : wordLen x ≤ Wb :=
  le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; exact h)) hV


end Ops

end L28
end SubsetSumPartialMatch.SubsetSum


