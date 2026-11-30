-- Prove2me | Definitions.hex_18.hex_79.Def_CMatch_P1A
-- name    : CMatch_P1A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:09:16.198335+00:00
-- url     : https://prove2.me/theorems/18793b61-9e41-5926-bc09-4a22f4cec9c7
-- title:
--   Catalytic matching: Phase 1 (part 1: tools, invariants, forward pass start)
-- statement:
--   Phase 1: scans catalyst blocks as candidate Tutte evaluations; a block without improvement has rank $2\nu$ (Geelen); a block with an improvement is compressed using the unique-exception Lemmas 3.5/3.6; if all blocks compress, Geelen local search runs in the freed space. Includes the exact restoration of the region. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_53.hex_8d.Def_CMatch_MATH

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
theorem flatMap_getElem? {α β : Type*} (g : α → List β) (n : ℕ) (hg : ∀ a, (g a).length = n) :
    ∀ (l : List α) (i j : ℕ), j < n → (l.flatMap g)[i * n + j]? = (l[i]?).bind (fun a => (g a)[j]?)
  | [], i, j, _ => by simp
  | a :: l, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    rw [List.getElem?_append_left (by rw [hg]; exact hj)]
  | a :: l, i + 1, j, hj => by
    simp only [List.flatMap_cons, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [hg]; nlinarith), hg]
    have : (i + 1) * n + j - n = i * n + j := by rw [add_mul]; omega
    rw [this]
    exact flatMap_getElem? g n hg l i j hj
theorem vertexPairs_getElem? (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (vertexPairs n)[i * n + j]? = some (⟨i, hi⟩, ⟨j, hj⟩) := by
  unfold vertexPairs
  rw [flatMap_getElem? _ n (by intro a; simp) _ i j hj]
  simp [hi, hj]
open Classical in
theorem inBit_graphBits {n : ℕ} (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < n) (hj : j < n) :
    inBit (graphBits G) (n + 2 + i * n + j) = decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩) := by
  classical
  unfold inBit graphBits
  simp only [show n + 2 + i * n + j ≠ 0 by omega, if_false]
  rw [show n + 2 + i * n + j - 1 = (n + 1) + (i * n + j) by omega]
  rw [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate, show n + 1 + (i * n + j) - n = 1 + (i * n + j) by omega]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, show 1 + (i * n + j) - 1 = i * n + j by omega]
  rw [List.getElem?_map, vertexPairs_getElem? n i j hi hj]
  simp
open Classical in
theorem adjX_graphBits {n : ℕ} (G : SimpleGraph (Fin n)) (d i j : ℕ) (hi : i < n + d) (hj : j < n + d) :
    adjX (graphBits G) n d i j = decide (dummyAdj G d ⟨i, hi⟩ ⟨j, hj⟩) := by
  unfold adjX dummyAdj
  by_cases h : i < n ∧ j < n
  · rw [if_pos h, inBit_graphBits G i j h.1 h.2]
    simp only [decide_eq_decide]
    constructor
    · intro ha; exact Or.inl ⟨h.1, h.2, ha⟩
    · rintro (⟨_, _, ha⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact ha
      · omega
      · omega
  · rw [if_neg h]
    simp only [decide_eq_decide]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact Or.inr (Or.inl ⟨a, b⟩)
      · exact Or.inr (Or.inr ⟨a, c⟩)
    · rintro (⟨a, b, _⟩ | ⟨a, b⟩ | ⟨a, b⟩)
      · exact absurd ⟨a, b⟩ h
      · exact Or.inl ⟨a, b, hj⟩
      · exact Or.inr ⟨a, hi, b⟩
theorem kG_true {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (k : ℕ → ℕ → Bool)
    (hk : ∀ a b, k a b = true) : kG G d k = dummyG G d := by
  ext p q
  simp [kG, dummyG, hk]
theorem keepM_true (cat : List Bool) (n2 : ℕ) (P : OPar) (h : P.mf = 0) (a b : ℕ) :
    keepM cat n2 P a b = true := by
  simp [keepM, h]
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
def _root_.CatalyticMatching.Impl.OPar.p1zr (P : OPar) (u : ℕ) : OPar := { P with zf := 1, zu := u }
def nrm (P : OPar) : OPar :=
  ⟨P.N, P.d, P.sb, P.st, P.sw, P.sp, if P.pe = 0 then 0 else 1, if P.pe = 0 then 0 else P.pi,
   if P.pe = 0 then 0 else P.py, if P.zf = 0 then 0 else 1, if P.zf = 0 then 0 else P.zu,
   if P.mf = 0 then 0 else 1, if P.mf = 0 then 0 else P.mb, if P.mf = 0 then 0 else P.mst,
   0, 0, 0, 0, 0, 0⟩
theorem aV_nrm (cat : List Bool) (n2 : ℕ) (P : OPar) (i j : ℕ) :
    aV cat n2 (nrm P) i j = aV cat n2 P i j := by
  unfold aV nrm srcV; by_cases h : P.pe = 0 <;> simp [h]
theorem keepM_nrm (cat : List Bool) (n2 : ℕ) (P : OPar) (i j : ℕ) :
    keepM cat n2 (nrm P) i j = keepM cat n2 P i j := by
  unfold keepM nrm; by_cases h : P.mf = 0 <;> simp [h]
theorem tutteZ_nrm (x cat : List Bool) (n n2 : ℕ) (P : OPar) (i j : ℕ) :
    tutteZ x cat n n2 (nrm P) i j = tutteZ x cat n n2 P i j := by
  unfold tutteZ adjM
  rw [aV_nrm, aV_nrm, keepM_nrm]
  have hd : (nrm P).d = P.d := rfl
  rw [hd]
  by_cases h : P.zf = 0
  · simp [nrm, h]
  · simp [nrm, h]
theorem M1_eq_of_nrm (x cat : List Bool) (n : ℕ) (P Q : OPar) (hN : P.N = Q.N)
    (h : ∀ i j, tutteZ x cat n (gN2 n) P i j = tutteZ x cat n (gN2 n) Q i j) :
    M1 x cat n P = hN ▸ M1 x cat n Q := by
  revert h
  obtain ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  simp only at hN
  subst hN
  intro h
  ext i j
  simp [M1, matOf, h]
theorem rank_of_nrm (x cat : List Bool) (n : ℕ) (P Q : OPar) (h : nrm P = nrm Q) :
    (M1 x cat n P).rank = (M1 x cat n Q).rank := by
  have hN : P.N = Q.N := show (nrm P).N = (nrm Q).N from congrArg OPar.N h
  have key : ∀ i j, tutteZ x cat n (gN2 n) P i j = tutteZ x cat n (gN2 n) Q i j := by
    intro i j; rw [← tutteZ_nrm, h, tutteZ_nrm]
  revert key
  obtain ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  obtain ⟨N', d', sb', st', sw', sp', pe', pi', py', zf', zu', mf', mb', mst', wb', wst', ww', md', mi', mj'⟩ := Q
  simp only at hN
  subst hN
  intro key
  congr 1
  ext i j
  simp [M1, matOf, key]
@[simp] theorem p1zr_zf (P : OPar) (u : ℕ) : (P.p1zr u).zf = 1 := rfl
@[simp] theorem p1zr_zu (P : OPar) (u : ℕ) : (P.p1zr u).zu = u := rfl
@[simp] theorem p1zr_N (P : OPar) (u : ℕ) : (P.p1zr u).N = P.N := rfl
@[simp] theorem adjM_p1zr (x cat : List Bool) (n n2 : ℕ) (P : OPar) (u i j : ℕ) :
    adjM x cat n n2 (P.p1zr u) i j = adjM x cat n n2 P i j := rfl
@[simp] theorem aV_p1zr (cat : List Bool) (n2 : ℕ) (P : OPar) (u i j : ℕ) :
    aV cat n2 (P.p1zr u) i j = aV cat n2 P i j := rfl
theorem M1_zr (x cat : List Bool) (n : ℕ) (P : OPar) (hz : P.zf = 0) (u : ℕ) (hu : u < P.N) :
    M1 x cat n (P.p1zr u) = zrc (M1 x cat n P) ⟨u, hu⟩ := by
  funext i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [M1, zrc, matOf, Matrix.map_apply, Fin.mk.injEq, Matrix.of_apply]
  unfold tutteZ
  rw [adjM_p1zr, aV_p1zr, aV_p1zr, p1zr_zf, p1zr_zu]
  by_cases h : i = u ∨ j = u
  · simp [h, matOf, Fin.ext_iff]
  · simp [h, hz, matOf, Fin.ext_iff]
theorem mem_defi_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (u : Fin m) :
    u ∈ defi A ↔ (zrc A u).rank = A.rank := by
  classical
  simp [defi]
theorem mem_defi_M1 (x cat : List Bool) (n : ℕ) (P : OPar) (hz : P.zf = 0) (u : ℕ) (hu : u < P.N) :
    (⟨u, hu⟩ : Fin P.N) ∈ defi (M1 x cat n P) ↔ (M1 x cat n (P.p1zr u)).rank = (M1 x cat n P).rank := by
  rw [mem_defi_iff, M1_zr x cat n P hz u hu]
  exact Iff.rfl
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
theorem cast_rank_gen (a : ℕ) : ∀ (k : ℕ) (hk : a = k) (A : Matrix (Fin a) (Fin a) ℚ),
    (hk ▸ A : Matrix (Fin k) (Fin k) ℚ).rank = A.rank := by
  intro k hk A; subst hk; rfl
theorem cast_improves_gen (a : ℕ) : ∀ (k : ℕ) (hk : a = k) (A A' : Matrix (Fin a) (Fin a) ℚ),
    Improves (hk ▸ A : Matrix (Fin k) (Fin k) ℚ) (hk ▸ A' : Matrix (Fin k) (Fin k) ℚ) ↔ Improves A A' := by
  intro k hk A A'; subst hk; rfl
def aQ (cat : List Bool) (n m : ℕ) (P : OPar) : Fin m → Fin m → ℚ :=
  fun i j => (aV cat (gN2 n) P i.val j.val : ℚ)
structure PStd (n : ℕ) (P : OPar) : Prop where
  hN : P.N = n + P.d
  hdn : P.d ≤ n
  hz : P.zf = 0
  hmf : P.mf = 0
  hpe : P.pe = 0
theorem rank_M1 (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar)
    (hN : P.N = n + P.d) (hx : x = graphBits G) (hpe : P.pe ≤ 1) (hz : P.zf = 0) (hmf : P.mf = 0) :
    (M1 x cat n P).rank = (tmat (dummyG G P.d) (aQ cat n (n + P.d) P)).rank := by
  have h := hB G x cat P hN hx hpe
  rw [← cast_rank_gen P.N (n + P.d) hN (M1 x cat n P), h]
  simp only [hz, ne_eq, not_true_eq_false, false_and, dite_false]
  rw [kG_true G P.d _ (keepM_true cat _ P hmf)]
  rfl
theorem M1_eq_tmat (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool)
    (d sb st sw sp pe pi py zu mb mst wb wst ww md mi mj : ℕ) (hx : x = graphBits G) (hpe : pe ≤ 1) :
    M1 x cat n ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩ =
      tmat (dummyG G d) (aQ cat n (n + d) ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩) := by
  have h := hB G x cat ⟨n + d, d, sb, st, sw, sp, pe, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩ rfl hx hpe
  simp only [ne_eq, not_true_eq_false, false_and, dite_false] at h
  rw [kG_true G _ _ (keepM_true cat _ _ rfl)] at h
  exact h
theorem rank_M1_zr (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar)
    (hN : P.N = n + P.d) (hx : x = graphBits G) (hpe : P.pe ≤ 1) (hz : P.zf = 0) (hmf : P.mf = 0) (u : ℕ)
    (hu : u < n + P.d) :
    (M1 x cat n (P.p1zr u)).rank = (zrc (tmat (dummyG G P.d) (aQ cat n (n + P.d) P)) ⟨u, hu⟩).rank := by
  obtain ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  simp only at hN hz hmf hpe hu ⊢
  subst hN hz hmf
  rw [M1_zr x cat n _ rfl u hu, M1_eq_tmat hB G x cat d sb st sw sp pe pi py zu mb mst wb wst ww md mi mj hx hpe]
  rfl
theorem aQ_pert (cat : List Bool) (n m : ℕ) (P : OPar) (hpe : P.pe = 0) (hm : m ≤ gN2 n)
    (i j : Fin m) (y : ℕ) :
    aQ cat n m (P.pert (i.val * gN2 n + j.val) y) = upd (aQ cat n m P) i j (y : ℚ) := by
  funext p q
  simp only [aQ, upd, aV, OPar.pert, hpe, ne_eq, one_ne_zero, not_false_eq_true, true_and,
    not_true_eq_false, false_and, if_false]
  by_cases h : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg]
    intro he
    apply h
    have hq : q.val < gN2 n := by omega
    have hj : j.val < gN2 n := by omega
    have h1 : p.val = i.val := by
      have e1 : (q.val + p.val * gN2 n) / gN2 n = (j.val + i.val * gN2 n) / gN2 n := by
        rw [Nat.add_comm q.val, Nat.add_comm j.val, he]
      rwa [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hj, zero_add, zero_add] at e1
    have h2 : q.val = j.val := by rw [h1] at he; omega
    exact ⟨Fin.ext h1, Fin.ext h2⟩
theorem tutteZ_congr_aV (x cat : List Bool) (n n2 : ℕ) (Q Q' : OPar) (hd : Q.d = Q'.d)
    (hzf : Q.zf = Q'.zf) (hzu : Q.zu = Q'.zu) (hmf : Q.mf = Q'.mf) (hmb : Q.mb = Q'.mb)
    (hmst : Q.mst = Q'.mst) (ha : ∀ p q, aV cat n2 Q p q = aV cat n2 Q' p q) (i j : ℕ) :
    tutteZ x cat n n2 Q i j = tutteZ x cat n n2 Q' i j := by
  unfold tutteZ adjM keepM
  rw [hd, hzf, hzu, hmf, hmb, hmst, ha, ha]
theorem aV_pert_self (cat : List Bool) (n2 : ℕ) (P : OPar) (hpe : P.pe = 0) (e p q : ℕ) :
    aV cat n2 (P.pert e (srcV cat P.sb P.st P.sw P.sp e)) p q = aV cat n2 P p q := by
  simp only [aV, OPar.pert, hpe]
  split_ifs with h1 <;> simp_all
theorem rank_pert_self (x cat : List Bool) (n : ℕ) (P : OPar) (hpe : P.pe = 0) (e : ℕ) :
    (M1 x cat n (P.pert e (srcV cat P.sb P.st P.sw P.sp e))).rank = (M1 x cat n P).rank := by
  rw [M1_eq_of_nrm x cat n (P.pert e (srcV cat P.sb P.st P.sw P.sp e)) P rfl (fun i j =>
    tutteZ_congr_aV x cat n (gN2 n) (P.pert e (srcV cat P.sb P.st P.sw P.sp e)) P rfl rfl rfl rfl rfl rfl (aV_pert_self cat _ P hpe e) i j)]
  rfl
theorem rank_pert_self_zr (x cat : List Bool) (n : ℕ) (P : OPar) (hpe : P.pe = 0) (e u : ℕ) :
    (M1 x cat n ((P.pert e (srcV cat P.sb P.st P.sw P.sp e)).p1zr u)).rank = (M1 x cat n (P.p1zr u)).rank := by
  rw [M1_eq_of_nrm x cat n ((P.pert e (srcV cat P.sb P.st P.sw P.sp e)).p1zr u) (P.p1zr u) rfl (fun i j =>
    tutteZ_congr_aV x cat n (gN2 n) ((P.pert e (srcV cat P.sb P.st P.sw P.sp e)).p1zr u) (P.p1zr u) rfl rfl rfl rfl rfl rfl
      (fun p q => aV_pert_self cat _ P hpe e p q) i j)]
  rfl
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
theorem M1_cast_eq (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar)
    (hN : P.N = n + P.d) (hx : x = graphBits G) (hpe : P.pe ≤ 1) (hz : P.zf = 0) (hmf : P.mf = 0) :
    (hN ▸ M1 x cat n P : Matrix (Fin (n + P.d)) (Fin (n + P.d)) ℚ) =
      tmat (dummyG G P.d) (aQ cat n (n + P.d) P) := by
  rw [hB G x cat P hN hx hpe]
  simp only [hz, ne_eq, not_true_eq_false, false_and, dite_false]
  rw [kG_true G P.d _ (keepM_true cat _ P hmf)]
  rfl
theorem adj_of_valid {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar)
    (hx : x = graphBits G) (i j : ℕ) (hi : i < n + P.d) (hj : j < n + P.d)
    (h : adjM x cat n (gN2 n) P i j = true) : (dummyG G P.d).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  subst hx
  unfold adjM at h
  rw [Bool.and_eq_true, adjX_graphBits G P.d i j hi hj] at h
  simpa [dummyG] using h.1
theorem valid_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar)
    (hx : x = graphBits G) (hmf : P.mf = 0) (i j : ℕ) (hi : i < n + P.d) (hj : j < n + P.d)
    (h : (dummyG G P.d).Adj ⟨i, hi⟩ ⟨j, hj⟩) : adjM x cat n (gN2 n) P i j = true := by
  subst hx
  unfold adjM
  rw [Bool.and_eq_true, adjX_graphBits G P.d i j hi hj, keepM_true cat _ P hmf]
  simpa [dummyG] using h
theorem rank_pert_val (hB : Bridge1) (hJ : RankJump) {n : ℕ} (G : SimpleGraph (Fin n))
    (x cat : List Bool) (P : OPar) (hs : PStd n P) (hm : n + P.d ≤ gN2 n) (hx : x = graphBits G)
    (e y : ℕ) (hv : ValidPos x cat n P e)
    (hlt : (M1 x cat n P).rank < (M1 x cat n (P.pert e y)).rank) (v : ℕ) :
    (M1 x cat n (P.pert e v)).rank =
      if v = srcV cat P.sb P.st P.sw P.sp e then (M1 x cat n P).rank else (M1 x cat n P).rank + 2 := by
  obtain ⟨i, j, hij, hjN, he, hadj⟩ := hv
  have hNm := hs.hN
  have hjm : j < n + P.d := by omega
  have him : i < n + P.d := by omega
  set I : Fin (n + P.d) := ⟨i, him⟩
  set J : Fin (n + P.d) := ⟨j, hjm⟩
  have hrk : ∀ y' : ℕ, (M1 x cat n (P.pert e y')).rank =
      (tmat (dummyG G P.d) (upd (aQ cat n (n + P.d) P) I J (y' : ℚ))).rank := by
    intro y'
    rw [rank_M1 hB G x cat (P.pert e y') hs.hN hx (by simp [OPar.pert]) (by simp [OPar.pert, hs.hz])
      (by simp [OPar.pert, hs.hmf])]
    have := aQ_pert cat n (n + P.d) P hs.hpe hm I J y'
    simp only [I, J] at this
    rw [← he] at this
    exact congrArg (fun a => (tmat (dummyG G P.d) a).rank) this
  have hr0 : (M1 x cat n P).rank = (tmat (dummyG G P.d) (aQ cat n (n + P.d) P)).rank :=
    rank_M1 hB G x cat P hs.hN hx (by simp [hs.hpe]) hs.hz hs.hmf
  have hadj' := adj_of_valid G x cat P hx i j him hjm hadj
  have haIJ : aQ cat n (n + P.d) P I J = (srcV cat P.sb P.st P.sw P.sp e : ℚ) := by
    simp [aQ, aV, hs.hpe, I, J, he]
  have hjump := hJ (dummyG G P.d) (aQ cat n (n + P.d) P) I J (by simp [I, J, Fin.lt_def]; exact hij)
    hadj' (y : ℚ) (by rw [← hrk, ← hr0]; exact hlt)
  split_ifs with hve
  · subst hve; exact rank_pert_self x cat n P hs.hpe e
  · rw [hrk, hr0]
    apply hjump
    rw [haIJ]
    exact_mod_cast hve
theorem dec_tag0 (hB : Bridge1) (hJ : RankJump) {n : ℕ} (G : SimpleGraph (Fin n))
    (x cat : List Bool) (P : OPar) (hs : PStd n P) (hm : n + P.d ≤ gN2 n) (hx : x = graphBits G)
    (e y : ℕ) (hv : ValidPos x cat n P e)
    (hlt : (M1 x cat n P).rank < (M1 x cat n (P.pert e y)).rank) (v : ℕ) :
    (M1 x cat n (P.pert e v)).rank <
        max (M1 x cat n (P.pert e 1)).rank (M1 x cat n (P.pert e 2)).rank ↔
      v = srcV cat P.sb P.st P.sw P.sp e := by
  have h := rank_pert_val hB hJ G x cat P hs hm hx e y hv hlt
  rw [h v, h 1, h 2]
  split_ifs <;> omega
theorem defi_M1_iff (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (P : OPar)
    (hN : P.N = n + P.d) (hx : x = graphBits G) (hpe : P.pe ≤ 1) (hz : P.zf = 0) (hmf : P.mf = 0)
    (u : ℕ) (hu : u < n + P.d) :
    (M1 x cat n (P.p1zr u)).rank = (M1 x cat n P).rank ↔
      (⟨u, hu⟩ : Fin (n + P.d)) ∈ defi (tmat (dummyG G P.d) (aQ cat n (n + P.d) P)) := by
  rw [mem_defi_iff, rank_M1_zr hB G x cat P hN hx hpe hz hmf u hu, rank_M1 hB G x cat P hN hx hpe hz hmf]
theorem dec_tag1 (hB : Bridge1) (hD : DefiPersist) {n : ℕ} (G : SimpleGraph (Fin n))
    (x cat : List Bool) (P : OPar) (hs : PStd n P) (hm : n + P.d ≤ gN2 n) (hx : x = graphBits G)
    (e y : ℕ) (hv : ValidPos x cat n P e)
    (heq : (M1 x cat n P).rank = (M1 x cat n (P.pert e y)).rank) (u : ℕ) (hu : u < P.N)
    (hin : (⟨u, hu⟩ : Fin P.N) ∈ defi (M1 x cat n (P.pert e y)))
    (hout : (⟨u, hu⟩ : Fin P.N) ∉ defi (M1 x cat n P)) (v : ℕ) :
    (M1 x cat n ((P.pert e v).p1zr u)).rank ≠ (M1 x cat n (P.pert e v)).rank ↔
      v = srcV cat P.sb P.st P.sw P.sp e := by
  obtain ⟨i, j, hij, hjN, he, hadj⟩ := hv
  have hjm : j < n + P.d := by have := hs.hN; omega
  have him : i < n + P.d := by omega
  have hum : u < n + P.d := by have := hs.hN; omega
  set I : Fin (n + P.d) := ⟨i, him⟩
  set J : Fin (n + P.d) := ⟨j, hjm⟩
  set a := aQ cat n (n + P.d) P
  have hpert : ∀ y' : ℕ, aQ cat n (n + P.d) (P.pert e y') = upd a I J (y' : ℚ) := by
    intro y'
    have := aQ_pert cat n (n + P.d) P hs.hpe hm I J y'
    simp only [I, J] at this
    rwa [← he] at this
  have hrk : ∀ y' : ℕ, (M1 x cat n (P.pert e y')).rank = (tmat (dummyG G P.d) (upd a I J (y' : ℚ))).rank := by
    intro y'
    rw [rank_M1 hB G x cat (P.pert e y') hs.hN hx (by simp [OPar.pert]) (by simp [OPar.pert, hs.hz])
      (by simp [OPar.pert, hs.hmf])]
    exact congrArg (fun a => (tmat (dummyG G P.d) a).rank) (hpert y')
  have hr0 : (M1 x cat n P).rank = (tmat (dummyG G P.d) a).rank :=
    rank_M1 hB G x cat P hs.hN hx (by simp [hs.hpe]) hs.hz hs.hmf
  have hdefi : ∀ y' : ℕ, ((⟨u, hu⟩ : Fin P.N) ∈ defi (M1 x cat n (P.pert e y')) ↔
      (⟨u, hum⟩ : Fin (n + P.d)) ∈ defi (tmat (dummyG G P.d) (upd a I J (y' : ℚ)))) := by
    intro y'
    refine (mem_defi_M1 x cat n (P.pert e y') (by simp [OPar.pert, hs.hz]) u hu).trans ?_
    refine (defi_M1_iff hB G x cat (P.pert e y') hs.hN hx (by simp [OPar.pert])
      (by simp [OPar.pert, hs.hz]) (by simp [OPar.pert, hs.hmf]) u hum).trans ?_
    exact Iff.of_eq (congrArg (fun a => (⟨u, hum⟩ : Fin (n + P.d)) ∈ defi (tmat (dummyG G P.d) a)) (hpert y'))
  have hdefi0 : ((⟨u, hu⟩ : Fin P.N) ∈ defi (M1 x cat n P) ↔
      (⟨u, hum⟩ : Fin (n + P.d)) ∈ defi (tmat (dummyG G P.d) a)) :=
    (mem_defi_M1 x cat n P hs.hz u hu).trans
      (defi_M1_iff hB G x cat P hs.hN hx (by simp [hs.hpe]) hs.hz hs.hmf u hum)
  have hadj' := adj_of_valid G x cat P hx i j him hjm hadj
  have haIJ : a I J = (srcV cat P.sb P.st P.sw P.sp e : ℚ) := by
    simp [a, aQ, aV, hs.hpe, I, J, he]
  have hper := hD (dummyG G P.d) a I J (by simp [I, J, Fin.lt_def]; exact hij) hadj' (y : ℚ) ⟨u, hum⟩
    (by rw [← hrk, ← hr0]; exact heq.symm) ((hdefi y).1 hin) (fun h => hout (hdefi0.2 h))
  constructor
  · intro hne
    by_contra hve
    apply hne
    have := (hdefi v).2 (hper (v : ℚ) (by rw [haIJ]; exact_mod_cast hve))
    exact (mem_defi_M1 x cat n (P.pert e v) (by simp [OPar.pert, hs.hz]) u hu).1 this
  · rintro rfl
    rw [rank_pert_self_zr x cat n P hs.hpe e u, rank_pert_self x cat n P hs.hpe e]
    intro h
    exact hout ((mem_defi_M1 x cat n P hs.hz u hu).2 h)
theorem good_rank (hB : Bridge1) (hGL : GeelenLocalOpt) {n : ℕ} (G : SimpleGraph (Fin n))
    (x cat : List Bool) (P : OPar) (hs : PStd n P) (hm : n + P.d ≤ gN2 n) (hY : n + P.d ≤ gY n)
    (hx : x = graphBits G) (hno : NoImp x cat n P) :
    (M1 x cat n P).rank = 2 * matchingNumber (dummyG G P.d) := by
  obtain ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  obtain ⟨hN, hdn, hz, hmf, hpe⟩ := hs
  simp only at hN hdn hz hmf hpe hm hY ⊢
  subst hN hz hmf hpe
  have h0 : M1 x cat n ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩ =
      tmat (dummyG G d) (aQ cat n (n + d) ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩) :=
    M1_eq_tmat hB G x cat d sb st sw sp 0 pi py zu mb mst wb wst ww md mi mj hx (by omega)
  rw [h0]
  apply hGL (dummyG G d) _ (gY n) hY
  intro I J hIJ hadj y hy1 hy2 himp
  have hv : ValidPos x cat n ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩
      (I.val * gN2 n + J.val) :=
    ⟨I.val, J.val, hIJ, J.isLt, rfl,
      valid_of_adj G x cat ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩
        hx rfl I.val J.val I.isLt J.isLt hadj⟩
  apply hno _ y hv hy1 hy2
  have h1 : M1 x cat n (OPar.pert ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩
      (I.val * gN2 n + J.val) y) =
      tmat (dummyG G d) (aQ cat n (n + d) (OPar.pert ⟨n + d, d, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩
      (I.val * gN2 n + J.val) y)) :=
    M1_eq_tmat hB G x cat d sb st sw sp 1 (I.val * gN2 n + J.val) y zu mb mst wb wst ww md mi mj hx le_rfl
  change @Improves (n + d) _ _
  rw [h0, h1, aQ_pert cat n (n + d) _ rfl hm I J y]
  exact himp
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
theorem bitsVal_of_bits : ∀ (len a v : ℕ) (c : List Bool),
    (∀ i, i < len → c.getD (a + i) false = v.testBit i) → bitsVal c a len = v % 2 ^ len
  | 0, a, v, c, _ => by simp [bitsVal_zero, Nat.mod_one]
  | len + 1, a, v, c, h => by
    rw [bitsVal_succ, bitsVal_of_bits len (a + 1) (v / 2) c (fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by ring, h (i + 1) (by omega), Nat.testBit_div_two])]
    have h0 := h 0 (by omega)
    simp only [add_zero, Nat.testBit_zero] at h0
    rw [pow_succ', Nat.mod_mul, h0]
    have : v % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hv : v % 2 = 1 <;> simp [hv] <;> omega
theorem testBit_bitsVal : ∀ (len a t : ℕ) (c : List Bool),
    (bitsVal c a len).testBit t = (decide (t < len) && c.getD (a + t) false)
  | 0, a, t, c => by simp [bitsVal_zero]
  | len + 1, a, 0, c => by
    rw [bitsVal_succ, Nat.testBit_zero]
    cases c.getD a false <;> simp [Nat.add_mul_mod_self_left]
  | len + 1, a, t + 1, c => by
    rw [bitsVal_succ, Nat.testBit_succ]
    have : ((if c.getD a false = true then 1 else 0) + 2 * bitsVal c (a + 1) len) / 2 =
        bitsVal c (a + 1) len := by
      split_ifs <;> omega
    rw [this, testBit_bitsVal len (a + 1) t c, show a + 1 + t = a + (t + 1) by ring]
    simp
theorem getD_bitsSet (c : List Bool) (a len v i : ℕ) :
    (bitsSet c a len v).getD i false =
      if a ≤ i ∧ i < a + len ∧ i < c.length then v.testBit (i - a) else c.getD i false := by
  unfold bitsSet
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hi : i < c.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.getD_some]
    by_cases h : a ≤ i ∧ i < a + len
    · simp [h, hi]
    · rw [if_neg h, if_neg (by tauto)]
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.map_none, Option.getD_none]
    rw [if_neg (by omega)]
theorem getD_bitsSet_out (c : List Bool) (a len v i : ℕ) (h : i < a ∨ a + len ≤ i) :
    (bitsSet c a len v).getD i false = c.getD i false := by
  rw [getD_bitsSet, if_neg (by omega)]
theorem getD_bitsSet_in (c : List Bool) (a len v i : ℕ) (h1 : a ≤ i) (h2 : i < a + len)
    (h3 : i < c.length) : (bitsSet c a len v).getD i false = v.testBit (i - a) := by
  rw [getD_bitsSet, if_pos ⟨h1, h2, h3⟩]
theorem bitsVal_congr (c c' : List Bool) (a len : ℕ)
    (h : ∀ i, i < len → c.getD (a + i) false = c'.getD (a + i) false) :
    bitsVal c a len = bitsVal c' a len := by
  unfold bitsVal
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]
theorem bitsVal_bitsSet (c : List Bool) (a len v : ℕ) (h : a + len ≤ c.length) :
    bitsVal (bitsSet c a len v) a len = v % 2 ^ len :=
  bitsVal_of_bits len a v _ (fun i hi => by
    rw [getD_bitsSet_in c a len v (a + i) (by omega) (by omega) (by omega)]
    congr 1; omega)
theorem bitsVal_bitsSet_of_lt (c : List Bool) (a len v : ℕ) (h : a + len ≤ c.length) (hv : v < 2 ^ len) :
    bitsVal (bitsSet c a len v) a len = v := by
  rw [bitsVal_bitsSet c a len v h, Nat.mod_eq_of_lt hv]
theorem bitsVal_bitsSet_out (c : List Bool) (a len v b blen : ℕ) (h : b + blen ≤ a ∨ a + len ≤ b) :
    bitsVal (bitsSet c a len v) b blen = bitsVal c b blen :=
  bitsVal_congr _ _ _ _ (fun i hi => getD_bitsSet_out c a len v (b + i) (by omega))
theorem getD_bitsSet_copy (c c' : List Bool) (a len b i : ℕ) (h1 : a ≤ i) (h2 : i < a + len)
    (h3 : i < c.length) :
    (bitsSet c a len (bitsVal c' b len)).getD i false = c'.getD (b + (i - a)) false := by
  rw [getD_bitsSet_in c a len _ i h1 h2 h3, testBit_bitsVal]
  simp [show i - a < len by omega]
theorem adjX_diag {n : ℕ} (G : SimpleGraph (Fin n)) (d i : ℕ) (hi : i < n + d) :
    adjX (graphBits G) n d i i = false := by
  rw [adjX_graphBits G d i i hi hi]
  simp [dummyAdj_irrefl]
theorem idx_lt {n2 i j : ℕ} (hi : i < n2) (hj : j < n2) : i * n2 + j < n2 * n2 := by
  nlinarith
theorem tutteZ_cat_congr {n : ℕ} (G : SimpleGraph (Fin n)) (x c c' : List Bool) (hx : x = graphBits G)
    (Q : OPar) (hmf : Q.mf = 0) (hNd : Q.N = n + Q.d) (hN2 : Q.N ≤ gN2 n)
    (hsrc : ∀ idx, 1 ≤ idx → idx < gN2 n * gN2 n → ¬ (Q.pe ≠ 0 ∧ idx = Q.pi) →
      srcV c Q.sb Q.st Q.sw Q.sp idx = srcV c' Q.sb Q.st Q.sw Q.sp idx)
    (i j : ℕ) (hi : i < Q.N) (hj : j < Q.N) :
    tutteZ x c n (gN2 n) Q i j = tutteZ x c' n (gN2 n) Q i j := by
  have hadj : adjM x c n (gN2 n) Q i j = adjM x c' n (gN2 n) Q i j := by
    simp [adjM, keepM_true _ _ Q hmf]
  unfold tutteZ
  rw [hadj]
  by_cases hz : Q.zf ≠ 0 ∧ (i = Q.zu ∨ j = Q.zu)
  · simp [hz]
  rw [if_neg hz, if_neg hz]
  by_cases ha : adjM x c' n (gN2 n) Q i j = true
  · have hij : i ≠ j := by
      rintro rfl
      subst hx
      simp [adjM, adjX_diag G Q.d i (by omega)] at ha
    have hv : ∀ p q, p < Q.N → q < Q.N → p < q → aV c (gN2 n) Q p q = aV c' (gN2 n) Q p q := by
      intro p q hp hq hpq
      unfold aV
      split_ifs with h
      · rfl
      · rw [hsrc (p * gN2 n + q) (by omega) (idx_lt (by omega) (by omega)) h]
    rw [if_pos ha, if_pos ha]
    by_cases hlt : i < j
    · rw [if_pos hlt, if_pos hlt, hv i j hi hj hlt]
    · rw [if_neg hlt, if_neg hlt, hv j i hj hi (by omega)]
  · simp [ha]
theorem M1_cat_congr {n : ℕ} (G : SimpleGraph (Fin n)) (x c c' : List Bool) (hx : x = graphBits G)
    (Q : OPar) (hmf : Q.mf = 0) (hNd : Q.N = n + Q.d) (hN2 : Q.N ≤ gN2 n)
    (hsrc : ∀ idx, 1 ≤ idx → idx < gN2 n * gN2 n → ¬ (Q.pe ≠ 0 ∧ idx = Q.pi) →
      srcV c Q.sb Q.st Q.sw Q.sp idx = srcV c' Q.sb Q.st Q.sw Q.sp idx) :
    M1 x c n Q = M1 x c' n Q := by
  ext i j
  simp only [M1, matOf, Matrix.map_apply]
  rw [tutteZ_cat_congr G x c c' hx Q hmf hNd hN2 hsrc i j i.isLt j.isLt]
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
def cP (n d sb st sw sp : ℕ) : OPar := ⟨n + d, d, sb, st, sw, sp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem cP_std (n d sb st sw sp : ℕ) (hd : d ≤ n) : PStd n (cP n d sb st sw sp) :=
  ⟨rfl, hd, rfl, rfl, rfl⟩
theorem adjM_nrm (x c : List Bool) (n n2 : ℕ) (P : OPar) (i j : ℕ) :
    adjM x c n n2 (nrm P) i j = adjM x c n n2 P i j := by
  unfold adjM; rw [keepM_nrm]; rfl
theorem nrm_N {P Q : OPar} (h : nrm P = nrm Q) : P.N = Q.N :=
  show (nrm P).N = (nrm Q).N from congrArg OPar.N h
theorem adjM_eq_of_nrm (x c : List Bool) (n n2 : ℕ) {P Q : OPar} (h : nrm P = nrm Q) (i j : ℕ) :
    adjM x c n n2 P i j = adjM x c n n2 Q i j := by
  rw [← adjM_nrm x c n n2 P, h, adjM_nrm]
theorem validPos_iff (x c : List Bool) (n : ℕ) {P Q : OPar} (h : nrm P = nrm Q) (e : ℕ) :
    ValidPos x c n P e ↔ ValidPos x c n Q e := by
  unfold ValidPos
  simp only [nrm_N h, adjM_eq_of_nrm x c n _ h]
theorem nrm_pert {P Q : OPar} (h : nrm P = nrm Q) (e y : ℕ) : nrm (P.pert e y) = nrm (Q.pert e y) := by
  simp only [nrm, OPar.pert, OPar.mk.injEq] at h ⊢
  tauto
theorem nrm_zr {P Q : OPar} (h : nrm P = nrm Q) (u : ℕ) : nrm (P.p1zr u) = nrm (Q.p1zr u) := by
  simp only [nrm, OPar.p1zr, OPar.mk.injEq] at h ⊢
  tauto
theorem tutteZ_eq_of_nrm (x c : List Bool) (n n2 : ℕ) {P Q : OPar} (h : nrm P = nrm Q) (i j : ℕ) :
    tutteZ x c n n2 P i j = tutteZ x c n n2 Q i j := by
  rw [← tutteZ_nrm x c n n2 P, h, tutteZ_nrm]
theorem improves_iff (x c : List Bool) (n : ℕ) (P Q : OPar) (h : nrm P = nrm Q) (e y : ℕ) :
    Improves (M1 x c n P) (M1 x c n (P.pert e y)) ↔ Improves (M1 x c n Q) (M1 x c n (Q.pert e y)) := by
  have hp := nrm_pert h e y
  have hN := nrm_N h
  obtain ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  obtain ⟨N', d', sb', st', sw', sp', pe', pi', py', zf', zu', mf', mb', mst', wb', wst', ww', md', mi', mj'⟩ := Q
  simp only at hN
  subst hN
  have h1 : M1 x c n ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ =
      M1 x c n ⟨N, d', sb', st', sw', sp', pe', pi', py', zf', zu', mf', mb', mst', wb', wst', ww', md', mi', mj'⟩ :=
    M1_eq_of_nrm x c n ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ ⟨N, d', sb', st', sw', sp', pe', pi', py', zf', zu', mf', mb', mst', wb', wst', ww', md', mi', mj'⟩ rfl (fun i j => tutteZ_eq_of_nrm x c n _ h i j)
  have h2 : M1 x c n (OPar.pert ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ e y) =
      M1 x c n (OPar.pert ⟨N, d', sb', st', sw', sp', pe', pi', py', zf', zu', mf', mb', mst', wb', wst', ww', md', mi', mj'⟩ e y) :=
    M1_eq_of_nrm x c n (OPar.pert ⟨N, d, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ e y) (OPar.pert ⟨N, d', sb', st', sw', sp', pe', pi', py', zf', zu', mf', mb', mst', wb', wst', ww', md', mi', mj'⟩ e y) rfl (fun i j => tutteZ_eq_of_nrm x c n _ hp i j)
  rw [h1, h2]
theorem noImp_iff (x c : List Bool) (n : ℕ) (P Q : OPar) (h : nrm P = nrm Q) :
    NoImp x c n P ↔ NoImp x c n Q := by
  unfold NoImp
  simp only [validPos_iff x c n h, improves_iff x c n P Q h]
theorem defi_iff (x c : List Bool) (n : ℕ) (P Q : OPar) (h : nrm P = nrm Q) (hzP : P.zf = 0) (hzQ : Q.zf = 0)
    (u : ℕ) (hu : u < P.N) (hu' : u < Q.N) :
    (⟨u, hu⟩ : Fin P.N) ∈ defi (M1 x c n P) ↔ (⟨u, hu'⟩ : Fin Q.N) ∈ defi (M1 x c n Q) := by
  rw [mem_defi_M1 x c n P hzP u hu, mem_defi_M1 x c n Q hzQ u hu', rank_of_nrm x c n _ _ (nrm_zr h u),
    rank_of_nrm x c n P Q h]
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
theorem lg_lt (n : ℕ) : 4 * n * n + 4 * n + 4 < 2 ^ gLg n :=
  Nat.lt_pow_succ_log_self (by norm_num) _
theorem lg_ge (n : ℕ) (hn : 1 ≤ n) : 4 ≤ gLg n := by
  unfold gLg
  have : 3 ≤ Nat.log 2 (4 * n * n + 4 * n + 4) := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    nlinarith
  omega
theorem twoN_lt (n : ℕ) : 2 * n + 2 < 2 ^ gLg n := by
  have := lg_lt n; nlinarith
theorem S_eq (n : ℕ) : gS n = 2 * n * (2 * n) := rfl
theorem S_lt (n : ℕ) : gS n < 2 ^ gLg n := by
  have := lg_lt n; unfold gS gN2; nlinarith
theorem pow_b (n : ℕ) : 2 ^ gB n = (2 ^ gLg n) ^ 8 := by
  unfold gB; rw [← pow_mul, mul_comm]
theorem lg_le_b (n : ℕ) : 2 ^ gLg n ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB; omega)
theorem b_ge (n : ℕ) (hn : 1 ≤ n) : 2 ^ 32 ≤ 2 ^ gB n :=
  Nat.pow_le_pow_right (by norm_num) (by unfold gB; have := lg_ge n hn; omega)
theorem pc_one (n L C w : ℕ) : pc n L C w 1 = 2 ^ gB n + L + C + gK n + w + 16 := by simp [pc]
theorem pc_add (n L C w a b : ℕ) : pc n L C w (a + b) = pc n L C w a * pc n L C w b := by
  simp [pc, pow_add]
theorem pc_ge (n L C w : ℕ) (hn : 1 ≤ n) : 2 ^ 32 ≤ pc n L C w 1 := by
  rw [pc_one]; have := b_ge n hn; generalize 2 ^ gB n = B at *; omega
theorem pc_pos (n L C w k : ℕ) : 1 ≤ pc n L C w k := Nat.one_le_pow _ _ (by positivity)
theorem pc_mono (n L C w : ℕ) {a b : ℕ} (h : a ≤ b) : pc n L C w a ≤ pc n L C w b :=
  Nat.pow_le_pow_right (by positivity) h
theorem pc_absorb (n L C w : ℕ) (hn : 1 ≤ n) (k c : ℕ) (hc : c ≤ 2 ^ 32) :
    c * pc n L C w k ≤ pc n L C w (k + 1) := by
  rw [pc_add, mul_comm (pc n L C w k)]
  exact Nat.mul_le_mul_right _ (hc.trans (pc_ge n L C w hn))
theorem pc_le_of (n L C w : ℕ) (hn : 1 ≤ n) {k k' a : ℕ} (ha : a ≤ pc n L C w k) (h : k < k') :
    a ≤ pc n L C w k' := ha.trans (pc_mono n L C w (by omega))
theorem pc_sum (n L C w : ℕ) (hn : 1 ≤ n) {k a b : ℕ} (ha : a ≤ pc n L C w k) (hb : b ≤ pc n L C w k) :
    a + b ≤ pc n L C w (k + 1) := by
  have := pc_absorb n L C w hn k 2 (by norm_num); omega
theorem pc_mul (n L C w : ℕ) {k k' a b : ℕ} (ha : a ≤ pc n L C w k) (hb : b ≤ pc n L C w k') :
    a * b ≤ pc n L C w (k + k') := by
  rw [pc_add]; exact Nat.mul_le_mul ha hb
theorem le_pc1_b (n L C w : ℕ) : 2 ^ gB n ≤ pc n L C w 1 := by rw [pc_one]; generalize 2 ^ gB n = B; omega
theorem le_pc1_C (n L C w : ℕ) : C ≤ pc n L C w 1 := by rw [pc_one]; generalize 2 ^ gB n = B; omega
theorem le_pc1_L (n L C w : ℕ) : L ≤ pc n L C w 1 := by rw [pc_one]; generalize 2 ^ gB n = B; omega
theorem le_pc1_w (n L C w : ℕ) : w ≤ pc n L C w 1 := by rw [pc_one]; generalize 2 ^ gB n = B; omega
theorem le_pc1_K (n L C w : ℕ) : gK n + 2 ≤ pc n L C w 1 := by rw [pc_one]; generalize 2 ^ gB n = B; omega
theorem wide_base {n C w : ℕ} (h : WideOK n C w) : 2 ^ gB n + C + gK n + 16 < 2 ^ w := by
  unfold WideOK at h
  have h1 : 2 ^ gB n + C + gK n + 16 ≤ (2 ^ gB n + C + gK n + 16) ^ 8 :=
    Nat.le_self_pow (by norm_num) _
  omega
theorem wide_b {n C w : ℕ} (h : WideOK n C w) : gB n < w := by
  have h1 := wide_base h
  have h2 : 2 ^ gB n < 2 ^ w := by generalize 2 ^ gB n = B at *; generalize 2 ^ w = W at *; omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
theorem wide_C {n C w : ℕ} (h : WideOK n C w) : C < 2 ^ w := by
  have := wide_base h; generalize 2 ^ gB n = B at *; generalize 2 ^ w = W at *; omega
theorem wide_K {n C w : ℕ} (h : WideOK n C w) : gK n < 2 ^ w := by
  have := wide_base h; generalize 2 ^ gB n = B at *; generalize 2 ^ w = W at *; omega
theorem wide_pb {n C w : ℕ} (h : WideOK n C w) : 2 ^ gB n < 2 ^ w := by
  have := wide_base h; generalize 2 ^ gB n = B at *; generalize 2 ^ w = W at *; omega
theorem wide_le {n C w : ℕ} (h : WideOK n C w) {a : ℕ} (ha : a ≤ (2 ^ gB n + C + gK n + 16) ^ 8) :
    a < 2 ^ w := lt_of_le_of_lt ha h
theorem wide_pow {n C w : ℕ} (h : WideOK n C w) {a i : ℕ} (ha : a ≤ (2 ^ gB n + C + gK n + 16) ^ i)
    (hi : i ≤ 8) : a < 2 ^ w :=
  wide_le h (ha.trans (Nat.pow_le_pow_right (by positivity) hi))
theorem N_lt_lg (n N : ℕ) (hN : N ≤ 2 * n) : N + 2 < 2 ^ gLg n := by
  have := twoN_lt n; omega
theorem N_le_b (n N : ℕ) (hN : N ≤ 2 * n) : N + 2 ≤ 2 ^ gB n := by
  have := N_lt_lg n N hN; have := lg_le_b n; omega
theorem wide_rank1 {n C w N : ℕ} (h : WideOK n C w) (hN : N ≤ 2 * n) :
    4 * (N + 1) * (2 ^ gB n + 1) ^ 2 < 2 ^ w := by
  apply wide_pow h (i := 4) _ (by norm_num)
  have h1 := N_le_b n N hN
  generalize 2 ^ gB n = B at *
  set Q := B + C + gK n + 16
  have hQ : N + 18 ≤ Q := by omega
  have hQ1 : 4 * (N + 1) ≤ Q * Q := by nlinarith
  have hQ2 : B + 1 ≤ Q := by omega
  calc 4 * (N + 1) * (B + 1) ^ 2 ≤ (Q * Q) * Q ^ 2 := by gcongr
    _ = Q ^ 4 := by ring
theorem wide_N3 {n C w N : ℕ} (h : WideOK n C w) (hN : N ≤ 2 * n) : (N + 2) ^ 3 < 2 ^ w := by
  apply wide_pow h (i := 3) _ (by norm_num)
  have h1 := N_le_b n N hN
  exact Nat.pow_le_pow_left (by omega) 3
theorem rank_K (n N : ℕ) (hN : N ≤ 2 * n) :
    (N * (N * (2 ^ gB n) ^ 2) + 1) ^ N < 2 ^ gK n := by
  have hN2 : N * N + 1 ≤ 2 ^ (2 * gLg n) := by
    have := N_lt_lg n N hN
    rw [pow_mul']
    nlinarith
  have h1 : N * (N * (2 ^ gB n) ^ 2) + 1 ≤ 2 ^ (2 * gLg n + 2 * gB n) := by
    rw [pow_add, show 2 ^ (2 * gB n) = (2 ^ gB n) ^ 2 by rw [← pow_mul, mul_comm]]
    have : 1 ≤ (2 ^ gB n) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    generalize (2 ^ gB n) ^ 2 = B2 at *
    generalize 2 ^ (2 * gLg n) = M at *
    nlinarith
  have h2 : (N * (N * (2 ^ gB n) ^ 2) + 1) ^ N ≤ 2 ^ ((2 * gLg n + 2 * gB n) * (2 * n)) := by
    rw [pow_mul]
    calc (N * (N * (2 ^ gB n) ^ 2) + 1) ^ N ≤ (2 ^ (2 * gLg n + 2 * gB n)) ^ N := Nat.pow_le_pow_left h1 _
      _ ≤ (2 ^ (2 * gLg n + 2 * gB n)) ^ (2 * n) := Nat.pow_le_pow_right (Nat.one_le_two_pow) hN
  apply lt_of_le_of_lt h2
  apply Nat.pow_lt_pow_right (by norm_num)
  unfold gK gs
  have : 1 ≤ gN2 n * 2 ^ gB n + 1 := by omega
  have h3 : (gN2 n * (gLg n + gB n) + 2) * 3 ≤ (gN2 n * (gLg n + gB n) + 2) * (gN2 n * 2 ^ gB n + 1) ∨
      n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · right; exact h
    · left
      apply Nat.mul_le_mul_left
      have : 1 ≤ 2 ^ gB n := Nat.one_le_two_pow
      unfold gN2; nlinarith
  rcases h3 with h3 | h3
  · unfold gN2 at h3 ⊢; nlinarith
  · subst h3; simp [gN2]
theorem eng_fit (E : EngOps) (hE : EngOK E) (n N C : ℕ) (hN : N ≤ 2 * n) (hC : gU n ≤ C) :
    gEB n + E.size N (gK n) ≤ C := by
  have h1 := hE.size_le N (gK n)
  have h2 : 64 * (N + 2) ^ 3 * (gK n + 1) ≤ gESZ n := by
    unfold gESZ gN2
    have : (N + 2) ^ 3 ≤ (2 * n + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    gcongr
  unfold gU at hC
  omega
theorem rank_cost (n L C w N : ℕ) (hn : 1 ≤ n) (hN : N ≤ 2 * n) :
    rkCost N (gK n) (C + w + entCost L C w + 2) ≤ pc n L C w 12 := by
  unfold rkCost engCost entCost
  set U := pc n L C w 1 with hU
  have hA : (N + 2) ^ 18 ≤ U ^ 3 := by
    have h1 : N + 2 ≤ 2 ^ gLg n := (N_lt_lg n N hN).le
    have h2 : (2 ^ gLg n) ^ 24 = (2 ^ gB n) ^ 3 := by rw [pow_b]; ring
    calc (N + 2) ^ 18 ≤ (2 ^ gLg n) ^ 18 := Nat.pow_le_pow_left h1 _
      _ ≤ (2 ^ gLg n) ^ 24 := Nat.pow_le_pow_right (Nat.one_le_two_pow) (by norm_num)
      _ = (2 ^ gB n) ^ 3 := h2
      _ ≤ U ^ 3 := Nat.pow_le_pow_left (le_pc1_b n L C w) _
  have hB : gK n + 2 ≤ U := le_pc1_K n L C w
  have hm : C + w + 1000 * (L + C + w + 10) + 2 ≤ 2000 * U := by
    rw [hU, pc_one]; generalize 2 ^ gB n = B; omega
  have hU32 : 2 ^ 32 ≤ U := pc_ge n L C w hn
  have hpc : pc n L C w 12 = U ^ 12 := by rw [hU]; simp [pc]
  rw [hpc]
  have hc : 1000 * 1000000 * 200 * 2000 ≤ U ^ 2 := by
    have h1 : 1000 * 1000000 * 200 * 2000 ≤ (2 ^ 32) ^ 2 := by norm_num
    exact h1.trans (Nat.pow_le_pow_left hU32 2)
  calc 1000 * (N + 2) * (gK n + 2) *
        (1000000 * (N + 2) ^ 16 * (gK n + 2) ^ 3 * (200 * (N + 2) * (C + w + 1000 * (L + C + w + 10) + 2)))
      = (1000 * 1000000 * 200) * ((N + 2) ^ 18) * ((gK n + 2) ^ 4) * (C + w + 1000 * (L + C + w + 10) + 2) := by ring
    _ ≤ (1000 * 1000000 * 200) * (U ^ 3) * (U ^ 4) * (2000 * U) := by gcongr
    _ = (1000 * 1000000 * 200 * 2000) * U ^ 8 := by ring
    _ ≤ U ^ 2 * U ^ 8 := by gcongr
    _ ≤ U ^ 12 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ} {L : List Reg}
def Rsb : Reg := rg 28
def Rt : Reg := rg 29
def Rv : Reg := rg 30
def Rres : Reg := rg 31
def Rm : Reg := rg 32
def Rt1 : Reg := rg 33
def Rlim : Reg := rg 34
def Rt2 : Reg := rg 35
def Rstar : Reg := rg 42
def Rd : Reg := rg 43
def Rr : Reg := rg 44
def Re : Reg := rg 45
def Rk : Reg := rg 46
def Ru : Reg := rg 47
theorem rg_inj (a b : ℕ) : rg a = rg b ↔ a % 512 = b % 512 := by
  simp [rg, Fin.ext_iff]
theorem rg_val' (k : ℕ) : (rg k).val = k % 512 := rfl
theorem setReg_reg (s : St NR) (r q : Reg) (v : ℕ) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  simp [setReg, Function.update_apply]
abbrev tbc (tb : ℕ) : ℕ := tb + p1Scr
structure Stp (x : List Bool) (w tb : ℕ) (L : List Reg) (s s' : St NR) : Prop where
  lo : ∀ q : Reg, q.val < 64 → q ∉ L → s'.reg q = s.reg q
  hi : ∀ q : Reg, 64 ≤ q.val → ¬ Scr tb p1Tot q → s'.reg q = s.reg q
  out : s'.out = s.out
  len : s'.cat.length = s.cat.length
  rok : RegOK w s'
  hok : HeadsOK x s'
theorem Stp.refl {tb : ℕ} {L : List Reg} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) :
    Stp x w tb L s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hR, hH⟩
theorem Stp.trans {tb : ℕ} {L1 L2 : List Reg} {s s1 s2 : St NR} (h1 : Stp x w tb L1 s s1)
    (h2 : Stp x w tb L2 s1 s2) : Stp x w tb (L1 ++ L2) s s2 :=
  ⟨fun q hq hL => by
      rw [List.mem_append, not_or] at hL
      rw [h2.lo q hq hL.2, h1.lo q hq hL.1],
   fun q hq hs => by rw [h2.hi q hq hs, h1.hi q hq hs],
   h2.out.trans h1.out, h2.len.trans h1.len, h2.rok, h2.hok⟩
theorem Stp.mono {tb : ℕ} {L L' : List Reg} {s s' : St NR} (h : Stp x w tb L s s')
    (hL : ∀ q, q ∈ L → q ∈ L') : Stp x w tb L' s s' :=
  ⟨fun q hq hL' => h.lo q hq (fun h' => hL' (hL q h')), h.hi, h.out, h.len, h.rok, h.hok⟩
theorem Stp.reg_eq {tb : ℕ} {L : List Reg} {s s' : St NR} (h : Stp x w tb L s s') {q : Reg}
    (hq : q.val < 64) (hL : q ∉ L) : s'.reg q = s.reg q := h.lo q hq hL
def opsP : List (Op NR) → Prog NR
  | [] => .skip
  | o :: os => .seq (.op o) (opsP os)
def runOps (x : List Bool) (w : ℕ) : List (Op NR) → St NR → St NR
  | [], s => s
  | o :: os, s => runOps x w os (o.sem x w s)
theorem term_opsP : ∀ (l : List (Op NR)) (s : St NR),
    Terminates x w (opsP l) s (fun s' => s' = runOps x w l s) l.length
  | [], s => Terminates.skip rfl
  | o :: os, s => by
    obtain ⟨s', t, he, hq, ht⟩ := term_opsP os (o.sem x w s)
    refine ⟨s', 1 + t, .seq (.op o s) he, hq, ?_⟩
    simp only [List.length_cons]; omega
def OpIn (L : List Reg) : Op NR → Prop
  | .inc r => r ∈ L ∧ r.val < 64
  | .dec r => r ∈ L ∧ r.val < 64
  | .clr r => r ∈ L ∧ r.val < 64
  | .mov r _ => r ∈ L ∧ r.val < 64
  | .add r _ => r ∈ L ∧ r.val < 64
  | .sub r _ => r ∈ L ∧ r.val < 64
  | .shl r => r ∈ L ∧ r.val < 64
  | .shr r => r ∈ L ∧ r.val < 64
  | _ => False
theorem runOps_cat : ∀ (l : List (Op NR)) (s : St NR), (∀ o ∈ l, OpIn L o) →
    (runOps x w l s).cat = s.cat ∧ (runOps x w l s).out = s.out ∧ (runOps x w l s).ih = s.ih ∧
      (runOps x w l s).ch = s.ch
  | [], s, _ => ⟨rfl, rfl, rfl, rfl⟩
  | o :: os, s, h => by
    have ho := h o (by simp)
    have ih := runOps_cat os (o.sem x w s) (fun o' ho' => h o' (by simp [ho']))
    simp only [runOps]
    rw [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    cases o <;> simp_all [OpIn, Op.sem]
theorem runOps_reg : ∀ (l : List (Op NR)) (s : St NR), (∀ o ∈ l, OpIn L o) →
    ∀ q : Reg, (q.val < 64 → q ∉ L) → (runOps x w l s).reg q = s.reg q
  | [], s, _, q, _ => rfl
  | o :: os, s, h, q, hq => by
    have ho := h o (by simp)
    simp only [runOps]
    rw [runOps_reg os (o.sem x w s) (fun o' ho' => h o' (by simp [ho'])) q hq]
    have hne : ∀ r : Reg, r ∈ L ∧ r.val < 64 → q ≠ r := by
      rintro r ⟨hr, hr2⟩ rfl; exact hq hr2 hr
    cases o <;> simp only [OpIn] at ho <;> simp [Op.sem, setReg_reg, hne _ ho]
theorem stp_runOps {tb : ℕ} (htb : 64 ≤ tb) (l : List (Op NR)) (s : St NR) (hl : ∀ o ∈ l, OpIn L o)
    (hR : RegOK w s) (hH : HeadsOK x s) : Stp x w tb L s (runOps x w l s) := by
  have hc := runOps_cat (x := x) (w := w) l s hl
  refine ⟨fun q hq hL => runOps_reg l s hl q (fun _ => hL), fun q hq _ =>
    runOps_reg l s hl q (fun h => by omega), hc.2.1, by rw [hc.1], ?_, ?_⟩
  · have : ∀ (l : List (Op NR)) (s : St NR), RegOK w s → RegOK w (runOps x w l s) := by
      intro l; induction l with
      | nil => intro s h; exact h
      | cons o os ih => intro s h; exact ih _ (h.sem o)
    exact this l s hR
  · unfold HeadsOK at *; rw [hc.1, hc.2.2.1, hc.2.2.2]; exact hH
theorem stp_opsP {tb : ℕ} (htb : 64 ≤ tb) (l : List (Op NR)) (s : St NR) (hl : ∀ o ∈ l, OpIn L o)
    (hR : RegOK w s) (hH : HeadsOK x s) {Q : St NR → Prop}
    (hQ : Stp x w tb L s (runOps x w l s) → (runOps x w l s).cat = s.cat → Q (runOps x w l s)) :
    Terminates x w (opsP l) s Q l.length :=
  (term_opsP l s).mono (fun s' hs' => hs' ▸ hQ (stp_runOps htb l s hl hR hH)
    (runOps_cat l s hl).1) le_rfl
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
structure Hyp (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (I : ImpOps) : Prop where
  hL : LibOK L
  hE : EngOK E
  hR : RankOK E R
  hO : OracleOK ent1 ent2
  hI : ImpOK E I
  hB : Bridge1
  hJ : RankJump
  hD : DefiPersist
  hGL : GeelenLocalOpt
theorem term_heads {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hH : HeadsOK x s) (hR : RegOK w s) :
    Terminates x w P s (fun s' => Q s' ∧ HeadsOK x s' ∧ s'.cat.length = s.cat.length ∧ RegOK w s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, Exec.heads he hH.1 hH.2, Exec.catLen he, Exec.regOK he hR⟩, ht⟩
theorem low_not_scr {q : Reg} (hq : q.val < 64) {t k : ℕ} (ht : 64 ≤ t) : ¬ Scr t k q := by
  unfold Scr; omega
theorem scr_sub {tb : ℕ} {q : Reg} {k : ℕ} (hk : p1Scr + k ≤ p1Tot) (h : Scr (tbc tb) k q) :
    Scr tb p1Tot q := by
  unfold Scr tbc at *; simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr] at *; omega
def libC (C w : ℕ) : ℕ := 20 * (2 * C + w + 2)
theorem libC_le (n L C w : ℕ) (hn : 1 ≤ n) : libC C w ≤ pc n L C w 2 := by
  have h1 := le_pc1_C n L C w; have h2 := le_pc1_w n L C w; have h3 := pc_ge n L C w hn
  have : pc n L C w 2 = pc n L C w 1 * pc n L C w 1 := by rw [← pc_add]
  rw [this]; unfold libC
  have : 20 * (2 * C + w + 2) ≤ 100 * pc n L C w 1 := by omega
  calc 20 * (2 * C + w + 2) ≤ 100 * pc n L C w 1 := this
    _ ≤ pc n L C w 1 * pc n L C w 1 := Nat.mul_le_mul_right _ (by omega)
section lib
variable {L : LibOps} (hL : LibOK L) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include hL htb htb2
theorem w_readBits {d a len : Reg} (hd : d.val < 64) (ha : a.val < 64) (hl : len.val < 64) {s : St NR}
    (hR : RegOK w s) (hH : HeadsOK x s) (hlen : s.reg len < w) (hfit : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (L.readBits d a len (tbc tb)) s
      (fun s' => s'.reg d = bitsVal s.cat (s.reg a) (s.reg len) ∧ s'.cat = s.cat ∧ Stp x w tb [d] s s')
      (libC s.cat.length w) := by
  have h := term_heads (hL.readBits x w d a len (tbc tb) s (by unfold tbc; simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr, libScr, NR] at *; omega) (low_not_scr hd (by unfold tbc; omega))
    (low_not_scr ha (by unfold tbc; omega)) (low_not_scr hl (by unfold tbc; omega)) hR hlen hH.2 hfit) hH hR
  refine h.mono ?_ ?_
  · rintro s' ⟨⟨hv, ⟨hfr, hcat, hout⟩, hR', _⟩, hH', hlen', _⟩
    refine ⟨hv, hcat, fun q hq hqL => hfr q ?_, fun q hq hs => hfr q ?_, hout, hlen', hR', hH'⟩
    · rintro (rfl | h2); · simp at hqL
      · exact low_not_scr hq (by unfold tbc; omega) h2
    · rintro (rfl | h2); · omega
      · exact hs (scr_sub (by decide) h2)
  · unfold libC; have := hH.2; omega
theorem w_writeBits {a len v : Reg} (ha : a.val < 64) (hl : len.val < 64) (hv : v.val < 64) {s : St NR}
    (hR : RegOK w s) (hH : HeadsOK x s) (hlen : s.reg len < w) (hfit : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (L.writeBits a len v (tbc tb)) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg a) (s.reg len) (s.reg v) ∧ Stp x w tb [] s s')
      (libC s.cat.length w) := by
  have h := term_heads (hL.writeBits x w a len v (tbc tb) s (by unfold tbc; simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr, libScr, NR] at *; omega) (low_not_scr ha (by unfold tbc; omega))
    (low_not_scr hl (by unfold tbc; omega)) (low_not_scr hv (by unfold tbc; omega)) hR hlen hH.2 hfit) hH hR
  refine h.mono ?_ ?_
  · rintro s' ⟨⟨hcat, hfr, hout, hR', _⟩, hH', hlen', _⟩
    refine ⟨hcat, fun q hq _ => hfr q (low_not_scr hq (by unfold tbc; omega)),
      fun q hq hs => hfr q (fun h2 => hs (scr_sub (by decide) h2)), hout, hlen', hR', hH'⟩
  · unfold libC; have := hH.2; omega
theorem w_mul {r a b : Reg} (hr : r.val < 64) (ha : a.val < 64) (hb : b.val < 64) {s : St NR}
    (hR : RegOK w s) (hH : HeadsOK x s) (hfit : 2 * (s.reg a * s.reg b) < 2 ^ w) :
    Terminates x w (L.mul r a b (tbc tb)) s
      (fun s' => s'.reg r = s.reg a * s.reg b ∧ s'.cat = s.cat ∧ Stp x w tb [r] s s')
      (libC s.cat.length w) := by
  have h := term_heads (hL.mul x w r a b (tbc tb) s (by unfold tbc; simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr, libScr, NR] at *; omega) (low_not_scr hr (by unfold tbc; omega))
    (low_not_scr ha (by unfold tbc; omega)) (low_not_scr hb (by unfold tbc; omega)) hR hfit) hH hR
  refine h.mono ?_ ?_
  · rintro s' ⟨⟨hv, ⟨hfr, hcat, hout⟩, hR'⟩, hH', hlen', _⟩
    refine ⟨hv, hcat, fun q hq hqL => hfr q ?_, fun q hq hs => hfr q ?_, hout, hlen', hR', hH'⟩
    · rintro (rfl | h2); · simp at hqL
      · exact low_not_scr hq (by unfold tbc; omega) h2
    · rintro (rfl | h2); · omega
      · exact hs (scr_sub (by decide) h2)
  · unfold libC; omega
end lib
theorem rg_scr_val {tb k : ℕ} (hk : tb + k < NR) : (rg (tb + k)).val = tb + k := rg_val hk
theorem tutteZ_abs_le {n w : ℕ} (x c : List Bool) (P : OPar) (hpar : OParOK n w P) (i j : ℕ) :
    |tutteZ x c n (gN2 n) P i j| ≤ 2 ^ gB n := by
  obtain ⟨_, _, _, hsp, _, _, _, _, _, hsw, hpy⟩ := hpar
  have hsrc : ∀ e, srcV c P.sb P.st P.sw P.sp e ≤ 2 ^ gB n := by
    intro e; unfold srcV
    have := bitsVal_lt c P.sw (P.sb + e * P.st)
    omega
  have haV : ∀ p q, (aV c (gN2 n) P p q : ℤ) ≤ 2 ^ gB n := by
    intro p q; unfold aV; split_ifs
    · exact_mod_cast hpy
    · exact_mod_cast hsrc _
  unfold tutteZ
  split_ifs <;> simp [abs_of_nonneg, haV] <;> (try positivity) <;> (try exact haV _ _)
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem gK_pos (n : ℕ) : 1 ≤ gK n := by
  unfold gK
  generalize gN2 n * (gLg n + 2 * gB n) = A
  generalize gs n * (gN2 n * 2 ^ gB n + 1) = B
  omega
theorem tb_le {tb : ℕ} (htb2 : tb + p1Tot ≤ NR) : tb ≤ 168 := by
  simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr, NR] at *; omega
theorem tbc_ok {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR) :
    64 ≤ tbc tb ∧ tbc tb + rkScr + oScr ≤ NR ∧ tbc tb + impTot ≤ NR := by
  unfold tbc; simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr, NR] at *; omega
theorem scr_out {tb k : ℕ} (htb2 : tb + p1Tot ≤ NR) (hk : k < 64) (K : ℕ) :
    ¬ Scr (tbc tb) K (rg (tb + k)) ∧ 64 ≤ tb → 64 ≤ (rg (tb + k)).val ∨ True := fun _ => Or.inr trivial
theorem rg_tb_val {tb k : ℕ} (htb2 : tb + p1Tot ≤ NR) (hk : k < 64) : (rg (tb + k)).val = tb + k :=
  rg_val (by simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr, NR] at *; omega)
theorem rg_tb_scr {tb k : ℕ} (htb2 : tb + p1Tot ≤ NR) (hk : k < 64) : Scr tb p1Tot (rg (tb + k)) := by
  unfold Scr; rw [rg_tb_val htb2 hk]; simp only [p1Tot, p1Scr, impTot, impScr, rkScr, oScr] at *; omega
theorem rg_tb_not_scrc {tb k : ℕ} (htb2 : tb + p1Tot ≤ NR) (hk : k < 64) (K : ℕ) :
    ¬ Scr (tbc tb) K (rg (tb + k)) := by
  unfold Scr tbc; rw [rg_tb_val htb2 hk]; simp only [p1Scr]; omega
theorem stp_of_frame {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR) {K : ℕ} (hK : p1Scr + K ≤ p1Tot)
    (outs : List Reg) (houts : ∀ q ∈ outs, Scr tb p1Tot q) {s s' : St NR}
    (hfr : ∀ q, q ∉ outs → ¬ Scr (tbc tb) K q → s'.reg q = s.reg q) (hout : s'.out = s.out)
    (hlen : s'.cat.length = s.cat.length) (hR : RegOK w s') (hH : HeadsOK x s') : Stp x w tb [] s s' :=
  ⟨fun q hq _ => hfr q (fun h => by have := houts q h; unfold Scr at this; omega)
      (low_not_scr hq (by unfold tbc; omega)),
   fun q _ hs => hfr q (fun h => hs (houts q h)) (fun h => hs (scr_sub hK h)), hout, hlen, hR, hH⟩
section calls
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem w_rank {n : ℕ} {s : St NR} (hstd : StdPre x w n s) (hpar : OParOK n w (opar s)) :
    Terminates x w (R.rank ent1 oScr (rg tb) (tbc tb)) s
      (fun s' => s'.reg (rg tb) = (M1 x s.cat n (opar s)).rank ∧ s'.cat = s.cat ∧ Stp x w tb [] s s')
      (pc n x.length s.cat.length w 12) := by
  obtain ⟨hn, hxl, hG, hR, hH, hU, hW⟩ := hstd
  have hpar' := hpar
  obtain ⟨hN, hdn, _⟩ := hpar'
  have hNle : s.reg RDim ≤ 2 * n := by simp only [opar] at hN hdn; omega
  have hK : s.reg RK = gK n := hG.2.2.2.2.2.2.1
  have hEB : s.reg REB = gEB n := hG.2.2.2.2.2.2.2.2.1
  obtain ⟨h1, h2, _⟩ := tbc_ok htb htb2
  have hrg := rg_tb_val (k := 0) htb2 (by norm_num)
  simp only [add_zero] at hrg
  have hOK := H.hR.rank charpolyRevBound rankViaCharpolyRev x w ent1 oScr (OInv n s)
    (tutteZ x s.cat n (gN2 n) (opar s)) (2 ^ gB n) (entCost x.length s.cat.length w) (rg tb) (tbc tb) s
    ⟨h1, h2, by unfold Scr tbc; rw [hrg]; simp only [p1Scr]; omega, by rw [hrg]; omega,
     fun s1 s1' hI hregs hlen hout hcat => ⟨fun q hq => by
        rw [hregs q (by simp only [List.mem_singleton]; rintro rfl; omega) (low_not_scr hq h1)]
        exact hI.1 q hq, hlen.trans hI.2.1, fun i hi => by
        rw [hcat i (Or.inl (by rw [hEB]; exact hi))]; exact hI.2.2 i hi⟩,
     ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩, hR, hH, by rw [hK]; exact gK_pos n,
     by rw [hEB, hK]; exact eng_fit E H.hE n _ _ hNle hU, wide_C hW, wide_N3 hW hNle⟩
    (H.hO.ent1 x w n s ⟨hn, hxl, hG, hR, hH, hU, hW⟩ hpar)
    (fun i j _ _ => by exact_mod_cast tutteZ_abs_le x s.cat (opar s) hpar i j)
    (wide_rank1 hW hNle) (by rw [hK]; exact rank_K n _ hNle)
  refine hOK.mono ?_ ?_
  · rintro s' ⟨hv, hfr, hcat, hout, hR', hH'⟩
    refine ⟨hv, hcat, stp_of_frame htb htb2 (K := rkScr + oScr) (by decide) [rg tb] ?_
      (fun q hq hs => hfr q (by simpa using hq) hs) hout
      (by rw [hcat]) hR' hH'⟩
    intro q hq; simp only [List.mem_singleton] at hq; subst hq
    have := rg_tb_scr (k := 0) htb2 (by norm_num); simpa using this
  · rw [hK]; exact rank_cost n x.length s.cat.length w _ hn hNle
theorem nodup5 : [rg tb, rg (tb + 1), rg (tb + 2), rg (tb + 3), rg (tb + 4)].Nodup := by
  have h := tb_le htb2
  have e : [rg tb, rg (tb + 1), rg (tb + 2), rg (tb + 3), rg (tb + 4)] =
      (List.range 5).map (fun k => rg (tb + k)) := by simp [List.range_succ]
  rw [e]
  apply List.Nodup.map_on _ List.nodup_range
  intro a ha b hb hab
  rw [List.mem_range] at ha hb
  have := congrArg Fin.val hab
  rw [rg_val' , rg_val'] at this
  omega
theorem w_findImp {n : ℕ} {s : St NR} (hstd : StdPre x w n s) (hpar : OParOK n w (opar s))
    (hpe : (opar s).pe = 0) (hz : (opar s).zf = 0) :
    Terminates x w (I.findImp (rg tb) (rg (tb + 1)) (rg (tb + 2)) (rg (tb + 3)) (rg (tb + 4)) (tbc tb)) s
      (fun s' => ImpOut x s.cat n (opar s) (s'.reg (rg tb)) (s'.reg (rg (tb + 1))) (s'.reg (rg (tb + 2)))
          (s'.reg (rg (tb + 3))) (s'.reg (rg (tb + 4))) ∧ s'.cat = s.cat ∧ Stp x w tb [] s s')
      (pc n x.length s.cat.length w 26) := by
  obtain ⟨h1, _, h3⟩ := tbc_ok htb htb2
  have hval : ∀ k, k < 64 → (rg (tb + k)).val = tb + k := fun k hk => rg_tb_val htb2 hk
  have hmem : ∀ q ∈ [rg tb, rg (tb + 1), rg (tb + 2), rg (tb + 3), rg (tb + 4)],
      ∃ k, k < 5 ∧ q = rg (tb + k) := by
    intro q hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩
    · exact ⟨3, by norm_num, rfl⟩
    · exact ⟨4, by norm_num, rfl⟩
  have hOK := H.hI.findImp x w n (rg tb) (rg (tb + 1)) (rg (tb + 2)) (rg (tb + 3)) (rg (tb + 4)) (tbc tb) s
    hstd hpar hpe hz h1 h3 (nodup5 H htb htb2) (fun q hq => by
      obtain ⟨k, hk, rfl⟩ := hmem q hq
      exact ⟨by rw [hval k (by omega)]; omega, rg_tb_not_scrc htb2 (by omega) _⟩)
  refine hOK.mono ?_ le_rfl
  rintro s' ⟨himp, hfr, hcat, hout, hR', hH'⟩
  refine ⟨himp, hcat, stp_of_frame htb htb2 (K := impTot) (by decide) _ ?_ hfr hout (by rw [hcat]) hR' hH'⟩
  intro q hq
  obtain ⟨k, hk, rfl⟩ := hmem q hq
  exact rg_tb_scr htb2 (by omega)
theorem w_gls {n : ℕ} (G : SimpleGraph (Fin n)) (hx : x = graphBits G) {s : St NR} (hstd : StdPre x w n s)
    (hpar : OParOK n w (opar s)) (hpe : (opar s).pe = 0) (hz : (opar s).zf = 0) (hsp : (opar s).sp = 0)
    (hsw : gLg n ≤ (opar s).sw) (hdis : SrcDisjoint n (opar s)) :
    Terminates x w (I.gls (rg tb) (tbc tb)) s
      (fun s' => OnlySrc n (opar s) s.cat s'.cat ∧
        (∀ i j, i < (opar s).N → j < (opar s).N →
          1 ≤ aV s'.cat (gN2 n) (opar s) i j ∧ aV s'.cat (gN2 n) (opar s) i j ≤ gY n) ∧
        s'.reg (rg tb) = 2 * matchingNumber (kG G (opar s).d (keepM s.cat (gN2 n) (opar s))) ∧
        (M1 x s'.cat n (opar s)).rank = 2 * matchingNumber (kG G (opar s).d (keepM s.cat (gN2 n) (opar s))) ∧
        Stp x w tb [] s s')
      (pc n x.length s.cat.length w 32) := by
  obtain ⟨h1, _, h3⟩ := tbc_ok htb htb2
  have hrg := rg_tb_val (k := 0) htb2 (by norm_num)
  simp only [add_zero] at hrg
  have hOK := H.hI.gls x w n G (rg tb) (tbc tb) s hx hstd hpar hpe hz hsp hsw hdis h1 h3 (by rw [hrg]; omega)
    (by have := rg_tb_not_scrc (k := 0) htb2 (by norm_num) impTot; simpa using this)
  refine hOK.mono ?_ le_rfl
  rintro s' ⟨honly, hvals, _, hout, hrank, hfr, hout', hR', hH'⟩
  refine ⟨honly, hvals, hout, hrank, stp_of_frame htb htb2 (K := impTot) (by decide) [rg tb] ?_
    (fun q hq hs => hfr q (by simpa using hq) hs) hout' honly.1 hR' hH'⟩
  intro q hq; simp only [List.mem_singleton] at hq; subst hq
  have := rg_tb_scr (k := 0) htb2 (by norm_num); simpa using this
end calls
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
def bbase (n b0 r : ℕ) : ℕ := b0 + r * gBS n
def blkP (n d b0 r : ℕ) : OPar := cP n d (bbase n b0 r) (gB n) (gB n) 1
def wdsP (n d b0 : ℕ) : OPar := cP n d (b0 + 4 * gLg n) (gBS n) (4 * gLg n) 0
def CompFacts (x c0 : List Bool) (n d b0 r e k u : ℕ) : Prop :=
  ValidPos x c0 n (blkP n d b0 r) e ∧
    ((k = 0 ∧ ∃ y, (M1 x c0 n (blkP n d b0 r)).rank < (M1 x c0 n ((blkP n d b0 r).pert e y)).rank) ∨
     (k = 1 ∧ ∃ y, (M1 x c0 n (blkP n d b0 r)).rank = (M1 x c0 n ((blkP n d b0 r).pert e y)).rank ∧
       ∃ hu : u < n + d, (⟨u, hu⟩ : Fin (n + d)) ∈ defi (M1 x c0 n ((blkP n d b0 r).pert e y)) ∧
         (⟨u, hu⟩ : Fin (n + d)) ∉ defi (M1 x c0 n (blkP n d b0 r))))
def CompOK (x : List Bool) (n d b0 : ℕ) (c0 c : List Bool) (r : ℕ) : Prop :=
  ∃ e k u, CompFacts x c0 n d b0 r e k u ∧ 1 ≤ e ∧ e < gS n ∧ k ≤ 1 ∧ u < 2 ^ gLg n ∧
    bitsVal c (bbase n b0 r) (gLg n) = e ∧
    bitsVal c (bbase n b0 r + gLg n) (gLg n) = k ∧
    bitsVal c (bbase n b0 r + 2 * gLg n) (gLg n) = u ∧
    (∀ t, t < gB n → c.getD (bbase n b0 r + e * gB n + t) false = c0.getD (bbase n b0 r + t) false) ∧
    (∀ i, bbase n b0 r + gB n ≤ i → i < bbase n b0 r + gBS n →
      ¬ (bbase n b0 r + e * gB n ≤ i ∧ i < bbase n b0 r + e * gB n + gB n) →
      c.getD i false = c0.getD i false)
theorem lg3_le_b (n : ℕ) : 3 * gLg n ≤ gB n := by unfold gB; omega
theorem BS_eq (n : ℕ) : gBS n = gS n * gB n := rfl
theorem slot_le (n e : ℕ) (he : e < gS n) : e * gB n + gB n ≤ gBS n := by
  rw [BS_eq]; nlinarith
theorem CompOK_congr {x : List Bool} {n d b0 : ℕ} {c0 c c' : List Bool} {r : ℕ}
    (h : ∀ i, bbase n b0 r ≤ i → i < bbase n b0 r + gBS n →
      ¬ (bbase n b0 r + 3 * gLg n ≤ i ∧ i < bbase n b0 r + gB n) → c'.getD i false = c.getD i false)
    (hc : CompOK x n d b0 c0 c r) : CompOK x n d b0 c0 c' r := by
  obtain ⟨e, k, u, hf, he1, he2, hk, hu, h1, h2, h3, h4, h5⟩ := hc
  have hb := lg3_le_b n
  have hBS : gB n ≤ gBS n := by have := slot_le n e he2; omega
  refine ⟨e, k, u, hf, he1, he2, hk, hu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; exact bitsVal_congr _ _ _ _ (fun i hi => h _ (by omega) (by omega) (by omega))
  · rw [← h2]; exact bitsVal_congr _ _ _ _ (fun i hi => h _ (by omega) (by omega) (by omega))
  · rw [← h3]; exact bitsVal_congr _ _ _ _ (fun i hi => h _ (by omega) (by omega) (by omega))
  · intro t ht
    have := slot_le n e he2
    have hb1 : gB n ≤ e * gB n := Nat.le_mul_of_pos_left _ he1
    rw [h _ (by omega) (by omega) (by omega)]; exact h4 t ht
  · intro i hi1 hi2 hi3
    rw [h i (by omega) hi2 (by omega)]; exact h5 i hi1 hi2 hi3
def compC (n : ℕ) (c : List Bool) (bb e k u : ℕ) : List Bool :=
  bitsSet (bitsSet (bitsSet (bitsSet c (bb + e * gB n) (gB n) (bitsVal c bb (gB n))) bb (gLg n) e)
    (bb + gLg n) (gLg n) k) (bb + 2 * gLg n) (gLg n) u
theorem compC_length (n : ℕ) (c : List Bool) (bb e k u : ℕ) : (compC n c bb e k u).length = c.length := by
  simp [compC, bitsSet_length]
theorem compC_getD (n : ℕ) (c : List Bool) (bb e k u i : ℕ) (hi : i < bb + 3 * gLg n ∨ True) :
    (compC n c bb e k u).getD i false =
      if bb + 2 * gLg n ≤ i ∧ i < bb + 2 * gLg n + gLg n ∧ i < c.length then u.testBit (i - (bb + 2 * gLg n)) else
      if bb + gLg n ≤ i ∧ i < bb + gLg n + gLg n ∧ i < c.length then k.testBit (i - (bb + gLg n)) else
      if bb ≤ i ∧ i < bb + gLg n ∧ i < c.length then e.testBit (i - bb) else
      if bb + e * gB n ≤ i ∧ i < bb + e * gB n + gB n ∧ i < c.length then
        (bitsVal c bb (gB n)).testBit (i - (bb + e * gB n)) else c.getD i false := by
  unfold compC
  simp only [getD_bitsSet, bitsSet_length]
theorem compC_out (n : ℕ) (c : List Bool) (bb e k u i : ℕ) (he : e < gS n)
    (hi : i < bb ∨ bb + gBS n ≤ i) : (compC n c bb e k u).getD i false = c.getD i false := by
  rw [compC_getD n c bb e k u i (Or.inr trivial)]
  have := slot_le n e he; have := lg3_le_b n
  have : gB n ≤ gBS n := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem compC_ok {x : List Bool} {n d b0 : ℕ} {c0 c : List Bool} {r e k u : ℕ}
    (hfit : bbase n b0 r + gBS n ≤ c.length)
    (hblk : ∀ i, bbase n b0 r ≤ i → i < bbase n b0 r + gBS n → c.getD i false = c0.getD i false)
    (hf : CompFacts x c0 n d b0 r e k (u % 2 ^ gLg n)) (he1 : 1 ≤ e) (he2 : e < gS n) (hk : k ≤ 1) :
    CompOK x n d b0 c0 (compC n c (bbase n b0 r) e k u) r := by
  have hu : u % 2 ^ gLg n < 2 ^ gLg n := Nat.mod_lt _ (by positivity)
  set bb := bbase n b0 r
  have hb := lg3_le_b n
  have hsl := slot_le n e he2
  have heS := S_lt n
  have hlgb : 2 ^ gLg n ≤ 2 ^ gB n := lg_le_b n
  have hslot : bb + gB n ≤ bb + e * gB n := by nlinarith
  refine ⟨e, k, u % 2 ^ gLg n, hf, he1, he2, hk, hu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bitsVal_of_bits _ _ e _ (fun i hi => ?_), Nat.mod_eq_of_lt (show e < 2 ^ gLg n by omega)]
    rw [compC_getD n c bb e k u _ (Or.inr trivial), if_neg (by omega), if_neg (by omega),
      if_pos ⟨by omega, by omega, by omega⟩]
    congr 1; omega
  · have h2lg : 2 ≤ 2 ^ gLg n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ gLg n := Nat.pow_le_pow_right (by norm_num) (by unfold gLg; omega)
    rw [bitsVal_of_bits _ _ k _ (fun i hi => ?_), Nat.mod_eq_of_lt (show k < 2 ^ gLg n by omega)]
    rw [compC_getD n c bb e k u _ (Or.inr trivial), if_neg (by omega),
      if_pos ⟨by omega, by omega, by omega⟩]
    congr 1; omega
  · rw [bitsVal_of_bits _ _ u _ (fun i hi => ?_)]
    rw [compC_getD n c bb e k u _ (Or.inr trivial), if_pos ⟨by omega, by omega, by omega⟩]
    congr 1; omega
  · intro t ht
    rw [compC_getD n c bb e k u _ (Or.inr trivial), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos ⟨by omega, by omega, by omega⟩, testBit_bitsVal, show bb + e * gB n + t - (bb + e * gB n) = t by omega]
    simp only [ht, decide_true, Bool.true_and]
    exact hblk (bb + t) (by omega) (by omega)
  · intro i hi1 hi2 hi3
    rw [compC_getD n c bb e k u _ (Or.inr trivial), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    exact hblk i (by omega) hi2
def decC (n : ℕ) (c : List Bool) (bb e v : ℕ) : List Bool :=
  bitsSet (bitsSet c bb (gB n) (bitsVal c (bb + e * gB n) (gB n))) (bb + e * gB n) (gB n) (v - 1)
theorem decC_length (n : ℕ) (c : List Bool) (bb e v : ℕ) : (decC n c bb e v).length = c.length := by
  simp [decC, bitsSet_length]
theorem decC_ok {x : List Bool} {n d b0 : ℕ} {c0 c : List Bool} {r e k u : ℕ}
    (hfit : bbase n b0 r + gBS n ≤ c.length) (hlen : c0.length = c.length)
    (hf : CompFacts x c0 n d b0 r e k u) (he1 : 1 ≤ e) (he2 : e < gS n)
    (h4 : ∀ t, t < gB n → c.getD (bbase n b0 r + e * gB n + t) false = c0.getD (bbase n b0 r + t) false)
    (h5 : ∀ i, bbase n b0 r + gB n ≤ i → i < bbase n b0 r + gBS n →
      ¬ (bbase n b0 r + e * gB n ≤ i ∧ i < bbase n b0 r + e * gB n + gB n) →
      c.getD i false = c0.getD i false) :
    ∀ i, (decC n c (bbase n b0 r) e (bitsVal c0 (bbase n b0 r + e * gB n) (gB n) + 1)).getD i false =
      if bbase n b0 r ≤ i ∧ i < bbase n b0 r + gBS n then c0.getD i false else c.getD i false := by
  intro i
  set bb := bbase n b0 r
  have hsl := slot_le n e he2
  have hslot : bb + gB n ≤ bb + e * gB n := by nlinarith
  unfold decC
  rw [Nat.add_sub_cancel, getD_bitsSet, bitsSet_length, getD_bitsSet]
  by_cases h1 : bb + e * gB n ≤ i ∧ i < bb + e * gB n + gB n
  · rw [if_pos ⟨h1.1, h1.2, by omega⟩, if_pos ⟨by omega, by omega⟩, testBit_bitsVal]
    simp only [show i - (bb + e * gB n) < gB n by omega, decide_true, Bool.true_and]
    congr 1; omega
  · by_cases h2 : bb ≤ i ∧ i < bb + gB n
    · rw [if_neg (by tauto), if_pos ⟨h2.1, h2.2, by omega⟩, if_pos ⟨by omega, by omega⟩, testBit_bitsVal]
      simp only [show i - bb < gB n by omega, decide_true, Bool.true_and]
      rw [show bb + e * gB n + (i - bb) = bb + e * gB n + (i - bb) from rfl, h4 _ (by omega)]
      congr 1; omega
    · rw [if_neg (by tauto), if_neg (by tauto)]
      by_cases h3 : bb ≤ i ∧ i < bb + gBS n
      · rw [if_pos h3]; exact h5 i (by omega) h3.2 h1
      · rw [if_neg h3]
theorem srcV_comp {n d b0 : ℕ} {c0 c : List Bool} {r e : ℕ} (he2 : e < gS n)
    (h5 : ∀ i, bbase n b0 r + gB n ≤ i → i < bbase n b0 r + gBS n →
      ¬ (bbase n b0 r + e * gB n ≤ i ∧ i < bbase n b0 r + e * gB n + gB n) →
      c.getD i false = c0.getD i false)
    (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx < gS n) (h3 : idx ≠ e) :
    srcV c (bbase n b0 r) (gB n) (gB n) 1 idx = srcV c0 (bbase n b0 r) (gB n) (gB n) 1 idx := by
  unfold srcV
  congr 1
  apply bitsVal_congr
  intro t ht
  have := slot_le n idx h2
  have hb : gB n ≤ idx * gB n := Nat.le_mul_of_pos_left _ h1
  apply h5 _ (by omega) (by omega)
  rintro ⟨hh1, hh2⟩
  rcases Nat.lt_or_gt_of_ne h3 with h | h
  · have : (idx + 1) * gB n ≤ e * gB n := Nat.mul_le_mul_right _ h
    rw [add_mul] at this; omega
  · have : (e + 1) * gB n ≤ idx * gB n := Nat.mul_le_mul_right _ h
    rw [add_mul] at this; omega
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def bP (n d b0 r pe pi py zf zu : ℕ) : OPar :=
  ⟨n + d, d, bbase n b0 r, gB n, gB n, 1, pe, pi, py, zf, zu, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem blkP_eq (n d b0 r : ℕ) : blkP n d b0 r = bP n d b0 r 0 0 0 0 0 := rfl
theorem pert_blkP (n d b0 r e y : ℕ) : (blkP n d b0 r).pert e y = bP n d b0 r 1 e y 0 0 := rfl
theorem zr_bP (n d b0 r e y u : ℕ) : (bP n d b0 r 1 e y 0 0).p1zr u = bP n d b0 r 1 e y 1 u := rfl
theorem nrm_bP0 (n d b0 r pi py zu : ℕ) : nrm (bP n d b0 r 0 pi py 0 zu) = nrm (blkP n d b0 r) := by
  simp [nrm, bP, blkP, cP]
def BMode (s : St NR) (P : OPar) : Prop :=
  s.reg RDim = P.N ∧ s.reg RDd = P.d ∧ s.reg RSb = P.sb ∧ s.reg RSt = P.st ∧ s.reg RSw = P.sw ∧
  s.reg RSp = P.sp ∧ s.reg RPe = P.pe ∧ s.reg RPi = P.pi ∧ s.reg RPy = P.py ∧ s.reg RZf = P.zf ∧
  s.reg RZu = P.zu ∧ s.reg RMf = 0 ∧ P.mf = 0
theorem nrm_opar {s : St NR} {P : OPar} (h : BMode s P) : nrm (opar s) = nrm P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp [nrm, opar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
theorem oparOK_of {n : ℕ} {s : St NR} {P : OPar} (h : BMode s P) (hP : OParOK n w P) :
    OParOK n w (opar s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, _, k10, k11⟩ := hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [opar, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12] <;> first | assumption | (intro hh; exact absurd rfl hh) | skip
  · rw [h13] at k7; exact k7
theorem blk_fit {n b0 r : ℕ} (hr : r < gS n) : bbase n b0 r + gBS n ≤ b0 + p1Size n := by
  unfold bbase p1Size
  have : (r + 1) * gBS n ≤ gS n * gBS n := Nat.mul_le_mul_right _ hr
  rw [add_mul] at this; omega
theorem bP_ok {n d b0 r pe pi py zf zu : ℕ} (hd : d ≤ n) (hw : gB n < w) (hr : r < gS n)
    (hfit : b0 + p1Size n ≤ gEB n) (hpe : pe ≤ 1) (hzf : zf ≤ 1) (hpy : py ≤ 2 ^ gB n) :
    OParOK n w (bP n d b0 r pe pi py zf zu) := by
  refine ⟨rfl, hd, hw, le_rfl, hpe, hzf, by simp [bP], ?_, by simp [bP], le_rfl, hpy⟩
  intro e he
  have := slot_le n e he
  have := blk_fit (b0 := b0) hr
  simp only [bP]; omega
theorem wdsP_ok {n d b0 : ℕ} (hd : d ≤ n) (hw : gB n < w) (hfit : b0 + p1Size n ≤ gEB n) :
    OParOK n w (wdsP n d b0) := by
  have hb : 8 * gLg n = gB n := rfl
  refine ⟨rfl, hd, by simp [wdsP, cP]; omega, by simp [wdsP, cP], by simp [wdsP, cP], by simp [wdsP, cP],
    by simp [wdsP, cP], ?_, by simp [wdsP, cP], ?_, by simp [wdsP, cP]⟩
  · intro e he
    have h1 := slot_le n 0 (by omega)
    have h2 : (e + 1) * gBS n ≤ gS n * gBS n := Nat.mul_le_mul_right _ he
    simp only [wdsP, cP, p1Size] at *; rw [add_mul] at h2; omega
  · simp only [wdsP, cP]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem validPos_cat (x c c' : List Bool) (n : ℕ) (P : OPar) (hmf : P.mf = 0) (e : ℕ) :
    ValidPos x c n P e ↔ ValidPos x c' n P e := by
  unfold ValidPos adjM
  simp only [keepM_true _ _ P hmf]
def OkW (q : Reg) : Prop := 16 ≤ q.val ∧ q.val < 48 ∧ q.val ≠ 41 ∧ q.val ≠ 43
structure Base (x : List Bool) (w n tb d b0 : ℕ) (sB s : St NR) : Prop where
  std : StdPre x w n s
  rd : s.reg Rd = d
  rb : s.reg P1Base = b0
  fr : ∀ q, ¬ ParamReg q → ¬ P1Reg q → ¬ Scr tb p1Tot q → s.reg q = sB.reg q
  out : s.out = sB.out
  len : s.cat.length = sB.cat.length
theorem Base.stp {n tb d b0 : ℕ} {L : List Reg} {sB s s' : St NR} (hB : Base x w n tb d b0 sB s)
    (hS : Stp x w tb L s s') (hL : ∀ q ∈ L, OkW q) : Base x w n tb d b0 sB s' := by
  have hlo : ∀ q : Reg, q.val < 16 → s'.reg q = s.reg q := fun q hq =>
    hS.lo q (by omega) (fun h => by have := (hL q h).1; omega)
  obtain ⟨h1, h2, hG, hR, hH, hU, hW⟩ := hB.std
  refine ⟨⟨h1, h2, ?_, hS.rok, hS.hok, by rw [hS.len]; exact hU, by rw [hS.len]; exact hW⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : ∀ k, k < 16 → s'.reg (rg k) = s.reg (rg k) := fun k hk => hlo _ (by rw [rg_val']; omega)
    unfold Globals at *
    unfold RN RN2 RS RLg RB RBS RK Rs REB RY RRA RRB RRC R4Lg at *
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hG
    rw [hg 1 (by norm_num), hg 2 (by norm_num), hg 3 (by norm_num), hg 4 (by norm_num), hg 5 (by norm_num),
      hg 6 (by norm_num), hg 7 (by norm_num), hg 8 (by norm_num), hg 9 (by norm_num), hg 10 (by norm_num),
      hg 11 (by norm_num), hg 12 (by norm_num), hg 13 (by norm_num), hg 14 (by norm_num)]
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩
  · rw [hS.lo Rd (by simp [Rd, rg_val']) (fun h => by have := (hL _ h).2.2.2; simp [Rd, rg_val'] at this)]
    exact hB.rd
  · rw [hS.lo P1Base (by simp [P1Base, rg_val']) (fun h => by have := (hL _ h).2.2.1; simp [P1Base, rg_val'] at this)]
    exact hB.rb
  · intro q hp h1 hs
    by_cases hq : q.val < 64
    · rw [hS.lo q hq (fun h => by
        obtain ⟨a, b, _, _⟩ := hL q h
        by_cases hh : q.val < 36
        · exact hp ⟨a, hh⟩
        · exact h1 ⟨by omega, b⟩)]
      exact hB.fr q hp h1 hs
    · rw [hS.hi q (by omega) hs]; exact hB.fr q hp h1 hs
  · rw [hS.out]; exact hB.out
  · rw [hS.len]; exact hB.len
theorem forUp' {i n : Reg} {body : Prog NR} (I : ℕ → St NR → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hin : i ≠ n)
    (hIi : ∀ k s, 1 ≤ k → k ≤ N → I k s → I k (setReg s i k))
    (hbody : ∀ k s, k < N → I k s → s.reg i = k → s.reg n = N →
      Terminates x w body s (fun s' => I (k + 1) s' ∧ s'.reg i = k ∧ s'.reg n = N) B) :
    ∀ k₀ s, k₀ ≤ N → I k₀ s → s.reg i = k₀ → s.reg n = N →
      Terminates x w (forUp i n body) s (fun s' => I N s' ∧ s'.reg i = N ∧ s'.reg n = N)
        ((N - k₀ + 1) * (B + 2)) := by
  intro k₀ s hk₀ hI hi hn
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n) (p := .seq body (.op (.inc i)))
    (fun s => ∃ k, k ≤ N ∧ I k s ∧ s.reg i = k ∧ s.reg n = N) (fun s => N - s.reg i) (B + 1)
    (by
      rintro s ⟨k, hk, hIk, hik, hnk⟩ hc
      simp only [Cond.eval, decide_eq_true_eq] at hc
      have hkN : k < N := by omega
      have h1 := hbody k s hkN hIk hik hnk
      refine (Terminates.seq h1 (fun s' hs' => Terminates.op ?_ le_rfl)).mono (fun s' h => h) le_rfl
      obtain ⟨hI', hi', hn'⟩ := hs'
      have hsem : (Op.inc i).sem x w s' = setReg s' i (k + 1) := by
        simp [Op.sem, hi', Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)]
      rw [hsem]
      refine ⟨⟨k + 1, by omega, hIi _ _ (by omega) (by omega) hI', ?_, ?_⟩, ?_⟩
      · simp [setReg_reg]
      · rw [setReg_reg, if_neg (Ne.symm hin)]; exact hn'
      · simp [setReg_reg]; omega)
    s ⟨k₀, hk₀, hI, hi, hn⟩
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨k, hk, hIk, hik, hnk⟩, hc⟩
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
    have : k = N := by omega
    subst this
    exact ⟨hIk, hik, hnk⟩
  · simp [hi]
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
theorem N2_eq (n : ℕ) : gN2 n * gN2 n = gS n := rfl
theorem M1_bP_full {n : ℕ} (G : SimpleGraph (Fin n)) {x : List Bool} (hx : x = graphBits G)
    {c c0 : List Bool} {d b0 r : ℕ} (hd : d ≤ n)
    (hag : ∀ i, bbase n b0 r ≤ i → i < bbase n b0 r + gBS n → c.getD i false = c0.getD i false)
    (pe pi py zf zu : ℕ) :
    M1 x c n (bP n d b0 r pe pi py zf zu) = M1 x c0 n (bP n d b0 r pe pi py zf zu) := by
  apply M1_cat_congr G x c c0 hx _ rfl rfl (by simp only [bP, gN2]; omega)
  intro idx _ h2 _
  simp only [bP, srcV]
  congr 1
  apply bitsVal_congr
  intro t ht
  have := slot_le n idx (by rw [← N2_eq]; exact h2)
  exact hag _ (by omega) (by omega)
theorem M1_bP_comp {n : ℕ} (G : SimpleGraph (Fin n)) {x : List Bool} (hx : x = graphBits G)
    {c c0 : List Bool} {d b0 r e : ℕ} (hd : d ≤ n) (he2 : e < gS n)
    (h5 : ∀ i, bbase n b0 r + gB n ≤ i → i < bbase n b0 r + gBS n →
      ¬ (bbase n b0 r + e * gB n ≤ i ∧ i < bbase n b0 r + e * gB n + gB n) →
      c.getD i false = c0.getD i false)
    (py zf zu : ℕ) :
    M1 x c n (bP n d b0 r 1 e py zf zu) = M1 x c0 n (bP n d b0 r 1 e py zf zu) := by
  apply M1_cat_congr G x c c0 hx _ rfl rfl (by simp only [bP, gN2]; omega)
  intro idx h1 h2 h3
  have hne : idx ≠ e := fun h => h3 ⟨by simp [bP], by simp [bP, h]⟩
  exact srcV_comp (d := d) he2 h5 idx h1 (by rw [← N2_eq]; exact h2) hne
theorem validPos_e {x c : List Bool} {n : ℕ} {P : OPar} {e : ℕ} (hN : P.N ≤ gN2 n)
    (h : ValidPos x c n P e) : 1 ≤ e ∧ e < gS n := by
  obtain ⟨i, j, hij, hj, he, _⟩ := h
  subst he
  refine ⟨by omega, ?_⟩
  have : (i + 1) * gN2 n ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul] at this; rw [← N2_eq]; omega
theorem fwd_xfer (hB : Bridge1) {n : ℕ} (G : SimpleGraph (Fin n)) {x : List Bool} (hx : x = graphBits G)
    {c c0 : List Bool} {d b0 r : ℕ} (hd : d ≤ n)
    (hag : ∀ i, bbase n b0 r ≤ i → i < bbase n b0 r + gBS n → c.getD i false = c0.getD i false)
    {Q : OPar} (hQ : nrm Q = nrm (blkP n d b0 r)) (hQz : Q.zf = 0) {f e y k u : ℕ}
    (hI : ImpOut x c n Q f e y k u) (hf : f ≠ 0) :
    CompFacts x c0 n d b0 r e k (u % 2 ^ gLg n) ∧ 1 ≤ e ∧ e < gS n ∧ k ≤ 1 := by
  rcases hI with ⟨hf0, _⟩ | ⟨_, hv, _, _, _, hk⟩
  · exact absurd hf0 hf
  have hN : Q.N = n + d := nrm_N hQ
  have hv' : ValidPos x c0 n (blkP n d b0 r) e :=
    (validPos_cat x c c0 n _ rfl e).1 ((validPos_iff x c n hQ e).1 hv)
  have heS := validPos_e (by simp [blkP, cP, gN2]; omega) hv'
  have hM : M1 x c n (blkP n d b0 r) = M1 x c0 n (blkP n d b0 r) := M1_bP_full G hx hd hag 0 0 0 0 0
  have hMp : M1 x c n ((blkP n d b0 r).pert e y) = M1 x c0 n ((blkP n d b0 r).pert e y) :=
    M1_bP_full G hx hd hag 1 e y 0 0
  have hr1 := rank_of_nrm x c n _ _ hQ
  have hr2 := rank_of_nrm x c n _ _ (nrm_pert hQ e y)
  rcases hk with ⟨hk0, hlt⟩ | ⟨hk1, heq, hu, hin, hout⟩
  · refine ⟨⟨hv', Or.inl ⟨hk0, y, ?_⟩⟩, heS.1, heS.2, by omega⟩
    rw [← hM, ← hMp, ← hr1, ← hr2]; exact hlt
  · have hu' : u < n + d := by omega
    have hmod : u % 2 ^ gLg n = u := Nat.mod_eq_of_lt (by have := N_lt_lg n (n + d) (by omega); omega)
    refine ⟨⟨hv', Or.inr ⟨hk1, y, ?_, ?_⟩⟩, heS.1, heS.2, by omega⟩
    · rw [← hM, ← hMp, ← hr1, ← hr2]; exact heq
    · rw [hmod]
      refine ⟨hu', ?_, ?_⟩
      · have := (defi_iff x c n (Q.pert e y) ((blkP n d b0 r).pert e y) (nrm_pert hQ e y) hQz rfl u hu hu').1 hin
        rw [hMp] at this; exact this
      · intro hc
        apply hout
        have h2 : (⟨u, hu'⟩ : Fin (n + d)) ∈ defi (M1 x c n (blkP n d b0 r)) := by rw [hM]; exact hc
        exact (defi_iff x c n Q (blkP n d b0 r) hQ hQz rfl u hu hu').2 h2
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def setOps (rsb rst rsw : Reg) (sp1 : Bool) : List (Op NR) :=
  [.mov RDd Rd, .mov RDim RN, .add RDim Rd, .mov RSb rsb, .mov RSt rst, .mov RSw rsw, .clr RSp] ++
    (if sp1 then [.inc RSp] else []) ++ [.clr RPe, .clr RPy, .clr RZf, .clr RMf]
def setL : List Reg := [RDd, RDim, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf]
theorem setL_okw : ∀ q ∈ setL, OkW q := by
  simp only [setL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [OkW, RDd, RDim, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, rg_val']
def uP (N d sb st sw sp pi zu : ℕ) : OPar := ⟨N, d, sb, st, sw, sp, 0, pi, 0, 0, zu, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem setOps_spec {n tb d b0 : ℕ} (htb : 64 ≤ tb) (hd : d ≤ n) {sB s : St NR} (hb : Base x w n tb d b0 sB s)
    (rsb rst rsw : Reg) (sp1 : Bool) (h1' : rsb ∉ setL) (h2' : rst ∉ setL) (h3' : rsw ∉ setL) :
    Terminates x w (opsP (setOps rsb rst rsw sp1)) s
      (fun s' => BMode s' (uP (n + d) d (s.reg rsb) (s.reg rst) (s.reg rsw) (if sp1 then 1 else 0)
          (s.reg RPi) (s.reg RZu)) ∧ s'.cat = s.cat ∧ Stp x w tb setL s s')
      12 := by
  have hW := hb.std.2.2.2.2.2.2
  have hwb := wide_b hW
  have hnd : n + d < 2 ^ w := by
    have := wide_pb hW; have := N_le_b n (n + d) (by omega); omega
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hRN : s.reg RN = n := hb.std.2.2.1.1
  have hRd : s.reg Rd = d := hb.rd
  simp only [setL, List.mem_cons, List.not_mem_nil, or_false, not_or, RDd, RDim, RSb, RSt, RSw, RSp, RPe, RPy,
    RZf, RMf] at h1' h2' h3'
  simp only [RN, Rd] at hRN hRd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h3'
  cases sp1 <;>
  · refine (stp_opsP (L := setL) htb _ s ?_ hb.std.2.2.2.1 hb.std.2.2.2.2.1 ?_).mono (fun _ h => h) (by simp [setOps])
    · simp only [setOps, List.cons_append, List.nil_append, Bool.false_eq_true, if_false, if_true,
        List.forall_mem_cons, List.forall_mem_nil, and_true]
      simp [OpIn, setL, RDd, RDim, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, rg_val']
    · intro hS hc
      refine ⟨?_, hc, hS⟩
      simp only [BMode, uP, setOps, runOps, List.cons_append, List.nil_append, Bool.false_eq_true,
        if_false, if_true, Op.sem, setReg_reg]
      simp only [RDd, RDim, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RN, Rd]
      simp (config := { decide := true }) only [rg_inj, Nat.reduceMod, if_true, if_false, a1, a2, a3, a4, a5,
        a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
        hRN, hRd, Nat.mod_eq_of_lt hnd, Nat.mod_eq_of_lt hw1, zero_add, and_self, and_true]
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem Stp.get {tb : ℕ} {L : List Reg} {s s' : St NR} (h : Stp x w tb L s s') (q : Reg)
    (hq : q.val < 64) (hL : q ∉ L) : s'.reg q = s.reg q := h.lo q hq hL
theorem stp_op {tb : ℕ} (htb : 64 ≤ tb) {L : List Reg} (o : Op NR) (ho : OpIn L o) {s : St NR}
    (hR : RegOK w s) (hH : HeadsOK x s) :
    Stp x w tb L s (o.sem x w s) ∧ (o.sem x w s).cat = s.cat :=
  ⟨stp_runOps htb [o] s (by simpa using ho) hR hH, (runOps_cat (x := x) (w := w) [o] s (by simpa using ho)).1⟩
theorem two_C {n C : ℕ} (hW : WideOK n C w) : 2 * C < 2 ^ w := by
  apply wide_pow hW (i := 2) _ (by norm_num)
  generalize 2 ^ gB n = B
  have : (B + C + gK n + 16) * 16 ≤ (B + C + gK n + 16) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  omega
theorem EB_le {n : ℕ} {s : St NR} (h : StdPre x w n s) : gEB n ≤ s.cat.length := by
  have := h.2.2.2.2.2.1; unfold gU at this; omega
theorem lg_lt_w {n C : ℕ} (hW : WideOK n C w) : gLg n < w := by
  have := wide_b hW; unfold gB at this; omega
def blkAddr (L : LibOps) (tb : ℕ) : Prog NR := .seq (L.mul Rsb Rr RBS (tbc tb)) (.op (.add Rsb P1Base))
section
variable {L : LibOps} (hL : LibOK L) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include hL htb htb2
theorem blkAddr_spec {n d b0 r : ℕ} {sB s : St NR} (hb : Base x w n tb d b0 sB s) (hr : s.reg Rr = r)
    (hrS : r < gS n) (hfit : b0 + p1Size n ≤ gEB n) :
    Terminates x w (blkAddr L tb) s
      (fun s' => s'.reg Rsb = bbase n b0 r ∧ s'.cat = s.cat ∧ Stp x w tb [Rsb] s s')
      (libC s.cat.length w + 1) := by
  have hstd := hb.std
  have hW := hstd.2.2.2.2.2.2
  have h2C := two_C hW
  have hEB := EB_le hstd
  have hBS := blk_fit (b0 := b0) hrS
  have hRBS : s.reg RBS = gBS n := hstd.2.2.1.2.2.2.2.2.1
  refine Terminates.seq (w_mul hL htb htb2 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1
    (by rw [hr, hRBS]; unfold bbase at hBS; omega)) (fun s1 h1 => Terminates.op ?_ le_rfl)
  obtain ⟨h1v, h1c, h1s⟩ := h1
  have hop := stp_op (L := [Rsb]) htb (.add Rsb P1Base) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h1s.rok h1s.hok
  refine ⟨?_, hop.2.trans h1c, (h1s.trans hop.1).mono (by simp)⟩
  have hP : s1.reg P1Base = b0 := by rw [h1s.get P1Base (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))]; exact hb.rb
  simp only [Op.sem, setReg_reg, if_pos rfl, h1v, hr, hRBS, hP]
  unfold bbase at *
  rw [Nat.mod_eq_of_lt (by omega)]; simp; ring
end
end CatalyticMatching.Impl.P1x
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem tb_ne {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR) (k : ℕ) (hk : k < 64) (q : Reg)
    (hq : q.val < 64) : rg (tb + k) ≠ q := by
  intro h; have := congrArg Fin.val h; rw [rg_tb_val htb2 hk] at this; omega
def compressP (L : LibOps) (tb : ℕ) : Prog NR :=
  .seq (opsP [.mov Re (rg (tb + 1)), .mov Rk (rg (tb + 3)), .mov Ru (rg (tb + 4))])
  (.seq (L.readBits Rt2 Rsb RB (tbc tb))
  (.seq (L.mul Rt Re RB (tbc tb))
  (.seq (.op (.add Rt Rsb))
  (.seq (L.writeBits Rt RB Rt2 (tbc tb))
  (.seq (L.writeBits Rsb RLg Re (tbc tb))
  (.seq (opsP [.mov Rt Rsb, .add Rt RLg])
  (.seq (L.writeBits Rt RLg Rk (tbc tb))
  (.seq (.op (.add Rt RLg))
  (.seq (L.writeBits Rt RLg Ru (tbc tb))
  (.op (.inc Rr)))))))))))
def compL : List Reg := [Re, Rk, Ru, Rt2, Rt, Rr]
section
variable {L : LibOps} (hL : LibOK L) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include hL htb htb2
theorem compress_spec {n d b0 bb e k u r : ℕ} {sB s : St NR} (hb : Base x w n tb d b0 sB s)
    (hsb : s.reg Rsb = bb) (he : s.reg (rg (tb + 1)) = e) (hk : s.reg (rg (tb + 3)) = k)
    (hu : s.reg (rg (tb + 4)) = u) (he2 : e < gS n) (hr : s.reg Rr = r) (hrS : r < gS n)
    (hfit : bb + gBS n ≤ s.cat.length) :
    Terminates x w (compressP L tb) s
      (fun s' => s'.cat = compC n s.cat bb e k u ∧ s'.reg Rr = r + 1 ∧ Stp x w tb compL s s')
      (3 + (libC s.cat.length w + (libC s.cat.length w + (1 + (libC s.cat.length w +
        (libC s.cat.length w + (2 + (libC s.cat.length w + (1 + (libC s.cat.length w + 1)))))))))) := by
  have hstd := hb.std
  have hW := hstd.2.2.2.2.2.2
  have h2C := two_C hW
  have hwb := wide_b hW
  have hlgw := lg_lt_w hW
  have hRB : s.reg RB = gB n := hstd.2.2.1.2.2.2.2.1
  have hRLg : s.reg RLg = gLg n := hstd.2.2.1.2.2.2.1
  have hsl := slot_le n e he2
  have hb3 := lg3_le_b n
  have hBSb : gB n ≤ gBS n := by omega
  set C := s.cat.length with hC
  have hbnd : bb + 2 * gLg n < 2 ^ w := by omega
  have hA3 : bb + 2 * gLg n + gLg n ≤ C := by omega
  have hrw : r + 1 < 2 ^ w := by
    have := S_lt n; have := lg_le_b n; have := wide_pb hW; omega
  have hne1 : rg (tb + 3) ≠ Re := tb_ne htb htb2 3 (by norm_num) _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have hne2 : rg (tb + 4) ≠ Re := tb_ne htb htb2 4 (by norm_num) _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have hne3 : rg (tb + 4) ≠ Rk := tb_ne htb htb2 4 (by norm_num) _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  refine Terminates.seq (stp_opsP (L := [Re, Rk, Ru]) htb _ s (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1
    (Q := fun s1 => s1.reg Re = e ∧ s1.reg Rk = k ∧ s1.reg Ru = u ∧ s1.cat = s.cat ∧
      Stp x w tb [Re, Rk, Ru] s s1) ?_) (fun s1 h1 => ?_)
  · intro hS hc
    refine ⟨?_, ?_, ?_, hc, hS⟩ <;>
      simp only [runOps, Op.sem, setReg_reg, hne1, hne2, hne3, if_false, if_true, he, hk, hu] <;>
      simp (config := { decide := true }) [Re, Rk, Ru, rg_inj]
  obtain ⟨h1e, h1k, h1u, h1c, h1s⟩ := h1
  have g1 : ∀ q, q.val < 64 → q ∉ [Re, Rk, Ru] → s1.reg q = s.reg q := fun q hq hL => h1s.get q hq hL
  have k1sb : s1.reg Rsb = bb := by rw [g1 Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hsb]
  have k1B : s1.reg RB = gB n := by rw [g1 RB (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hRB]
  have k1Lg : s1.reg RLg = gLg n := by rw [g1 RLg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hRLg]
  have k1r : s1.reg Rr = r := by rw [g1 Rr (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hr]
  have keep : ∀ {L : List Reg} {s' : St NR}, Stp x w tb L s1 s' → (∀ q ∈ L, q = Rt ∨ q = Rt2) →
      s'.reg Rsb = bb ∧ s'.reg RB = gB n ∧ s'.reg RLg = gLg n ∧ s'.reg Rr = r ∧ s'.reg Re = e ∧
        s'.reg Rk = k ∧ s'.reg Ru = u := by
    intro L s' h hL
    have hg : ∀ q : Reg, q.val < 64 → q ≠ Rt → q ≠ Rt2 → s'.reg q = s1.reg q := fun q hq a b =>
      h.get q hq (fun hm => by rcases hL q hm with rfl | rfl <;> simp_all)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1sb]
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1B]
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1Lg]
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1r]
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), h1e]
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), h1k]
    · rw [hg _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), h1u]
  refine Terminates.seq ((w_readBits hL htb htb2 (d := Rt2) (a := Rsb) (len := RB) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h1s.rok h1s.hok (by rw [k1B]; exact hwb)
    (by simp only [k1B, k1sb, h1c]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [h1c]))) (fun s2 h2 => ?_)
  obtain ⟨h2v, h2c, a2⟩ := h2
  rw [k1B, k1sb, h1c] at h2v
  obtain ⟨_, k2B, _, _, k2e, _, _⟩ := keep a2 (by simp)
  have heb : e * gB n ≤ C := by omega
  refine Terminates.seq ((w_mul hL htb htb2 (r := Rt) (a := Re) (b := RB) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    a2.rok a2.hok (by simp only [k2e, k2B]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [h2c, h1c]))) (fun s3 h3 => ?_)
  obtain ⟨h3v, h3c, h3s⟩ := h3
  rw [k2e, k2B] at h3v
  have a3 := a2.trans h3s
  have h3t2 : s3.reg Rt2 = bitsVal s.cat bb (gB n) := by rw [h3s.get Rt2 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), h2v]
  obtain ⟨k3sb, _, _, _, _, _, _⟩ := keep a3 (by simp)
  refine Terminates.seq (Terminates.op (Q := fun s4 => s4.reg Rt = bb + e * gB n ∧
    s4.reg Rt2 = bitsVal s.cat bb (gB n) ∧ s4.cat = s.cat ∧
    Stp x w tb ([Rt2] ++ [Rt] ++ [Rt]) s1 s4) ?_ le_rfl) (fun s4 h4 => ?_)
  · have hop := stp_op (L := [Rt]) htb (.add Rt Rsb) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h3s.rok h3s.hok
    refine ⟨?_, ?_, by rw [hop.2, h3c, h2c, h1c], a3.trans hop.1⟩
    · simp only [Op.sem, setReg_reg, if_true, h3v, k3sb]
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    · rw [hop.1.get Rt2 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), h3t2]
  obtain ⟨h4v, h4t2, h4c, a4⟩ := h4
  obtain ⟨_, k4B, _, _, _, _, _⟩ := keep a4 (by simp)
  refine Terminates.seq ((w_writeBits hL htb htb2 (a := Rt) (len := RB) (v := Rt2) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a4.rok a4.hok (by rw [k4B]; exact hwb)
    (by simp only [k4B, h4v, h4c]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [h4c]))) (fun s5 h5 => ?_)
  obtain ⟨h5c, h5s⟩ := h5
  rw [k4B, h4v, h4t2, h4c] at h5c
  have a5 := a4.trans h5s
  obtain ⟨k5sb, _, k5Lg, _, k5e, _, _⟩ := keep a5 (by simp)
  have hl5 : s5.cat.length = C := by rw [h5c, bitsSet_length]
  refine Terminates.seq ((w_writeBits hL htb htb2 (a := Rsb) (len := RLg) (v := Re) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a5.rok a5.hok (by rw [k5Lg]; exact hlgw)
    (by simp only [k5Lg, k5sb, hl5]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [hl5]))) (fun s6 h6 => ?_)
  obtain ⟨h6c, h6s⟩ := h6
  rw [k5Lg, k5sb, k5e, h5c] at h6c
  have a6 := a5.trans h6s
  obtain ⟨k6sb, _, k6Lg, _, _, _, _⟩ := keep a6 (by simp)
  have hl6 : s6.cat.length = C := by rw [h6c, bitsSet_length, bitsSet_length]
  refine Terminates.seq (stp_opsP (L := [Rt]) htb [.mov Rt Rsb, .add Rt RLg] s6 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a6.rok a6.hok
    (Q := fun s7 => s7.reg Rt = bb + gLg n ∧ s7.cat = s6.cat ∧ Stp x w tb [Rt] s6 s7) ?_) (fun s7 h7 => ?_)
  · intro hS hc
    refine ⟨?_, hc, hS⟩
    simp only [runOps, Op.sem, setReg_reg, if_true]
    simp (config := { decide := true }) only [Rt, RLg, Rsb, rg_inj, Nat.reduceMod, if_false] at k6sb k6Lg ⊢
    rw [k6sb, k6Lg, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h7v, h7c, h7s⟩ := h7
  have a7 := a6.trans h7s
  obtain ⟨_, _, k7Lg, _, _, k7k, _⟩ := keep a7 (by simp)
  have hl7 : s7.cat.length = C := by rw [h7c, hl6]
  refine Terminates.seq ((w_writeBits hL htb htb2 (a := Rt) (len := RLg) (v := Rk) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a7.rok a7.hok (by rw [k7Lg]; exact hlgw)
    (by simp only [k7Lg, h7v, hl7]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [hl7]))) (fun s8 h8 => ?_)
  obtain ⟨h8c, h8s⟩ := h8
  rw [k7Lg, h7v, k7k, h7c, h6c] at h8c
  have a8 := a7.trans h8s
  have h8t : s8.reg Rt = bb + gLg n := by rw [h8s.get Rt (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), h7v]
  obtain ⟨_, _, k8Lg, _, _, _, _⟩ := keep a8 (by simp)
  have hl8 : s8.cat.length = C := by rw [h8c, bitsSet_length, bitsSet_length, bitsSet_length]
  refine Terminates.seq (Terminates.op (Q := fun s9 => s9.reg Rt = bb + 2 * gLg n ∧ s9.cat = s8.cat ∧
    Stp x w tb ([Rt2] ++ [Rt] ++ [Rt] ++ [] ++ [] ++ [Rt] ++ [] ++ [Rt]) s1 s9) ?_ le_rfl) (fun s9 h9 => ?_)
  · have hop := stp_op (L := [Rt]) htb (.add Rt RLg) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a8.rok a8.hok
    refine ⟨?_, hop.2, a8.trans hop.1⟩
    simp only [Op.sem, setReg_reg, if_true, h8t, k8Lg]
    rw [show bb + gLg n + gLg n = bb + 2 * gLg n by ring, Nat.mod_eq_of_lt hbnd]
  obtain ⟨h9v, h9c, a9⟩ := h9
  obtain ⟨_, _, k9Lg, _, _, _, k9u⟩ := keep a9 (by simp)
  have hl9 : s9.cat.length = C := by rw [h9c, hl8]
  refine Terminates.seq ((w_writeBits hL htb htb2 (a := Rt) (len := RLg) (v := Ru) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a9.rok a9.hok (by rw [k9Lg]; exact hlgw)
    (by simp only [k9Lg, h9v, hl9]; exact hA3)).mono
    (fun _ h => h) (le_of_eq (by rw [hl9]))) (fun s10 h10 => ?_)
  obtain ⟨h10c, h10s⟩ := h10
  rw [k9Lg, h9v, k9u, h9c, h8c] at h10c
  have a10 := a9.trans h10s
  obtain ⟨_, _, _, k10r, _, _, _⟩ := keep a10 (by simp)
  refine Terminates.op ?_ le_rfl
  have hop := stp_op (L := [Rr]) htb (.inc Rr) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) a10.rok a10.hok
  refine ⟨?_, ?_, ((h1s.trans a10).trans hop.1).mono (by simp [compL])⟩
  · rw [hop.2, h10c]; rfl
  · simp only [Op.sem, setReg_reg, if_true, k10r, Nat.mod_eq_of_lt hrw]
end
end CatalyticMatching.Impl.P1x
end


