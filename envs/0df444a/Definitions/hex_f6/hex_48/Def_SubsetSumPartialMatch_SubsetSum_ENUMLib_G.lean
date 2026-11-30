-- Prove2me | Definitions.hex_f6.hex_48.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_G
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:57:52.00182+00:00
-- url     : https://prove2.me/theorems/f648afa5-1726-442d-a095-24446ee3b7a2
-- title:
--   ENUM library G: the bucket insertion pass
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source. It specifies a RAM pass that inserts every element $k$ of the first half list into the bucket of its hash residue: it records the residue $X_1[k]$, the bucket sizes $C[b]=|\{i<k: B(i)=b\}|$ and the bucket lists $G[bN_1+j]$ in increasing order, with cost linear in the length of the list.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_0c.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FH
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def insOps : List Op := [.mul 20 68 21, .add 20 20 22, .mod 20 20 23, .wr 24 90 20,
  .div 25 20 26, .mul 27 69 28, .add 25 25 27, .rd 29 30 25, .mul 31 25 32, .add 31 31 29,
  .wr 33 31 90, .add 29 29 11, .wr 30 25 29]

def insS : Stm := Stm.forS 90 16 11 (.seq hdS (.ops insOps))

def insScr : List ℕ := [16, 20, 25, 27, 29, 31, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73,
  74, 75, 77, 78, 88, 90]

theorem slot_inj {b j b2 j2 N : ℕ} (h1 : j < N) (h2 : j2 < N) (h : b * N + j = b2 * N + j2) :
    b = b2 ∧ j = j2 := by
  have hN : 0 < N := by omega
  have e1 : (b * N + j) / N = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h1, zero_add]
  have e2 : (b2 * N + j2) / N = b2 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h2, zero_add]
  have hb : b = b2 := by rw [← e1, ← e2, h]
  subst hb; exact ⟨rfl, by omega⟩

def blist (Bf : ℕ → ℕ) (k b : ℕ) : List ℕ := (List.range k).filter fun i => Bf i = b

theorem blist_succ (Bf : ℕ → ℕ) (k b : ℕ) :
    blist Bf (k + 1) b = blist Bf k b ++ (if Bf k = b then [k] else []) := by
  unfold blist
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : Bf k = b <;> simp [h]

theorem blist_length_le (Bf : ℕ → ℕ) (k b : ℕ) : (blist Bf k b).length ≤ k :=
  (List.length_filter_le _ _).trans (by simp)

section INS
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem insOps_run (x : St) (X1F CF GF : ℕ) (h24 : x 1 24 = X1F) (h30 : x 1 30 = CF)
    (h33 : x 1 33 = GF) (hX1 : X1F ≠ 1) (hC1 : CF ≠ 1) (hG1 : GF ≠ 1) (hXC : X1F ≠ CF)
    (hGC : GF ≠ CF) (k : ℕ) (h90 : x 1 90 = k) (Xv : ℕ)
    (hX : (x 1 68 * x 1 21 + x 1 22) % x 1 23 = Xv) (Bv : ℕ)
    (hB : (Xv : ℤ) / x 1 26 + x 1 69 * x 1 28 = Bv) (cv : ℕ) (hc : x CF Bv = cv) :
    (∀ r, r ∉ [20, 25, 27, 29, 31] → (runOps low insOps x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low insOps x) t i =
      if t = CF ∧ i = Bv then (cv : ℤ) + x 1 11
      else if t = GF ∧ i = (((Bv : ℤ) * x 1 32 + cv).toNat) then (k : ℤ)
      else if t = X1F ∧ i = k then (Xv : ℤ) else x t i) ∧
    (runOps low insOps x) 1 20 = Xv ∧ (runOps low insOps x) 1 25 = Bv ∧
    (runOps low insOps x) 1 29 = cv + x 1 11 ∧
    (runOps low insOps x) 1 31 = (Bv : ℤ) * x 1 32 + cv := by
  have a1 : (1 : ℕ) ≠ X1F := Ne.symm hX1
  have a2 : (1 : ℕ) ≠ CF := Ne.symm hC1
  have a3 : (1 : ℕ) ≠ GF := Ne.symm hG1
  have hc' : x CF Bv = cv := hc
  simp only [insOps, runOps, Op.sem]
  refine ⟨fun r hr => ?_, fun t i ht => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, h24, h30, h33, a1, a2, a3]
  · have b1 := Ne.symm hXC
    have b2 := Ne.symm hGC
    simp only [vupd_apply, h24, h30, h33, h90, ht, a1, a2, a3, hX1, hC1, hG1, hXC, hGC, b1, b2,
      Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, false_and, and_false, Int.toNat_natCast,
      hX, hB, hc']
    try (split_ifs <;> first | rfl | (exfalso; omega) | simp_all | omega)
  all_goals
    have b1 := Ne.symm hXC
    simp [vupd_apply, h24, h30, h33, a1, a2, a3, hX1, hC1, hG1, hX, hB, hc', b1, hXC]

def hkey (Zf : ℕ → ℤ) (t0 tl b0 bl tc bc : ℕ) : ℤ :=
  (∑ j ∈ Finset.range tl, val (dig 3 tc j) * Zf (t0 + j)) +
    ∑ j ∈ Finset.range bl, val (dig 2 bc j) * Zf (b0 + j)

theorem insOps_ok (x : St) (X1F CF GF : ℕ) (h24 : x 1 24 = X1F) (h30 : x 1 30 = CF)
    (h33 : x 1 33 = GF) (hX1 : X1F ≠ 1) (hC1 : CF ≠ 1) (hG1 : GF ≠ 1) (hXC : X1F ≠ CF)
    (hX1K : X1F < K) (hCK : CF < K) (hGK : GF < K) (k : ℕ) (h90 : x 1 90 = k) (Xv : ℕ)
    (hX : (x 1 68 * x 1 21 + x 1 22) % x 1 23 = Xv) (Bv : ℕ)
    (hB : (Xv : ℤ) / x 1 26 + x 1 69 * x 1 28 = Bv) (cv : ℕ) (hc : x CF Bv = cv) (V : ℕ)
    (hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb) (h11 : x 1 11 = 1)
    (v1 : |x 1 68| ≤ V) (v2 : |x 1 21| ≤ V) (v3 : |x 1 68 * x 1 21| ≤ V) (v4 : |x 1 22| ≤ V)
    (v5 : |x 1 68 * x 1 21 + x 1 22| ≤ V) (v6 : |x 1 23| ≤ V) (v7 : X1F ≤ V) (v8 : k ≤ V)
    (v9 : Xv ≤ V) (v10 : |x 1 26| ≤ V) (v11 : |x 1 69| ≤ V) (v12 : |x 1 28| ≤ V)
    (v13 : |(Xv : ℤ) / x 1 26| ≤ V) (v14 : |x 1 69 * x 1 28| ≤ V) (v15 : CF ≤ V) (v16 : Bv ≤ V)
    (v17 : cv + 1 ≤ V) (v18 : |x 1 32| ≤ V) (v19 : |(Bv : ℤ) * x 1 32| ≤ V)
    (v20 : 0 ≤ (Bv : ℤ) * x 1 32 + cv) (v21 : |(Bv : ℤ) * x 1 32 + cv| ≤ V) (v22 : GF ≤ V) :
    okOps K Wb low insOps x := by
  have a1 : (1 : ℕ) ≠ X1F := Ne.symm hX1
  have a2 : (1 : ℕ) ≠ CF := Ne.symm hC1
  have b1 := Ne.symm hXC
  simp only [insOps, okOps, Op.ok, Op.sem, vupd_apply]
  have a3 : (1 : ℕ) ≠ GF := Ne.symm hG1
  simp only [h24, h30, h33, h90, h11, b1, a1, a3, hX1, hC1, hG1, hXC, Nat.reduceEqDiff, ↓reduceIte,
    and_true, false_and, true_and, and_false, Int.toNat_natCast, hX, hB, hc]
  try simp only [↓reduceIte, Int.toNat_natCast, hX, hB, hc]
  repeat' apply And.intro
  all_goals first
    | (apply hb; assumption)
    | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
    | (apply hb; rw [abs_le]; constructor <;>
        linarith [(abs_le.mp v21).1, (abs_le.mp v21).2, (abs_le.mp v19).1, (abs_le.mp v19).2])
    | omega

set_option maxHeartbeats 8000000 in
theorem Sem_ins (n t0 tl b0 bl N1 TC OF ZT V Zmax X1F CF GF p q gP : ℕ) (Zf : ℕ → ℤ)
    (tcf Xf Bf : ℕ → ℕ) (sα c0 : ℤ) (σ : St)
    (hdis : t0 + tl ≤ b0 ∨ b0 + bl ≤ t0) (hn1 : t0 + tl ≤ n) (hn2 : b0 + bl ≤ n)
    (hOF : 2 ≤ OF) (hOFK : OF < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K) (hTC : 2 ≤ TC) (hTCK : TC < K)
    (hX1 : 2 ≤ X1F) (hX1K : X1F < K) (hCF : 2 ≤ CF) (hCFK : CF < K) (hGF : 2 ≤ GF) (hGFK : GF < K)
    (dOZ : OF ≠ ZT) (dOT : OF ≠ TC) (dOX : OF ≠ X1F) (dOC : OF ≠ CF) (dOG : OF ≠ GF)
    (dZX : ZT ≠ X1F) (dZC : ZT ≠ CF) (dZG : ZT ≠ GF) (dTX : TC ≠ X1F) (dTC : TC ≠ CF)
    (dTG : TC ≠ GF) (dXC : X1F ≠ CF) (dXG : X1F ≠ GF) (dGC : GF ≠ CF)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (hTCf : ∀ k < N1, σ TC (k / 2 ^ bl) = tcf k ∧ tcf k < 3 ^ tl) (hC0 : ∀ b, σ CF b = 0)
    (hXf : ∀ k < N1, (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα + c0) % (p : ℤ) = Xf k)
    (hBf : ∀ k < N1, (Xf k : ℤ) / (q : ℤ) + (tnz tl (tcf k) : ℤ) * gP = Bf k)
    (hKV : ∀ k < N1, |hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl)| + |sα| +
      |hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα| + |c0| + p + q +
      tnz tl (tcf k) * gP + tnz tl (tcf k) + gP + Bf k * N1 + N1 + Xf k ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ tl + 2 ^ bl + N1 + n + OF + ZT + TC + Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF +
      GF + gP + bl + tl + b0 + t0 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h67 : σ 1 67 = OF) (h76 : σ 1 76 = ZT) (h91 : σ 1 91 = ((2 ^ bl : ℕ) : ℤ))
    (h92 : σ 1 92 = TC) (h93 : σ 1 93 = t0) (h94 : σ 1 94 = tl) (h95 : σ 1 95 = b0)
    (h96 : σ 1 96 = bl) (h97 : σ 1 97 = 0) (h21 : σ 1 21 = sα) (h22 : σ 1 22 = c0)
    (h23 : σ 1 23 = p) (h24 : σ 1 24 = X1F) (h26 : σ 1 26 = q) (h28 : σ 1 28 = gP)
    (h30 : σ 1 30 = CF) (h32 : σ 1 32 = N1) (h33 : σ 1 33 = GF) (h90 : σ 1 90 = 0)
    (h16 : σ 1 16 = ((N1 : ℕ) : ℤ)) :
    Sem K Wb low insS σ (fun y =>
      (∀ i, y X1F i = if i < N1 then (Xf i : ℤ) else σ X1F i) ∧
      (∀ b, y CF b = (blist Bf N1 b).length) ∧
      (∀ b j, j < (blist Bf N1 b).length → y GF (b * N1 + j) = (blist Bf N1 b).getD j 0) ∧
      (∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ OF → y t i = σ t i) ∧
      (∀ r, r ∉ insScr → y 1 r = σ 1 r))
      ((N1 + 1) * ((12 * U K Wb + (((tl : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((bl : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb))) + 13 * U K Wb) +
        3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hVa : N1 + n + OF + ZT + TC + Zmax + 4 + X1F + CF + GF + gP + bl + tl + b0 + t0 ≤ V := by
    have := Nat.zero_le (3 ^ tl); have := Nat.zero_le (2 ^ bl); have := Nat.zero_le (2 * (n * Zmax))
    linarith
  have hW2 : 2 ≤ Wb := two_le_Wb hVW (by omega)
  have nX1 : X1F ≠ 1 := by omega
  have nC1 : CF ≠ 1 := by omega
  have nG1 : GF ≠ 1 := by omega
  have nZ1 : ZT ≠ 1 := by omega
  have nT1 : TC ≠ 1 := by omega
  have hN1V : N1 ≤ V := by omega
  have hX1V : X1F ≤ V := by omega
  have hCFV : CF ≤ V := by omega
  have hGFV : GF ≤ V := by omega
  let J : ℕ → St → Prop := fun k y =>
    (∀ i, y X1F i = if i < k then (Xf i : ℤ) else σ X1F i) ∧
    (∀ b, y CF b = (blist Bf k b).length) ∧
    (∀ b j, j < (blist Bf k b).length → y GF (b * N1 + j) = (blist Bf k b).getD j 0) ∧
    (∀ t i, t ≠ 1 → t ≠ X1F → t ≠ CF → t ≠ GF → t ≠ OF → y t i = σ t i) ∧
    (∀ r, r ∉ insScr → y 1 r = σ 1 r)
  refine Sem.cost_mono (Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ N1 0 le_rfl J _ (by positivity) σ _ ?hJ ?h0 h16 h90 h11
    (wlV hVW (by rw [zero_add, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : N1 ≤ V)))
    (wlV hVW (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : N1 ≤ V)))
    (wlV hVW (by norm_num; omega)) ?hbody ?hexit) le_rfl
  case hJ =>
    rintro k x v w ⟨j1, j2, j3, j4, j5⟩
    have e1 : ∀ t i, t ≠ 1 → vupd (vupd x 1 90 v) 1 16 w t i = x t i := fun t i ht => by
      rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]
    refine ⟨fun i => by rw [e1 _ _ (by omega)]; exact j1 i, fun b => by rw [e1 _ _ (by omega)]; exact j2 b,
      fun b j hj => by rw [e1 _ _ (by omega)]; exact j3 b j hj,
      fun t i ht a b c d => by rw [e1 _ _ ht]; exact j4 t i ht a b c d, fun r hr => ?_⟩
    have a1 : r ≠ 16 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 90 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j5 r hr
  case h0 =>
    refine ⟨fun i => by simp, fun b => by rw [hC0]; simp [blist], fun b j hj => by simp [blist] at hj,
      fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  case hexit =>
    rintro x hx _ _ _
    exact hx
  case hbody =>
    rintro k x hk ⟨j1, j2, j3, j4, j5⟩ hri hrc hone
    have rr : ∀ r, r ∉ insScr → x 1 r = σ 1 r := j5
    have r11 : x 1 11 = 1 := by rw [rr 11 (by decide), h11]
    have r12 : x 1 12 = 2 := by rw [rr 12 (by decide), h12]
    have r13 : x 1 13 = 3 := by rw [rr 13 (by decide), h13]
    have r44 : x 1 44 = 0 := by rw [rr 44 (by decide), h44]
    have r67 : x 1 67 = OF := by rw [rr 67 (by decide), h67]
    have r76 : x 1 76 = ZT := by rw [rr 76 (by decide), h76]
    have r91 : x 1 91 = ((2 ^ bl : ℕ) : ℤ) := by rw [rr 91 (by decide), h91]
    have r92 : x 1 92 = TC := by rw [rr 92 (by decide), h92]
    have r93 : x 1 93 = t0 := by rw [rr 93 (by decide), h93]
    have r94 : x 1 94 = tl := by rw [rr 94 (by decide), h94]
    have r95 : x 1 95 = b0 := by rw [rr 95 (by decide), h95]
    have r96 : x 1 96 = bl := by rw [rr 96 (by decide), h96]
    have r97 : x 1 97 = ((0 : ℕ) : ℤ) := by rw [rr 97 (by decide), h97]; simp
    have r90 : x 1 90 = k := by rw [hri]; simp
    have xZT : ∀ j, x ZT j = Zf j := fun j => by rw [j4 ZT j nZ1 dZX dZC dZG (Ne.symm dOZ), hZf]
    have xTC : ∀ j, x TC j = σ TC j := fun j => j4 TC j nT1 dTX dTC dTG (Ne.symm dOT)
    have hVk : 3 ^ tl + 2 ^ bl + k + n + 0 + OF + ZT + TC + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V := by
      have hkN1 := hk.le; linarith only [hV, hkN1]
    have hd := Sem_hd (K := K) (Wb := Wb) (low := low) n t0 tl b0 bl k (tcf k) (k % 2 ^ bl) TC OF ZT 0
      V Zmax Zf x hdis hn1 hn2 hOF hOFK hZT hZTK hTC hTCK dOZ xZT hZ
      (by rw [xTC]; exact (hTCf k hk).1) (hTCf k hk).2 rfl hVW hVk r11 r12 r13 r44 r67 r76 r90 r91
      r92 r93 r94 r95 r96 r97
    refine Sem.seq' hd fun σ₂ hσ₂ => ?_
    obtain ⟨e68, e69, efr, eoth, ereg⟩ := hσ₂
    have sr : ∀ r, r ∉ hdScr → σ₂ 1 r = x 1 r := ereg
    have s21 : σ₂ 1 21 = sα := by rw [sr 21 (by decide), rr 21 (by decide), h21]
    have s22 : σ₂ 1 22 = c0 := by rw [sr 22 (by decide), rr 22 (by decide), h22]
    have s23 : σ₂ 1 23 = p := by rw [sr 23 (by decide), rr 23 (by decide), h23]
    have s24 : σ₂ 1 24 = X1F := by rw [sr 24 (by decide), rr 24 (by decide), h24]
    have s26 : σ₂ 1 26 = q := by rw [sr 26 (by decide), rr 26 (by decide), h26]
    have s28 : σ₂ 1 28 = gP := by rw [sr 28 (by decide), rr 28 (by decide), h28]
    have s30 : σ₂ 1 30 = CF := by rw [sr 30 (by decide), rr 30 (by decide), h30]
    have s32 : σ₂ 1 32 = N1 := by rw [sr 32 (by decide), rr 32 (by decide), h32]
    have s33 : σ₂ 1 33 = GF := by rw [sr 33 (by decide), rr 33 (by decide), h33]
    have s90 : σ₂ 1 90 = k := by rw [sr 90 (by decide), r90]
    have s11 : σ₂ 1 11 = 1 := by rw [sr 11 (by decide), r11]
    have s16 : σ₂ 1 16 = x 1 16 := sr 16 (by decide)
    have e68' : σ₂ 1 68 = hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) := e68
    set cv := (blist Bf k (Bf k)).length with hcv
    have hcvk : cv ≤ k := blist_length_le _ _ _
    have sC : σ₂ CF (Bf k) = cv := by rw [eoth CF _ nC1 (Ne.symm dOC), j2]
    have sCb : ∀ b, σ₂ CF b = (blist Bf k b).length := fun b => by
      rw [eoth CF _ nC1 (Ne.symm dOC), j2]
    have hXk : (σ₂ 1 68 * σ₂ 1 21 + σ₂ 1 22) % σ₂ 1 23 = Xf k := by
      rw [e68', s21, s22, s23]; exact hXf k hk
    have hBk : (Xf k : ℤ) / σ₂ 1 26 + σ₂ 1 69 * σ₂ 1 28 = Bf k := by
      rw [s26, e69, s28]; exact hBf k hk
    obtain ⟨ireg, ifr, i20, i25, i29, i31⟩ := insOps_run (low := low) σ₂ X1F CF GF s24 s30 s33
      nX1 nC1 nG1 dXC dGC k s90 (Xf k) hXk (Bf k) hBk cv sC
    have hK := hKV k hk
    have ha := abs_nonneg (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα)
    have hc0 := abs_nonneg c0
    have hab := abs_le.mp (le_refl |hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα|)
    have hac := abs_le.mp (le_refl |c0|)
    have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
    have hkN : k < N1 := hk
    have hcvN : cv < N1 := by omega
    have hBV : Bf k ≤ Bf k * N1 := Nat.le_mul_of_pos_right _ (by omega)
    have hXq : (Xf k : ℤ) / q ≤ Xf k := Int.ediv_le_self _ (Int.natCast_nonneg _)
    have hXq0 : 0 ≤ (Xf k : ℤ) / q := Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hab1 := abs_nonneg (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl))
    have hab2 := abs_nonneg sα
    have hab4 := abs_add_le (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα) c0
    have np : (0 : ℤ) ≤ p := Int.natCast_nonneg _
    have nq : (0 : ℤ) ≤ q := Int.natCast_nonneg _
    have ntz : (0 : ℤ) ≤ tnz tl (tcf k) := Int.natCast_nonneg _
    have ngP : (0 : ℤ) ≤ gP := Int.natCast_nonneg _
    have ntg : (0 : ℤ) ≤ (tnz tl (tcf k) : ℤ) * gP := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have nB : (0 : ℤ) ≤ (Bf k : ℤ) * N1 := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have nN : (0 : ℤ) ≤ N1 := Int.natCast_nonneg _
    have nX : (0 : ℤ) ≤ Xf k := Int.natCast_nonneg _
    have hab3 := abs_nonneg (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα)
    have hab5 := abs_nonneg c0
    push_cast at hK
    have hcvz : (cv : ℤ) ≤ N1 := by exact_mod_cast hcvN.le
    have hcast : (Bf k : ℤ) * N1 + cv ≤ V := by linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab]
    have hcast2 : (Bf k : ℤ) * N1 ≤ V := by linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab]
    have hcastN : Bf k * N1 + N1 ≤ V := by
      have : ((Bf k * N1 + N1 : ℕ) : ℤ) ≤ V := by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab]
      exact_mod_cast this
    refine ⟨by simp [Op.regs, insOps], insOps_ok σ₂ X1F CF GF s24 s30 s33 nX1 nC1
      nG1 dXC hX1K hCFK hGFK k s90 (Xf k) hXk (Bf k) hBk cv sC V hb s11
      (by rw [e68']; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) (by rw [s21]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) (by rw [e68', s21]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [s22]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) (by rw [e68', s21, s22]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [s23, abs_of_nonneg np]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) hX1V (le_trans hk.le hN1V)
      (by push_cast at hK; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) (by rw [s26, abs_of_nonneg (by positivity)]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [e69, abs_of_nonneg ntz]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [s28, abs_of_nonneg ngP]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [s26, abs_of_nonneg hXq0]; push_cast at hK; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [e69, s28, abs_of_nonneg ntg]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) hCFV (le_trans hBV (le_trans (Nat.le_add_right _ _) hcastN))
      (le_trans hcvN hN1V)
      (by rw [s32, abs_of_nonneg nN]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2])
      (by rw [s32, abs_of_nonneg nB]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) (by rw [s32]; exact add_nonneg nB (Int.natCast_nonneg _))
      (by rw [s32, abs_of_nonneg (add_nonneg nB (Int.natCast_nonneg _))]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, np, nq, ntz, ngP, ntg, nB, nN, nX, hXq, hXq0, hcvz, hac, hab, hcast, hcast2]) hGFV, ?_, by norm_num [insOps]⟩

    have xr : ∀ r, r ∉ [20, 25, 27, 29, 31] → runOps low insOps σ₂ 1 r = σ₂ 1 r := ireg
    refine ⟨⟨fun i => ?_, fun b => ?_, fun b j hj => ?_, fun t i ht a1 a2 a3 a4 => ?_,
      fun r hr => ?_⟩, ?_, ?_, ?_⟩
    · rw [ifr X1F i nX1, if_neg (fun h => dXC h.1), if_neg (fun h => dXG h.1),
        eoth X1F i nX1 (Ne.symm dOX), j1]
      by_cases h : i = k
      · subst h; simp
      · rw [if_neg (fun h' => h h'.2)]; split_ifs <;> first | rfl | omega
    · rw [ifr CF b nC1, blist_succ, List.length_append]
      by_cases h : b = Bf k
      · subst h; rw [if_pos ⟨rfl, rfl⟩, s11]; simp [hcv]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => dGC h'.1.symm), if_neg (fun h' => dXC h'.1.symm),
          sCb b, if_neg (Ne.symm h)]
        simp
    · rw [ifr GF _ nG1, if_neg (fun h' => dGC h'.1)]
      rw [blist_succ, List.length_append] at hj
      have hidx : (((Bf k : ℤ) * σ₂ 1 32 + cv).toNat) = Bf k * N1 + cv := by
        rw [s32]; push_cast; omega
      rw [hidx]
      have hlenk : (blist Bf k b).length ≤ k := blist_length_le _ _ _
      by_cases hnew : b = Bf k ∧ j = cv
      · obtain ⟨rfl, rfl⟩ := hnew
        rw [if_pos ⟨rfl, rfl⟩, blist_succ, if_pos rfl, hcv]; simp
      · have hjold : j < (blist Bf k b).length := by
          by_cases h : Bf k = b
          · subst h; rw [if_pos rfl] at hj; simp at hj
            rcases Nat.lt_or_ge j cv with h1 | h1
            · exact h1
            · exact absurd ⟨rfl, by omega⟩ hnew
          · rw [if_neg h] at hj; simpa using hj
        have hjN : j < N1 := by omega
        rw [if_neg (fun h' => hnew (slot_inj hjN hcvN h'.2)), if_neg (fun h' => dXG h'.1.symm),
          eoth GF _ nG1 (Ne.symm dOG), j3 b j hjold, blist_succ, List.getD_append _ _ _ _ hjold]
    · rw [ifr t i ht, if_neg (fun h => a2 h.1), if_neg (fun h => a3 h.1), if_neg (fun h => a1 h.1),
        eoth t i ht a4, j4 t i ht a1 a2 a3 a4]
    · have h1 : r ∉ [20, 25, 27, 29, 31] := fun h => hr ((by decide : ([20, 25, 27, 29, 31] : List ℕ) ⊆ insScr) h)
      have h2 : r ∉ hdScr := fun h => hr ((by decide : (hdScr : List ℕ) ⊆ insScr) h)
      rw [xr r h1, sr r h2, j5 r hr]
    · rw [xr 90 (by decide), sr 90 (by decide)]
    · rw [xr 16 (by decide), s16]
    · rw [xr 11 (by decide), s11]

end INS

end VM
end SubsetSumPartialMatch.SubsetSum


