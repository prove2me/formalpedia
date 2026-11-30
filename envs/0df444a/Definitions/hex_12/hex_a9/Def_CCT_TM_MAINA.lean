-- Prove2me | Definitions.hex_12.hex_a9.Def_CCT_TM_MAINA
-- name    : CCT_TM_MAINA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:53.25736+00:00
-- url     : https://prove2.me/theorems/12a983f2-c969-4222-9b88-b59741c0730c
-- title:
--   Terminal machine: initialisation and the round loop
-- statement:
--   Verification of the initialisation phase of the Section 2 terminal machine (reading the header, copying arcs and masses, building the out-adjacency by tail, singleton partition) and of the round loop. The loop invariant keeps a ghost history $p_0,\dots,p_i$ of representative maps with the merge relation, the count inequality $\#\mathrm{reps}(p_{j+1})+N_j\le\#\mathrm{reps}(p_j)$, the join parents and the continuation test $\lfloor n/d\rfloor<N_j$; a potential argument shows that at most $d$ rounds run.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def vRC : Fin NV := 55

def tmHeader : HS :=
  seqs [ .setc vONE 1,
         .setc 0 0, .eget vN 0, .setc 0 1, .eget vM 0, .setc 0 2, .eget vR 0,
         .setc 0 3, .eget vD 0, .setc 0 4, .eget vT 0, .setc 0 5, .eget vLN 0,
         .setc 0 6, .eget vLD 0,
         .add vNP1 vN vONE,
         .setc 1 4, .mul vTH 1 vD, .mul vTH vTH vLD,
         .setc 1 3, .mul vL 1 vM, .setc 1 7, .add vL vL 1, .add vL vL vN ]

def tmCopyArcs : HS :=
  hfor 2 3 vM vONE (seqs [ .setc 4 3, .mul 5 4 2, .setc 4 7, .add 5 5 4,
    .eget 6 5, .aset aT 2 6, .add 5 5 vONE, .eget 6 5, .aset aH 2 6,
    .add 5 5 vONE, .eget 6 5, .aset aC 2 6 ])

def tmCopyMass : HS :=
  hfor 2 3 vN vONE (seqs [ .setc 4 3, .mul 5 4 vM, .setc 4 7, .add 5 5 4, .add 5 5 2,
    .eget 6 5, .aset aB 2 6 ])

def tmInitParts : HS :=
  hfor 2 3 vN vONE (seqs [ .aset aPart 2 2, .aset aCard 2 vONE, .setc 6 0, .aset aGP 2 6 ])

section
variable {K : ℕ}

theorem tm_abs_le {z : ℤ} {K : ℕ} (h0 : 0 ≤ z) (h1 : z ≤ K) : |z| ≤ (K : ℤ) := by
  rw [abs_le]; constructor <;> omega

structure HdrIn (A : ISt) (n m r d t LN LD : ℕ) : Prop where
  e0 : A.e 0 = n
  e1 : A.e 1 = m
  e2 : A.e 2 = r
  e3 : A.e 3 = d
  e4 : A.e 4 = t
  e5 : A.e 5 = LN
  e6 : A.e 6 = LD

structure HdrOut (B : ISt) (n m r d t LN LD : ℕ) : Prop where
  vone : B.v vONE = 1
  vn : B.v vN = n
  vm : B.v vM = m
  vr : B.v vR = r
  vd : B.v vD = d
  vt : B.v vT = t
  vln : B.v vLN = LN
  vld : B.v vLD = LD
  vnp1 : B.v vNP1 = n + 1
  vth : B.v vTH = 4 * d * LD
  vl : B.v vL = 7 + 3 * m + n

set_option maxHeartbeats 4000000 in
theorem tm_header_runs (A : ISt) (n m r d t LN LD : ℕ) (h : HdrIn A n m r d t LN LD)
    (hK : n + m + r + 4 * d + t + LN + LD + 4 * d * LD + 3 * m + n + 16 ≤ K) :
    IRuns K tmHeader A 200
      (fun B => HdrOut B n m r d t LN LD ∧ B.a = A.a ∧ B.e = A.e ∧
        ∀ x : Fin NV, x ∉ [vONE, 0, vN, vM, vR, vD, vT, vLN, vLD, vNP1, 1, vTH, vL] → B.v x = A.v x) := by
  refine IRuns.mono (wp_ok tmHeader _ A ?_) (by decide) (fun B hB => hB)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := h
  simp only [tmHeader, seqs, wp, ISt.setv_v, ISt.setv_a, ISt.setv_e, vONE, vN, vM, vR, vD, vT, vLN,
    vLD, vNP1, vTH, vL, e0, e1, e2, e3, e4, e5, e6]
  simp (config := {decide := true}) only [Fin.isValue, if_true, if_false, e0, e1, e2, e3, e4, e5, e6,
    Int.reduceToNat, true_and]
  have hK' : ((n:ℤ)+m+r+4*d+t+LN+LD+4*d*LD+3*m+n+16 : ℤ) ≤ (K:ℤ) := by exact_mod_cast hK
  have hd0 : (0:ℤ) ≤ d := by positivity
  have hm0 : (0:ℤ) ≤ m := by positivity
  have hn0 : (0:ℤ) ≤ n := by positivity
  have hL0 : (0:ℤ) ≤ LD := by positivity
  have hdl : (0:ℤ) ≤ d * LD := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try (rw [abs_of_nonneg (by positivity)]; nlinarith)
  all_goals try (simp (config := {decide := true}) only [ISt.setv_v, if_true, if_false]; try ring_nf; done)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hx
  simp only [ISt.setv_v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, if_false]

def CopyArcsInv (A : ISt) (k : ℕ) (B : ISt) : Prop :=
  B.e = A.e ∧ (∀ x : Fin NV, x ∉ [2, 3, 4, 5, 6] → B.v x = A.v x) ∧
  (∀ t, t ∉ [aT, aH, aC] → B.a t = A.a t) ∧
  ∀ j < k, B.a aT j = A.e (7 + 3 * j) ∧ B.a aH j = A.e (8 + 3 * j) ∧ B.a aC j = A.e (9 + 3 * j)

set_option maxHeartbeats 4000000 in
theorem tm_copy_arcs_runs (A : ISt) (m : ℕ) (hm : A.v vM = m) (hone : A.v vONE = 1)
    (hK : 3 * m + 300 + 32 * m ≤ K) :
    IRuns K tmCopyArcs A (m * (150 + 7) + 10) (CopyArcsInv A m) := by
  unfold tmCopyArcs
  refine ifor_runs_le 2 3 vM vONE (by decide) (by decide) (by decide) _ m 150 (CopyArcsInv A) A hm hone
    (by decide) (by decide) (by omega) ?_ ?_ ?_
  · intro k B w ⟨he, hv, ha, hj⟩
    refine ⟨⟨he, fun x hx => ?_, ha, hj⟩, ⟨he, fun x hx => ?_, ha, hj⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, if_neg hx.1]; exact hv x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, if_neg hx.2.1]; exact hv x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
  · exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro k hk B ⟨he, hv, ha, hj⟩ hi hc ho
    refine IRuns.mono (wp_ok _ _ B ?_) (by decide) (fun B hB => hB)
    have hk' : (0:ℤ) ≤ k := by positivity
    have hK' : ((3 * m + 300 + 32 * m : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    have hkm : (k : ℤ) < m := by exact_mod_cast hk
    have ho' : B.v 48 = 1 := ho
    simp (config := {decide := true}) only [seqs, wp, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_v,
      ISt.seta_e, vONE, if_true, if_false, hi, hc, ho', Int.reduceToNat, IWin, and_true, he]
    push_cast at hK'
    refine ⟨by rw [abs_of_nonneg (by norm_num)]; omega, by rw [abs_of_nonneg (by positivity)]; omega,
      by rw [abs_of_nonneg (by norm_num)]; omega, by rw [abs_of_nonneg (by positivity)]; omega,
      by omega, ⟨by omega, by omega⟩, by rw [abs_of_nonneg (by positivity)]; omega, by omega,
      ⟨by omega, by omega⟩, by rw [abs_of_nonneg (by positivity)]; omega, by omega, ⟨by omega, by omega⟩, ?_⟩
    have t0 : ((k : ℤ)).toNat = k := Int.toNat_natCast k
    have t1 : (3 * (k : ℤ) + 7).toNat = 7 + 3 * k := by omega
    have t2 : (3 * (k : ℤ) + 7 + 1).toNat = 8 + 3 * k := by omega
    have t3 : (3 * (k : ℤ) + 7 + 1 + 1).toNat = 9 + 3 * k := by omega
    rw [t0, t1, t2, t3]
    refine ⟨by simp [he], fun x hx => ?_, fun t ht => ?_, fun j hj' => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, ISt.seta_v, if_neg hx.2.2.1, if_neg hx.2.2.2.1, if_neg hx.2.2.2.2]
      exact hv x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      funext l
      simp only [ISt.setv_a, ISt.seta_a, ht.1, ht.2.1, ht.2.2, false_and, if_false]
      exact congrFun (ha t (by simp [ht.1, ht.2.1, ht.2.2])) l
    · have hTH : aT ≠ aH := by decide
      have hTC : aT ≠ aC := by decide
      have hHC : aH ≠ aC := by decide
      simp only [ISt.setv_a, ISt.seta_a, hTH, hTC, hHC, hTH.symm, hTC.symm, hHC.symm, false_and, if_false,
        true_and]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
      · simp only [if_neg (Nat.ne_of_lt hj'')]; exact hj j hj''
      · simp

def CopyMassInv (A : ISt) (m k : ℕ) (B : ISt) : Prop :=
  B.e = A.e ∧ (∀ x : Fin NV, x ∉ [2, 3, 4, 5, 6] → B.v x = A.v x) ∧
  (∀ t, t ≠ aB → B.a t = A.a t) ∧ ∀ v < k, B.a aB v = A.e (7 + 3 * m + v)

set_option maxHeartbeats 4000000 in
theorem tm_copy_mass_runs (A : ISt) (n m : ℕ) (hn : A.v vN = n) (hm : A.v vM = m) (hone : A.v vONE = 1)
    (hK : 3 * m + n + 300 + 32 * n ≤ K) :
    IRuns K tmCopyMass A (n * (100 + 7) + 10) (CopyMassInv A m n) := by
  unfold tmCopyMass
  refine ifor_runs_le 2 3 vN vONE (by decide) (by decide) (by decide) _ n 100 (CopyMassInv A m) A hn hone
    (by decide) (by decide) (by omega) ?_ ?_ ?_
  · intro k B w ⟨he, hv, ha, hj⟩
    refine ⟨⟨he, fun x hx => ?_, ha, hj⟩, ⟨he, fun x hx => ?_, ha, hj⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, if_neg hx.1]; exact hv x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, if_neg hx.2.1]; exact hv x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
  · exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro k hk B ⟨he, hv, ha, hj⟩ hi hc ho
    refine IRuns.mono (wp_ok _ _ B ?_) (by decide) (fun B hB => hB)
    have hk' : (0:ℤ) ≤ k := by positivity
    have hK' : ((3 * m + n + 300 + 32 * n : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    have hkm : (k : ℤ) < n := by exact_mod_cast hk
    have ho' : B.v 48 = 1 := ho
    have hm' : B.v 41 = m := by rw [hv 41 (by decide)]; exact hm
    simp (config := {decide := true}) only [seqs, wp, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_v,
      ISt.seta_e, vONE, vM, if_true, if_false, hi, hc, ho', hm', Int.reduceToNat, IWin, and_true, he]
    push_cast at hK'
    refine ⟨by rw [abs_of_nonneg (by norm_num)]; omega, by rw [abs_of_nonneg (by positivity)]; omega,
      by rw [abs_of_nonneg (by norm_num)]; omega, by rw [abs_of_nonneg (by positivity)]; omega,
      by rw [abs_of_nonneg (by positivity)]; omega, by omega, ⟨by omega, by omega⟩, ?_⟩
    have t0 : ((k : ℤ)).toNat = k := Int.toNat_natCast k
    have t1 : (3 * (m : ℤ) + 7 + k).toNat = 7 + 3 * m + k := by omega
    rw [t0, t1]
    refine ⟨by simp [he], fun x hx => ?_, fun t ht => ?_, fun j hj' => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, ISt.seta_v, if_neg hx.2.2.1, if_neg hx.2.2.2.1, if_neg hx.2.2.2.2]
      exact hv x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
    · funext l
      simp only [ISt.setv_a, ISt.seta_a, ht, false_and, if_false]
      exact congrFun (ha t ht) l
    · simp only [ISt.setv_a, ISt.seta_a, true_and]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
      · simp only [if_neg (Nat.ne_of_lt hj'')]; exact hj j hj''
      · simp

def InitInv (A : ISt) (k : ℕ) (B : ISt) : Prop :=
  B.e = A.e ∧ (∀ x : Fin NV, x ∉ [2, 3, 6] → B.v x = A.v x) ∧
  (∀ t, t ∉ [aPart, aCard, aGP] → B.a t = A.a t) ∧
  ∀ v < k, B.a aPart v = v ∧ B.a aCard v = 1 ∧ B.a aGP v = 0

set_option maxHeartbeats 4000000 in
theorem tm_init_parts_runs (A : ISt) (n : ℕ) (hn : A.v vN = n) (hone : A.v vONE = 1)
    (hK : 300 + 32 * n ≤ K) :
    IRuns K tmInitParts A (n * (100 + 7) + 10) (InitInv A n) := by
  unfold tmInitParts
  refine ifor_runs_le 2 3 vN vONE (by decide) (by decide) (by decide) _ n 100 (InitInv A) A hn hone
    (by decide) (by decide) (by omega) ?_ ?_ ?_
  · intro k B w ⟨he, hv, ha, hj⟩
    refine ⟨⟨he, fun x hx => ?_, ha, hj⟩, ⟨he, fun x hx => ?_, ha, hj⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, if_neg hx.1]; exact hv x (by simp [hx.1, hx.2.1, hx.2.2])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, if_neg hx.2.1]; exact hv x (by simp [hx.1, hx.2.1, hx.2.2])
  · exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro k hk B ⟨he, hv, ha, hj⟩ hi hc ho
    refine IRuns.mono (wp_ok _ _ B ?_) (by decide) (fun B hB => hB)
    have hk' : (0:ℤ) ≤ k := by positivity
    have hK' : ((300 + 32 * n : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    have hkm : (k : ℤ) < n := by exact_mod_cast hk
    have ho' : B.v 48 = 1 := ho
    simp (config := {decide := true}) only [seqs, wp, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_v,
      ISt.seta_e, vONE, if_true, if_false, hi, hc, ho', Int.reduceToNat, IWin, and_true, he]
    push_cast at hK'
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by simp, ⟨by omega, by omega⟩, ?_⟩
    have t0 : ((k : ℤ)).toNat = k := Int.toNat_natCast k
    rw [t0]
    refine ⟨by simp [he], fun x hx => ?_, fun t ht => ?_, fun j hj' => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [ISt.setv_v, ISt.seta_v, if_neg hx.2.2]
      exact hv x (by simp [hx.1, hx.2.1, hx.2.2])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      funext l
      simp only [ISt.setv_a, ISt.seta_a, ht.1, ht.2.1, ht.2.2, false_and, if_false]
      exact congrFun (ha t (by simp [ht.1, ht.2.1, ht.2.2])) l
    · have h1 : aPart ≠ aCard := by decide
      have h2 : aPart ≠ aGP := by decide
      have h3 : aCard ≠ aGP := by decide
      simp only [ISt.setv_a, ISt.seta_a, h1, h2, h3, h1.symm, h2.symm, h3.symm, false_and, if_false,
        true_and]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
      · simp only [if_neg (Nat.ne_of_lt hj'')]; exact hj j hj''
      · simp

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def tmBody (round : HS) : HS :=
  seqs [round, .add vRC vRC vONE, .mul 20 vNS vD, ltI vN 20 21 22, .ite 21 .skip (.setc vGO 0)]

def tmOutBody : HS :=
  seqs [ .setc 7 0, .setc 10 0,
         .aget 4 aPr 2, .sub 8 10 4, .ite 8 (.setc 7 1) .skip,
         .aget 5 aX1 2, .sub 9 10 5, .sub 11 2 vR, .sub 12 10 11,
         .ite 9 (.ite 11 (.setc 7 1) (.ite 12 (.setc 7 1) .skip)) .skip,
         .add 13 vL 2, .eset 13 7 ]

def tmOutput : HS := hfor 2 3 vN vONE tmOutBody

def tmPre (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) : List HS :=
  [tmHeader, tmCopyArcs, tmCopyMass, csr aT aOS aOA aTmp vM vN, tmInitParts, .setc vRC 0, .setc vGO (-1)]

def tmProg (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (round fin : HS)
    (tree : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS) : HS :=
  seqs (tmPre csr ++ [.loop vGO (tmBody round), fin, tree aGP aB aX1 aQS aQA aRS aRA aComp vT, tmOutput])

theorem arcWords_length (xs : List IntegerArc) : (arcWords xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp [arcWords]
  | cons a xs ih =>
    simp only [arcWords, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]; ring

theorem arcWords_getD (xs : List IntegerArc) (j : ℕ) (hj : j < xs.length) :
    (arcWords xs).getD (3 * j) 0 = ((xs[j]!).tail : ℤ) ∧
    (arcWords xs).getD (3 * j + 1) 0 = ((xs[j]!).head : ℤ) ∧
    (arcWords xs).getD (3 * j + 2) 0 = ((xs[j]!).capacity : ℤ) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero => simp [arcWords]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      obtain ⟨h1, h2, h3⟩ := ih j hj'
      have e : arcWords (a :: xs) = [(a.tail : ℤ), (a.head : ℤ), (a.capacity : ℤ)] ++ arcWords xs := by
        simp [arcWords]
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, List.getD_append_right _ _ _ _ (by simp)]
        simpa using h1
      · rw [show 3 * (j + 1) + 1 = 3 + (3 * j + 1) by ring, List.getD_append_right _ _ _ _ (by simp)]
        simpa using h2
      · rw [show 3 * (j + 1) + 2 = 3 + (3 * j + 2) by ring, List.getD_append_right _ _ _ _ (by simp)]
        simpa using h3

def aTl (G : IntegerInput) (j : ℕ) : ℕ := (G.arcs[j]!).tail
def aHd (G : IntegerInput) (j : ℕ) : ℕ := (G.arcs[j]!).head
def aCp (G : IntegerInput) (j : ℕ) : ℕ := (G.arcs[j]!).capacity

theorem terminalWords_length (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) :
    (terminalWords G r d L b t).length = 7 + 3 * G.arcs.length + G.n := by
  simp [terminalWords, arcWords_length]; ring

theorem terminalWords_hdr (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) :
    let w := terminalWords G r d L b t
    w.getD 0 0 = G.n ∧ w.getD 1 0 = G.arcs.length ∧ w.getD 2 0 = r ∧ w.getD 3 0 = d ∧
      w.getD 4 0 = t ∧ w.getD 5 0 = L.num ∧ w.getD 6 0 = L.den := by
  simp [terminalWords]

theorem terminalWords_arc (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (j : ℕ)
    (hj : j < G.arcs.length) :
    let w := terminalWords G r d L b t
    w.getD (7 + 3 * j) 0 = aTl G j ∧ w.getD (8 + 3 * j) 0 = aHd G j ∧
      w.getD (9 + 3 * j) 0 = aCp G j := by
  intro w
  obtain ⟨h1, h2, h3⟩ := arcWords_getD G.arcs j hj
  have hl : (arcWords G.arcs).length = 3 * G.arcs.length := arcWords_length _
  have e : w = ([(G.n : ℤ), (G.arcs.length : ℤ), (r : ℤ), (d : ℤ), (t : ℤ), L.num, (L.den : ℤ)] ++
      arcWords G.arcs) ++ (List.range G.n).map (fun v => (b v : ℤ)) := rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ (by simp [hl]; omega),
      List.getD_append_right _ _ _ _ (by simp)]
    simpa [aTl] using h1
  · rw [List.getD_append _ _ _ _ (by simp [hl]; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simpa [aHd, show 8 + 3 * j - 7 = 3 * j + 1 by omega] using h2
  · rw [List.getD_append _ _ _ _ (by simp [hl]; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simpa [aCp, show 9 + 3 * j - 7 = 3 * j + 2 by omega] using h3

theorem terminalWords_mass (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (v : ℕ)
    (hv : v < G.n) :
    (terminalWords G r d L b t).getD (7 + 3 * G.arcs.length + v) 0 = b v := by
  have hl : (arcWords G.arcs).length = 3 * G.arcs.length := arcWords_length _
  have e : terminalWords G r d L b t = ([(G.n : ℤ), (G.arcs.length : ℤ), (r : ℤ), (d : ℤ), (t : ℤ),
      L.num, (L.den : ℤ)] ++ arcWords G.arcs) ++ (List.range G.n).map (fun v => (b v : ℤ)) := rfl
  rw [e, List.getD_append_right _ _ _ _ (by simp [hl]; omega)]
  have e2 : 7 + 3 * G.arcs.length + v - ([(G.n : ℤ), (G.arcs.length : ℤ), (r : ℤ), (d : ℤ), (t : ℤ),
      L.num, (L.den : ℤ)] ++ arcWords G.arcs).length = v := by simp [hl]; omega
  rw [e2]
  simp [hv]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem IExec.skip_inv {K : ℕ} {A A' : ISt} {t : ℕ} (h : IExec K .skip A t A') : A' = A ∧ t = 0 := by
  cases h; exact ⟨rfl, rfl⟩

theorem IExec.seq_inv {K : ℕ} {a b : HS} {A A' : ISt} {t : ℕ} (h : IExec K (.seq a b) A t A') :
    ∃ A1 t1 t2, IExec K a A t1 A1 ∧ IExec K b A1 t2 A' ∧ t = t1 + t2 := by
  cases h with
  | seq _ _ _ A1 _ t1 t2 ha hb => exact ⟨A1, t1, t2, ha, hb, rfl⟩

theorem IRuns.seqs_append {K : ℕ} : ∀ (l1 l2 : List HS) (A : ISt) (c1 c2 : ℕ) (P Q : ISt → Prop),
    IRuns K (seqs l1) A c1 P → (∀ B, P B → IRuns K (seqs l2) B c2 Q) →
    IRuns K (seqs (l1 ++ l2)) A (c1 + c2) Q
  | [], l2, A, c1, c2, P, Q, h1, h2 => by
    obtain ⟨t, A', E, p, _⟩ := h1
    obtain ⟨e1, _⟩ := IExec.skip_inv E
    rw [e1] at p
    exact (h2 A p).mono (by omega) (fun _ h => h)
  | s :: l1, l2, A, c1, c2, P, Q, h1, h2 => by
    obtain ⟨t, A', E, p, ht⟩ := h1
    obtain ⟨A1, t1, t2, E1, E2, rfl⟩ := IExec.seq_inv E
    obtain ⟨t3, A3, E3, p3, ht3⟩ :=
      IRuns.seqs_append l1 l2 A1 t2 c2 P Q ⟨t2, A', E2, p, le_refl _⟩ h2
    exact ⟨t1 + t3, A3, IExec.seq _ _ _ _ _ _ _ E1 E3, p3, by omega⟩

structure Persist (B : ISt) (n m r d t LN LD : ℕ) (T H Cp b : ℕ → ℕ) : Prop where
  arcs : ArcsIn B n m d LN LD T H Cp
  vr : B.v vR = r
  vt : B.v vT = t
  vl : B.v vL = 7 + 3 * m + n
  mass : ∀ v < n, B.a aB v = b v

def nreps (n : ℕ) (p : ℕ → ℕ) : ℕ := ((Finset.range n).filter (fun x => p x = x)).card

structure Hist (n m d : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (i : ℕ) (ps : ℕ → ℕ → ℕ)
    (gp : ℕ → ℤ) : Prop where
  ps0 : ∀ v < n, ps 0 v = v
  rep : ∀ j ≤ i, RepMap n (ps j)
  merge : ∀ j < i, MergeMap n m T H Cp thr (ps j) (ps (j + 1))
  count : ∀ j < i, nreps n (ps (j + 1)) + (newSrc n m T H Cp thr (ps j)).card ≤ nreps n (ps j)
  joins : ∀ j < i, JoinParents n m T H Cp thr (ps j) (ps (j + 1)) gp
  cont : ∀ j, 1 ≤ j → j < i → n / d < (newSrc n m T H Cp thr (ps (j - 1))).card

structure LoopInv (B : ISt) (n m d LN LD : ℕ) (T H Cp : ℕ → ℕ) (i : ℕ) (ps : ℕ → ℕ → ℕ) : Prop where
  hist : Hist n m d T H Cp (thrOf LN LD d) i ps (B.a aGP)
  rc : B.v vRC = i
  part : ∀ v < n, B.a aPart v = ps i v
  card : ∀ x < n, ps i x = x → B.a aCard x = bcard n (ps i) x
  go : (B.v vGO = -1 ∧ (1 ≤ i → n / d < (newSrc n m T H Cp (thrOf LN LD d) (ps (i - 1))).card)) ∨
       (B.v vGO = 0 ∧ 1 ≤ i ∧ (newSrc n m T H Cp (thrOf LN LD d) (ps (i - 1))).card ≤ n / d)
  last : 1 ≤ i →
    (∀ v < n, B.a aPO v = ps (i - 1) v) ∧
    (∃ NR : ℕ, B.v vNR = NR ∧ NR ≤ m ∧
      RecordsOK n m T H Cp (ps (i - 1)) NR (fun j => (B.a aRU j).toNat) (fun j => (B.a aRC j).toNat)
        (fun j => (B.a aRW j).toNat) ∧
      ∀ j < NR, 0 ≤ B.a aRU j ∧ 0 ≤ B.a aRC j ∧ 0 ≤ B.a aRW j) ∧
    (∀ x < n, ps i x = x → (B.a aFlag x = 0 ∨ B.a aFlag x = 1) ∧
      (B.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) (ps (i - 1)) x))

def capSum (G : IntegerInput) : ℕ := ∑ j ∈ Finset.range G.arcs.length, aCp G j

def preCost (n m : ℕ) : ℕ := 200 + (m * (150 + 7) + 10) + (n * (100 + 7) + 10) + 500 * (m + n + 1) +
  (n * (100 + 7) + 10) + 100

def PreOK (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
    TerminalParameters G r d L b t → MainRoom K G r d L b t →
    IRuns K (seqs (tmPre csr)) (I0 (terminalWords G r d L b t)) (preCost G.n G.arcs.length)
      (fun B => Persist B G.n G.arcs.length r d t L.num.toNat L.den (aTl G) (aHd G) (aCp G) b ∧
        B.e = (I0 (terminalWords G r d L b t)).e ∧ B.v vRC = 0 ∧ B.v vGO = -1 ∧
        ∀ v < G.n, B.a aPart v = v ∧ B.a aCard v = 1 ∧ B.a aGP v = 0)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop}

theorem tm_merge_rep_back {p p' : ℕ → ℕ} (hM : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : x < n)
    (h : p' x = x) : p x = x := by
  have := (hM x hx).1
  rw [h] at this
  exact this.2

theorem tm_join_congr {p p' : ℕ → ℕ} {gp gp' : ℕ → ℤ} (hJ : JoinParents n m T H Cp thr p p' gp)
    (h : ∀ x, IsRep n p x → p' x ≠ x → gp' x = gp x) : JoinParents n m T H Cp thr p p' gp' := by
  obtain ⟨par, dep, hJ⟩ := hJ
  refine ⟨par, dep, fun x hx hx' => ?_⟩
  obtain ⟨u, hu, e, rest⟩ := hJ x hx hx'
  exact ⟨u, hu, by rw [h x hx hx', e], rest⟩

theorem tm_merged_stays (ps : ℕ → ℕ → ℕ) (i : ℕ) (hM : ∀ j < i, MergeMap n m T H Cp thr (ps j) (ps (j + 1)))
    {x : ℕ} (hx : x < n) (j : ℕ) (hj : j + 1 ≤ i) (h : ps (j + 1) x ≠ x) :
    ∀ k, j + 1 ≤ k → k ≤ i → ps k x ≠ x := by
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge j k with hjk | hjk
    · intro e
      exact ih (by omega) (by omega) (tm_merge_rep_back (hM k (by omega)) hx e)
    · have : k = j := by omega
      subst this; exact h

end

theorem tm_rounds_lt (n d i : ℕ) (hd : 1 ≤ d) (reps NS : ℕ → ℕ) (h0 : reps 0 ≤ n)
    (hc : ∀ j < i, reps (j + 1) + NS j ≤ reps j) (hpos : 1 ≤ reps i) (hbig : ∀ j < i, n / d < NS j) :
    i < d := by
  have key : ∀ j ≤ i, (n / d + 1) * j + reps j ≤ n := by
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hc j (by omega)
      have h3 := hbig j (by omega)
      have : (n / d + 1) * (j + 1) = (n / d + 1) * j + (n / d + 1) := by ring
      omega
  have h4 := key i le_rfl
  by_contra hdi
  push_neg at hdi
  have h1 : (n / d + 1) * d ≤ (n / d + 1) * i := Nat.mul_le_mul_left _ hdi
  have h2 : n < (n / d + 1) * d := by
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n (by omega : d > 0)
    nlinarith
  omega

theorem tm_nreps_pos {n : ℕ} {p : ℕ → ℕ} (hn : 1 ≤ n) (hp : RepMap n p) : 1 ≤ nreps n p := by
  unfold nreps
  apply Finset.card_pos.mpr
  refine ⟨p 0, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨(hp 0 (by omega)).1, (hp 0 (by omega)).2⟩

theorem tm_nreps_le (n : ℕ) (p : ℕ → ℕ) : nreps n p ≤ n := by
  unfold nreps
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem tm_persist_of_Fr {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt}
    {n m r d t LN LD : ℕ} {T H Cp b : ℕ → ℕ}
    (hv : ∀ x ∈ [vN, vM, vD, vTH, vLN, vONE, vNP1, vR, vT, vL], x ∉ vs)
    (ha : ∀ s ∈ [aT, aH, aC, aOS, aOA, aB], s ∉ as)
    (hF : Fr vs as A B) (hP : Persist A n m r d t LN LD T H Cp b) :
    Persist B n m r d t LN LD T H Cp b := by
  obtain ⟨fv, fa, _⟩ := hF
  have v' : ∀ x ∈ [vN, vM, vD, vTH, vLN, vONE, vNP1, vR, vT, vL], B.v x = A.v x :=
    fun x hx => fv x (hv x hx)
  have a' : ∀ s ∈ [aT, aH, aC, aOS, aOA, aB], B.a s = A.a s := fun s hs => fa s (ha s hs)
  obtain ⟨⟨vn, vm, vd, vth, vln, vone, vnp1, arcs, csr⟩, vr, vt, vl, mass⟩ := hP
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [v' vN (by simp)]; exact vn
  · rw [v' vM (by simp)]; exact vm
  · rw [v' vD (by simp)]; exact vd
  · rw [v' vTH (by simp)]; exact vth
  · rw [v' vLN (by simp)]; exact vln
  · rw [v' vONE (by simp)]; exact vone
  · rw [v' vNP1 (by simp)]; exact vnp1
  · rw [a' aT (by simp), a' aH (by simp), a' aC (by simp)]; exact arcs
  · rw [a' aOS (by simp), a' aOA (by simp)]; exact csr
  · rw [v' vR (by simp)]; exact vr
  · rw [v' vT (by simp)]; exact vt
  · rw [v' vL (by simp)]; exact vl
  · rw [a' aB (by simp)]; exact mass

def tmTail : HS :=
  seqs [.add vRC vRC vONE, .mul 20 vNS vD, ltI vN 20 21 22, .ite 21 .skip (.setc vGO 0)]

set_option maxHeartbeats 4000000 in
theorem tm_tail_runs {K : ℕ} (B : ISt) (i n d NS : ℕ) (hrc : B.v vRC = i) (hone : B.v vONE = 1)
    (hn : B.v vN = n) (hd : B.v vD = d) (hNS : B.v vNS = NS) (hK : i + 1 + NS * d + n + 10 ≤ K) :
    IRuns K tmTail B 100
      (fun B2 => B2.a = B.a ∧ B2.e = B.e ∧ (∀ x : Fin NV, x ∉ [vRC, 20, 21, 22, vGO] → B2.v x = B.v x) ∧
        B2.v vRC = i + 1 ∧ B2.v vGO = (if n < NS * d then B.v vGO else 0)) := by
  refine IRuns.mono (wp_ok _ _ B ?_) (by decide) (fun B hB => hB)
  have hrc' : B.v 55 = i := hrc
  have hone' : B.v 48 = 1 := hone
  have hn' : B.v 40 = n := hn
  have hd' : B.v 43 = d := hd
  have hNS' : B.v 49 = NS := hNS
  have hK' : ((i + 1 + NS * d + n + 10 : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  push_cast at hK'
  have h0 : (0 : ℤ) ≤ NS * d := by positivity
  simp (config := {decide := true}) only [tmTail, ltI, seqs, wp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    vRC, vONE, vNS, vD, vN, vGO, if_true, if_false, hrc', hone', hn', hd', hNS']
  have hfr : ∀ (x : Fin NV), x ∉ [55, 20, 21, 22, 52] → x ≠ 55 ∧ x ≠ 20 ∧ x ≠ 21 ∧ x ≠ 22 ∧ x ≠ 52 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx; exact hx
  refine ⟨?_, ?_, ?_, fun hc => ⟨by simp; omega, fun _ => ⟨trivial, trivial, fun x hx => ?_, trivial, ?_⟩,
    fun h => h.elim⟩, fun hc => ⟨by simp, fun h => h.elim, fun _ => ⟨by simp, trivial, trivial,
    fun x hx => ?_, trivial, ?_⟩⟩⟩
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_le]; constructor <;> omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hfr x hx
    simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  · have : n < NS * d := by exact_mod_cast (show (n : ℤ) < NS * d by omega)
    rw [if_pos this]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hfr x hx
    simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  · have : ¬ n < NS * d := by
      intro h; have : (n : ℤ) < NS * d := by exact_mod_cast h
      omega
    rw [if_neg this]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem tm_newSrc_le (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (p : ℕ → ℕ) :
    (newSrc n m T H Cp thr p).card ≤ n := by
  classical
  unfold newSrc
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

set_option maxHeartbeats 4000000 in
theorem tm_body_step (round : HS) (hround : RoundSpec round) {K n m r d t LN LD : ℕ}
    {T H Cp b : ℕ → ℕ} (B : ISt) (i : ℕ) (ps : ℕ → ℕ → ℕ)
    (hP : Persist B n m r d t LN LD T H Cp b) (hI : LoopInv B n m d LN LD T H Cp i ps)
    (hgo : B.v vGO = -1) (hroom : RoundRoom K n m d LN LD Cp) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hid : i < d) (hK : d + 1 + n * d + n + 10 ≤ K) :
    IRuns K (tmBody round) B (20000 * (n + m + 1) + 100)
      (fun B2 => Persist B2 n m r d t LN LD T H Cp b ∧
        ∃ ps', LoopInv B2 n m d LN LD T H Cp (i + 1) ps') := by
  unfold tmBody
  refine IRuns.seqs_cons (c1 := 20000 * (n + m + 1)) (c2 := 100)
    (hround K n m d LN LD T H Cp B (ps i) hP.arcs hroom hd hn (hI.hist.rep i le_rfl) hI.part hI.card) ?_
  rintro B1 ⟨hF, p', hrep', hM, hpart, hPO, hcard, hJ, hgp, hNS, hcnt, hrec, hflag⟩
  have hP1 : Persist B1 n m r d t LN LD T H Cp b := tm_persist_of_Fr (by decide) (by decide) hF hP
  have hv1 : ∀ x ∈ [vRC, vGO, vNR], x ∉ scratchV 40 ++ [vNS, vNE, vNR] ∨ x = vNR := by decide
  have hrc1 : B1.v vRC = i := by rw [hF.1 vRC (by decide)]; exact hI.rc
  have hgo1 : B1.v vGO = -1 := by rw [hF.1 vGO (by decide)]; exact hgo
  set NS := (newSrc n m T H Cp (thrOf LN LD d) (ps i)).card with hNSdef
  have hNSn : NS ≤ n := tm_newSrc_le _ _ _ _ _ _ _
  have hK' : i + 1 + NS * d + n + 10 ≤ K := by
    have : NS * d ≤ n * d := Nat.mul_le_mul_right _ hNSn
    omega
  refine (tm_tail_runs B1 i n d NS hrc1 hP1.arcs.vone hP1.arcs.vn hP1.arcs.vd hNS hK').mono (le_refl _) ?_
  rintro B2 ⟨ha2, he2, hv2, hrc2, hgo2⟩
  have hP2 : Persist B2 n m r d t LN LD T H Cp b :=
    tm_persist_of_Fr (vs := [vRC, 20, 21, 22, vGO]) (as := []) (by decide) (by simp)
      ⟨hv2, fun s _ => by rw [ha2], he2⟩ hP1
  refine ⟨hP2, fun j => if j ≤ i then ps j else p', ?_⟩
  have e_le : ∀ j, j ≤ i → (if j ≤ i then ps j else p') = ps j := fun j hj => if_pos hj
  have e_succ : (if i + 1 ≤ i then ps (i + 1) else p') = p' := if_neg (by omega)
  have hH := hI.hist
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp only [if_pos (Nat.zero_le i)]; exact hH.ps0 v hv
  · intro j hj
    rcases Nat.lt_or_ge i j with h | h
    · have : j = i + 1 := by omega
      subst this; simp only [e_succ]; exact hrep'
    · simp only [if_pos h]; exact hH.rep j h
  · intro j hj
    rcases Nat.lt_or_ge j i with h | h
    · simp only [if_pos (Nat.le_of_lt h), if_pos (show j + 1 ≤ i by omega)]; exact hH.merge j h
    · have : j = i := by omega
      subst this; simp only [if_pos (le_refl j), e_succ]; exact hM
  · intro j hj
    rcases Nat.lt_or_ge j i with h | h
    · simp only [if_pos (Nat.le_of_lt h), if_pos (show j + 1 ≤ i by omega)]; exact hH.count j h
    · have : j = i := by omega
      subst this; simp only [if_pos (le_refl j), e_succ]; unfold nreps; exact hcnt
  · intro j hj
    rw [ha2]
    rcases Nat.lt_or_ge j i with h | h
    · simp only [if_pos (Nat.le_of_lt h), if_pos (show j + 1 ≤ i by omega)]
      refine tm_join_congr (hH.joins j h) (fun x hx hx' => ?_)
      have hxi : ps i x ≠ x := tm_merged_stays ps i hH.merge hx.1 j (by omega) hx' i (by omega) le_rfl
      exact hgp x hx.1 (fun h' => hxi h'.1.2)
    · have : j = i := by omega
      subst this; simp only [if_pos (le_refl j), e_succ]; exact hJ
  · intro j hj1 hj2
    rcases Nat.lt_or_ge j i with h | h
    · simp only [if_pos (show j - 1 ≤ i by omega)]; exact hH.cont j hj1 h
    · have : j = i := by omega
      subst this
      simp only [if_pos (show j - 1 ≤ j by omega)]
      rcases hI.go with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hj1
      · rw [hgo] at h1; norm_num at h1
  · rw [hrc2]; push_cast; ring
  · intro v hv; rw [ha2, e_succ]; exact hpart v hv
  · intro x hx hxx; rw [ha2]; rw [e_succ] at hxx ⊢; exact hcard x hx hxx
  · rw [hgo2, hgo1]
    simp only [show i + 1 - 1 = i by omega, if_pos (le_refl i)]
    by_cases hc : n < NS * d
    · left
      refine ⟨by rw [if_pos hc], fun _ => ?_⟩
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 hc
    · right
      refine ⟨by rw [if_neg hc], by omega, ?_⟩
      exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_of_not_lt hc)
  · intro _
    simp only [show i + 1 - 1 = i by omega, if_pos (le_refl i), e_succ]
    refine ⟨fun v hv => by rw [ha2]; exact hPO v hv, ?_, fun x hx hxx => by rw [ha2]; exact hflag x hx hxx⟩
    obtain ⟨NR, h1, h2, h3, h4⟩ := hrec
    refine ⟨NR, ?_, h2, by rw [ha2]; exact h3, by rw [ha2]; exact h4⟩
    rw [hv2 vNR (by decide)]; exact h1

theorem tm_round_lt_d {n m d LN LD : ℕ} {T H Cp : ℕ → ℕ} {B : ISt} {i : ℕ} {ps : ℕ → ℕ → ℕ}
    (hI : LoopInv B n m d LN LD T H Cp i ps) (hgo : B.v vGO = -1) (hd : 1 ≤ d) (hn : 1 ≤ n) : i < d := by
  refine tm_rounds_lt n d i hd (fun j => nreps n (ps j))
    (fun j => (newSrc n m T H Cp (thrOf LN LD d) (ps j)).card) (tm_nreps_le n _) hI.hist.count
    (tm_nreps_pos hn (hI.hist.rep i le_rfl)) (fun j hj => ?_)
  rcases Nat.lt_or_ge (j + 1) i with h | h
  · have := hI.hist.cont (j + 1) (by omega) h
    simpa using this
  · have hji : j = i - 1 := by omega
    rcases hI.go with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := h2 (by omega); rw [← hji] at this; exact this
    · rw [hgo] at h1; norm_num at h1

theorem tm_loop_runs (round : HS) (hround : RoundSpec round) {K n m r d t LN LD : ℕ}
    {T H Cp b : ℕ → ℕ} (A : ISt) (ps0 : ℕ → ℕ → ℕ)
    (hP : Persist A n m r d t LN LD T H Cp b) (hI : LoopInv A n m d LN LD T H Cp 0 ps0)
    (hgo : A.v vGO = -1) (hroom : RoundRoom K n m d LN LD Cp) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hK : d + 1 + n * d + n + 10 ≤ K) :
    IRuns K (.loop vGO (tmBody round)) A (d * (20000 * (n + m + 1) + 105) + 5)
      (fun B => Persist B n m r d t LN LD T H Cp b ∧
        ∃ R ps, LoopInv B n m d LN LD T H Cp R ps ∧ B.v vGO = 0) := by
  set Cr := 20000 * (n + m + 1) + 105 with hCr
  let Inv : ISt → Prop := fun B => Persist B n m r d t LN LD T H Cp b ∧
    ∃ i ps, LoopInv B n m d LN LD T H Cp i ps
  let μ : ISt → ℕ := fun B => if B.v vGO < 0 then (d - (B.v vRC).toNat) * Cr else 0
  have hstep : ∀ B, Inv B → B.v vGO < 0 →
      ∃ k, IRuns K (tmBody round) B k (fun B' => Inv B' ∧ μ B' + k + 5 ≤ μ B) := by
    rintro B ⟨hPB, i, ps, hIB⟩ hc
    have hgoB : B.v vGO = -1 := by
      rcases hIB.go with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · rw [h1] at hc; norm_num at hc
    have hid : i < d := tm_round_lt_d hIB hgoB hd hn
    refine ⟨20000 * (n + m + 1) + 100,
      (tm_body_step round hround B i ps hPB hIB hgoB hroom hd hn hid hK).mono le_rfl ?_⟩
    rintro B2 ⟨hP2, ps', hI2⟩
    refine ⟨⟨hP2, i + 1, ps', hI2⟩, ?_⟩
    have hμB : μ B = (d - i) * Cr := by
      simp only [μ, if_pos hc, hIB.rc, Int.toNat_natCast]
    have hμB2 : μ B2 ≤ (d - (i + 1)) * Cr := by
      simp only [μ, hI2.rc]
      split_ifs
      · rw [show ((i + 1 : ℕ) : ℤ).toNat = i + 1 from Int.toNat_natCast _]
      · exact Nat.zero_le _
    rw [hμB]
    have : (d - i) * Cr = (d - (i + 1)) * Cr + Cr := by
      rw [show d - i = (d - (i + 1)) + 1 by omega]; ring
    omega
  have h := iloop_pot vGO (tmBody round) Inv μ hstep A ⟨hP, 0, ps0, hI⟩
  have hμ : μ A = d * Cr := by
    simp only [μ, hgo, hI.rc]; norm_num
  refine h.mono (by rw [hμ]) ?_
  rintro B ⟨⟨hPB, i, ps, hIB⟩, hc⟩
  refine ⟨hPB, i, ps, hIB, ?_⟩
  rcases hIB.go with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at hc; norm_num at hc
  · exact h1

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def outVal (A : ISt) (r v : ℕ) : ℤ := if A.a aPr v = 1 ∨ (A.a aX1 v = 1 ∧ v ≠ r) then 1 else 0

theorem tm_out_step {A B B' : ISt} {r L0 k : ℕ} {val : ℤ} (hI : ∀ v < k, B.e (L0 + v) = outVal A r v)
    (ha : B.a = A.a) (hv : ∀ x : Fin NV, 14 ≤ x.val → B.v x = A.v x)
    (ha' : B'.a = B.a) (hv' : ∀ x : Fin NV, 14 ≤ x.val → B'.v x = B.v x)
    (he' : ∀ j, B'.e j = if j = L0 + k then val else B.e j) (hval : val = outVal A r k) :
    B'.a = A.a ∧ (∀ x : Fin NV, 14 ≤ x.val → B'.v x = A.v x) ∧
      ∀ v < k + 1, B'.e (L0 + v) = outVal A r v := by
  refine ⟨ha'.trans ha, fun x hx => (hv' x hx).trans (hv x hx), fun v hv => ?_⟩
  rw [he']
  rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | rfl
  · rw [if_neg (by omega)]; exact hI v h
  · rw [if_pos rfl, hval]

def OutInv (A : ISt) (r L0 k : ℕ) (B : ISt) : Prop :=
  B.a = A.a ∧ (∀ x : Fin NV, 14 ≤ x.val → B.v x = A.v x) ∧ ∀ v < k, B.e (L0 + v) = outVal A r v

theorem tm_out_step' {A B : ISt} {r L0 k : ℕ} (C : ISt) (val : ℤ)
    (hI : ∀ v < k, B.e (L0 + v) = outVal A r v)
    (ha : B.a = A.a) (hv : ∀ x : Fin NV, 14 ≤ x.val → B.v x = A.v x)
    (hCa : C.a = B.a) (hCe : C.e = B.e) (hCv : ∀ x : Fin NV, 14 ≤ x.val → C.v x = B.v x)
    (hval : val = outVal A r k) : OutInv A r L0 (k + 1) (C.sete (L0 + k) val) :=
  tm_out_step hI ha hv (by simp [hCa]) (fun x hx => by simp [hCv x hx])
    (fun j => by simp [hCe]) hval

set_option maxHeartbeats 8000000 in
theorem tm_output_runs {K : ℕ} (A : ISt) (n r L0 : ℕ) (hn : A.v vN = n) (hone : A.v vONE = 1)
    (hr : A.v vR = r) (hl : A.v vL = L0)
    (hpr : ∀ v < n, A.a aPr v = 0 ∨ A.a aPr v = 1) (hx1 : ∀ v < n, A.a aX1 v = 0 ∨ A.a aX1 v = 1)
    (hK : L0 + n + r + 300 + 32 * n ≤ K) :
    IRuns K tmOutput A (n * (300 + 7) + 10) (fun B => ∀ v < n, B.e (L0 + v) = outVal A r v) := by
  unfold tmOutput
  refine (ifor_runs_le 2 3 vN vONE (by decide) (by decide) (by decide) _ n 300 (OutInv A r L0) A hn hone
    (by decide) (by decide) (by omega) ?_ ?_ ?_).mono le_rfl (fun B hB => hB.2.2)
  · intro k B w ⟨ha, hv, he⟩
    refine ⟨⟨ha, fun x hx => ?_, he⟩, ⟨ha, fun x hx => ?_, he⟩⟩
    · have : x ≠ 2 := by intro h; subst h; revert hx; decide
      simp only [ISt.setv_v, if_neg this]; exact hv x hx
    · have : x ≠ 3 := by intro h; subst h; revert hx; decide
      simp only [ISt.setv_v, if_neg this]; exact hv x hx
  · exact ⟨rfl, fun _ _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · intro k hk B ⟨ha, hv, he⟩ hi hc ho
    refine IRuns.mono (wp_ok _ _ B ?_) (by decide) (fun B hB => hB)
    have hk' : (0:ℤ) ≤ k := by positivity
    have hK' : ((L0 + n + r + 300 + 32 * n : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    push_cast at hK'
    have hkn : (k : ℤ) < n := by exact_mod_cast hk
    have ho' : B.v 48 = 1 := ho
    have hr' : B.v 42 = r := by rw [hv 42 (by decide)]; exact hr
    have hl' : B.v 53 = L0 := by rw [hv 53 (by decide)]; exact hl
    have t0 : ((k : ℤ)).toNat = k := Int.toNat_natCast k
    have hpk := hpr k hk
    have hxk := hx1 k hk
    rw [← ha] at hpk hxk
    have hL0k : ((L0 : ℤ) + k).toNat = L0 + k := by omega
    have hfr : ∀ (x : Fin NV), 14 ≤ x.val → x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 ∧ x ≠ 11 ∧
        x ≠ 12 ∧ x ≠ 13 := by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; revert hx; decide)
    have hpv : outVal A r k = if B.a aX3 k = 1 ∨ (B.a aX1 k = 1 ∧ k ≠ r) then 1 else 0 := by
      unfold outVal; rw [ha]; exact if_congr Iff.rfl rfl rfl
    simp (config := {decide := true}) only [tmOutBody, seqs, wp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
      ISt.seta_v, ISt.seta_e, ISt.sete_v, ISt.sete_a, vONE, vR, vL, if_true, if_false, hi, hc, ho', hr', hl',
      Int.reduceToNat, IWin, and_true, t0, aPr, hL0k]
    simp only [aPr] at hpk
    have hb1 : |(1 : ℤ)| ≤ K := by simp; omega
    have hb0 : |(0 : ℤ)| ≤ K := by simp
    have hbL : |(L0 : ℤ) + k| ≤ K := by rw [abs_of_nonneg (by positivity)]; omega
    have hbkr : |(k : ℤ) - r| ≤ K := by rw [abs_le]; constructor <;> omega
    have hbkr' : |(0 : ℤ) - (k - r)| ≤ K := by rw [abs_le]; constructor <;> omega
    have hwin : 0 ≤ (k : ℤ) ∧ 100 + 32 * (k : ℤ) + 32 ≤ K := ⟨hk', by omega⟩
    have hL0k' : 0 ≤ (L0 : ℤ) + k := by positivity
    rcases hpk with hp | hp <;> rcases hxk with hx | hx <;>
      simp only [hp, hx, hb1, hb0, hbL, hbkr, hbkr', hwin, hL0k', true_and, and_true] <;>
      norm_num <;>
      repeat' (first | (refine tm_out_step' _ _ he ha hv rfl rfl (fun x hx => ?_) ?_) |
        (refine And.intro ?_ ?_) | intro _)
    all_goals first
      | omega
      | (obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hfr _ (by assumption)
         simp only [ISt.setv_v, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
             if_neg h7, if_neg h8, if_neg h9])
      | (rw [hpv]; split_ifs with hcond <;> simp_all <;> omega)

end ChenCapacityTerminals.Exact.HV

end


