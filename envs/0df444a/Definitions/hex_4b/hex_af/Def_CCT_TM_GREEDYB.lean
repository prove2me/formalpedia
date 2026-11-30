-- Prove2me | Definitions.hex_4b.hex_af.Def_CCT_TM_GREEDYB
-- name    : CCT_TM_GREEDYB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:01.144682+00:00
-- url     : https://prove2.me/theorems/4baf4a48-30c1-5cfe-b8de-1ae9d85f7e75
-- title:
--   Greedy hitting set with buckets, part 2
-- statement:
--   Second half of the verified greedy hitting-set program: it produces a selection list satisfying the greedy rule of Section 2.2 in time linear in the total group size.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_05.hex_8a.Def_CCT_TM_GREEDYA
import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def grFill (gs gm out s1 : Fin NA) (vm vd : Fin NV) : HS :=
  hfor 6 7 vm vONE (seqs [.aget 13 gs 6,
    hfor 8 9 vd vONE (seqs [.add 12 13 8, .aget 10 gm 12, .aset s1 4 10, .aset out 4 6, .add 4 4 vONE])])

def grConv (out s3 : Fin NA) : HS :=
  hfor 6 7 17 vONE (seqs [.aget 12 s3 6, .ite 12 (.setc 12 0) .skip, .aget 12 out 12, .aset s3 6 12])

def grInit (s1 : Fin NA) (vm : Fin NV) : HS :=
  seqs [.add 15 vN vm, .setc 16 (-1), .setc 13 0,
    hfor 4 5 vN vONE (seqs [.aset s1 4 13]),
    hfor 6 7 vm vONE (seqs [.add 12 vN 6, .aset s1 12 13, .add 12 15 6, .add 12 12 vONE, .aset s1 12 16]),
    .setc 2 0, .setc 1 0, .setc 14 0, .setc 0 0, .sub 0 0 vm]

def grCnt (s1 s2 s4 : Fin NA) : HS :=
  hfor 4 5 vN vONE (seqs [.add 12 4 vONE, .aget 11 s2 12, .aget 7 s2 4, .sub 11 11 7, .aset s1 4 11,
    .setc 7 0, .sub 7 7 11, .ite 7 (grPush s1 s4 4 11) .skip])

def grProg (csr : HS) (gs gm out s1 s2 s3 s4 : Fin NA) (vm vd vc : Fin NV) : HS :=
  seqs [.mul 17 vm vd, .setc 4 0, grFill gs gm out s1 vm vd, csr, grConv out s3, grInit s1 vm,
    grCnt s1 s2 s4, .loop 0 (grMain gs gm out s1 s2 s3 s4 vd), .mov vc 14]

structure GrIn (P : GrP) : Prop where
  nd : [P.gs, P.gm, P.out, P.s1, P.s2, P.s3, P.s4].Nodup
  hvm : 20 ≤ P.vm.val
  hvd : 20 ≤ P.vd.val
  hn : P.A0.v vN = P.n
  hM : P.A0.v P.vm = P.M
  hd : P.A0.v P.vd = P.d
  d1 : 1 ≤ P.d
  hone : P.A0.v vONE = 1
  hgs : ∀ g < P.M, P.A0.a P.gs g = P.start g ∧ P.start g + P.d ≤ P.M * P.d
  hgm : ∀ k < P.M * P.d, P.A0.a P.gm k = P.mem k ∧ P.mem k < P.n
  hdist : ∀ g < P.M, ∀ k1 < P.d, ∀ k2 < P.d, P.mem (P.start g + k1) = P.mem (P.start g + k2) → k1 = k2
  room : 100 + 32 * (4 * P.R + 8) + 64 ≤ P.K

section
variable {P : GrP}

theorem GrIn.nes (h : GrIn P) :
    P.gs ≠ P.gm ∧ P.gs ≠ P.out ∧ P.gs ≠ P.s1 ∧ P.gs ≠ P.s2 ∧ P.gs ≠ P.s3 ∧ P.gs ≠ P.s4 ∧
    P.gm ≠ P.out ∧ P.gm ≠ P.s1 ∧ P.gm ≠ P.s2 ∧ P.gm ≠ P.s3 ∧ P.gm ≠ P.s4 ∧
    P.out ≠ P.s1 ∧ P.out ≠ P.s2 ∧ P.out ≠ P.s3 ∧ P.out ≠ P.s4 ∧
    P.s1 ≠ P.s2 ∧ P.s1 ≠ P.s3 ∧ P.s1 ≠ P.s4 ∧ P.s2 ≠ P.s3 ∧ P.s2 ≠ P.s4 ∧ P.s3 ≠ P.s4 := by
  have := h.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at this
  tauto

theorem GrIn.win (h : GrIn P) (i : ℕ) (hi : i ≤ 4 * P.R + 9) : IWin P.K (i : ℤ) := by
  have := h.room; unfold IWin; omega

theorem GrIn.winz (h : GrIn P) (i : ℤ) (h0 : 0 ≤ i) (hi : i ≤ 4 * P.R + 9) : IWin P.K i := by
  have := h.room; unfold IWin; omega

theorem GrIn.abs (h : GrIn P) (x : ℤ) (h1 : -(4 * (P.R : ℤ) + 9) ≤ x) (h2 : x ≤ 4 * P.R + 9) :
    |x| ≤ (P.K : ℤ) := by
  have := h.room; rw [abs_le]; constructor <;> omega

theorem GrIn.MR (h : GrIn P) : P.M ≤ P.M * P.d := Nat.le_mul_of_pos_right _ h.d1

theorem GrIn.fr_vN (h : GrIn P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v vN = P.n := by
  rw [hf.1 vN (by simp [scratchV, vN, NV])]; exact h.hn

theorem GrIn.fr_one (h : GrIn P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v vONE = 1 := by
  rw [hf.1 vONE (by simp [scratchV, vONE, NV])]; exact h.hone

theorem GrIn.fr_vd (h : GrIn P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v P.vd = P.d := by
  rw [hf.1 P.vd (by simp [scratchV]; have := h.hvd; omega)]; exact h.hd

theorem GrIn.fr_vm (h : GrIn P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v P.vm = P.M := by
  rw [hf.1 P.vm (by simp [scratchV]; have := h.hvm; omega)]; exact h.hM

theorem GrIn.fr_gs (h : GrIn P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) :
    A.a P.gs = P.A0.a P.gs := by
  have := h.nes; exact hf.2.1 P.gs (by simp [GrP.fra]; tauto)

theorem GrIn.fr_gm (h : GrIn P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) :
    A.a P.gm = P.A0.a P.gm := by
  have := h.nes; exact hf.2.1 P.gm (by simp [GrP.fra]; tauto)

theorem GrIn.vd_ne (hc : GrIn P) (x : Fin NV) (hx : x.val < 20) : P.vd ≠ x := by
  intro e; have := hc.hvd; rw [e] at this; omega

theorem GrIn.vm_ne (hc : GrIn P) (x : Fin NV) (hx : x.val < 20) : P.vm ≠ x := by
  intro e; have := hc.hvm; rw [e] at this; omega

theorem gr_fr_setv' {A0 B : ISt} (h : Fr (scratchV 20) P.fra A0 B) (x : Fin NV) (hx : x.val < 20)
    (w : ℤ) : Fr (scratchV 20) P.fra A0 (B.setv x w) := gr_fr_setv h x (gr_mem_frv x hx) w

theorem gr_kf_idx (d g k : ℕ) (start mem : ℕ → ℕ) (hk : k < d) :
    grKf start mem d (g * d + k) = mem (start g + k) ∧ (g * d + k) / d = g := by
  have h1 : (g * d + k) / d = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (g * d + k) % d = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  exact ⟨by simp [grKf, h1, h2], h1⟩

theorem gr_fill (hi : GrIn P) (A : ISt) (hf : Fr (scratchV 20) P.fra P.A0 A)
    (h17 : A.v 17 = P.M * P.d) (h4 : A.v 4 = 0) :
    IRuns P.K (grFill P.gs P.gm P.out P.s1 P.vm P.vd) A (P.M * (P.d * 99 + 47) + 10)
      (fun B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧
        ∀ i < P.M * P.d, B.a P.s1 i = grKf P.start P.mem P.d i ∧ B.a P.out i = ((i / P.d : ℕ) : ℤ)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hi.nes
  have hMd := hi.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  let Inv : ℕ → ISt → Prop := fun g B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧
    B.v 4 = ((g * P.d : ℕ) : ℤ) ∧
    ∀ i < g * P.d, B.a P.s1 i = grKf P.start P.mem P.d i ∧ B.a P.out i = ((i / P.d : ℕ) : ℤ)
  have hcost : P.M * (P.d * 99 + 47) + 10 = P.M * ((30 + (P.d * (92 + 7) + 10 + 0)) + 7) + 10 := by ring
  rw [hcost]
  refine (ifor_runs_le 6 7 P.vm vONE (by decide) (hi.vm_ne 6 (by decide)) (hi.vm_ne 7 (by decide)) _
    P.M _ Inv A (hi.fr_vm hf) (hi.fr_one hf) (by decide) (by decide) (by have := hi.room; omega)
    (fun g B w hB => ?_) ⟨hf, h17, by simp [h4], fun i hi => by simp at hi⟩ (fun g hg B hB hi6 hc7 ho => ?_)).mono
    (le_refl _) (fun B hB => ⟨hB.1, hB.2.1, hB.2.2.2⟩)
  · obtain ⟨a, b, c, d⟩ := hB
    exact ⟨⟨gr_fr_setv' a 6 (by decide) w, by simp [b], by simp [c], d⟩,
      ⟨gr_fr_setv' a 7 (by decide) w, by simp [b], by simp [c], d⟩⟩
  · obtain ⟨hf1, h171, h41, hs1⟩ := hB
    have hsg : B.a P.gs g = P.start g := by rw [hi.fr_gs hf1]; exact (hi.hgs g hg).1
    have hsgd := (hi.hgs g hg).2
    refine IRuns.seqs_cons (c1 := 30) (c2 := P.d * (92 + 7) + 10 + 0)
      (P1 := (· = B.setv 13 (B.a P.gs (B.v 6).toNat)))
      (IRuns.aget 13 P.gs 6 B (by rw [hi6]; exact hi.win _ (by omega))) ?_
    intro B1 e1; subst e1
    set B1 := B.setv 13 (B.a P.gs (B.v 6).toNat) with hB1
    have b113 : B1.v 13 = P.start g := by
      rw [hB1, ISt.setv_v, if_pos rfl, hi6, Int.toNat_natCast, hsg]
    let Inv2 : ℕ → ISt → Prop := fun k B' => Fr (scratchV 20) P.fra P.A0 B' ∧ B'.v 17 = P.M * P.d ∧
      B'.v 13 = P.start g ∧ B'.v 6 = g ∧ B'.v 7 = (g : ℤ) - P.M ∧
      B'.v 4 = ((g * P.d + k : ℕ) : ℤ) ∧
      ∀ i < g * P.d + k, B'.a P.s1 i = grKf P.start P.mem P.d i ∧ B'.a P.out i = ((i / P.d : ℕ) : ℤ)
    refine IRuns.seqs_cons (c1 := P.d * (92 + 7) + 10) (c2 := 0) (P1 := Inv2 P.d)
      (ifor_runs_le 8 9 P.vd vONE (by decide) (hi.vd_ne 8 (by decide)) (hi.vd_ne 9 (by decide)) _
        P.d _ Inv2 B1 (hi.fr_vd (gr_fr_setv' hf1 13 (by decide) _))
        (by rw [hB1, ISt.setv_v, if_neg (by decide)]; exact ho)
        (by decide) (by decide) (by have := hi.room; omega) (fun k B' w hB' => ?_)
        ⟨gr_fr_setv' hf1 13 (by decide) _, by simp [hB1, h171], b113, by simp [hB1, hi6],
          by simp [hB1, hc7], by simp [hB1, h41], fun i hi' => by simp only [hB1, ISt.setv_a]; exact hs1 i (by omega)⟩
        (fun k hk B' hB' hi8 hc9 ho' => ?_)) ?_
    · obtain ⟨a, b, c, d, e, f, g'⟩ := hB'
      exact ⟨⟨gr_fr_setv' a 8 (by decide) w, by simp [b], by simp [c], by simp [d], by simp [e],
        by simp [f], g'⟩, ⟨gr_fr_setv' a 9 (by decide) w, by simp [b], by simp [c], by simp [d],
        by simp [e], by simp [f], g'⟩⟩
    · obtain ⟨hf2, h172, h132, h62, h72, h42, hs2⟩ := hB'
      have hidx : P.start g + k < P.M * P.d := by omega
      have hgm : B'.a P.gm (P.start g + k) = P.mem (P.start g + k) := by
        rw [hi.fr_gm hf2]; exact (hi.hgm _ hidx).1
      have hgk : g * P.d + k < P.M * P.d := by
        have : (g + 1) * P.d ≤ P.M * P.d := Nat.mul_le_mul_right _ hg
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hone' : B'.v 48 = 1 := ho'
      have e1 : ((P.start g : ℤ) + (k : ℤ)).toNat = P.start g + k := by omega
      have e2 : (((g * P.d + k : ℕ) : ℤ)).toNat = g * P.d + k := Int.toNat_natCast _
      obtain ⟨hkf, hdiv⟩ := gr_kf_idx P.d g k P.start P.mem hk
      refine (wp_ok _ _ B' ?_).mono ?_ (fun B'' h => h)
      swap
      · simp only [seqs, wcost]; have := cA_le P.gm; have := cA_le P.s1; have := cA_le P.out; omega
      simp only [seqs, wp]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        try simp only [ISt.setv_v, ISt.seta_v, ISt.setv_a, h132, hi8, h42, hone', vONE,
          Fin.reduceEq, if_true, if_false, e1, e2, hgm]
      · exact hi.abs _ (by omega) (by omega)
      · exact hi.win _ (by omega)
      · exact hi.win _ (by omega)
      · exact hi.win _ (by omega)
      · exact hi.abs _ (by omega) (by omega)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi' => ?_⟩, ?_, ?_, ?_⟩
      · refine gr_fr_setv' (gr_fr_seta (gr_fr_seta (gr_fr_setv' (gr_fr_setv' hf2 12 (by decide) _) 10
          (by decide) _) P.s1 (by simp [GrP.fra]) _ _) P.out (by simp [GrP.fra]) _ _) 4 (by decide) _
      · simp [h172]
      · simp [h132]
      · simp [h62]
      · simp [h72]
      · simp [h42, hone']; push_cast; ring
      · simp only [ISt.setv_a, ISt.seta_a, true_and, e2, n12, n12.symm, false_and, if_false]
        by_cases e : i = g * P.d + k
        · subst e; simp only [if_true, hkf, hdiv]; simp [hgm, h62]
        · rw [if_neg e, if_neg e]; exact hs2 i (by omega)
      · simp [hi8]
      · simp [hc9]
      · simp [hone']
    · intro B2 h2
      refine (IRuns.seqs_nil B2).mono (le_refl _) (fun B3 e3 => ?_)
      subst e3
      obtain ⟨a, b, _, c, d, f, g'⟩ := h2
      refine ⟨⟨a, b, ?_, fun i hi' => g' i (by rw [Nat.add_mul, Nat.one_mul] at hi'; omega)⟩, c, d,
        by rw [hi.fr_one a]⟩
      rw [f]; push_cast; ring

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem gr_pre_succ (kf : ℕ → ℕ) (N c : ℕ) :
    ((List.range N).filter (fun i => kf i < c + 1)).length =
      ((List.range N).filter (fun i => kf i < c)).length + ((List.range N).filter (fun i => kf i = c)).length := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.filter_append, List.length_append,
      List.length_append, List.length_append, ih]
    rcases Nat.lt_trichotomy (kf N) c with h | h | h
    · have h1 : decide (kf N < c + 1) = true := by simp; omega
      have h2 : decide (kf N = c) = false := by simp; omega
      have h3 : decide (kf N < c) = true := by simp; omega
      simp only [List.filter_cons, List.filter_nil, h1, h2, h3, if_true, if_false, List.length_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_nil]; omega
    · have h1 : decide (kf N < c + 1) = true := by simp; omega
      have h2 : decide (kf N = c) = true := by simp; omega
      have h3 : decide (kf N < c) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, h1, h2, h3, if_true, if_false, List.length_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_nil]; omega
    · have h1 : decide (kf N < c + 1) = false := by simp; omega
      have h2 : decide (kf N = c) = false := by simp; omega
      have h3 : decide (kf N < c) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, h1, h2, h3, if_true, if_false, List.length_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_nil]; omega

theorem gr_find (f : ℕ → ℕ) (j : ℕ) : ∀ m, f 0 ≤ j → j < f m → ∃ c < m, f c ≤ j ∧ j < f (c + 1) := by
  intro m
  induction m with
  | zero => intro h1 h2; omega
  | succ m ih =>
    intro h1 h2
    by_cases h : f m ≤ j
    · exact ⟨m, by omega, h, h2⟩
    · obtain ⟨c, hc, hc1, hc2⟩ := ih h1 (by omega)
      exact ⟨c, by omega, hc1, hc2⟩

section CSRData
variable (N n : ℕ) (kf : ℕ → ℕ) (st ord : ℕ → ℤ)
  (hst : ∀ c ≤ n, st c = (((List.range N).filter (fun i => kf i < c)).length : ℤ))
  (hord : ∀ c < n, (List.range' (st c).toNat ((st (c + 1)).toNat - (st c).toNat)).map
      (fun j => (ord j).toNat) = (List.range N).filter (fun i => kf i = c))
  (hkf : ∀ i < N, kf i < n)
include hst hord hkf

theorem gr_ord_lt (j : ℕ) (hj : j < N) : (ord j).toNat < N := by
  let f : ℕ → ℕ := fun c => (st c).toNat
  have hf0 : f 0 = 0 := by simp [f, hst 0 (Nat.zero_le _)]
  have hfn : f n = N := by
    simp only [f, hst n le_rfl, Int.toNat_natCast]
    rw [List.filter_eq_self.2 (fun i hi => by simpa using hkf i (List.mem_range.1 hi))]
    simp
  obtain ⟨c, hc, hc1, hc2⟩ := gr_find f j n (by omega) (by omega)
  have hm : (ord j).toNat ∈ (List.range' (st c).toNat ((st (c + 1)).toNat - (st c).toNat)).map
      (fun j => (ord j).toNat) := List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨hc1, by simp [f] at hc2; omega⟩, rfl⟩
  rw [hord c hc] at hm
  exact List.mem_range.1 (List.mem_filter.1 hm).1

end CSRData

section HS
variable (start mem : ℕ → ℕ) (d M n : ℕ) (st ord S3 : ℕ → ℤ)
  (hd1 : 1 ≤ d)
  (hdist : ∀ g < M, ∀ k1 < d, ∀ k2 < d, mem (start g + k1) = mem (start g + k2) → k1 = k2)
  (hst : ∀ c ≤ n, st c =
    (((List.range (M * d)).filter (fun i => grKf start mem d i < c)).length : ℤ))
  (hord : ∀ c < n, (List.range' (st c).toNat ((st (c + 1)).toNat - (st c).toNat)).map
      (fun j => (ord j).toNat) = (List.range (M * d)).filter (fun i => grKf start mem d i = c))
  (hS3 : ∀ j < M * d, S3 j = (((ord j).toNat / d : ℕ) : ℤ))
include hd1 hdist hst hord hS3

theorem gr_hS (c : ℕ) (hc : c < n) : ∃ s : ℕ, st c = s ∧ st (c + 1) = s + (grGl start mem d M c).length ∧
    s + (grGl start mem d M c).length ≤ M * d ∧
    ∀ i < (grGl start mem d M c).length, S3 (s + i) = ((grGl start mem d M c).getD i 0 : ℤ) := by
  have hIL := gr_inc_list start mem d c hd1 M hdist
  have hlen : ((List.range (M * d)).filter (fun i => grKf start mem d i = c)).length =
      (grGl start mem d M c).length := by rw [← hIL, List.length_map]
  have h1 := gr_pre_succ (grKf start mem d) (M * d) c
  have hle : ((List.range (M * d)).filter (fun i => grKf start mem d i < c + 1)).length ≤ M * d :=
    (List.length_filter_le _ _).trans (by simp)
  refine ⟨((List.range (M * d)).filter (fun i => grKf start mem d i < c)).length, hst c hc.le, ?_, ?_, ?_⟩
  · rw [hst (c + 1) hc, h1, hlen]; push_cast; ring
  · omega
  · intro i hi
    have e := hord c hc
    rw [hst c hc.le, hst (c + 1) hc, Int.toNat_natCast, Int.toNat_natCast, h1, hlen,
      Nat.add_sub_cancel_left] at e
    have e2 := congrArg (List.map (· / d)) e
    rw [hIL, List.map_map] at e2
    have hi' : i < ((List.range' ((List.range (M * d)).filter (fun i => grKf start mem d i < c)).length
        (grGl start mem d M c).length).map ((fun x => x / d) ∘ fun j => (ord j).toNat)).length := by
      simpa using hi
    rw [List.getD_eq_getElem _ _ hi, ← List.getElem_of_eq e2 hi', List.getElem_map, List.getElem_range']
    simp only [Function.comp]
    rw [hS3 _ (by omega)]
    simp

theorem gr_hdeg : ∑ u ∈ Finset.range n, (grGl start mem d M u).length ≤ M * d := by
  have key : ∀ m ≤ n, ((st m).toNat : ℕ) = ∑ u ∈ Finset.range m, (grGl start mem d M u).length := by
    intro m
    induction m with
    | zero => intro _; simp [hst 0 (Nat.zero_le _)]
    | succ m ih =>
      intro hm
      obtain ⟨s, hs0, hs1, _, _⟩ := gr_hS start mem d M n st ord S3 hd1 hdist hst hord hS3 m (by omega)
      rw [Finset.sum_range_succ, ← ih (by omega), hs1, hs0]
      omega
  rw [← key n le_rfl, hst n le_rfl, Int.toNat_natCast]
  exact (List.length_filter_le _ _).trans (by simp)

end HS

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {P : GrP}

theorem gr_conv (hi : GrIn P) (A : ISt) (hf : Fr (scratchV 20) P.fra P.A0 A)
    (h17 : A.v 17 = P.M * P.d) (hout : ∀ i < P.M * P.d, A.a P.out i = ((i / P.d : ℕ) : ℤ))
    (hord : ∀ j < P.M * P.d, (A.a P.s3 j).toNat < P.M * P.d) :
    IRuns P.K (grConv P.out P.s3) A (P.M * P.d * (97 + 7) + 10)
      (fun B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧ B.a P.s2 = A.a P.s2 ∧
        B.a P.out = A.a P.out ∧ ∀ j < P.M * P.d, B.a P.s3 j = (((A.a P.s3 j).toNat / P.d : ℕ) : ℤ)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hi.nes
  have hMd := hi.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  let Inv : ℕ → ISt → Prop := fun j B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧
    B.a P.s2 = A.a P.s2 ∧ B.a P.out = A.a P.out ∧
    (∀ i < j, B.a P.s3 i = (((A.a P.s3 i).toNat / P.d : ℕ) : ℤ)) ∧ (∀ i, j ≤ i → B.a P.s3 i = A.a P.s3 i)
  refine (ifor_runs_le 6 7 17 vONE (by decide) (by decide) (by decide) _ (P.M * P.d) 97 Inv A h17
    (hi.fr_one hf) (by decide) (by decide) (by have := hi.room; omega) (fun k B w hB => ?_)
    ⟨hf, h17, rfl, rfl, fun i hi => by omega, fun i _ => rfl⟩ (fun j hj B hB h6 h7 ho => ?_)).mono
    (le_refl _) (fun B hB => ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1⟩)
  · obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨⟨gr_fr_setv' a 6 (by decide) w, by simp [b], c, d, e, f⟩,
      ⟨gr_fr_setv' a 7 (by decide) w, by simp [b], c, d, e, f⟩⟩
  · obtain ⟨hf1, h171, hs2, hout1, hlo, hhi⟩ := hB
    have hwin := hi.win j (by omega)
    have hv := hord j hj
    have hone' : B.v 48 = 1 := ho
    have hval : B.a P.out (A.a P.s3 j).toNat = (((A.a P.s3 j).toNat / P.d : ℕ) : ℤ) := by
      rw [hout1]; exact hout _ hv
    have key : ∀ B4 : ISt, Fr (scratchV 20) P.fra P.A0 B4 → (∀ z : Fin NV, z ≠ 12 → B4.v z = B.v z) →
        (∀ t, t ≠ P.s3 → B4.a t = B.a t) →
        (∀ i, B4.a P.s3 i = if i = j then (((A.a P.s3 j).toNat / P.d : ℕ) : ℤ) else B.a P.s3 i) →
        (Inv (j + 1) B4 ∧ B4.v 6 = j ∧ B4.v 7 = (j : ℤ) - (P.M * P.d : ℕ) ∧ B4.v vONE = 1) := by
      intro B4 a b c d
      refine ⟨⟨a, by rw [b 17 (by decide)]; exact h171, by rw [c _ n19]; exact hs2,
        by rw [c _ n14]; exact hout1, fun i hi' => ?_, fun i hi' => ?_⟩, by rw [b 6 (by decide)]; exact h6,
        by rw [b 7 (by decide)]; exact h7, by rw [b vONE (by decide)]; exact ho⟩
      · rw [d]; by_cases e : i = j
        · rw [if_pos e, e]
        · rw [if_neg e]; exact hlo i (by omega)
      · rw [d, if_neg (by omega)]; exact hhi i (by omega)
    have h6' : B.v 6 = ((j : ℕ) : ℤ) := h6
    refine grPR_to_runs (grPR_seqs_cons (grPR_of_runs (IRuns.aget 12 P.s3 6 B (by rw [h6]; exact hwin))
      (fun B1 t1 e1 ht1 => ?_)))
    subst e1
    have b112 : (B.setv 12 (B.a P.s3 (B.v 6).toNat)).v 12 = A.a P.s3 j := by
      rw [ISt.setv_v, if_pos rfl, h6, Int.toNat_natCast, hhi j le_rfl]
    have hK0 : |(0 : ℤ)| ≤ (P.K : ℤ) := by simp
    refine grPR_seqs_cons (grPR_ite (fun hn => grPR_of_runs (IRuns.setc 12 0 _ hK0)
      (fun B2 t2 e2 ht2 => ?_)) (fun hn => grPR_skip ?_))
    · subst e2
      rw [b112] at hn
      have e0 : (A.a P.s3 j).toNat = 0 := by omega
      refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 12 P.out 12 _ (by
        simp only [ISt.setv_v, ↓reduceIte]; exact hi.winz 0 le_rfl (by omega))) (fun B3 t3 e3 ht3 => ?_))
      subst e3
      refine grPR_seqs_cons (grPR_of_runs (IRuns.aset P.s3 6 12 _ (by
        simp only [ISt.setv_v, Fin.reduceEq, if_false, h6]; exact hwin))
        (fun B4 t4 e4 ht4 => grPR_seqs_nil ?_))
      subst e4
      refine ⟨key _ ?_ (fun z hz => ?_) (fun t ht => ?_) (fun i => ?_), ?_⟩
      · exact gr_fr_seta (gr_fr_setv' (gr_fr_setv' (gr_fr_setv' hf1 12 (by decide) _) 12 (by decide) _)
          12 (by decide) _) P.s3 (by simp [GrP.fra]) _ _
      · simp [hz]
      · simp [ht]
      · simp only [ISt.seta_a, ISt.setv_a, ISt.setv_v, Fin.reduceEq, if_false, if_true, true_and, h6',
          Int.toNat_natCast, Int.toNat_zero]
        rw [← e0, hval]
      · have := cA_le P.s3; have := cA_le P.out; rw [cC_0] at ht2; omega
    · rw [b112] at hn
      refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 12 P.out 12 _ (by
        rw [b112]; exact hi.winz _ (by omega) (by omega))) (fun B3 t3 e3 ht3 => ?_))
      subst e3
      refine grPR_seqs_cons (grPR_of_runs (IRuns.aset P.s3 6 12 _ (by
        simp only [ISt.setv_v, Fin.reduceEq, if_false, h6]; exact hwin))
        (fun B4 t4 e4 ht4 => grPR_seqs_nil ?_))
      subst e4
      refine ⟨key _ ?_ (fun z hz => ?_) (fun t ht => ?_) (fun i => ?_), ?_⟩
      · exact gr_fr_seta (gr_fr_setv' (gr_fr_setv' hf1 12 (by decide) _) 12 (by decide) _)
          P.s3 (by simp [GrP.fra]) _ _
      · simp [hz]
      · simp [ht]
      · simp only [ISt.seta_a, ISt.setv_a, ISt.setv_v, Fin.reduceEq, if_false, if_true, true_and, h6',
          Int.toNat_natCast]
        rw [hhi j le_rfl, hval]
      · have := cA_le P.s3; have := cA_le P.out; omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {P : GrP}

theorem gr_cCm1 : cC (-1) = 6 := by decide

set_option maxHeartbeats 1000000 in
theorem gr_init (hi : GrIn P) (A : ISt) (hf : Fr (scratchV 20) P.fra P.A0 A)
    (h17 : A.v 17 = P.M * P.d) :
    IRuns P.K (grInit P.s1 P.vm) A (37 * P.n + 70 * P.M + 60)
      (fun B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧ B.v 15 = P.n + P.M ∧
        B.v 16 = -1 ∧ B.v 2 = 0 ∧ B.v 1 = 0 ∧ B.v 14 = 0 ∧ B.v 0 = -(P.M : ℤ) ∧
        (∀ u < P.n, B.a P.s1 u = 0) ∧ (∀ g < P.M, B.a P.s1 (P.n + g) = 0) ∧
        (∀ c, 1 ≤ c → c ≤ P.M → B.a P.s1 (P.n + P.M + c) = -1) ∧
        ∀ t, t ≠ P.s1 → B.a t = A.a t) := by
  have hMd := hi.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hroom := hi.room
  have hn := hi.fr_vN hf
  have hm := hi.fr_vm hf
  have hone := hi.fr_one hf
  have hK1 : |(-1 : ℤ)| ≤ (P.K : ℤ) := by simp; omega
  have hK0 : |(0 : ℤ)| ≤ (P.K : ℤ) := by simp
  unfold grInit
  refine grPR_to_runs (grPR_seqs_cons (grPR_of_runs (IRuns.add 15 vN P.vm A
    (by rw [hn, hm]; exact hi.abs _ (by omega) (by omega))) (fun B1 t1 e1 ht1 => ?_)))
  subst e1
  refine grPR_seqs_cons (grPR_of_runs (IRuns.setc 16 (-1) _ hK1) (fun B2 t2 e2 ht2 => ?_))
  subst e2
  refine grPR_seqs_cons (grPR_of_runs (IRuns.setc 13 0 _ hK0) (fun B3 t3 e3 ht3 => ?_))
  subst e3
  set B3 := ((A.setv 15 (A.v vN + A.v P.vm)).setv 16 (-1)).setv 13 0 with hB3
  have f3 : Fr (scratchV 20) P.fra P.A0 B3 :=
    gr_fr_setv' (gr_fr_setv' (gr_fr_setv' hf 15 (by decide) _) 16 (by decide) _) 13 (by decide) _
  have hvm20 := hi.hvm
  have hm3 : B3.v P.vm = P.M := hi.fr_vm f3
  have hn3 : B3.v vN = P.n := hi.fr_vN f3
  have ho3 : B3.v vONE = 1 := hi.fr_one f3
  have h173 : B3.v 17 = P.M * P.d := by simp [hB3, h17]
  have h153 : B3.v 15 = P.n + P.M := by simp [hB3, hn, hm]
  have h163 : B3.v 16 = -1 := by simp [hB3]
  have h133 : B3.v 13 = 0 := by simp [hB3]
  let Inv1 : ℕ → ISt → Prop := fun k B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧
    B.v 15 = P.n + P.M ∧ B.v 16 = -1 ∧ B.v 13 = 0 ∧ (∀ u < k, B.a P.s1 u = 0) ∧
    ∀ t, t ≠ P.s1 → B.a t = A.a t
  refine grPR_seqs_cons (grPR_of_runs (ifor_runs_le 4 5 vN vONE (by decide) (by decide) (by decide) _
    P.n 30 Inv1 B3 hn3 ho3 (by decide) (by decide) (by omega) (fun k B w hB => ?_)
    ⟨f3, h173, h153, h163, h133, fun u hu => by omega, fun t _ => by simp [hB3]⟩
    (fun k hk B hB h4 h5 ho => ?_)) (fun B4 t4 hB4 ht4 => ?_))
  · obtain ⟨a, b, c, d, e, f, g⟩ := hB
    exact ⟨⟨gr_fr_setv' a 4 (by decide) w, by simp [b], by simp [c], by simp [d], by simp [e], f, g⟩,
      ⟨gr_fr_setv' a 5 (by decide) w, by simp [b], by simp [c], by simp [d], by simp [e], f, g⟩⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hB
    refine grPR_to_runs (grPR_seqs_cons (grPR_of_runs (IRuns.aset P.s1 4 13 B
      (by rw [h4]; exact hi.win _ (by omega))) (fun B' t' e' ht' => grPR_seqs_nil ?_)))
    subst e'
    refine ⟨⟨⟨gr_fr_seta a P.s1 (by simp [GrP.fra]) _ _, by simp [b], by simp [c], by simp [d],
      by simp [e], fun u hu => ?_, fun t ht => ?_⟩, by simp [h4], by simp [h5], by simp [ho]⟩, by omega⟩
    · simp only [ISt.seta_a, true_and, h4, Int.toNat_natCast, e]
      by_cases hu' : u = k
      · simp [hu']
      · rw [if_neg hu']; exact f u (by omega)
    · funext l; simp only [ISt.seta_a, ht, false_and, if_false]; exact congrFun (g t ht) l
  obtain ⟨f4, h174, h154, h164, h134, hz4, ha4⟩ := hB4
  let Inv2 : ℕ → ISt → Prop := fun k B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧
    B.v 15 = P.n + P.M ∧ B.v 16 = -1 ∧ B.v 13 = 0 ∧ (∀ u < P.n, B.a P.s1 u = 0) ∧
    (∀ g < k, B.a P.s1 (P.n + g) = 0 ∧ B.a P.s1 (P.n + P.M + (g + 1)) = -1) ∧
    ∀ t, t ≠ P.s1 → B.a t = A.a t
  refine grPR_seqs_cons (grPR_of_runs (ifor_runs_le 6 7 P.vm vONE (by decide)
    (hi.vm_ne 6 (by decide)) (hi.vm_ne 7 (by decide)) _
    P.M 63 Inv2 B4 (hi.fr_vm f4) (hi.fr_one f4) (by decide) (by decide) (by omega) (fun k B w hB => ?_)
    ⟨f4, h174, h154, h164, h134, hz4, fun g hg => by omega, ha4⟩
    (fun k hk B hB h6 h7 ho => ?_)) (fun B5 t5 hB5 ht5 => ?_))
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := hB
    exact ⟨⟨gr_fr_setv' a 6 (by decide) w, by simp [b], by simp [c], by simp [d], by simp [e], f, g, h⟩,
      ⟨gr_fr_setv' a 7 (by decide) w, by simp [b], by simp [c], by simp [d], by simp [e], f, g, h⟩⟩
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := hB
    have hnB := hi.fr_vN a
    have hnB' : B.v 40 = P.n := hnB
    have hone' : B.v 48 = 1 := ho
    have e1 : ((P.n : ℤ) + (k : ℤ)).toNat = P.n + k := by omega
    have e2 : ((P.n : ℤ) + P.M + k + 1).toNat = P.n + P.M + (k + 1) := by omega
    refine (wp_ok _ _ B ?_).mono ?_ (fun B'' h => h)
    swap
    · simp only [seqs, wcost]; have := cA_le P.s1; omega
    simp only [seqs, wp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [ISt.setv_v, ISt.seta_v, ISt.setv_a, h6, hnB', c, hone', vONE, vN,
        Fin.reduceEq, if_true, if_false]
    · exact hi.abs _ (by omega) (by omega)
    · exact hi.win _ (by omega)
    · exact hi.abs _ (by omega) (by omega)
    · exact hi.abs _ (by omega) (by omega)
    · exact hi.winz _ (by omega) (by omega)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun g' hg' => ?_, fun t ht => ?_⟩, ?_, ?_, ?_⟩
    · exact gr_fr_seta (gr_fr_setv' (gr_fr_setv' (gr_fr_seta (gr_fr_setv' a 12 (by decide) _) P.s1
        (by simp [GrP.fra]) _ _) 12 (by decide) _) 12 (by decide) _) P.s1 (by simp [GrP.fra]) _ _
    · simp [b]
    · simp [c]
    · simp [d]
    · simp [e]
    · simp only [ISt.seta_a, ISt.setv_a, true_and, e1, e2]
      rw [if_neg (show u ≠ P.n + P.M + (k + 1) by omega), if_neg (show u ≠ P.n + k by omega)]
      exact f u hu
    · simp only [ISt.seta_a, ISt.setv_a, true_and, e1, e2]
      by_cases hk' : g' = k
      · subst hk'
        refine ⟨?_, by rw [if_pos rfl, d]⟩
        rw [if_neg (show P.n + g' ≠ P.n + P.M + (g' + 1) by omega), if_pos rfl, e]
      · refine ⟨?_, ?_⟩
        · rw [if_neg (show P.n + g' ≠ P.n + P.M + (k + 1) by omega),
            if_neg (show P.n + g' ≠ P.n + k by omega)]; exact (g g' (by omega)).1
        · rw [if_neg (show P.n + P.M + (g' + 1) ≠ P.n + P.M + (k + 1) by omega),
            if_neg (show P.n + P.M + (g' + 1) ≠ P.n + k by omega)]; exact (g g' (by omega)).2
    · funext l; simp only [ISt.seta_a, ISt.setv_a, ht, false_and, if_false]; exact congrFun (h t ht) l
    · simp [h6]
    · simp [h7]
    · simp [hone']
  obtain ⟨f5, h175, h155, h165, h135, hz5, hg5, ha5⟩ := hB5
  let Post : ISt → Prop := fun B => Fr (scratchV 20) P.fra P.A0 B ∧ B.v 17 = P.M * P.d ∧
    B.v 15 = P.n + P.M ∧ B.v 16 = -1 ∧ B.v 2 = 0 ∧ B.v 1 = 0 ∧ B.v 14 = 0 ∧ B.v 0 = -(P.M : ℤ) ∧
    (∀ u < P.n, B.a P.s1 u = 0) ∧ (∀ g < P.M, B.a P.s1 (P.n + g) = 0) ∧
    (∀ c, 1 ≤ c → c ≤ P.M → B.a P.s1 (P.n + P.M + c) = -1) ∧ ∀ t, t ≠ P.s1 → B.a t = A.a t
  refine grPR_wp (P := Post) ?_ (fun B6 t6 hB6 ht6 => ⟨hB6, ?_⟩)
  swap
  · simp only [seqs, wcost, cC_0] at ht6
    rw [gr_cCm1] at ht2; rw [cC_0] at ht3
    omega
  have hm5 := hi.fr_vm f5
  simp only [seqs, wp]
  refine ⟨hK0, hK0, hK0, hK0, ?_, ?_⟩
  · simp only [ISt.setv_v, Fin.reduceEq, if_true, if_false, hm5]
    exact hi.abs _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hz5, fun g hg => (hg5 g hg).1, fun c hc1 hc2 => ?_, ha5⟩
  · exact gr_fr_setv' (gr_fr_setv' (gr_fr_setv' (gr_fr_setv' (gr_fr_setv' f5 2 (by decide) _) 1
      (by decide) _) 14 (by decide) _) 0 (by decide) _) 0 (by decide) _
  · simp [h175]
  · simp [h155]
  · simp [h165]
  · simp
  · simp
  · simp
  · simp [hi.vm_ne 0 (by decide), hi.vm_ne 14 (by decide), hi.vm_ne 1 (by decide), hi.vm_ne 2 (by decide), hm5]
  · have := (hg5 (c - 1) (by omega)).2
    rwa [show c - 1 + 1 = c by omega] at this

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {P : GrP}

theorem gr_core_set (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (x : ℕ) (hx : x < P.n) (w : ℕ) (hw : w ≤ cur) (B : ISt)
    (hv : ∀ z : Fin NV, (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ 20 ≤ z.val) → B.v z = A.v z)
    (ha : ∀ t, t ≠ P.s1 → B.a t = A.a t)
    (hs1 : ∀ i, B.a P.s1 i = if i = x then (w : ℤ) else A.a P.s1 i)
    (he : B.e = A.e) :
    GrCore P B C (Function.update cnt x w) cur (fun y => ex y ∨ y = x) top L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hs4 : B.a P.s4 = A.a P.s4 := ha _ n18.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, co.csub, ?_, ?_, ?_, co.curM, ?_, ?_, co.tpb, ?_, co.lt, ?_, ?_,
    co.lvle⟩
  · refine ⟨fun z hz => ?_, fun t ht => ?_, ?_⟩
    · rw [hv z (by right; right; right; right; right; right; simp [scratchV] at hz; omega)]
      exact co.fr.1 z hz
    · simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      rw [ha t ht.2.1]; exact co.fr.2.1 t (by simp [GrP.fra]; tauto)
    · rw [he]; exact co.fr.2.2
  · rw [hv 17 (by simp)]; exact co.md
  · rw [hv 15 (by simp)]; exact co.oh
  · rw [hv 16 (by simp)]; exact co.mo
  · rw [ha _ n16.symm]; exact co.s2
  · rw [ha _ n17.symm]; exact co.s3
  · intro g hg; rw [hs1, if_neg (by omega)]; exact co.cov g hg
  · intro u hu; rw [hs1]
    by_cases e : u = x
    · subst e; rw [if_pos rfl, Function.update_self]
    · rw [if_neg e, Function.update_of_ne e]; exact co.ct u hu
  · rw [hv 0 (by simp)]; exact co.ncur
  · intro u hu
    by_cases e : u = x
    · subst e; rw [Function.update_self]; exact hw
    · rw [Function.update_of_ne e]; exact co.cle u hu
  · rw [hv 2 (by simp)]; exact co.tp
  · intro c hc1 hc2; rw [hs4]
    have : B.a P.s1 (P.n + P.M + c) = A.a P.s1 (P.n + P.M + c) := by rw [hs1, if_neg (by omega)]
    rw [this]; exact co.chn c hc1 hc2
  · intro y hy hpos
    by_cases e : y = x
    · right; right; exact e
    · rw [Function.update_of_ne e] at hpos ⊢
      rcases co.bkt y hy hpos with h | h
      · left; exact h
      · right; left; exact h
  · rw [hv 1 (by simp)]; exact co.lv

theorem gr_cnt_upd (f : ℕ → ℕ) (k : ℕ) :
    Function.update (fun y => if y < k then f y else 0) k (f k) = fun y => if y < k + 1 then f y else 0 := by
  funext y
  by_cases e : y = k
  · subst e; simp
  · rw [Function.update_of_ne e]
    by_cases h : y < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem gr_cnt_upd' (k : ℕ) :
    Function.update (fun y => if y < k then (P.Gl y).length else 0) k (P.Gl k).length =
      fun y => if y < k + 1 then (P.Gl y).length else 0 := gr_cnt_upd (fun y => (P.Gl y).length) k

set_option maxHeartbeats 1000000 in
theorem gr_cnt (hc : GrCtx P) (B : ISt) (hf : Fr (scratchV 20) P.fra P.A0 B)
    (h17 : B.v 17 = P.M * P.d) (h15 : B.v 15 = P.n + P.M) (h16 : B.v 16 = -1) (h2 : B.v 2 = 0)
    (h1 : B.v 1 = 0) (h0 : B.v 0 = -(P.M : ℤ)) (hz : ∀ u < P.n, B.a P.s1 u = 0)
    (hcov : ∀ g < P.M, B.a P.s1 (P.n + g) = 0)
    (hhd : ∀ c, 1 ≤ c → c ≤ P.M → B.a P.s1 (P.n + P.M + c) = -1)
    (hs2 : B.a P.s2 = P.S2) (hs3 : B.a P.s3 = P.S3) :
    IRuns P.K (grCnt P.s1 P.s2 P.s4) B (P.n * (221 + 7) + 10)
      (fun B' => ∃ top L, GrCore P B' ∅ (fun y => if y < P.n then (P.Gl y).length else 0) P.M
        (fun _ => False) top L ∧ top ≤ P.n ∧ B'.v 14 = B.v 14 ∧ B'.a P.out = B.a P.out) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hc.nes
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hroom := hc.room
  let Inv : ℕ → ISt → Prop := fun k B' => ∃ top L, GrCore P B' ∅
    (fun y => if y < k then (P.Gl y).length else 0) P.M (fun _ => False) top L ∧ top ≤ k ∧
    B'.v 14 = B.v 14 ∧ B'.a P.out = B.a P.out
  have co0 : GrCore P B ∅ (fun y => if y < 0 then (P.Gl y).length else 0) P.M (fun _ => False) 0
      (fun _ => []) := by
    refine ⟨hf, h17, h15, h16, hs2, hs3, by simp, fun g hg => by simp [hcov g hg], fun u hu => by
      simp [hz u hu], h0, le_rfl, fun u _ => by simp, h2, by omega, fun c hc1 hc2 => ?_,
      fun c x hx => by simp at hx, fun u _ hu => by simp at hu, by simp [h1], by simp⟩
    rw [hhd c hc1 hc2]; exact grChn.nil
  refine ifor_runs_le 4 5 vN vONE (by decide) (by decide) (by decide) _ P.n 221 Inv B (hc.fr_vN hf)
    (hc.fr_one hf) (by decide) (by decide) (by omega) (fun k B' w hB' => ?_) ⟨0, fun _ => [], co0,
      le_rfl, rfl, rfl⟩ (fun k hk B' hB' h4 h5 ho => ?_) |>.mono le_rfl (fun B' h => h)
  · obtain ⟨top, L, co, a, b, c⟩ := hB'
    exact ⟨⟨top, L, gr_core_setv hc co 4 (by decide) w, a, by simp [b], c⟩,
      ⟨top, L, gr_core_setv hc co 5 (by decide) w, a, by simp [b], c⟩⟩
  obtain ⟨top, L, co, htk, h14, hout⟩ := hB'
  obtain ⟨s, hs0, hs1, hsl, _⟩ := hc.hS k hk
  have hlen := gr_Gl_len_le P.start P.mem P.d P.M k
  have hlen' : (P.Gl k).length ≤ P.M := hlen
  have hone' : B'.v 48 = 1 := ho
  have hs2' := co.s2
  have hfr := co.fr
  refine grPR_to_runs (grPR_seqs_cons (grPR_of_runs (IRuns.add 12 4 vONE B'
    (by rw [h4, ho]; exact hc.abs _ (by omega) (by omega))) (fun B1 t1 e1 ht1 => ?_)))
  subst e1
  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 11 P.s2 12 _
    (by simp only [ISt.setv_v, ↓reduceIte, h4, hone']; exact hc.winz _ (by omega) (by omega)))
    (fun B2 t2 e2 ht2 => ?_))
  subst e2
  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 7 P.s2 4 _
    (by simp only [ISt.setv_v, Fin.reduceEq, if_false, h4]; exact hc.win _ (by omega)))
    (fun B3 t3 e3 ht3 => ?_))
  subst e3
  have e1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have hS2k1 : P.S2 (k + 1) = ((s + (P.Gl k).length : ℕ) : ℤ) := hs1
  refine grPR_seqs_cons (grPR_of_runs (IRuns.sub 11 11 7 _
    (by simp only [ISt.setv_v, ISt.setv_a, Fin.reduceEq, if_false, if_true, h4, hone', ho, e1, hs2',
          Int.toNat_natCast, hs0, hS2k1]
        exact hc.abs _ (by push_cast; omega) (by push_cast; omega)))
    (fun B4 t4 e4 ht4 => ?_))
  subst e4
  refine grPR_seqs_cons (grPR_of_runs (IRuns.aset P.s1 4 11 _
    (by simp only [ISt.setv_v, Fin.reduceEq, if_false, h4]; exact hc.win _ (by omega)))
    (fun B5 t5 e5 ht5 => ?_))
  subst e5
  have hK0 : |(0 : ℤ)| ≤ (P.K : ℤ) := by simp
  refine grPR_seqs_cons (grPR_of_runs (IRuns.setc 7 0 _ hK0) (fun B6 t6 e6 ht6 => ?_))
  subst e6
  refine grPR_seqs_cons (grPR_of_runs (IRuns.sub 7 7 11 _
    (by simp only [ISt.setv_v, ISt.seta_v, ISt.setv_a, Fin.reduceEq, if_false, if_true, h4, hone', ho, e1,
          hs2', Int.toNat_natCast, hs0, hS2k1]
        exact hc.abs _ (by push_cast; omega) (by push_cast; omega)))
    (fun B7 t7 e7 ht7 => ?_))
  subst e7
  set B7 := ((((((B'.setv 12 (B'.v 4 + B'.v vONE)).setv 11
    ((B'.setv 12 (B'.v 4 + B'.v vONE)).a P.s2 ((B'.setv 12 (B'.v 4 + B'.v vONE)).v 12).toNat)).setv 7 _).setv 11 _).seta
    P.s1 _ _).setv 7 0).setv 7 _ with hB7
  have hv7 : ∀ z : Fin NV, z ≠ 12 → z ≠ 11 → z ≠ 7 → B7.v z = B'.v z := by
    intro z a b c; rw [hB7]; simp [a, b, c]
  have hlv : P.S2 (k + 1) - P.S2 k = (((P.Gl k).length : ℕ) : ℤ) := by rw [hS2k1, hs0]; push_cast; ring
  have h711 : B7.v 11 = (((P.Gl k).length : ℕ) : ℤ) := by
    rw [hB7]; simp [h4, ho, e1, hs2', hlv]
  have h77 : B7.v 7 = -(((P.Gl k).length : ℕ) : ℤ) := by
    rw [hB7]; simp [h4, ho, e1, hs2', hlv]
  have ha7 : ∀ t, t ≠ P.s1 → B7.a t = B'.a t := by
    intro t ht; funext l; rw [hB7]; simp [ht]
  have hs17 : ∀ i, B7.a P.s1 i = if i = k then (((P.Gl k).length : ℕ) : ℤ) else B'.a P.s1 i := by
    intro i; rw [hB7]; simp [h4, ho, e1, hs2', hlv]
  have he7 : B7.e = B'.e := by rw [hB7]; simp
  have hzz : ∀ z : Fin NV, (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ 20 ≤ z.val) →
      z ≠ 12 ∧ z ≠ 11 ∧ z ≠ 7 := by
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals first | decide | (refine ⟨?_, ?_, ?_⟩ <;> (intro e; subst e; exact absurd h (by decide)))
  have co7 := gr_core_set hc co k hk (P.Gl k).length (by simpa using hlen') B7
    (fun z hz => hv7 z (hzz z hz).1 (hzz z hz).2.1 (hzz z hz).2.2)
    ha7 hs17 he7
  rw [gr_cnt_upd'] at co7
  have h47 : B7.v 4 = k := by rw [hv7 4 (by decide) (by decide) (by decide)]; exact h4
  have h57 : B7.v 5 = (k : ℤ) - P.n := by rw [hv7 5 (by decide) (by decide) (by decide)]; exact h5
  have ho7 : B7.v vONE = 1 := by rw [hv7 vONE (by decide) (by decide) (by decide)]; exact ho
  have h147 : B7.v 14 = B.v 14 := by rw [hv7 14 (by decide) (by decide) (by decide)]; exact h14
  have hout7 : B7.a P.out = B.a P.out := by rw [ha7 _ n12]; exact hout
  refine grPR_seqs_cons (grPR_ite (fun hn => ?_) (fun hn => grPR_skip ?_))
  · rw [h77] at hn
    refine grPR_of_runs (gr_push (ex₂ := fun _ => False) hc co7 4 11 (by decide) (by decide) (by decide) k hk
      h47 (by rw [h711]; simp) (by simp; omega) (by have := co.tpb; omega)
      (fun y hy => by rcases hy with h | h <;> simp_all)) (fun B8 t8 hB8 ht8 => grPR_seqs_nil ?_)
    obtain ⟨co8, hv8, ho8⟩ := hB8
    have f8 : ∀ z : Fin NV, z.val = 14 ∨ z.val = 4 ∨ z.val = 5 ∨ z.val = 48 → B8.v z = B7.v z := by
      intro z hz
      apply hv8 <;> (intro e; subst e; exact absurd hz (by decide))
    refine ⟨⟨⟨top + 1, _, co8, by omega, ?_, by rw [ho8]; exact hout7⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [f8 14 (by simp)]; exact h147
    · rw [f8 4 (by simp)]; exact h47
    · rw [f8 5 (by simp)]; exact h57
    · rw [f8 vONE (by simp [vONE])]; exact ho7
    rw [cC_0] at ht6; have := cA_le P.s2; have := cA_le P.s1; omega
  · rw [h77] at hn
    have hl0 : (P.Gl k).length = 0 := by omega
    refine grPR_seqs_nil ⟨⟨⟨top, L, gr_core_drop co7 (by simp [hl0]), by omega, h147, hout7⟩, h47, h57, ho7⟩, ?_⟩
    rw [cC_0] at ht6; have := cA_le P.s2; have := cA_le P.s1; omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {P : GrP}

theorem gr_U_pos_of (C : Finset ℕ) (g u : ℕ) (hg : g < P.M) (hgC : g ∉ C) (hu : u ∈ P.S g) :
    0 < P.U C u := by
  unfold GrP.U grU
  exact Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_range.2 hg, hgC, hu⟩⟩

theorem gr_final (hc : GrCtx P) (B : ISt) (hB : GrMain P B) (h0 : ¬ B.v 0 < 0) :
    ∃ sel : List ℕ, B.v 14 = sel.length ∧ (∀ k < sel.length, B.a P.out k = sel.getD k 0) ∧
      Greedy (Finset.range P.n)
        ((List.range P.M).map (fun g => ((List.range P.d).map (fun k => P.mem (P.start g + k))).toFinset))
        sel ∧ Fr (scratchV 20) P.fra P.A0 B := by
  obtain ⟨C, cnt, cur, top, L, sel, co, hcnt, _, h14, hout, hgp, _⟩ := hB
  have hcur : cur = 0 := by have := co.ncur; omega
  refine ⟨sel, h14, hout, ?_, co.fr⟩
  rw [← gr_rem_empty]
  refine gr_gp_end _ _ _ _ _ sel C hgp (fun g hg => ?_)
  by_contra hgC
  have hd1 := hc.d1
  have hidx : P.start g + 0 < P.M * P.d := by have := (hc.hgs g hg).2; omega
  have hu := (hc.hgm _ hidx).2
  have hmem : P.mem (P.start g + 0) ∈ P.S g := by
    unfold GrP.S grS
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨0, List.mem_range.2 hd1, rfl⟩
  have hpos := gr_U_pos_of (P := P) C g _ hg hgC hmem
  have := co.cle _ hu
  rw [hcnt _ hu] at this
  omega

theorem gr_phi_init (hc : GrCtx P) (B : ISt) {cnt : ℕ → ℕ} {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P B ∅ cnt P.M ex top L) (htop : top ≤ P.n) :
    P.Phi P.n B ≤ 200 * P.M + 400 * P.n + 1600 * (P.M * P.d) := by
  unfold GrP.Phi
  have h0 := co.ncur
  have h1 := co.lv
  have h1' := co.lvle
  have hD := gr_Dx_le hc P.n B
  have hC := gr_Cc_eq co
  rw [hC, Finset.card_empty, Nat.sub_zero]
  have e0 : (-B.v 0).toNat = P.M := by rw [h0]; simp
  have e1 : (B.v 1).toNat ≤ P.n := by rw [h1, Int.toNat_natCast]; omega
  rw [e0]
  have : 1000 * P.d * P.M = 1000 * (P.M * P.d) := by ring
  rw [this]
  omega

theorem gr_fr_csr {A0 B3 B4 : ISt} (h3 : Fr (scratchV 20) P.fra A0 B3)
    (h : Fr (scratchV 8) [P.s2, P.s3, P.s4] B3 B4) : Fr (scratchV 20) P.fra A0 B4 := by
  refine ⟨fun x hx => ?_, fun t ht => ?_, by rw [h.2.2, h3.2.2]⟩
  · have : x ∉ scratchV 8 := by
      simp only [scratchV, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx ⊢
      omega
    rw [h.1 x this, h3.1 x hx]
  · have : t ∉ [P.s2, P.s3, P.s4] := by
      simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht ⊢
      exact ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    rw [h.2.1 t this, h3.2.1 t ht]

theorem gr_fr_vc {A0 B : ISt} (h : Fr (scratchV 20) P.fra A0 B) (vc : Fin NV) (w : ℤ) :
    Fr (scratchV 20 ++ [vc]) [P.out, P.s1, P.s2, P.s3, P.s4] A0 (B.setv vc w) := by
  refine ⟨fun x hx => ?_, fun t ht => h.2.1 t ht, h.2.2⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rw [ISt.setv_v, if_neg hx.2]; exact h.1 x hx.1

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem gr_kf_lt (start mem : ℕ → ℕ) (n M d : ℕ) (hd1 : 1 ≤ d)
    (hgs : ∀ g < M, start g + d ≤ M * d) (hgm : ∀ k < M * d, mem k < n) (i : ℕ) (hi : i < M * d) :
    grKf start mem d i < n := by
  unfold grKf
  have h1 : i / d < M := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
  have h2 : i % d < d := Nat.mod_lt _ (by omega)
  exact hgm _ (by have := hgs _ h1; omega)

set_option maxHeartbeats 1000000 in
theorem gr_ok_of (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (hcsr : CSRSpec csr) :
    GreedySpec (fun gs gm out s1 s2 s3 s4 vm vd vc =>
      grProg (csr s1 s2 s3 s4 17 vN) gs gm out s1 s2 s3 s4 vm vd vc) := by
  intro K gs gm out s1 s2 s3 s4 vm vd vc hnd hvm hvd hvc hmc hdc hmd A n M d start mem hn hM hd hd1 hone
    hgs hgm hdist hroom
  let P : GrP := ⟨K, gs, gm, out, s1, s2, s3, s4, vm, vd, A, n, M, d, start, mem, fun _ => 0, fun _ => 0⟩
  have hi : GrIn P := ⟨hnd, hvm, hvd, hn, hM, hd, hd1, hone, hgs, hgm, hdist, hroom⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hi.nes
  replace n12 : out ≠ s1 := n12
  replace n13 : out ≠ s2 := n13
  replace n14 : out ≠ s3 := n14
  replace n15 : out ≠ s4 := n15
  replace n16 : s1 ≠ s2 := n16
  replace n17 : s1 ≠ s3 := n17
  replace n18 : s1 ≠ s4 := n18
  replace n19 : s2 ≠ s3 := n19
  replace n20 : s2 ≠ s4 := n20
  replace n21 : s3 ≠ s4 := n21
  have hMd : M ≤ M * d := hi.MR
  have hR : P.R = n + M * d := rfl
  have hroom' := hi.room
  have hfA : Fr (scratchV 20) P.fra P.A0 A := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  show IRuns K (grProg (csr s1 s2 s3 s4 17 vN) gs gm out s1 s2 s3 s4 vm vd vc) A _ _
  unfold grProg
  have eMd : (M : ℤ) * (d : ℤ) = ((M * d : ℕ) : ℤ) := by push_cast; ring
  refine grPR_to_runs (grPR_seqs_cons (grPR_of_runs (IRuns.mul 17 vm vd A
    (by rw [hM, hd, eMd]; exact hi.abs _ (by omega) (by omega))) (fun B1 t1 e1 ht1 => ?_)))
  subst e1
  have hK0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  refine grPR_seqs_cons (grPR_of_runs (IRuns.setc 4 0 _ hK0) (fun B2 t2 e2 ht2 => ?_))
  subst e2
  have f2 : Fr (scratchV 20) P.fra P.A0 ((A.setv 17 (A.v vm * A.v vd)).setv 4 0) :=
    gr_fr_setv' (gr_fr_setv' hfA 17 (by decide) _) 4 (by decide) _
  have h172 : ((A.setv 17 (A.v vm * A.v vd)).setv 4 0).v 17 = P.M * P.d := by simp [hM, hd, P]
  refine grPR_seqs_cons (grPR_of_runs (gr_fill hi _ f2 h172 (by simp)) (fun B3 t3 hB3 ht3 => ?_))
  obtain ⟨f3, h173, hk3⟩ := hB3

  have hkf : ∀ i < M * d, grKf start mem d i < n :=
    gr_kf_lt start mem n M d hd1 (fun g hg => (hgs g hg).2) (fun k hk => (hgm k hk).2)
  have hnd4 : [s1, s2, s3, s4].Nodup := by simp [n16, n17, n18, n19, n20, n21]
  refine grPR_seqs_cons (grPR_of_runs (hcsr K s1 s2 s3 s4 17 vN hnd4 (by decide) (by decide) B3 (M * d) n
    (grKf start mem d) (by rw [h173]; push_cast; rfl) (hi.fr_vN f3) (hi.fr_one f3)
    (fun i hi' => ⟨(hk3 i hi').1, hkf i hi'⟩) (by unfold Room at hroom ⊢; omega)) (fun B4 t4 hB4 ht4 => ?_))
  obtain ⟨g4, hst4, hord4⟩ := hB4
  have f4 : Fr (scratchV 20) P.fra P.A0 B4 := gr_fr_csr f3 g4
  have h174 : B4.v 17 = P.M * P.d := by rw [g4.1 17 (by simp [scratchV, NV])]; exact h173
  have hs14 : B4.a s1 = B3.a s1 := g4.2.1 s1 (by simp [n16, n17, n18])
  have ho4 : B4.a out = B3.a out := g4.2.1 out (by simp [n13, n14, n15])
  have hord4' : ∀ j < M * d, (B4.a s3 j).toNat < M * d :=
    fun j hj => gr_ord_lt (M * d) n (grKf start mem d) (B4.a s2) (B4.a s3) hst4 hord4 hkf j hj
  refine grPR_seqs_cons (grPR_of_runs (gr_conv hi B4 f4 h174 (fun i hi' => by rw [ho4]; exact (hk3 i hi').2)
    hord4') (fun B5 t5 hB5 ht5 => ?_))
  obtain ⟨f5, h175, hs25, ho5, hs35⟩ := hB5

  let P' : GrP := ⟨K, gs, gm, out, s1, s2, s3, s4, vm, vd, A, n, M, d, start, mem, B5.a s2, B5.a s3⟩
  have hst5 : ∀ c ≤ n, B5.a s2 c =
      (((List.range (M * d)).filter (fun i => grKf start mem d i < c)).length : ℤ) := by
    intro c hc; rw [hs25]; exact hst4 c hc
  have hord5 : ∀ c < n, (List.range' (B5.a s2 c).toNat ((B5.a s2 (c + 1)).toNat - (B5.a s2 c).toNat)).map
      (fun j => (B4.a s3 j).toNat) = (List.range (M * d)).filter (fun i => grKf start mem d i = c) := by
    intro c hc; rw [hs25]; exact hord4 c hc
  have hc' : GrCtx P' := ⟨hnd, hvm, hvd, hn, hM, hd, hd1, hone, hgs, hgm, hdist, hroom,
    gr_hS start mem d M n (B5.a s2) (B4.a s3) (B5.a s3) hd1 hdist hst5 hord5 hs35,
    gr_hdeg start mem d M n (B5.a s2) (B4.a s3) (B5.a s3) hd1 hdist hst5 hord5 hs35⟩
  have hi' : GrIn P' := ⟨hnd, hvm, hvd, hn, hM, hd, hd1, hone, hgs, hgm, hdist, hroom⟩
  refine grPR_seqs_cons (grPR_of_runs (gr_init (P := P') hi' B5 f5 h175) (fun B6 t6 hB6 ht6 => ?_))
  obtain ⟨f6, h176, h156, h166, h26, h16, h146, h06, hz6, hcov6, hhd6, ha6⟩ := hB6
  refine grPR_seqs_cons (grPR_of_runs (gr_cnt hc' B6 f6 h176 h156 h166 h26 h16 h06 hz6 hcov6 hhd6
    (ha6 s2 n16.symm) (ha6 s3 n17.symm)) (fun B7 t7 hB7 ht7 => ?_))
  obtain ⟨top, L, co7, htop, h147, ho7⟩ := hB7
  have hm7 : GrMain P' B7 := by
    refine ⟨∅, _, P'.M, top, L, [], co7, fun u hu => ?_, by simpa using htop, by rw [h147, h146]; rfl,
      fun k hk => by simp at hk, gr_gp_nil _ _ _ _ _, by simp⟩
    simp only [if_pos hu]
    exact gr_Gl_len _ _ _ _ _
  have hphi7 := gr_phi_init hc' B7 co7 htop
  refine grPR_seqs_cons (grPR_mono (gr_loop_pot 0 _ (GrMain P') (P'.Phi P'.n)
    (fun B h hneg => gr_main_step hc' B h hneg) B7 hm7) (fun B8 t8 hB8 => ?_))
  obtain ⟨hm8, hneg8, hphi8⟩ := hB8
  obtain ⟨sel, h148, hout8, hgr8, f8⟩ := gr_final hc' B8 hm8 hneg8
  refine grPR_seqs_cons (grPR_of_runs (IRuns.mov vc 14 B8) (fun B9 t9 e9 ht9 => grPR_seqs_nil ?_))
  subst e9
  refine ⟨⟨gr_fr_vc (P := P') f8 vc _, sel, ?_, fun k hk => ?_, hgr8⟩, ?_⟩
  · simp [h148]
  · simp only [ISt.setv_a]; exact hout8 k hk
  · rw [cC_0] at ht2
    have a3 : t3 ≤ M * (d * 99 + 47) + 10 := ht3
    have a4 : t4 ≤ 500 * (M * d + n + 1) := ht4
    have a5 : t5 ≤ M * d * (97 + 7) + 10 := ht5
    have a6 : t6 ≤ 37 * n + 70 * M + 60 := ht6
    have a7 : t7 ≤ n * (221 + 7) + 10 := ht7
    have a8 : P'.Phi P'.n B8 + t8 ≤ P'.Phi P'.n B7 + 5 := hphi8
    have a9 : P'.Phi P'.n B7 ≤ 200 * M + 400 * n + 1600 * (M * d) := hphi7
    have c3 : M * (d * 99 + 47) + 10 = 99 * (M * d) + 47 * M + 10 := by ring
    have c5 : M * d * (97 + 7) + 10 = 104 * (M * d) + 10 := by ring
    rw [c3] at a3
    rw [c5] at a5
    clear_value P P'
    generalize P'.Phi P'.n B7 = Q7 at *
    generalize P'.Phi P'.n B8 = Q8 at *
    generalize M * d = X at *
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def greedyProg (gs gm out s1 s2 s3 s4 : Fin NA) (vm vd vc : Fin NV) : HS :=
  grProg (csrProg s1 s2 s3 s4 17 vN) gs gm out s1 s2 s3 s4 vm vd vc

theorem greedy_ok : GreedySpec greedyProg := gr_ok_of csrProg csr_ok

end ChenCapacityTerminals.Exact.HV

end


