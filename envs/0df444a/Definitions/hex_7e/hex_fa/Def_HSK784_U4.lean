-- Prove2me | Definitions.hex_7e.hex_fa.Def_HSK784_U4
-- name    : HSK784_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:29:08.211112+00:00
-- url     : https://prove2.me/theorems/7efa6c98-4db9-5125-8a1d-d68ab0af7697
-- title:
--   d-Hitting Set element kernel: proof library unit U4
-- statement:
--   Library unit `HSK784_U4` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_76.hex_64.Def_HSK784_U2
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK.PTC
def insS (acc : List ℕ) (a : ℕ) : List ℕ :=
  acc.filter (fun b => decide (b < a)) ++ a :: acc.filter (fun b => decide (a < b))
theorem insS_step_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => insS p.1 p.2)
    (encPair (encList encNat) encNat) (encList encNat) := by
  unfold insS
  fun_prop
theorem pair_poly : ComputableInPolyTime (fun u : ℕ => [2 * u, 2 * u + 1]) encUnary (encList encNat) := by
  fun_prop
theorem lit_poly : ComputableInPolyTime (fun l : ℕ × Bool => 2 * l.1 + l.2.toNat)
    (encPair encNat encBool) encNat := by
  fun_prop
lemma mem_insS (acc : List ℕ) (a x : ℕ) : x ∈ insS acc a ↔ x ∈ acc ∨ x = a := by
  unfold insS
  simp only [List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
  rcases lt_trichotomy x a with h | h | h
  · constructor
    · rintro (⟨h1, -⟩ | rfl | ⟨h1, -⟩) <;> simp_all
    · rintro (h1 | rfl) <;> simp_all
  · subst h; simp
  · constructor
    · rintro (⟨h1, -⟩ | rfl | ⟨h1, -⟩) <;> simp_all
    · rintro (h1 | rfl)
      · exact Or.inr (Or.inr ⟨h1, h⟩)
      · omega
lemma pairwise_insS (acc : List ℕ) (a : ℕ) (h : acc.Pairwise (· < ·)) :
    (insS acc a).Pairwise (· < ·) := by
  unfold insS
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨?_, h.filter _⟩, ?_⟩
  · intro y hy; simpa using (List.mem_filter.mp hy).2
  · intro x hx y hy
    have hx' := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at hx'
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx'
    · have := (List.mem_filter.mp hy).2
      simp only [decide_eq_true_eq] at this
      omega
lemma foldl_insS (s acc : List ℕ) (h : acc.Pairwise (· < ·)) :
    (s.foldl insS acc).Pairwise (· < ·) ∧ ∀ x, x ∈ s.foldl insS acc ↔ x ∈ acc ∨ x ∈ s := by
  induction s generalizing acc with
  | nil => simp [h]
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih (insS acc a) (pairwise_insS acc a h)
    refine ⟨h1, fun x => ?_⟩
    rw [List.foldl_cons, h2, mem_insS]
    simp only [List.mem_cons]
    tauto
def canonI (s : List ℕ) : List ℕ := s.foldl insS []
lemma canonI_eq (s : List ℕ) : canonI s = canon s := by
  obtain ⟨h1, h2⟩ := foldl_insS s [] List.Pairwise.nil
  have hc1 : (canon s).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hcn : (canon s).Nodup :=
    (List.perm_insertionSort (· ≤ ·) s.dedup).nodup_iff.mpr (List.nodup_dedup s)
  have hcm : ∀ x, x ∈ canon s ↔ x ∈ s := fun x => by
    unfold canon
    rw [(List.perm_insertionSort (· ≤ ·) s.dedup).mem_iff, List.mem_dedup]
  have hin : (canonI s).Nodup := h1.imp (fun h => ne_of_lt h)
  have hperm : (canonI s).Perm (canon s) := by
    rw [List.perm_ext_iff_of_nodup hin hcn]
    intro x; unfold canonI; rw [h2, hcm]; simp
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (h1.imp (fun h => le_of_lt h)) hc1 hperm
def dedupI {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.reverse.foldl (fun acc a => if a ∈ acc then acc else a :: acc) []
lemma dedupI_eq {α : Type} [DecidableEq α] (l : List α) : dedupI l = l.dedup := by
  unfold dedupI
  rw [List.foldl_reverse]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    by_cases h : a ∈ l
    · rw [if_pos (List.mem_dedup.mpr h), List.dedup_cons_of_mem h]
    · rw [if_neg (by rwa [List.mem_dedup]), List.dedup_cons_of_notMem h]
lemma sum_filter2 (acc : List ℕ) (w : ℕ → ℕ) (p q : ℕ → Bool) (h : ∀ b, ¬ (p b = true ∧ q b = true)) :
    ((acc.filter p).map w).sum + ((acc.filter q).map w).sum ≤ (acc.map w).sum := by
  induction acc with
  | nil => simp
  | cons b l ih =>
    have hb := h b
    simp only [List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all <;> omega
lemma length_insS (acc : List ℕ) (a : ℕ) :
    (encList encNat (insS acc a)).length ≤
      (encList encNat acc).length + (2 * (encNat a).length + 1) := by
  have := sum_filter2 acc (fun b => 2 * (encNat b).length + 1) (fun b => decide (b < a))
    (fun b => decide (a < b)) (fun b hb => by simp only [decide_eq_true_eq] at hb; omega)
  simp only [insS, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons]
  omega
theorem canonI_poly : ComputableInPolyTime canonI (encList encNat) (encList encNat) := by
  apply ComputableInPolyTime.of_tidy
  have hstep : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => insS p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) (encList encNat) := by
    unfold insS; fun_prop
  exact ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encIn := encList encNat)
    (encA := encNat) (encL := encList encNat) (encB := encList encNat)
    (list := fun x : List ℕ => x) (init := fun _ => []) (step := fun _ acc a => insS acc a)
    (ComputableTidilyInPolyTime.const _)
    ⟨ComputableTidilyInPolyTime.id', hstep.tidy, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList encNat x).length + 1)
    ⟨((PolyBounded.const 2).mul (ComputableTidilyInPolyTime.id' (encIn := encList encNat)).polyBounded_length).add
        (.const 1),
      fun x acc a ha => by
        have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) _ a ha
        have := length_insS acc a
        omega⟩
theorem dedupI_poly : ComputableInPolyTime (dedupI (α := List ℕ)) (encList (encList encNat))
    (encList (encList encNat)) := by
  apply ComputableInPolyTime.of_tidy
  have hstep : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ =>
        if p.2 ∈ p.1.2 then p.1.2 else p.2 :: p.1.2)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
    fun_prop
  have hrev : ComputableTidilyInPolyTime (fun x : List (List ℕ) => x.reverse)
      (encList (encList encNat)) (encList (encList encNat)) :=
    ComputableTidilyInPolyTime.listReverse _
  have hfold := ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := encList (encList encNat))
    (encA := encList encNat) (encL := encList (encList encNat)) (encB := encList (encList encNat))
    (list := fun x : List (List ℕ) => x.reverse) (init := fun _ => [])
    (step := fun _ acc a => if a ∈ acc then acc else a :: acc)
    (ComputableTidilyInPolyTime.const _)
    ⟨hrev, hstep.tidy, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList (encList encNat) x).length + 1)
    ⟨((PolyBounded.const 2).mul
        (ComputableTidilyInPolyTime.id' (encIn := encList (encList encNat))).polyBounded_length).add
        (.const 1),
      fun x acc a ha => by
        have := SizedListEncoding.length_elem_le (encA := encList encNat)
          (encL := encList (encList encNat)) _ a ha
        rw [length_encList_reverse] at this
        split
        · omega
        · simp only [encList_cons, List.length_append, length_frame]
          omega⟩
  convert hfold using 1
  funext x
  unfold dedupI
  congr 1
  funext acc a
  split_ifs <;> rfl
def baseSets (p : ℕ × List (List (ℕ × Bool))) : List (List ℕ) :=
  ((List.range p.1).map fun u => [2 * u, 2 * u + 1]) ++
    p.2.map fun cl => cl.map fun l => 2 * l.1 + l.2.toNat
def SI (p : ℕ × List (List (ℕ × Bool))) : List (List ℕ) := dedupI ((baseSets p).map canonI)
lemma SI_eq (p : ℕ × List (List (ℕ × Bool))) : SI p = pairSets p.1 p.2 := by
  unfold SI pairSets baseSets
  rw [dedupI_eq]
  congr 1
  apply List.map_congr_left
  intro s _
  exact canonI_eq s
lemma outR_eq (p : ℕ × List (List (ℕ × Bool))) :
    outR p = (2 * p.1) :: (SI p).length :: p.1 :: (SI p).flatMap (fun s => s.length :: s) := by
  rw [SI_eq]; rfl
theorem baseSets_poly : ComputableInPolyTime baseSets encPhiOut (encList (encList encNat)) := by
  unfold baseSets encPhiOut
  have h1 := pair_poly
  have h2 := lit_poly
  fun_prop
theorem SI_poly : ComputableInPolyTime SI encPhiOut (encList (encList encNat)) := by
  unfold SI
  have h1 := baseSets_poly
  have h2 := canonI_poly
  have h3 := dedupI_poly
  fun_prop
end HSK.PTC
namespace HSK
open HSK.PTC in
theorem outR_polytime : ComputableTidilyInPolyTime outR encPhiOut encOut := by
  apply ComputableInPolyTime.tidy
  have e : outR = fun p => (2 * p.1) :: (SI p).length :: p.1 :: (SI p).flatMap (fun s => s.length :: s) :=
    funext outR_eq
  rw [e]
  have h := SI_poly
  unfold encOut encPhiOut at *
  fun_prop
end HSK

end

section
namespace HSK.RAM
open TimeSpaceMA
section Pre
variable {kk : ℕ} {State : Type} [Fintype State] {τ : ℕ → Bool} {J V : ℕ}
def isymCmd : Cmd :=
  .ite 68 0 (.op (.const 70 0))
    (.ite 68 2 (.seq (.op (.add 71 1 68)) (.seq (.op (.monus 71 71 64))
       (.seq (.op (.load 70 71)) (.op (.add 70 70 64))))) (.op (.const 70 0)))
theorem isym_spec {u : List Bool} {IB TB : ℕ} {cfg : Turing.Cfg kk Bool State u} {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB cfg s) (hV : TB + 100 ≤ V) :
    ∃ t, EW τ J V isymCmd s t ∧ t.mem 70 = symCode cfg.inputSymbol ∧
      ∀ a, a ≠ 70 → a ≠ 71 → t.mem a = s.mem a := by
  obtain ⟨hL1, hL2⟩ := hL
  have hp := cfg.inputPos.isLt
  have h68 := h.ipos
  have h0 := h.m0
  by_cases hz : cfg.inputPos.val = 0
  · refine ⟨upd s 70 0, EW.iteT (by omega) (by omega) (by omega) (by omega) (by omega)
      (EW.const s (by omega) (by omega)), ?_, ?_⟩
    · rw [upd_eq, Turing.inputSymbol_eq_none_of_boundary (Or.inl hz)]; rfl
    · intro a ha _; exact upd_ne _ _ ha
  by_cases h1 : cfg.inputPos.val ≤ u.length
  · have hlt : cfg.inputPos.val - 1 < u.length := by omega
    have e1 := EW.add (τ := τ) (J := J) (V := V) s (d := 71) (a := 1) (b := 68) (by omega)
      (by omega) (by omega) (by rw [h.m1]; omega)
    set s1 := upd s 71 (s.mem 1 + s.mem 68) with hs1
    have e2 := EW.monus (τ := τ) (J := J) (V := V) s1 (d := 71) (a := 71) (b := 64) (by omega)
      (by omega) (by omega) (by simp only [hs1, upd_mem]; simp; rw [h.m1]; omega)
      (by simp only [hs1, upd_mem]; simp; rw [h.one]; omega)
    set s2 := upd s1 71 (s1.mem 71 - s1.mem 64) with hs2
    have hs2_71 : s2.mem 71 = IB + (cfg.inputPos.val - 1) := by
      simp only [hs2, hs1, upd_mem]; simp; rw [h.m1, h.one]; omega
    have hin : s2.mem (s2.mem 71) = (u[cfg.inputPos.val - 1]!).toNat := by
      rw [hs2_71]; simp only [hs2, hs1, upd_mem]
      rw [if_neg (by omega), if_neg (by omega)]; exact h.inp _ hlt
    have hin2 : s2.mem (s2.mem 71) ≤ 1 := by rw [hin]; cases u[cfg.inputPos.val - 1]! <;> simp
    have e3 := EW.load (τ := τ) (J := J) (V := V) s2 (d := 70) (a := 71) (by omega) (by omega)
      (by omega) (le_trans hin2 (by omega))
    set s3 := upd s2 70 (s2.mem (s2.mem 71)) with hs3
    have hs2_64 : s2.mem 64 = 1 := by
      rw [hs2, upd_ne _ _ (by omega), hs1, upd_ne _ _ (by omega), h.one]
    have hs3_70 : s3.mem 70 + s3.mem 64 = s2.mem (s2.mem 71) + 1 := by
      rw [hs3, upd_eq, upd_ne _ _ (show (64:ℕ) ≠ 70 by omega), hs2_64]
    have e4 := EW.add (τ := τ) (J := J) (V := V) s3 (d := 70) (a := 70) (b := 64) (by omega)
      (by omega) (by omega) (by rw [hs3_70]; omega)
    set s4 := upd s3 70 (s3.mem 70 + s3.mem 64) with hs4
    have hfr : ∀ a, a ≠ 70 → a ≠ 71 → s4.mem a = s.mem a := by
      intro a h70 h71; simp only [hs4, hs3, hs2, hs1, upd_mem]; simp [h70, h71]
    refine ⟨s4, EW.iteF (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hfr 0 (by omega) (by omega)]; omega)
      (EW.iteT (by rw [h.m2]; omega) (by omega) (by omega) (by omega) (by rw [h.m2]; omega)
        (EW.seq e1 (EW.seq e2 (EW.seq e3 e4)))), ?_, hfr⟩
    rw [Turing.inputSymbolInner (cfg := cfg) (cfg.inputPos.val - 1) (by omega) hlt]
    have : s4.mem 70 = s2.mem (s2.mem 71) + 1 := by rw [hs4, upd_eq, hs3_70]
    rw [this, hin, getElem!_pos u (cfg.inputPos.val - 1) hlt]; rfl
  · refine ⟨upd s 70 0, EW.iteF (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [upd_ne _ _ (by omega)]; omega)
      (EW.iteF (by rw [h.m2]; omega) (by omega) (by omega) (by omega) (by rw [h.m2]; omega)
        (by rw [upd_ne _ _ (by omega)]; omega) (EW.const s (by omega) (by omega))), ?_, ?_⟩
    · rw [upd_eq, Turing.inputSymbol_eq_none_of_boundary (Or.inr (by omega))]; rfl
    · intro a ha _; exact upd_ne _ _ ha
def rep : ℕ → Cmd → Cmd
  | 0, _ => .skip
  | n + 1, c => .seq c (rep n c)
theorem rep_spec {r z : ℕ} (hrz : r ≠ z) (hr : r ≤ V) (hz : z ≤ V) :
    ∀ (m : ℕ) (s : St), s.mem r + m * s.mem z ≤ V →
      ∃ t, EW τ J V (rep m (.op (.add r r z))) s t ∧ t.mem r = s.mem r + m * s.mem z ∧
        ∀ a, a ≠ r → t.mem a = s.mem a := by
  intro m
  induction m with
  | zero => intro s _; exact ⟨s, EW.skip s, by simp, fun _ _ => rfl⟩
  | succ m ih =>
    intro s hs
    rw [Nat.succ_mul] at hs
    have e1 := EW.add (τ := τ) (J := J) (V := V) s (d := r) (a := r) (b := z) hr hr hz (by omega)
    obtain ⟨t, et, ht1, ht2⟩ := ih (upd s r (s.mem r + s.mem z))
      (by rw [upd_eq, upd_ne _ _ (Ne.symm hrz)]; omega)
    refine ⟨t, EW.seq e1 et, ?_, ?_⟩
    · rw [ht1, upd_eq, upd_ne _ _ (Ne.symm hrz), Nat.succ_mul]; ring
    · intro a ha; rw [ht2 a ha, upd_ne _ _ ha]
def addrCmd (kk i : ℕ) : Cmd :=
  .seq (.ite (81 + 5 * i) 0 (.op (.add (84 + 5 * i) (80 + 5 * i) (80 + 5 * i)))
          (.seq (.op (.add (84 + 5 * i) (81 + 5 * i) (81 + 5 * i)))
            (.op (.monus (84 + 5 * i) (84 + 5 * i) 64))))
   (.seq (.op (.const 72 i)) (.seq (.op (.add (82 + 5 * i) 3 72))
     (.seq (rep (kk + 1) (.op (.add (82 + 5 * i) (82 + 5 * i) (84 + 5 * i))))
       (.op (.load (83 + 5 * i) (82 + 5 * i))))))
theorem addr_spec {u : List Bool} {IB TB B : ℕ} {cfg : Turing.Cfg kk Bool State u} {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB cfg s) (i : Fin kk)
    (hB1 : -(B : ℤ) ≤ cfg.workTapePos i) (hB2 : cfg.workTapePos i ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) ≤ V) :
    ∃ t, EW τ J V (addrCmd kk i) s t ∧
      t.mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i) ∧
      t.mem (83 + 5 * i.val) = symCode (cfg.workTapeSymbols i) ∧
      ∀ a, a ≠ 72 → a ≠ 82 + 5 * i.val → a ≠ 83 + 5 * i.val → a ≠ 84 + 5 * i.val →
        t.mem a = s.mem a := by
  obtain ⟨hL1, hL2⟩ := hL
  have hi := i.isLt
  have hW : (kk + 1) * (2 * B + 4) = 2 * ((kk + 1) * B) + 4 * kk + 4 := by ring
  have hzz := zz_le hB1 hB2
  have hzW : (kk + 1) * zz (cfg.workTapePos i) ≤ 2 * ((kk + 1) * B) := by
    calc (kk + 1) * zz (cfg.workTapePos i) ≤ (kk + 1) * (2 * B) := Nat.mul_le_mul_left _ hzz
      _ = 2 * ((kk + 1) * B) := by ring
  have hBW : B ≤ (kk + 1) * B := Nat.le_mul_of_pos_left B (by omega)
  have hpp := h.pp i
  have hnp := h.np i
  have h0 := h.m0
  have hZ : ∃ s1, EW τ J V (.ite (81 + 5 * i.val) 0
        (.op (.add (84 + 5 * i.val) (80 + 5 * i.val) (80 + 5 * i.val)))
        (.seq (.op (.add (84 + 5 * i.val) (81 + 5 * i.val) (81 + 5 * i.val)))
          (.op (.monus (84 + 5 * i.val) (84 + 5 * i.val) 64)))) s s1 ∧
      s1.mem (84 + 5 * i.val) = zz (cfg.workTapePos i) ∧
      ∀ a, a ≠ 84 + 5 * i.val → s1.mem a = s.mem a := by
    by_cases hn : 0 ≤ cfg.workTapePos i
    · refine ⟨_, EW.iteT (by omega) (by omega) (by omega) (by omega) (by omega)
        (EW.add s (by omega) (by omega) (by omega) (by omega)), ?_, ?_⟩
      · rw [upd_eq, hpp]; unfold zz; rw [if_pos hn]; ring
      · intro a ha; exact upd_ne _ _ ha
    · have e1 := EW.add (τ := τ) (J := J) (V := V) s (d := 84 + 5 * i.val) (a := 81 + 5 * i.val)
        (b := 81 + 5 * i.val) (by omega) (by omega) (by omega) (by omega)
      have e2 := EW.monus (τ := τ) (J := J) (V := V) (upd s (84 + 5 * i.val)
        (s.mem (81 + 5 * i.val) + s.mem (81 + 5 * i.val))) (d := 84 + 5 * i.val)
        (a := 84 + 5 * i.val) (b := 64) (by omega) (by omega) (by omega)
        (by rw [upd_eq]; omega) (by rw [upd_ne _ _ (by omega), h.one]; omega)
      refine ⟨_, EW.iteF (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]; omega) (EW.seq e1 e2), ?_, ?_⟩
      · rw [upd_eq, upd_eq, upd_ne _ _ (by omega), h.one, hnp]; unfold zz; rw [if_neg hn]; omega
      · intro a ha; rw [upd_ne _ _ ha, upd_ne _ _ ha]
  obtain ⟨s1, e1, hs1z, hs1f⟩ := hZ
  have e2 := EW.const (τ := τ) (J := J) (V := V) s1 (d := 72) (c := i.val) (by omega) (by omega)
  set s2 := upd s1 72 i.val with hs2
  have h3 : s2.mem 3 = TB := by rw [hs2, upd_ne _ _ (by omega), hs1f 3 (by omega), h.m3]
  have e3 := EW.add (τ := τ) (J := J) (V := V) s2 (d := 82 + 5 * i.val) (a := 3) (b := 72)
    (by omega) (by omega) (by omega) (by rw [h3, hs2, upd_eq]; omega)
  set s3 := upd s2 (82 + 5 * i.val) (s2.mem 3 + s2.mem 72) with hs3
  have hs3a : s3.mem (82 + 5 * i.val) = TB + i.val := by rw [hs3, upd_eq, h3, hs2, upd_eq]
  have hs3z : s3.mem (84 + 5 * i.val) = zz (cfg.workTapePos i) := by
    rw [hs3, upd_ne _ _ (by omega), hs2, upd_ne _ _ (by omega), hs1z]
  obtain ⟨s4, e4, hs4a, hs4f⟩ := rep_spec (τ := τ) (J := J) (V := V)
    (r := 82 + 5 * i.val) (z := 84 + 5 * i.val) (by omega) (by omega) (by omega) (kk + 1) s3
    (by rw [hs3a, hs3z]; omega)
  rw [hs3a, hs3z] at hs4a
  have hcell : s4.mem (s4.mem (82 + 5 * i.val)) = symCode (cfg.workTapeSymbols i) := by
    rw [hs4a]
    have : TB + i.val + (kk + 1) * zz (cfg.workTapePos i) = cellA kk TB i (cfg.workTapePos i) :=
      rfl
    rw [this, hs4f _ (by unfold cellA; omega), hs3, upd_ne _ _ (by unfold cellA; omega), hs2,
      upd_ne _ _ (by unfold cellA; omega), hs1f _ (by unfold cellA; omega), h.tape]
    rfl
  have e5 := EW.load (τ := τ) (J := J) (V := V) s4 (d := 83 + 5 * i.val) (a := 82 + 5 * i.val)
    (by omega) (by omega) (by rw [hs4a]; omega) (by rw [hcell]; exact le_trans (symCode_le _) (by omega))
  refine ⟨_, EW.seq e1 (EW.seq e2 (EW.seq e3 (EW.seq e4 e5))), ?_, ?_, ?_⟩
  · rw [upd_ne _ _ (by omega), hs4a]; rfl
  · rw [upd_eq, hcell]
  · intro a h72 h82 h83 h84
    rw [upd_ne _ _ h83, hs4f a h82, hs3, upd_ne _ _ h82, hs2, upd_ne _ _ h72, hs1f a h84]
def addrAll (kk : ℕ) : List ℕ → Cmd
  | [] => .skip
  | i :: l => .seq (addrCmd kk i) (addrAll kk l)
theorem addrAll_spec {u : List Bool} {IB TB B : ℕ} {cfg : Turing.Cfg kk Bool State u}
    (hL : Lay kk u IB TB)
    (hB : ∀ i, -(B : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) ≤ V) :
    ∀ (l : List ℕ), (∀ i ∈ l, i < kk) → ∀ s : St, Rel u IB TB cfg s →
      ∃ t, EW τ J V (addrAll kk l) s t ∧
        (∀ i : Fin kk, i.val ∈ l → t.mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i) ∧
          t.mem (83 + 5 * i.val) = symCode (cfg.workTapeSymbols i)) ∧
        ∀ a, a ≠ 72 → (∀ i ∈ l, a ≠ 82 + 5 * i ∧ a ≠ 83 + 5 * i ∧ a ≠ 84 + 5 * i) →
          t.mem a = s.mem a := by
  intro l
  induction l with
  | nil => intro _ s _; exact ⟨s, EW.skip s, by simp, fun _ _ _ => rfl⟩
  | cons i l ih =>
    intro hl s hs
    have hik : i < kk := hl i (by simp)
    obtain ⟨s1, e1, ha1, hb1, hf1⟩ := addr_spec (τ := τ) (J := J) hL hs ⟨i, hik⟩
      (hB ⟨i, hik⟩).1 (hB ⟨i, hik⟩).2 hV
    have hs1 : Rel u IB TB cfg s1 := by
      refine Rel.frame hL hs ?_
      intro a ha; unfold Free at ha
      exact hf1 a (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t, et, hta, htf⟩ := ih (fun j hj => hl j (by simp [hj])) s1 hs1
    refine ⟨t, EW.seq e1 et, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · have hji : j = ⟨i, hik⟩ := Fin.ext hj
        subst hji
        by_cases hjl : i ∈ l
        · exact hta _ hjl
        · have hnot : ∀ a ∈ l, a ≠ i := fun a ha he => hjl (he ▸ ha)
          refine ⟨?_, ?_⟩
          · rw [htf _ (by omega) (fun a ha => ⟨by have := hnot a ha; omega,
              by have := hnot a ha; omega, by have := hnot a ha; omega⟩)]; exact ha1
          · rw [htf _ (by omega) (fun a ha => ⟨by have := hnot a ha; omega,
              by have := hnot a ha; omega, by have := hnot a ha; omega⟩)]; exact hb1
      · exact hta j hj
    · intro a h72 hal
      have h1 := hal i (by simp)
      rw [htf a h72 (fun j hj => hal j (by simp [hj])), hf1 a h72 h1.1 h1.2.1 h1.2.2]
end Pre
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA
section Disp
variable {kk : ℕ} {State : Type} [Fintype State] {τ : ℕ → Bool} {J V : ℕ}
def disp3 (r : ℕ) (f : Option Bool → Cmd) : Cmd :=
  .ite r 0 (f none) (.ite r 64 (f (some false)) (f (some true)))
theorem disp3_spec {r : ℕ} {f : Option Bool → Cmd} {o : Option Bool} {s t : St}
    (hr : s.mem r = symCode o) (h0 : s.mem 0 = 0) (h1 : s.mem 64 = 1) (hrV : r ≤ V)
    (h64 : 64 ≤ V) (ht : t.mem 0 = 0) (h : EW τ J V (f o) s t) : EW τ J V (disp3 r f) s t := by
  have hle := symCode_le o
  cases o with
  | none =>
    exact EW.iteT (by rw [hr, h0]; rfl) hrV (by omega) (by omega) (by omega) h
  | some b =>
    cases b with
    | false =>
      have hr' : s.mem r = 1 := hr
      exact EW.iteF (by omega) hrV (by omega) (by omega) (by omega) (by omega)
        (EW.iteT (by omega) hrV h64 (by omega) (by omega) h)
    | true =>
      have hr' : s.mem r = 2 := hr
      exact EW.iteF (by omega) hrV (by omega) (by omega) (by omega) (by omega)
        (EW.iteF (by omega) hrV h64 (by omega) (by omega) (by omega) h)
def dispW (g : (Fin kk → Option Bool) → Cmd) : List (Fin kk) → (Fin kk → Option Bool) → Cmd
  | [], acc => g acc
  | i :: l, acc => disp3 (83 + 5 * i.val) (fun o => dispW g l (Function.update acc i o))
theorem dispW_spec (g : (Fin kk → Option Bool) → Cmd) (w : Fin kk → Option Bool) {s t : St}
    (h0 : s.mem 0 = 0) (h1 : s.mem 64 = 1) (ht : t.mem 0 = 0) (hV : 100 + 5 * kk ≤ V) :
    ∀ (l : List (Fin kk)) (acc : Fin kk → Option Bool),
      (∀ i ∈ l, s.mem (83 + 5 * i.val) = symCode (w i)) →
      EW τ J V (g (fun j => if j ∈ l then w j else acc j)) s t → EW τ J V (dispW g l acc) s t := by
  intro l
  induction l with
  | nil => intro acc _ h; simpa [dispW] using h
  | cons i l ih =>
    intro acc hl h
    have hi := i.isLt
    refine disp3_spec (o := w i) (hl i (by simp)) h0 h1 (by omega) (by omega) ht ?_
    refine ih _ (fun j hj => hl j (by simp [hj])) ?_
    have : (fun j => if j ∈ l then w j else Function.update acc i (w i) j) =
        (fun j => if j ∈ i :: l then w j else acc j) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Function.update_of_ne hj]
    rw [this]; exact h
def chain (g : ℕ → Cmd) : ℕ → ℕ → Cmd
  | _, 0 => .skip
  | c, r + 1 => .ite 73 0 (g c) (.seq (.op (.monus 73 73 64)) (chain g (c + 1) r))
theorem chain_spec (g : ℕ → Cmd) (m : ℕ) (P : St → Prop) (hV : 100 + m ≤ V) :
    ∀ (r c : ℕ) (s : St), s.mem 73 + c = m → m < c + r → s.mem 0 = 0 → s.mem 64 = 1 →
      (∀ s' : St, s'.mem 73 = 0 → (∀ a, a ≠ 73 → s'.mem a = s.mem a) →
        ∃ t, EW τ J V (g m) s' t ∧ t.mem 0 = 0 ∧ P t) →
      ∃ t, EW τ J V (chain g c r) s t ∧ t.mem 0 = 0 ∧ P t := by
  intro r
  induction r with
  | zero => intro c s h1 h2; omega
  | succ r ih =>
    intro c s hm hlt h0 h1 hk
    by_cases hz : s.mem 73 = 0
    · obtain ⟨t, et, ht0, hP⟩ := hk s hz (fun _ _ => rfl)
      have hc : c = m := by omega
      subst hc
      exact ⟨t, EW.iteT (by omega) (by omega) (by omega) (by omega) (by omega) et, ht0, hP⟩
    · have e1 := EW.monus (τ := τ) (J := J) (V := V) s (d := 73) (a := 73) (b := 64) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨t, et, ht0, hP⟩ := ih (c + 1) (upd s 73 (s.mem 73 - s.mem 64))
        (by rw [upd_eq, h1]; omega) (by omega) (by rw [upd_ne _ _ (by omega), h0])
        (by rw [upd_ne _ _ (by omega), h1])
        (fun s' h73 hf => hk s' h73 (fun a ha => by rw [hf a ha, upd_ne _ _ ha]))
      exact ⟨t, EW.iteF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (EW.seq e1 et), ht0, hP⟩
noncomputable def leafG (tm : Turing.MultiTapeTM kk Bool State)
    (leaf : Turing.Action kk Bool State → Cmd) (c : ℕ) : Cmd :=
  if h : c < Fintype.card State then
    disp3 70 (fun o => dispW (fun w => leaf (tm.tr ((Fintype.equivFin State).symm ⟨c, h⟩) o w))
      (List.finRange kk) (fun _ => none))
  else .skip
theorem dispatch_spec (tm : Turing.MultiTapeTM kk Bool State)
    (leaf : Turing.Action kk Bool State → Cmd) (q : State) (io : Option Bool)
    (w : Fin kk → Option Bool) (P : St → Prop) (s : St)
    (hst : s.mem 73 = (Fintype.equivFin State q).val) (hio : s.mem 70 = symCode io)
    (hw : ∀ i : Fin kk, s.mem (83 + 5 * i.val) = symCode (w i)) (h0 : s.mem 0 = 0)
    (h1 : s.mem 64 = 1) (hV : 100 + 5 * kk + Fintype.card State ≤ V)
    (hleaf : ∀ s' : St, s'.mem 73 = 0 → (∀ a, a ≠ 73 → s'.mem a = s.mem a) →
      ∃ t, EW τ J V (leaf (tm.tr q io w)) s' t ∧ t.mem 0 = 0 ∧ P t) :
    ∃ t, EW τ J V (chain (leafG tm leaf) 0 (Fintype.card State)) s t ∧ t.mem 0 = 0 ∧ P t := by
  have hq := (Fintype.equivFin State q).isLt
  refine chain_spec (leafG tm leaf) ((Fintype.equivFin State q).val) P (by omega)
    (Fintype.card State) 0 s (by omega) (by omega) h0 h1 ?_
  intro s' h73 hf
  obtain ⟨t, et, ht0, hP⟩ := hleaf s' h73 hf
  refine ⟨t, ?_, ht0, hP⟩
  unfold leafG
  rw [dif_pos hq]
  have hsq : (Fintype.equivFin State).symm ⟨(Fintype.equivFin State q).val, hq⟩ = q := by
    rw [Fin.eta]; exact Equiv.symm_apply_apply _ _
  simp only [hsq]
  refine disp3_spec (o := io) (by rw [hf 70 (by omega)]; exact hio)
    (by rw [hf 0 (by omega)]; exact h0) (by rw [hf 64 (by omega)]; exact h1) (by omega)
    (by omega) ht0 ?_
  refine dispW_spec _ w (by rw [hf 0 (by omega)]; exact h0) (by rw [hf 64 (by omega)]; exact h1)
    ht0 (by omega) (List.finRange kk) (fun _ => none)
    (fun i _ => by rw [hf _ (by omega)]; exact hw i) ?_
  simpa using et
end Disp
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA Turing
section Leaf
variable {kk : ℕ} {State : Type} [Fintype State] {τ : ℕ → Bool} {J V : ℕ}
def wrCmd (i : ℕ) : Option (Option Bool) → Cmd
  | none => .skip
  | some o => .seq (.op (.const 72 (symCode o))) (.op (.store (82 + 5 * i) 72))
def mvCmd (i : ℕ) : SignType → Cmd
  | .zero => .skip
  | .pos => .ite (81 + 5 * i) 0 (.op (.add (80 + 5 * i) (80 + 5 * i) 64))
      (.op (.monus (81 + 5 * i) (81 + 5 * i) 64))
  | .neg => .ite (80 + 5 * i) 0 (.op (.add (81 + 5 * i) (81 + 5 * i) 64))
      (.op (.monus (80 + 5 * i) (80 + 5 * i) 64))
def tapeCmd (a : Action kk Bool State) (i : Fin kk) : Cmd :=
  .seq (wrCmd i.val (a.workTapes i).1) (mvCmd i.val (a.workTapes i).2)
def tapesCmd (a : Action kk Bool State) : List (Fin kk) → Cmd
  | [] => .skip
  | i :: l => .seq (tapeCmd a i) (tapesCmd a l)
def inCmd : SignType → Cmd
  | .zero => .skip
  | .pos => .ite 68 2 (.op (.add 68 68 64)) .skip
  | .neg => .op (.monus 68 68 64)
def outCmd (kk : ℕ) : Option Bool → Cmd
  | none => .skip
  | some b => .seq (.op (.const 72 b.toNat)) (.seq (.op (.store 69 72))
      (.seq (.op (.const 72 (kk + 1))) (.seq (.op (.add 69 69 72)) (.op (.add 4 4 64)))))
noncomputable def stCmd : Option State → Cmd
  | none => .op (.const 65 0)
  | some q => .op (.const 66 (Fintype.equivFin State q).val)
noncomputable def leafCmd (kk : ℕ) (a : Action kk Bool State) : Cmd :=
  .seq (tapesCmd a (List.finRange kk))
    (.seq (inCmd a.inputTape) (.seq (outCmd kk a.output) (stCmd a.state)))
theorem mv_spec (i : ℕ) (m : SignType) (p : ℤ) (B : ℕ) (s : St)
    (hpp : s.mem (80 + 5 * i) = p.toNat) (hnp : s.mem (81 + 5 * i) = (-p).toNat)
    (h0 : s.mem 0 = 0) (h1 : s.mem 64 = 1) (hb1 : -(B : ℤ) ≤ p) (hb2 : p ≤ B)
    (hV : 100 + 5 * i + B ≤ V) :
    ∃ t, EW τ J V (mvCmd i m) s t ∧ t.mem (80 + 5 * i) = (p + (m : ℤ)).toNat ∧
      t.mem (81 + 5 * i) = (-(p + (m : ℤ))).toNat ∧
      ∀ x, x ≠ 80 + 5 * i → x ≠ 81 + 5 * i → t.mem x = s.mem x := by
  cases m with
  | zero =>
    have hc : ((SignType.zero : SignType) : ℤ) = 0 := rfl
    exact ⟨s, EW.skip s, by rw [hc, add_zero, hpp], by rw [hc, add_zero, hnp], fun _ _ _ => rfl⟩
  | pos =>
    have hc : ((SignType.pos : SignType) : ℤ) = 1 := rfl
    rw [hc]
    by_cases hn : 0 ≤ p
    · refine ⟨_, EW.iteT (by omega) (by omega) (by omega) (by omega) (by omega)
        (EW.add s (by omega) (by omega) (by omega) (by omega)), ?_, ?_, ?_⟩
      · rw [upd_eq]; omega
      · rw [upd_ne _ _ (by omega)]; omega
      · intro x hx _; exact upd_ne _ _ hx
    · refine ⟨_, EW.iteF (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [upd_ne _ _ (by omega)]; omega)
        (EW.monus s (by omega) (by omega) (by omega) (by omega) (by omega)), ?_, ?_, ?_⟩
      · rw [upd_ne _ _ (by omega)]; omega
      · rw [upd_eq]; omega
      · intro x _ hx; exact upd_ne _ _ hx
  | neg =>
    have hc : ((SignType.neg : SignType) : ℤ) = -1 := rfl
    rw [hc]
    by_cases hn : p ≤ 0
    · refine ⟨_, EW.iteT (by omega) (by omega) (by omega) (by omega) (by omega)
        (EW.add s (by omega) (by omega) (by omega) (by omega)), ?_, ?_, ?_⟩
      · rw [upd_ne _ _ (by omega)]; omega
      · rw [upd_eq]; omega
      · intro x _ hx; exact upd_ne _ _ hx
    · refine ⟨_, EW.iteF (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [upd_ne _ _ (by omega)]; omega)
        (EW.monus s (by omega) (by omega) (by omega) (by omega) (by omega)), ?_, ?_, ?_⟩
      · rw [upd_eq]; omega
      · rw [upd_ne _ _ (by omega)]; omega
      · intro x hx _; exact upd_ne _ _ hx
def newT {u : List Bool} (a : Action kk Bool State) (cfg : Cfg kk Bool State u) (j : Fin kk) :
    ℤ → Option Bool :=
  match (a.workTapes j).1 with
  | none => cfg.workTapes j
  | some x => Function.update (cfg.workTapes j) (cfg.workTapePos j) x
def mid {u : List Bool} (a : Action kk Bool State) (cfg : Cfg kk Bool State u)
    (S : Finset (Fin kk)) : Cfg kk Bool State u :=
  ⟨cfg.state, cfg.inputPos, fun j => if j ∈ S then newT a cfg j else cfg.workTapes j,
    fun j => if j ∈ S then cfg.workTapePos j + ((a.workTapes j).2 : ℤ) else cfg.workTapePos j,
    cfg.output⟩
theorem mid_empty {u : List Bool} (a : Action kk Bool State) (cfg : Cfg kk Bool State u) :
    mid a cfg ∅ = cfg := by
  apply Cfg.ext <;> simp [mid]
theorem tape_spec {u : List Bool} {IB TB B : ℕ} {cfg : Cfg kk Bool State u}
    (a : Action kk Bool State) (S : Finset (Fin kk)) (i : Fin kk) (hiS : i ∉ S) {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB (mid a cfg S) s)
    (hA : s.mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i))
    (hB1 : -(B : ℤ) ≤ cfg.workTapePos i) (hB2 : cfg.workTapePos i ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) ≤ V) :
    ∃ t, EW τ J V (tapeCmd a i) s t ∧ Rel u IB TB (mid a cfg (insert i S)) t ∧
      ∀ x, x < TB → x ≠ 72 → x ≠ 80 + 5 * i.val → x ≠ 81 + 5 * i.val → t.mem x = s.mem x := by
  obtain ⟨hL1, hL2⟩ := hL
  have hi := i.isLt
  have hW : (kk + 1) * (2 * B + 4) = 2 * ((kk + 1) * B) + 4 * kk + 4 := by ring
  have hzW : (kk + 1) * zz (cfg.workTapePos i) ≤ 2 * ((kk + 1) * B) := by
    calc (kk + 1) * zz (cfg.workTapePos i) ≤ (kk + 1) * (2 * B) :=
          Nat.mul_le_mul_left _ (zz_le hB1 hB2)
      _ = 2 * ((kk + 1) * B) := by ring
  have hBW : B ≤ (kk + 1) * B := Nat.le_mul_of_pos_left B (by omega)
  have hcV : cellA kk TB i (cfg.workTapePos i) ≤ V := by unfold cellA; omega
  have hcT : ∀ (j : Fin kk) (q : ℤ), TB ≤ cellA kk TB j q := by intro j q; unfold cellA; omega
  have hmT : (mid a cfg S).workTapes i = cfg.workTapes i := by simp [mid, hiS]
  have hmP : (mid a cfg S).workTapePos i = cfg.workTapePos i := by simp [mid, hiS]
  have hwr : ∃ s1, EW τ J V (wrCmd i.val (a.workTapes i).1) s s1 ∧
      s1.mem (cellA kk TB i (cfg.workTapePos i)) =
        symCode (newT a cfg i (cfg.workTapePos i)) ∧
      ∀ x, x ≠ 72 → x ≠ cellA kk TB i (cfg.workTapePos i) → s1.mem x = s.mem x := by
    unfold newT
    cases ho : (a.workTapes i).1 with
    | none =>
      refine ⟨s, EW.skip s, ?_, fun _ _ _ => rfl⟩
      rw [h.tape i, hmT]
    | some o =>
      have e1 := EW.const (τ := τ) (J := J) (V := V) s (d := 72) (c := symCode o) (by omega)
        (le_trans (symCode_le o) (by omega))
      have ha0 : (upd s 72 (symCode o)).mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i) :=
        by rw [upd_ne _ _ (by omega), hA]
      have e2 := EW.store (τ := τ) (J := J) (V := V) (upd s 72 (symCode o)) (a := 82 + 5 * i.val)
        (b := 72) (by omega) (by omega) (by rw [ha0]; exact hcV)
        (by rw [upd_eq]; exact le_trans (symCode_le o) (by omega))
      rw [ha0, upd_eq] at e2
      refine ⟨_, EW.seq e1 e2, ?_, ?_⟩
      · rw [upd_eq]; simp
      · intro x h72 hx; rw [upd_ne _ _ hx, upd_ne _ _ h72]
  obtain ⟨s1, e1, hc1, hf1⟩ := hwr
  have hs1pp : s1.mem (80 + 5 * i.val) = (cfg.workTapePos i).toNat := by
    rw [hf1 _ (by omega) (by have := hcT i (cfg.workTapePos i); omega), h.pp i, hmP]
  have hs1np : s1.mem (81 + 5 * i.val) = (-cfg.workTapePos i).toNat := by
    rw [hf1 _ (by omega) (by have := hcT i (cfg.workTapePos i); omega), h.np i, hmP]
  have hs10 : s1.mem 0 = 0 := by
    rw [hf1 _ (by omega) (by have := hcT i (cfg.workTapePos i); omega), h.m0]
  have hs164 : s1.mem 64 = 1 := by
    rw [hf1 _ (by omega) (by have := hcT i (cfg.workTapePos i); omega), h.one]
  obtain ⟨t, e2, htp, htn, hft⟩ := mv_spec (τ := τ) (J := J) (V := V) i.val (a.workTapes i).2
    (cfg.workTapePos i) B s1 hs1pp hs1np hs10 hs164 hB1 hB2 (by omega)
  have hlow : ∀ x, x < TB → x ≠ 72 → x ≠ 80 + 5 * i.val → x ≠ 81 + 5 * i.val →
      t.mem x = s.mem x := by
    intro x hx h72 h80 h81
    rw [hft x h80 h81, hf1 x h72 (by have := hcT i (cfg.workTapePos i); omega)]
  have hhigh : ∀ x, TB ≤ x → t.mem x = s1.mem x := by
    intro x hx; exact hft x (by omega) (by omega)
  refine ⟨t, EW.seq e1 e2, ?_, hlow⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow 0 (by omega) (by omega) (by omega) (by omega)]; exact h.m0
  · rw [hlow 1 (by omega) (by omega) (by omega) (by omega)]; exact h.m1
  · rw [hlow 2 (by omega) (by omega) (by omega) (by omega)]; exact h.m2
  · rw [hlow 3 (by omega) (by omega) (by omega) (by omega)]; exact h.m3
  · intro j hj; rw [hlow _ (by omega) (by omega) (by omega) (by omega)]; exact h.inp j hj
  · rw [hlow 64 (by omega) (by omega) (by omega) (by omega)]; exact h.one
  · rw [hlow 65 (by omega) (by omega) (by omega) (by omega)]; exact h.run
  · intro q hq; rw [hlow 66 (by omega) (by omega) (by omega) (by omega)]; exact h.st q hq
  · rw [hlow 68 (by omega) (by omega) (by omega) (by omega)]; exact h.ipos
  · rw [hlow 4 (by omega) (by omega) (by omega) (by omega)]; exact h.out
  · rw [hlow 69 (by omega) (by omega) (by omega) (by omega)]; exact h.oaddr
  · intro j
    by_cases hj : j = i
    · subst hj; rw [htp]; simp [mid]
    · have hjv : j.val ≠ i.val := fun e => hj (Fin.ext e)
      have := j.isLt
      rw [hlow _ (by omega) (by omega) (by omega) (by omega), h.pp j]
      simp [mid, hj]
  · intro j
    by_cases hj : j = i
    · subst hj; rw [htn]; simp [mid]
    · have hjv : j.val ≠ i.val := fun e => hj (Fin.ext e)
      have := j.isLt
      rw [hlow _ (by omega) (by omega) (by omega) (by omega), h.np j]
      simp [mid, hj]
  · intro j q
    rw [hhigh _ (hcT j q)]
    by_cases hj : j = i
    · subst hj
      by_cases hq : q = cfg.workTapePos j
      · subst hq; rw [hc1]; simp [mid]
      · have hne : cellA kk TB j q ≠ cellA kk TB j (cfg.workTapePos j) := by
          intro e; exact hq (cellA_inj j.isLt j.isLt e).2
        rw [hf1 _ (by have := hcT j q; omega) hne, h.tape j q, hmT]
        simp only [mid, Finset.mem_insert, true_or, if_true]
        unfold newT
        cases (a.workTapes j).1 with
        | none => rfl
        | some o => simp [hq]
    · have hne : cellA kk TB j q ≠ cellA kk TB i (cfg.workTapePos i) := by
        intro e
        exact hj (Fin.ext (cellA_inj j.isLt i.isLt e).1)
      rw [hf1 _ (by have := hcT j q; omega) hne, h.tape j q]
      simp [mid, hj]
  · intro j hj
    have hT : TB ≤ outA kk TB j := by unfold outA; omega
    rw [hhigh _ hT, hf1 _ (by omega) (Ne.symm (cellA_ne_outA i.isLt))]
    exact h.outc j hj
theorem tapes_spec {u : List Bool} {IB TB B : ℕ} {cfg : Cfg kk Bool State u}
    (a : Action kk Bool State) (hL : Lay kk u IB TB)
    (hB : ∀ i, -(B : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) ≤ V) :
    ∀ (l : List (Fin kk)), l.Nodup → ∀ (S : Finset (Fin kk)) (s : St), (∀ i ∈ l, i ∉ S) →
      Rel u IB TB (mid a cfg S) s →
      (∀ i ∈ l, s.mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i)) →
      ∃ t, EW τ J V (tapesCmd a l) s t ∧ Rel u IB TB (mid a cfg (S ∪ l.toFinset)) t ∧
        t.mem 0 = 0 := by
  intro l
  induction l with
  | nil => intro _ S s _ h _; exact ⟨s, EW.skip s, by simpa using h, h.m0⟩
  | cons i l ih =>
    intro hnd S s hS h hA
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨t1, e1, h1, hf1⟩ := tape_spec (τ := τ) (J := J) a S i (hS i (by simp)) hL h
      (hA i (by simp)) (hB i).1 (hB i).2 hV
    obtain ⟨t, e2, h2, h20⟩ := ih hnd'.2 (insert i S) t1
      (fun j hj => by
        rw [Finset.mem_insert]; rintro (e | e)
        · exact hnd'.1 (e ▸ hj)
        · exact hS j (by simp [hj]) e) h1
      (fun j hj => by
        have hji : j.val ≠ i.val := fun e => hnd'.1 ((Fin.ext e) ▸ hj)
        have := j.isLt
        rw [hf1 _ (by obtain ⟨hL1, hL2⟩ := hL; omega) (by omega) (by omega) (by omega)]
        exact hA j (by simp [hj]))
    refine ⟨t, EW.seq e1 e2, ?_, h20⟩
    have : insert i S ∪ l.toFinset = S ∪ (i :: l).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [← this]; exact h2
theorem Rel.setIpos {u : List Bool} {IB TB : ℕ} {c : Cfg kk Bool State u} {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB c s) (np : Fin (u.length + 2)) :
    Rel u IB TB { c with inputPos := np } (upd s 68 np.val) := by
  obtain ⟨hL1, hL2⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [upd_ne _ _ (by omega)]; exact h.m0
  · rw [upd_ne _ _ (by omega)]; exact h.m1
  · rw [upd_ne _ _ (by omega)]; exact h.m2
  · rw [upd_ne _ _ (by omega)]; exact h.m3
  · intro j hj; rw [upd_ne _ _ (by omega)]; exact h.inp j hj
  · rw [upd_ne _ _ (by omega)]; exact h.one
  · rw [upd_ne _ _ (by omega)]; exact h.run
  · intro q hq; rw [upd_ne _ _ (by omega)]; exact h.st q hq
  · rw [upd_eq]
  · rw [upd_ne _ _ (by omega)]; exact h.out
  · rw [upd_ne _ _ (by omega)]; exact h.oaddr
  · intro i; rw [upd_ne _ _ (by omega)]; exact h.pp i
  · intro i; rw [upd_ne _ _ (by omega)]; exact h.np i
  · intro i p; rw [upd_ne _ _ (by unfold cellA; omega)]; exact h.tape i p
  · intro j hj; rw [upd_ne _ _ (by unfold outA; omega)]; exact h.outc j hj
theorem in_spec {u : List Bool} {IB TB : ℕ} {c : Cfg kk Bool State u} {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB c s) (m : SignType) (hV : TB + 100 ≤ V) :
    ∃ t, EW τ J V (inCmd m) s t ∧
      Rel u IB TB { c with inputPos := moveInputPos c.inputPos m } t := by
  have hL' := hL
  obtain ⟨hL1, hL2⟩ := hL'
  have hp := c.inputPos.isLt
  have hv := val_moveInputPos_eq c.inputPos m
  have h68 := h.ipos
  cases m with
  | zero =>
    refine ⟨s, EW.skip s, ?_⟩
    have hz : moveInputPos c.inputPos SignType.zero = c.inputPos := moveInputPos_zero _
    rw [hz]; exact h
  | pos =>
    have hc : ((SignType.pos : SignType) : ℤ) = 1 := rfl
    rw [hc] at hv
    by_cases hle : c.inputPos.val ≤ u.length
    · have e := EW.add (τ := τ) (J := J) (V := V) s (d := 68) (a := 68) (b := 64) (by omega)
        (by omega) (by omega) (by rw [h.one]; omega)
      refine ⟨_, EW.iteT (by rw [h.m2]; omega) (by omega) (by omega) (by omega)
        (by rw [h.m2]; omega) e, ?_⟩
      have : s.mem 68 + s.mem 64 = (moveInputPos c.inputPos SignType.pos).val := by
        rw [h.one]; omega
      rw [this]; exact h.setIpos hL _
    · refine ⟨s, EW.iteF (by rw [h.m2]; omega) (by omega) (by omega) (by omega)
        (by rw [h.m2]; omega) (by rw [h.m0]; omega) (EW.skip s), ?_⟩
      have heq : moveInputPos c.inputPos SignType.pos = c.inputPos := Fin.ext (by omega)
      rw [heq]; exact h
  | neg =>
    have hc : ((SignType.neg : SignType) : ℤ) = -1 := rfl
    rw [hc] at hv
    have e := EW.monus (τ := τ) (J := J) (V := V) s (d := 68) (a := 68) (b := 64) (by omega)
      (by omega) (by omega) (by omega) (by rw [h.one]; omega)
    refine ⟨_, e, ?_⟩
    have : s.mem 68 - s.mem 64 = (moveInputPos c.inputPos SignType.neg).val := by
      rw [h.one]; omega
    rw [this]; exact h.setIpos hL _
theorem out_spec {u : List Bool} {IB TB B : ℕ} {c : Cfg kk Bool State u} {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB c s) (o : Option Bool) (hO : c.output.length ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) ≤ V) :
    ∃ t, EW τ J V (outCmd kk o) s t ∧
      Rel u IB TB { c with output := c.output ++ o.toList } t := by
  obtain ⟨hL1, hL2⟩ := hL
  have hW : (kk + 1) * (2 * B + 4) = 2 * ((kk + 1) * B) + 4 * kk + 4 := by ring
  cases o with
  | none => refine ⟨s, EW.skip s, ?_⟩; simpa using h
  | some b =>
    set L := c.output.length with hLdef
    have hLW : (kk + 1) * L ≤ (kk + 1) * B := Nat.mul_le_mul_left _ hO
    have hBW : B ≤ (kk + 1) * B := Nat.le_mul_of_pos_left B (by omega)
    have hb : b.toNat ≤ 1 := by cases b <;> simp
    have hoV : outA kk TB L ≤ V := by unfold outA; omega
    have e1 := EW.const (τ := τ) (J := J) (V := V) s (d := 72) (c := b.toNat) (by omega)
      (by omega)
    set s1 := upd s 72 b.toNat with hs1
    have hs169 : s1.mem 69 = outA kk TB L := by rw [hs1, upd_ne _ _ (by omega), h.oaddr]
    have e2 := EW.store (τ := τ) (J := J) (V := V) s1 (a := 69) (b := 72) (by omega) (by omega)
      (by rw [hs169]; exact hoV) (by rw [hs1, upd_eq]; omega)
    rw [hs169, hs1, upd_eq, ← hs1] at e2
    set s2 := upd s1 (outA kk TB L) b.toNat with hs2
    have e3 := EW.const (τ := τ) (J := J) (V := V) s2 (d := 72) (c := kk + 1) (by omega)
      (by omega)
    set s3 := upd s2 72 (kk + 1) with hs3
    have hs369 : s3.mem 69 = outA kk TB L := by
      rw [hs3, upd_ne _ _ (by omega), hs2, upd_ne _ _ (by unfold outA; omega), hs169]
    have hs372 : s3.mem 72 = kk + 1 := by rw [hs3, upd_eq]
    have e4 := EW.add (τ := τ) (J := J) (V := V) s3 (d := 69) (a := 69) (b := 72) (by omega)
      (by omega) (by omega) (by rw [hs369, hs372]; unfold outA; omega)
    rw [hs369, hs372] at e4
    set s4 := upd s3 69 (outA kk TB L + (kk + 1)) with hs4
    have hs44 : s4.mem 4 = L := by
      rw [hs4, upd_ne _ _ (by omega), hs3, upd_ne _ _ (by omega), hs2,
        upd_ne _ _ (by unfold outA; omega), hs1, upd_ne _ _ (by omega), h.out]
    have hs464 : s4.mem 64 = 1 := by
      rw [hs4, upd_ne _ _ (by omega), hs3, upd_ne _ _ (by omega), hs2,
        upd_ne _ _ (by unfold outA; omega), hs1, upd_ne _ _ (by omega), h.one]
    have e5 := EW.add (τ := τ) (J := J) (V := V) s4 (d := 4) (a := 4) (b := 64) (by omega)
      (by omega) (by omega) (by rw [hs44, hs464]; omega)
    rw [hs44, hs464] at e5
    refine ⟨_, EW.seq e1 (EW.seq e2 (EW.seq e3 (EW.seq e4 e5))), ?_⟩
    have hfr : ∀ x, x ≠ 4 → x ≠ 69 → x ≠ 72 → x ≠ outA kk TB L →
        (upd s4 4 (L + 1)).mem x = s.mem x := by
      intro x h4 h69 h72 hx
      rw [upd_ne _ _ h4, hs4, upd_ne _ _ h69, hs3, upd_ne _ _ h72, hs2, upd_ne _ _ hx, hs1,
        upd_ne _ _ h72]
    have hlen : (c.output ++ (some b).toList).length = L + 1 := by simp [hLdef]
    have hoT : ∀ j, TB ≤ outA kk TB j := by intro j; unfold outA; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr 0 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.m0
    · rw [hfr 1 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.m1
    · rw [hfr 2 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.m2
    · rw [hfr 3 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.m3
    · intro j hj
      rw [hfr _ (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.inp j hj
    · rw [hfr 64 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.one
    · rw [hfr 65 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.run
    · intro q hq
      rw [hfr 66 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.st q hq
    · rw [hfr 68 (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.ipos
    · rw [upd_eq]; exact hlen.symm
    · rw [upd_ne _ _ (by omega), hs4, upd_eq]
      show outA kk TB L + (kk + 1) = outA kk TB (c.output ++ (some b).toList).length
      rw [hlen]; unfold outA; ring
    · intro i
      rw [hfr _ (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.pp i
    · intro i
      rw [hfr _ (by omega) (by omega) (by omega) (by have := hoT L; omega)]; exact h.np i
    · intro i p
      rw [hfr _ (by have : TB ≤ cellA kk TB i p := by unfold cellA; omega
                    omega)
        (by have : TB ≤ cellA kk TB i p := by unfold cellA; omega
            omega)
        (by have : TB ≤ cellA kk TB i p := by unfold cellA; omega
            omega) (cellA_ne_outA i.isLt)]
      exact h.tape i p
    · intro j hj
      rw [hlen] at hj
      show (upd s4 4 (L + 1)).mem (outA kk TB j) = ((c.output ++ [b])[j]!).toNat
      by_cases hjL : j = L
      · subst hjL
        rw [upd_ne _ _ (by have := hoT L; omega), hs4,
          upd_ne _ _ (by have := hoT L; omega), hs3,
          upd_ne _ _ (by have := hoT L; omega), hs2, upd_eq,
          getElem!_pos (c.output ++ [b]) L (by simp [hLdef])]
        simp [hLdef]
      · have hjl : j < L := by omega
        have hne : outA kk TB j ≠ outA kk TB L := fun e => hjL (outA_inj e)
        rw [hfr _ (by have := hoT j; omega) (by have := hoT j; omega)
          (by have := hoT j; omega) hne, h.outc j hjl,
          getElem!_pos (c.output ++ [b]) j (by simp; omega), getElem!_pos c.output j hjl,
          List.getElem_append_left]
theorem st_spec {u : List Bool} {IB TB : ℕ} {c : Cfg kk Bool State u} {s : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB c s) (hrun : c.state ≠ none) (st : Option State)
    (hV : 100 + Fintype.card State ≤ V) :
    ∃ t, EW τ J V (stCmd st) s t ∧ Rel u IB TB { c with state := st } t := by
  obtain ⟨hL1, hL2⟩ := hL
  have hT : ∀ (i : Fin kk) (p : ℤ), 66 < cellA kk TB i p := by intro i p; unfold cellA; omega
  have hT' : ∀ j, 66 < outA kk TB j := by intro j; unfold outA; omega
  cases st with
  | none =>
    refine ⟨_, EW.const s (by omega) (by omega), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [upd_ne _ _ (by omega)]; exact h.m0
    · rw [upd_ne _ _ (by omega)]; exact h.m1
    · rw [upd_ne _ _ (by omega)]; exact h.m2
    · rw [upd_ne _ _ (by omega)]; exact h.m3
    · intro j hj; rw [upd_ne _ _ (by omega)]; exact h.inp j hj
    · rw [upd_ne _ _ (by omega)]; exact h.one
    · rw [upd_eq]; simp
    · intro q hq; simp at hq
    · rw [upd_ne _ _ (by omega)]; exact h.ipos
    · rw [upd_ne _ _ (by omega)]; exact h.out
    · rw [upd_ne _ _ (by omega)]; exact h.oaddr
    · intro i; rw [upd_ne _ _ (by omega)]; exact h.pp i
    · intro i; rw [upd_ne _ _ (by omega)]; exact h.np i
    · intro i p; rw [upd_ne _ _ (by have := hT i p; omega)]; exact h.tape i p
    · intro j hj; rw [upd_ne _ _ (by have := hT' j; omega)]; exact h.outc j hj
  | some q' =>
    have hq' := (Fintype.equivFin State q').isLt
    refine ⟨_, EW.const s (by omega) (by omega), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [upd_ne _ _ (by omega)]; exact h.m0
    · rw [upd_ne _ _ (by omega)]; exact h.m1
    · rw [upd_ne _ _ (by omega)]; exact h.m2
    · rw [upd_ne _ _ (by omega)]; exact h.m3
    · intro j hj; rw [upd_ne _ _ (by omega)]; exact h.inp j hj
    · rw [upd_ne _ _ (by omega)]; exact h.one
    · rw [upd_ne _ _ (by omega), h.run]; simp [hrun]
    · intro q hq; simp only [Option.some.injEq] at hq; subst hq; rw [upd_eq]
    · rw [upd_ne _ _ (by omega)]; exact h.ipos
    · rw [upd_ne _ _ (by omega)]; exact h.out
    · rw [upd_ne _ _ (by omega)]; exact h.oaddr
    · intro i; rw [upd_ne _ _ (by omega)]; exact h.pp i
    · intro i; rw [upd_ne _ _ (by omega)]; exact h.np i
    · intro i p; rw [upd_ne _ _ (by have := hT i p; omega)]; exact h.tape i p
    · intro j hj; rw [upd_ne _ _ (by have := hT' j; omega)]; exact h.outc j hj
theorem leaf_spec {u : List Bool} {IB TB B : ℕ} {cfg : Cfg kk Bool State u} {s : St}
    (a : Action kk Bool State) (hL : Lay kk u IB TB) (h : Rel u IB TB cfg s)
    (hA : ∀ i : Fin kk, s.mem (82 + 5 * i.val) = cellA kk TB i (cfg.workTapePos i))
    (hrun : cfg.state ≠ none)
    (hB : ∀ i, -(B : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ B)
    (hO : cfg.output.length ≤ B)
    (hV : TB + 10 * kk + 200 + (kk + 1) * (2 * B + 4) + Fintype.card State ≤ V) :
    ∃ t, EW τ J V (leafCmd kk a) s t ∧ t.mem 0 = 0 ∧ Rel u IB TB (a.apply cfg) t := by
  have h' : Rel u IB TB (mid a cfg ∅) s := by rw [mid_empty]; exact h
  obtain ⟨t1, e1, h1, _⟩ := tapes_spec (τ := τ) (J := J) (V := V) a hL hB (by omega)
    (List.finRange kk) (List.nodup_finRange kk) ∅ s (by simp) h' (fun i _ => hA i)
  obtain ⟨t2, e2, h2⟩ := in_spec (τ := τ) (J := J) (V := V) hL h1 a.inputTape (by omega)
  obtain ⟨t3, e3, h3⟩ := out_spec (τ := τ) (J := J) (V := V) (B := B) hL h2 a.output hO
    (by omega)
  obtain ⟨t4, e4, h4⟩ := st_spec (τ := τ) (J := J) (V := V) hL h3 hrun a.state (by omega)
  refine ⟨t4, EW.seq e1 (EW.seq e2 (EW.seq e3 e4)), h4.m0, ?_⟩
  have hcfg : ({ ({ ({ mid a cfg (∅ ∪ (List.finRange kk).toFinset) with
      inputPos := moveInputPos (mid a cfg (∅ ∪ (List.finRange kk).toFinset)).inputPos
        a.inputTape }) with
      output := (mid a cfg (∅ ∪ (List.finRange kk).toFinset)).output ++ a.output.toList }) with
      state := a.state } : Cfg kk Bool State u) = a.apply cfg := by
    apply Cfg.ext
    · rfl
    · rfl
    · funext j
      cases hj : (a.workTapes j).1 <;> simp [mid, newT, hj, Action.apply_workTapes]
    · funext j
      simp [mid, Action.apply_workTapePos]
    · rfl
  rw [← hcfg]; exact h4
end Leaf
end HSK.RAM

end


