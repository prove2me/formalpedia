-- Prove2me | Definitions.hex_22.hex_d2.Def_LinearSetReconciliation327_Main_ZR_PhB3
-- name    : LinearSetReconciliation327_Main_ZR_PhB3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:54:47.161169+00:00
-- url     : https://prove2.me/theorems/22d27a56-7285-57d0-8fe3-ce0cba4b9fc1
-- title:
--   Theorem 6.5 library chunk PhB3
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_bb.hex_d3.Def_LinearSetReconciliation327_Main_ZR_PhB2

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
section Pred
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem filt_hint_eq (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {x : Finset ℕ} {m : ℕ → ℕ} (hwok : WordOK E D x m (s / D.P.w) (s % D.P.w))
    (hmm : ∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
      m ((lay E).MM + j.val) < 2 ^ E.W) :
    (List.range D.P.d).filter (hintB E m) = D.hintList x ⟨s, hs⟩ := by
  rw [hintList_eq]
  refine List.filter_congr (fun v hv => ?_)
  have hvd : v < D.P.d := List.mem_range.1 hv
  have := (pred_iff hM hR hs hwok ⟨v, hvd⟩ (hmm ⟨v, hvd⟩)).1
  by_cases h : hintB E m v = true
  · rw [h]; symm; simp only [decide_eq_true_eq]; exact ⟨hvd, this.1 h⟩
  · rw [Bool.not_eq_true] at h; rw [h]; symm
    simp only [decide_eq_false_iff_not, not_exists]
    intro h' he
    have := this.2 he
    rw [h] at this; exact absurd this (by decide)
theorem filt_one_eq (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {x : Finset ℕ} {m : ℕ → ℕ} (hwok : WordOK E D x m (s / D.P.w) (s % D.P.w))
    (hmm : ∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
      m ((lay E).MM + j.val) < 2 ^ E.W) :
    ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).toFinset =
      D.sch.exactP D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell) := by
  ext v
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  unfold RowScheme.exactP
  rw [mem_rowsWhere]
  constructor
  · rintro ⟨hvd, h⟩
    exact ⟨hvd, ((pred_iff hM hR hs hwok ⟨v, hvd⟩ (hmm ⟨v, hvd⟩)).2).1 h⟩
  · rintro ⟨hvd, h⟩
    exact ⟨hvd, ((pred_iff hM hR hs hwok ⟨v, hvd⟩ (hmm ⟨v, hvd⟩)).2).2 h⟩
end Pred
theorem phb_step_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) : ∀ i, (step P Ec s).regs i ≤ B := by
  intro i
  have hw : ∀ (d : Fin 16) (v : ℕ), Function.update s.regs d (v % 2 ^ Ec.W) i ≤ B := by
    intro d v; rw [Function.update_apply]; split_ifs
    · exact le_trans (Nat.mod_lt _ (by positivity)).le hB
    · exact h i
  unfold step
  split <;> first | exact h i | exact hw _ _
theorem phb_iter_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) (k : ℕ) : ∀ i, ((step P Ec)^[k] s).regs i ≤ B := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact phb_step_regs_le hB ih
theorem count_map_range (f : ℕ → ℕ) (n j : ℕ) :
    List.count j ((List.range n).map f) = ((List.range n).filter (fun i => decide (f i = j))).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1
theorem count_nodup (l : List ℕ) (h : l.Nodup) (j : ℕ) : List.count j l = if j ∈ l then 1 else 0 := by
  split_ifs with hj
  · exact List.count_eq_one_of_mem h hj
  · exact List.count_eq_zero_of_not_mem hj
theorem mem_out_iff {N : ℕ} {S : Finset ℕ} {s' : RAMState} (h : OutputsSupport s' (vecOf N S)) (v : ℕ) :
    v ∈ outList s' ↔ v < N ∧ v ∈ S := by
  rw [h.2]
  constructor
  · rintro ⟨i, rfl, hi⟩
    refine ⟨i.isLt, ?_⟩
    by_contra hn; simp [vecOf, hn] at hi
  · rintro ⟨hv, hS⟩
    exact ⟨⟨v, hv⟩, rfl, by simp [vecOf, hS]⟩
theorem out_len_le {N : ℕ} {S : Finset ℕ} {s' : RAMState} (h : OutputsSupport s' (vecOf N S)) :
    (outList s').length ≤ N := by
  rw [← List.toFinset_card_of_nodup h.1]
  calc (outList s').toFinset.card ≤ (Finset.range N).card :=
        Finset.card_le_card (fun v hv => by
          rw [List.mem_toFinset, mem_out_iff h] at hv; exact Finset.mem_range.2 hv.1)
    _ = N := Finset.card_range _
section Child
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem block_child (D : M2 F) {s : ℕ} (hs : s < D.P.ell) (x : Finset ℕ) (y : Fin D.Mtot → ZMod 2)
    (hBl : BlocksOK D x y) :
    blockOf (D.yAt y x (s + 1)) (boOf D.Ms s) (D.Ms ⟨s, hs⟩) =
      D.Hs ⟨s, hs⟩ (vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell))) := by
  have e1 := yAt_succ D y x ⟨s, hs⟩
  have e2 := blockOf_yAt_child D y x ⟨s, hs⟩
  have hb : boOf D.Ms s + D.Ms ⟨s, hs⟩ ≤ D.Mtot := by
    have : boOf D.Ms s + D.Ms ⟨s, hs⟩ ≤ D.boCR := boOf_succ_le D ⟨s, hs⟩
    have : D.Mtot = D.boCR + D.R := rfl
    omega
  dsimp only at e1 e2
  rw [e1, blockOf_add, e2, hBl.1 ⟨s, hs⟩, blockOf_embedBlock_self _ hb, ← map_add,
    vecOf_exactChildInput]
theorem c0_eq (hM : M2OK progs E D) {s : ℕ} (hs : s < D.P.ell) (x : Finset ℕ)
    (y : Fin D.Mtot → ZMod 2) (hBl : BlocksOK D x y) :
    c0Of (tplAt E.det s) (tplAt E.det s).pw (D.hintList x ⟨s, hs⟩).length (D.yAt y x (s + 1))
        (D.hintList x ⟨s, hs⟩) =
      decoderStart (D.Ws ⟨s, hs⟩)
        (D.Hs ⟨s, hs⟩ (vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell))))
        (D.hintList x ⟨s, hs⟩) := by
  obtain ⟨t1, t2, t3, t4, -, -, -⟩ := hM.tplC ⟨s, hs⟩
  simp only [kapChild] at t1 t2 t3 t4
  unfold c0Of decoderStart initState
  congr 1
  · funext r
    by_cases h0 : r = 0
    · subst h0; rfl
    by_cases h1 : r = 1
    · subst h1; simp [t2]
    by_cases h2 : r = 2
    · subst h2; rfl
    have h1' : r.val ≠ 1 := fun h => h1 (Fin.ext h)
    have h2' : r.val ≠ 2 := fun h => h2 (Fin.ext h)
    simp [h0, h1, h2, h1', h2']
  · funext a
    unfold hintMem
    rw [t2]
    split_ifs with ha
    · rw [t1, t3, packMem_blockOf_congr _ _ _ t4, block_child D hs x y hBl]
    · rfl
theorem child_res (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {x : Finset ℕ} {c0 : RAMState} {g : Cfg} {m3 : ℕ → ℕ}
    (hc0 : c0 = decoderStart (D.Ws ⟨s, hs⟩)
        (D.Hs ⟨s, hs⟩ (vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell))))
        (D.hintList x ⟨s, hs⟩))
    (hCG : ChildGood progs E D x ⟨s, hs⟩)
    (hres : DecRes E (progs.getD kHdec []) (D.Ecs ⟨s, hs⟩) (tplAt E.det s) c0 g m3) :
    ∃ s' : RAMState,
      OutputsSupport s' (vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell))) ∧
      m3 (cfgOf E + 32) = 1 ∧ (∀ i : Fin 16, m3 (cfgOf E + 16 + i.val) = s'.regs i) ∧
      (∀ a < (tplAt E.det s).vsize, VV E.W m3 g a = s'.mem a) ∧
      (∀ a, (tplAt E.det s).vsize ≤ a → s'.mem a = 0) ∧
      (∀ i, s'.regs i ≤ 2 ^ D.Ws ⟨s, hs⟩) := by
  obtain ⟨s', hH, hOS⟩ := hCG
  rw [← hc0] at hH
  rcases hres with ⟨kk, hkk, hhalt, hfirst, hst, hregs, hVV, hz, -⟩ | ⟨hnh, -⟩
  · obtain ⟨e, -⟩ := first_halt_eq _ _ _ c0 s' hH kk hhalt hfirst
    rw [e] at hregs hVV hz
    refine ⟨s', hOS, hst, hregs, hVV, hz, ?_⟩
    rw [← e]
    obtain ⟨-, -, -, -, -, -, t7⟩ := hM.tplC ⟨s, hs⟩
    refine phb_iter_regs_le (by rw [t7]) ?_ kk
    intro i
    have hpw := hR.pwC_le ⟨s, hs⟩
    have hd := (hR.Ws_le ⟨s, hs⟩).2.2
    have hl : (D.hintList x ⟨s, hs⟩).length ≤ D.P.d := by
      unfold M2.hintList
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans List.length_finRange.le
    rw [hc0]
    simp only [decoderStart, initState]
    split_ifs <;> omega
  · obtain ⟨k, hk, hks, hkh⟩ := hH
    exact absurd (hks ▸ hkh) (hnh k (by exact_mod_cast hk))
end Child
theorem bd_ind {E : RAMEnv} {d Ws : ℕ} {S : Finset ℕ} {m3 : ℕ → ℕ} {g : Cfg} {s' : RAMState}
    {vs : ℕ} (hcfg : cfgOf E = vbOf E + 128) (hOS : OutputsSupport s' (vecOf d S))
    (hst : m3 (cfgOf E + 32) = 1)
    (hregs : ∀ i : Fin 16, m3 (cfgOf E + 16 + i.val) = s'.regs i)
    (hvs : m3 (vbOf E + 139) = vs) (hvsP : vs < 2 ^ E.W)
    (hVV : ∀ a < vs, VV E.W m3 g a = s'.mem a) (hz : ∀ a, vs ≤ a → s'.mem a = 0)
    (hbd : ∀ i, s'.regs i ≤ 2 ^ Ws) (hWs : 2 ^ Ws + 2 ^ Ws < 2 ^ E.W) (hdW : d ≤ 2 ^ Ws) :
    (m3 (vbOf E + 160) % 2 ^ E.W ≠ 0 ∧ m3 (vbOf E + 145) % 2 ^ E.W ≤ d) ∧
    ∀ j < d, cntV E m3 g (m3 (vbOf E + 145) % 2 ^ E.W) j % 2 = if j ∈ S then 1 else 0 := by
  have h160 : m3 (vbOf E + 160) = 1 := by
    rw [show vbOf E + 160 = cfgOf E + 32 by omega]; exact hst
  have h144 : m3 (vbOf E + 144) = s'.regs 0 := by
    rw [show vbOf E + 144 = cfgOf E + 16 + (0 : Fin 16).val by rw [hcfg]; rfl]; exact hregs 0
  have h145 : m3 (vbOf E + 145) = s'.regs 1 := by
    rw [show vbOf E + 145 = cfgOf E + 16 + (1 : Fin 16).val by rw [hcfg]; rfl]; exact hregs 1
  have hlenE : (outList s').length = s'.regs 1 := by simp [outList]
  have hlen : s'.regs 1 ≤ d := by rw [← hlenE]; exact out_len_le hOS
  have h0 := hbd 0
  have hP2 : 2 ≤ 2 ^ E.W := by have := Nat.one_le_two_pow (n := Ws); omega
  refine ⟨⟨by rw [h160, Nat.mod_eq_of_lt (by omega)]; omega,
    by rw [h145, Nat.mod_eq_of_lt (show s'.regs 1 < 2 ^ E.W by omega)]; exact hlen⟩, fun j hj => ?_⟩
  rw [h145, Nat.mod_eq_of_lt (show s'.regs 1 < 2 ^ E.W by omega)]
  have hout : ∀ i < s'.regs 1, outV E m3 g i = s'.mem (s'.regs 0 + i) := by
    intro i hi
    have hmem : s'.mem (s'.regs 0 + i) ∈ outList s' :=
      List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have hlt := ((mem_out_iff hOS _).1 hmem).1
    unfold outV
    rw [h144, hvs, Nat.mod_eq_of_lt hvsP, Nat.mod_eq_of_lt (by omega : s'.regs 0 < 2 ^ E.W),
      Nat.mod_eq_of_lt (by omega : s'.regs 0 + i < 2 ^ E.W)]
    split_ifs with h
    · rw [hVV _ h]; exact Nat.mod_eq_of_lt (by omega)
    · rw [hz _ (by omega)]
  unfold cntV
  rw [List.filter_congr (fun i hi => by rw [hout i (List.mem_range.1 hi)]),
    ← count_map_range (fun i => s'.mem (s'.regs 0 + i))]
  change List.count j (outList s') % 2 = _
  rw [count_nodup _ hOS.1]
  by_cases hS : j ∈ S
  · rw [if_pos ((mem_out_iff hOS j).2 ⟨hj, hS⟩), if_pos hS]
  · rw [if_neg (fun h => hS ((mem_out_iff hOS j).1 h).2), if_neg hS]
theorem row_col_inj {ℓ j j' a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) (h : j * ℓ + a = j' * ℓ + b) :
    j = j' ∧ a = b := by
  have hl : 0 < ℓ := by omega
  have e1 : (j * ℓ + a) / ℓ = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt ha, Nat.add_zero]
  have e2 : (j' * ℓ + b) / ℓ = j' := by
    rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hj : j = j' := by rw [← e1, ← e2, h]
  subst hj; exact ⟨rfl, by omega⟩
theorem bit_eq_val (b : ℕ) (hb : b < 2) (z : ZMod 2) : ((b : ZMod 2) = z ↔ b = z.val) := by
  rcases zmod2_cases' z with rfl | rfl <;> interval_cases b <;> decide
theorem mm_new {P x b v : ℕ} (hP : 2 ≤ P) (hPp : ∃ n, P = 2 ^ n) (hx : x < P) (hb : b < 2) (hv : v < 2) :
    (x % P ||| ((b ^^^ v) % P)) % P = 0 ↔ x = 0 ∧ b = v := by
  obtain ⟨n, rfl⟩ := hPp
  have hbv : b ^^^ v < 2 := by
    interval_cases b <;> interval_cases v <;> decide
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : b ^^^ v < 2 ^ n),
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx (by omega)), Nat.or_eq_zero_iff]
  have : b ^^^ v = 0 ↔ b = v := by interval_cases b <;> interval_cases v <;> decide
  rw [this]
section Corr
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem cbit_val (D : M2 F) {s : ℕ} (hs : s < D.P.ell) (x : Finset ℕ) (j : Fin D.P.d) :
    (D.cbitN x j s).val = if j.val ∈ D.sch.column D.lr x (⟨s, hs⟩ : Fin D.P.ell) then 1 else 0 := by
  have e := colVec_eq_cbitN D x ⟨s, hs⟩ j
  dsimp only at e
  rw [← e]
  have hmem : j.val ∈ D.sch.column D.lr x (⟨s, hs⟩ : Fin D.P.ell) ↔
      D.colVec x ⟨s, hs⟩ j = 1 := by
    unfold RowScheme.column; rw [mem_rowsWhere]; constructor
    · rintro ⟨hj, h'⟩; exact h'
    · intro h; exact ⟨j.isLt, h⟩
  by_cases hm : j.val ∈ D.sch.column D.lr x (⟨s, hs⟩ : Fin D.P.ell)
  · rw [if_pos hm, hmem.1 hm]; rfl
  · rw [if_neg hm]
    rcases zmod2_cases' (D.colVec x ⟨s, hs⟩ j) with h | h
    · rw [h]; rfl
    · exact absurd (hmem.2 h) hm
end Corr
section Final
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem phb_corr (hM : M2OK progs E D) (hR : Room2 E D) {s : ℕ} (hs : s < D.P.ell)
    {m m3 m4 m5 : ℕ → ℕ} {g : Cfg} {y0 : Fin D.Mtot → ZMod 2}
    (hy0 : PayOK E D m y0)
    (hBP : ∀ j < D.P.d, m4 (adr E D.P.d D.P.ell 3 + j) = if oneB E (s % D.P.w) m j then 1 else 0)
    (hBD : ∀ j < D.P.d, m4 (adr E D.P.d D.P.ell 4 + j) =
      if m3 (vbOf E + 160) % 2 ^ E.W ≠ 0 ∧ m3 (vbOf E + 145) % 2 ^ E.W ≤ D.P.d then
        cntV E m3 g (m3 (vbOf E + 145) % 2 ^ E.W) j % 2 else 0)
    (hlow : ∀ z, E.det dFree ≤ z → z < adr E D.P.d D.P.ell 3 → m4 z = m z)
    (hPR5 : ∀ j < D.P.d, m5 (E.det dFree + j * D.P.ell + s) = prV E D.P.d D.P.ell m4 j ∧
        m5 (adr E D.P.d D.P.ell 2 + j) = mmV E D.P.d D.P.ell (s % D.P.w) m4 j)
    (hfr5 : ∀ z, z ≠ vbOf E + 6 → (∀ j < D.P.d, z ≠ E.det dFree + j * D.P.ell + s ∧
        z ≠ adr E D.P.d D.P.ell 2 + j) → m5 z = m4 z)
    (hpay : ∀ a < wordsOf E.W D.Mtot, m5 a = packMem E.W
      (y0 + togAcc D s hs ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).toFinset) a)
    (hcfg : cfgOf E = vbOf E + 128)
    (hvs : m3 (vbOf E + 139) = (tplAt E.det s).vsize)
    (hres : DecRes E (progs.getD kHdec []) (D.Ecs ⟨s, hs⟩) (tplAt E.det s)
        (c0Of (tplAt E.det s) (tplAt E.det s).pw ((List.range D.P.d).filter (hintB E m)).length
          (y0 + togAcc D s hs ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).toFinset)
          ((List.range D.P.d).filter (hintB E m))) g m3)
    (x : Finset ℕ) (y : Fin D.Mtot → ZMod 2) (hBl : BlocksOK D x y) (hZ : ZOK E D x m s)
    (hW : WordOK E D x m (s / D.P.w) (s % D.P.w))
    (hMM : ∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
      m ((lay E).MM + j.val) < 2 ^ E.W)
    (hPay : PayOK E D m (D.yAt y x s)) (hCG : ChildGood progs E D x ⟨s, hs⟩) :
    ZOK E D x m5 (s + 1) ∧ WordOK E D x m5 (s / D.P.w) (s % D.P.w + 1) ∧
      PayOK E D m5 (D.yAt y x (s + 1)) ∧ (∀ j : Fin D.P.d, m5 ((lay E).MM + j.val) < 2 ^ E.W) := by
  have C := mkCx hM hR hs
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have hW0 : 0 < E.W := by have := C.W8; omega
  have hy : y0 = D.yAt y x s :=
    phb_packMem_inj E.W hW0 _ _ (fun a ha => by rw [← hy0 a ha, hPay a ha])
  have hHJ := filt_hint_eq hM hR hs hW hMM
  have hPJ := filt_one_eq hM hR hs hW hMM
  have hy2 : y0 + togAcc D s hs ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).toFinset =
      D.yAt y x (s + 1) := by
    rw [hy, hPJ]; unfold togAcc
    have := yAt_succ D y x ⟨s, hs⟩; dsimp only at this; rw [this]
  rw [hHJ, hy2] at hres
  obtain ⟨s', hOS, hst, hregs, hVV, hz, hbd⟩ := child_res hM hR hs (c0_eq hM hs x y hBl) hCG hres
  obtain ⟨w1, w2, w3⟩ := hR.Ws_le ⟨s, hs⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hM.tplC ⟨s, hs⟩
  simp only [kapChild] at t5
  have hW4 : 2 ^ D.Ws ⟨s, hs⟩ * 2 ^ 2 ≤ 2 ^ E.W := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) w1
  have hWs : 2 ^ D.Ws ⟨s, hs⟩ + 2 ^ D.Ws ⟨s, hs⟩ < 2 ^ E.W := by
    have := Nat.one_le_two_pow (n := D.Ws ⟨s, hs⟩); omega
  have hvsP : (tplAt E.det s).vsize < 2 ^ E.W := by
    have := Nat.one_le_two_pow (n := D.Ws ⟨s, hs⟩); rw [t5]; omega
  obtain ⟨hcond, hcnt⟩ := bd_ind hcfg hOS hst hregs hvs hvsP hVV hz hbd hWs w3
  have hprv : ∀ j : Fin D.P.d, prV E D.P.d D.P.ell m4 j = (D.cbitN x j s).val := by
    intro j
    have hone := (pred_iff hM hR hs hW j (hMM j)).2
    have hP' : oneB E (s % D.P.w) m j = true ↔
        j.val ∈ D.sch.exactP D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell) := by
      rw [hone]; unfold RowScheme.exactP; rw [mem_rowsWhere]
      exact ⟨fun h => ⟨j.isLt, h⟩, fun ⟨_, h⟩ => h⟩
    unfold prV
    rw [hBP j j.isLt, hBD j j.isLt, if_pos hcond, hcnt j j.isLt, cbit_val D hs x j]
    by_cases hA : j.val ∈ D.sch.column D.lr x (⟨s, hs⟩ : Fin D.P.ell) <;>
      by_cases hB : j.val ∈ D.sch.exactP D.lr x ∅ (⟨s, hs⟩ : Fin D.P.ell)
    · rw [if_pos (hP'.2 hB)]; simp [hA, hB, hW0, RowScheme.exactChildInput, Finset.mem_symmDiff]
    · rw [if_neg (fun h => hB (hP'.1 h))]; simp [hA, hB, hW0, RowScheme.exactChildInput, Finset.mem_symmDiff]
    · rw [if_pos (hP'.2 hB)]; simp [hA, hB, hW0, RowScheme.exactChildInput, Finset.mem_symmDiff]
    · rw [if_neg (fun h => hB (hP'.1 h))]; simp [hA, hB, hW0, RowScheme.exactChildInput, Finset.mem_symmDiff]
  have hfrj : ∀ z, z ≠ vbOf E + 6 → (E.det dFree + D.P.d * D.P.ell ≤ z ∨ z < E.det dFree) →
      (z < adr E D.P.d D.P.ell 2 ∨ adr E D.P.d D.P.ell 3 ≤ z) → m5 z = m4 z := by
    intro z z6 h1 h2
    refine hfr5 z z6 (fun j' hj' => ⟨?_, by unfold adr at h2 ⊢; omega⟩)
    have := C.jl_lt hj'; omega
  refine ⟨fun j s' hs' hsl => ?_, fun j => ?_, fun a ha' => by rw [hpay a ha', hy2], fun j => ?_⟩
  · rw [lay_PR]
    have hjl : j.val * D.P.ell + s' < D.P.d * D.P.ell := by
      have : (j.val + 1) * D.P.ell ≤ D.P.d * D.P.ell := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at this; omega
    by_cases hss : s' < s
    · have hne : ∀ j' < D.P.d, E.det dFree + j.val * D.P.ell + s' ≠ E.det dFree + j' * D.P.ell + s ∧
          E.det dFree + j.val * D.P.ell + s' ≠ adr E D.P.d D.P.ell 2 + j' := by
        intro j' hj'
        refine ⟨fun h => ?_, by unfold adr; omega⟩
        have := (row_col_inj hsl hs (by omega : j.val * D.P.ell + s' = j' * D.P.ell + s)).2
        omega
      rw [hfr5 _ (by omega) hne, hlow _ (by omega) (by unfold adr; omega)]
      exact hZ j s' hss hsl
    · have : s' = s := by omega
      subst this
      rw [(hPR5 j j.isLt).1, hprv]
  · obtain ⟨hn, hsome⟩ := hW j
    have hj := j.isLt
    have hCF : m5 ((lay E).CF + j.val) = m ((lay E).CF + j.val) := by
      rw [C.lay_CF, hfrj _ (by unfold adr; omega) (by unfold adr; omega) (by unfold adr; omega),
        hlow _ (by unfold adr; omega) (by unfold adr; omega)]
    have hCW : m5 ((lay E).CW + j.val) = m ((lay E).CW + j.val) := by
      rw [C.lay_CW, hfrj _ (by unfold adr; omega) (by unfold adr; omega) (by unfold adr; omega),
        hlow _ (by unfold adr; omega) (by unfold adr; omega)]
    refine ⟨fun h => by rw [hCF]; exact hn h, fun C' hC => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsome C' hC
    refine ⟨by rw [hCF]; exact h1, by rw [hCW]; exact h2, ?_⟩
    have hcw : D.cwA j (s / D.P.w) C' < 2 ^ E.W :=
      lt_trans (cwA_lt D j _ C') (w_pow_lt hM hR)
    rw [C.lay_MM, (hPR5 j j.isLt).2]
    unfold mmV
    rw [hlow (adr E D.P.d D.P.ell 2 + j.val) (by unfold adr; omega) (by unfold adr; omega),
      hlow (adr E D.P.d D.P.ell 0 + j.val) (by unfold adr; omega) (by unfold adr; omega),
      ← C.lay_MM, ← C.lay_CW, h2, hprv j, Nat.mod_eq_of_lt hcw,
      mm_new (by omega) ⟨E.W, rfl⟩ (hMM j C' hC) (Nat.mod_lt _ two_pos) (ZMod.val_lt _), h3]
    constructor
    · rintro ⟨hall, hb⟩ k' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · exact hall k' hk'
      · rw [Nat.div_add_mod']; exact (bit_eq_val _ (Nat.mod_lt _ two_pos) _).2 hb
    · intro hall
      refine ⟨fun k' hk' => hall k' (by omega), ?_⟩
      have := hall (s % D.P.w) (by omega)
      rw [Nat.div_add_mod'] at this
      exact (bit_eq_val _ (Nat.mod_lt _ two_pos) _).1 this
  · rw [C.lay_MM, (hPR5 j j.isLt).2]; exact Nat.mod_lt _ (by positivity)
end Final
noncomputable def phColumnImpl : St := .seq ph1 (.seq ph2 (.seq ph3 (.seq ph4 ph5)))
theorem phb_le_mul_wordsOf (W M : ℕ) (hW : 0 < W) : M ≤ wordsOf W M * W := by
  unfold wordsOf
  have := Nat.lt_div_mul_add (a := M + W - 1) hW
  omega
theorem phb_wordsOf_mul_le (W M : ℕ) : wordsOf W M * W ≤ M + W - 1 :=
  Nat.div_mul_le_self _ _
section Main
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem wp_phColumn_impl (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ}
    {h s : ℕ} (hs : s < D.P.ell) (hb : Base2 E D m h) (hsc : m (scal E sCol) = s)
    (hroom : h + rsM E * (D.P.d + 1) ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * (D.P.d + 1)) → m' (scal E sCol) = s →
      c ≤ cK * (D.P.d * ((tplAt E.det (kapChild s)).fuelUp + 1) +
        (tplAt E.det (kapChild s)).fuelDec + D.P.d + 1) →
      (∀ x y, x ⊆ range D.P.n → BlocksOK D x y → ZOK E D x m s →
        WordOK E D x m (s / D.P.w) (s % D.P.w) →
        (∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
          m ((lay E).MM + j.val) < 2 ^ E.W) →
        PayOK E D m (D.yAt y x s) →
        ChildGood progs E D x ⟨s, hs⟩ →
        ZOK E D x m' (s + 1) ∧ WordOK E D x m' (s / D.P.w) (s % D.P.w + 1) ∧
          PayOK E D m' (D.yAt y x (s + 1)) ∧
          (∀ j : Fin D.P.d, m' ((lay E).MM + j.val) < 2 ^ E.W)) →
      Q c m') :
    WP G progs E phColumnImpl m Q := by
  have C := mkCx hM hR hs
  have hL : LenOK G := hG.1
  have hv := C.vbL; have ha := C.arr; have hP := C.P8
  have hcap := (phb_cap hR).2
  have htg := lay_top_ge E
  have ht7 := C.lay_top
  have hsc3 : m (vbOf E + 3) = s := hsc
  obtain ⟨⟨y0, hy0⟩, hfplo, hfphi, hfresh⟩ := hb
  have hctx0 := mkCtx hM hR hfplo hfresh
  have hcfg := hctx0.cfg_eq
  have hwo := hctx0.payload
  have hTW := hctx0.hTW
  have hMl := hctx0.M_lt
  have hfpC : fpCell E = vbOf E + 2 := rfl
  have hRS : (tplAt E.det s).RS ≤ rsM E := (hR.tpl_lt s (by unfold kapCR; omega)).2.2.2.2.2.2.2
  have hVR := (hR.tpl_lt s (by unfold kapCR; omega)).2.2.2.2.2.1
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hM.tplC ⟨s, hs⟩
  simp only [kapChild] at t1 t2 t3 t4 t5 t6
  obtain ⟨w1, w2, w3⟩ := hR.Ws_le ⟨s, hs⟩
  have hbo : boOf D.Ms s + D.Ms ⟨s, hs⟩ ≤ D.Mtot := by
    have : boOf D.Ms s + D.Ms ⟨s, hs⟩ ≤ D.boCR := boOf_succ_le D ⟨s, hs⟩
    have : D.Mtot = D.boCR + D.R := rfl
    omega
  have hrr : rsM E * (D.P.d + 1) = D.P.d * rsM E + rsM E := by ring
  refine wp_seq (wp_mono (ph1_ok hL C hsc3) ?_)
  rintro c1 m1 ⟨hc1, h31, hR1⟩
  have rBP := hR1.2.2.2.2.1
  have rBD := hR1.2.2.2.2.2.1
  have rfr := hR1.2.2.2.2.2.2
  have r7 := hR1.1
  have r8 := hR1.2.1
  have rJ := hR1.2.2.1
  have rP := hR1.2.2.2.1
  have hPJl := filt_len_le (oneB E (s % D.P.w) m) D.P.d
  have hHJl := filt_len_le (hintB E m) D.P.d
  have hfp1 : m1 (fpCell E) = m (fpCell E) :=
    rfr _ (by omega) (by omega) (by omega) (Or.inl (by unfold adr; omega))
  have hfresh1 : Fresh m1 (m1 (fpCell E)) := by
    intro z hz; rw [hfp1] at hz
    rw [rfr z (by omega) (by omega) (by omega) (Or.inr (by omega))]; exact hfresh z hz
  have hy1 : PayOK E D m1 y0 := fun a ha' => by
    rw [rfr a (by omega) (by omega) (by omega) (Or.inl (by unfold adr; omega))]; exact hy0 a ha'
  have hPJmul : ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).length * rsM E ≤
      D.P.d * rsM E := Nat.mul_le_mul_right _ hPJl
  have hPJmul' : ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).length * (tplAt E.det s).RS ≤
      D.P.d * rsM E := Nat.mul_le_mul hPJl hRS
  refine wp_seq (wp_mono (ph2_ok hG hM hR hs _
    (fun v hv' => List.mem_range.1 (List.mem_filter.1 hv').1)
    (List.Nodup.filter _ List.nodup_range) r8 rP h31 y0 hy1 (by rw [hfp1]; exact hfplo)
    (by rw [hfp1]; omega) hfresh1) ?_)
  rintro c2 m2 ⟨hc2, hfp2, hfresh2, hpay2, hfr2⟩
  rw [hfp1] at hfp2 hfr2
  have e21 : ∀ z, E.det dFree ≤ z → z < (lay E).top → m2 z = m1 z := fun z h1 h2 =>
    hfr2 z (by omega) (by omega) (by omega) (by omega) (by omega)
  have e21v : ∀ k, 3 ≤ k → k ≤ 8 → m2 (vbOf E + k) = m1 (vbOf E + k) := fun k h1 h2 =>
    hfr2 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  refine wp_seq (wp_mono (ph3_ok hG hM hR hs ((List.range D.P.d).filter (hintB E m)) hHJl
    (by rw [e21v 7 (by omega) (by omega)]; exact r7)
    (fun i hi => by rw [e21 _ (by unfold adr; omega) (by unfold adr at ht7 ⊢; omega)]; exact rJ i hi)
    (fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hi)).1
      omega)
    (by rw [e21v 3 (by omega) (by omega)]; exact h31) _ hpay2 (by rw [hfp2]; omega)
    (by rw [hfp2]; omega) hfresh2) ?_)
  rintro c3 m3 ⟨hc3, hfr3, hfp3, hfresh3, hrc3, hres3⟩
  have e32 : ∀ z, z < m2 (fpCell E) → (z < vbOf E + 128 ∨ vbOf E + 192 ≤ z) → z ≠ vbOf E + 2 →
      m3 z = m2 z := fun z h1 h2 h3 => hfr3 z h1 (by rw [hcfg]; omega) h3
  have hpwW : wordsOf (D.Ws ⟨s, hs⟩) (D.Ms ⟨s, hs⟩) * D.Ws ⟨s, hs⟩ ≤
      D.Ms ⟨s, hs⟩ + D.Ws ⟨s, hs⟩ - 1 := phb_wordsOf_mul_le _ _
  have hdivW : (boOf D.Ms s + wordsOf (D.Ws ⟨s, hs⟩) (D.Ms ⟨s, hs⟩) * D.Ws ⟨s, hs⟩) / E.W ≤
      wordsOf E.W D.Mtot := Nat.div_le_div_right (by omega)
  have hMw := phb_le_mul_wordsOf E.W D.Mtot (by omega)
  have hVW : wordsOf E.W D.Mtot * E.W ≤ vbOf E * E.W := Nat.mul_le_mul_right _ (by omega)
  have hsane : (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).Wc + 2 ≤ E.W ∧
      (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).bo +
        (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).pw *
        (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).Wc < 2 ^ E.W ∧
      (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).top < 2 ^ E.W ∧
      ((tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).bo +
        (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).pw *
        (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).Wc) / E.W + 2 ≤
        cfgOf E ∧
      cfgOf E + 64 ≤ (tplCfg (tplAt E.det s) (m2 (fpCell E)) (tplAt E.det s).fuelDec).S := by
    simp only [tplCfg, Cfg.top]
    rw [t1, t2, t3]
    refine ⟨w1, by omega, by omega, by omega, by omega⟩
  refine wp_seq (wp_mono (ph4_ok hG C hcfg hTW hrc3 hsane (by simp only [tplCfg]; omega)
    (by simp only [tplCfg]; rw [t3, t4]; omega)
    (by simp only [tplCfg]; rw [t4]; omega)
    (fun hst => by
      rcases hres3 with ⟨-, -, -, -, -, -, -, -, hfl⟩ | ⟨-, h0⟩
      · exact hfl
      · rw [hcfg] at h0
        rw [show vbOf E + 160 = vbOf E + 128 + 32 by omega, h0] at hst
        simp at hst)
    (fun j hj => by
      rw [e32 _ (by unfold adr at ht7 ⊢; omega) (Or.inr (by unfold adr; omega)) (by unfold adr; omega),
        e21 _ (by unfold adr; omega) (by unfold adr at ht7 ⊢; omega)]
      exact rBD j hj)) ?_)
  rintro c4 m4 ⟨hc4, hfr4, hBD4⟩
  have e43 : ∀ z, z ≠ vbOf E + 9 → z ≠ vbOf E + 11 → (z < vbOf E + 162 ∨ vbOf E + 192 ≤ z) →
      (z < adr E D.P.d D.P.ell 4 ∨ adr E D.P.d D.P.ell 5 ≤ z) → m4 z = m3 z :=
    fun z h1 h2 h3 h4 => hfr4 z h1 h2 h4 h3
  have h34 : m4 (vbOf E + 3) = s := by
    rw [e43 _ (by omega) (by omega) (by omega) (by unfold adr; omega),
      e32 _ (by omega) (by omega) (by omega), e21v 3 (by omega) (by omega), h31]
  refine wp_mono (ph5_ok hL C h34) ?_
  rintro c5 m5 ⟨hc5, hPR5, hfr5⟩
  have e54 : ∀ z, z ≠ vbOf E + 6 → (z < E.det dFree ∨ adr E D.P.d D.P.ell 3 ≤ z) → m5 z = m4 z := by
    intro z h1 h2
    refine hfr5 z h1 (fun j hj => ⟨?_, by unfold adr at h2 ⊢; omega⟩)
    have := C.jl_lt hj; unfold adr at h2; omega
  have hpay5 : ∀ a < wordsOf E.W D.Mtot, m5 a = packMem E.W
      (y0 + togAcc D s hs ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).toFinset) a := by
    intro a ha'
    rw [e54 _ (by omega) (Or.inl (by omega)),
      e43 _ (by omega) (by omega) (by omega) (Or.inl (by unfold adr; omega)),
      e32 _ (by omega) (by omega) (by omega)]
    exact hpay2 a ha'
  have hfp5 : m5 (fpCell E) = m2 (fpCell E) + (tplAt E.det s).RS := by
    rw [e54 _ (by omega) (Or.inl (by omega)),
      e43 _ (by omega) (by omega) (by omega) (Or.inl (by unfold adr; omega)), hfp3]
  apply hQ
  · refine ⟨⟨_, fun a ha' => hpay5 a ha'⟩, by rw [hfp5]; omega, by rw [hfp5, hfp2]; omega, ?_⟩
    intro z hz
    rw [hfp5] at hz
    rw [e54 _ (by omega) (Or.inr (by unfold adr at ht7 ⊢; omega)),
      e43 _ (by omega) (by omega) (by omega) (Or.inr (by unfold adr at ht7 ⊢; omega))]
    exact hfresh3 z hz
  · show m5 (vbOf E + 3) = s
    rw [e54 _ (by omega) (Or.inl (by omega)), h34]
  · have hX : ((List.range D.P.d).filter (oneB E (s % D.P.w) m)).length *
        (callK * ((tplAt E.det s).fuelUp + 1) + 100) ≤
        D.P.d * (callK * ((tplAt E.det s).fuelUp + 1) + 100) := Nat.mul_le_mul_right _ hPJl
    have hX2 : D.P.d * (callK * ((tplAt E.det s).fuelUp + 1) + 100) =
        callK * (D.P.d * ((tplAt E.det s).fuelUp + 1)) + 100 * D.P.d := by ring
    have hX3 : D.P.d * (callK + 300) = callK * D.P.d + 300 * D.P.d := by ring
    have hX4 : callK * ((tplAt E.det s).fuelDec + D.P.d + 1) =
        callK * (tplAt E.det s).fuelDec + callK * D.P.d + callK := by ring
    have hX5 : cK * (D.P.d * ((tplAt E.det s).fuelUp + 1) + (tplAt E.det s).fuelDec + D.P.d + 1) =
        cK * (D.P.d * ((tplAt E.det s).fuelUp + 1)) + cK * (tplAt E.det s).fuelDec +
          cK * D.P.d + cK := by ring
    simp only [kapChild]
    rw [hX5]
    have hcK : cK = 1000000 := rfl
    have hcl : callK = 5000 := rfl
    rw [hcK]; rw [hcl] at hX hX2 hX3 hX4 hc3 hc4 hc2
    omega
  · intro x y _ hBl hZ hW hMM hPay hCG
    have hvs : m3 (vbOf E + 139) = (tplAt E.det s).vsize := by
      have := congrArg Cfg.vsize hrc3
      simp only [readCfg, tplCfg] at this
      rw [hcfg] at this; exact this
    refine phb_corr hM hR hs hy0 (fun j hj => ?_) hBD4 (fun z h1 h2 => ?_) hPR5 hfr5 hpay5 hcfg
      hvs hres3 x y hBl hZ hW hMM hPay hCG
    · rw [e43 _ (by unfold adr; omega) (by unfold adr; omega) (Or.inr (by unfold adr; omega))
        (Or.inl (by unfold adr; omega)),
        e32 _ (by unfold adr at ht7 ⊢; omega) (Or.inr (by unfold adr; omega)) (by unfold adr; omega),
        e21 _ (by unfold adr; omega) (by unfold adr at ht7 ⊢; omega)]
      exact rBP j hj
    · rw [e43 _ (by omega) (by omega) (by omega) (Or.inl (by unfold adr at h2 ⊢; omega)),
        e32 _ (by unfold adr at h2 ht7; omega) (by omega) (by omega),
        e21 _ h1 (by unfold adr at h2 ht7; omega),
        rfr _ (by omega) (by omega) (by omega) (Or.inl h2)]
end Main
end LinearSetReconciliation327.Main.Z

end


