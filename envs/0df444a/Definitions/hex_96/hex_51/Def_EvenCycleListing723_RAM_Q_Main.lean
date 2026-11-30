-- Prove2me | Definitions.hex_96.hex_51.Def_EvenCycleListing723_RAM_Q_Main
-- name    : EvenCycleListing723_RAM_Q_Main
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:18:12.540822+00:00
-- url     : https://prove2.me/theorems/9651e412-d031-4900-8fe4-d9cc0d950ee5
-- title:
--   Proof: the main procedure
-- statement:
--   From the input memory, the program ends with a correct canonical listing, its address, length and stride in cells $0,1,2$, and returns $-1$.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_a8.hex_13.Def_EvenCycleListing723_RAM_Q_Rounds
import Definitions.hex_53.hex_e3.Def_EvenCycleListing723_RAM_Q_Input
import Definitions.hex_fd.hex_dc.Def_EvenCycleListing723_RAM_M_Round2
import Definitions.hex_76.hex_70.Def_EvenCycleListing723_RAM_M_GlobalFamily

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

variable (c : Ctx) (G : SimpleGraph (Fin c.n))

/-- Total light-language cost of the main procedure. -/
noncomputable def mainCost : ℕ :=
  4 + (4 + K * (c.n + nDig c.kk + 2)) + (4 + K * (c.n + 1) * (Lof c.n + 2)) +
    (4 + (K * (c.n + 1) * (sC c.kk + 2) * (nDig c.kk + 2) * blk1 c.kk (Lof c.n) 0 + 2 * K)) +
    (4 + K * (c.n + 1) * (c.n + 1)) + (4 + roundsCost c G (famF c.kk (Lof c.n))) + 1000

/-- What the main procedure leaves behind. -/
def MainPost (σ' : State) : Prop :=
  σ'.loc 0 = -1 ∧ ∃ L : List (List (Fin c.n)), correctListing G c.kk L ∧
    σ'.mem 0 = (cell c.n 14 0 : ℤ) ∧ σ'.mem 1 = (1 + L.flatten.length : ℕ) ∧ σ'.mem 2 = 20 ∧
    σ'.mem (cell c.n 14 0) = L.length ∧
    (∀ i (hi : i < L.flatten.length), σ'.mem (cell c.n 14 0 + 20 * (i + 1)) = ((L.flatten[i]).val : ℤ)) ∧
    (1 + L.flatten.length : ℤ) ≤ c.B

theorem main_ok (hL : S_initL c) (hBi : S_initBits c) (hFm : S_initFam c) (hAd : S_initAdj c G)
    (hR : S_rounds c G (famF c.kk (Lof c.n)))
    (hBout : (((c.n ^ (2 * c.kk) : ℕ) : ℤ) * (2 * c.kk) + 2 * c.kk + 2 ≤ c.B))
    (hdepth : sC c.kk + nDig c.kk + 12 ≤ c.lim.depth) :
    Ends c.lim (prog c.kk) 0 (.call 0 [.var 1, .var 2] 0) ⟨frame [0, 0, 0], memOf (graphInput G)⟩ (mainCost c G)
      (MainPost c G) := by
  have hk := c.hk
  have hB0 := c.B_nonneg
  set μ := memOf (graphInput G) with hμ
  have hμ0 : μ 0 = c.n := by simp only [hμ, memOf]; exact graphInput_zero G
  have hμB : ∀ a, 0 ≤ μ a ∧ μ a ≤ c.B := fun a => by
    have := graphInput_bound G a; have := c.n_le; simp only [hμ, memOf]; omega
  have hstd0 : Std c μ := ⟨hμB, hμ0⟩
  have hμz : ∀ r i, r < 20 → μ (cell c.n r i) = 0 := fun r i _ => by
    simp only [hμ, memOf]; exact graphInput_beyond G _ (by unfold cell; omega)
  have hIn0 : InputOK G μ := by
    intro v w; simp only [hμ, memOf]; rw [graphInput_adj]
  refine Ends.call' (mainCost c G - 4) (by simp [Expr.Safe]) (by rfl) (by omega) ?_ (by
    simp [Expr.cost]; unfold mainCost; omega)
  have hfr : (frame ([Expr.var 1, Expr.var 2].map (·.val ⟨frame [0, 0, 0], μ⟩))) = frame (0 :: [0]) := by
    funext x; simp [Expr.val, frame]
  rw [hfr]
  unfold mainB
  have hfam := T_family_ok c.n c.kk hk
  have hT : (4 + K * (c.n + nDig c.kk + 2)) + ((4 + K * (c.n + 1) * (Lof c.n + 2)) +
      ((4 + (K * (c.n + 1) * (sC c.kk + 2) * (nDig c.kk + 2) * blk1 c.kk (Lof c.n) 0 + 2 * K)) +
      ((4 + K * (c.n + 1) * (c.n + 1)) + ((4 + roundsCost c G (famF c.kk (Lof c.n))) + 1000)))) ≤
      mainCost c G - 4 := by unfold mainCost; omega
  refine Ends.seq' _ _ ?_ hT
  -- initL
  refine SpecP.call hL (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hstd0 trivial ?_
    (by simp)
  intro m1 r1 hst1 _ _ ⟨hs1, hL1, hNF1, hsc1⟩
  refine Ends.seq' _ _ ?_ le_rfl
  -- initBits
  refine SpecP.call hBi (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst1
    ⟨hL1, by rw [hs1.ar (by norm_num) (by simp)]; exact hμz 16 0 (by norm_num),
      by rw [hs1.ar (by norm_num) (by simp)]; exact hμz 17 0 (by norm_num)⟩ ?_ (by simp)
  intro m2 r2 hst2 _ _ ⟨hs2, hbits2⟩
  refine Ends.seq' _ _ ?_ le_rfl
  -- initFam
  have h13_2 : ∀ i, ar c.n m2 13 i = ar c.n m1 13 i := fun i => hs2.ar (by norm_num) (by simp) i
  refine SpecP.call hFm (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst2
    ⟨by rw [h13_2]; exact hL1, hbits2, by rw [h13_2]; exact hNF1⟩ ?_ (by simp)
  intro m3 r3 hst3 _ _ ⟨hs3, hsc3, hfam3⟩
  refine Ends.seq' _ _ ?_ le_rfl
  -- initAdj
  have hs13 : Same c.n [10, 11, 13, 15, 16, 17] μ m3 :=
    Same.comp (rs1 := [10, 11, 13, 15, 16, 17]) (Same.comp (rs := [10, 11, 13, 15, 16, 17]) hs1 hs2
      (by simp) (by simp)) hs3 (by simp) (by simp)
  refine SpecP.call hAd (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst3
    (hIn0.of_same hs13) ?_ (by simp)
  intro m4 r4 hst4 _ _ ⟨hs4, hadj4⟩
  refine Ends.seq' _ _ ?_ le_rfl
  -- rounds
  have hs14 : Same c.n [0, 1, 2, 3, 10, 11, 13, 15, 16, 17] μ m4 :=
    Same.comp (rs := [0, 1, 2, 3, 10, 11, 13, 15, 16, 17]) hs13 hs4 (by simp) (by simp)
  have h13_4 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → ar c.n m4 13 i = 0 := by
    intro i h0 h1 h6
    rw [hs4.ar (by norm_num) (by simp), hsc3 i h6, h13_2, hsc1 i h0 h1]
    exact hμz 13 i (by norm_num)
  have hcount := T_count_ok G c.kk hk
  refine SpecP.call hR (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst4
    ⟨(hIn0.of_same hs13).of_same hs4, hadj4, ?_, hfam3.of_same hs4 (by simp), hfam.2.1, hfam.1, ?_, ?_, ?_⟩ ?_
    (by simp)
  · intro v hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hs14.ar (by norm_num) (by simp)] <;> exact hμz _ _ (by norm_num)
  · rw [hs4.ar (by norm_num) (by simp), hsc3 1 (by norm_num), h13_2]; exact hNF1
  · exact ⟨by rw [h13_4 2 (by norm_num) (by norm_num) (by norm_num)]; simp, by simp, by simp⟩
  · unfold RoomOK
    have : ((cycAll G c.kk).card : ℤ) ≤ ((c.n ^ (2 * c.kk) : ℕ) : ℤ) := by
      rw [hcount.1]; exact_mod_cast hcount.2
    simp only [List.length_nil, zero_add]
    have hk0 : (0:ℤ) ≤ 2 * c.kk := by positivity
    have := mul_le_mul_of_nonneg_right this hk0
    have hb' := hBout
    push_cast at this hb' ⊢
    linarith
  intro m5 r5 hst5 hr50 hr5B ⟨O, hO, hO'⟩
  have hcorr : correctListing G c.kk O := T_correct_ok G c.kk hk O hO'
  have hOlen : (O.length : ℤ) ≤ ((c.n ^ (2 * c.kk) : ℕ) : ℤ) := by
    have := congrArg Multiset.card hO'
    simp only [Multiset.coe_card, Finset.card_val] at this
    rw [this, hcount.1]; exact_mod_cast hcount.2
  have hflat : O.flatten.length = O.length * (2 * c.kk) := by
    rw [List.length_flatten]
    rw [List.map_congr_left (fun l hl => hO.2.1 l hl), List.map_const', List.sum_replicate, smul_eq_mul]
  have hk0 : (0:ℤ) ≤ 2 * c.kk := by positivity
  have hb' := hBout
  generalize ((c.n ^ (2 * c.kk) : ℕ) : ℤ) = P at hOlen hb'
  have hN : (1 + (O.length : ℤ) * (2 * c.kk) : ℤ) ≤ c.B := by
    have := mul_le_mul_of_nonneg_right hOlen hk0
    linarith
  have hcntB : (O.length : ℤ) ≤ c.B := by
    have : (O.length : ℤ) ≤ (O.length : ℤ) * (2 * c.kk) := by
      have h1 : (1:ℤ) ≤ 2 * c.kk := by omega
      exact le_mul_of_one_le_right (by positivity) h1
    linarith
  have hcellB : ((cell c.n 14 0 : ℕ) : ℤ) ≤ c.B := by
    have := c.hnB; simp only [cell]; push_cast; omega
  simp only [Function.update_idem]
  set σ5 : State := ⟨Function.update (frame [0, 0]) 0 r5, m5⟩ with hσ5
  have hloc5 : ∀ x, 0 ≤ σ5.loc x ∧ σ5.loc x ≤ c.B :=
    locs_update (fun x => by simp [frame, List.getD]; rcases x with _ | _ | x <;> simp [hB0]) 0 hr50 hr5B
  have hPB5 : PB c.B σ5 := ⟨hloc5, hst5.1⟩
  have hcnt5 : ar c.n m5 13 2 = O.length := hO.1
  -- 1. loc 1 := cnt
  refine Ends.seq' 50 950 (Ends.set' (Expr.safe hPB5 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  rw [val_rdE (σ := σ5) hst5.2 13 (C 2) 2 (by simp), arr_eq_ar, hcnt5]
  set σ6 : State := ⟨Function.update σ5.loc 1 (O.length : ℤ), m5⟩ with hσ6
  have hloc6 := locs_update hloc5 1 (by positivity) hcntB
  have hPB6 : PB c.B σ6 := ⟨hloc6, hst5.1⟩
  -- 2. outB[0] := cnt
  have ha140 : (ECL.A 14 (C 0)).val σ6 = (cell c.n 14 0 : ℤ) := val_A_nat (σ := σ6) hst5.2 14 (C 0) 0 (by simp)
  refine Ends.seq' 50 900 ?_ (by norm_num)
  unfold wr
  refine Ends.store' (Expr.safe hPB6 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB6 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (by rw [ha140]; exact c.addr (by norm_num) (by simpa using hB0)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  rw [ha140]
  simp only [Int.toNat_natCast, val_V]
  have hv61 : σ6.loc 1 = O.length := by simp [σ6]
  rw [hv61]
  set m6 := Function.update m5 (cell c.n 14 0) (O.length : ℤ) with hm6
  have hst6 : Std c m6 := Std.store hst5 (by positivity) hcntB
  set σ7 : State := ⟨σ6.loc, m6⟩
  have hPB7 : PB c.B σ7 := ⟨hloc6, hst6.1⟩
  -- 3. loc 2 := address of outB[0]
  refine Ends.seq' 50 850 (Ends.set' (Expr.safe hPB7 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  rw [val_A_nat (σ := σ7) hst6.2 14 (C 0) 0 (by simp)]
  set σ8 : State := ⟨Function.update σ6.loc 2 (cell c.n 14 0 : ℤ), m6⟩
  have hloc8 := locs_update hloc6 2 (by positivity) hcellB
  have hPB8 : PB c.B σ8 := ⟨hloc8, hst6.1⟩
  -- 4. loc 3 := N
  refine Ends.seq' 50 800 (Ends.set' (Expr.safe hPB8 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  have hv81 : σ8.loc 1 = O.length := by simp [σ8, hv61]
  have hval4 : Expr.val σ8 (C 1 +' V 1 *' C (2 * c.kk)) = 1 + (O.length : ℤ) * (2 * c.kk) := by
    simp [Expr.val, Op.eval, C, V, hv81]
  rw [hval4]
  set σ9 : State := ⟨Function.update σ8.loc 3 (1 + (O.length : ℤ) * (2 * c.kk)), m6⟩
  have hloc9 := locs_update hloc8 3 (by positivity) hN
  have hPB9 : PB c.B σ9 := ⟨hloc9, hst6.1⟩
  have hv92 : σ9.loc 2 = (cell c.n 14 0 : ℤ) := by simp [σ9, σ8]
  have hv93 : σ9.loc 3 = 1 + (O.length : ℤ) * (2 * c.kk) := by simp [σ9]
  -- 5. cell 0 := address
  refine Ends.seq' 50 750 (Ends.store' (Expr.safe hPB9 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (Expr.safe hPB9 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simpa [C, Expr.val] using c.addr_lt (a := 0) (by simpa using hB0))
    (by simp [C, V, Expr.cost]) ?_) (by norm_num)
  simp only [C, V, Expr.val, Nat.cast_zero, Int.toNat_zero, hv92]
  set m7 := Function.update m6 0 (cell c.n 14 0 : ℤ)
  have hm7 : MB c.B m7 := fun a => by
    simp only [m7, Function.update_apply]; split_ifs
    · exact ⟨by positivity, hcellB⟩
    · exact hst6.1 a
  have hPB10 : PB c.B ⟨σ9.loc, m7⟩ := ⟨hloc9, hm7⟩
  -- 6. cell 1 := N
  refine Ends.seq' 50 700 (Ends.store' (Expr.safe hPB10 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (Expr.safe hPB10 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simpa [C, Expr.val] using c.addr_lt (a := 1) (by
      have := c.B_ge; push_cast; omega))
    (by simp [C, V, Expr.cost]) ?_) (by norm_num)
  simp only [C, V, Expr.val, Nat.cast_one, Int.toNat_one, hv93]
  set m8 := Function.update m7 1 (1 + (O.length : ℤ) * (2 * c.kk))
  have hm8 : MB c.B m8 := fun a => by
    simp only [m8, Function.update_apply]; split_ifs
    · exact ⟨by positivity, hN⟩
    · exact hm7 a
  have hPB11 : PB c.B ⟨σ9.loc, m8⟩ := ⟨hloc9, hm8⟩
  -- 7. cell 2 := 20
  refine Ends.seq' 50 650 (Ends.store' (Expr.safe hPB11 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (Expr.safe hPB11 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simpa [C, Expr.val] using c.addr_lt (a := 2) (by
      have := c.B_ge; push_cast; omega))
    (by simp [C, V, Expr.cost]) ?_) (by norm_num)
  simp only [C, Expr.val]
  norm_num
  set m9 := Function.update m8 2 (20 : ℤ)
  have hm9 : MB c.B m9 := fun a => by
    simp only [m9, Function.update_apply]; split_ifs
    · exact ⟨by norm_num, by have := c.B_ge; omega⟩
    · exact hm8 a
  have hPB12 : PB c.B ⟨σ9.loc, m9⟩ := ⟨hloc9, hm9⟩
  -- 8. return -1
  refine Ends.set' (Expr.safe hPB12 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp [C, Expr.cost]) ?_
  have hm9cell : ∀ i, m9 (cell c.n 14 (i + 1)) = m5 (cell c.n 14 (i + 1)) := by
    intro i
    simp only [m9, m8, m7, m6, Function.update_apply]
    rw [if_neg (by unfold cell; omega), if_neg (by unfold cell; omega), if_neg (by unfold cell; omega),
      if_neg (by intro he; have := cell_inj (by norm_num) (by norm_num) he; omega)]
  have hm90 : m9 (cell c.n 14 0) = O.length := by
    simp only [m9, m8, m7, m6, Function.update_apply]
    rw [if_neg (by unfold cell; omega), if_neg (by unfold cell; omega), if_neg (by unfold cell; omega)]
    simp
  refine ⟨by simp [C, Expr.val], O, hcorr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m9, m8, m7]
  · simp [m9, m8, m7, hflat]
  · simp [m9]
  · exact hm90
  · intro i hi
    dsimp only
    rw [show Int.toNat 2 = 2 by rfl]
    show m9 _ = _
    rw [show cell c.n 14 0 + 20 * (i + 1) = cell c.n 14 (i + 1) by unfold cell; ring, hm9cell i]
    have := hO.2.2 i hi
    simp only [ar] at this
    rw [show 1 + i = i + 1 by ring] at this
    exact this
  · rw [hflat]; push_cast; linarith

end ECL


