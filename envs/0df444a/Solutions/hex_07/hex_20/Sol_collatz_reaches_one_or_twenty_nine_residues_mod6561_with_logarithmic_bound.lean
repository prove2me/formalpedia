-- Prove2me | solution 1 for collatz_reaches_one_or_twenty_nine_residues_mod6561_with_logarithmic_bound
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:51:15.623311+00:00
-- url     : https://prove2.me/submissions/983fdadc-39a7-4d82-83a2-eadd4d5d49e3

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

private def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3*n+1) / 2

private def targets : List ℕ := [182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554]

private def evenEdge (r : ℕ) : ℕ := (3281*r)%6561
private def oddEdge (r : ℕ) : ℕ := (3281*(3*r+1))%6561

private theorem evenTransition (n : ℕ) (h : n%2 = 0) :
    shortcut n % 6561 = evenEdge (n%6561) := by
  unfold shortcut evenEdge
  rw [if_pos h]
  omega

private theorem oddTransition (n : ℕ) (h : n%2 ≠ 0) :
    shortcut n % 6561 = oddEdge (n%6561) := by
  unfold shortcut oddEdge
  rw [if_neg h]
  omega


/-- The residue potentials encoded as consecutive five-bit entries, starting at residue zero. -/
private def packedHeights : ℕ := 0x6700000600032006101800184040012000c20300070006900c40300030806302c0019000000c000d6018806000610180070003100e00340019003000c000c20400090006101000480035006501800184030020000ce0380060006400ca030003080610300019404000e000c8018006000610200048003080800180019c03000c000c20180090006101c0030003200600180018404001e000c40500070006400c00300030806002400188040018000d20180060006100c604800308140018001a003100c000c203000c0006201000500032006001800184070012000c20200080006e0100030003080600280018407000c000d00194060006100c0060003000a00280019003000c000c20200090006101000300033806001800184030012000c20000060006400c00300030806003c0018805000e000c80180060006100c0048003080800280019c03000c000c201840b000610000038003480620180018403001c000c802000a0006400c0030003081000240018404000c000dc0180060006100c0068003200e00180019003000c000c201800c0006701000380032006001800184030012000c20200060006700c0030003080600240018407000c000c8018c060006100c0098003480a00240019003000c000c2020009000610100030003380600180018403001a000c20500060006900c40300030808003800188040000000c801800600061018004800308080018001a803300c000c201800e0006402400300032006501800184031018000c00200070006400c0030003080600240018405000c000ce0180060006100c0048003080000180019003200c000c201800f0006802c00380032006001800184030012000c20200060006800c6030003080600240018400000c000cc0188060006100c0060003100800280019003000c000c2030009000610100030003800640180018403001c000c20380060006400c00300030806003000180040012000c80180060006100c0048003080800180019c03000c000c20190090006100000300032006201800184030026000c40280090006400c40300030806002400184040012000ce0180060006100c0048003100000180019803100c000c20180130006202400600032006001800184080012000c20200060006b00c2030003080600280019407000c000c80180060006100c0060003280800200019003000c000c20180090006101000300033806001800184030012000c20400060006400c403000308060048001980b001c000c80184060006100c0048003080a00180019c03000c000c20180090006100000300034006301800184030018000c402000d0006400c0030003080a00240018404000c000d4018c060006100c0070003080e00180019003280c000c201800c0006501000380032006001800184070012000c20200060006700c0030003080610240018409000c000c80180060006101000780033016001c0019003000c000c20180090006101000480037006501800184031812000c20500060006500c4030003080e003000188040000000c801800600061014004800308080018001b403000c000c201800e0006101c00300035006001800184030818000d00200070006400c0030003080600240018404000c000ce0180060006100c0048003081200180019003000c000c20180160006302000680032006001800184030012000c202000b0006700c0030003080620240018400000c000ca0188060006100c0068003101000280019003000c000c20180090006101000300039006201800184030016000cc0380060006400c0030003080600300019404000e000c80180060006100c0048003080800180019c03000c000c20180090006101c0030003200620180018403002a000c804800e0006400c0030003080800240018406000c000d8018c060006100c0048003180000180018003280c000c20200120006201000000032006001800184070012000c20200090006a00ca030003080600400019009000c000c80194060006100c00600033808001c0019003000c000c20480090006101000300033806001800184031012000c20380060006400c80300030806003c0018809000e000c80180060006100c0048003100e0030001bc03080c000c2018c090006100000300033806201800184040018000c402000c0006400c0030003080600240018404000e000e60180060006100c0058003080e0018001a403280c000c201800c0006001000380032006001800184080012000c20200060006700c0030003080600240018408000c000c80190060006100c0080003100c001c0019003000c000c20180090006101000500033806001800184030012000c20000060006c00c60300030806004c0018c040014000c80180060006100c004800308080018001a803000c000c201800a0006301c00300034006001800184030018000ca0200070006400c0030003080600240018404000c000ce0180060006100c0048003080e00180019003100c000c201801a0006901800580032006001800184030012000c20300060006700c0030003080600380019400000c000d4018806000610140060003100800000019003000c000c2028009000610100030003500660180018403001a000c20400060006400ca030003080620300019c04000e000c8018006000610180048003080800180019c03000c000c20180090006101c0030003200600180018403001e000ce0400070006400c0030003080600240018406000c000d20190060006100c0048003081400180019403100c000c201800c0006201000500032006001800184050012000c20200060006000c0030003080600440018807000c000cc0180060006100c2060003400800240019003000c000c20300090006101000300033806001800184031812000c20000060006400c40300030806005400188050016000c80180060006100c00480030808002c0019c03000c000c201880c0006300000300032806201800184030026000ca05000d0006400c0030003081000240018404000c000d40180060006100c0050003280e00180019803000c000c201800c0006501000380032006001800184030012000c20200060006700c0030003080600240018407000c000c80188060006100c0090003200a00340019003000c000c2018009000610100030003480600180018403081e000c20000060006900c8030003080c00300018804001a000c801800600061014004800308080024001a803300c000c201800f0006101c00300032006001800184030018000ca0200070006400c0030003080800240018404000c000ce0180060006100c0048003080000180019003000c000c201800f0006400c00400032006001800184030012000c202000b0006e00c803000308063024001840a000c000ca018806000610100060003180800300019003000c000c20380090006101000300036806601800184030014000c20380060006400c003000308060030001a004000e000c80180060006100c0048003080800180019c03000c000c201880a000610000030003200640180018403002e000c40380090006400c00300030806002400184040016000ce0180060006100c004800308000018001a403100c000c20180100006202400500032006001800184030012000c20200060007100c6030003080600280019807000c000c80180060006100c00600032808001c0019003000c000c20180090006101000300033806001800184030012000c20380060006400c403000308060074001a4000012000c80184060006100c004800308080020001b403000c000c20188090006402800300035806401800184030022000c404000d0006400c0030003080a002400184040010000d40190060006100c0018003381400180019003000c000c201800c0006701000380032006001800184090012000c20200060006700c0030003080630240018407000c000c8018c060006101400780031014001c0019003000c000c20180090006101c00480037006001800184030012000c20500060006500c40300030806003000188040018000c80180060006101c004800308080018001d404080c000c201800a0006101c00300034806001800184030018000c00200090006400c0030003080e00240018404000c000ce0180060006100c2048003081200180019003100c000c201800f0006201400380032006101800184030012000c20200090006700c0030003080600240018400000e000d80188060006100c00a0003200c002c0019003000c000c20400090006101000300038006001800184030018000cc0380060006700c003000308060030001a004000e000c80180060006100c0048003080800180019c03000c000c20180090006101c00300032006201800184030030000d00280080006400c0030003080a00240018404000c000ce0180060006100c007000320140018001a803100c000c20280100006201800000032006001800184050012000c20200060006a00c0030003080600400019809000c000c80194060006100c00600033808001c0019003000c000c20200090006101000300033806001800184030012000c20480060006500c00300030806003c0019009000e000c80180060006100c004800308080018001ac03200c000c20180090006100000300032806201800184030018000c402000b0006400c0030003080a00240018404000c000f00200060006100c0088003181000180019003280c000c201800c0006801000400032006001800184040012000c20200060006700c0030003080640240018400000c000c80188060006100c0078003100a001c0019003100c000c2018009000610100040003380600180018403101a000c20000060006500c40300030806004800190040014000c801800600061020004800308080018001a803000c000c201800a0006401c00300032006001800184030018000cc0200070006400c0030003080600240018404000c000ce0180060006100c0048003080e00180019003100c000c20180120006302400700032006001800184030012000c20280060006b00c2030003080600380018400000c000d6019006000610180060003100800340019003000c000c2028009000610100050003500640180018403001e000c20380060006400c0030003080600300019804000e000c8018006000610240048003080800180019c03000c000c2018009000610000030003200600180018404001e000c40580070006400c0030003080600240018404000c000da0180060006100c6048003081400180019403100c000c203800d0006201000600032006001800184070012000c20200060006d00c8030003080600400018407000c000d20180060006100c20600034008001c0019003000c000c20180090006101000300033806001800184032012000c20000060006400c00300030806004c00188050018000c80180060006100c004800308080018001a003000c000c2018809000610000030003580620180018403001c000c404800a0006400c0030003080600240018404000c000dc0180060006100c0050003080e00180019003000c000c201800c0006501000380032006001800184030012000c20200060006700c0030003080600240018407000c000c80188060006100c00

private def height (r : ℕ) : Fin 32 :=
  ⟨(packedHeights >>> (5*r)) % 32, Nat.mod_lt _ (by decide)⟩

private def heightWeight (h : Fin 32) : ℕ := 70^(31-h.val)*61^h.val

private def weight (r : ℕ) : ℕ := heightWeight (height r)

private def admissible (r : ℕ) : Prop := r ∉ targets ∧ r ≠ 6560

private instance admissibleDecidable (r : ℕ) : Decidable (admissible r) := by
  unfold admissible
  infer_instance

private def checksAt (r : ℕ) : Prop :=
  admissible r →
    ((admissible (evenEdge r) → (height r).val ≤ (height (evenEdge r)).val + 5) ∧
      (admissible (oddEdge r) → (height r).val + 3 ≤ (height (oddEdge r)).val))

private instance checksAtDecidable (r : ℕ) : Decidable (checksAt r) := by
  unfold checksAt
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom0 : ∀ r : Fin 243, checksAt (0 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom243 : ∀ r : Fin 243, checksAt (243 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom486 : ∀ r : Fin 243, checksAt (486 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom729 : ∀ r : Fin 243, checksAt (729 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom972 : ∀ r : Fin 243, checksAt (972 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom1215 : ∀ r : Fin 243, checksAt (1215 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom1458 : ∀ r : Fin 243, checksAt (1458 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom1701 : ∀ r : Fin 243, checksAt (1701 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom1944 : ∀ r : Fin 243, checksAt (1944 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom2187 : ∀ r : Fin 243, checksAt (2187 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom2430 : ∀ r : Fin 243, checksAt (2430 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom2673 : ∀ r : Fin 243, checksAt (2673 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom2916 : ∀ r : Fin 243, checksAt (2916 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom3159 : ∀ r : Fin 243, checksAt (3159 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom3402 : ∀ r : Fin 243, checksAt (3402 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom3645 : ∀ r : Fin 243, checksAt (3645 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom3888 : ∀ r : Fin 243, checksAt (3888 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom4131 : ∀ r : Fin 243, checksAt (4131 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom4374 : ∀ r : Fin 243, checksAt (4374 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom4617 : ∀ r : Fin 243, checksAt (4617 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom4860 : ∀ r : Fin 243, checksAt (4860 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom5103 : ∀ r : Fin 243, checksAt (5103 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom5346 : ∀ r : Fin 243, checksAt (5346 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom5589 : ∀ r : Fin 243, checksAt (5589 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom5832 : ∀ r : Fin 243, checksAt (5832 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom6075 : ∀ r : Fin 243, checksAt (6075 + r.val) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkFrom6318 : ∀ r : Fin 243, checksAt (6318 + r.val) := by
  decide

private theorem allBlocks (b : Fin 27) (i : Fin 243) :
    checksAt (243 * b.val + i.val) := by
  fin_cases b
  · exact checkFrom0 i
  · exact checkFrom243 i
  · exact checkFrom486 i
  · exact checkFrom729 i
  · exact checkFrom972 i
  · exact checkFrom1215 i
  · exact checkFrom1458 i
  · exact checkFrom1701 i
  · exact checkFrom1944 i
  · exact checkFrom2187 i
  · exact checkFrom2430 i
  · exact checkFrom2673 i
  · exact checkFrom2916 i
  · exact checkFrom3159 i
  · exact checkFrom3402 i
  · exact checkFrom3645 i
  · exact checkFrom3888 i
  · exact checkFrom4131 i
  · exact checkFrom4374 i
  · exact checkFrom4617 i
  · exact checkFrom4860 i
  · exact checkFrom5103 i
  · exact checkFrom5346 i
  · exact checkFrom5589 i
  · exact checkFrom5832 i
  · exact checkFrom6075 i
  · exact checkFrom6318 i

private theorem allHeights (r : Fin 6561) : checksAt r.val := by
  let lo : Fin 243 := ⟨r.val % 243,Nat.mod_lt _ (by decide)⟩
  let hi : Fin 27 := ⟨r.val / 243,by omega⟩
  have hr : 243 * hi.val + lo.val = r.val := by
    change 243 * (r.val / 243) + r.val % 243 = r.val
    omega
  simpa only [hr] using allBlocks hi lo


/-- If every nonterminal transition contracts a natural-valued rank, a
certified halving block yields a logarithmic upper bound on the first hit. -/
private theorem iterate_hits_of_rank_contraction {α : Type*}
    (f : α → α) (rank : α → ℕ) (stop : α → Prop)
    (D block floor : ℕ) (hD : 0 < D) (hfloor : 0 < floor)
    (hblock : 2 * (D - 1) ^ block ≤ D ^ block)
    (hrank : ∀ x : α, ¬ stop x → floor ≤ rank x)
    (hstep : ∀ x : α, ¬ stop x → ¬ stop (f x) →
      D * rank (f x) ≤ (D - 1) * rank x) (x : α) :
    ∃ t : ℕ, t ≤ block * (Nat.log2 (rank x / floor) + 1) ∧ stop (f^[t] x) := by
  classical
  let J := Nat.log2 (rank x / floor) + 1
  let L := block * J
  change ∃ t : ℕ, t ≤ L ∧ stop (f^[t] x)
  by_contra! hav
  let Y : ℕ → ℕ := fun i => rank (f^[i] x)
  have hdrop (i : ℕ) (hi : i + 1 ≤ L) :
      D * Y (i + 1) ≤ (D - 1) * Y i := by
    have hbefore := hav i (by omega)
    have hafter := hav (i + 1) hi
    rw [Function.iterate_succ_apply'] at hafter
    simpa only [Y, Function.iterate_succ_apply'] using hstep (f^[i] x) hbefore hafter
  have hpow (i j : ℕ) (hij : i + j ≤ L) :
      D ^ j * Y (i + j) ≤ (D - 1) ^ j * Y i := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        D ^ (j + 1) * Y (i + (j + 1)) =
            D ^ j * (D * Y ((i + j) + 1)) := by rw [pow_succ, Nat.add_assoc, mul_assoc]
        _ ≤ D ^ j * ((D - 1) * Y (i + j)) :=
          Nat.mul_le_mul_left _ (hdrop (i + j) (by omega))
        _ = (D - 1) * (D ^ j * Y (i + j)) := by ac_rfl
        _ ≤ (D - 1) * ((D - 1) ^ j * Y i) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = (D - 1) ^ (j + 1) * Y i := by rw [pow_succ]; ac_rfl
  have hhalf (i : ℕ) (hi : i + block ≤ L) : 2 * Y (i + block) ≤ Y i := by
    apply Nat.le_of_mul_le_mul_left (c := D ^ block) _ (Nat.pow_pos hD)
    calc
      D ^ block * (2 * Y (i + block)) = 2 * (D ^ block * Y (i + block)) := by ac_rfl
      _ ≤ 2 * ((D - 1) ^ block * Y i) := Nat.mul_le_mul_left _ (hpow i block hi)
      _ = (2 * (D - 1) ^ block) * Y i := by rw [mul_assoc]
      _ ≤ D ^ block * Y i := Nat.mul_le_mul_right _ hblock
  have hmulti (j : ℕ) (hj : j ≤ J) : 2 ^ j * Y (block * j) ≤ Y 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hi : block * j + block ≤ L := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left block hj
      rw [pow_succ (2 : ℕ) j, Nat.mul_succ block j, mul_assoc]
      exact (Nat.mul_le_mul_left _ (hhalf _ hi)).trans (ih (by omega))
  have hend : floor ≤ Y (block * J) := hrank (f^[block * J] x) (hav _ le_rfl)
  have hmass : 2 ^ J * floor ≤ rank x := by
    have h := (Nat.mul_le_mul_left (2 ^ J) hend).trans (hmulti J le_rfl)
    simpa [Y] using h
  have hwrong := (Nat.le_div_iff_mul_le hfloor).mpr hmass
  exact (Nat.not_le_of_gt (Nat.lt_log2_self (n := rank x / floor))) hwrong

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem heightContracts : ∀ a b : Fin 32,
    (a.val ≤ b.val + 5 → 209 * heightWeight b ≤ 208 * (2 * heightWeight a)) ∧
    (a.val + 3 ≤ b.val → 209 * (385 * heightWeight b) ≤ 208 * (256 * heightWeight a)) := by
  decide

private theorem heightBounds : ∀ a : Fin 32,
    61 ^ 31 ≤ heightWeight a ∧ heightWeight a ≤ 128 * 61 ^ 31 := by
  decide

private def rank (n : ℕ) : ℕ := n * weight (n % 6561)

private def stop (n : ℕ) : Prop :=
  n < 128 ∨ n % 6561 ∈ targets ∨ n % 6561 = 6560

private def rankFloor : ℕ := 128 * 61 ^ 31

private theorem rankBounds (n : ℕ) : n * 61 ^ 31 ≤ rank n ∧ rank n ≤ n * rankFloor := by
  obtain ⟨hlower, hupper⟩ := heightBounds (height (n % 6561))
  exact ⟨Nat.mul_le_mul_left n hlower, Nat.mul_le_mul_left n hupper⟩

private theorem rankAboveFloor (n : ℕ) (hn : ¬ stop n) : rankFloor ≤ rank n :=
  (Nat.mul_le_mul_right (61 ^ 31) (Nat.le_of_not_gt fun h => hn (Or.inl h))).trans
    (rankBounds n).1

private theorem rankContracts (n : ℕ) (hn : ¬ stop n) (hy : ¬ stop (shortcut n)) :
    209 * rank (shortcut n) ≤ 208 * rank n := by
  have hn128 : 128 ≤ n := Nat.le_of_not_gt fun h => hn (Or.inl h)
  have hhere : admissible (n % 6561) :=
    ⟨fun h => hn (Or.inr (Or.inl h)), fun h => hn (Or.inr (Or.inr h))⟩
  have hnext : admissible (shortcut n % 6561) :=
    ⟨fun h => hy (Or.inr (Or.inl h)), fun h => hy (Or.inr (Or.inr h))⟩
  let r : Fin 6561 := ⟨n % 6561, Nat.mod_lt _ (by decide)⟩
  have hh := allHeights r hhere
  let w := weight (n % 6561)
  let w' := weight (shortcut n % 6561)
  change 209 * (shortcut n * w') ≤ 208 * (n * w)
  by_cases hp : n % 2 = 0
  · have hw : 209 * w' ≤ 208 * (2 * w) := by
      dsimp [w, w', weight]
      rw [evenTransition n hp] at hnext ⊢
      exact (heightContracts (height r.val) (height (evenEdge r.val))).1 (hh.1 hnext)
    have hstep : shortcut n * 2 = n := by unfold shortcut; rw [if_pos hp]; omega
    calc
      _ = shortcut n * (209 * w') := by ac_rfl
      _ ≤ shortcut n * (208 * (2 * w)) := Nat.mul_le_mul_left _ hw
      _ = 208 * ((shortcut n * 2) * w) := by ac_rfl
      _ = _ := by rw [hstep]
  · have hw : 209 * (385 * w') ≤ 208 * (256 * w) := by
      dsimp [w, w', weight]
      rw [oddTransition n hp] at hnext ⊢
      exact (heightContracts (height r.val) (height (oddEdge r.val))).2 (hh.2 hnext)
    have hstep : 256 * shortcut n ≤ 385 * n := by unfold shortcut; rw [if_neg hp]; omega
    apply Nat.le_of_mul_le_mul_left (c := 256) _ (by decide)
    calc
      256 * (209 * (shortcut n * w')) = (256 * shortcut n) * (209 * w') := by ac_rfl
      _ ≤ (385 * n) * (209 * w') := Nat.mul_le_mul_right _ hstep
      _ = n * (209 * (385 * w')) := by ac_rfl
      _ ≤ n * (208 * (256 * w)) := Nat.mul_le_mul_left _ hw
      _ = 256 * (208 * (n * w)) := by ac_rfl

private theorem logMono {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hlt := h.trans_lt (Nat.lt_log2_self (n := y))
    exact Nat.le_of_lt_succ ((Nat.log2_lt hx).mpr hlt)

private theorem shortcutPos (n : ℕ) (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

private theorem shortcutAtMostDouble (n : ℕ) : shortcut n ≤ 2 * n := by
  unfold shortcut
  split <;> omega

private theorem firstTerminal (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, t ≤ 145 * (n.log2 + 1) ∧
      stop (shortcut^[t] n) ∧ 0 < shortcut^[t] n ∧ shortcut^[t] n ≤ 256 * n := by
  classical
  have hsub : rank n / rankFloor ≤ n := by
    calc
      rank n / rankFloor ≤ (n * rankFloor) / rankFloor :=
        Nat.div_le_div_right (rankBounds n).2
      _ = n := Nat.mul_div_cancel n (by decide : 0 < rankFloor)
  have hlog := logMono hsub
  obtain ⟨t₀, ht₀, hstop₀⟩ :=
    iterate_hits_of_rank_contraction shortcut rank stop 209 145 rankFloor
      (by decide) (by decide) (by decide) rankAboveFloor rankContracts n
  let hex : ∃ t : ℕ, stop (shortcut^[t] n) := ⟨t₀, hstop₀⟩
  let t := Nat.find hex
  have ht : t ≤ t₀ := Nat.find_min' hex hstop₀
  have hlimit : t ≤ 145 * (n.log2 + 1) := ht.trans
    (ht₀.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)))
  have hstop : stop (shortcut^[t] n) := Nat.find_spec hex
  have hbefore (i : ℕ) (hi : i < t) : ¬ stop (shortcut^[i] n) :=
    Nat.find_min hex hi
  have hpositive (i : ℕ) : 0 < shortcut^[i] n := by
    induction i with
    | zero => exact hn
    | succ i ih => simpa only [Function.iterate_succ_apply'] using shortcutPos _ ih
  refine ⟨t, hlimit, hstop, hpositive t, ?_⟩
  have hprefix (i : ℕ) (hi : i < t) : rank (shortcut^[i] n) ≤ rank n := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hstopBefore := hbefore i (by omega)
      have hstopAfter := hbefore (i + 1) hi
      rw [Function.iterate_succ_apply'] at hstopAfter ⊢
      have hcontract := rankContracts _ hstopBefore hstopAfter
      have hdec : rank (shortcut (shortcut^[i] n)) ≤ rank (shortcut^[i] n) :=
        Nat.le_of_mul_le_mul_left
          (hcontract.trans (Nat.mul_le_mul_right _ (by decide : 208 ≤ 209))) (by decide)
      exact hdec.trans (ih (by omega))
  by_cases hzero : t = 0
  · rw [hzero, Function.iterate_zero_apply]
    exact Nat.le_mul_of_pos_left n (by decide)
  · let s := t - 1
    have ht' : t = s + 1 := by dsimp [s]; omega
    have hs : s < t := by omega
    have hsize : shortcut^[s] n ≤ 128 * n := by
      apply Nat.le_of_mul_le_mul_right (c := 61 ^ 31) _ (by decide)
      calc
        _ ≤ rank (shortcut^[s] n) := (rankBounds _).1
        _ ≤ rank n := hprefix s hs
        _ ≤ n * rankFloor := (rankBounds n).2
        _ = _ := by unfold rankFloor; ac_rfl
    rw [ht', Function.iterate_succ_apply']
    exact (shortcutAtMostDouble _).trans (by omega)

private def checkedSmall : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => (n == 1) || checkedSmall k (shortcut n)

private theorem checkedSmallSound (fuel n : ℕ) (h : checkedSmall fuel n = true) :
    ∃ t : ℕ, t ≤ fuel ∧ shortcut^[t] n = 1 := by
  induction fuel generalizing n with
  | zero =>
    simp only [checkedSmall, beq_iff_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    simp only [checkedSmall, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hone | h
    · exact ⟨0, Nat.zero_le _, hone⟩
    · obtain ⟨t, hbound, ht⟩ := ih (shortcut n) h
      exact ⟨t + 1, Nat.succ_le_succ hbound, by simpa only [Function.iterate_succ_apply] using ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem smallTable : ∀ n : Fin 128, 0 < n.val → checkedSmall 128 n.val = true := by
  decide

private theorem fromMinusOneClock (v n : ℕ) (hv : (n+1).factorization 2 = v) (hr : n%6561=6560) :
    ∃ t : ℕ, t ≤ v + 2 ∧ shortcut^[t] n%6561=1640 := by
  induction v using Nat.strong_induction_on generalizing n with
  | h v ih =>
    by_cases hp : n%2=0
    · have h3280 : shortcut n%6561=3280 := by rw [evenTransition n hp,hr]; decide
      have h1640 : shortcut (shortcut n)%6561=1640 := by
        by_cases hp2 : shortcut n%2=0
        · rw [evenTransition (shortcut n) hp2,h3280]; decide
        · rw [oddTransition (shortcut n) hp2,h3280]; decide
      exact ⟨2,by omega,by simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using h1640⟩
    · have hm1 : shortcut n%6561=6560 := by rw [oddTransition n hp,hr]; decide
      have hnumer : 2*(shortcut n+1)=3*(n+1) := by
        unfold shortcut
        rw [if_neg hp]
        omega
      have hval := congrArg (fun x : ℕ => x.factorization 2) hnumer
      rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) (by omega),
        Nat.factorization_mul (by decide : (3:ℕ)≠0) (by omega)] at hval
      have htwo : (2:ℕ).factorization 2=1 := by simp [Nat.prime_two.factorization]
      have hthree : (3:ℕ).factorization 2=0 := by simp [Nat.prime_three.factorization]
      simp only [Finsupp.add_apply, htwo, hthree, Nat.zero_add, hv] at hval
      have hdecrease : (shortcut n+1).factorization 2 < v := by omega
      obtain ⟨t, hbound, ht⟩ := ih _ hdecrease (shortcut n) rfl hm1
      exact ⟨t+1,by omega,by simpa only [Function.iterate_succ_apply] using ht⟩

private theorem finishTerminal (n y : ℕ) (_hn : 0 < n) (hy : 0 < y)
    (hsize : y ≤ 256 * n) (hstop : stop y) :
    ∃ t : ℕ, t ≤ max 128 (n.log2 + 11) ∧
      (shortcut^[t] y = 1 ∨ shortcut^[t] y % 6561 ∈ targets) := by
  rcases hstop with hsmall | htarget | hm1
  · obtain ⟨t, hbound, ht⟩ := checkedSmallSound 128 y (smallTable ⟨y, hsmall⟩ hy)
    exact ⟨t, hbound.trans (le_max_left _ _), Or.inl ht⟩
  · exact ⟨0, Nat.zero_le _, Or.inr htarget⟩
  · obtain ⟨t, hbound, ht⟩ := fromMinusOneClock ((y + 1).factorization 2) y rfl hm1
    have hval : (y + 1).factorization 2 ≤ (y + 1).log2 :=
      (Nat.le_log2 (by omega : y + 1 ≠ 0)).mpr (Nat.ordProj_le 2 (by omega : y + 1 ≠ 0))
    have hlog : (y + 1).log2 ≤ n.log2 + 9 := by
      apply Nat.le_of_lt_succ
      apply (Nat.log2_lt (by omega : y + 1 ≠ 0)).mpr
      calc
        y + 1 ≤ 512 * n := by omega
        _ < 512 * 2^(n.log2 + 1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
        _ = 2^(n.log2 + 9 + 1) := by
          rw [show (512 : ℕ)=2^9 by decide, ← pow_add]
          congr 1
          omega
    have hbound' : t ≤ n.log2 + 11 := by omega
    exact ⟨t, hbound'.trans (le_max_right _ _), Or.inr (ht.symm ▸ (by decide : 1640 ∈ targets))⟩

private theorem shortcutTargetClock (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, t ≤ 145 * (n.log2 + 1) + max 128 (n.log2 + 11) ∧
      (shortcut^[t] n = 1 ∨ shortcut^[t] n % 6561 ∈ targets) := by
  obtain ⟨u, hu, hstop, hpos, hsize⟩ := firstTerminal n hn
  obtain ⟨v, hv, hend⟩ := finishTerminal n (shortcut^[u] n) hn hpos hsize hstop
  exact ⟨v+u, by omega, by simpa only [Function.iterate_add_apply] using hend⟩

private theorem shortcutStepOrdinary (n : ℕ) :
    ∃ k : ℕ, k ≤ 2 ∧ collatzStep^[k] n = shortcut n := by
  by_cases h : n%2=0
  · refine ⟨1, by decide, ?_⟩
    simp [shortcut, collatzStep, Nat.even_iff, h]
  · refine ⟨2, le_rfl, ?_⟩
    have he : (3*n+1)%2=0 := by omega
    rw [show (2:ℕ) = 1+1 by decide, Function.iterate_succ_apply, Function.iterate_one]
    simp [shortcut, collatzStep, Nat.even_iff, h, he]

private theorem shortcutIterOrdinary (t n : ℕ) :
    ∃ k : ℕ, k ≤ 2 * t ∧ collatzStep^[k] n = shortcut^[t] n := by
  induction t generalizing n with
  | zero => exact ⟨0, Nat.zero_le _, rfl⟩
  | succ t ih =>
    obtain ⟨a, haBound, ha⟩ := shortcutStepOrdinary n
    obtain ⟨b, hbBound, hb⟩ := ih (shortcut n)
    refine ⟨b+a, by omega, ?_⟩
    rw [Function.iterate_add_apply, ha, hb, Function.iterate_succ_apply]

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, t ≤ 2 * (145 * (n.log2 + 1) + max 128 (n.log2 + 11)) ∧
      (collatzStep^[t] n = 1 ∨
        collatzStep^[t] n % 6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ)) := by
  obtain ⟨t, htBound, ht⟩ := shortcutTargetClock n hn
  obtain ⟨k, hkBound, hk⟩ := shortcutIterOrdinary t n
  refine ⟨k, by omega, ?_⟩
  rw [hk]
  exact ht
