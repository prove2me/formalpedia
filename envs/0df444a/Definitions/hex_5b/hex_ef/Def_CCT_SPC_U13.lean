-- Prove2me | Definitions.hex_5b.hex_ef.Def_CCT_SPC_U13
-- name    : CCT_SPC_U13
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:09.811247+00:00
-- url     : https://prove2.me/theorems/5bef1b34-11f8-5230-937c-7ae73c221ef7
-- title:
--   Schedule-and-packing word program, support unit 13
-- statement:
--   Support unit 13 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPX1`, `SPX2`, `SPX3`, `SPX4`, `SPX5`, `SPX6`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

@[simp] theorem spx_toBV_v (A : ISt) (x : Fin NV) : (toBV W A).v x = BitVec.ofInt W (A.v x) := rfl
@[simp] theorem spx_toBV_a (A : ISt) (t : Fin NA) (k : ℕ) :
    (toBV W A).a t k = BitVec.ofInt W (A.a t k) := rfl
@[simp] theorem spx_toBV_e (A : ISt) (n : ℕ) : (toBV W A).e n = BitVec.ofInt W (A.e n) := rfl

theorem spx_toBV_setv (A : ISt) (x : Fin NV) (z : ℤ) :
    toBV W (A.setv x z) = (toBV W A).setv x (BitVec.ofInt W z) := by
  simp only [toBV, ISt.setv, St.setv, St.mk.injEq, and_true]
  funext y; by_cases h : y = x
  · subst h; simp
  · simp [h]

theorem spx_toBV_seta (A : ISt) (t : Fin NA) (k : ℕ) (z : ℤ) :
    toBV W (A.seta t k z) = (toBV W A).seta t k (BitVec.ofInt W z) := by
  simp only [toBV, ISt.seta, St.seta, St.mk.injEq, true_and, and_true]
  funext s l; by_cases h : s = t
  · subst h; by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  · simp [h]

theorem spx_toBV_sete (A : ISt) (n : ℕ) (z : ℤ) :
    toBV W (A.sete n z) = (toBV W A).sete n (BitVec.ofInt W z) := by
  simp only [toBV, ISt.sete, St.sete, St.mk.injEq, true_and]
  funext p; by_cases h : p = n
  · subst h; simp
  · simp [h]

theorem spx_toInt_nn {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ (W - 1)) :
    (BitVec.ofInt W z).toInt = z := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; simp at h1; have : z = 0 := by omega
    subst this; simp
  · rw [BitVec.toInt_ofInt]
    have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
      push_cast; rw [← pow_succ']; congr 1; omega
    apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem spx_toInt {z : ℤ} (hW : 1 ≤ W) (h : ChenCapacityTerminals.Exact.SPI.InR W z) : (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  obtain ⟨h1, h2⟩ := h
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem spx_toNat_nn {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ W) :
    (BitVec.ofInt W z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt]; congr 1
  apply Int.emod_eq_of_lt h0; push_cast; exact h1

theorem spx_pow_half_le : (2 : ℤ) ^ (W - 1) ≤ 2 ^ W :=
  pow_le_pow_right₀ (by norm_num) (by omega)

theorem spx_win_lt {z : ℤ} (h0 : 0 ≤ z) (hw : Win W z.toNat) : z < 2 ^ (W - 1) := by
  unfold Win at hw
  have : ((100 + 32 * z.toNat + 32 : ℕ) : ℤ) ≤ ((2 ^ (W - 1) : ℕ) : ℤ) := by exact_mod_cast hw
  push_cast at this; omega

theorem spx_nat_toBV (A : ISt) (x : Fin NV) (h0 : 0 ≤ A.v x) (h1 : A.v x < 2 ^ (W - 1)) :
    (toBV W A).nat x = (A.v x).toNat := by
  simp only [St.nat, spx_toBV_v, spx_toInt_nn h0 h1]

def ReqOK (W : ℕ) (e : ℕ → ℤ) (b : ℕ) : Prop :=
  ∀ j, b ≤ j → j < b + 4 + 3 * (e (b + 1)).toNat → 0 ≤ e j ∧ e j < 2 ^ (W - 1)

theorem spx_readE {e : ℕ → ℤ} {b : ℕ} (h : ReqOK W e b) :
    readE (fun n => BitVec.ofInt W (e n)) b = readEI e b := by
  have key : ∀ j, b ≤ j → j < b + 4 + 3 * (e (b + 1)).toNat →
      (BitVec.ofInt W (e j)).toNat = (e j).toNat := by
    intro j h1 h2
    obtain ⟨a, c⟩ := h j h1 h2
    exact spx_toNat_nn a (lt_of_lt_of_le c spx_pow_half_le)
  simp only [readE, readEI]
  rw [key b le_rfl (by omega), key (b + 1) (by omega) (by omega),
    key (b + 2) (by omega) (by omega), key (b + 3) (by omega) (by omega)]
  congr 2
  apply List.map_congr_left
  intro i hi; rw [List.mem_range] at hi
  rw [key (b + 4 + 3 * i) (by omega) (by omega), key (b + 5 + 3 * i) (by omega) (by omega),
    key (b + 6 + 3 * i) (by omega) (by omega)]

theorem spx_writeE (e : ℕ → ℤ) (b : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) :
    (fun n => BitVec.ofInt W (writeEI e b Q Ans n)) =
      writeE (fun n => BitVec.ofInt W (e n)) b Q Ans := by
  funext a; simp only [writeEI, writeE]
  split_ifs <;> simp [BitVec.ofInt_natCast]

def flowSt (O : IntegerQuery → IntegerAnswer) (A : ISt) (q r : Fin NV) : ISt :=
  ⟨A.v, A.a, writeEI A.e (A.v r).toNat (readEI A.e (A.v q).toNat) (O (readEI A.e (A.v q).toNat))⟩

def flowCost (Q : IntegerQuery) : ℕ := 4 + 4 * Q.graph.arcs.length + 2 * Q.graph.n

inductive EX (W : ℕ) (O : IntegerQuery → IntegerAnswer) :
    HS → ISt → ℕ → List IntegerQuery → ISt → Prop where
  | skip (A) : EX W O .skip A 0 [] A
  | setc (x c A) : EX W O (.setc x c) A (cC c) [] (A.setv x c)
  | mov (x y A) : EX W O (.mov x y) A 2 [] (A.setv x (A.v y))
  | add (x y z A) : EX W O (.add x y z) A 1 [] (A.setv x (A.v y + A.v z))
  | sub (x y z A) : EX W O (.sub x y z) A 1 [] (A.setv x (A.v y - A.v z))
  | mul (x y z A) : EX W O (.mul x y z) A 1 [] (A.setv x (A.v y * A.v z))
  | aget (x t i A) (h0 : 0 ≤ A.v i) (hw : Win W (A.v i).toNat) :
      EX W O (.aget x t i) A (cA t) [] (A.setv x (A.a t (A.v i).toNat))
  | aset (t i y A) (h0 : 0 ≤ A.v i) (hw : Win W (A.v i).toNat) :
      EX W O (.aset t i y) A (cA t) [] (A.seta t (A.v i).toNat (A.v y))
  | eget (x p A) (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1)) :
      EX W O (.eget x p) A 1 [] (A.setv x (A.e (A.v p).toNat))
  | eset (p y A) (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1)) :
      EX W O (.eset p y) A 1 [] (A.sete (A.v p).toNat (A.v y))
  | flow (q r A) (hq0 : 0 ≤ A.v q) (hq1 : A.v q < 2 ^ (W - 1))
      (hr0 : 0 ≤ A.v r) (hr1 : A.v r < 2 ^ (W - 1)) (hreq : ReqOK W A.e (A.v q).toNat)
      (hval : (readEI A.e (A.v q).toNat).Valid) :
      EX W O (.flow q r) A (flowCost (readEI A.e (A.v q).toNat)) [readEI A.e (A.v q).toNat]
        (flowSt O A q r)
  | seq (a b A A1 A2 t1 t2 tr1 tr2) (ha : EX W O a A t1 tr1 A1) (hb : EX W O b A1 t2 tr2 A2) :
      EX W O (.seq a b) A (t1 + t2) (tr1 ++ tr2) A2
  | iteT (c a b A A' t tr) (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hlt : A.v c < 0) (ha : EX W O a A t tr A') :
      EX W O (.ite c a b) A (t + 1) tr A'
  | iteF (c a b A A' t tr) (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hge : ¬ A.v c < 0) (hb : EX W O b A t tr A') :
      EX W O (.ite c a b) A (t + 5) tr A'
  | loopF (c body A) (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hge : ¬ A.v c < 0) : EX W O (.loop c body) A 5 [] A
  | loopT (c body A A1 A2 t1 t2 tr1 tr2) (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hlt : A.v c < 0)
      (hb : EX W O body A t1 tr1 A1) (hr : EX W O (.loop c body) A1 t2 tr2 A2) :
      EX W O (.loop c body) A (t1 + 5 + t2) (tr1 ++ tr2) A2

theorem EX.sim (hW : 1 ≤ W) {s : HS} {A A' : ISt} {t : ℕ} {tr : List IntegerQuery}
    (h : EX W O s A t tr A') : HExecI W O s A t tr A' := by
  unfold HExecI
  induction h with
  | skip A => exact HExec.skip _
  | setc x c A => rw [spx_toBV_setv]; exact HExec.setc x c _
  | mov x y A => rw [spx_toBV_setv]; exact HExec.mov x y _
  | add x y z A => rw [spx_toBV_setv, BitVec.ofInt_add]; exact HExec.add x y z _
  | sub x y z A =>
    rw [spx_toBV_setv, sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← sub_eq_add_neg]
    exact HExec.sub x y z _
  | mul x y z A => rw [spx_toBV_setv, BitVec.ofInt_mul]; exact HExec.mul x y z _
  | aget x t i A h0 hw =>
    have hn := spx_nat_toBV (W := W) A i h0 (spx_win_lt h0 hw)
    have E := HExec.aget (O := O) x t i (toBV W A)
      (by rw [spx_toBV_v, spx_toInt_nn h0 (spx_win_lt h0 hw)]; exact h0) (by rw [hn]; exact hw)
    rw [hn] at E
    rw [spx_toBV_setv]; exact E
  | aset t i y A h0 hw =>
    have hn := spx_nat_toBV (W := W) A i h0 (spx_win_lt h0 hw)
    have E := HExec.aset (O := O) t i y (toBV W A)
      (by rw [spx_toBV_v, spx_toInt_nn h0 (spx_win_lt h0 hw)]; exact h0) (by rw [hn]; exact hw)
    rw [hn] at E
    rw [spx_toBV_seta]; exact E
  | eget x p A h0 h1 =>
    have hn := spx_nat_toBV (W := W) A p h0 h1
    have E := HExec.eget (O := O) x p (toBV W A) (by rw [spx_toBV_v, spx_toInt_nn h0 h1]; exact h0)
    rw [hn] at E
    rw [spx_toBV_setv]; exact E
  | eset p y A h0 h1 =>
    have hn := spx_nat_toBV (W := W) A p h0 h1
    have E := HExec.eset (O := O) p y (toBV W A) (by rw [spx_toBV_v, spx_toInt_nn h0 h1]; exact h0)
    rw [hn] at E
    rw [spx_toBV_sete]; exact E
  | flow q r A hq0 hq1 hr0 hr1 hreq hval =>
    have hnq := spx_nat_toBV (W := W) A q hq0 hq1
    have hnr := spx_nat_toBV (W := W) A r hr0 hr1
    have hR : readE (toBV W A).e ((toBV W A).nat q) = readEI A.e (A.v q).toNat := by
      rw [hnq]; exact spx_readE hreq
    have E := HExec.flow (O := O) q r (toBV W A)
      (by rw [spx_toBV_v, spx_toInt_nn hq0 hq1]; exact hq0)
      (by rw [spx_toBV_v, spx_toInt_nn hr0 hr1]; exact hr0) (by rw [hR]; exact hval)
    rw [hR, hnr] at E
    unfold flowCost
    have hst : toBV W (flowSt O A q r) = ⟨(toBV W A).v, (toBV W A).a,
        writeE (toBV W A).e (A.v r).toNat (readEI A.e (A.v q).toNat)
          (O (readEI A.e (A.v q).toNat))⟩ := by
      simp only [toBV, flowSt]; rw [spx_writeE]
    rw [hst]; exact E
  | seq a b A A1 A2 t1 t2 tr1 tr2 _ _ iha ihb => exact HExec.seq _ _ _ _ _ _ _ _ _ iha ihb
  | iteT c a b A A' t tr hc hlt _ ih =>
    exact HExec.iteT _ _ _ _ _ _ _ (by rw [spx_toBV_v, spx_toInt hW hc]; exact hlt) ih
  | iteF c a b A A' t tr hc hge _ ih =>
    exact HExec.iteF _ _ _ _ _ _ _ (by rw [spx_toBV_v, spx_toInt_nn (by omega) hc.2]; exact hge) ih
  | loopF c body A hc hge =>
    exact HExec.loopF _ _ _ (by rw [spx_toBV_v, spx_toInt_nn (by omega) hc.2]; exact hge)
  | loopT c body A A1 A2 t1 t2 tr1 tr2 hc hlt _ _ ihb ihr =>
    exact HExec.loopT _ _ _ _ _ _ _ _ _ (by rw [spx_toBV_v, spx_toInt hW hc]; exact hlt) ihb ihr

def XN (W : ℕ) (O : IntegerQuery → IntegerAnswer) (s : HS) (A : ISt) (c : ℕ) (P : ISt → Prop) :
    Prop := ∃ t A', EX W O s A t [] A' ∧ t ≤ c ∧ P A'

theorem XN.seq {s1 s2 : HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : XN W O s1 A c1 P1) (h2 : ∀ A1, P1 A1 → XN W O s2 A1 c2 P2) :
    XN W O (.seq s1 s2) A (c1 + c2) P2 := by
  obtain ⟨t1, A1, E1, ht1, p1⟩ := h1
  obtain ⟨t2, A2, E2, ht2, p2⟩ := h2 A1 p1
  exact ⟨t1 + t2, A2, by simpa using EX.seq _ _ _ _ _ _ _ _ _ E1 E2, by omega, p2⟩

theorem XN.mono {s : HS} {A : ISt} {c c' : ℕ} {P P' : ISt → Prop}
    (h : XN W O s A c P) (hc : c ≤ c') (hP : ∀ A', P A' → P' A') : XN W O s A c' P' := by
  obtain ⟨t, A', E, ht, p⟩ := h
  exact ⟨t, A', E, by omega, hP _ p⟩

theorem XN.seqs_cons {s : HS} {r : List HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : XN W O s A c1 P1) (h2 : ∀ A1, P1 A1 → XN W O (seqs r) A1 c2 P2) :
    XN W O (seqs (s :: r)) A (c1 + c2) P2 := XN.seq h1 h2

theorem XN.ite {c : Fin NV} {a b : HS} {A : ISt} {ca cb : ℕ} {P : ISt → Prop}
    (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (ha : A.v c < 0 → XN W O a A ca P) (hb : ¬ A.v c < 0 → XN W O b A cb P) :
    XN W O (.ite c a b) A (max ca cb + 5) P := by
  by_cases h : A.v c < 0
  · obtain ⟨t, A', E, ht, p⟩ := ha h
    exact ⟨t + 1, A', EX.iteT _ _ _ _ _ _ _ hc h E, by omega, p⟩
  · obtain ⟨t, A', E, ht, p⟩ := hb h
    exact ⟨t + 5, A', EX.iteF _ _ _ _ _ _ _ hc h E, by omega, p⟩

def wv : HS → List (Fin NV)
  | .setc x _ => [x]
  | .mov x _ => [x]
  | .add x _ _ => [x]
  | .sub x _ _ => [x]
  | .mul x _ _ => [x]
  | .aget x _ _ => [x]
  | .eget x _ => [x]
  | .seq a b => wv a ++ wv b
  | .ite _ a b => wv a ++ wv b
  | .loop _ b => wv b
  | _ => []

def wa : HS → List (Fin NA)
  | .aset t _ _ => [t]
  | .seq a b => wa a ++ wa b
  | .ite _ a b => wa a ++ wa b
  | .loop _ b => wa b
  | _ => []

def we : HS → Bool
  | .eset _ _ => true
  | .flow _ _ => true
  | .seq a b => we a || we b
  | .ite _ a b => we a || we b
  | .loop _ b => we b
  | _ => false

theorem EX.frame {s : HS} {A B : ISt} {t : ℕ} {tr : List IntegerQuery}
    (h : EX W O s A t tr B) :
    (∀ z, z ∉ wv s → B.v z = A.v z) ∧ (∀ z, z ∉ wa s → B.a z = A.a z) ∧
      (we s = false → B.e = A.e) := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | setc x c A | mov x c A | add x c _ A | sub x c _ A | mul x c _ A =>
    refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [wv, List.mem_singleton] at hz; simp [hz]
  | aget x t i A _ _ =>
    refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [wv, List.mem_singleton] at hz; simp [hz]
  | eget x p A _ _ =>
    refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [wv, List.mem_singleton] at hz; simp [hz]
  | aset t i y A _ _ =>
    refine ⟨fun _ _ => rfl, fun z hz => ?_, fun _ => rfl⟩
    simp only [wa, List.mem_singleton] at hz
    funext l; simp [hz]
  | eset p y A _ _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => by simp [we] at h⟩
  | flow q r A _ _ _ _ _ _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => by simp [we] at h⟩
  | seq a b A A1 A2 t1 t2 tr1 tr2 _ _ iha ihb =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun hz => ?_⟩
    · simp only [wv, List.mem_append, not_or] at hz; rw [ihb.1 z hz.2, iha.1 z hz.1]
    · simp only [wa, List.mem_append, not_or] at hz; rw [ihb.2.1 z hz.2, iha.2.1 z hz.1]
    · simp only [we, Bool.or_eq_false_iff] at hz; rw [ihb.2.2 hz.2, iha.2.2 hz.1]
  | iteT c a b A A' t tr _ _ _ ih =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun hz => ?_⟩
    · simp only [wv, List.mem_append, not_or] at hz; exact ih.1 z hz.1
    · simp only [wa, List.mem_append, not_or] at hz; exact ih.2.1 z hz.1
    · simp only [we, Bool.or_eq_false_iff] at hz; exact ih.2.2 hz.1
  | iteF c a b A A' t tr _ _ _ ih =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun hz => ?_⟩
    · simp only [wv, List.mem_append, not_or] at hz; exact ih.1 z hz.2
    · simp only [wa, List.mem_append, not_or] at hz; exact ih.2.1 z hz.2
    · simp only [we, Bool.or_eq_false_iff] at hz; exact ih.2.2 hz.2
  | loopF => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | loopT c body A A1 A2 t1 t2 tr1 tr2 _ _ _ _ ihb ihr =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun hz => ?_⟩
    · rw [ihr.1 z hz, ihb.1 z hz]
    · rw [ihr.2.1 z hz, ihb.2.1 z hz]
    · simp only [we] at hz ihr; rw [ihr.2.2 hz, ihb.2.2 hz]

theorem XN.frame {s : HS} {A : ISt} {c : ℕ} {P : ISt → Prop} (h : XN W O s A c P) :
    XN W O s A c (fun B => P B ∧ (∀ z, z ∉ wv s → B.v z = A.v z) ∧
      (∀ z, z ∉ wa s → B.a z = A.a z) ∧ (we s = false → B.e = A.e)) := by
  obtain ⟨t, B, E, ht, hP⟩ := h
  exact ⟨t, B, E, ht, hP, EX.frame E⟩

def swp (W : ℕ) : HS → (ISt → Prop) → ISt → Prop
  | .skip, Q, A => Q A
  | .setc x c, Q, A => Q (A.setv x c)
  | .mov x y, Q, A => Q (A.setv x (A.v y))
  | .add x y z, Q, A => Q (A.setv x (A.v y + A.v z))
  | .sub x y z, Q, A => Q (A.setv x (A.v y - A.v z))
  | .mul x y z, Q, A => Q (A.setv x (A.v y * A.v z))
  | .aget x t i, Q, A => (0 ≤ A.v i ∧ Win W (A.v i).toNat) ∧ Q (A.setv x (A.a t (A.v i).toNat))
  | .aset t i y, Q, A => (0 ≤ A.v i ∧ Win W (A.v i).toNat) ∧ Q (A.seta t (A.v i).toNat (A.v y))
  | .eget x p, Q, A => (0 ≤ A.v p ∧ A.v p < 2 ^ (W - 1)) ∧ Q (A.setv x (A.e (A.v p).toNat))
  | .eset p y, Q, A => (0 ≤ A.v p ∧ A.v p < 2 ^ (W - 1)) ∧ Q (A.sete (A.v p).toNat (A.v y))
  | .seq a b, Q, A => swp W a (swp W b Q) A
  | .ite c a b, Q, A => ChenCapacityTerminals.Exact.SPI.InR W (A.v c) ∧ (A.v c < 0 → swp W a Q A) ∧ (¬ A.v c < 0 → swp W b Q A)
  | .loop _ _, _, _ => False
  | .flow _ _, _, _ => False

def scost : HS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ t _ => cA t
  | .aset t _ _ => cA t
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .seq a b => scost a + scost b
  | .ite _ a b => max (scost a) (scost b) + 5
  | .loop _ _ => 0
  | .flow _ _ => 0

theorem swp_ok : ∀ (s : HS) (Q : ISt → Prop) (A : ISt), swp W s Q A → XN W O s A (scost s) Q
  | .skip, Q, A, h => ⟨0, A, EX.skip A, le_refl _, h⟩
  | .setc x c, Q, A, h => ⟨_, _, EX.setc x c A, le_refl _, h⟩
  | .mov x y, Q, A, h => ⟨_, _, EX.mov x y A, le_refl _, h⟩
  | .add x y z, Q, A, h => ⟨_, _, EX.add x y z A, le_refl _, h⟩
  | .sub x y z, Q, A, h => ⟨_, _, EX.sub x y z A, le_refl _, h⟩
  | .mul x y z, Q, A, h => ⟨_, _, EX.mul x y z A, le_refl _, h⟩
  | .aget x t i, Q, A, h => ⟨_, _, EX.aget x t i A h.1.1 h.1.2, le_refl _, h.2⟩
  | .aset t i y, Q, A, h => ⟨_, _, EX.aset t i y A h.1.1 h.1.2, le_refl _, h.2⟩
  | .eget x p, Q, A, h => ⟨_, _, EX.eget x p A h.1.1 h.1.2, le_refl _, h.2⟩
  | .eset p y, Q, A, h => ⟨_, _, EX.eset p y A h.1.1 h.1.2, le_refl _, h.2⟩
  | .seq a b, Q, A, h => XN.seq (swp_ok a _ A h) (fun A1 h1 => swp_ok b Q A1 h1)
  | .ite c a b, Q, A, h => XN.ite h.1 (fun hc => swp_ok a Q A (h.2.1 hc))
      (fun hc => swp_ok b Q A (h.2.2 hc))
  | .loop _ _, _, _, h => h.elim
  | .flow _ _, _, _, h => h.elim

theorem swp_mono : ∀ (s : HS) (Q Q' : ISt → Prop) (A : ISt), (∀ B, Q B → Q' B) →
    swp W s Q A → swp W s Q' A
  | .skip, _, _, _, hQ, h => hQ _ h
  | .setc _ _, _, _, _, hQ, h => hQ _ h
  | .mov _ _, _, _, _, hQ, h => hQ _ h
  | .add _ _ _, _, _, _, hQ, h => hQ _ h
  | .sub _ _ _, _, _, _, hQ, h => hQ _ h
  | .mul _ _ _, _, _, _, hQ, h => hQ _ h
  | .aget _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aset _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eget _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eset _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .seq a b, Q, Q', A, hQ, h => swp_mono a _ _ A (fun B hB => swp_mono b Q Q' B hQ hB) h
  | .ite _ a b, Q, Q', A, hQ, h => ⟨h.1, fun hc => swp_mono a Q Q' A hQ (h.2.1 hc),
      fun hc => swp_mono b Q Q' A hQ (h.2.2 hc)⟩
  | .loop _ _, _, _, _, _, h => h.elim
  | .flow _ _, _, _, _, _, h => h.elim

theorem swp_seq {a b : HS} {A : ISt} {c : ℕ} {Q : ISt → Prop}
    (h : swp W a (fun B => XN W O b B c Q) A) : XN W O (.seq a b) A (scost a + c) Q :=
  XN.seq (swp_ok a _ A h) (fun _ h1 => h1)

def sfor (i c lim one : Fin NV) (body : HS) : HS :=
  seqs [.setc i 0, .setc c 0, .sub c c lim,
        .loop c (seqs [body, .add i i one, .add c c one])]

theorem sfor_runs (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (hoi : one ≠ i) (hoc : one ≠ c)
    (body : HS) (N cost : ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hNW : (N : ℤ) < 2 ^ (W - 1))
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      XN W O body B cost
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    XN W O (sfor i c lim one body) A (N * (cost + 7) + 20) (Inv N) := by
  have hb : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  let Inv' : ℕ → ISt → Prop := fun k B =>
    Inv k B ∧ B.v i = k ∧ B.v c = (k : ℤ) - N ∧ B.v one = 1
  have loopR : ∀ j k, k + j = N → ∀ B, Inv' k B →
      XN W O (.loop c (seqs [body, .add i i one, .add c c one])) B (j * (cost + 7) + 5)
        (Inv N) := by
    intro j
    induction j with
    | zero =>
      intro k hk B hB
      have hkN : k = N := by omega
      subst hkN
      refine ⟨5, B, EX.loopF _ _ _ ?_ ?_, by omega, hB.1⟩
      · rw [hB.2.2.1]; constructor <;> push_cast <;> omega
      · rw [hB.2.2.1]; simp
    | succ j ih =>
      intro k hk B hB
      obtain ⟨hI, hi, hc, ho⟩ := hB
      obtain ⟨t1, B1, E1, ht1, hI1, hi1, hc1, ho1⟩ := hstep k (by omega) B hI hi hc ho
      have E2 := EX.add (W := W) (O := O) i i one B1
      have E3 := EX.add (W := W) (O := O) c c one (B1.setv i (B1.v i + B1.v one))
      have hB3 : Inv' (k + 1) ((B1.setv i (B1.v i + B1.v one)).setv c
          ((B1.setv i (B1.v i + B1.v one)).v c + (B1.setv i (B1.v i + B1.v one)).v one)) := by
        refine ⟨(hInv _ _ _ (hInv _ _ _ hI1).1).2, ?_, ?_, ?_⟩
        · simp [ISt.setv_v, hic, hi1, ho1]
        · simp [ISt.setv_v, Ne.symm hic, hc1, ho1, hoi]; ring
        · simp [ISt.setv_v, hoi, hoc, ho1]
      obtain ⟨t2, B2, E4, ht2, hP⟩ := ih (k + 1) (by omega) _ hB3
      have Eb := EX.seq _ _ _ _ _ _ _ _ _ E1 (EX.seq _ _ _ _ _ _ _ _ _ E2
        (EX.seq _ _ _ _ _ _ _ _ _ E3 (EX.skip _)))
      refine ⟨_ + 5 + t2, B2, EX.loopT c _ B _ B2 _ t2 _ [] ?_ ?_ (by simpa [seqs] using Eb) E4, ?_, hP⟩
      · rw [hc]; constructor <;> push_cast <;> omega
      · rw [hc]; push_cast; omega
      · nlinarith

  have E1 := EX.setc (W := W) (O := O) i 0 A
  have E2 := EX.setc (W := W) (O := O) c 0 (A.setv i 0)
  have E3 := EX.sub (W := W) (O := O) c c lim ((A.setv i 0).setv c 0)
  have hB : Inv' 0 ((((A.setv i 0).setv c 0)).setv c (((A.setv i 0).setv c 0).v c -
      ((A.setv i 0).setv c 0).v lim)) := by
    refine ⟨(hInv _ _ _ (hInv _ _ _ (hInv _ _ _ h0).1).2).2, ?_, ?_, ?_⟩
    · simp [ISt.setv_v, hic]
    · simp [ISt.setv_v, hlc, hli, hN]
    · simp [ISt.setv_v, hoi, hoc, hone]
  obtain ⟨t4, B4, E4, ht4, hP⟩ := loopR N 0 (by omega) _ hB
  refine ⟨_, B4, EX.seq _ _ _ _ _ _ _ _ _ E1 (EX.seq _ _ _ _ _ _ _ _ _ E2
    (EX.seq _ _ _ _ _ _ _ _ _ E3 (EX.seq _ _ _ _ _ _ _ _ _ E4 (EX.skip _)))), ?_, hP⟩
  have : cC 0 = 2 := by decide
  rw [this]; omega

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def cmN (d x : Fin NV) : HS :=
  seqs [.sub 24 x 13, .sub 25 13 x, .ite 24 (.add d 19 x) (.ite 25 (.add d 19 x) (.mov d 0))]

def cmS (d x : Fin NV) : HS :=
  seqs [.sub 24 x 12, .sub 25 12 x, .ite 24 (cmN d x) (.ite 25 (cmN d x) (.setc d 0))]

def halfB : HS := seqs [.sub 27 31 0, .ite 27 (.mov 31 0) (seqs [.add 30 30 0, .setc 31 0])]

def leafH : HS := seqs [.eget 13 14, .mov 16 14, .setc 17 0, .mov 18 10]

def encH : HS := seqs [.mov 13 10, .add 18 10 0, .setc 27 2, .sub 27 9 27,
  .ite 27 (seqs [.mov 16 14, .mov 17 30]) (seqs [.add 16 14 30, .sub 17 15 30])]

def hdrA : HS := seqs [.aget 8 26 2, .aget 9 27 2, .eget 10 8, .add 27 8 0, .eget 11 27,
  .add 27 27 0, .eget 12 27, .add 27 11 11, .add 27 27 11, .add 14 8 27, .setc 27 5,
  .add 14 14 27, .sub 27 14 0, .eget 15 27, .setc 30 0, .setc 31 0]

def hdrB : HS := seqs [.sub 27 9 0, .ite 27 leafH encH]

def hdr : HS := seqs [hdrA, sfor 20 21 15 0 halfB, hdrB]

def cmB : HS := seqs [.mov 22 20, cmS 23 22, .aset 29 20 23]

def cmFill : HS := sfor 20 21 18 0 cmB

def arcB : HS := seqs [.eget 22 26, .aget 23 29 22, .eset 5 23, .add 5 5 0, .add 26 26 0,
  .eget 22 26, .aget 23 29 22, .eset 5 23, .add 5 5 0, .add 26 26 0,
  .eget 22 26, .eset 5 22, .add 5 5 0, .add 26 26 0]

def harcB : HS := seqs [.add 27 16 20, .eget 22 27, .aget 23 29 22, .eset 5 23, .add 5 5 0,
  .eset 5 40, .add 5 5 0, .eset 5 1, .add 5 5 0]

def wbodyA : HS := seqs [.mov 19 6, .aset 28 2 19, cmFill, .setc 27 4, .add 26 8 27]

def wbodyB : HS := seqs [.mov 22 13, .aget 23 29 22, .mov 40 23]

def wbody : HS := seqs [hdr, wbodyA, sfor 20 21 11 0 arcB, wbodyB, sfor 20 21 17 0 harcB,
  .add 6 6 18, .add 7 7 11, .add 7 7 17]

def insB : HS := seqs [.aget 23 29 20, .add 27 33 23, .eget 28 27, .aset 22 20 28, .aset 23 20 34,
  .add 34 34 28]

def lvB : HS := seqs [.eget 22 26, .add 26 26 0, .eget 23 26, .add 26 26 0, .eget 28 26,
  .add 26 26 0, .aget 24 22 22, .aget 25 22 23, .sub 27 25 24, .sub 27 27 0,
  .ite 27 .skip (.add 35 35 28)]

def wlB : HS := seqs [.aget 24 22 20, .sub 27 24 0,
  .ite 27 .skip (seqs [.add 28 29 20, .eget 22 28, .eset 56 22, .add 56 56 0])]

def wrl : HS := seqs [.mov 61 35, .mov 62 56, .mov 63 34, .add 29 14 15, sfor 20 21 10 0 wlB]

def leafA : HS := seqs [.setc 35 0, .setc 27 4, .add 26 8 27, sfor 20 21 11 0 lvB]

def leafB : HS := seqs [.sub 27 35 1, .ite 27 (seqs [.sub 27 35 61, .ite 27 wrl .skip]) .skip]

def leafP : HS := seqs [leafA, leafB]

def caB : HS := seqs [.eget 22 26, .add 26 26 0, .eget 23 26, .add 26 26 0, .eget 28 26,
  .add 26 26 0, .aget 25 22 23, .sub 27 25 0,
  .ite 27 .skip (seqs [.aget 24 22 22, .sub 27 24 0, .ite 27 (.mov 24 34) (.aget 24 23 22),
    .eset 5 24, .add 5 5 0, .aget 24 23 23, .eset 5 24, .add 5 5 0, .eset 5 28, .add 5 5 0,
    .add 37 37 0])]

def cjB : HS := seqs [.add 27 16 20, .eget 22 27, .aget 24 22 22, .sub 27 24 0,
  .ite 27 .skip (seqs [.aget 24 23 22, .eset 5 24, .add 5 5 0, .add 39 39 0])]

def cpB : HS := seqs [.aget 24 22 20, .sub 27 24 0,
  .ite 27 .skip (seqs [.add 28 29 20, .eget 22 28, .eset 5 22, .add 5 5 0])]

def encA : HS := seqs [.mov 36 56, .setc 27 4, .add 5 36 27, .setc 37 0, .add 26 8 27,
  sfor 20 21 11 0 caB]

def encB : HS := seqs [.add 27 34 0, .eset 36 27, .add 27 36 0, .eset 27 37, .add 27 27 0,
  .eset 27 34, .mov 38 5, .add 5 5 0, .setc 39 0, sfor 20 21 17 0 cjB, .eset 38 39]

def encC : HS := seqs [.add 29 14 15, sfor 20 21 10 0 cpB, .add 28 29 12, .eget 22 28,
  .eset 5 22, .add 5 5 0, .mov 56 5]

def encD : HS := seqs [.setc 27 0, .sub 27 27 39, .ite 27 (seqs [.aset 25 51 36, .add 51 51 0]) .skip]

def encP : HS := seqs [encA, encB, encC, encD]

def dbody : HS := seqs [hdr, .aget 19 28 2, cmFill, .setc 34 0, sfor 20 21 10 0 insB,
  .sub 27 9 0, .ite 27 leafP encP]

def preW : HS := seqs [.setc 0 1, .add 1 59 59, .mov 4 56, .setc 27 4, .add 5 4 27, .setc 6 2,
  .setc 7 0]

def headW : HS := seqs [.eset 4 6, .add 27 4 0, .eset 27 7, .add 27 27 0, .setc 28 0, .eset 27 28,
  .add 27 27 0, .eset 27 0, .mov 32 5]

def postF : HS := seqs [.add 33 32 7, .add 27 33 6, .mov 56 27]

def blockProg : HS := seqs [preW, sfor 2 3 50 0 wbody, headW, .flow 4 32, postF,
  sfor 2 3 50 0 dbody]

theorem sfor_frame (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (hoi : one ≠ i) (hoc : one ≠ c) (body : HS)
    (hbi : i ∉ wv body) (hbc : c ∉ wv body) (hbo : one ∉ wv body) (hbl : lim ∉ wv body)
    (N cost : ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hNW : (N : ℤ) < 2 ^ (W - 1))
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k →
      (∀ z, z ∉ wv (sfor i c lim one body) → B.v z = A.v z) →
      (∀ t, t ∉ wa body → B.a t = A.a t) →
      XN W O body B cost (Inv (k + 1))) :
    XN W O (sfor i c lim one body) A (N * (cost + 7) + 20) (fun B => Inv N B ∧
      (∀ z, z ∉ wv (sfor i c lim one body) → B.v z = A.v z) ∧
      (∀ t, t ∉ wa body → B.a t = A.a t) ∧ (we body = false → B.e = A.e)) := by
  have hwv : ∀ z, z ∉ wv (sfor i c lim one body) → z ∉ wv body ∧ z ≠ i ∧ z ≠ c := by
    intro z hz
    simp only [sfor, seqs, wv, List.mem_append, List.mem_singleton, not_or, List.not_mem_nil,
      or_false] at hz
    tauto
  let Inv' : ℕ → ISt → Prop := fun k B => Inv k B ∧
    (∀ z, z ∉ wv (sfor i c lim one body) → B.v z = A.v z) ∧
    (∀ t, t ∉ wa body → B.a t = A.a t) ∧ (we body = false → B.e = A.e)
  have := sfor_runs (W := W) (O := O) i c lim one hic hli hlc hoi hoc body N cost Inv' A hN hone hNW
    ?_ ⟨h0, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ ?_
  · exact this
  · intro k B w ⟨h1, h2, h3, h4⟩
    refine ⟨⟨(hInv k B w h1).1, fun z hz => ?_, h3, h4⟩, ⟨(hInv k B w h1).2, fun z hz => ?_, h3, h4⟩⟩
    · have := hwv z hz; simp [ISt.setv_v, this.2.1, h2 z hz]
    · have := hwv z hz; simp [ISt.setv_v, this.2.2, h2 z hz]
  · intro k hk B ⟨h1, h2, h3, h4⟩ hi hc ho
    have R := (hstep k hk B h1 hi h2 h3).frame
    refine R.mono le_rfl ?_
    rintro B' ⟨p1, f1, f2, f3⟩
    refine ⟨⟨p1, fun z hz => ?_, fun t ht => ?_, fun hw => ?_⟩, ?_, ?_, ?_⟩
    · rw [f1 z (hwv z hz).1, h2 z hz]
    · rw [f2 t ht, h3 t ht]
    · rw [f3 hw, h4 hw]
    · rw [f1 i hbi, hi]
    · rw [f1 c hbc, hc]
    · rw [f1 one hbo, ho]

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

def hsOf (κ nJ : ℕ) : ℕ := if κ ≤ 1 then 0 else nJ / 2
def hnOf (κ nJ : ℕ) : ℕ := if κ = 0 then 0 else if κ = 1 then nJ / 2 else nJ - nJ / 2
def Hof (nd : INode) (κ : ℕ) : List ℕ :=
  (nd.J.drop (hsOf κ nd.J.length)).take (hnOf κ nd.J.length)
def snkOf (nd : INode) (κ : ℕ) : ℕ := if κ = 0 then nd.J.headD 0 else nd.k
def nIOf (nd : INode) (κ : ℕ) : ℕ := if κ = 0 then nd.k else nd.k + 1

theorem spx_cq (nd : INode) (κ U : ℕ) : (compOf nd κ).query U =
    ⟨⟨nIOf nd κ, nd.arcs ++ (Hof nd κ).map (fun t => (⟨t, snkOf nd κ, U⟩ : IntegerArc))⟩, nd.rt, snkOf nd κ⟩ := by
  unfold compOf
  rcases κ with _ | _ | κ
  · simp [Comp.query, leafQI, INode.net, Hof, hsOf, hnOf, snkOf, nIOf]
  · simp [Comp.query, encQI, Hof, hsOf, hnOf, snkOf, nIOf, halfL]
  · have : nd.J.length - nd.J.length / 2 = (nd.J.drop (nd.J.length / 2)).length := by simp
    simp only [Comp.query, encQI, Hof, hsOf, hnOf, snkOf, nIOf, halfR]
    simp only [show ¬ (κ + 1 + 1 = 0) by omega, show ¬ (κ + 1 + 1 = 1) by omega,
      show ¬ (κ + 1 + 1 ≤ 1) by omega, if_false]
    rw [this, List.take_length]

theorem spx_Hof_length (nd : INode) (κ : ℕ) : (Hof nd κ).length = hnOf κ nd.J.length := by
  unfold Hof hnOf hsOf
  split_ifs <;> simp <;> omega

theorem spx_Hof_getD (nd : INode) (κ j : ℕ) (hj : j < hnOf κ nd.J.length) :
    (Hof nd κ).getD j 0 = nd.J.getD (hsOf κ nd.J.length + j) 0 := by
  unfold Hof
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, List.getElem?_drop]

theorem spx_hn_le (κ nJ : ℕ) : hsOf κ nJ + hnOf κ nJ ≤ nJ := by
  unfold hsOf hnOf; split_ifs <;> omega

def mapA (Q : IntegerQuery) (off : ℕ) : List IntegerArc :=
  Q.graph.arcs.map (fun e => ⟨cmap Q off e.tail, cmap Q off e.head, e.capacity⟩)

def nsum (l : List IntegerQuery) : ℕ := (l.map fun Q => Q.graph.n).sum

theorem spx_joinArcs_append (l1 l2 : List IntegerQuery) (off : ℕ) :
    joinArcs (l1 ++ l2) off = joinArcs l1 off ++ joinArcs l2 (off + nsum l1) := by
  induction l1 generalizing off with
  | nil => simp [joinArcs, nsum]
  | cons Q l ih => simp [joinArcs, ih, nsum, Nat.add_assoc]

theorem spx_joinArcs_single (Q : IntegerQuery) (off : ℕ) : joinArcs [Q] off = mapA Q off := by
  simp [joinArcs, mapA]

theorem spx_joinArcs_length (qs : List IntegerQuery) (off : ℕ) :
    (joinArcs qs off).length = (qs.map fun Q => Q.graph.arcs.length).sum := by
  induction qs generalizing off with
  | nil => simp [joinArcs]
  | cons Q l ih => simp [joinArcs, ih]

theorem spx_joinOffs_length (qs : List IntegerQuery) (off : ℕ) :
    (joinOffs qs off).length = qs.length := by
  induction qs generalizing off with
  | nil => simp [joinOffs]
  | cons Q l ih => simp [joinOffs, ih]

theorem spx_joinOffs_getD (qs : List IntegerQuery) (off i : ℕ) (hi : i < qs.length) :
    (joinOffs qs off).getD i 0 = off + nsum (qs.take i) := by
  induction qs generalizing off i with
  | nil => simp at hi
  | cons Q l ih =>
    rcases i with _ | i
    · simp [joinOffs, nsum]
    · simp only [joinOffs, List.getD_cons_succ, List.take_succ_cons]
      rw [ih _ _ (by simpa using hi)]
      simp [nsum, Nat.add_assoc]

theorem spx_take_succ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem spx_nsum_take_succ (l : List IntegerQuery) (i : ℕ) (hi : i < l.length) (d : IntegerQuery) :
    nsum (l.take (i + 1)) = nsum (l.take i) + (l.getD i d).graph.n := by
  rw [spx_take_succ l i d hi]; simp [nsum]

theorem spx_nsum_le (l : List IntegerQuery) (i : ℕ) : nsum (l.take i) ≤ nsum l := by
  unfold nsum
  have h := List.take_append_drop i l
  have : (l.map fun Q => Q.graph.n).sum =
      ((l.take i ++ l.drop i).map fun Q => Q.graph.n).sum := by rw [h]
  rw [this, List.map_append, List.sum_append]; omega

theorem spx_joinArcs_take_succ (l : List IntegerQuery) (i : ℕ) (hi : i < l.length)
    (d : IntegerQuery) (off : ℕ) :
    joinArcs (l.take (i + 1)) off = joinArcs (l.take i) off ++ mapA (l.getD i d) (off + nsum (l.take i)) := by
  rw [spx_take_succ l i d hi, spx_joinArcs_append, spx_joinArcs_single]

theorem spx_joinQ_valid (qs : List IntegerQuery) (h : ∀ Q ∈ qs, Q.Valid) : (joinQ qs).Valid := by
  have key : ∀ (l : List IntegerQuery) (off : ℕ), (∀ Q ∈ l, Q.Valid) → 2 ≤ off →
      ∀ e ∈ joinArcs l off, e.tail < off + nsum l ∧ e.head < off + nsum l := by
    intro l
    induction l with
    | nil => simp [joinArcs]
    | cons Q l ih =>
      intro off hv ho e he
      simp only [joinArcs, List.mem_append, List.mem_map] at he
      have hQ := hv Q (by simp)
      have hl := ih (off + Q.graph.n) (fun Q' h' => hv Q' (by simp [h'])) (by omega)
      rcases he with ⟨a, ha, rfl⟩ | he
      · have := hQ.1.2 a ha
        simp only [nsum, List.map_cons, List.sum_cons]
        unfold cmap; constructor <;> split_ifs <;> omega
      · have := hl e he
        simp only [nsum, List.map_cons, List.sum_cons] at this ⊢; omega
  refine ⟨⟨by simp [joinQ, joinN], fun e he => ?_⟩, by simp [joinQ, joinN], by simp [joinQ, joinN]; omega,
    by simp [joinQ]⟩
  have := key qs 2 h le_rfl e he
  simpa [joinQ, joinN, nsum] using this

theorem spx_mem_proj (Q : IntegerQuery) (off : ℕ) (X : Finset ℕ) (x : ℕ) :
    x ∈ projShore Q off X ↔ x < Q.graph.n ∧ cmap Q off x ∈ X := by
  simp [projShore]

theorem spx_rank_succ (S : Finset ℕ) (x : ℕ) :
    rankI S (x + 1) = rankI S x + if x ∈ S then 1 else 0 := by
  unfold rankI
  rw [List.range_succ, List.filter_append]
  by_cases hx : x ∈ S <;> simp [hx]

theorem spx_rank_le (S : Finset ℕ) (x : ℕ) : rankI S x ≤ x := by
  unfold rankI
  exact (List.length_filter_le _ _).trans (by simp)

theorem spx_rank_mono (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : rankI S x ≤ rankI S y := by
  induction y with
  | zero => have : x = 0 := by omega
            subst this; exact le_rfl
  | succ y ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · rw [spx_rank_succ]; have := ih (by omega); omega
    · rw [h']

theorem spx_rank_lt (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (h : x < y) : rankI S x < rankI S y := by
  have h1 := spx_rank_succ S x
  rw [if_pos hx] at h1
  have := spx_rank_mono S (show x + 1 ≤ y by omega)
  omega

theorem spx_filter_range_succ (S : Finset ℕ) (x : ℕ) :
    (List.range (x + 1)).filter (· ∈ S) = (List.range x).filter (· ∈ S) ++ (if x ∈ S then [x] else []) := by
  rw [List.range_succ, List.filter_append]
  by_cases hx : x ∈ S <;> simp [hx]

theorem spx_rank_eq_len (S : Finset ℕ) (x : ℕ) :
    rankI S x = ((List.range x).filter (· ∈ S)).length := rfl

theorem spx_icut_take_succ (arcs : List IntegerArc) (S : Finset ℕ) (j : ℕ) (hj : j < arcs.length) :
    icut (arcs.take (j + 1)) S = icut (arcs.take j) S +
      (if (arcs.getD j default).tail ∉ S ∧ (arcs.getD j default).head ∈ S then
        (arcs.getD j default).capacity else 0) := by
  unfold icut; rw [spx_take_succ arcs j default hj]; simp

theorem spx_icut_le (arcs : List IntegerArc) (S : Finset ℕ) (B : ℕ)
    (h : ∀ e ∈ arcs, e.capacity ≤ B) : icut arcs S ≤ arcs.length * B := by
  unfold icut
  induction arcs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih (fun e he => h e (by simp [he]))
    have h2 := h a (by simp)
    split_ifs <;> nlinarith

theorem spx_length_le_of_nodup (J : List ℕ) (k : ℕ) (hnd : J.Nodup) (h : ∀ t ∈ J, t < k) :
    J.length ≤ k := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc J.toFinset.card ≤ (Finset.range k).card :=
        Finset.card_le_card (fun t ht => by simpa using h t (by simpa using ht))
    _ = k := Finset.card_range k

theorem spx_getD_append_single {α : Type} (l : List α) (a d : α) (r : ℕ) :
    (l ++ [a]).getD r d = if r < l.length then l.getD r d else if r = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [List.getElem?_eq_none (by omega : l.length ≤ r)]

theorem spx_bestOf_append (c0 : ℕ × List ℕ) (l1 l2 : List (ℕ × List ℕ)) :
    bestOf c0 (l1 ++ l2) = bestOf (bestOf c0 l1) l2 := by
  simp [bestOf, List.foldl_append]

theorem spx_nodeAt_mono {A B : ISt} {p : ℕ} {nd : INode} (h : NodeAtI A p nd)
    (he : ∀ a < p + nodeSz nd, B.e a = A.e a) : NodeAtI B p nd := by
  have hk := h.hk; have hm := h.hm; have hrt := h.hrt; have hnj := h.hnj
  have harc := h.harc; have hJ := h.hJ; have hph := h.hph
  unfold nodeSz at he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he _ (by omega), hk]
  · rw [he _ (by omega), hm]
  · rw [he _ (by omega), hrt]
  · rw [he _ (by omega), hnj]
  · intro i hi
    have := harc i hi
    rw [he _ (by nlinarith), he _ (by nlinarith), he _ (by nlinarith)]; exact this
  · intro j hj; rw [he _ (by omega), hJ j hj]
  · intro x hx; rw [he _ (by omega), hph x hx]

theorem spx_nodesAt_mono {A B : ISt} {t : Fin NA} {l : List INode} (h : NodesAt A t l)
    (hfp : fpOf A ≤ fpOf B) (he : ∀ a < fpOf A, B.e a = A.e a)
    (ha : ∀ i < l.length, B.a t i = A.a t i) : NodesAt B t l := by
  intro i hi
  obtain ⟨h0, h1, h2⟩ := h i hi
  rw [ha i hi]
  exact ⟨h0, by omega, spx_nodeAt_mono h2 (fun a ha' => he a (by omega))⟩

theorem spx_incAt_mono {A B : ISt} {c : ℕ × List ℕ} (h : IncAt A c)
    (hv : B.v gBV = A.v gBV ∧ B.v gBP = A.v gBP ∧ B.v gBL = A.v gBL)
    (hfp : fpOf A ≤ fpOf B) (he : ∀ a < fpOf A, B.e a = A.e a) : IncAt B c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [hv.1, h1], by rw [hv.2.2, h2], by rw [hv.2.1]; exact h3, by rw [hv.2.1]; omega,
    fun j hj => ?_⟩
  rw [hv.2.1, he _ (by omega), h5 j hj]

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def KB (W K : ℕ) : Prop := (200 : ℤ) * ((K : ℤ) + 1) ≤ 2 ^ (W - 1)

theorem kb_inr {K : ℕ} (hK : KB W K) {z : ℤ} (h1 : -(K : ℤ) ≤ z) (h2 : z ≤ K) : ChenCapacityTerminals.Exact.SPI.InR W z := by
  unfold KB at hK; constructor <;> omega

theorem kb_lt {K : ℕ} (hK : KB W K) {z : ℤ} (h2 : z ≤ K) : z < 2 ^ (W - 1) := by
  unfold KB at hK; omega

theorem kb_win {K : ℕ} (hK : KB W K) {n : ℕ} (h : n ≤ K) : Win W n := by
  unfold KB at hK; unfold Win
  have : ((100 + 32 * n + 32 : ℕ) : ℤ) ≤ ((2 ^ (W - 1) : ℕ) : ℤ) := by push_cast; omega
  exact_mod_cast this

theorem kb_mono {K K' : ℕ} (hK : KB W K) (h : K' ≤ K) : KB W K' := by
  unfold KB at *; have : (K' : ℤ) ≤ K := by exact_mod_cast h
  omega

def cmV (rt s off x : ℕ) : ℕ := if x = rt then 0 else if x = s then 1 else off + x

theorem spx_cmS (K : ℕ) (hK : KB W K) (B : ISt) (rt s off xv : ℕ) (h0 : B.v 0 = 1)
    (h12 : B.v 12 = rt) (h13 : B.v 13 = s) (h19 : B.v 19 = off) (hxv : B.v 22 = xv)
    (hr : rt ≤ K) (hs : s ≤ K) (hb : off + xv ≤ K) :
    XN W O (cmS 23 22) B 60 (fun B' => B'.v 23 = cmV rt s off xv ∧
      (∀ z, z ≠ 23 → z ≠ 24 → z ≠ 25 → B'.v z = B.v z) ∧ B'.a = B.a ∧ B'.e = B.e) := by
  refine (swp_ok (W := W) (O := O) _ _ _ ?_).mono (by simp [cmS, cmN, seqs, scost, cC_0]) (fun _ h => h)
  simp (config := {decide := true}) only [cmS, cmN, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ↓reduceIte, h0, h12, h13, h19, hxv]
  unfold KB at hK
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | omega
    | (unfold cmV; split_ifs <;> push_cast <;> omega)
    | (simp_all [ISt.setv_v])

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def HdrOK (B : ISt) (p κ : ℕ) (nd : INode) : Prop :=
  B.v 8 = (p : ℤ) ∧ B.v 9 = (κ : ℤ) ∧ B.v 10 = (nd.k : ℤ) ∧ B.v 11 = (nd.arcs.length : ℤ) ∧
  B.v 12 = (nd.rt : ℤ) ∧ B.v 13 = (snkOf nd κ : ℤ) ∧
  B.v 14 = ((p + 5 + 3 * nd.arcs.length : ℕ) : ℤ) ∧ B.v 15 = (nd.J.length : ℤ) ∧
  B.v 16 = ((p + 5 + 3 * nd.arcs.length + hsOf κ nd.J.length : ℕ) : ℤ) ∧
  B.v 17 = (hnOf κ nd.J.length : ℤ) ∧ B.v 18 = (nIOf nd κ : ℤ)

theorem spx_hdrA (K : ℕ) (hK : KB W K) (B : ISt) (i p κ : ℕ) (nd : INode) (h0 : B.v 0 = 1)
    (h2 : B.v 2 = i) (hp : B.a 26 i = p) (hκ : B.a 27 i = κ) (hN : NodeAtI B p nd)
    (hsz : p + nodeSz nd ≤ K) (hi : i ≤ K) :
    swp W hdrA (fun B1 => B1.v 8 = p ∧ B1.v 9 = κ ∧ B1.v 10 = nd.k ∧
      B1.v 11 = nd.arcs.length ∧ B1.v 12 = nd.rt ∧
      B1.v 14 = ((p + 5 + 3 * nd.arcs.length : ℕ) : ℤ) ∧ B1.v 15 = nd.J.length ∧
      B1.v 30 = 0 ∧ B1.v 31 = 0 ∧ (∀ z, z ∉ wv hdrA → B1.v z = B.v z) ∧
      B1.a = B.a ∧ B1.e = B.e) B := by
  have hk := hN.hk; have hm := hN.hm; have hrt := hN.hrt; have hnj := hN.hnj
  have e1 : B.e ((p : ℤ) + 1).toNat = nd.arcs.length := by
    rw [show ((p : ℤ) + 1).toNat = p + 1 by omega]; exact hm
  have e2 : B.e ((p : ℤ) + 1 + 1).toNat = nd.rt := by
    rw [show ((p : ℤ) + 1 + 1).toNat = p + 2 by omega]; exact hrt
  have e3 : B.e ((p : ℤ) + ((nd.arcs.length : ℤ) + nd.arcs.length + nd.arcs.length) + 5 - 1).toNat =
      nd.J.length := by
    rw [show ((p : ℤ) + ((nd.arcs.length : ℤ) + nd.arcs.length + nd.arcs.length) + 5 - 1).toNat =
      p + 4 + 3 * nd.arcs.length by omega]; exact hnj
  unfold nodeSz at hsz
  simp (config := {decide := true}) only [hdrA, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ↓reduceIte, h0, h2, hp, hκ, Int.toNat_natCast, e1, e2, e3, hk]
  have hwi := kb_win hK hi
  unfold KB at hK
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | skip
  rename_i z hz
  simp only [wv, hdrA, seqs, List.mem_cons, List.mem_append, List.not_mem_nil, not_or,
         List.nil_append, List.append_nil] at hz
  simp [hz]

theorem spx_halfB (B : ISt) (k : ℕ) (h0 : B.v 0 = 1) (h30 : B.v 30 = ((k / 2 : ℕ) : ℤ))
    (h31 : B.v 31 = ((k % 2 : ℕ) : ℤ)) (hW : (4 : ℤ) ≤ 2 ^ (W - 1)) :
    XN W O halfB B 40 (fun B' => B'.v 30 = (((k + 1) / 2 : ℕ) : ℤ) ∧
      B'.v 31 = (((k + 1) % 2 : ℕ) : ℤ)) := by
  refine (swp_ok (W := W) (O := O) _ _ _ ?_).mono (by simp [halfB, seqs, scost, cC_0]) (fun _ h => h)
  simp (config := {decide := true}) only [halfB, seqs, swp, ISt.setv_v, ↓reduceIte, h0, h30, h31]
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  have : k % 2 = 0 ∨ k % 2 = 1 := by omega
  refine ⟨⟨by omega, by omega⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> push_cast <;> omega

def hdrCost (nJ : ℕ) : ℕ := 400 + nJ * 47

theorem spx_hdr (K : ℕ) (hK : KB W K) (B : ISt) (i p κ : ℕ) (nd : INode) (h0 : B.v 0 = 1)
    (h2 : B.v 2 = i) (hp : B.a 26 i = p) (hκ : B.a 27 i = κ) (hN : NodeAtI B p nd)
    (hsz : p + nodeSz nd ≤ K) (hi : i ≤ K) (hκ2 : κ ≤ 2) (hJk : nd.J.length ≤ nd.k)
    (hleaf : κ = 0 → nd.J.length = 1) :
    XN W O hdr B (hdrCost nd.J.length) (fun B' => HdrOK B' p κ nd ∧
      (∀ z, z ∉ wv hdr → B'.v z = B.v z) ∧ B'.a = B.a ∧ B'.e = B.e) := by
  have hKW : (4 : ℤ) ≤ 2 ^ (W - 1) := by unfold KB at hK; omega
  have hsz' := hsz
  unfold nodeSz at hsz'
  have A1 := swp_ok (O := O) _ _ _ (spx_hdrA K hK B i p κ nd h0 h2 hp hκ hN hsz hi)
  obtain ⟨t1, B1, E1, ht1, q8, q9, q10, q11, q12, q14, q15, q30, q31, qf, qa, qe⟩ := A1
  have hwA : ∀ z, z ∉ wv hdr → z ∉ wv hdrA := by
    intro z hz h; apply hz; simp only [hdr, seqs, wv, List.mem_append]; exact Or.inl h

  have L := sfor_frame (W := W) (O := O) 20 21 15 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) halfB (by decide) (by decide) (by decide) (by decide) nd.J.length 40
    (fun j C => C.v 30 = ((j / 2 : ℕ) : ℤ) ∧ C.v 31 = ((j % 2 : ℕ) : ℤ)) B1 q15
    (by rw [qf 0 (by decide), h0]) (kb_lt hK (by push_cast; omega))
    (fun j C w h => ⟨by simpa using h, by simpa using h⟩) (by simp [q30, q31])
    (fun j hj C hC hCi hCf hCa => spx_halfB C j (by rw [hCf 0 (by decide), qf 0 (by decide), h0])
      hC.1 hC.2 hKW)
  obtain ⟨t2, B2, E2, ht2, ⟨r30, r31⟩, rf, ra, re⟩ := L
  have g : ∀ z : Fin NV, z ≠ 20 → z ≠ 21 → z ≠ 27 → z ≠ 30 → z ≠ 31 → B2.v z = B1.v z := by
    intro z a b c d e; apply rf
    simp (config := {decide := true}) [sfor, halfB, seqs, wv, a, b, c, d, e]

  have A3 : swp W hdrB (fun B' => HdrOK B' p κ nd ∧ (∀ z, z ∉ wv hdr → B'.v z = B.v z) ∧
      B'.a = B.a ∧ B'.e = B.e) B2 := by
    have s0 : B2.v 0 = 1 := by rw [g 0 (by decide) (by decide) (by decide) (by decide) (by decide), qf 0 (by decide), h0]
    have s8 := g 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s9 := g 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s10 := g 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s11 := g 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s12 := g 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s14 := g 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    have s15 := g 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [q8] at s8; rw [q9] at s9; rw [q10] at s10; rw [q11] at s11; rw [q12] at s12
    rw [q14] at s14; rw [q15] at s15
    have hB2e : B2.e = B.e := by rw [re (by decide), qe]
    have gf : ∀ z, z ∉ wv hdr → B2.v z = B.v z := by
      intro z hz
      have h1 := hwA z hz
      have h2 : z ∉ wv (sfor 20 21 15 0 halfB) := by
        intro h; apply hz; simp only [hdr, seqs, wv, List.mem_append]; exact Or.inr (Or.inl h)
      rw [rf z h2, qf z h1]
    have hJ0 : κ = 0 → B2.e (p + 5 + 3 * nd.arcs.length) = (snkOf nd κ : ℤ) := by
      intro hl
      have := hN.hJ 0 (by rw [hleaf hl]; omega)
      rw [hB2e, show p + 5 + 3 * nd.arcs.length = p + 5 + 3 * nd.arcs.length + 0 by omega, this]
      simp only [snkOf, hl, if_true]
      cases hJ : nd.J with
      | nil => simp
      | cons a l => simp
    have hhalf := r30
    have hB2a : B2.a = B.a := funext (fun t => by rw [ra t (by simp [wa, halfB, seqs]), qa])
    simp (config := {decide := true}) only [HdrOK, hdrB, leafH, encH, seqs, swp, ISt.setv_v, ISt.setv_a,
      ISt.setv_e, ↓reduceIte, s0, s8, s9, s10, s11, s12, s14, s15, r30, Int.toNat_natCast]
    unfold KB at hK
    simp only [ChenCapacityTerminals.Exact.SPI.InR]
    generalize (2 : ℤ) ^ (W - 1) = P at *
    repeat' (first | apply And.intro | intro)
    all_goals first
      | trivial
      | omega
      | (rw [hJ0 (by omega)])
      | (rw [hB2e])
      | exact hB2a
      | (simp only [snkOf, hsOf, hnOf, nIOf]; split_ifs <;> push_cast <;> omega)
      | skip
    all_goals
      rename_i z hz
      have := gf z hz
      simp (config := {decide := true}) only [wv, hdr, hdrA, hdrB, leafH, encH, sfor, halfB, seqs,
        List.mem_cons, List.mem_append, List.not_mem_nil, not_or, List.nil_append,
        List.append_nil] at hz
      simp [hz, this]
  have E3 := swp_ok (O := O) _ _ _ A3
  obtain ⟨t3, B3, E3, ht3, hP⟩ := E3
  refine ⟨t1 + (t2 + (t3 + 0)), B3, ?_, ?_, hP⟩
  · have := EX.seq _ _ _ _ _ _ _ _ _ E1 (EX.seq _ _ _ _ _ _ _ _ _ E2
      (EX.seq _ _ _ _ _ _ _ _ _ E3 (EX.skip (W := W) (O := O) B3)))
    simpa [hdr, seqs] using this
  · have c1 : scost hdrA ≤ 150 := by decide
    have c3 : scost hdrB ≤ 150 := by decide
    unfold hdrCost; omega

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

@[simp] theorem spx_tn1 (n : ℕ) : ((n : ℤ) + 1).toNat = n + 1 := by omega
@[simp] theorem spx_tn2 (n : ℕ) : ((n : ℤ) + 1 + 1).toNat = n + 2 := by omega
@[simp] theorem spx_tn3 (n : ℕ) : ((n : ℤ) + 1 + 1 + 1).toNat = n + 3 := by omega

def ArcsAt (e : ℕ → ℤ) (b : ℕ) (l : List IntegerArc) : Prop :=
  ∀ j < l.length, e (b + 3 * j) = (l.getD j default).tail ∧
    e (b + 3 * j + 1) = (l.getD j default).head ∧ e (b + 3 * j + 2) = (l.getD j default).capacity

theorem spx_arcsAt_snoc {e e' : ℕ → ℤ} {b : ℕ} {l : List IntegerArc} (a : IntegerArc)
    (h : ArcsAt e b l) (he : ∀ x < b + 3 * l.length, e' x = e x)
    (h1 : e' (b + 3 * l.length) = a.tail) (h2 : e' (b + 3 * l.length + 1) = a.head)
    (h3 : e' (b + 3 * l.length + 2) = a.capacity) : ArcsAt e' b (l ++ [a]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rw [spx_getD_append_single]
  by_cases hjl : j < l.length
  · rw [if_pos hjl, he _ (by omega), he _ (by omega), he _ (by omega)]; exact h j hjl
  · have : j = l.length := by omega
    subst this; simp [h1, h2, h3]

theorem spx_arcsAt_append {e : ℕ → ℤ} {b : ℕ} {l1 l2 : List IntegerArc}
    (h1 : ArcsAt e b l1) (h2 : ArcsAt e (b + 3 * l1.length) l2) : ArcsAt e b (l1 ++ l2) := by
  intro j hj
  simp only [List.length_append] at hj
  simp only [List.getD_eq_getElem?_getD]
  by_cases hjl : j < l1.length
  · rw [List.getElem?_append_left hjl]
    have := h1 j hjl; simp only [List.getD_eq_getElem?_getD] at this; exact this
  · rw [List.getElem?_append_right (by omega)]
    have := h2 (j - l1.length) (by omega); simp only [List.getD_eq_getElem?_getD] at this
    rw [show b + 3 * j = b + 3 * l1.length + 3 * (j - l1.length) by omega]; exact this

theorem spx_arcsAt_congr {e e' : ℕ → ℤ} {b : ℕ} {l : List IntegerArc} (h : ArcsAt e b l)
    (he : ∀ x, b ≤ x → x < b + 3 * l.length → e' x = e x) : ArcsAt e' b l := by
  intro j hj
  rw [he _ (by omega) (by omega), he _ (by omega) (by omega), he _ (by omega) (by omega)]
  exact h j hj

theorem spx_cmB (K : ℕ) (hK : KB W K) (C : ISt) (x rt s off : ℕ) (h0 : C.v 0 = 1)
    (h12 : C.v 12 = rt) (h13 : C.v 13 = s) (h19 : C.v 19 = off) (h20 : C.v 20 = x)
    (hr : rt ≤ K) (hs : s ≤ K) (hb : off + x ≤ K) (hx : x ≤ K)
    (hI : ∀ y < x, C.a 29 y = cmV rt s off y) :
    XN W O cmB C 92 (fun C' => ∀ y < x + 1, C'.a 29 y = cmV rt s off y) := by
  have hwx := kb_win hK hx
  have S1 := spx_cmS (O := O) K hK (C.setv 22 (C.v 20)) rt s off x (by simp [h0]) (by simp [h12])
    (by simp [h13]) (by simp [h19]) (by simp [h20]) hr hs hb
  have R : ∀ C2 : ISt, (C2.v 23 = ↑(cmV rt s off x) ∧
      (∀ (z : Fin NV), z ≠ 23 → z ≠ 24 → z ≠ 25 → C2.v z = (C.setv 22 (C.v 20)).v z) ∧
        C2.a = (C.setv 22 (C.v 20)).a ∧ C2.e = (C.setv 22 (C.v 20)).e) →
      XN W O (seqs [.aset 29 20 23]) C2 (scost (seqs [.aset 29 20 23]))
        (fun C' => ∀ y < x + 1, C'.a 29 y = cmV rt s off y) := by
    intro C2 hC2
    apply swp_ok
    obtain ⟨q1, q2, q3, q4⟩ := hC2
    have e20 : C2.v 20 = x := by rw [q2 20 (by decide) (by decide) (by decide)]; simp [h20]
    simp only [seqs, swp, e20, q1, Int.toNat_natCast, ISt.seta_a]
    refine ⟨⟨by omega, hwx⟩, fun y hy => ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [if_neg (by tauto), q3]; simp only [ISt.setv_a]; exact hI y (by omega)
  have T := XN.seq (swp_ok (O := O) (W := W) (.mov 22 20) (fun C1 => C1 = C.setv 22 (C.v 20)) C rfl)
    (fun C1 h => by subst h; exact XN.seq S1 R)
  exact T.mono (by decide) (fun _ h => h)

theorem spx_cmFill (K : ℕ) (hK : KB W K) (A : ISt) (rt s off nI : ℕ) (h0 : A.v 0 = 1)
    (h12 : A.v 12 = rt) (h13 : A.v 13 = s) (h19 : A.v 19 = off) (h18 : A.v 18 = nI)
    (hr : rt ≤ K) (hs : s ≤ K) (hb : off + nI ≤ K) :
    XN W O cmFill A (nI * 99 + 20) (fun B => (∀ y < nI, B.a 29 y = cmV rt s off y) ∧
      (∀ z, z ∉ wv cmFill → B.v z = A.v z) ∧ (∀ t, t ≠ 29 → B.a t = A.a t) ∧ B.e = A.e) := by
  have L := sfor_frame (W := W) (O := O) 20 21 18 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) cmB (by decide) (by decide) (by decide) (by decide) nI 92
    (fun x C => ∀ y < x, C.a 29 y = cmV rt s off y) A h18 h0 (kb_lt hK (by push_cast; omega))
    (fun x C w h => ⟨by simpa using h, by simpa using h⟩) (fun y hy => absurd hy (by omega))
    (fun x hx C hC hCi hCf hCa => spx_cmB K hK C x rt s off
      (by rw [hCf 0 (by decide), h0]) (by rw [hCf 12 (by decide), h12])
      (by rw [hCf 13 (by decide), h13]) (by rw [hCf 19 (by decide), h19]) hCi hr hs (by omega)
      (by omega) hC)
  refine L.mono le_rfl ?_
  rintro B ⟨p1, p2, p3, p4⟩
  refine ⟨p1, p2, fun t ht => p3 t (by simp [wa, cmB, cmS, cmN, seqs, ht]), p4 (by decide)⟩

theorem spx_arcB (K : ℕ) (hK : KB W K) (C : ISt) (w ap : ℕ) (a : IntegerArc) (cT cH : ℕ)
    (h0 : C.v 0 = 1) (h5 : C.v 5 = w) (h26 : C.v 26 = ap) (et : C.e ap = a.tail)
    (eh : C.e (ap + 1) = a.head) (ec : C.e (ap + 2) = a.capacity) (mt : C.a 29 a.tail = cT)
    (mh : C.a 29 a.head = cH) (hap : ap + 3 ≤ w) (hw : w + 3 ≤ K) (ht : a.tail ≤ K)
    (hh : a.head ≤ K) :
    XN W O arcB C 200 (fun C' => C'.v 5 = ((w + 3 : ℕ) : ℤ) ∧ C'.v 26 = ((ap + 3 : ℕ) : ℤ) ∧
      C'.e w = cT ∧ C'.e (w + 1) = cH ∧ C'.e (w + 2) = a.capacity ∧
      ∀ b, (b < w ∨ w + 3 ≤ b) → C'.e b = C.e b) := by
  have wt := kb_win hK ht
  have wh := kb_win hK hh
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide)
    (fun _ h => h)
  simp (config := {decide := true}) only [arcB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h5, h26, Int.toNat_natCast, spx_tn1,
    spx_tn2, spx_tn3, show ap + 1 ≠ w by omega, show ap + 2 ≠ w by omega, show ap + 2 ≠ w + 1 by omega,
    et, eh, ec, mt, mh, if_false]
  unfold KB at hK
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (push_cast; ring)

end ChenCapacityTerminals.Exact.SPI.SPX


end


