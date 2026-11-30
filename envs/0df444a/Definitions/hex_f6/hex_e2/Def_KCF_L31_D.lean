-- Prove2me | Definitions.hex_f6.hex_e2.Def_KCF_L31_D
-- name    : KCF_L31_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:50.191838+00:00
-- url     : https://prove2.me/theorems/f6e2d305-7a7f-4654-9be4-78eb88529c2d
-- title:
--   One trial of the decision oracle
-- statement:
--   The context of the search of Lemma 3.1 and one trial: allocate a fresh region, write the restricted instance $I[v\mapsto\{c\}]$, run the decision algorithm, and count a yes-answer.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_57.hex_35.Def_KCF_L31_C

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

noncomputable def Ψ (R L : ℕ) (ρ δ : ℝ) (G b : Prop) (t Y TD : ℕ) : ℝ :=
  (if G then 1 - (4 : ℝ) ^ (if b then t - Y else Y) * ((1 / 2 : ℝ) ^ R * ρ ^ (R - t)) else 0) +
    δ * TD - δ * L

theorem ex_ind (N : ℕ) (a s : ℝ) (E : (ℕ → Bool) → Prop) [DecidablePred E] :
    ex N (fun d => a + s * (if E d then 1 else 0)) = a + s * pr N E := by
  rw [ex_add N (fun _ => a) (fun d => s * (if E d then 1 else 0)), ex_const, ex_smul]
  congr 2; unfold pr; apply ex_congr; intro c; split_ifs <;> simp_all

theorem pr_le_one (N : ℕ) (E : (ℕ → Bool) → Prop) : pr N E ≤ 1 := by
  unfold pr
  calc ex N (fun c => if E c then (1 : ℝ) else 0) ≤ ex N (fun _ => 1) :=
        ex_mono fun c => by split_ifs <;> norm_num
    _ = 1 := ex_const N 1

theorem pr_not (N : ℕ) (E : (ℕ → Bool) → Prop) : pr N (fun d => ¬ E d) = 1 - pr N E := by
  have h := ex_ind N 1 (-1) E
  unfold pr
  rw [show (1 : ℝ) - ex N (fun c => if E c then 1 else 0) = 1 + -1 * pr N E by unfold pr; ring, ← h]
  apply ex_congr; intro c; split_ifs <;> simp_all

theorem pr_disj (N : ℕ) (E F : (ℕ → Bool) → Prop) (h : ∀ d, E d → ¬ F d) :
    pr N E + pr N F ≤ 1 := by
  unfold pr
  rw [← ex_add]
  calc ex N (fun c => (if E c then (1 : ℝ) else 0) + if F c then 1 else 0) ≤ ex N (fun _ => 1) :=
        ex_mono fun c => by
          by_cases h1 : E (extendCoins c)
          · simp [h1, h _ h1]
          · split_ifs <;> norm_num
    _ = 1 := ex_const N 1

theorem trial_ex (B R L : ℕ) (e δ : ℝ) (he : 0 ≤ e) (out : (ℕ → Bool) → List ℤ) (b : Prop)
    (hb : b → 1 - e ≤ pr B (fun d => out d = [1]))
    (hnb : ¬ b → 1 - e ≤ pr B (fun d => out d = [0]))
    (G : Prop) (t Y TD : ℕ) (hY : Y ≤ t) (ht : t < R) :
    Ψ R L (1 + 3 * e) δ G b t Y TD ≤
      ex B (fun d => Ψ R L (1 + 3 * e) δ G b (t + 1) (Y + if out d = [1] then 1 else 0) TD) := by
  set ρ := 1 + 3 * e with hρ
  set B0 := (if b then t - Y else Y) with hB0
  set κ := (1 / 2 : ℝ) ^ R * ρ ^ (R - (t + 1)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hρt : ρ ^ (R - t) = ρ * ρ ^ (R - (t + 1)) := by
    rw [← pow_succ']; congr 1; omega

  let Wr : (ℕ → Bool) → Prop := fun d => if b then out d ≠ [1] else out d = [1]
  have hpw : pr B Wr ≤ e := by
    by_cases hb' : b
    · have h1 := hb hb'
      have : pr B Wr = pr B (fun d => ¬ out d = [1]) := by
        unfold pr; apply ex_congr; intro c; simp only [Wr, if_pos hb']; split_ifs <;> simp_all
      rw [this, pr_not]; linarith
    · have h1 := hnb hb'
      have : pr B Wr = pr B (fun d => out d = [1]) := by
        unfold pr; apply ex_congr; intro c; simp only [Wr, if_neg hb']; split_ifs <;> simp_all
      rw [this]
      have := pr_disj B (fun d => out d = [1]) (fun d => out d = [0]) (fun d h1 h2 => by
        rw [h1] at h2; simp at h2)
      linarith
  have hB1 : ∀ d, (if b then t + 1 - (Y + if out d = [1] then 1 else 0)
      else Y + if out d = [1] then 1 else 0) = B0 + if Wr d then 1 else 0 := by
    intro d
    by_cases hb' : b <;> by_cases ho : out d = [1] <;> simp [hB0, Wr, hb', ho] <;> omega
  unfold Ψ
  by_cases hG : G
  · simp only [if_pos hG]
    have key : ∀ d, (1 - (4 : ℝ) ^ (if b then t + 1 - (Y + if out d = [1] then 1 else 0)
        else Y + if out d = [1] then 1 else 0) * ((1 / 2 : ℝ) ^ R * ρ ^ (R - (t + 1))) +
        δ * TD - δ * L) = (1 + δ * TD - δ * L - 4 ^ B0 * κ) + (-(3 * 4 ^ B0 * κ)) *
          (if Wr d then 1 else 0) := by
      intro d
      rw [hB1 d, pow_add]
      split_ifs <;> simp [hκ] <;> ring
    rw [show (fun d => 1 - (4 : ℝ) ^ (if b then t + 1 - (Y + if out d = [1] then 1 else 0)
        else Y + if out d = [1] then 1 else 0) * ((1 / 2 : ℝ) ^ R * ρ ^ (R - (t + 1))) +
        δ * TD - δ * L) = fun d => (1 + δ * TD - δ * L - 4 ^ B0 * κ) + (-(3 * 4 ^ B0 * κ)) *
          (if Wr d then 1 else 0) from funext key, ex_ind]
    rw [hρt]
    have h4 : 0 ≤ (4 : ℝ) ^ B0 * κ := by positivity
    nlinarith
  · simp only [if_neg hG]
    rw [ex_const]

theorem colN_mem (I : ListInstance) (v k : ℕ) (hk : k < szN I v) : colN I v k ∈ LN I v := by
  unfold colN
  have hl : k < ((LN I v).sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hk
  rw [List.getD_eq_getElem _ _ hl]
  exact (Finset.mem_sort _).mp (List.getElem_mem hl)

theorem colN_surj (I : ListInstance) (v c : ℕ) (hc : c ∈ LN I v) : ∃ k, k < szN I v ∧ colN I v k = c := by
  have hm : c ∈ (LN I v).sort (· ≤ ·) := (Finset.mem_sort _).mpr hc
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hm
  refine ⟨k, by rw [Finset.length_sort] at hk; exact hk, ?_⟩
  unfold colN; rw [List.getD_eq_getElem _ _ hk, e]

theorem SHT.of_forall' {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl

theorem PSHT.of_forall {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  rintro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩

structure Ctx where
  I : ListInstance
  P : Program
  q : Polynomial ℕ
  E : ℕ
  R : ℕ
  W : ℕ

namespace Ctx
variable (cx : Ctx)
noncomputable def x : List ℤ := encList cx.I
noncomputable def L : ℕ := cx.x.length
noncomputable def inB : ℕ := inBase cx.L
noncomputable def OB : ℕ := cx.inB + cx.L
noncomputable def ST : ℕ := 2 ^ cx.E + cx.L + CPof cx.P + 1
noncomputable def NB0 : ℕ := cx.OB + cx.L + 2
end Ctx

def TRPRE : St :=
  .seq (.asg 53 (.v 43)) (.seq (.asg 43 (.add (.v 43) (.v 42))) (.seq (.asg 60 (.v 44))
    (.seq (.asg 61 (.v 53)) (.seq (.asg 62 (.v 45)) (.seq (.asg 63 (.v 50))
      (.seq REPL (.asg 20 (.v 53))))))))

def TRPOST : St := St.ifEq (.rd (.v 53)) (.c 1)
  (St.ifEq (.rd (.add (.v 53) (.c 1))) (.c 1) (.asg 52 (.add (.v 52) (.c 1))) .skip) .skip

def TRIAL (P : Program) : PS := .seq (.st TRPRE) (.seq (.call P) (.st TRPOST))

def TX (a : ℕ) : Prop := a = 20 ∨ a = 43 ∨ a = 51 ∨ a = 52 ∨ a = 53 ∨ (60 ≤ a ∧ a ≤ 68)

structure TSnap (cx : Ctx) (σT : ℕ → ℤ) (v k : ℕ) (f : ℕ → ℕ) (NBT CUR : ℕ) : Prop where
  hv : v < cx.I.n
  hk : k < szN cx.I v
  h40 : σT 40 = cx.I.n
  h42 : σT 42 = cx.ST
  h44 : σT 44 = CUR
  h45 : σT 45 = v
  h50 : σT 50 = colN cx.I v k
  hcur : 100 ≤ CUR
  hJ : ∀ j, j < (encList (fixI cx.I v f)).length → σT (CUR + j) = (encList (fixI cx.I v f)).getD j 0
  hcurNB : CUR + (encList (fixI cx.I v f)).length ≤ NBT
  hlen : (encList (fixI cx.I v f)).length ≤ cx.L
  hNB0 : 100 ≤ NBT
  hroom : 4 * (2 ^ cx.E + NBT + (cx.R + 1) * cx.ST + CPof cx.P) + 4 * cx.L + 200 < 2 ^ cx.W

def TL (cx : Ctx) (σT : ℕ → ℤ) (NBT t : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, 16 ≤ a → a < NBT → ¬ TX a → σ a = σT a) ∧ σ 43 = (NBT + t * cx.ST : ℕ) ∧
    (∀ a, NBT + t * cx.ST ≤ a → σ a = 0) ∧ ∃ Y : ℕ, Y ≤ t ∧ σ 52 = Y

theorem LN_fixI (I : ListInstance) (v : ℕ) (f : ℕ → ℕ) (u : ℕ) :
    LN (fixI I v f) u = if u < v ∧ u < I.n then {f u} else LN I u := by
  unfold LN fixI
  by_cases hu : u < I.n
  · simp only [hu, dif_pos]
    by_cases h : u < v <;> simp [h, hu]
  · simp only [hu, dif_neg, not_false_eq_true]; simp [hu]

theorem fixI_n (I : ListInstance) (v : ℕ) (f : ℕ → ℕ) : (fixI I v f).n = I.n := rfl

def TB (cx : Ctx) (σT : ℕ → ℤ) (NBT t : ℕ) (y : List ℤ) (Y : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, 16 ≤ a → a < NBT → ¬ TX a → σ a = σT a) ∧ σ 43 = (NBT + (t + 1) * cx.ST : ℕ) ∧
    σ 53 = (NBT + t * cx.ST : ℕ) ∧ BuildPost y (NBT + t * cx.ST) σ ∧ σ 52 = Y ∧
    σ 51 = t

theorem trpre_ht (cx : Ctx) (σT : ℕ → ℤ) (v k : ℕ) (f : ℕ → ℕ) (NBT CUR : ℕ)
    (hS : TSnap cx σT v k f NBT CUR) (t : ℕ) (ht : t < cx.R) (Y : ℕ) :
    SHT cx.W TRPRE (fun σ => (TL cx σT NBT t σ ∧ σ 51 = t) ∧ σ 52 = Y)
      (TB cx σT NBT t (encList (rInst (fixI cx.I v f) v (colN cx.I v k))) Y)
      (2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n (encList (fixI cx.I v f)).length + 2)) := by
  have hroom := hS.hroom
  have hNB := hS.hNB0
  have hcur := hS.hcur
  have hcNB := hS.hcurNB
  have hlen := hS.hlen
  have hJ := hS.hJ
  have hst : (t + 1) * cx.ST ≤ (cx.R + 1) * cx.ST := Nat.mul_le_mul_right _ (by omega)
  have hE1 : 1 ≤ 2 ^ cx.E := Nat.one_le_two_pow
  set J := fixI cx.I v f with hJdef
  set col := colN cx.I v k with hcol
  set base := NBT + t * cx.ST with hbase
  have hb1 : base + cx.ST ≤ NBT + (cx.R + 1) * cx.ST := by rw [hbase]; nlinarith
  have hW1 : NBT + (cx.R + 1) * cx.ST + 2 * cx.L + 100 < 2 ^ cx.W := by omega

  let Q1 : (ℕ → ℤ) → Prop := fun σ1 => RPre J v col CUR base cx.W σ1 ∧
    (∀ a, 16 ≤ a → a < NBT → ¬ TX a → σ1 a = σT a) ∧ σ1 43 = (NBT + (t + 1) * cx.ST : ℕ) ∧
    σ1 53 = (base : ℕ) ∧ σ1 52 = Y ∧ σ1 51 = t
  have hA6 : ∀ σ, (TL cx σT NBT t σ ∧ σ 51 = t) ∧ σ 52 = Y →
      wp cx.W (.seq (.asg 53 (.v 43)) (.seq (.asg 43 (.add (.v 43) (.v 42))) (.seq (.asg 60 (.v 44))
        (.seq (.asg 61 (.v 53)) (.seq (.asg 62 (.v 45)) (.asg 63 (.v 50))))))) Q1 σ := by
    rintro σ ⟨⟨⟨hfr, h43, hz, Y', hY', h52'⟩, h51⟩, h52⟩
    have e : ∀ a, 16 ≤ a → a < NBT → ¬ TX a → σ a = σT a := hfr
    have e40 : σ 40 = cx.I.n := (e 40 (by norm_num) (by omega) (by simp [TX])).trans hS.h40
    have e42 : σ 42 = cx.ST := (e 42 (by norm_num) (by omega) (by simp [TX])).trans hS.h42
    have e44 : σ 44 = CUR := (e 44 (by norm_num) (by omega) (by simp [TX])).trans hS.h44
    have e45 : σ 45 = v := (e 45 (by norm_num) (by omega) (by simp [TX])).trans hS.h45
    have e50 : σ 50 = col := (e 50 (by norm_num) (by omega) (by simp [TX])).trans hS.h50
    have q1 : ((((NBT + t * cx.ST : ℕ) : ℤ) + (cx.ST : ℤ))).natAbs < 2 ^ cx.W := by
      rw [show (((NBT + t * cx.ST : ℕ) : ℤ) + (cx.ST : ℤ)) = ((NBT + t * cx.ST + cx.ST : ℕ) : ℤ) by
        push_cast; ring, Int.natAbs_natCast]; omega
    simp only [wp, Ex.ok, Ex.eval, Function.update_apply, Nat.reduceEqDiff, reduceIte, h43, e42, e44,
      e45, e50]
    refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, q1⟩, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte, e40, h52, h51]
    · rfl
    · rfl
    · intro j hj
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), e _ (by omega) (by omega) (by simp [TX]; omega)]
      exact hJ j hj
    · intro a ha
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact hz a (by omega)
    · intro hv
      rw [hJdef, LN_fixI, if_neg (by omega)]
      exact colN_mem _ _ _ hS.hk
    · omega
    · intro a ha ha' hT
      simp only [TX, not_or] at hT
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact e a ha ha' (by simp only [TX, not_or]; exact hT)
    · push_cast; ring
    · rfl
  let Q2 : (ℕ → ℤ) → Prop := fun σ2 =>
    (∀ a, 16 ≤ a → a < NBT → ¬ TX a → σ2 a = σT a) ∧ σ2 43 = (NBT + (t + 1) * cx.ST : ℕ) ∧
      σ2 53 = (base : ℕ) ∧ σ2 52 = Y ∧ σ2 51 = t ∧
      σ2 base = (encList (rInst J v col)).length ∧
      ∀ j, σ2 (base + 1 + j) = if j < (encList (rInst J v col)).length then
        (encList (rInst J v col)).getD j 0 else 0
  have r1 : SHT cx.W REPL Q1 Q2 (CREPL J.n (encList J).length) := by
    apply SHT.of_forall'
    rintro σ1 ⟨hR, hfr, h43, h53, hY, h51⟩
    refine (repl_ht hR).mono (fun _ h => h) ?_ le_rfl
    rintro σ2 ⟨hF, h0, h1⟩
    have g : ∀ a, a < base → (a < 64 ∨ 68 < a) → σ2 a = σ1 a := hF
    refine ⟨fun a ha ha' hT => ?_, ?_, ?_, ?_, ?_, h0, h1⟩
    · simp only [TX, not_or] at hT
      rw [g a (by omega) (by omega)]; exact hfr a ha ha' (by simp only [TX, not_or]; exact hT)
    · rw [g 43 (by omega) (by omega)]; exact h43
    · rw [g 53 (by omega) (by omega)]; exact h53
    · rw [g 52 (by omega) (by omega)]; exact hY
    · rw [g 51 (by omega) (by omega)]; exact h51
  have r2 : SHT cx.W (.asg 20 (.v 53)) Q2
      (TB cx σT NBT t (encList (rInst J v col)) Y) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hfr, h43, h53, hY2, h51, h0, h1⟩
    simp only [Ex.ok, Ex.eval, h53]
    refine ⟨by norm_num, by norm_num, fun a ha ha' hT => ?_, ?_, ?_, ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩,
      ?_, ?_⟩
    · simp only [TX, not_or] at hT
      rw [Function.update_of_ne (by omega)]; exact hfr a ha ha' (by simp only [TX, not_or]; exact hT)
    · rw [Function.update_of_ne (by omega)]; exact h43
    · rw [Function.update_of_ne (by omega)]; exact h53
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact h0
    · rw [Function.update_of_ne (by omega), h1 j, if_pos hj]
    · rw [Function.update_of_ne (by omega), show base + j = base + 1 + (j - 1) by omega, h1, if_neg (by omega)]
    · rw [Function.update_of_ne (by omega)]; exact hY2
    · rw [Function.update_of_ne (by omega)]; exact h51
  have w := fun (s : St) (Q : (ℕ → ℤ) → Prop) (h : s.dok = true) => SHT.wp_sound (W := cx.W) s Q h
  refine (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w _ _ (by simp [St.dok, Ex.depth]))
    (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w _ _ (by simp [St.dok, Ex.depth]))
    (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w (.asg 63 (.v 50)) Q1
      (by simp [St.dok, Ex.depth])) (SHT.seq r1 r2))))))).mono hA6 (fun _ h => h) ?_
  simp only [St.cost, Ex.size, hJdef, fixI_n]; omega

def TA (cx : Ctx) (σT : ℕ → ℤ) (NBT t Y : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, 16 ≤ a → a < NBT → ¬ TX a → σ a = σT a) ∧ σ 43 = (NBT + (t + 1) * cx.ST : ℕ) ∧
    σ 53 = (NBT + t * cx.ST : ℕ) ∧ (∀ a, NBT + (t + 1) * cx.ST ≤ a → σ a = 0) ∧ σ 52 = Y ∧ σ 51 = t

theorem Inv16_of {g : (ℕ → ℤ) → ℝ} (S : ℕ → Prop) (hS : ∀ a, S a → 16 ≤ a)
    (h : ∀ σ σ', (∀ a, S a → σ a = σ' a) → g σ = g σ') : Inv16 g :=
  fun r r' hA => h r r' (fun a ha => hA a (hS a ha))

theorem trial_ht (cx : Ctx) (σT : ℕ → ℤ) (v k : ℕ) (f : ℕ → ℕ) (NBT CUR : ℕ)
    (hS : TSnap cx σT v k f NBT CUR) (t : ℕ) (ht : t < cx.R) (By Bi : ℕ) (hBy : By ≤ Bi)
    (e δ : ℝ) (he : 0 ≤ e) (G b : Prop) (TD : ℕ)
    (hR : AllRunsBounded cx.P cx.q (encList (rInst (fixI cx.I v f) v (colN cx.I v k))) By)
    (hyes : b → 1 - e ≤ coinFrac cx.P (encList (rInst (fixI cx.I v f) v (colN cx.I v k))) By (· = [1]))
    (hno : ¬ b → 1 - e ≤ coinFrac cx.P (encList (rInst (fixI cx.I v f) v (colN cx.I v k))) By (· = [0]))
    (hqE : cx.q.eval (bitSize (encList (rInst (fixI cx.I v f) v (colN cx.I v k)))) ≤ cx.E) :
    PSHT cx.W (TRIAL cx.P) (fun σ => TL cx σT NBT t σ ∧ σ 51 = t)
      (fun σ => TL cx σT NBT (t + 1) σ ∧ σ 51 = t)
      (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G b (t + 1) (σ 52).toNat TD)
      (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G b t (σ 52).toNat TD) Bi
      ((2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n (encList (fixI cx.I v f)).length + 2)) +
        ((3 + (3 * cx.P.length + 40) * (Bi + 1)) + TRPOST.cost)) := by
  set y := encList (rInst (fixI cx.I v f) v (colN cx.I v k)) with hy
  set base := NBT + t * cx.ST with hbase
  have hroom := hS.hroom
  have hE1 : 1 ≤ 2 ^ cx.E := Nat.one_le_two_pow
  have hyl : y.length ≤ cx.L := by
    rw [hy]
    refine le_trans (length_rInst_le _ _ _ ?_) hS.hlen
    intro hv
    rw [LN_fixI, if_neg (by omega)]; exact colN_mem _ _ _ hS.hk
  have hst : (t + 1) * cx.ST ≤ (cx.R + 1) * cx.ST := Nat.mul_le_mul_right _ (by omega)
  have hb1 : base + cx.ST ≤ NBT + (cx.R + 1) * cx.ST := by rw [hbase]; nlinarith
  have hNB := hS.hNB0
  have hψ : ∀ τ : ℕ, Inv16 (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G b τ (σ 52).toNat TD) := fun τ =>
    Inv16_of (· = 52) (fun a h => by omega) (fun σ σ' h => by rw [h 52 rfl])
  apply PSHT.of_forall
  rintro σ0 ⟨⟨hfr, h43, hz, Y, hY, h52⟩, h51⟩
  let out : (ℕ → Bool) → List ℤ := fun d => outputAfter cx.P noOracle d y By
  let F : List ℤ → ℝ := fun o => Ψ cx.R cx.L (1 + 3 * e) δ G b (t + 1) (Y + if o = [1] then 1 else 0) TD
  let fmid : (ℕ → ℤ) → ℝ := fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G b (t + 1)
    (Y + if σ base = 1 ∧ σ (base + 1) = 1 then 1 else 0) TD
  have hfmid : Inv16 fmid := Inv16_of (fun a => a = base ∨ a = base + 1) (fun a h => by omega)
    (fun σ σ' h => by simp only [fmid, h base (Or.inl rfl), h (base + 1) (Or.inr rfl)])

  have hexp : Ψ cx.R cx.L (1 + 3 * e) δ G b t Y TD ≤ ex By (fun d => F (out d)) := by
    refine trial_ex By cx.R cx.L e δ he out b (fun h => ?_) (fun h => ?_) G t Y TD hY ht
    · have := hyes h; rwa [coinFrac_eq_pr] at this
    · have := hno h; rwa [coinFrac_eq_pr] at this

  have s1 : PSHT cx.W (.st TRPRE) (· = σ0) (TB cx σT NBT t y Y)
      (fun _ => ex By (fun d => F (out d)))
      (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G b t (σ 52).toNat TD) 0
      (2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n (encList (fixI cx.I v f)).length + 2)) := by
    apply PSHT.st _ (Inv16.const _) (hψ t)
    rintro σ1 rfl
    refine ((trpre_ht cx σT v k f NBT CUR hS t ht Y).mono (fun σ e => by
      subst e; exact ⟨⟨⟨hfr, h43, hz, Y, hY, h52⟩, h51⟩, h52⟩) (fun σ h => ⟨h, ?_⟩) le_rfl)
    rw [h52, Int.toNat_natCast]; exact hexp

  have s2 : PSHT cx.W (.call cx.P) (TB cx σT NBT t y Y) (TA cx σT NBT t Y) fmid
      (fun _ => ex By (fun d => F (out d))) By (3 + (3 * cx.P.length + 40) * (By + 1)) := by
    apply PSHT.of_forall
    rintro σ1 ⟨hfr1, h431, h531, hBP, h521, h511⟩
    refine PSHT.call cx.P y By base cx.q σ1 _ fmid F hR hBP (by omega) ?_ ?_
    · have : 2 ^ cx.q.eval (bitSize y) ≤ 2 ^ cx.E := Nat.pow_le_pow_right (by norm_num) hqE
      have : cx.ST = 2 ^ cx.E + cx.L + CPof cx.P + 1 := rfl
      omega
    · intro σ' d hfr' hreg
      have hrz := run_reg_zero cx.P (extendCoins d) y By cx.q (hR d) (2 ^ cx.E + cx.L + CPof cx.P)
        (fun ins h => by have := insMax_le_CP cx.P ins h; omega)
        (by have : 2 ^ cx.q.eval (bitSize y) ≤ 2 ^ cx.E := Nat.pow_le_pow_right (by norm_num) hqE
            omega) (by omega) By
      refine ⟨⟨fun a ha ha' hT => ?_, ?_, ?_, fun a ha => ?_, ?_, ?_⟩, ?_⟩
      · rw [hfr' a ha (by omega)]; exact hfr1 a ha ha' hT
      · rw [hfr' 43 (by norm_num) (by omega)]; exact h431
      · rw [hfr' 53 (by norm_num) (by omega)]; exact h531
      · have : cx.ST = 2 ^ cx.E + cx.L + CPof cx.P + 1 := rfl
        have hts : (t + 1) * cx.ST = t * cx.ST + cx.ST := by ring
        rw [show a = base + (a - base) by omega, hreg]
        exact hrz _ (by omega)
      · rw [hfr' 52 (by norm_num) (by omega)]; exact h521
      · rw [hfr' 51 (by norm_num) (by omega)]; exact h511
      · apply le_of_eq
        simp only [F, fmid]
        congr 3
        simp only [outputAfter, outputOf]
        have h0 := hreg 0
        have h1 := hreg 1
        rw [Nat.add_zero] at h0
        rw [readBlock_single, ← h0, ← h1]

  have s3 : PSHT cx.W (.st TRPOST) (TA cx σT NBT t Y) (fun σ => TL cx σT NBT (t + 1) σ ∧ σ 51 = t)
      (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G b (t + 1) (σ 52).toNat TD) fmid 0 TRPOST.cost := by
    apply PSHT.st _ (hψ (t + 1)) hfmid
    rintro σ2 ⟨hfr2, h432, h532, hz2, h522, h512⟩
    apply SHT.of_wp (by simp [TRPOST, St.ifEq, St.dok, Ex.depth]) _ le_rfl
    rintro σ rfl
    have hR1 : cx.R + 1 ≤ (cx.R + 1) * cx.ST := Nat.le_mul_of_pos_right _ (by unfold Ctx.ST; omega)
    have q1 : ((Y : ℤ) + 1).natAbs < 2 ^ cx.W := by
      rw [show (Y : ℤ) + 1 = ((Y + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
    simp only [TRPOST, St.ifEq, wp, Ex.ok, Ex.eval, h532, h522]
    have tl : ∀ (σ' : ℕ → ℤ) (Y' : ℕ), Y' ≤ t + 1 → (∀ a, a ≠ 52 → σ' a = σ a) → σ' 52 = Y' →
        TL cx σT NBT (t + 1) σ' ∧ σ' 51 = t := by
      intro σ' Y' hY' hσ' h52'
      refine ⟨⟨fun a ha ha' hT => ?_, ?_, fun a ha => ?_, Y', hY', h52'⟩, ?_⟩
      · rw [hσ' a (by intro h; apply hT; simp [TX, h])]; exact hfr2 a ha ha' hT
      · rw [hσ' 43 (by norm_num)]; exact h432
      · have hts : (t + 1) * cx.ST = t * cx.ST + cx.ST := by ring
        rw [hσ' a (by omega)]; exact hz2 a (by omega)
      · rw [hσ' 51 (by norm_num)]; exact h512
    have hW0 : cx.W ≠ 0 := by rintro h; rw [h] at hroom; simp at hroom
    have hbz : (Nat.cast (NBT + t * cx.ST) : ℤ).toNat = base := Int.toNat_natCast _
    have hbz1 : ((Nat.cast (NBT + t * cx.ST) : ℤ) + 1).toNat = base + 1 := by omega
    have hb16 : (16 : ℤ) ≤ (Nat.cast (NBT + t * cx.ST) : ℤ) := by omega
    have hbW : ((Nat.cast (NBT + t * cx.ST) : ℤ) + 1).natAbs < 2 ^ cx.W := by omega
    have hb16' : (16 : ℤ) ≤ (Nat.cast (NBT + t * cx.ST) : ℤ) + 1 := by omega
    have hc1 : (1 : ℤ).natAbs < 2 ^ cx.W := by simp; omega
    simp only [hbz, hbz1]
    refine ⟨⟨by norm_num, hb16⟩, hc1, fun h1 => ⟨hc1, ⟨by norm_num, hb16⟩, fun h2 => ?_, fun h2 => ?_⟩,
      fun h1 => ?_⟩
    · refine ⟨⟨⟨by norm_num, hc1, hbW⟩, hb16'⟩, hc1, fun h3 => ⟨hc1, ⟨⟨by norm_num, hc1, hbW⟩, hb16'⟩,
        fun h4 => ?_, fun h4 => ?_⟩, fun h3 => ?_⟩
      · refine ⟨by norm_num, ⟨by norm_num, hc1, q1⟩, ?_⟩
        refine ⟨tl _ (Y + 1) (by omega) (fun a ha => Function.update_of_ne ha _ _) (by
          rw [Function.update_self]; push_cast; ring), ?_⟩
        apply le_of_eq
        simp only [fmid, Function.update_self]
        rw [if_pos ⟨by omega, by omega⟩]
        congr 1
      · refine ⟨tl _ Y (by omega) (fun a _ => rfl) h522, le_of_eq ?_⟩
        simp only [fmid]; rw [if_neg (by omega)]; simp
      · refine ⟨tl _ Y (by omega) (fun a _ => rfl) h522, le_of_eq ?_⟩
        simp only [fmid]; rw [if_neg (by omega)]; simp
    · refine ⟨tl _ Y (by omega) (fun a _ => rfl) h522, le_of_eq ?_⟩
      simp only [fmid]; rw [if_neg (by omega)]; simp
    · refine ⟨tl _ Y (by omega) (fun a _ => rfl) h522, le_of_eq ?_⟩
      simp only [fmid]; rw [if_neg (by omega)]; simp
  have := PSHT.seq s1 (PSHT.seq s2 s3)
  refine this.mono (fun σ e => e) (fun _ h => h) (hψ _) (hψ _) (hψ _) (hψ _) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (by omega) ?_
  have := Nat.mul_le_mul_left (3 * cx.P.length + 40) (show By + 1 ≤ Bi + 1 by omega)
  omega

end KColoringFaster.ListBootstrap.L31


