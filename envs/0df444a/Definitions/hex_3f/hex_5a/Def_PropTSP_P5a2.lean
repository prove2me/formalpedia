-- Prove2me | Definitions.hex_3f.hex_5a.Def_PropTSP_P5a2
-- name    : PropTSP_P5a2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:50:11.451868+00:00
-- url     : https://prove2.me/theorems/3f5ab87e-c282-4a32-a4b9-c53ca5fd82d3
-- title:
--   Proportional TSP: restricted Held–Karp phase, part 2
-- statement:
--   Second part of the verified HL implementation of the restricted Held–Karp recursion (phase 5) for Theorem 1.1 of Fang–Guo–Lu–Yao. It contains the relaxation step: extending a stored partial path by a block of one to three vertices whose new vertex set is marked in the family, together with the invariant of the extension loops.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_6c.hex_f5.Def_PropTSP_P5a1
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def tval (σ : HState) (n c v : ℕ) : ℕ := σ.arr 30 (c * n + v)
def tlen (σ : HState) (n c v : ℕ) : ℕ := σ.arr 33 (c * n + v)
def tpath (σ : HState) (n c v : ℕ) : List ℕ :=
  (List.range (tlen σ n c v)).map (fun p => σ.arr 31 ((c * n + v) * n + p))
def costP (I : RAM.Input ℝ) (σ : HState) (n c v : ℕ) : ℝ := costL I n (tpath σ n c v)
def Tgood (I : RAM.Input ℝ) (σ : HState) (n c v : ℕ) (X : ℝ) : Prop :=
  tval σ n c v ≠ 0 ∧ costP I σ n c v ≤ X
def Snd {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (σ : HState) : Prop :=
  ∀ c v, v < n → tval σ n c v ≠ 0 → GoodP G s c v (tpath σ n c v)
def Mono (I : RAM.Input ℝ) (n : ℕ) (σ σ' : HState) : Prop :=
  ∀ c v, v < n → tval σ n c v ≠ 0 → tval σ' n c v ≠ 0 ∧ costP I σ' n c v ≤ costP I σ n c v
theorem Mono.refl (I : RAM.Input ℝ) (n : ℕ) (σ : HState) : Mono I n σ σ :=
  fun _ _ _ h => ⟨h, le_rfl⟩
theorem Mono.trans {I : RAM.Input ℝ} {n : ℕ} {σ σ₁ σ₂ : HState} (h₁ : Mono I n σ σ₁)
    (h₂ : Mono I n σ₁ σ₂) : Mono I n σ σ₂ := fun c v hv h => by
  obtain ⟨a1, b1⟩ := h₁ c v hv h; obtain ⟨a2, b2⟩ := h₂ c v hv a1; exact ⟨a2, b2.trans b1⟩
theorem Tgood.mono {I : RAM.Input ℝ} {n : ℕ} {σ σ' : HState} {c v : ℕ} {X : ℝ}
    (h : Tgood I σ n c v X) (hm : Mono I n σ σ') (hv : v < n) : Tgood I σ' n c v X := by
  obtain ⟨a, b⟩ := hm c v hv h.1; exact ⟨a, b.trans h.2⟩
def TabSame (σ σ' : HState) : Prop := ∀ A i, (A = 30 ∨ A = 31 ∨ A = 33) → σ'.arr A i = σ.arr A i
theorem TabSame.val {σ σ' : HState} (h : TabSame σ σ') (n c v : ℕ) :
    tval σ' n c v = tval σ n c v := h 30 _ (by simp)
theorem TabSame.len {σ σ' : HState} (h : TabSame σ σ') (n c v : ℕ) :
    tlen σ' n c v = tlen σ n c v := h 33 _ (by simp)
theorem TabSame.path {σ σ' : HState} (h : TabSame σ σ') (n c v : ℕ) :
    tpath σ' n c v = tpath σ n c v := by
  simp only [tpath]; rw [h.len]; congr 1; ext p; exact h 31 _ (by simp)
theorem TabSame.cost {σ σ' : HState} (h : TabSame σ σ') (I : RAM.Input ℝ) (n c v : ℕ) :
    costP I σ' n c v = costP I σ n c v := by simp only [costP]; rw [h.path]
theorem TabSame.snd {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {σ σ' : HState} (h : TabSame σ σ')
    (hs : Snd G s σ) : Snd G s σ' := fun c v hv ht => by
  rw [h.path]; exact hs c v hv (by rwa [h.val] at ht)
theorem TabSame.mono {σ σ' : HState} (h : TabSame σ σ') (I : RAM.Input ℝ) (n : ℕ) :
    Mono I n σ σ' := fun c v _ ht => ⟨by rwa [h.val], by rw [h.cost]⟩
theorem TabSame.refl (σ : HState) : TabSame σ σ := fun _ _ _ => rfl
theorem TabSame.trans {σ σ₁ σ₂ : HState} (h₁ : TabSame σ σ₁) (h₂ : TabSame σ₁ σ₂) :
    TabSame σ σ₂ := fun A i hA => (h₂ A i hA).trans (h₁ A i hA)
theorem TabSame.of_exec {ctx : Ctx} {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ')
    (hn : ∀ a ∈ wrN s, a < 1024) (hw : ∀ A ∈ wrA s, A < 64 ∧ A ≠ 30 ∧ A ≠ 31 ∧ A ≠ 33) :
    TabSame σ σ' := by
  intro A i hA
  simp only [arr_def]
  apply (exec_frame h).1
  apply NW_arr (by omega) hn
  intro B hB; have := hw B hB; omega
theorem TabSame.of_MOk {σ σ' : HState} {S RS : ℕ → Prop} {c : ℕ} (h : MOk σ σ' S RS c)
    (hS : ∀ a, 1024 ≤ a → ¬ S a) : TabSame σ σ' := fun A i _ => h.arr hS A i
theorem snd_tlen {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {σ : HState} (h : Snd G s σ)
    {c v : ℕ} (hv : v < n) (ht : tval σ n c v ≠ 0) : tlen σ n c v ≤ n := by
  have := GoodP_len (h c v hv ht); simpa [tpath] using this
theorem list_eq_map_getD (Q : List ℕ) : (List.range Q.length).map (fun p => Q.getD p 0) = Q := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem slot_inj {n a b p q : ℕ} (hp : p < n) (hq : q < n) (h : a * n + p = b * n + q) :
    a = b ∧ p = q := by
  have hn : 0 < n := by omega
  have h1 : (p + a * n) / n = (q + b * n) / n := by rw [add_comm p, add_comm q, h]
  have h2 : (p + a * n) % n = (q + b * n) % n := by rw [add_comm p, add_comm q, h]
  rw [Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hp,
    Nat.div_eq_of_lt hq] at h1
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt hq] at h2
  omega
theorem frame_nat {ctx : Ctx} {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') {a : ℕ}
    (ha : a < 1024) (hw : a ∉ wrN s) : σ'.nat a = σ.nat a := (exec_frame h).1 a (NW_small ha hw)
theorem frame_arr {ctx : Ctx} {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') {B : ℕ}
    (hB : B < 64) (hn : ∀ a ∈ wrN s, a < 1024) (hw : ∀ A ∈ wrA s, A < 64 ∧ A ≠ B) (j : ℕ) :
    σ'.arr B j = σ.arr B j := by
  simp only [arr_def]; exact (exec_frame h).1 _ (NW_arr hB hn hw)
def copyQ : Stmt :=
  forLoop 690 682 (.seq (.nget 691 32 690) (.seq (.nadd 692 688 690) (.nset 31 692 691)))
theorem copyQ_exec {ctx : Ctx} (σ : HState) (hM : σ.nat 688 + σ.nat 682 ≤ ctx.M) :
    ∃ σ', Exec ctx copyQ σ σ' ∧
      (∀ p < σ.nat 682, σ'.arr 31 (σ.nat 688 + p) = σ.arr 32 p) ∧
      (∀ i, (∀ p < σ.nat 682, i ≠ σ.nat 688 + p) → σ'.arr 31 i = σ.arr 31 i) ∧
      σ'.clk ≤ σ.clk + 5 * σ.nat 682 + 2 := by
  set L := σ.nat 682
  set B := σ.nat 688
  obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctx) (i := 690) (hi := 682)
    (body := .seq (.nget 691 32 690) (.seq (.nadd 692 688 690) (.nset 31 692 691))) L
    (fun j τ => τ.nat 690 = j ∧ τ.nat 682 = L ∧ τ.nat 688 = B ∧
      (∀ p < j, τ.arr 31 (B + p) = σ.arr 32 p) ∧
      (∀ i, (∀ p < j, i ≠ B + p) → τ.arr 31 i = σ.arr 31 i) ∧
      (∀ i, τ.arr 32 i = σ.arr 32 i) ∧ τ.clk ≤ σ.clk + 1 + 5 * j) σ
    (by norm_num) (by norm_num) (by omega)
    (by
      refine ⟨by simp, by simp [L], by simp [B], fun p hp => by omega, fun i _ => ?_, fun i => ?_,
        by simp⟩
      · simp [arrAddr_eq_small]
      · simp [arrAddr_eq_small])
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6, k7⟩
      refine ⟨_, .seq _ _ _ _ _ (.nget _ 691 32 690 (by norm_num) (by norm_num) (by norm_num))
        (.seq _ _ _ _ _ (.nadd _ 692 688 690 (by norm_num) (by norm_num) (by norm_num)
          (by simp [k1, k3]; omega))
        (.nset _ 31 692 691 (by norm_num) (by norm_num) (by norm_num))), ?_, ?_⟩
      · simp [arrAddr_eq_small, small_eq_arrAddr, k1]
      refine ⟨by simp, by simp [arrAddr_eq_small, small_eq_arrAddr, k2],
        by simp [arrAddr_eq_small, small_eq_arrAddr, k3], ?_, ?_, ?_, by simp; omega⟩
      · intro p hp
        simp only [arr_def] at k4 k6 ⊢
        simp [arrAddr_eq_small, small_eq_arrAddr, k1, k3, arrAddr_eq_arrAddr]
        by_cases hpj : p = j
        · subst hpj; simp [k6]
        · rw [if_neg hpj]; exact k4 p (by omega)
      · intro i hi
        simp only [arr_def] at k5 ⊢
        simp [arrAddr_eq_small, small_eq_arrAddr, k1, k3, arrAddr_eq_arrAddr]
        rw [if_neg (hi j (by omega))]; exact k5 i (fun p hp => hi p (by omega))
      · intro i
        simp only [arr_def] at k6 ⊢
        simp [arrAddr_eq_small, small_eq_arrAddr, arrAddr_eq_arrAddr]
        exact k6 i)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hτ
  refine ⟨τ.tick, e, fun p hp => k4 p hp, fun i hi => k5 i hi, by simp; omega⟩
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
theorem slot_bound {n c v : ℕ} (hc : c + 1 ≤ 2 ^ n) (hv : v < n) :
    (c * n + v) * n + n ≤ Mb n := by
  have h1 : c * n + v + 1 ≤ 2 ^ n * n := by
    calc c * n + v + 1 ≤ c * n + n := by omega
      _ = (c + 1) * n := by ring
      _ ≤ 2 ^ n * n := Nat.mul_le_mul_right _ hc
  have h2 := Mb_big n
  have h3 : (c * n + v) * n + n ≤ 2 ^ n * n * n := by
    calc (c * n + v) * n + n = (c * n + v + 1) * n := by ring
      _ ≤ 2 ^ n * n * n := Nat.mul_le_mul_right _ h1
  have h4 : 2 ^ n * n * n ≤ (2 ^ n + 1) * (n + 1) ^ 3 := by
    have : n * n ≤ (n + 1) ^ 3 := by nlinarith
    calc 2 ^ n * n * n = 2 ^ n * (n * n) := by ring
      _ ≤ (2 ^ n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul (by omega) this
  omega
def wr : Stmt := .seq (.nset 30 684 603) (.seq (.nset 33 684 682) (.seq (mulS 688 684 0 689) copyQ))
theorem copyQ_wrN : ∀ a ∈ wrN copyQ, a < 1024 := by decide
theorem copyQ_wrA : wrA copyQ = [31] := by decide
theorem wr_exec {ctx : Ctx} (σ : HState) (n c' v' : ℕ) (hn : σ.nat 0 = n) (h1 : σ.nat 603 = 1)
    (hs : σ.nat 684 = c' * n + v') (hv' : v' < n) (hLn : σ.nat 682 ≤ n)
    (hM : (c' * n + v') * n + n ≤ ctx.M) :
    ∃ σ', Exec ctx wr σ σ' ∧ tval σ' n c' v' = 1 ∧
      tpath σ' n c' v' = (List.range (σ.nat 682)).map (fun p => σ.arr 32 p) ∧
      (∀ c v, v < n → (c, v) ≠ (c', v') → tval σ' n c v = tval σ n c v ∧
        (tlen σ n c v ≤ n → tpath σ' n c v = tpath σ n c v)) ∧
      σ'.clk ≤ σ.clk + 8 * n + 7 := by
  set slot := c' * n + v'
  set L := σ.nat 682
  set τ1 := (σ.setN (arrAddr 30 (σ.nat 684)) (σ.nat 603)).tick
  have e1 : Exec ctx (.nset 30 684 603) σ τ1 := .nset _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  set τ2 := (τ1.setN (arrAddr 33 (τ1.nat 684)) (τ1.nat 682)).tick
  have e2 : Exec ctx (.nset 33 684 682) τ1 τ2 := .nset _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have t684 : τ2.nat 684 = slot := by simp [τ2, τ1, arrAddr_eq_small, small_eq_arrAddr, hs, slot]
  have t0 : τ2.nat 0 = n := by simp [τ2, τ1, arrAddr_eq_small, small_eq_arrAddr, hn]
  have t682 : τ2.nat 682 = L := by simp [τ2, τ1, arrAddr_eq_small, small_eq_arrAddr, L]
  have tarr : ∀ A i, A < 64 → τ2.arr A i =
      if A = 33 ∧ i = slot then L else if A = 30 ∧ i = slot then 1 else σ.arr A i := by
    intro A i hA
    simp only [τ2, τ1, arr_def, tick_nat, setN_nat, arrAddr_eq_arrAddr hA (show 33 < 64 by norm_num),
      arrAddr_eq_arrAddr hA (show 30 < 64 by norm_num), arrAddr_eq_small (show 684 < 1024 by norm_num),
      arrAddr_eq_small (show 682 < 1024 by norm_num), small_eq_arrAddr (show 684 < 1024 by norm_num),
      small_eq_arrAddr (show 682 < 1024 by norm_num), if_false, hs, h1]
    rfl
  have hnM : n ≤ ctx.M := by nlinarith
  obtain ⟨τ3, e3, h3, m3⟩ := mulS_exec (ctx := ctx) 688 684 0 689 τ2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [t684, t0]; nlinarith) (by rw [t0]; exact hnM)
  have hS3 : ∀ a, 1024 ≤ a → ¬ (a = 688 ∨ a = 689) := fun a ha => by omega
  have u688 : τ3.nat 688 = slot * n := by rw [h3, t684, t0]
  have u682 : τ3.nat 682 = L := by rw [m3.1 682 (by omega), t682]
  obtain ⟨σ', e4, h41, h42, h43⟩ := copyQ_exec (ctx := ctx) τ3 (by rw [u688, u682]; omega)
  rw [u688, u682] at h41 h42
  have fa : ∀ A i, A < 64 → A ≠ 31 → σ'.arr A i = τ2.arr A i := by
    intro A i hA hA'
    rw [frame_arr e4 hA copyQ_wrN (by rw [copyQ_wrA]; intro B hB; simp at hB; omega)]
    exact m3.arr hS3 A i
  have f31 : ∀ i, τ3.arr 31 i = σ.arr 31 i := by
    intro i; rw [m3.arr hS3, tarr 31 i (by norm_num)]; simp
  have f32 : ∀ i, τ3.arr 32 i = σ.arr 32 i := by
    intro i; rw [m3.arr hS3, tarr 32 i (by norm_num)]; simp
  have hval : ∀ c v, tval σ' n c v = if c * n + v = slot then 1 else tval σ n c v := by
    intro c v; unfold tval; rw [fa 30 _ (by norm_num) (by norm_num), tarr 30 _ (by norm_num)]
    simp
  have hlen : ∀ c v, tlen σ' n c v = if c * n + v = slot then L else tlen σ n c v := by
    intro c v; unfold tlen; rw [fa 33 _ (by norm_num) (by norm_num), tarr 33 _ (by norm_num)]
    simp
  refine ⟨σ', .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 e4)), ?_, ?_, ?_, ?_⟩
  · rw [hval, if_pos rfl]
  · unfold tpath; rw [hlen, if_pos rfl]
    apply List.map_congr_left; intro p hp; rw [List.mem_range] at hp
    rw [h41 p hp, f32]
  · intro c v hv hne
    have hsl : c * n + v ≠ slot := by
      intro h; apply hne; have := slot_inj hv hv' h; rw [this.1, this.2]
    refine ⟨by rw [hval, if_neg hsl], fun hl => ?_⟩
    unfold tpath; rw [hlen, if_neg hsl]
    apply List.map_congr_left; intro p hp; rw [List.mem_range] at hp
    rw [h42 _ (fun q hq h => ?_), f31]
    have := slot_inj (lt_of_lt_of_le hp hl) (show q < n by omega) h
    exact hsl this.1
  · have := m3.2.2.2; rw [t0] at this
    have c2 : τ2.clk = σ.clk + 2 := by simp [τ2, τ1]
    rw [u682] at h43; omega
theorem wr_post {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {I : RAM.Input ℝ} {σ τ σ' : HState}
    {Q : List ℕ} {c' v' : ℕ} (hv' : v' < n) (hsnd : Snd G s σ) (hT : TabSame σ τ)
    (hg : GoodP G s c' v' Q) (h1 : tval σ' n c' v' = 1) (h2 : tpath σ' n c' v' = Q)
    (h3 : ∀ c v, v < n → (c, v) ≠ (c', v') → tval σ' n c v = tval τ n c v ∧
        (tlen τ n c v ≤ n → tpath σ' n c v = tpath τ n c v))
    (hb : tval σ n c' v' ≠ 0 → costL I n Q ≤ costP I σ n c' v') :
    Snd G s σ' ∧ Mono I n σ σ' ∧ Tgood I σ' n c' v' (costL I n Q) := by
  have hsndτ := hT.snd hsnd
  refine ⟨fun c v hv ht => ?_, fun c v hv ht => ?_, ⟨by rw [h1]; norm_num, by rw [costP, h2]⟩⟩
  · by_cases he : (c, v) = (c', v')
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; rw [h2]; exact hg
    · obtain ⟨a, b⟩ := h3 c v hv he
      rw [a] at ht; rw [b (snd_tlen hsndτ hv ht)]; exact hsndτ c v hv ht
  · by_cases he : (c, v) = (c', v')
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨by rw [h1]; norm_num, by rw [costP, h2]; exact hb ht⟩
    · obtain ⟨a, b⟩ := h3 c v hv he
      have ht' : tval τ n c v ≠ 0 := by rwa [hT.val]
      rw [costP, b (snd_tlen hsndτ hv ht'), ← costP, hT.cost, a]
      exact ⟨ht', le_rfl⟩
def relax : Stmt :=
  .seq (.nget 683 16 680) (.ite (.nle 603 683)
    (.seq (mulS 684 680 0 685) (.seq (.nadd 684 684 681) (.seq (.nget 686 30 684)
      (.seq (.nconst 780 0) (.seq (.ncopy 781 682) (.seq (costArr 32) (.seq (.rcopy 712 710)
        (.ite (.nle 603 686)
          (.seq (mulS 780 684 0 687) (.seq (.nget 781 33 684) (.seq (costArr 31)
            (.ite (.rlt 712 710) wr .skip))))
          wr))))))))
    .skip)
def relaxCost (n : ℕ) : ℕ := 64 * (n + 1) ^ 2
theorem relaxCost_eq (n : ℕ) : relaxCost n = 64 * (n * n) + 128 * n + 64 := by
  unfold relaxCost; ring
theorem costArr_bound (n L : ℕ) (hL : L ≤ n) : (3 * n + 12) * (L - 1) + 4 ≤ 3 * (n * n) + 12 * n + 4 := by
  have : (3 * n + 12) * (L - 1) ≤ (3 * n + 12) * n := Nat.mul_le_mul_left _ (by omega)
  nlinarith
set_option maxHeartbeats 1000000 in
theorem relax_exec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ) (σ : HState)
    (Q : List ℕ) (c' v' : ℕ) (hn : σ.nat 0 = n) (h1 : σ.nat 603 = 1) (hc : σ.nat 680 = c')
    (hv : σ.nat 681 = v') (hL : σ.nat 682 = Q.length)
    (hQ : ∀ p < Q.length, σ.arr 32 p = Q.getD p 0) (hg : GoodP G s c' v' Q) (hsnd : Snd G s σ) :
    ∃ σ', Exec (ctxOf G w) relax σ σ' ∧ Snd G s σ' ∧ Mono (graphInput G w) n σ σ' ∧
      (σ.arr 16 c' = 1 → Tgood (graphInput G w) σ' n c' v' (costL (graphInput G w) n Q)) ∧
      σ'.clk ≤ σ.clk + relaxCost n := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hW : (ctxOf G w).W = Wb n := rfl
  have hI : (ctxOf G w).I = I := rfl
  have hv' : v' < n := hg.2.2.2.1 v' (List.mem_of_getLast? hg.2.1)
  have hQn : Q.length ≤ n := GoodP_len hg
  have hcb : c' + 1 ≤ 2 ^ n := by rw [← hg.2.2.2.2.2]; exact codeL_le hg.2.2.2.1
  have hsb := slot_bound hcb hv'
  have hMb := Mb_big n
  have hpow : (n + 1) ^ 3 ≤ Mb n := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hMb
  have hnM : n ≤ Mb n := le_trans (le_trans (Nat.le_succ n) (Nat.le_self_pow (by norm_num) _)) hpow
  have hnn : n * n ≤ Mb n := le_trans (by nlinarith) hpow
  set slot := c' * n + v'
  have hslM : slot ≤ Mb n := by
    have : slot ≤ slot * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hQeq : (List.range Q.length).map (fun p => σ.arr 32 (0 + p)) = Q := by
    conv_rhs => rw [← list_eq_map_getD Q]
    apply List.map_congr_left; intro p hp; rw [List.mem_range] at hp; rw [Nat.zero_add, hQ p hp]
  set σ1 := (σ.setN 683 (σ.arr 16 (σ.nat 680))).tick
  have e1 : Exec (ctxOf G w) (.nget 683 16 680) σ σ1 := .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have T1 : TabSame σ σ1 := fun A i _ => by simp [σ1, arrAddr_eq_small]
  by_cases hmk : 1 ≤ σ.arr 16 c'
  swap
  · refine ⟨σ1.tick, .seq _ _ _ _ _ e1 (.iteF _ _ _ _ _ (by simp [Cond.wf]) ?_ (.skip _)),
      (T1.trans (fun _ _ _ => rfl)).snd hsnd, (T1.trans (fun _ _ _ => rfl)).mono I n,
      fun h => absurd (h ▸ le_rfl) hmk, by simp [σ1, relaxCost_eq]⟩
    simp only [arr_def] at hmk; simp [Cond.eval, σ1, h1, hc]; omega
  set σ2 := σ1.tick
  have s0 : σ2.nat 0 = n := by simp [σ2, σ1, hn]
  have s680 : σ2.nat 680 = c' := by simp [σ2, σ1, hc]
  obtain ⟨σ3, e3, h3, m3⟩ := mulS_exec (ctx := ctxOf G w) 684 680 0 685 σ2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [s680, s0, hM]; exact le_trans (Nat.le_add_right _ _) hslM) (by rw [s0, hM]; exact hnM)
  have k3 : ∀ a, a ≠ 684 → a ≠ 685 → σ3.nat a = σ2.nat a := fun a h1 h2 => m3.1 a (by omega)
  have T3 : TabSame σ σ3 := T1.trans (TabSame.trans (show TabSame σ1 σ2 from fun _ _ _ => rfl)
    (TabSame.of_MOk m3 (fun a ha => by omega)))
  set σ4 := (σ3.setN 684 (σ3.nat 684 + σ3.nat 681)).tick
  have e4 : Exec (ctxOf G w) (.nadd 684 684 681) σ3 σ4 :=
    .nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by rw [h3, k3 681 (by norm_num) (by norm_num), s680, s0]; simp [σ2, σ1, hv]; rw [hM]; exact hslM)
  have s4 : σ4.nat 684 = slot := by
    simp only [σ4, tick_nat, setN_nat, if_pos rfl]
    rw [h3, k3 681 (by norm_num) (by norm_num), s680, s0]; simp [σ2, σ1, hv, slot]
  set σ5 := (σ4.setN 686 (σ4.arr 30 (σ4.nat 684))).tick
  have e5 : Exec (ctxOf G w) (.nget 686 30 684) σ4 σ5 := .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  set σ6 := (σ5.setN 780 0).tick
  have e6 : Exec (ctxOf G w) (.nconst 780 0) σ5 σ6 := .nconst _ _ _ (by norm_num) (by omega)
  set σ7 := (σ6.setN 781 (σ6.nat 682)).tick
  have e7 : Exec (ctxOf G w) (.ncopy 781 682) σ6 σ7 := .ncopy _ _ _ (by norm_num) (by norm_num)
  have T7 : TabSame σ σ7 := T3.trans (fun A i _ => by simp [σ7, σ6, σ5, σ4, arrAddr_eq_small])
  have s7_0 : σ7.nat 0 = n := by simp [σ7, σ6, σ5, σ4, k3 0 (by norm_num) (by norm_num), s0]
  have s7_780 : σ7.nat 780 = 0 := by simp [σ7, σ6]
  have s7_781 : σ7.nat 781 = Q.length := by
    simp [σ7, σ6, σ5, σ4, k3 682 (by norm_num) (by norm_num), σ2, σ1, hL]
  have s7_686 : σ7.nat 686 = tval σ n c' v' := by
    simp only [σ7, σ6, σ5, tick_nat, setN_nat, s4]; simp [tval, slot]
    have := T3 30 (c' * n + v') (by simp); simp only [arr_def] at this
    simp only [σ4, tick_nat, setN_nat, arrAddr_eq_small (show 684 < 1024 by norm_num), if_false]
    exact this
  have s7_684 : σ7.nat 684 = slot := by simp [σ7, σ6, σ5, s4]
  have s7_603 : σ7.nat 603 = 1 := by
    simp [σ7, σ6, σ5, σ4, k3 603 (by norm_num) (by norm_num), σ2, σ1, h1]
  have s7_682 : σ7.nat 682 = Q.length := by
    simp [σ7, σ6, σ5, σ4, k3 682 (by norm_num) (by norm_num), σ2, σ1, hL]
  have s7_32 : ∀ i, σ7.arr 32 i = σ.arr 32 i := by
    intro i
    have e : σ3.arr 32 i = σ2.arr 32 i := m3.arr (fun a ha => by omega) 32 i
    simp only [arr_def] at e ⊢
    simp [σ7, σ6, σ5, σ4, arrAddr_eq_small, e, σ2, σ1]
  obtain ⟨σ8, e8, r8, w8, m8⟩ := costArr_exec (ctx := ctxOf G w) 32 (by norm_num) σ7 n s7_0
    (by rw [s7_781, s7_780]; intro p hp; rw [s7_32, Nat.zero_add, hQ p hp]
        exact hg.2.2.2.1 _ (by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _))
    (by rw [s7_780, s7_781, hM]; omega) (by rw [hM]; exact hnn) (by rw [s7_781, hW, Wb]; omega)
    (by rw [hW, Wb]; omega) (by rw [hM]; omega)
  have hQeq7 : (List.range Q.length).map (fun p => σ7.arr 32 (0 + p)) = Q := by
    exact (List.map_congr_left (fun p _ => by rw [s7_32])).trans hQeq
  rw [s7_781, s7_780, hQeq7, hI] at r8
  have k8 : ∀ a, a < 742 → σ8.nat a = σ7.nat a := fun a ha => m8.1 a (by simp [costW]; omega)
  have T8 : TabSame σ σ8 := T7.trans (TabSame.of_MOk m8 (fun a ha => by simp [costW]; omega))
  set σ9 := (σ8.setR 712 (σ8.reg 710) (σ8.wt 710)).tick
  have e9 : Exec (ctxOf G w) (.rcopy 712 710) σ8 σ9 := .rcopy _ _ _ (by norm_num) (by norm_num)
  have r9 : σ9.reg 712 = costL I n Q := by simp [σ9, r8]
  have c9 : σ9.clk ≤ σ.clk + 3 * n + 3 + 9 + (3 * (n * n) + 12 * n + 4) := by
    have a8 := m8.2.2.2; have a3 := m3.2.2.2; rw [s0] at a3; rw [s7_781] at a8
    have := costArr_bound n Q.length hQn
    simp only [σ9, σ7, σ6, σ5, σ4, σ2, σ1, tick_clk, setN_clk, setR_clk] at a8 a3 ⊢; omega
  have s9_686 : σ9.nat 686 = tval σ n c' v' := by simp [σ9, k8 686 (by norm_num), s7_686]
  have s9_684 : σ9.nat 684 = slot := by simp [σ9, k8 684 (by norm_num), s7_684]
  have s9_603 : σ9.nat 603 = 1 := by simp [σ9, k8 603 (by norm_num), s7_603]
  have s9_682 : σ9.nat 682 = Q.length := by simp [σ9, k8 682 (by norm_num), s7_682]
  have s9_0 : σ9.nat 0 = n := by simp [σ9, k8 0 (by norm_num), s7_0]
  have T9 : TabSame σ σ9 := T8.trans (fun A i _ => by simp [σ9])
  have s9_32 : ∀ i, σ9.arr 32 i = σ.arr 32 i := by
    intro i; rw [← s7_32 i]; simp only [σ9, arr_def, tick_nat, setR_nat]
    exact m8.1 _ (by simp [costW]; unfold arrAddr; omega)
  have hQ9 : (List.range (σ9.tick.nat 682)).map (fun p => σ9.tick.arr 32 p) = Q := by
    simp only [tick_nat, s9_682]
    refine (List.map_congr_left (fun p _ => ?_)).trans hQeq
    have := s9_32 p; simp only [arr_def, tick_nat] at this ⊢; rw [this, Nat.zero_add]
  have wrcase : ∀ τ : HState, τ.nat 0 = n → τ.nat 603 = 1 → τ.nat 684 = slot →
      τ.nat 682 = Q.length → TabSame σ τ →
      (List.range (τ.nat 682)).map (fun p => τ.arr 32 p) = Q →
      (tval σ n c' v' ≠ 0 → costL I n Q ≤ costP I σ n c' v') →
      ∃ σ', Exec (ctxOf G w) wr τ σ' ∧ Snd G s σ' ∧ Mono I n σ σ' ∧
        Tgood I σ' n c' v' (costL I n Q) ∧ σ'.clk ≤ τ.clk + 8 * n + 7 := by
    intro τ t0 t1 t2 t3 tT tQ hb
    obtain ⟨σ', e, a1, a2, a3, a4⟩ := wr_exec (ctx := ctxOf G w) τ n c' v' t0 t1 t2 hv'
      (by rw [t3]; exact hQn) (by rw [hM]; exact hsb)
    rw [tQ] at a2
    obtain ⟨b1, b2, b3⟩ := wr_post hv' hsnd tT hg a1 a2 a3 hb
    exact ⟨σ', e, b1, b2, b3, a4⟩
  have c1 : (Cond.nle 603 683).eval σ1 := by
    simp only [arr_def] at hmk; simp [Cond.eval, σ1, h1, hc]; omega
  have pre : ∀ σ', Exec (ctxOf G w) (.ite (.nle 603 686)
      (.seq (mulS 780 684 0 687) (.seq (.nget 781 33 684) (.seq (costArr 31)
        (.ite (.rlt 712 710) wr .skip)))) wr) σ9 σ' → Exec (ctxOf G w) relax σ σ' :=
    fun σ' h => .seq _ _ _ _ _ e1 (.iteT _ _ _ _ _ (by simp [Cond.wf]) c1
      (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 (.seq _ _ _ _ _ e5 (.seq _ _ _ _ _ e6 (.seq _ _ _ _ _ e7
        (.seq _ _ _ _ _ e8 (.seq _ _ _ _ _ e9 h))))))))
  by_cases hval : 1 ≤ tval σ n c' v'
  swap
  · 
    obtain ⟨σ', e, b1, b2, b3, b4⟩ := wrcase σ9.tick (by simp [s9_0]) (by simp [s9_603])
      (by simp [s9_684]) (by simp [s9_682]) (T9.trans (fun _ _ _ => rfl)) hQ9
      (fun h => absurd (Nat.one_le_iff_ne_zero.2 h) hval)
    have c9 : ¬ (Cond.nle 603 686).eval σ9 := by simp [Cond.eval, s9_603, s9_686]; omega
    refine ⟨σ', pre _ (.iteF _ _ _ _ _ (by simp [Cond.wf]) c9 e), b1, b2, fun _ => b3, ?_⟩
    simp only [tick_clk] at b4; rw [relaxCost_eq]
    generalize n * n = N2 at *; omega
  · 
    set σ10 := σ9.tick
    obtain ⟨σ11, e11, h11, m11⟩ := mulS_exec (ctx := ctxOf G w) 780 684 0 687 σ10 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by simp [σ10, s9_684, s9_0]; rw [hM]; nlinarith)
      (by simp [σ10, s9_0]; rw [hM]; exact hnM)
    have k11 : ∀ a, a ≠ 780 → a ≠ 687 → σ11.nat a = σ10.nat a := fun a h1 h2 => m11.1 a (by omega)
    have T11 : TabSame σ σ11 := T9.trans (TabSame.trans (show TabSame σ9 σ10 from fun _ _ _ => rfl)
      (TabSame.of_MOk m11 (fun a ha => by omega)))
    set σ12 := (σ11.setN 781 (σ11.arr 33 (σ11.nat 684))).tick
    have e12 : Exec (ctxOf G w) (.nget 781 33 684) σ11 σ12 :=
      .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have s12_684 : σ11.nat 684 = slot := by rw [k11 684 (by norm_num) (by norm_num)]; simp [σ10, s9_684]
    have s12_781 : σ12.nat 781 = tlen σ n c' v' := by
      simp only [σ12, tick_nat, setN_nat, if_pos rfl, s12_684]
      exact T11 33 _ (by simp)
    have s12_780 : σ12.nat 780 = slot * n := by
      simp only [σ12, tick_nat, setN_nat, if_neg (show (780:ℕ) ≠ 781 by norm_num), h11, σ10, s9_684, s9_0]
    have s12_0 : σ12.nat 0 = n := by
      simp only [σ12, tick_nat, setN_nat, if_neg (show (0:ℕ) ≠ 781 by norm_num),
        k11 0 (by norm_num) (by norm_num), σ10, s9_0]
    have T12 : TabSame σ σ12 := T11.trans (fun A i _ => by simp [σ12, arrAddr_eq_small])
    have hvalid : tval σ n c' v' ≠ 0 := by omega
    have hgood := hsnd c' v' hv' hvalid
    have htl : tlen σ n c' v' ≤ n := snd_tlen hsnd hv' hvalid
    obtain ⟨σ13, e13, r13, w13, m13⟩ := costArr_exec (ctx := ctxOf G w) 31 (by norm_num) σ12 n s12_0
      (by
        rw [s12_781, s12_780]; intro p hp
        have hmem : σ.arr 31 (slot * n + p) ∈ tpath σ n c' v' := by
          unfold tpath; exact List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩
        rw [T12 31 _ (by simp)]; exact hgood.2.2.2.1 _ hmem)
      (by rw [s12_780, s12_781, hM]; omega) (by rw [hM]; exact hnn)
      (by rw [s12_781, hW, Wb]; omega) (by rw [hW, Wb]; omega) (by rw [hM]; omega)
    have hl13 : (List.range (tlen σ n c' v')).map (fun p => σ12.arr 31 (slot * n + p)) =
        tpath σ n c' v' := List.map_congr_left (fun p _ => T12 31 _ (by simp))
    have r13' : σ13.reg 710 = costP I σ n c' v' := by
      rw [r13, s12_781, s12_780, hI, hl13]; rfl
    have r13_712 : σ13.reg 712 = costL I n Q := by
      rw [(m13.2.1 712 (by simp [costRW])).1]
      have : σ12.reg 712 = σ11.reg 712 := rfl
      rw [this, (m11.2.1 712 (by simp)).1]; exact r9
    have k13 : ∀ a, a < 742 → σ13.nat a = σ12.nat a := fun a ha => m13.1 a (by simp [costW]; omega)
    have T13 : TabSame σ σ13 := T12.trans (TabSame.of_MOk m13 (fun a ha => by simp [costW]; omega))
    have c13 : σ13.clk ≤ σ9.clk + 1 + 3 * n + 3 + 1 + (3 * (n * n) + 12 * n + 4) := by
      have a13 := m13.2.2.2; have a11 := m11.2.2.2; rw [s12_781] at a13
      have := costArr_bound n (tlen σ n c' v') htl
      simp only [σ12, σ10, tick_clk, setN_clk, tick_nat, s9_0] at a13 a11 ⊢; omega
    have e10 : (Cond.nle 603 686).eval σ9 := by simp [Cond.eval, s9_603, s9_686]; omega
    by_cases hlt : costL I n Q < costP I σ n c' v'
    · obtain ⟨σ', e, b1, b2, b3, b4⟩ := wrcase σ13.tick
        (by simp [k13 0 (by norm_num), s12_0])
        (by simp [k13 603 (by norm_num), σ12, k11, σ10, s9_603])
        (by simp [k13 684 (by norm_num), σ12, s12_684])
        (by simp [k13 682 (by norm_num), σ12, k11, σ10, s9_682])
        (T13.trans (fun _ _ _ => rfl))
        (by
          rw [← hQ9]; simp only [tick_nat, k13 682 (by norm_num)]
          simp only [σ12, tick_nat, setN_nat, if_neg (show (682:ℕ) ≠ 781 by norm_num),
            k11 682 (by norm_num) (by norm_num)]
          apply List.map_congr_left; intro p _
          simp only [arr_def, tick_nat]
          rw [m13.1 _ (by simp [costW]; unfold arrAddr; omega)]
          simp only [σ12, tick_nat, setN_nat, arrAddr_eq_small (show 781 < 1024 by norm_num), if_false]
          rw [m11.1 _ (by unfold arrAddr; omega)])
        (fun _ => hlt.le)
      have c13t : (Cond.rlt 712 710).eval σ13 := by simp only [Cond.eval, r13', r13_712]; exact hlt
      have E : Exec (ctxOf G w) (.seq (mulS 780 684 0 687) (.seq (.nget 781 33 684) (.seq (costArr 31)
          (.ite (.rlt 712 710) wr .skip)))) σ10 σ' :=
        .seq _ _ _ _ _ e11 (.seq _ _ _ _ _ e12 (.seq _ _ _ _ _ e13
          (.iteT _ _ _ _ _ (by simp [Cond.wf]) c13t e)))
      refine ⟨σ', pre _ (.iteT _ _ _ _ _ (by simp [Cond.wf]) e10 E), b1, b2, fun _ => b3, ?_⟩
      simp only [tick_clk] at b4 c13; rw [relaxCost_eq]
      generalize n * n = N2 at *; omega
    · have c13t : ¬ (Cond.rlt 712 710).eval σ13 := by simp only [Cond.eval, r13', r13_712]; exact hlt
      have E : Exec (ctxOf G w) (.seq (mulS 780 684 0 687) (.seq (.nget 781 33 684) (.seq (costArr 31)
          (.ite (.rlt 712 710) wr .skip)))) σ10 σ13.tick :=
        .seq _ _ _ _ _ e11 (.seq _ _ _ _ _ e12 (.seq _ _ _ _ _ e13
          (.iteF _ _ _ _ _ (by simp [Cond.wf]) c13t (.skip _))))
      refine ⟨σ13.tick, pre _ (.iteT _ _ _ _ _ (by simp [Cond.wf]) e10 E), ?_, ?_, ?_, ?_⟩
      · exact (T13.trans (fun _ _ _ => rfl)).snd hsnd
      · exact (T13.trans (fun _ _ _ => rfl)).mono I n
      · intro _
        have TT : TabSame σ σ13.tick := T13.trans (fun _ _ _ => rfl)
        refine ⟨by rw [TT.val]; exact hvalid, by rw [TT.cost]; exact not_lt.1 hlt⟩
      · simp only [tick_clk]; rw [relaxCost_eq]
        generalize n * n = N2 at *; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
section ctx5
variable {n : ℕ} (G : SimpleGraph (Fin n)) (I : RAM.Input ℝ) (s : ℕ) (mk : ℕ → ℕ) (r c u : ℕ)
  (Q0 : List ℕ)
def Rel (P' : List ℕ) : Prop := PA G s mk r P' ∧ codeL P' = c ∧ P'.getLast? = some u
def Hd (σ : HState) (B : List ℕ) : Prop :=
  ∀ P', Rel G s mk r c u P' → (P' ++ B).Nodup → (∀ x ∈ B, x < n) → Chn G (P' ++ B) →
    mk (codeL (P' ++ B)) = 1 → ∀ x, B.getLast? = some x →
      Tgood I σ n (codeL (P' ++ B)) x (costL I n (P' ++ B))
def DoneS (σ : HState) (Pre : List ℕ) : Prop :=
  ∀ B, B ≠ [] → (Pre ++ B).length ≤ 3 → Hd G I s mk r c u σ (Pre ++ B)
def SrcOK : Prop := GoodP G s c u Q0 ∧ ∀ P', Rel G s mk r c u P' → costL I n Q0 ≤ costL I n P'
variable {G I s mk r c u Q0}
theorem Hd.mono {σ σ' : HState} {B : List ℕ} (h : Hd G I s mk r c u σ B) (hm : Mono I n σ σ') :
    Hd G I s mk r c u σ' B := by
  intro P' hP h1 h2 h3 h4 x hx
  have hxn : x < n := h2 x (List.mem_of_getLast? hx)
  exact (h P' hP h1 h2 h3 h4 x hx).mono hm hxn
theorem DoneS.mono {σ σ' : HState} {Pre : List ℕ} (h : DoneS G I s mk r c u σ Pre)
    (hm : Mono I n σ σ') : DoneS G I s mk r c u σ' Pre :=
  fun B hB hl => (h B hB hl).mono hm
theorem rel_toFinset (hsrc : SrcOK G I s mk r c u Q0) {P' : List ℕ} (hP : Rel G s mk r c u P') :
    P'.toFinset = Q0.toFinset := codeL_toFinset (by rw [hP.2.1, hsrc.1.2.2.2.2.2])
theorem rel_codeL (hsrc : SrcOK G I s mk r c u Q0) {P' : List ℕ} (hP : Rel G s mk r c u P')
    (X : List ℕ) : codeL (P' ++ X) = codeL (Q0 ++ X) := by
  apply codeL_congr; rw [List.toFinset_append, List.toFinset_append, rel_toFinset hsrc hP]
theorem rel_last (hsrc : SrcOK G I s mk r c u Q0) {P' : List ℕ} (hP : Rel G s mk r c u P')
    (X : List ℕ) : (P' ++ X).getLast? = (Q0 ++ X).getLast? := by
  rw [List.getLast?_append, List.getLast?_append, hP.2.2, hsrc.1.2.1]
theorem hd_bit (hsrc : SrcOK G I s mk r c u Q0) {Pre : List ℕ} {x : ℕ} (σ : HState)
    (hb : (codeL (Q0 ++ Pre)).testBit x = true) (B : List ℕ) :
    Hd G I s mk r c u σ (Pre ++ x :: B) := by
  intro P' hP h1
  exfalso
  rw [← List.append_assoc, List.nodup_append] at h1
  have hx : x ∈ P' ++ Pre := by
    rw [← testBit_codeL, rel_codeL hsrc hP]; exact hb
  exact h1.2.2 x hx x (by simp) rfl
theorem hd_adj (hsrc : SrcOK G I s mk r c u Q0) {Pre : List ℕ} {x v : ℕ} (σ : HState)
    (hv : (Q0 ++ Pre).getLast? = some v) (ha : ¬ nAdj G v x) (B : List ℕ) :
    Hd G I s mk r c u σ (Pre ++ x :: B) := by
  intro P' hP h1 h2 h3
  exfalso
  have hl : (P' ++ Pre).getLast? = some v := by rw [rel_last hsrc hP]; exact hv
  have hpos := length_pos_of_last hl
  rw [← List.append_assoc] at h3
  have := h3 ((P' ++ Pre).length - 1) (by simp only [List.length_append, List.length_cons] at hpos ⊢; omega)
  rw [getD_append_l _ _ _ (by omega), getD_last hl, getD_append_r _ _ _ (by omega),
    show (P' ++ Pre).length - 1 + 1 - (P' ++ Pre).length = 0 by omega] at this
  exact ha this
theorem hd_big {Pre : List ℕ} {x : ℕ} (σ : HState) (hx : n ≤ x) (B : List ℕ) :
    Hd G I s mk r c u σ (Pre ++ x :: B) := by
  intro P' hP h1 h2
  have := h2 x (by simp); omega
theorem hd_relax (hsrc : SrcOK G I s mk r c u Q0) {Pre : List ℕ} {x : ℕ} (σ : HState)
    (hT : mk (codeL (Q0 ++ Pre ++ [x])) = 1 →
      Tgood I σ n (codeL (Q0 ++ Pre ++ [x])) x (costL I n (Q0 ++ Pre ++ [x]))) :
    Hd G I s mk r c u σ (Pre ++ [x]) := by
  intro P' hP h1 h2 h3 h4 y hy
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hy
  cases hy
  have hc : codeL (P' ++ (Pre ++ [x])) = codeL (Q0 ++ Pre ++ [x]) := by
    rw [rel_codeL hsrc hP, List.append_assoc]
  rw [hc] at h4 ⊢
  obtain ⟨t1, t2⟩ := hT h4
  refine ⟨t1, t2.trans ?_⟩
  rw [List.append_assoc, costL_append I n Q0 _ hsrc.1.2.1, costL_append I n P' _ hP.2.2]
  have := hsrc.2 P' hP
  linarith
end ctx5
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def extBody (t : ℕ) (inner : Stmt) : Stmt :=
  .seq (tbS 670 (630 + 10 * t) (641 + 10 * t) 671 672 673)
  (.seq (adjS 674 (631 + 10 * t) (641 + 10 * t))
  (.ite (.nle 670 600)
    (.ite (.nle 603 674)
      (.seq (pow2S 675 (641 + 10 * t) 676)
      (.seq (.nadd (640 + 10 * t) (630 + 10 * t) 675)
      (.seq (.nset 32 (632 + 10 * t) (641 + 10 * t))
      (.seq (.naddi (642 + 10 * t) (632 + 10 * t) 1)
      (.seq (.ncopy 680 (640 + 10 * t))
      (.seq (.ncopy 681 (641 + 10 * t))
      (.seq (.ncopy 682 (642 + 10 * t))
      (.seq relax inner))))))))
      .skip)
    .skip))
def extS : ℕ → ℕ → Stmt
  | 0, _ => .skip
  | k + 1, t => forLoop (641 + 10 * t) 0 (extBody t (extS k (t + 1)))
def ScrW (a : ℕ) : Prop := (670 ≤ a ∧ a < 700) ∨ (740 ≤ a ∧ a ≤ 743) ∨ (780 ≤ a ∧ a ≤ 786)
theorem relax_wrN : ∀ a ∈ wrN relax, ScrW a := by
  intro a ha
  simp only [relax, wr, copyQ, costArr, mulS, forLoop, wS, wrN, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, or_false] at ha
  unfold ScrW; omega
theorem relax_wrA : ∀ A ∈ wrA relax, A = 30 ∨ A = 31 ∨ A = 33 := by
  intro A hA
  simp only [relax, wr, copyQ, costArr, mulS, forLoop, wS, wrA, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, or_false] at hA
  omega
theorem relax_noEmit : noEmit relax := by
  simp [relax, wr, copyQ, costArr, mulS, forLoop, wS, noEmit]
theorem extBody_wrN (t : ℕ) (ht : t ≤ 2) (inner : Stmt) :
    ∀ a ∈ wrN (extBody t inner), (a = 640 + 10 * t ∨ a = 642 + 10 * t) ∨ ScrW a ∨ a ∈ wrN inner := by
  intro a ha
  simp only [extBody, tbS, adjS, pow2S, mulS, forLoop, wrN, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, or_false] at ha
  by_cases h1 : a ∈ wrN relax
  · exact Or.inr (Or.inl (relax_wrN a h1))
  by_cases h2 : a ∈ wrN inner
  · exact Or.inr (Or.inr h2)
  simp only [h1, h2, or_false] at ha
  unfold ScrW; omega
theorem extS_wrN : ∀ k t, k + t ≤ 3 → ∀ a ∈ wrN (extS k t), (640 + 10 * t ≤ a ∧ a < 670) ∨ ScrW a
  | 0, t, _ => by simp [extS, wrN]
  | k + 1, t, hkt => by
    intro a ha
    simp only [extS, forLoop, wrN, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at ha
    rcases ha with ha | ha | ha
    · left; omega
    · rcases extBody_wrN t (by omega) _ a ha with h | h | h
      · left; omega
      · right; exact h
      · rcases extS_wrN k (t + 1) (by omega) a h with h' | h'
        · left; omega
        · right; exact h'
    · left; omega
theorem extBody_wrA (t : ℕ) (inner : Stmt) :
    ∀ A ∈ wrA (extBody t inner), A = 30 ∨ A = 31 ∨ A = 32 ∨ A = 33 ∨ A ∈ wrA inner := by
  intro A hA
  simp only [extBody, tbS, adjS, pow2S, mulS, forLoop, wrA, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, or_false] at hA
  rcases hA with hA | hA | hA
  · omega
  · rcases relax_wrA A hA with h | h | h <;> omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr hA)))
theorem extS_wrA : ∀ k t, ∀ A ∈ wrA (extS k t), A = 30 ∨ A = 31 ∨ A = 32 ∨ A = 33
  | 0, t => by simp [extS, wrA]
  | k + 1, t => by
    intro A hA
    simp only [extS, forLoop, extBody, tbS, adjS, pow2S, mulS, wrA, List.mem_append,
      List.mem_cons, List.mem_nil_iff, List.nil_append, or_false] at hA
    rcases hA with hA | hA | hA
    · omega
    · rcases relax_wrA A hA with h | h | h <;> omega
    · exact extS_wrA k (t + 1) A hA
theorem extS_noEmit : ∀ k t, noEmit (extS k t)
  | 0, t => by simp [extS, noEmit]
  | k + 1, t => by
    simp only [extS, forLoop, extBody, tbS, adjS, pow2S, mulS, noEmit, true_and, and_true]
    exact ⟨relax_noEmit, extS_noEmit k (t + 1)⟩
theorem TabSame.setN {σ : HState} {a v : ℕ}
    (h : ∀ A i, (A = 30 ∨ A = 31 ∨ A = 33) → arrAddr A i ≠ a) : TabSame σ (σ.setN a v).tick := by
  intro A i hA; simp only [arr_def, tick_nat, setN_nat]; rw [if_neg (h A i hA)]
theorem TabSame.setN_small {σ : HState} {a v : ℕ} (ha : a < 1024) : TabSame σ (σ.setN a v).tick :=
  TabSame.setN (fun A i _ => arrAddr_ne_var ha)
theorem TabSame.tick (σ : HState) : TabSame σ σ.tick := fun _ _ _ => rfl
section ctx6
variable {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (mk : ℕ → ℕ) (Q0 : List ℕ)
def ConstOK' (σ : HState) : Prop :=
  σ.nat 0 = n ∧ σ.nat 600 = 0 ∧ σ.nat 603 = 1 ∧ ∀ i, σ.arr 16 i = mk i
def LevelOK (σ : HState) (t : ℕ) (Pre : List ℕ) : Prop :=
  σ.nat (630 + 10 * t) = codeL (Q0 ++ Pre) ∧ σ.nat (632 + 10 * t) = (Q0 ++ Pre).length ∧
  (∀ p < (Q0 ++ Pre).length, σ.arr 32 p = (Q0 ++ Pre).getD p 0) ∧
  GoodP G s (codeL (Q0 ++ Pre)) (σ.nat (631 + 10 * t)) (Q0 ++ Pre)
end ctx6
def ConstOK (n : ℕ) (mk : ℕ → ℕ) (σ : HState) : Prop :=
  σ.nat 0 = n ∧ σ.nat 600 = 0 ∧ σ.nat 603 = 1 ∧ ∀ i, σ.arr 16 i = mk i
def extBodyC (n : ℕ) : ℕ := relaxCost n + 9 * n + 30
theorem two_pow_le_Mb (n : ℕ) : 2 ^ n ≤ Mb n :=
  le_trans (Nat.le_succ _) (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (Mb_big n))
theorem sq_le_Mb (n : ℕ) : n * n + n + 1 ≤ Mb n :=
  le_trans (by nlinarith) (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Mb_big n))
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
set_option maxHeartbeats 2000000 in
theorem extBody_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ)
    (mk : ℕ → ℕ) (r c u : ℕ) (Q0 : List ℕ) (t : ℕ) (ht : t ≤ 2) (inner : Stmt) (E : ℕ)
    (Pre : List ℕ) (hsrc : SrcOK G (graphInput G w) s mk r c u Q0)
    (hin : ∀ x σ, x < n → ConstOK n mk σ → LevelOK G s Q0 σ (t + 1) (Pre ++ [x]) → Snd G s σ →
      ∃ σ', Exec (ctxOf G w) inner σ σ' ∧ Snd G s σ' ∧ Mono (graphInput G w) n σ σ' ∧
        DoneS G (graphInput G w) s mk r c u σ' (Pre ++ [x]) ∧
        (∀ p < (Q0 ++ Pre).length + 1, σ'.arr 32 p = σ.arr 32 p) ∧ σ'.clk ≤ σ.clk + E)
    (σ : HState) (j : ℕ) (hj : j < n) (hσj : σ.nat (641 + 10 * t) = j) (hc : ConstOK n mk σ)
    (hl : LevelOK G s Q0 σ t Pre) (hs : Snd G s σ) :
    ∃ σ', Exec (ctxOf G w) (extBody t inner) σ σ' ∧ Snd G s σ' ∧
      Mono (graphInput G w) n σ σ' ∧
      (∀ B, Hd G (graphInput G w) s mk r c u σ' (Pre ++ j :: B) ∨ (Pre ++ j :: B).length > 3) ∧
      (∀ p < (Q0 ++ Pre).length, σ'.arr 32 p = σ.arr 32 p) ∧
      σ'.clk ≤ σ.clk + extBodyC n + E := by
  obtain ⟨hc0, hc600, hc603, hc16⟩ := hc
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
  set I := graphInput G w
  set L := Q0 ++ Pre with hLdef
  have hM : (ctxOf G w).M = Mb n := rfl
  have hI : (ctxOf G w).I = I := rfl
  set v := σ.nat (631 + 10 * t)
  have hv : v < n := hl4.2.2.2.1 v (List.mem_of_getLast? hl4.2.1)
  have hLn : L.length ≤ n := GoodP_len hl4
  have hcb : codeL L + 1 ≤ 2 ^ n := codeL_le hl4.2.2.2.1
  have h2M := two_pow_le_Mb n
  have hsqM := sq_le_Mb n
  obtain ⟨σ1, e1, b1, m1⟩ := tbS_exec (ctx := ctxOf G w) 670 (630 + 10 * t) (641 + 10 * t) 671 672 673
    σ (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hl1, hM]; omega) (by rw [hσj, hM]; omega)
  rw [hl1, hσj] at b1
  have f1 : ∀ a, a < 670 ∨ 673 < a → σ1.nat a = σ.nat a := fun a ha => m1.1 a (by omega)
  obtain ⟨σ2, e2, b2, m2⟩ := adjS_exec (ctx := ctxOf G w) 674 (631 + 10 * t) (641 + 10 * t) σ1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [f1 _ (by omega), f1 _ (by omega), f1 _ (by omega), hc0, hσj, hM]; nlinarith)
    (by rw [f1 _ (by omega), hc0, hM]; omega)
    (fun q => le_trans (gi_nat_le G w q) (by rw [hM]; omega))
  rw [f1 _ (by omega), f1 _ (by omega), f1 _ (by omega), hc0, hσj, hI, gi_nat G w v j hv hj] at b2
  have f2 : ∀ a, a ≠ 674 → a ≠ 740 → a ≠ 741 → σ2.nat a = σ1.nat a := fun a h1 h2 h3 => m2.1 a (by omega)
  have T2 : TabSame σ σ2 := (TabSame.of_MOk m1 (fun a ha => by omega)).trans
    (TabSame.of_MOk m2 (fun a ha => by omega))
  have a32_2 : ∀ i, σ2.arr 32 i = σ.arr 32 i := fun i => by
    rw [m2.arr (fun a ha => by omega), m1.arr (fun a ha => by omega)]
  have c2 : σ2.clk ≤ σ.clk + 6 * n + 12 := by
    have := m1.2.2.2; have := m2.2.2.2; rw [hσj] at *
    rw [f1 _ (by omega), hc0] at this; omega
  have s2_670 : σ2.nat 670 = if (codeL L).testBit j then 1 else 0 := by
    rw [f2 _ (by norm_num) (by norm_num) (by norm_num)]; exact b1
  have s2_600 : σ2.nat 600 = 0 := by
    rw [f2 _ (by norm_num) (by norm_num) (by norm_num), f1 _ (by norm_num)]; exact hc600
  have s2_603 : σ2.nat 603 = 1 := by
    rw [f2 _ (by norm_num) (by norm_num) (by norm_num), f1 _ (by norm_num)]; exact hc603
  by_cases hb : (codeL L).testBit j = true
  · 
    have cf : ¬ (Cond.nle 670 600).eval σ2 := by simp [Cond.eval, s2_670, s2_600, hb]
    refine ⟨σ2.tick, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf
      (.skip _))), (T2.trans (TabSame.tick _)).snd hs, (T2.trans (TabSame.tick _)).mono I n,
      fun B => Or.inl (hd_bit hsrc _ hb B), fun p _ => a32_2 p, ?_⟩
    simp only [tick_clk]; unfold extBodyC; omega
  have hb' : (codeL L).testBit j = false := by simpa using hb
  have ct : (Cond.nle 670 600).eval σ2 := by simp [Cond.eval, s2_670, s2_600, hb']
  by_cases ha : nAdj G v j
  swap
  · have cf : ¬ (Cond.nle 603 674).eval σ2.tick := by simp [Cond.eval, s2_603, b2, ha]
    refine ⟨σ2.tick.tick, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct
      (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf (.skip _)))),
      ((T2.trans (TabSame.tick _)).trans (TabSame.tick _)).snd hs,
      ((T2.trans (TabSame.tick _)).trans (TabSame.tick _)).mono I n,
      fun B => Or.inl (hd_adj hsrc _ hl4.2.1 ha B), fun p _ => a32_2 p, ?_⟩
    simp only [tick_clk]; unfold extBodyC; omega
  have ca : (Cond.nle 603 674).eval σ2.tick := by simp [Cond.eval, s2_603, b2, ha]
  set σ3 := σ2.tick.tick
  have f3 : ∀ a, (a < 670 ∨ 674 < a) → a ≠ 740 → a ≠ 741 → σ3.nat a = σ.nat a := by
    intro a h1 h2 h3; simp only [σ3, tick_nat]
    rw [f2 _ (by omega) h2 h3, f1 _ (by omega)]
  obtain ⟨σ4, e4, b4, m4⟩ := pow2S_exec (ctx := ctxOf G w) 675 (641 + 10 * t) 676 σ3 (by norm_num)
    (by omega) (by norm_num) (by omega) (by norm_num) (by omega)
    (by rw [f3 _ (by omega) (by omega) (by omega), hσj, hM]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hj.le) h2M)
  rw [f3 _ (by omega) (by omega) (by omega), hσj] at b4
  have f4 : ∀ a, a ≠ 675 → a ≠ 676 → σ4.nat a = σ3.nat a := fun a h1 h2 => m4.1 a (by omega)
  have hjL : j ∉ L := by
    intro hm; rw [← testBit_codeL] at hm; rw [hm] at hb'; exact absurd hb' (by simp)
  have hcode : codeL (L ++ [j]) = codeL L + 2 ^ j := codeL_snoc hjL
  have hgood : GoodP G s (codeL L + 2 ^ j) j (L ++ [j]) := GoodP_snoc hl4 hb' ha
  have hcb2 : codeL L + 2 ^ j + 1 ≤ 2 ^ n := by rw [← hcode]; exact codeL_le hgood.2.2.2.1
  set σ5 := (σ4.setN (640 + 10 * t) (σ4.nat (630 + 10 * t) + σ4.nat 675)).tick
  have v4c : σ4.nat (630 + 10 * t) = codeL L := by
    rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hl1]
  have e5 : Exec (ctxOf G w) (.nadd (640 + 10 * t) (630 + 10 * t) 675) σ4 σ5 :=
    .nadd _ _ _ _ (by omega) (by omega) (by norm_num) (by rw [v4c, b4, hM]; omega)
  set σ6 := (σ5.setN (arrAddr 32 (σ5.nat (632 + 10 * t))) (σ5.nat (641 + 10 * t))).tick
  have e6 : Exec (ctxOf G w) (.nset 32 (632 + 10 * t) (641 + 10 * t)) σ5 σ6 :=
    .nset _ _ _ _ (by norm_num) (by omega) (by omega)
  have v5L : σ5.nat (632 + 10 * t) = L.length := by
    simp (disch := omega) only [σ5, tick_nat, setN_nat, if_neg]
    rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hl2]
  have v5j : σ5.nat (641 + 10 * t) = j := by
    simp (disch := omega) only [σ5, tick_nat, setN_nat, if_neg]
    rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hσj]
  set σ7 := (σ6.setN (642 + 10 * t) (σ6.nat (632 + 10 * t) + 1)).tick
  have v6L : σ6.nat (632 + 10 * t) = L.length := by
    simp only [σ6, tick_nat, setN_nat, small_eq_arrAddr (show 632 + 10 * t < 1024 by omega),
      if_false]; exact v5L
  have e7 : Exec (ctxOf G w) (.naddi (642 + 10 * t) (632 + 10 * t) 1) σ6 σ7 :=
    .naddi _ _ _ _ (by omega) (by omega) (by rw [v6L, hM]; omega)
  set σ8 := (σ7.setN 680 (σ7.nat (640 + 10 * t))).tick
  have e8 : Exec (ctxOf G w) (.ncopy 680 (640 + 10 * t)) σ7 σ8 := .ncopy _ _ _ (by norm_num) (by omega)
  set σ9 := (σ8.setN 681 (σ8.nat (641 + 10 * t))).tick
  have e9 : Exec (ctxOf G w) (.ncopy 681 (641 + 10 * t)) σ8 σ9 := .ncopy _ _ _ (by norm_num) (by omega)
  set σ10 := (σ9.setN 682 (σ9.nat (642 + 10 * t))).tick
  have e10 : Exec (ctxOf G w) (.ncopy 682 (642 + 10 * t)) σ9 σ10 := .ncopy _ _ _ (by norm_num) (by omega)
  have g5 : ∀ a, a < 1024 → a ≠ 640 + 10 * t → σ5.nat a = σ4.nat a := by
    intro a h1 h2; simp only [σ5, tick_nat, setN_nat, if_neg h2]
  have g10 : ∀ a, a < 1024 → a ≠ 640 + 10 * t → a ≠ 642 + 10 * t → a ≠ 680 → a ≠ 681 → a ≠ 682 →
      σ10.nat a = σ4.nat a := by
    intro a h1 h2 h3 h4 h5 h6
    simp only [σ10, σ9, σ8, σ7, σ6, tick_nat, setN_nat, if_neg h6, if_neg h5, if_neg h4, if_neg h3,
      small_eq_arrAddr h1, if_false]
    exact g5 a h1 h2
  have v10_c : σ10.nat (640 + 10 * t) = codeL L + 2 ^ j := by
    simp (disch := omega) only [σ10, σ9, σ8, σ7, σ6, tick_nat, setN_nat, if_neg,
      small_eq_arrAddr (show 640 + 10 * t < 1024 by omega), if_false]
    simp only [σ5, tick_nat, setN_nat, if_pos rfl, v4c, b4, if_true, ↓reduceIte]
  have v10_v : σ10.nat (641 + 10 * t) = j := by
    rw [g10 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hσj]
  have v10_L : σ10.nat (642 + 10 * t) = L.length + 1 := by
    simp (disch := omega) only [σ10, σ9, σ8, σ7, tick_nat, setN_nat, if_neg, if_pos, if_true,
      ↓reduceIte, v6L]
  have v10_680 : σ10.nat 680 = codeL L + 2 ^ j := by
    simp (disch := omega) only [σ10, σ9, σ8, tick_nat, setN_nat, if_neg, if_pos, if_true]
    simp (disch := omega) only [σ7, σ6, tick_nat, setN_nat, if_neg,
      small_eq_arrAddr (show 640 + 10 * t < 1024 by omega), if_false]
    simp only [σ5, tick_nat, setN_nat, if_pos rfl, v4c, b4, if_true, ↓reduceIte]
  have v10_681 : σ10.nat 681 = j := by
    simp (disch := omega) only [σ10, σ9, tick_nat, setN_nat, if_neg, if_pos, if_true]
    simp (disch := omega) only [σ8, σ7, σ6, tick_nat, setN_nat, if_neg,
      small_eq_arrAddr (show 641 + 10 * t < 1024 by omega), if_false]
    exact v5j
  have v10_682 : σ10.nat 682 = L.length + 1 := by
    simp (disch := omega) only [σ10, tick_nat, setN_nat, if_pos, if_true]
    simp (disch := omega) only [σ9, σ8, σ7, tick_nat, setN_nat, if_neg, if_pos, if_true, v6L]
  have v10_0 : σ10.nat 0 = n := by
    rw [g10 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hc0]
  have v10_603 : σ10.nat 603 = 1 := by
    rw [g10 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hc603]
  have v10_600 : σ10.nat 600 = 0 := by
    rw [g10 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega), hc600]
  have T4 : TabSame σ σ4 := ((T2.trans (TabSame.tick _)).trans (TabSame.tick _)).trans
    (TabSame.of_MOk m4 (fun a ha => by omega))
  have a32_4 : ∀ i, σ4.arr 32 i = σ.arr 32 i := fun i => by
    rw [m4.arr (fun a ha => by omega)]; exact a32_2 i
  have a10 : ∀ A i, A < 64 → σ10.arr A i = if A = 32 ∧ i = L.length then j else σ4.arr A i := by
    intro A i hA
    simp only [σ10, σ9, σ8, σ7, σ6, arr_def, tick_nat, setN_nat,
      arrAddr_eq_small (show 682 < 1024 by norm_num), arrAddr_eq_small (show 681 < 1024 by norm_num),
      arrAddr_eq_small (show 680 < 1024 by norm_num),
      arrAddr_eq_small (show 642 + 10 * t < 1024 by omega), if_false, v5L, v5j,
      arrAddr_eq_arrAddr hA (show 32 < 64 by norm_num)]
    simp only [σ5, tick_nat, setN_nat, arrAddr_eq_small (show 640 + 10 * t < 1024 by omega),
      if_false]
  have T10 : TabSame σ σ10 := T4.trans (fun A i hA => by
    rw [a10 A i (by omega)]; rw [if_neg (by omega)])
  have hQ10 : ∀ p < (L ++ [j]).length, σ10.arr 32 p = (L ++ [j]).getD p 0 := by
    intro p hp
    rw [a10 32 p (by norm_num)]
    rw [List.length_append, List.length_singleton] at hp
    by_cases hpL : p = L.length
    · rw [if_pos ⟨rfl, hpL⟩, hpL, getD_append_r _ _ _ le_rfl, Nat.sub_self]; rfl
    · rw [if_neg (fun h => hpL h.2), a32_4, hl3 p (by omega)]
      exact (getD_append_l L [j] p (by omega)).symm
  obtain ⟨σ11, e11, s11, mo11, tg11, c11⟩ := relax_exec G w s σ10 (L ++ [j]) (codeL L + 2 ^ j) j
    v10_0 v10_603 v10_680 v10_681 (by rw [v10_682]; simp) hQ10 hgood (T10.snd hs)
  have r11 : ∀ a, a < 1024 → ¬ ScrW a → σ11.nat a = σ10.nat a := fun a h1 h2 =>
    frame_nat e11 h1 (fun hm => h2 (relax_wrN a hm))
  have r11a : ∀ A, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 33 → ∀ i, σ11.arr A i = σ10.arr A i := by
    intro A hA h1 h2 h3 i
    apply frame_arr e11 hA (fun a ha => by have := relax_wrN a ha; unfold ScrW at this; omega)
    intro B hB; rcases relax_wrA B hB with h | h | h <;> omega
  have hc11 : ConstOK n mk σ11 := by
    refine ⟨by rw [r11 0 (by norm_num) (by unfold ScrW; omega)]; exact v10_0,
      by rw [r11 600 (by norm_num) (by unfold ScrW; omega)]; exact v10_600,
      by rw [r11 603 (by norm_num) (by unfold ScrW; omega)]; exact v10_603, fun i => ?_⟩
    rw [r11a 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a10 16 i (by norm_num),
      if_neg (by omega)]
    rw [m4.arr (fun a ha => by omega), show σ3.arr 16 i = σ2.arr 16 i from rfl,
      m2.arr (fun a ha => by omega), m1.arr (fun a ha => by omega)]
    exact hc16 i
  have hl11 : LevelOK G s Q0 σ11 (t + 1) (Pre ++ [j]) := by
    unfold LevelOK
    rw [show 630 + 10 * (t + 1) = 640 + 10 * t by ring, show 632 + 10 * (t + 1) = 642 + 10 * t by ring,
      show 631 + 10 * (t + 1) = 641 + 10 * t by ring, ← List.append_assoc]
    rw [r11 _ (by omega) (by unfold ScrW; omega), r11 _ (by omega) (by unfold ScrW; omega),
      r11 _ (by omega) (by unfold ScrW; omega), v10_c, v10_L, v10_v, ← hcode]
    refine ⟨rfl, by simp only [List.length_append, List.length_singleton, L],
      fun p hp => ?_, by rw [hcode]; exact hgood⟩
    rw [r11a 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact hQ10 p hp
  obtain ⟨σ12, e12, s12, mo12, d12, a12, c12⟩ := hin j σ11 hj hc11 hl11 s11
  refine ⟨σ12, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct
    (.iteT _ _ _ _ _ (by simp [Cond.wf]) ca (.seq _ _ _ _ _ e4 (.seq _ _ _ _ _ e5
      (.seq _ _ _ _ _ e6 (.seq _ _ _ _ _ e7 (.seq _ _ _ _ _ e8 (.seq _ _ _ _ _ e9
        (.seq _ _ _ _ _ e10 (.seq _ _ _ _ _ e11 e12))))))))))), s12,
    ((T10.mono I n).trans mo11).trans mo12, ?_, ?_, ?_⟩
  · intro B
    by_cases hB : B = []
    · subst hB; left
      apply hd_relax hsrc
      intro hmk
      have hmk' : σ10.arr 16 (codeL L + 2 ^ j) = 1 := by
        rw [← hcode]
        have := hc11.2.2.2 (codeL (L ++ [j]))
        rw [r11a 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at this
        rw [this]; exact hmk
      have := tg11 hmk'
      rw [← hcode] at this
      exact this.mono mo12 hj
    · by_cases hlen : (Pre ++ j :: B).length > 3
      · right; exact hlen
      · left
        have := d12 B hB (by simp at hlen ⊢; omega)
        simpa [List.append_assoc] using this
  · intro p hp
    rw [a12 p (by omega), r11a 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      a10 32 p (by norm_num), if_neg (by omega), a32_4]
  · have c4 := m4.2.2.2
    rw [f3 _ (by omega) (by omega) (by omega), hσj] at c4
    have : σ10.clk = σ4.clk + 6 := by simp [σ10, σ9, σ8, σ7, σ6, σ5]
    have : σ3.clk = σ2.clk + 2 := rfl
    unfold extBodyC; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def extCost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => 2 + n * (extBodyC n + extCost k n + 2)
theorem extBody_frame {ctx : Ctx} {t : ℕ} (ht : t ≤ 2) {k : ℕ} (hk : k + t + 1 ≤ 3) {σ σ' : HState}
    (h : Exec ctx (extBody t (extS k (t + 1))) σ σ') :
    (∀ a, a < 640 + 10 * t ∨ a = 641 + 10 * t → σ'.nat a = σ.nat a) ∧
    (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → σ'.arr A i = σ.arr A i) := by
  have hw : ∀ a ∈ wrN (extBody t (extS k (t + 1))), 640 + 10 * t ≤ a ∧ a ≠ 641 + 10 * t ∧ a < 1024 := by
    intro a ha
    rcases extBody_wrN t ht _ a ha with h1 | h1 | h1
    · omega
    · unfold ScrW at h1; omega
    · rcases extS_wrN k (t + 1) (by omega) a h1 with h2 | h2
      · omega
      · unfold ScrW at h2; omega
  have hA : ∀ A ∈ wrA (extBody t (extS k (t + 1))), A = 30 ∨ A = 31 ∨ A = 32 ∨ A = 33 := by
    intro A hA
    rcases extBody_wrA t _ A hA with h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact extS_wrA k (t + 1) A h1
  refine ⟨fun a ha => ?_, fun A i hA0 h1 h2 h3 h4 => ?_⟩
  · by_cases hs : a < 1024
    · exact frame_nat h hs (fun hm => by have := hw a hm; omega)
    · omega
  · apply frame_arr h hA0 (fun a ha => (hw a ha).2.2)
    intro B hB; rcases hA B hB with e | e | e | e <;> omega
theorem extS_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ)
    (mk : ℕ → ℕ) (r c u : ℕ) (Q0 : List ℕ) (hsrc : SrcOK G (graphInput G w) s mk r c u Q0) :
    ∀ k t, k + t = 3 → ∀ Pre : List ℕ, Pre.length = t → ∀ σ : HState, ConstOK n mk σ →
      LevelOK G s Q0 σ t Pre → Snd G s σ →
      ∃ σ', Exec (ctxOf G w) (extS k t) σ σ' ∧ Snd G s σ' ∧ Mono (graphInput G w) n σ σ' ∧
        DoneS G (graphInput G w) s mk r c u σ' Pre ∧
        (∀ p < (Q0 ++ Pre).length, σ'.arr 32 p = σ.arr 32 p) ∧ σ'.clk ≤ σ.clk + extCost k n
  | 0, t, hkt, Pre, hPre, σ, hc, hl, hs => by
    refine ⟨σ, .skip σ, hs, Mono.refl _ _ _, fun B hB hlen => ?_, fun _ _ => rfl, by simp [extCost]⟩
    exfalso
    have : B.length ≠ 0 := fun h => hB (List.eq_nil_of_length_eq_zero h)
    simp at hlen; omega
  | k + 1, t, hkt, Pre, hPre, σ, hc, hl, hs => by
    set I := graphInput G w
    have ht : t ≤ 2 := by omega
    have hM : (ctxOf G w).M = Mb n := rfl
    have hnM : n ≤ Mb n := le_trans (by omega) (sq_le_Mb n)
    set Bc := extBodyC n + extCost k n + 2
    obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctxOf G w) (i := 641 + 10 * t) (hi := 0)
      (body := extBody t (extS k (t + 1))) n
      (fun j τ => τ.nat (641 + 10 * t) = j ∧ τ.nat 0 = n ∧ ConstOK n mk τ ∧
        LevelOK G s Q0 τ t Pre ∧ Snd G s τ ∧ Mono I n σ τ ∧
        (∀ x < j, ∀ B, Hd G I s mk r c u τ (Pre ++ x :: B) ∨ (Pre ++ x :: B).length > 3) ∧
        (∀ p < (Q0 ++ Pre).length, τ.arr 32 p = σ.arr 32 p) ∧ τ.clk ≤ σ.clk + 1 + j * Bc)
      σ (by omega) (by norm_num) (by rw [hM]; exact hnM)
      (by
        have T0 : TabSame σ (σ.setN (641 + 10 * t) 0).tick := TabSame.setN_small (by omega)
        have g : ∀ a, a ≠ 641 + 10 * t → (σ.setN (641 + 10 * t) 0).tick.nat a = σ.nat a :=
          fun a ha => by simp [ha]
        have ga : ∀ A i, (σ.setN (641 + 10 * t) 0).tick.arr A i = σ.arr A i :=
          fun A i => by simp only [arr_def]; exact g _ (arrAddr_ne_var (by omega))
        obtain ⟨hc0, hc600, hc603, hc16⟩ := hc
        obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
        refine ⟨by simp, by rw [g 0 (by omega)]; exact hc0,
          ⟨by rw [g 0 (by omega)]; exact hc0, by rw [g 600 (by omega)]; exact hc600,
            by rw [g 603 (by omega)]; exact hc603, fun i => by rw [ga]; exact hc16 i⟩,
          ⟨by rw [g _ (by omega)]; exact hl1, by rw [g _ (by omega)]; exact hl2,
            fun p hp => by rw [ga]; exact hl3 p hp, by rw [g _ (by omega)]; exact hl4⟩,
          T0.snd hs, T0.mono I n, fun x hx => absurd hx (by omega), fun p _ => ga _ _, by simp⟩)
      (fun j τ h => ⟨h.1, h.2.1⟩)
      (by
        intro j hj τ ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
        have hin : ∀ x σ₁, x < n → ConstOK n mk σ₁ → LevelOK G s Q0 σ₁ (t + 1) (Pre ++ [x]) →
            Snd G s σ₁ → ∃ σ', Exec (ctxOf G w) (extS k (t + 1)) σ₁ σ' ∧ Snd G s σ' ∧
              Mono I n σ₁ σ' ∧ DoneS G I s mk r c u σ' (Pre ++ [x]) ∧
              (∀ p < (Q0 ++ Pre).length + 1, σ'.arr 32 p = σ₁.arr 32 p) ∧
              σ'.clk ≤ σ₁.clk + extCost k n := by
          intro x σ₁ hx h1 h2 h3
          obtain ⟨σ', e', a1, a2, a3, a4, a5⟩ :=
            extS_spec G w s mk r c u Q0 hsrc k (t + 1) (by omega) (Pre ++ [x]) (by simp [hPre]) σ₁
              h1 h2 h3
          refine ⟨σ', e', a1, a2, a3, fun p hp => a4 p (by simp at hp ⊢; omega), a5⟩
        obtain ⟨τ', e', b1, b2, b3, b4, b5⟩ := extBody_spec G w s mk r c u Q0 t ht
          (extS k (t + 1)) (extCost k n) Pre hsrc hin τ.tick j hj k1 k3 k4 k5
        obtain ⟨fn, fa⟩ := extBody_frame ht (show k + t + 1 ≤ 3 by omega) e'
        refine ⟨τ', e', by rw [fn _ (Or.inr rfl)]; exact k1, ?_⟩
        set τ'' := (τ'.setN (641 + 10 * t) (j + 1)).tick
        have T'' : TabSame τ' τ'' := TabSame.setN_small (by omega)
        have g : ∀ a, a ≠ 641 + 10 * t → τ''.nat a = τ'.nat a := fun a ha => by simp [τ'', ha]
        have ga : ∀ A i, τ''.arr A i = τ'.arr A i :=
          fun A i => by simp only [arr_def]; exact g _ (arrAddr_ne_var (by omega))
        obtain ⟨hc0, hc600, hc603, hc16⟩ := k3
        obtain ⟨hl1, hl2, hl3, hl4⟩ := k4
        have fn' : ∀ a, a < 640 + 10 * t → τ''.nat a = τ.nat a := fun a ha => by
          rw [g a (by omega), fn a (Or.inl ha)]; rfl
        refine ⟨by simp [τ''], by rw [fn' 0 (by omega)]; exact hc0,
          ⟨by rw [fn' 0 (by omega)]; exact hc0, by rw [fn' 600 (by omega)]; exact hc600,
            by rw [fn' 603 (by omega)]; exact hc603, fun i => ?_⟩,
          ⟨by rw [fn' _ (by omega)]; exact hl1, by rw [fn' _ (by omega)]; exact hl2,
            fun p hp => ?_, by rw [fn' _ (by omega)]; exact hl4⟩,
          T''.snd b1, (k6.trans ((TabSame.tick τ).mono I n |>.trans b2)).trans (T''.mono I n),
          fun x hx B => ?_, fun p hp => ?_, ?_⟩
        · rw [ga, fa 16 i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
          exact hc16 i
        · rw [ga, b4 p hp]; exact hl3 p hp
        · by_cases hxj : x = j
          · subst hxj
            rcases b3 B with h | h
            · exact Or.inl (h.mono (T''.mono I n))
            · exact Or.inr h
          · rcases k7 x (by omega) B with h | h
            · exact Or.inl ((h.mono ((TabSame.tick τ).mono I n |>.trans b2)).mono (T''.mono I n))
            · exact Or.inr h
        · rw [ga, b4 p hp]; exact k8 p hp
        · simp only [τ'', tick_clk, setN_clk]
          have : τ.tick.clk = τ.clk + 1 := rfl
          have h2 : (j + 1) * Bc = j * Bc + Bc := by ring
          rw [h2]; omega)
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hτ
    refine ⟨τ.tick, e, (TabSame.tick τ).snd k5, k6.trans ((TabSame.tick τ).mono I n),
      fun B hB hlen => ?_, fun p hp => k8 p hp, ?_⟩
    · obtain ⟨x, B', rfl⟩ := List.exists_cons_of_ne_nil hB
      by_cases hx : x < n
      · rcases k7 x hx B' with h | h
        · exact h.mono ((TabSame.tick τ).mono I n)
        · exact absurd hlen (by omega)
      · exact hd_big _ (by omega) B'
    · simp only [tick_clk, extCost]
      have : n * (extBodyC n + extCost k n + 2) = n * Bc := rfl
      omega
end PTSP.P5

end


