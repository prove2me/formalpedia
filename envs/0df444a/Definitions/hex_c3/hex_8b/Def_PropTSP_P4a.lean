-- Prove2me | Definitions.hex_c3.hex_8b.Def_PropTSP_P4a
-- name    : PropTSP_P4a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:09:48.842044+00:00
-- url     : https://prove2.me/theorems/c38bb5bd-4706-4c93-adf4-cb1bc83bd738
-- title:
--   Proportional TSP: enumeration phase, part 1
-- statement:
--   First part of the verified HL implementation of the enumeration phase (phase 4) of the algorithm for Theorem 1.1 of Fang–Guo–Lu–Yao. It contains generic loop and frame rules for HL, arithmetic macros (powers of 2, 3 and 4, bit tests) with their specifications, and the specifications of the colouring, subset-coding and insertion routines that mark the generated vertex sets.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_85.hex_11.Def_PropTSP_Base
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState
@[simp] theorem arrAddr_eq_small {A i x : ℕ} (hx : x < 1024) : (arrAddr A i = x) = False := by
  apply propext; constructor
  · intro h; unfold arrAddr at h; omega
  · intro h; exact h.elim
@[simp] theorem small_eq_arrAddr {A i x : ℕ} (hx : x < 1024) : (x = arrAddr A i) = False := by
  apply propext; constructor
  · intro h; unfold arrAddr at h; omega
  · intro h; exact h.elim
@[simp] theorem arrAddr_eq_arrAddr {A A' i i' : ℕ} (hA : A < 64) (hA' : A' < 64) :
    (arrAddr A i = arrAddr A' i') = (A = A' ∧ i = i') := by
  apply propext; unfold arrAddr; omega
def FrL (l : List ℕ) (σ σ' : HState) : Prop := ∀ a, a ∉ l → σ'.nat a = σ.nat a
theorem FrL.refl (l : List ℕ) (σ : HState) : FrL l σ σ := fun _ _ => rfl
theorem FrL.trans {l : List ℕ} {σ₁ σ₂ σ₃ : HState} (h₁ : FrL l σ₁ σ₂) (h₂ : FrL l σ₂ σ₃) :
    FrL l σ₁ σ₃ := fun a ha => (h₂ a ha).trans (h₁ a ha)
theorem FrL.mono {l l' : List ℕ} {σ₁ σ₂ : HState} (h : FrL l σ₁ σ₂) (hs : ∀ a ∈ l, a ∈ l') :
    FrL l' σ₁ σ₂ := fun a ha => h a (fun h' => ha (hs a h'))
theorem HT.bind {ctx : Ctx} {P R : HState → Prop} {s t : Stmt} {Q : HState → HState → Prop}
    (h₁ : ∀ σ₀, P σ₀ → HT ctx (fun σ => σ = σ₀) s (Q σ₀))
    (h₂ : ∀ σ₀, P σ₀ → HT ctx (Q σ₀) t R) : HT ctx P (.seq s t) R := by
  intro σ hσ
  obtain ⟨σ₁, e₁, q₁⟩ := h₁ σ hσ σ rfl
  obtain ⟨σ₂, e₂, q₂⟩ := h₂ σ hσ σ₁ q₁
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q₂⟩
theorem HT.of_spec {ctx : Ctx} {P Q : HState → Prop} {s : Stmt}
    (h : ∀ σ₀, P σ₀ → HT ctx (fun σ => σ = σ₀) s Q) : HT ctx P s Q := by
  intro σ hσ; exact h σ hσ σ rfl
def forUp (i hi : ℕ) (body : Stmt) : Stmt :=
  .seq (.nconst i 0) (.loop (.nlt i hi) (.seq body (.naddi i i 1)))
theorem ht_forUp {ctx : Ctx} {i hi : ℕ} {body : Stmt} {P Q : HState → Prop} (N : ℕ)
    (Inv : ℕ → HState → Prop)
    (hi1 : i < 1000) (hh1 : hi < 1000) (hne : i ≠ hi) (hN : N ≤ ctx.M)
    (hinit : ∀ σ, P σ → σ.nat hi = N ∧ Inv 0 (σ.setN i 0).tick)
    (hbody : ∀ j < N, HT ctx (fun σ => ∃ τ, Inv j τ ∧ τ.nat i = j ∧ τ.nat hi = N ∧ σ = τ.tick) body
      (fun σ => σ.nat i = j ∧ σ.nat hi = N ∧ Inv (j + 1) (σ.setN i (j + 1)).tick))
    (hfin : ∀ τ, Inv N τ → τ.nat i = N → τ.nat hi = N → Q τ.tick) :
    HT ctx P (forUp i hi body) Q := by
  intro σ hσ
  obtain ⟨hhi, h0⟩ := hinit σ hσ
  have hloop := HT.loop (ctx := ctx) (c := .nlt i hi) (s := .seq body (.naddi i i 1))
    (Inv := fun τ => ∃ j ≤ N, Inv j τ ∧ τ.nat i = j ∧ τ.nat hi = N)
    (fun τ => N - τ.nat i) ⟨hi1, hh1⟩ (by
      rintro τ ⟨j, hjN, hI, hij, hhiN⟩ hc
      simp only [Cond.eval, hij, hhiN] at hc
      intro σ hσ
      obtain ⟨σ₁, e₁, q₁, q₂, q₃⟩ := hbody j hc σ ⟨τ, hI, hij, hhiN, hσ⟩
      refine ⟨_, .seq _ _ _ _ _ e₁ (.naddi σ₁ i i 1 hi1 hi1 (by rw [q₁]; omega)), ?_⟩
      refine ⟨⟨j + 1, hc, by rw [q₁]; exact q₃, ?_, ?_⟩, ?_⟩
      · simp [q₁]
      · simp [Ne.symm hne, q₂]
      · simp [q₁, hij]; omega)
  have hσ0 : (fun τ => ∃ j ≤ N, Inv j τ ∧ τ.nat i = j ∧ τ.nat hi = N) (σ.setN i 0).tick :=
    ⟨0, Nat.zero_le _, h0, by simp, by simp [Ne.symm hne, hhi]⟩
  obtain ⟨σ', e', τ, ⟨j, hjN, hI, hij, hhiN⟩, hnc, rfl⟩ := hloop _ hσ0
  simp only [Cond.eval, hij, hhiN, not_lt] at hnc
  have hjN' : j = N := le_antisymm hjN hnc
  subst hjN'
  exact ⟨_, .seq _ _ _ _ _ (.nconst σ i 0 hi1 (Nat.zero_le _)) e', hfin τ hI hij hhiN⟩
def pow2 (x e t : ℕ) : Stmt := .seq (.nconst x 1) (forUp t e (.nadd x x x))
def pow4 (x e t : ℕ) : Stmt := .seq (.nconst x 1) (forUp t e (.seq (.nadd x x x) (.nadd x x x)))
def pow3 (x e t y : ℕ) : Stmt := .seq (.nconst x 1) (forUp t e (.seq (.nadd y x x) (.nadd x y x)))
theorem pow2_spec {ctx : Ctx} {x e t : ℕ} (hx : x < 1000) (he : e < 1000) (ht : t < 1000)
    (hxe : x ≠ e) (hxt : x ≠ t) (hte : t ≠ e) (σ₀ : HState) (hM : 2 ^ (σ₀.nat e + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) (pow2 x e t) (fun σ => σ.nat x = 2 ^ σ₀.nat e ∧ FrL [x, t] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * σ₀.nat e + 3 ∧ σ.out = σ₀.out) := by
  have hM1 : 1 ≤ ctx.M := le_trans (Nat.one_le_two_pow) hM
  have hNM : σ₀.nat e ≤ ctx.M := le_trans (le_of_lt (Nat.lt_two_pow_self.trans
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))) hM
  unfold pow2
  refine HT.bind (Q := fun σ₀ σ => σ = (σ₀.setN x 1).tick)
    (fun σ₀' h => ?_) (fun σ₀' h => ?_)
  · subst σ₀'; intro σ hσ; subst hσ; exact ⟨_, .nconst _ _ _ hx hM1, rfl⟩
  · subst σ₀'
    refine ht_forUp (σ₀.nat e)
      (fun j τ => τ.nat x = 2 ^ j ∧ FrL [x, t] σ₀ τ ∧ τ.clk = σ₀.clk + 2 + 3 * j ∧ τ.out = σ₀.out)
      ht he hte hNM ?_ ?_ ?_
    · rintro σ rfl
      refine ⟨by simp [Ne.symm hxe], ?_, ?_, ?_, ?_⟩
      · simp [hxt, Ne.symm hxt]
      · intro a ha; simp at ha; simp [ha.1, ha.2]
      · simp
      · simp
    · intro j hj
      intro σ ⟨τ, ⟨h1, h2, h3, h4⟩, hτi, hτe, hσ⟩
      subst hσ
      have hb : τ.nat x + τ.nat x ≤ ctx.M := by
        rw [h1, ← two_mul, ← pow_succ']
        exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM
      refine ⟨_, .nadd _ x x x hx hx hx hb, ?_⟩
      refine ⟨by simp [Ne.symm hxt, hτi], by simp [Ne.symm hxe, hτe], ?_, ?_, ?_, ?_⟩
      · simp [hxt, Ne.symm hxt, h1, pow_succ]; ring
      · intro a ha; simp at ha; simp [ha.1, ha.2]; exact h2 a (by simp [ha.1, ha.2])
      · simp [h3]; ring
      · simp [h4]
    · rintro τ ⟨h1, h2, h3, h4⟩ _ _
      refine ⟨by simpa using h1, fun a ha => h2 a ha, by simp [h3]; omega, by simp [h4]⟩
theorem pow4_spec {ctx : Ctx} {x e t : ℕ} (hx : x < 1000) (he : e < 1000) (ht : t < 1000)
    (hxe : x ≠ e) (hxt : x ≠ t) (hte : t ≠ e) (σ₀ : HState) (hM : 4 ^ (σ₀.nat e + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) (pow4 x e t) (fun σ => σ.nat x = 4 ^ σ₀.nat e ∧ FrL [x, t] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 4 * σ₀.nat e + 3 ∧ σ.out = σ₀.out) := by
  have hM1 : 1 ≤ ctx.M := le_trans (Nat.one_le_pow _ _ (by norm_num)) hM
  have hNM : σ₀.nat e ≤ ctx.M := le_trans (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (le_trans (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ _))))) hM
  unfold pow4
  refine HT.bind (Q := fun σ₀ σ => σ = (σ₀.setN x 1).tick)
    (fun σ₀' h => ?_) (fun σ₀' h => ?_)
  · subst σ₀'; intro σ hσ; subst hσ; exact ⟨_, .nconst _ _ _ hx hM1, rfl⟩
  · subst σ₀'
    refine ht_forUp (σ₀.nat e)
      (fun j τ => τ.nat x = 4 ^ j ∧ FrL [x, t] σ₀ τ ∧ τ.clk = σ₀.clk + 2 + 4 * j ∧ τ.out = σ₀.out)
      ht he hte hNM ?_ ?_ ?_
    · rintro σ rfl
      refine ⟨by simp [Ne.symm hxe], ?_, ?_, ?_, ?_⟩
      · simp [hxt]
      · intro a ha; simp at ha; simp [ha.1, ha.2]
      · simp
      · simp
    · intro j hj σ ⟨τ, ⟨h1, h2, h3, h4⟩, hτi, hτe, hσ⟩
      subst hσ
      have hp : 4 ^ j * 4 ≤ ctx.M := by
        rw [← pow_succ]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM
      have hb : τ.nat x + τ.nat x ≤ ctx.M := by rw [h1]; omega
      refine ⟨_, .seq _ _ _ _ _ (.nadd _ x x x hx hx hx hb) (.nadd _ x x x hx hx hx ?_), ?_⟩
      · simp [h1]; omega
      refine ⟨by simp [Ne.symm hxt, hτi], by simp [Ne.symm hxe, hτe], ?_, ?_, ?_, ?_⟩
      · simp [hxt, h1, pow_succ]; ring
      · intro a ha; simp at ha; simp [ha.1, ha.2]; exact h2 a (by simp [ha.1, ha.2])
      · simp [h3]; ring
      · simp [h4]
    · rintro τ ⟨h1, h2, h3, h4⟩ _ _
      refine ⟨by simpa using h1, fun a ha => h2 a ha, by simp [h3]; omega, by simp [h4]⟩
theorem pow3_spec {ctx : Ctx} {x e t y : ℕ} (hx : x < 1000) (he : e < 1000) (ht : t < 1000)
    (hy : y < 1000) (hxe : x ≠ e) (hxt : x ≠ t) (hte : t ≠ e) (hyx : y ≠ x) (hye : y ≠ e)
    (hyt : y ≠ t) (σ₀ : HState) (hM : 3 ^ (σ₀.nat e + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) (pow3 x e t y) (fun σ => σ.nat x = 3 ^ σ₀.nat e ∧ FrL [x, t, y] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 4 * σ₀.nat e + 3 ∧ σ.out = σ₀.out) := by
  have hM1 : 1 ≤ ctx.M := le_trans (Nat.one_le_pow _ _ (by norm_num)) hM
  have hNM : σ₀.nat e ≤ ctx.M := le_trans (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (le_trans (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ _))))) hM
  unfold pow3
  refine HT.bind (Q := fun σ₀ σ => σ = (σ₀.setN x 1).tick)
    (fun σ₀' h => ?_) (fun σ₀' h => ?_)
  · subst σ₀'; intro σ hσ; subst hσ; exact ⟨_, .nconst _ _ _ hx hM1, rfl⟩
  · subst σ₀'
    refine ht_forUp (σ₀.nat e)
      (fun j τ => τ.nat x = 3 ^ j ∧ FrL [x, t, y] σ₀ τ ∧ τ.clk = σ₀.clk + 2 + 4 * j ∧
        τ.out = σ₀.out)
      ht he hte hNM ?_ ?_ ?_
    · rintro σ rfl
      refine ⟨by simp [Ne.symm hxe], ?_, ?_, ?_, ?_⟩
      · simp [hxt]
      · intro a ha; simp at ha; simp [ha.1, ha.2.1]
      · simp
      · simp
    · intro j hj σ ⟨τ, ⟨h1, h2, h3, h4⟩, hτi, hτe, hσ⟩
      subst hσ
      have hp : 3 ^ j * 3 ≤ ctx.M := by
        rw [← pow_succ]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM
      have hb : τ.nat x + τ.nat x ≤ ctx.M := by rw [h1]; omega
      refine ⟨_, .seq _ _ _ _ _ (.nadd _ y x x hy hx hx hb) (.nadd _ x y x hx hy hx ?_), ?_⟩
      · simp [h1, hyx, Ne.symm hyx]; omega
      refine ⟨by simp [Ne.symm hxt, hτi, hyt, Ne.symm hyt], by
          simp [Ne.symm hxe, hτe, Ne.symm hye], ?_, ?_, ?_, ?_⟩
      · simp [hxt, h1, pow_succ, hyx, Ne.symm hyx]; ring
      · intro a ha; simp at ha; simp [ha.1, ha.2.1, ha.2.2]; exact h2 a (by simp [ha.1, ha.2])
      · simp [h3]; ring
      · simp [h4]
    · rintro τ ⟨h1, h2, h3, h4⟩ _ _
      refine ⟨by simpa using h1, fun a ha => h2 a ha, by simp [h3]; omega, by simp [h4]⟩
def tbit (x mm r t c : ℕ) : Stmt :=
  .seq (.ncopy t mm) (.seq (forUp c r (.nhalf t t))
    (.seq (.nhalf x t) (.seq (.nadd x x x) (.nsub x t x))))
theorem tbit_spec {ctx : Ctx} {x mm r t c : ℕ} (hx : x < 1000) (hm : mm < 1000) (hr : r < 1000)
    (ht : t < 1000) (hc : c < 1000) (hxt : x ≠ t) (hxc : x ≠ c) (htc : t ≠ c) (htr : t ≠ r)
    (hcr : c ≠ r) (σ₀ : HState) (hM : σ₀.nat mm ≤ ctx.M) (hrM : σ₀.nat r ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) (tbit x mm r t c) (fun σ =>
      σ.nat x = σ₀.nat mm / 2 ^ σ₀.nat r % 2 ∧ FrL [x, t, c] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * σ₀.nat r + 7 ∧ σ.out = σ₀.out) := by
  unfold tbit
  refine HT.bind (Q := fun σ₀ σ => σ = (σ₀.setN t (σ₀.nat mm)).tick)
    (fun σ₀' h => ?_) (fun σ₀' h => ?_)
  · subst σ₀'; intro σ hσ; subst hσ; exact ⟨_, .ncopy _ _ _ ht hm, rfl⟩
  · subst σ₀'
    refine HT.bind (Q := fun _ σ => σ.nat t = σ₀.nat mm / 2 ^ σ₀.nat r ∧ FrL [t, c] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * σ₀.nat r + 3 ∧ σ.out = σ₀.out) (fun σ₁ h => ?_) (fun σ₁ h => ?_)
    · subst h
      refine ht_forUp (σ₀.nat r)
        (fun j τ => τ.nat t = σ₀.nat mm / 2 ^ j ∧ FrL [t, c] σ₀ τ ∧ τ.clk = σ₀.clk + 2 + 3 * j ∧
          τ.out = σ₀.out) hc hr hcr hrM ?_ ?_ ?_
      · rintro σ rfl
        refine ⟨by simp [Ne.symm htr, htr], ?_, ?_, ?_, ?_⟩
        · simp [htc]
        · intro a ha; simp at ha; simp [ha.1, ha.2]
        · simp
        · simp
      · intro j hj σ ⟨τ, ⟨h1, h2, h3, h4⟩, hτi, hτe, hσ⟩
        subst hσ
        refine ⟨_, .nhalf _ t t ht ht, ?_⟩
        refine ⟨by simp [Ne.symm htc, hτi], by simp [htr, Ne.symm htr, hτe], ?_, ?_, ?_, ?_⟩
        · simp [htc, h1, pow_succ, Nat.div_div_eq_div_mul]
        · intro a ha; simp at ha; simp [ha.1, ha.2]; exact h2 a (by simp [ha.1, ha.2])
        · simp [h3]; ring
        · simp [h4]
      · rintro τ ⟨h1, h2, h3, h4⟩ _ _
        refine ⟨by simpa using h1, fun a ha => h2 a ha, by simp [h3]; omega, by simp [h4]⟩
    · intro σ ⟨h1, h2, h3, h4⟩
      have hle : σ.nat t ≤ σ₀.nat mm := by rw [h1]; exact Nat.div_le_self _ _
      refine ⟨_, .seq _ _ _ _ _ (.nhalf _ x t hx ht) (.seq _ _ _ _ _ (.nadd _ x x x hx hx hx ?_)
        (.nsub _ x t x hx ht hx)), ?_⟩
      · simp; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Ne.symm hxt]; rw [← h1]; omega
      · intro a ha; simp at ha; simp [ha.1]; exact h2 a (by simp [ha.2.1, ha.2.2])
      · simp; omega
      · simp [h4]
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP
open Stmt Cond
def setup : Stmt :=
  seq (nconst 481 1) (seq (nconst 482 2) (seq (nconst 483 0) (seq (nconst 450 0)
    (pow3 451 2 462 463))))
def csBody : Stmt :=
  seq (nget 476 18 458) (seq (nadd 454 454 476) (seq (pow4 461 458 462)
    (seq (ite (nle 481 476) (nadd 453 453 461) skip) (ite (nle 482 476) (nadd 453 453 461) skip))))
def computeCS : Stmt := seq (nconst 453 0) (seq (nconst 454 0) (forUp 458 2 csBody))
def eqk (s : Stmt) : Stmt := ite (nle 454 1) (ite (nle 1 454) s skip) skip
def incBody : Stmt :=
  ite (nlt 458 2)
    (seq (nget 476 18 458)
      (ite (nle 482 476) (seq (nset 18 458 483) (naddi 458 458 1))
        (seq (naddi 476 476 1) (seq (nset 18 458 476) (nconst 475 0)))))
    (nconst 475 0)
def incr : Stmt := seq (nconst 458 0) (seq (nconst 475 1) (loop (nle 481 475) incBody))
def fpBody : Stmt :=
  ite (nle 473 483)
    (seq (nget 476 18 458) (ite (nle 481 476) (seq (ncopy 455 458) (nconst 473 1)) skip)) skip
def findP : Stmt := seq (nconst 455 0) (seq (nconst 473 0) (forUp 458 2 fpBody))
def callBT (v : ℕ) (bt : Stmt) : Stmt := seq (ncopy 400 v) bt
def copyA : Stmt := forUp 457 1 (seq (nget 459 15 457) (nset 19 457 459))
def found : Stmt := seq (ncopy 460 457) (nconst 473 1)
def frBody : Stmt :=
  ite (nle 473 483)
    (seq (nget 459 15 457)
      (ite (nle 459 456)
        (ite (nle 456 459)
          (seq (nget 476 19 457) (ite (nle 476 456) (ite (nle 456 476) skip found) found))
          skip)
        skip))
    skip
def findR : Stmt := seq (nconst 460 0) (seq (nconst 473 0) (forUp 457 1 frBody))
def jbody (bt : Stmt) : Stmt :=
  seq (pow4 461 455 462) (seq (nsub 459 453 461) (seq (pow4 461 456 462) (seq (nadd 459 459 461)
    (seq (callBT 459 bt) (seq findR (seq (nget 459 19 460) (nset 20 456 459)))))))
def jloop (bt : Stmt) : Stmt :=
  forUp 456 2 (ite (nlt 455 456) (seq (nget 476 18 456) (ite (nle 476 481) (jbody bt) skip)) skip)
def rootStep : Stmt := seq (nset 21 458 465) (naddi 465 465 1)
def roots : Stmt :=
  seq (nconst 465 0) (forUp 458 2
    (ite (nlt 455 458) (seq (nget 476 18 458) (ite (nle 476 481) skip rootStep)) rootStep))
def climbStep : Stmt :=
  ite (nlt 455 468)
    (seq (nget 476 18 468) (ite (nle 476 481) (seq (nget 468 20 468) (nsub 469 481 469)) skip))
    skip
def tb : Stmt := seq (nget 459 21 468) (tbit 471 467 459 477 478)
def bitc : Stmt :=
  ite (nlt 455 468) (seq (nget 476 18 468) (ite (nle 476 481) (nconst 471 0) tb)) tb
def colc : Stmt :=
  seq bitc (seq (ite (nle 471 469) (ite (nle 469 471) (nconst 480 0) (nconst 480 1)) (nconst 480 1))
    (nset 22 458 480))
def climbOne : Stmt := seq (ncopy 468 458) (seq (nconst 469 0) (seq (forUp 470 2 climbStep) colc))
def colors : Stmt := forUp 458 2 climbOne
def codeL : Stmt :=
  forUp 458 2 (seq (nget 459 22 458)
    (ite (nle 481 459) (seq (nget 459 3 458) (seq (pow2 461 459 462) (nadd 472 472 461))) skip))
def codeR : Stmt :=
  forUp 457 1 (seq (nget 459 19 457) (seq (nget 459 22 459)
    (ite (nle 481 459) (seq (nget 459 2 457) (seq (pow2 461 459 462) (nadd 472 472 461))) skip)))
def insertC : Stmt :=
  seq (nget 459 16 472)
    (ite (nle 459 483) (seq (nset 16 472 481) (seq (nset 17 450 472) (naddi 450 450 1))) skip)
def maskBody : Stmt := seq colors (seq (nconst 472 0) (seq codeL (seq codeR insertC)))
def maskLoop : Stmt := seq (pow2 466 465 462) (forUp 467 466 maskBody)
def proc (bt : Stmt) : Stmt :=
  seq findP (seq (callBT 453 bt) (seq copyA (seq (jloop bt) (seq roots maskLoop))))
def outer (bt : Stmt) : Stmt := forUp 452 451 (seq computeCS (seq (eqk (proc bt)) incr))
end PTSP.P4
namespace PTSP
def phase4 (bt : Stmt) : Stmt := Stmt.seq P4.setup (P4.outer bt)
end PTSP

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP
open scoped Classical
theorem code_eq_sum_val {n : ℕ} (U : Finset (Fin n)) :
    code U = ∑ i ∈ U.map Fin.valEmbedding, 2 ^ i := by
  simp [code, Finset.sum_map]
theorem code_inj {n : ℕ} : Function.Injective (code (n := n)) := by
  intro U V h
  rw [code_eq_sum_val, code_eq_sum_val] at h
  have := Finset.geomSum_injective (le_refl 2) h
  exact Finset.map_injective _ this
theorem code_lt {n : ℕ} (U : Finset (Fin n)) : code U < 2 ^ n := by
  rw [code_eq_sum_val]
  have hsub : U.map Fin.valEmbedding ⊆ Finset.range n := by
    intro x hx; simp at hx; obtain ⟨a, _, rfl⟩ := hx; simp
  calc ∑ i ∈ U.map Fin.valEmbedding, 2 ^ i ≤ ∑ i ∈ Finset.range n, 2 ^ i :=
        Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ n := Nat.geomSum_lt (le_refl 2) (by simp)
theorem code_map {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) (U : Finset (Vertex m k)) :
    code (U.map ρ.toEmbedding) =
      (∑ l : Fin m, if Sum.inl l ∈ U then 2 ^ (ρ (.inl l) : ℕ) else 0) +
      ∑ r : Fin k, if Sum.inr r ∈ U then 2 ^ (ρ (.inr r) : ℕ) else 0 := by
  unfold code
  rw [Finset.sum_map]
  have : ∑ x ∈ U, 2 ^ (ρ.toEmbedding x : ℕ) =
      ∑ x : Vertex m k, if x ∈ U then 2 ^ (ρ x : ℕ) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext x; simp
  rw [this, Fintype.sum_sum_type]
theorem find_finRange_val {N : ℕ} [NeZero N] (P : Fin N → Bool) (res : ℕ)
    (h : (∃ x : Fin N, P x ∧ (x : ℕ) = res ∧ ∀ y : Fin N, y < x → ¬ P y) ∨
      ((∀ x : Fin N, ¬ P x) ∧ res = 0)) :
    ((((List.finRange N).find? P).getD
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N) : ℕ) = res := by
  rcases h with ⟨x, hx, rfl, hmin⟩ | ⟨hno, rfl⟩
  · have : (List.finRange N).find? P = some x := by
      rw [← List.ofFn_id]
      show List.find? _ (List.ofFn id) = some (id x)
      rw [List.find?_ofFn_eq_some_of_injective (f := id) (i := x) Function.injective_id]
      refine ⟨by simpa using hx, fun j hj => by simpa using hmin j hj⟩
    rw [this]; rfl
  · have : (List.finRange N).find? P = none := by
      rw [List.find?_eq_none]; intro x _; simpa using hno x
    rw [this]; rfl
theorem firstPositive_spec {m : ℕ} [NeZero m] (d : Load m) (h : ∃ l, 0 < d l) :
    0 < d (firstPositive d) ∧ ∀ y, y < firstPositive d → d y = 0 := by
  classical
  let x := Finset.min' (Finset.univ.filter (fun l => 0 < d l))
    (by obtain ⟨l, hl⟩ := h; exact ⟨l, by simp [hl]⟩)
  have hx : 0 < d x := by
    have := Finset.min'_mem (Finset.univ.filter (fun l => 0 < d l))
      (by obtain ⟨l, hl⟩ := h; exact ⟨l, by simp [hl]⟩)
    simpa using this
  have hmin : ∀ y, y < x → ¬ 0 < d y := by
    intro y hy hy'
    have := Finset.min'_le (Finset.univ.filter (fun l => 0 < d l)) y (by simp [hy'])
    exact absurd hy (not_lt.2 this)
  have he : (firstPositive d : ℕ) = x := by
    unfold firstPositive
    exact find_finRange_val (fun l => decide (0 < d l)) x
      (Or.inl ⟨x, by simpa using hx, rfl, fun y hy => by simpa using hmin y hy⟩)
  have : firstPositive d = x := Fin.ext he
  rw [this]
  exact ⟨hx, fun y hy => by have := hmin y hy; omega⟩
theorem loadCode_lt {m : ℕ} (d : Load m) (hd : ∀ l, d l ≤ 3) : loadCode d < 4 ^ m := by
  unfold loadCode
  have : (∑ l : Fin m, d l * 4 ^ (l : ℕ)) = ∑ l : Fin m, ((⟨d l, by have := hd l; omega⟩ : Fin 4) : ℕ) * 4 ^ (l : ℕ) := rfl
  rw [this, ← finFunctionFinEquiv_apply]
  exact (finFunctionFinEquiv _).isLt
theorem loadCode_single_le {m : ℕ} (d : Load m) (p : Fin m) (hp : 0 < d p) :
    4 ^ (p : ℕ) ≤ loadCode d := by
  unfold loadCode
  calc 4 ^ (p : ℕ) ≤ d p * 4 ^ (p : ℕ) := Nat.le_mul_of_pos_left _ hp
    _ ≤ _ := Finset.single_le_sum (f := fun l : Fin m => d l * 4 ^ (l : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p)
theorem dj_apply {m : ℕ} [NeZero m] (d : Load m) (j l : Fin m) :
    dj d j l = d l - (if l = firstPositive d then 1 else 0) + (if l = j then 1 else 0) := rfl
theorem dj_feasBal {m k : ℕ} [NeZero m] (d : Load m) (hd : FeasBal k d) (hk : 1 ≤ k) (j : Fin m)
    (hj : inJ d j) : FeasBal k (dj d j) := by
  obtain ⟨hs, hb⟩ := hd
  have hex : ∃ l, 0 < d l := by
    by_contra hc; push Not at hc
    have : ∑ l, d l = 0 := Finset.sum_eq_zero (fun l _ => by have := hc l; omega)
    omega
  obtain ⟨hp, -⟩ := firstPositive_spec d hex
  obtain ⟨hpj, hj1⟩ := hj
  have hne : j ≠ firstPositive d := (ne_of_lt hpj).symm
  constructor
  · have e1 : ∀ l, dj d j l + (if l = firstPositive d then 1 else 0) =
        d l + (if l = j then 1 else 0) := by
      intro l; rw [dj_apply]
      by_cases h1 : l = firstPositive d
      · subst h1; simp [hne.symm]; omega
      · simp [h1]
    have := congrArg (fun f => ∑ l, f l) (funext e1)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    omega
  · intro l; rw [dj_apply]
    by_cases h1 : l = j
    · subst h1; simp [hne]; omega
    · simp [h1]; have := hb l; omega
theorem loadCode_dj {m : ℕ} [NeZero m] (d : Load m) (j : Fin m) (hp : 0 < d (firstPositive d))
    (hne : j ≠ firstPositive d) :
    loadCode (dj d j) + 4 ^ (firstPositive d : ℕ) = loadCode d + 4 ^ (j : ℕ) := by
  unfold loadCode
  have e1 : ∀ l : Fin m, dj d j l * 4 ^ (l : ℕ) + (if l = firstPositive d then 4 ^ (l : ℕ) else 0) =
      d l * 4 ^ (l : ℕ) + (if l = j then 4 ^ (l : ℕ) else 0) := by
    intro l; rw [dj_apply]
    by_cases h1 : l = firstPositive d
    · subst h1; simp [hne.symm]
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ hp
    · by_cases h2 : l = j
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  have := congrArg (fun f => ∑ l, f l) (funext e1)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact this
theorem idxOf_filter_finRange {m : ℕ} (q : Fin m → Prop) [DecidablePred q] (l : Fin m) (hl : q l) :
    ((List.finRange m).filter (fun x => decide (q x))).idxOf l =
      (((List.finRange m).take l).filter (fun x => decide (q x))).length := by
  have hsplit : List.finRange m = (List.finRange m).take l ++ (List.finRange m).drop l :=
    (List.take_append_drop _ _).symm
  have hd : (List.finRange m).drop l = l :: (List.finRange m).drop (l + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]; simp
  conv_lhs => rw [hsplit, hd]
  rw [List.filter_append, List.idxOf_append_of_notMem]
  · simp [hl]
  · intro hmem
    simp at hmem
    obtain ⟨hm, -⟩ := hmem
    rw [List.mem_take_iff_getElem] at hm
    obtain ⟨i, hi, he⟩ := hm
    simp at he hi
    have := congrArg Fin.val he
    simp at this; omega
theorem take_succ_finRange {m : ℕ} (l : ℕ) (hl : l < m) :
    (List.finRange m).take (l + 1) = (List.finRange m).take l ++ [⟨l, hl⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hl])]; simp
theorem geom3 (L : ℕ) : ∑ l ∈ Finset.range L, 2 * 3 ^ l + 1 = 3 ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, pow_succ]; omega
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState
open scoped Classical
theorem FrL.get {l : List ℕ} {σ σ' : HState} (h : FrL l σ σ') {a : ℕ} (ha : a ∉ l) :
    σ'.nat a = σ.nat a := h a ha
def FrA (ls As : List ℕ) (σ σ' : HState) : Prop :=
  ∀ a, a ∉ ls → (∀ A ∈ As, ∀ i, a ≠ arrAddr A i) → σ'.nat a = σ.nat a
theorem FrA.refl (ls As : List ℕ) (σ : HState) : FrA ls As σ σ := fun _ _ _ => rfl
theorem FrA.trans {ls As : List ℕ} {σ₁ σ₂ σ₃ : HState} (h₁ : FrA ls As σ₁ σ₂)
    (h₂ : FrA ls As σ₂ σ₃) : FrA ls As σ₁ σ₃ := fun a ha hb => (h₂ a ha hb).trans (h₁ a ha hb)
theorem FrA.mono {ls As ls' As' : List ℕ} {σ₁ σ₂ : HState} (h : FrA ls As σ₁ σ₂)
    (hl : ∀ a ∈ ls, a ∈ ls') (hA : ∀ A ∈ As, A ∈ As') : FrA ls' As' σ₁ σ₂ :=
  fun a ha hb => h a (fun h' => ha (hl a h')) (fun A hA' i => hb A (hA A hA') i)
theorem FrL.toFrA {l ls As : List ℕ} {σ₁ σ₂ : HState} (h : FrL l σ₁ σ₂)
    (hl : ∀ a ∈ l, a ∈ ls ∨ ∃ A ∈ As, ∃ i, a = arrAddr A i) : FrA ls As σ₁ σ₂ := by
  intro a ha hb
  apply h a
  intro hm
  rcases hl a hm with h1 | ⟨A, hA, i, rfl⟩
  · exact ha h1
  · exact hb A hA i rfl
theorem FrA.get {ls As : List ℕ} {σ σ' : HState} (h : FrA ls As σ σ') {a : ℕ} (ha : a ∉ ls)
    (ha2 : a < 1024) : σ'.nat a = σ.nat a :=
  h a ha (fun A _ i he => by subst he; unfold arrAddr at ha2; omega)
theorem FrA.arr {ls As : List ℕ} {σ σ' : HState} (h : FrA ls As σ σ')
    (hls : ∀ a ∈ ls, a < 1024) {A : ℕ} (hA64 : A < 64) (hAs : ∀ B ∈ As, B < 64 ∧ B ≠ A) (i : ℕ) :
    σ'.arr A i = σ.arr A i := by
  simp only [arr_def]
  apply h
  · intro hm; have := hls _ hm; unfold arrAddr at this; omega
  · intro B hB j he
    obtain ⟨hB64, hBA⟩ := hAs B hB
    rw [arrAddr_inj hA64 hB64] at he
    exact hBA he.1.symm
def W4 : ℕ → Prop := Writes 400 600 (List.range' 15 15)
theorem W4_arr_iff {A i : ℕ} (hA : A < 64) : W4 (arrAddr A i) ↔ 15 ≤ A ∧ A < 30 := by
  unfold W4 Writes InArr
  constructor
  · rintro (⟨h1, h2⟩ | ⟨A', hA', i', he⟩)
    · unfold arrAddr at h1 h2; omega
    · simp at hA'; unfold arrAddr at he; omega
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨A, by simp; omega, i, rfl⟩
theorem tab_not_W4 {a : ℕ} (h : TabCell a) : ¬ W4 a := by
  unfold TabCell at h; unfold W4 Writes InArr
  rintro (h1 | ⟨A', hA', i', he⟩)
  · rcases h with h | h | ⟨A, _, _, i, rfl⟩
    · omega
    · omega
    · unfold arrAddr at h1; omega
  · simp at hA'
    rcases h with h | h | ⟨A, h2, h3, i, rfl⟩
    · subst he; unfold arrAddr at h; omega
    · subst he; unfold arrAddr at h; omega
    · unfold arrAddr at he; omega
theorem Frame.W4_trans {σ₀ σ₁ σ₂ : HState} {ls As : List ℕ} (h₁ : Frame W4 σ₀ σ₁)
    (h₂ : FrA ls As σ₁ σ₂) (hls : ∀ a ∈ ls, 400 ≤ a ∧ a < 600)
    (hAs : ∀ A ∈ As, 15 ≤ A ∧ A < 30) : Frame W4 σ₀ σ₂ := by
  intro a ha
  rw [← h₁ a ha]
  apply h₂ a
  · intro hm; exact ha (Or.inl (hls a hm))
  · intro A hA i he
    apply ha; subst he
    exact Or.inr ⟨A, by have := hAs A hA; simp; omega, i, rfl⟩
theorem Frame.W4_trans' {σ₀ σ₁ σ₂ : HState} {l : List ℕ} (h₁ : Frame W4 σ₀ σ₁)
    (h₂ : FrL l σ₁ σ₂) (hl : ∀ a ∈ l, W4 a) : Frame W4 σ₀ σ₂ := by
  intro a ha
  rw [← h₁ a ha]
  exact h₂ a (fun hm => ha (hl a hm))
theorem frA_of_bt {σ₁ σ₂ : HState} (h : Frame (Writes 400 450 [15]) σ₁ σ₂) :
    FrA (List.range' 400 50) [15] σ₁ σ₂ := by
  intro a ha hb
  apply h
  unfold Writes InArr
  rintro (h1 | ⟨A, hA, i, he⟩)
  · apply ha; simp; omega
  · simp at hA; subst hA; exact hb 15 (by simp) i he
theorem pow_le_Mb {a e n : ℕ} (ha : a ≤ 4) (he : e ≤ 2 * n + 2) : a ^ e ≤ Mb n := by
  unfold Mb
  calc a ^ e ≤ 4 ^ e := Nat.pow_le_pow_left ha _
    _ = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (8 * (n + 4) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
theorem le_Mb {x n : ℕ} (hx : x ≤ 2 * n + 2) : x ≤ Mb n :=
  le_trans (le_of_lt (Nat.lt_two_pow_self)) (le_trans (Nat.pow_le_pow_right (by norm_num) hx)
    (pow_le_Mb (by norm_num) le_rfl))
def Mk (S : Finset ℕ) (σ : HState) : Prop :=
  σ.nat 450 = S.card ∧ (∀ c, σ.arr 16 c = if c ∈ S then 1 else 0) ∧
  ((List.range S.card).map (fun i => σ.arr 17 i)).Nodup ∧ (∀ i < S.card, σ.arr 17 i ∈ S)
theorem Mk.congr {S : Finset ℕ} {σ σ' : HState} (h : Mk S σ) (h450 : σ'.nat 450 = σ.nat 450)
    (h16 : ∀ c, σ'.arr 16 c = σ.arr 16 c) (h17 : ∀ i, σ'.arr 17 i = σ.arr 17 i) : Mk S σ' := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨h450.trans a, fun x => (h16 x).trans (b x), ?_, fun i hi => (h17 i).symm ▸ d i hi⟩
  have e : (List.range S.card).map (fun i => σ'.arr 17 i) =
      (List.range S.card).map (fun i => σ.arr 17 i) := List.map_congr_left (fun i _ => h17 i)
  rw [e]; exact c
theorem Mk.empty {σ : HState} (h450 : σ.nat 450 = 0) (h16 : ∀ c, σ.arr 16 c = 0) : Mk ∅ σ :=
  ⟨by simp [h450], fun c => by have := h16 c; simp only [arr_def] at this ⊢; simp [this], by simp, fun i hi => by simp at hi⟩
theorem Mk.ins {S : Finset ℕ} {σ σ' : HState} {c : ℕ} (h : Mk S σ) (hc : c ∉ S)
    (h16 : ∀ c', σ'.arr 16 c' = if c' = c then 1 else σ.arr 16 c')
    (h17 : ∀ i, σ'.arr 17 i = if i = S.card then c else σ.arr 17 i)
    (h450 : σ'.nat 450 = S.card + 1) : Mk (insert c S) σ' := by
  obtain ⟨a, b, hn, d⟩ := h
  unfold Mk
  rw [Finset.card_insert_of_notMem hc]
  refine ⟨h450, fun x => ?_, ?_, fun i hi => ?_⟩
  · rw [h16 x, b x]; by_cases hx : x = c <;> simp [hx]
  · rw [List.range_succ, List.map_append, List.nodup_append]
    have e : (List.range S.card).map (fun i => σ'.arr 17 i) =
        (List.range S.card).map (fun i => σ.arr 17 i) := by
      apply List.map_congr_left; intro i hi; simp at hi; rw [h17]; simp [Nat.ne_of_lt hi]
    rw [e]
    refine ⟨hn, by simp, ?_⟩
    intro x hx y hy
    simp at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    subst hy
    have := h17 S.card; simp only [arr_def, if_true] at this
    rw [this]
    intro he; exact hc (he ▸ d i hi)
  · rw [h17]
    by_cases hic : i = S.card
    · simp [hic]
    · simp [hic]; exact Or.inr (d i (by omega))
theorem Mk.mem {S : Finset ℕ} {σ σ' : HState} {c : ℕ} (h : Mk S σ) (hc : c ∈ S)
    (h450 : σ'.nat 450 = σ.nat 450)
    (h16 : ∀ c, σ'.arr 16 c = σ.arr 16 c) (h17 : ∀ i, σ'.arr 17 i = σ.arr 17 i) :
    Mk (insert c S) σ' := by
  rw [Finset.insert_eq_of_mem hc]; exact h.congr h450 h16 h17
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {m k : ℕ} [NeZero m] [NeZero k]
def CI (Ad : Load m → Assignment m k) (d : Load m) (mask : ℕ) (σ : HState) : Prop :=
  σ.nat 455 = firstPositive d ∧ (∀ l : Fin m, σ.arr 18 l = d l) ∧
  (∀ j, inJ d j → σ.arr 20 j = par Ad d j) ∧
  (∀ l, ¬ inJ d l → σ.arr 21 l = (rootList d).idxOf l) ∧
  σ.nat 481 = 1 ∧ σ.nat 2 = m ∧ σ.nat 467 = mask ∧ mask < 2 ^ (rootList d).length
theorem CI.frA {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ} {σ σ' : HState}
    {ls As : List ℕ} (h : CI Ad d mask σ) (hf : FrA ls As σ σ')
    (hls : ∀ a ∈ ls, a < 1024 ∧ a ≠ 455 ∧ a ≠ 481 ∧ a ≠ 2 ∧ a ≠ 467)
    (hAs : ∀ A ∈ As, A < 64 ∧ A ≠ 18 ∧ A ≠ 20 ∧ A ≠ 21) : CI Ad d mask σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hl : ∀ a ∈ ls, a < 1024 := fun a ha => (hls a ha).1
  refine ⟨?_, fun l => ?_, fun j hj => ?_, fun l hl' => ?_, ?_, ?_, ?_, h8⟩
  · rw [hf.get (fun hm => (hls _ hm).2.1 rfl) (by norm_num)]; exact h1
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.1⟩)]; exact h2 l
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.1⟩)]; exact h3 j hj
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.2⟩)]; exact h4 l hl'
  · rw [hf.get (fun hm => (hls _ hm).2.2.1 rfl) (by norm_num)]; exact h5
  · rw [hf.get (fun hm => (hls _ hm).2.2.2.1 rfl) (by norm_num)]; exact h6
  · rw [hf.get (fun hm => (hls _ hm).2.2.2.2 rfl) (by norm_num)]; exact h7
theorem toNat_not (b : Bool) : (!b).toNat = 1 - b.toNat := by cases b <;> rfl
theorem climbStep_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σ₀ : HState) (hci : CI Ad d mask σ₀) (x : Fin m) (b : Bool)
    (hx : σ₀.nat 468 = x) (hb : σ₀.nat 469 = b.toNat) :
    HT ctx (fun σ => σ = σ₀) climbStep (fun σ =>
      σ.nat 468 = (if inJ d x then par Ad d x else x : Fin m) ∧
      σ.nat 469 = (if inJ d x then !b else b).toNat ∧
      FrL [468, 469, 476] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 5 ∧ σ.out = σ₀.out) := by
  obtain ⟨h455, h18, h20, -, h481, -⟩ := hci
  rintro σ rfl
  unfold climbStep
  by_cases c1 : firstPositive d < x
  · have e1 : (nlt 455 468).eval σ := by simp only [Cond.eval, h455, hx]; exact c1
    by_cases c2 : d x ≤ 1
    · have hj : inJ d x := ⟨c1, c2⟩
      refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.seq _ _ _ _ _
        (.nget _ 476 18 468 (by norm_num) (by norm_num) (by norm_num))
        (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ?_ (.seq _ _ _ _ _
          (.nget _ 468 20 468 (by norm_num) (by norm_num) (by norm_num))
          (.nsub _ 469 481 469 (by norm_num) (by norm_num) (by norm_num))))), ?_⟩
      · simp only [Cond.eval, tick_nat, setN_nat, arr_def]; simp [hx, h481]
        have := h18 x; simp only [arr_def] at this; rw [this]; exact c2
      · have h20' := h20 x hj; simp only [arr_def] at h20'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [hx, h20', hj]
        · simp [hx, h481, hb, hj, toNat_not]
        · intro a ha; simp at ha; simp [ha.1, ha.2.1, ha.2.2]
        · simp
        · simp
    · have hj : ¬ inJ d x := fun h => c2 h.2
      refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.seq _ _ _ _ _
        (.nget _ 476 18 468 (by norm_num) (by norm_num) (by norm_num))
        (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ?_ (.skip _))), ?_⟩
      · simp only [Cond.eval, tick_nat, setN_nat, arr_def]; simp [hx, h481]
        have := h18 x; simp only [arr_def] at this; rw [this]; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [hx, hj]
        · simp [hb, hj]
        · intro a ha; simp at ha; simp [ha.1, ha.2.1, ha.2.2]
        · simp
        · simp
  · have hj : ¬ inJ d x := fun h => c1 h.1
    have e1 : ¬ (nlt 455 468).eval σ := by simp only [Cond.eval, h455, hx]; exact c1
    refine ⟨_, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.skip _), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hx, hj]
    · simp [hb, hj]
    · intro a ha; rfl
    · simp
    · simp
theorem climb_succ_fst (Ad : Load m → Assignment m k) (d : Load m) (t : ℕ) (l : Fin m) :
    (climb Ad d (t + 1) l).1 =
      (if inJ d (climb Ad d t l).1 then par Ad d (climb Ad d t l).1 else (climb Ad d t l).1) := by
  simp only [climb]; split_ifs <;> rfl
theorem climb_succ_snd (Ad : Load m → Assignment m k) (d : Load m) (t : ℕ) (l : Fin m) :
    (climb Ad d (t + 1) l).2 =
      (if inJ d (climb Ad d t l).1 then !(climb Ad d t l).2 else (climb Ad d t l).2) := by
  simp only [climb]; split_ifs <;> rfl
theorem frA_nil {σ σ' : HState} (h : ∀ a, σ'.nat a = σ.nat a) : FrA [] [] σ σ' :=
  fun a _ _ => h a
theorem climbLoop_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σs : HState) (hci : CI Ad d mask σs) (l : Fin m) (hx : σs.nat 468 = l) (hb : σs.nat 469 = 0)
    (hmM : m ≤ ctx.M) :
    HT ctx (fun σ => σ = σs) (forUp 470 2 climbStep) (fun σ =>
      σ.nat 468 = (climb Ad d m l).1 ∧ σ.nat 469 = (climb Ad d m l).2.toNat ∧
      FrL [468, 469, 470, 476] σs σ ∧ σ.clk ≤ σs.clk + 7 * m + 2 ∧ σ.out = σs.out) := by
  have h2 : σs.nat 2 = m := hci.2.2.2.2.2.1
  refine ht_forUp m (fun t τ => τ.nat 468 = (climb Ad d t l).1 ∧
      τ.nat 469 = (climb Ad d t l).2.toNat ∧ FrL [468, 469, 470, 476] σs τ ∧
      τ.clk ≤ σs.clk + 1 + 7 * t ∧ τ.out = σs.out) (by norm_num) (by norm_num) (by norm_num) hmM
    ?_ ?_ ?_
  · rintro σ rfl
    refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
    · simp [climb, hx]
    · simp [climb, hb]
    · intro a ha; simp at ha; simp [ha.2.2.1]
    · simp
    · simp
  · intro j hj σ ⟨τ, ⟨h1, h2', h3, h4, h5⟩, hτi, hτe, hσ⟩
    subst hσ
    have hciτ : CI Ad d mask τ.tick :=
      hci.frA (ls := [468, 469, 470, 476]) (As := []) (FrL.toFrA h3 (fun a ha => Or.inl ha))
        (by decide) (by decide)
    obtain ⟨σ', e, q1, q2, q3, q4, q5⟩ :=
      climbStep_spec (ctx := ctx) τ.tick hciτ (climb Ad d j l).1 (climb Ad d j l).2 h1 h2'
        τ.tick rfl
    refine ⟨σ', e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q3.get (by decide)]; exact hτi
    · rw [q3.get (by decide)]; exact hτe
    · simp only [tick_nat, setN_nat]; simp [q1, climb_succ_fst]
    · simp only [tick_nat, setN_nat]; simp [q2, climb_succ_snd]
    · intro a ha
      simp only [tick_nat, setN_nat]
      simp at ha
      simp [ha.2.2.1]
      rw [q3 a (by simp [ha.1, ha.2.1, ha.2.2.2])]
      exact h3 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
    · simp; simp at q4; omega
    · simp [q5, h5]
  · rintro τ ⟨h1, h2', h3, h4, h5⟩ _ _
    exact ⟨h1, h2', h3, by simp; omega, h5⟩
noncomputable abbrev rk (d : Load m) (q : Fin m) : ℕ := (rootList d).idxOf q
theorem rootList_length_le (d : Load m) : (rootList d).length ≤ m := by
  unfold rootList
  exact le_trans (List.length_filter_le _ _) (by simp)
theorem rk_le (d : Load m) (q : Fin m) : rk d q ≤ m :=
  le_trans (List.idxOf_le_length) (rootList_length_le d)
theorem testBit_toNat (x i : ℕ) : (x.testBit i).toNat = x / 2 ^ i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
theorem tb_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σ₀ : HState) (hci : CI Ad d mask σ₀) (q : Fin m) (hq : σ₀.nat 468 = q) (hJ : ¬ inJ d q)
    (hmM : 2 ^ (m + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) tb (fun σ =>
      σ.nat 471 = (mask.testBit (rk d q)).toNat ∧ FrL [459, 471, 477, 478] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * m + 8 ∧ σ.out = σ₀.out) := by
  obtain ⟨-, -, -, h21, -, -, h467, hmask⟩ := hci
  rintro σ rfl
  have hlen := rootList_length_le d
  have hmaskM : mask ≤ ctx.M := by
    have : 2 ^ (rootList d).length ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hrk := rk_le d q
  have hmM' : m ≤ ctx.M := le_trans (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))) hmM
  set σ1 := (σ.setN 459 (σ.arr 21 (σ.nat 468))).tick with hσ1
  have e459 : σ1.nat 459 = rk d q := by
    simp [σ1, hq]; have := h21 q hJ; simp only [arr_def] at this; rw [this]
  have e467 : σ1.nat 467 = mask := by simp [σ1, h467]
  obtain ⟨σ2, e2, q1, q2, q3, q4⟩ := tbit_spec (ctx := ctx) (x := 471) (mm := 467) (r := 459)
    (t := 477) (c := 478) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ1
    (by rw [e467]; exact hmaskM) (by rw [e459]; omega) σ1 rfl
  refine ⟨σ2, .seq _ _ _ _ _ (.nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) e2, ?_, ?_,
    ?_, ?_⟩
  · rw [q1, e459, e467, testBit_toNat]
  · intro a ha
    simp at ha
    rw [q2 a (by simp [ha.2.1, ha.2.2.1, ha.2.2.2])]
    simp [σ1, ha.1]
  · rw [e459] at q3; simp [σ1] at q3; omega
  · rw [q4]; simp [σ1]
theorem not_mem_rootList {d : Load m} {q : Fin m} (h : inJ d q) : q ∉ rootList d := by
  simp [rootList, h]
theorem bitc_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σ₀ : HState) (hci : CI Ad d mask σ₀) (q : Fin m) (hq : σ₀.nat 468 = q)
    (hmM : 2 ^ (m + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) bitc (fun σ =>
      σ.nat 471 = (mask.testBit (rk d q)).toNat ∧ FrL [476, 459, 471, 477, 478] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * m + 11 ∧ σ.out = σ₀.out) := by
  have hci' := hci
  obtain ⟨h455, h18, -, -, h481, -, -, hmask⟩ := hci'
  rintro σ rfl
  unfold bitc
  by_cases c1 : firstPositive d < q
  · have e1 : (nlt 455 468).eval σ := by simp only [Cond.eval, h455, hq]; exact c1
    by_cases c2 : d q ≤ 1
    · have hj : inJ d q := ⟨c1, c2⟩
      refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.seq _ _ _ _ _
        (.nget _ 476 18 468 (by norm_num) (by norm_num) (by norm_num))
        (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ?_
          (.nconst _ 471 0 (by norm_num) (Nat.zero_le _)))), ?_⟩
      · simp only [Cond.eval, tick_nat, setN_nat, arr_def]; simp [hq, h481]
        have := h18 q; simp only [arr_def] at this; rw [this]; exact c2
      · have hrk : rk d q = (rootList d).length :=
          List.idxOf_eq_length (not_mem_rootList hj)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hrk, Nat.testBit_lt_two_pow hmask]
        · intro a ha; simp at ha; simp [ha.1, ha.2.2.1]
        · simp; omega
        · simp
    · have hj : ¬ inJ d q := fun h => c2 h.2
      set σ1 := (σ.tick.setN 476 (σ.tick.arr 18 (σ.tick.nat 468))).tick.tick with hσ1
      have hci1 : CI Ad d mask σ1 := hci.frA (ls := [476]) (As := [])
        (fun a ha _ => by simp at ha; simp [σ1, ha]) (by decide) (by decide)
      obtain ⟨σ2, e2, q1, q2, q3, q4⟩ := tb_spec (ctx := ctx) σ1 hci1 q (by simp [σ1, hq]) hj hmM
        σ1 rfl
      have c2' : ¬ (nle 476 481).eval (σ.tick.setN 476 (σ.tick.arr 18 (σ.tick.nat 468))).tick := by
        simp only [Cond.eval, tick_nat, setN_nat, arr_def]; simp [hq, h481]
        have := h18 q; simp only [arr_def] at this; rw [this]; omega
      refine ⟨σ2, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.seq _ _ _ _ _
        (.nget _ 476 18 468 (by norm_num) (by norm_num) (by norm_num))
        (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c2' e2)), q1, ?_, ?_, ?_⟩
      · intro a ha; simp at ha
        rw [q2 a (by simp [ha.2.1, ha.2.2.1, ha.2.2.2])]; simp [σ1, ha.1]
      · simp [σ1] at q3; omega
      · rw [q4]; simp [σ1]
  · have hj : ¬ inJ d q := fun h => c1 h.1
    have e1 : ¬ (nlt 455 468).eval σ := by simp only [Cond.eval, h455, hq]; exact c1
    have hci1 : CI Ad d mask σ.tick := hci.frA (ls := []) (As := []) (fun a _ _ => rfl)
      (by decide) (by decide)
    obtain ⟨σ2, e2, q1, q2, q3, q4⟩ := tb_spec (ctx := ctx) σ.tick hci1 q (by simp [hq]) hj hmM
      σ.tick rfl
    refine ⟨σ2, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 e2, q1, ?_, ?_, ?_⟩
    · intro a ha; simp at ha
      rw [q2 a (by simp [ha.2.1, ha.2.2.1, ha.2.2.2])]; simp
    · simp at q3; omega
    · rw [q4]; simp
theorem xor_toNat (a b : Bool) : (xor a b).toNat = if a.toNat ≤ b.toNat ∧ b.toNat ≤ a.toNat
    then 0 else 1 := by cases a <;> cases b <;> rfl
theorem colc_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σ₀ : HState) (hci : CI Ad d mask σ₀) (q : Fin m) (bp : Bool) (l : ℕ)
    (hq : σ₀.nat 468 = q) (hbp : σ₀.nat 469 = bp.toNat) (hl : σ₀.nat 458 = l)
    (hmM : 2 ^ (m + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) colc (fun σ =>
      σ.arr 22 l = (xor (mask.testBit (rk d q)) bp).toNat ∧
      FrL [476, 459, 471, 477, 478, 480, arrAddr 22 l] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * m + 15 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  obtain ⟨σ1, e1, q1, q2, q3, q4⟩ := bitc_spec (ctx := ctx) σ hci q hq hmM σ rfl
  have e469 : σ1.nat 469 = bp.toNat := by rw [q2.get (by decide)]; exact hbp
  have e458 : σ1.nat 458 = l := by rw [q2.get (by decide)]; exact hl
  have hM1 : 1 ≤ ctx.M := le_trans Nat.one_le_two_pow hmM
  set a := mask.testBit (rk d q)
  have hmid : ∃ σ2, Exec ctx (ite (nle 471 469) (ite (nle 469 471) (nconst 480 0) (nconst 480 1))
      (nconst 480 1)) σ1 σ2 ∧ σ2.nat 480 = (xor a bp).toNat ∧ FrL [480] σ1 σ2 ∧
      σ2.clk ≤ σ1.clk + 3 ∧ σ2.out = σ1.out := by
    rw [xor_toNat]
    by_cases c1 : σ1.nat 471 ≤ σ1.nat 469
    · by_cases c2 : σ1.nat 469 ≤ σ1.nat 471
      · refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.iteT _ _ _ _ _
          ⟨by norm_num, by norm_num⟩ c2 (.nconst _ 480 0 (by norm_num) (Nat.zero_le _))), ?_, ?_,
          ?_, ?_⟩
        · rw [q1, e469] at c1 c2; simp [c1, c2]
        · intro x hx; simp at hx; simp [hx]
        · simp
        · simp
      · refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.iteF _ _ _ _ _
          ⟨by norm_num, by norm_num⟩ c2 (.nconst _ 480 1 (by norm_num) hM1)), ?_, ?_, ?_, ?_⟩
        · rw [q1, e469] at c1 c2; simp [c2]
        · intro x hx; simp at hx; simp [hx]
        · simp
        · simp
    · refine ⟨_, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1
        (.nconst _ 480 1 (by norm_num) hM1), ?_, ?_, ?_, ?_⟩
      · rw [q1, e469] at c1; simp [c1]
      · intro x hx; simp at hx; simp [hx]
      · simp
      · simp
  obtain ⟨σ2, e2, r1, r2, r3, r4⟩ := hmid
  have e458' : σ2.nat 458 = l := by rw [r2.get (by decide)]; exact e458
  refine ⟨_, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.nset _ 22 458 480 (by norm_num) (by norm_num)
    (by norm_num))), ?_, ?_, ?_, ?_⟩
  · simp [e458', r1]
  · intro x hx
    simp only [List.mem_cons, not_or] at hx
    simp only [tick_nat, setN_nat, e458', if_neg hx.2.2.2.2.2.2.1]
    rw [r2 x (by simp [hx.2.2.2.2.2.1]), q2 x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      hx.2.2.2.2.1])]
  · simp; omega
  · simp [r4, q4]
theorem climbOne_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σ₀ : HState) (hci : CI Ad d mask σ₀) (l : Fin m) (hl : σ₀.nat 458 = l)
    (hmM : 2 ^ (m + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) climbOne (fun σ =>
      σ.arr 22 l = (color Ad d mask l).toNat ∧
      FrL [468, 469, 470, 476, 459, 471, 477, 478, 480, arrAddr 22 l] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 10 * m + 19 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  have hmM' : m ≤ ctx.M := le_trans (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))) hmM
  set σs := ((σ.setN 468 (σ.nat 458)).tick.setN 469 0).tick with hσs
  have hcis : CI Ad d mask σs := hci.frA (ls := [468, 469]) (As := [])
    (fun a ha _ => by simp at ha; simp [σs, ha]) (by decide) (by decide)
  obtain ⟨σ1, e1, q1, q2, q3, q4, q5⟩ := climbLoop_spec (ctx := ctx) σs hcis l
    (by simp [σs, hl]) (by simp [σs]) hmM' σs rfl
  have hci1 : CI Ad d mask σ1 := hcis.frA (FrL.toFrA (ls := [468, 469, 470, 476]) (As := []) q3
    (fun a ha => Or.inl ha)) (by decide) (by decide)
  obtain ⟨σ2, e2, r1, r2, r3, r4⟩ := colc_spec (ctx := ctx) σ1 hci1 _ _ l q1 q2
    (by rw [q3.get (by decide)]; simp [σs, hl]) hmM σ1 rfl
  refine ⟨σ2, .seq _ _ _ _ _ (.ncopy _ _ _ (by norm_num) (by norm_num)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) (.seq _ _ _ _ _ e1 e2)), ?_, ?_, ?_, ?_⟩
  · rw [r1]; rfl
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [r2 a (by simp [ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2, ha.2.2.2.1]),
      q3 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1])]
    simp [σs, ha.1, ha.2.1]
  · simp [σs] at q4; omega
  · rw [r4, q5]; simp [σs]
theorem colors_spec {ctx : Ctx} {Ad : Load m → Assignment m k} {d : Load m} {mask : ℕ}
    (σ₀ : HState) (hci : CI Ad d mask σ₀) (hmM : 2 ^ (m + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) colors (fun σ =>
      (∀ l : Fin m, σ.arr 22 l = (color Ad d mask l).toNat) ∧
      FrA [458, 468, 469, 470, 476, 459, 471, 477, 478, 480] [22] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 2 + m * (10 * m + 21) ∧ σ.out = σ₀.out) := by
  have hmM' : m ≤ ctx.M := le_trans (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))) hmM
  have h2 : σ₀.nat 2 = m := hci.2.2.2.2.2.1
  refine ht_forUp m (fun j τ => (∀ l : Fin m, (l : ℕ) < j → τ.arr 22 l = (color Ad d mask l).toNat) ∧
      FrA [458, 468, 469, 470, 476, 459, 471, 477, 478, 480] [22] σ₀ τ ∧
      τ.clk ≤ σ₀.clk + 1 + j * (10 * m + 21) ∧ τ.out = σ₀.out)
    (by norm_num) (by norm_num) (by norm_num) hmM' ?_ ?_ ?_
  · rintro σ rfl
    refine ⟨h2, fun l hl => absurd hl (Nat.not_lt_zero _), ?_, by simp, by simp⟩
    intro a ha _; simp at ha; simp [ha.1]
  · intro j hj σ ⟨τ, ⟨h1, h2', h3, h4⟩, hτi, hτe, hσ⟩
    subst hσ
    have hciτ : CI Ad d mask τ.tick := hci.frA h2' (by decide) (by decide)
    obtain ⟨σ', e, q1, q2, q3, q4⟩ := climbOne_spec (ctx := ctx) τ.tick hciτ ⟨j, hj⟩ hτi hmM
      τ.tick rfl
    refine ⟨σ', e, by rw [q2.get (by simp)]; exact hτi, by rw [q2.get (by simp)]; exact hτe,
      ?_, ?_, ?_, ?_⟩
    · intro l hl
      simp only [tick_nat, arr_def, setN_nat, arrAddr_eq_small (show 458 < 1024 by norm_num),
        if_false]
      by_cases hlj : (l : ℕ) = j
      · have : l = ⟨j, hj⟩ := Fin.ext hlj
        subst this; simpa using q1
      · rw [q2 _ (by simp [arrAddr_eq_arrAddr, hlj])]
        have := h1 l (by omega); simpa using this
    · have := (FrL.toFrA (ls := [458, 468, 469, 470, 476, 459, 471, 477, 478, 480]) (As := [22]) q2
        (by intro a ha; simp at ha; rcases ha with h | h | h | h | h | h | h | h | h | h <;>
              first | (right; exact ⟨22, by simp, j, h⟩) | (left; simp [h])))
      have h' := h2'.trans this
      intro a ha hb
      simp only [tick_nat, setN_nat]
      rw [if_neg (fun h => ha (by simp [h]))]
      exact h' a ha hb
    · simp; simp at q3; nlinarith
    · simp [q4, h4]
  · rintro τ ⟨h1, h2', h3, h4⟩ _ _
    exact ⟨fun l => h1 l l.isLt, h2', by simp; omega, h4⟩
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
noncomputable def accL (cl : Fin m → Bool) (Lv : Fin m → ℕ) (i : ℕ) : ℕ :=
  if h : i < m then (if cl ⟨i, h⟩ then 2 ^ Lv ⟨i, h⟩ else 0) else 0
theorem sum_accL (cl : Fin m → Bool) (Lv : Fin m → ℕ) :
    ∑ i ∈ Finset.range m, accL cl Lv i = ∑ l : Fin m, (if cl l then 2 ^ Lv l else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro l _; simp [accL, l.isLt]
theorem codeL_spec {ctx : Ctx} (σ₀ : HState) (cl : Fin m → Bool) (Lv : Fin m → ℕ) (c0 : ℕ)
    (h472 : σ₀.nat 472 = c0) (h481 : σ₀.nat 481 = 1) (h2 : σ₀.nat 2 = m)
    (h22 : ∀ l : Fin m, σ₀.arr 22 l = (cl l).toNat) (h3 : ∀ l : Fin m, σ₀.arr 3 l = Lv l)
    (hLv : ∀ l, Lv l < n) (hmn : m ≤ n) (hM : 2 ^ (n + 1) ≤ ctx.M)
    (hsum : c0 + ∑ l : Fin m, (if cl l then 2 ^ Lv l else 0) ≤ 2 ^ (n + 1)) :
    HT ctx (fun σ => σ = σ₀) codeL (fun σ =>
      σ.nat 472 = c0 + ∑ l : Fin m, (if cl l then 2 ^ Lv l else 0) ∧
      FrL [458, 459, 461, 462, 472] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 2 + m * (3 * n + 9) ∧
      σ.out = σ₀.out) := by
  have hmM : m ≤ ctx.M := le_trans (le_of_lt (lt_of_le_of_lt hmn (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))))) hM
  rw [← sum_accL] at hsum ⊢
  refine ht_forUp m (fun j τ => τ.nat 472 = c0 + ∑ i ∈ Finset.range j, accL cl Lv i ∧
      FrL [458, 459, 461, 462, 472] σ₀ τ ∧ τ.clk ≤ σ₀.clk + 1 + j * (3 * n + 9) ∧ τ.out = σ₀.out)
    (by norm_num) (by norm_num) (by norm_num) hmM ?_ ?_ ?_
  · rintro σ rfl
    refine ⟨h2, by simp [h472], ?_, by simp, by simp⟩
    intro a ha; simp at ha; simp [ha.1]
  · intro j hj σ ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
    subst hσ
    have hle : ∑ i ∈ Finset.range (j + 1), accL cl Lv i ≤ ∑ i ∈ Finset.range m, accL cl Lv i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
    have e22 : τ.arr 22 j = (cl ⟨j, hj⟩).toNat := by
      rw [arr_def, q2.get (by simp), ← arr_def]; exact h22 ⟨j, hj⟩
    have e3 : τ.arr 3 j = Lv ⟨j, hj⟩ := by
      rw [arr_def, q2.get (by simp), ← arr_def]; exact h3 ⟨j, hj⟩
    have e481 : τ.nat 481 = 1 := by rw [q2.get (by simp)]; exact h481
    set σa := (τ.tick.setN 459 (τ.tick.arr 22 (τ.tick.nat 458))).tick with hσa
    by_cases hc : cl ⟨j, hj⟩ = true
    · have c1 : (nle 481 459).eval σa := by
        simp only [Cond.eval]; simp [σa, e481, hτi]; simp only [arr_def] at e22; rw [e22, hc]; rfl
      set σb := (σa.tick.setN 459 (σa.tick.arr 3 (σa.tick.nat 458))).tick with hσb
      have eb : σb.nat 459 = Lv ⟨j, hj⟩ := by
        simp [σb, σa, hτi]; simp only [arr_def] at e3; exact e3
      obtain ⟨σc, ec, r1, r2, r3, r4⟩ := pow2_spec (ctx := ctx) (x := 461) (e := 459) (t := 462)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σb
        (by rw [eb]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by have := hLv ⟨j, hj⟩; omega)) hM) σb rfl
      have e472 : σc.nat 472 = τ.nat 472 := by rw [r2.get (by simp)]; simp [σb, σa]
      have hacc : accL cl Lv j = 2 ^ Lv ⟨j, hj⟩ := by simp [accL, hj, hc]
      have hb : σc.nat 472 + σc.nat 461 ≤ ctx.M := by
        rw [e472, r1, eb, q1, ← hacc, add_assoc, ← Finset.sum_range_succ]; omega
      refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 22 458 (by norm_num) (by norm_num) (by norm_num))
        (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.seq _ _ _ _ _
          (.nget _ 459 3 458 (by norm_num) (by norm_num) (by norm_num))
          (.seq _ _ _ _ _ ec (.nadd _ 472 472 461 (by norm_num) (by norm_num) (by norm_num) hb)))),
        ?_, ?_, ?_⟩
      · simp; rw [r2.get (by simp)]; simp [σb, σa, hτi]
      · simp; rw [r2.get (by simp)]; simp [σb, σa, hτe]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp; rw [e472, r1, eb, q1, Finset.sum_range_succ, hacc]; ring
        · intro a ha; simp at ha
          simp [ha.2.2.2.2, ha.1]
          rw [r2 a (by simp [ha.2.2.1, ha.2.2.2.1])]
          simp [σb, σa, ha.2.1]
          exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
        · simp; rw [eb] at r3; simp [σb, σa] at r3
          have := hLv ⟨j, hj⟩
          have : 3 * Lv ⟨j, hj⟩ + 3 ≤ 3 * n := by omega
          nlinarith
        · simp [r4, σb, σa, q4]
    · have c1 : ¬ (nle 481 459).eval σa := by
        simp only [Cond.eval]; simp [σa, e481, hτi]; simp only [arr_def] at e22; rw [e22]
        simp at hc; rw [hc]; decide
      have hacc : accL cl Lv j = 0 := by simp [accL, hj, hc]
      refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 22 458 (by norm_num) (by norm_num) (by norm_num))
        (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.skip _)), ?_, ?_, ?_⟩
      · simp [σa, hτi]
      · simp [σa, hτe]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [σa, q1, Finset.sum_range_succ, hacc]
        · intro a ha; simp at ha
          simp [σa, ha.2.1, ha.1]
          exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
        · simp [σa]; nlinarith
        · simp [σa, q4]
  · rintro τ ⟨q1, q2, q3, q4⟩ _ _
    exact ⟨q1, q2, by simp; omega, q4⟩
theorem codeR_spec {ctx : Ctx} (σ₀ : HState) (cl : Fin m → Bool) (A : Fin k → Fin m)
    (Rv : Fin k → ℕ) (c0 : ℕ)
    (h472 : σ₀.nat 472 = c0) (h481 : σ₀.nat 481 = 1) (h1 : σ₀.nat 1 = k)
    (h19 : ∀ r : Fin k, σ₀.arr 19 r = A r)
    (h22 : ∀ l : Fin m, σ₀.arr 22 l = (cl l).toNat) (h2 : ∀ r : Fin k, σ₀.arr 2 r = Rv r)
    (hRv : ∀ r, Rv r < n) (hkn : k ≤ n) (hM : 2 ^ (n + 1) ≤ ctx.M)
    (hsum : c0 + ∑ r : Fin k, (if cl (A r) then 2 ^ Rv r else 0) ≤ 2 ^ (n + 1)) :
    HT ctx (fun σ => σ = σ₀) codeR (fun σ =>
      σ.nat 472 = c0 + ∑ r : Fin k, (if cl (A r) then 2 ^ Rv r else 0) ∧
      FrL [457, 459, 461, 462, 472] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 2 + k * (3 * n + 10) ∧
      σ.out = σ₀.out) := by
  have hkM : k ≤ ctx.M := le_trans (le_of_lt (lt_of_le_of_lt hkn (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))))) hM
  rw [← sum_accL (fun r => cl (A r)) Rv] at hsum ⊢
  refine ht_forUp k (fun j τ => τ.nat 472 = c0 + ∑ i ∈ Finset.range j, accL (fun r => cl (A r)) Rv i ∧
      FrL [457, 459, 461, 462, 472] σ₀ τ ∧ τ.clk ≤ σ₀.clk + 1 + j * (3 * n + 10) ∧ τ.out = σ₀.out)
    (by norm_num) (by norm_num) (by norm_num) hkM ?_ ?_ ?_
  · rintro σ rfl
    refine ⟨h1, by simp [h472], ?_, by simp, by simp⟩
    intro a ha; simp at ha; simp [ha.1]
  · intro j hj σ ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
    subst hσ
    have hle : ∑ i ∈ Finset.range (j + 1), accL (fun r => cl (A r)) Rv i ≤
        ∑ i ∈ Finset.range k, accL (fun r => cl (A r)) Rv i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
    set r : Fin k := ⟨j, hj⟩ with hr
    have e19 : τ.arr 19 j = A r := by
      rw [arr_def, q2.get (by simp), ← arr_def]; exact h19 r
    have e22 : τ.arr 22 (A r) = (cl (A r)).toNat := by
      rw [arr_def, q2.get (by simp), ← arr_def]; exact h22 (A r)
    have e2 : τ.arr 2 j = Rv r := by
      rw [arr_def, q2.get (by simp), ← arr_def]; exact h2 r
    have e481 : τ.nat 481 = 1 := by rw [q2.get (by simp)]; exact h481
    set σa := (τ.tick.setN 459 (τ.tick.arr 19 (τ.tick.nat 457))).tick with hσa
    have ea : σa.nat 459 = A r := by simp [σa, hτi]; simp only [arr_def] at e19; exact e19
    set σa2 := (σa.setN 459 (σa.arr 22 (σa.nat 459))).tick with hσa2
    have ea2 : σa2.nat 459 = (cl (A r)).toNat := by
      simp only [σa2, tick_nat, setN_nat, if_true]; rw [ea]
      simp [σa]; simp only [arr_def] at e22; exact e22
    by_cases hc : cl (A r) = true
    · have c1 : (nle 481 459).eval σa2 := by
        simp only [Cond.eval]; rw [ea2, hc]; simp [σa2, σa, e481]
      set σb := (σa2.tick.setN 459 (σa2.tick.arr 2 (σa2.tick.nat 457))).tick with hσb
      have eb : σb.nat 459 = Rv r := by
        simp [σb, σa2, σa, hτi]; simp only [arr_def] at e2; exact e2
      obtain ⟨σc, ec, r1, r2, r3, r4⟩ := pow2_spec (ctx := ctx) (x := 461) (e := 459) (t := 462)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σb
        (by rw [eb]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by have := hRv r; omega)) hM) σb rfl
      have e472 : σc.nat 472 = τ.nat 472 := by rw [r2.get (by simp)]; simp [σb, σa2, σa]
      have hacc : accL (fun r => cl (A r)) Rv j = 2 ^ Rv r := by simp [accL, hj, hc, r]
      have hb : σc.nat 472 + σc.nat 461 ≤ ctx.M := by
        rw [e472, r1, eb, q1, ← hacc, add_assoc, ← Finset.sum_range_succ]; omega
      refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 19 457 (by norm_num) (by norm_num) (by norm_num))
        (.seq _ _ _ _ _ (.nget _ 459 22 459 (by norm_num) (by norm_num) (by norm_num))
        (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.seq _ _ _ _ _
          (.nget _ 459 2 457 (by norm_num) (by norm_num) (by norm_num))
          (.seq _ _ _ _ _ ec (.nadd _ 472 472 461 (by norm_num) (by norm_num) (by norm_num) hb))))),
        ?_, ?_, ?_⟩
      · simp; rw [r2.get (by simp)]; simp [σb, σa2, σa, hτi]
      · simp; rw [r2.get (by simp)]; simp [σb, σa2, σa, hτe]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp; rw [e472, r1, eb, q1, Finset.sum_range_succ, hacc]; ring
        · intro a ha; simp at ha
          simp [ha.2.2.2.2, ha.1]
          rw [r2 a (by simp [ha.2.2.1, ha.2.2.2.1])]
          simp [σb, σa2, σa, ha.2.1]
          exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
        · simp; rw [eb] at r3; simp [σb, σa2, σa] at r3
          have := hRv r
          have : 3 * Rv r + 3 ≤ 3 * n := by omega
          nlinarith
        · simp [r4, σb, σa2, σa, q4]
    · have c1 : ¬ (nle 481 459).eval σa2 := by
        simp only [Cond.eval]; rw [ea2]; simp at hc; rw [hc]; simp [σa2, σa, e481]
      have hacc : accL (fun r => cl (A r)) Rv j = 0 := by simp [accL, hj, hc, r]
      refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 19 457 (by norm_num) (by norm_num) (by norm_num))
        (.seq _ _ _ _ _ (.nget _ 459 22 459 (by norm_num) (by norm_num) (by norm_num))
        (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.skip _))), ?_, ?_, ?_⟩
      · simp [σa2, σa, hτi]
      · simp [σa2, σa, hτe]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [σa2, σa, q1, Finset.sum_range_succ, hacc]
        · intro a ha; simp at ha
          simp [σa2, σa, ha.2.1, ha.1]
          exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
        · simp [σa2, σa]; nlinarith
        · simp [σa2, σa, q4]
  · rintro τ ⟨q1, q2, q3, q4⟩ _ _
    exact ⟨q1, q2, by simp; omega, q4⟩
theorem insertC_spec {ctx : Ctx} (σ₀ : HState) (S : Finset ℕ) (c : ℕ) (hMk : Mk S σ₀)
    (h472 : σ₀.nat 472 = c) (h481 : σ₀.nat 481 = 1) (h483 : σ₀.nat 483 = 0)
    (hcard : S.card + 1 ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) insertC (fun σ => Mk (insert c S) σ ∧
      FrL [459, 450, arrAddr 16 c, arrAddr 17 S.card] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 5 ∧
      σ.out = σ₀.out) := by
  rintro σ rfl
  have hMk' := hMk
  obtain ⟨m450, m16, -, -⟩ := hMk'
  set σa := (σ.setN 459 (σ.arr 16 (σ.nat 472))).tick with hσa
  have ea : σa.nat 459 = if c ∈ S then 1 else 0 := by
    simp only [σa, tick_nat, setN_nat, if_true]; rw [h472]; exact m16 c
  by_cases hc : c ∈ S
  · have c1 : ¬ (nle 459 483).eval σa := by
      simp only [Cond.eval]; rw [ea]; simp [hc, σa, h483]
    refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 16 472 (by norm_num) (by norm_num) (by norm_num))
      (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.skip _)), ?_, ?_, ?_, ?_⟩
    · exact hMk.mem hc (by simp [σa]) (fun c => by simp [σa]) (fun i => by simp [σa])
    · intro a ha; simp at ha; simp [σa, ha.1]
    · simp [σa]
    · simp [σa]
  · have c1 : (nle 459 483).eval σa := by
      simp only [Cond.eval]; rw [ea]; simp [hc, σa, h483]
    have hb : (((σa.tick.setN (arrAddr 16 (σa.tick.nat 472)) (σa.tick.nat 481)).tick.setN
        (arrAddr 17 ((σa.tick.setN (arrAddr 16 (σa.tick.nat 472)) (σa.tick.nat 481)).tick.nat 450))
        ((σa.tick.setN (arrAddr 16 (σa.tick.nat 472)) (σa.tick.nat 481)).tick.nat 472)).tick.nat
        450) + 1 ≤ ctx.M := by
      simp [σa, m450]; omega
    refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 16 472 (by norm_num) (by norm_num) (by norm_num))
      (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.seq _ _ _ _ _
        (.nset _ 16 472 481 (by norm_num) (by norm_num) (by norm_num))
        (.seq _ _ _ _ _ (.nset _ 17 450 472 (by norm_num) (by norm_num) (by norm_num))
          (.naddi _ 450 450 1 (by norm_num) (by norm_num) hb)))), ?_, ?_, ?_, ?_⟩
    · refine hMk.ins hc (fun c' => ?_) (fun i => ?_) ?_
      · simp [σa, h472, h481]
      · simp [σa, h472, m450]
      · simp [σa, m450]
    · intro a ha; simp at ha
      simp [σa, h472, m450, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
    · simp [σa]
    · simp [σa]
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
def CI0 (Ad : Load m → Assignment m k) (d : Load m) (σ : HState) : Prop :=
  σ.nat 455 = firstPositive d ∧ (∀ l : Fin m, σ.arr 18 l = d l) ∧
  (∀ j, inJ d j → σ.arr 20 j = par Ad d j) ∧
  (∀ l, ¬ inJ d l → σ.arr 21 l = (rootList d).idxOf l) ∧
  σ.nat 481 = 1 ∧ σ.nat 2 = m
theorem CI0.frA {Ad : Load m → Assignment m k} {d : Load m} {σ σ' : HState}
    {ls As : List ℕ} (h : CI0 Ad d σ) (hf : FrA ls As σ σ')
    (hls : ∀ a ∈ ls, a < 1024 ∧ a ≠ 455 ∧ a ≠ 481 ∧ a ≠ 2)
    (hAs : ∀ A ∈ As, A < 64 ∧ A ≠ 18 ∧ A ≠ 20 ∧ A ≠ 21) : CI0 Ad d σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hl : ∀ a ∈ ls, a < 1024 := fun a ha => (hls a ha).1
  refine ⟨?_, fun l => ?_, fun j hj => ?_, fun l hl' => ?_, ?_, ?_⟩
  · rw [hf.get (fun hm => (hls _ hm).2.1 rfl) (by norm_num)]; exact h1
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.1⟩)]; exact h2 l
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.1⟩)]; exact h3 j hj
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.2⟩)]; exact h4 l hl'
  · rw [hf.get (fun hm => (hls _ hm).2.2.1 rfl) (by norm_num)]; exact h5
  · rw [hf.get (fun hm => (hls _ hm).2.2.2 rfl) (by norm_num)]; exact h6
theorem CI.of0 {Ad : Load m → Assignment m k} {d : Load m} {σ : HState} (h : CI0 Ad d σ)
    {mask : ℕ} (h467 : σ.nat 467 = mask) (hm : mask < 2 ^ (rootList d).length) :
    CI Ad d mask σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h467, hm⟩
def EI {n : ℕ} (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) (d : Load m)
    (σ : HState) : Prop :=
  σ.nat 1 = k ∧ σ.nat 483 = 0 ∧ (∀ r : Fin k, σ.arr 19 r = Ad d r) ∧
  (∀ l : Fin m, σ.arr 3 l = ρ (.inl l)) ∧ (∀ r : Fin k, σ.arr 2 r = ρ (.inr r))
theorem EI.frA {ρ : Vertex m k ≃ Fin n} {Ad : Load m → Assignment m k} {d : Load m}
    {σ σ' : HState} {ls As : List ℕ} (h : EI ρ Ad d σ) (hf : FrA ls As σ σ')
    (hls : ∀ a ∈ ls, a < 1024 ∧ a ≠ 1 ∧ a ≠ 483)
    (hAs : ∀ A ∈ As, A < 64 ∧ A ≠ 19 ∧ A ≠ 3 ∧ A ≠ 2) : EI ρ Ad d σ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hl : ∀ a ∈ ls, a < 1024 := fun a ha => (hls a ha).1
  refine ⟨?_, ?_, fun r => ?_, fun l => ?_, fun r => ?_⟩
  · rw [hf.get (fun hm => (hls _ hm).2.1 rfl) (by norm_num)]; exact h1
  · rw [hf.get (fun hm => (hls _ hm).2.2 rfl) (by norm_num)]; exact h2
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.1⟩)]; exact h3 r
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.1⟩)]; exact h4 l
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.2⟩)]; exact h5 r
theorem Mk.frA {S : Finset ℕ} {σ σ' : HState} {ls As : List ℕ} (h : Mk S σ)
    (hf : FrA ls As σ σ') (hls : ∀ a ∈ ls, a < 1024 ∧ a ≠ 450)
    (hAs : ∀ A ∈ As, A < 64 ∧ A ≠ 16 ∧ A ≠ 17) : Mk S σ' := by
  have hl : ∀ a ∈ ls, a < 1024 := fun a ha => (hls a ha).1
  refine h.congr (hf.get (fun hm => (hls _ hm).2 rfl) (by norm_num)) (fun c => ?_) (fun i => ?_)
  · exact hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.1⟩) c
  · exact hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2⟩) i
noncomputable def gcode {n : ℕ} (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k)
    (d : Load m) (mask : ℕ) : ℕ :=
  code ((genSet Ad d mask).map ρ.toEmbedding)
theorem gcode_eq {n : ℕ} (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) (d : Load m)
    (mask : ℕ) : gcode ρ Ad d mask =
      (∑ l : Fin m, if color Ad d mask l then 2 ^ (ρ (.inl l) : ℕ) else 0) +
      ∑ r : Fin k, if color Ad d mask (Ad d r) then 2 ^ (ρ (.inr r) : ℕ) else 0 := by
  unfold gcode; rw [code_map]; simp [genSet]
theorem cost_mb (n : ℕ) : n * (10 * n + 21) + n * (3 * n + 9) + n * (3 * n + 10) + 12 ≤
    64 * (n + 1) ^ 2 := by nlinarith
theorem two_pow_le_four {n : ℕ} : 2 ^ (n + 1) * 2 ≤ 4 ^ (n + 1) := by
  rw [← pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
def LMB : List ℕ := [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450]
theorem maskBody_spec {ctx : Ctx} (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k)
    (d : Load m) (mask : ℕ) (S : Finset ℕ) (σ₀ : HState) (hci : CI Ad d mask σ₀)
    (hei : EI ρ Ad d σ₀) (hMk : Mk S σ₀) (hS : ∀ c ∈ S, c < 2 ^ n) (hmn : m ≤ n) (hkn : k ≤ n)
    (hM : 4 ^ (n + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) maskBody (fun σ => Mk (insert (gcode ρ Ad d mask) S) σ ∧
      FrA [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450]
        [22, 16, 17] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 64 * (n + 1) ^ 2 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  have hM2 : 2 ^ (n + 1) ≤ ctx.M := le_trans (by have := @two_pow_le_four n; omega) hM
  have hmM : 2 ^ (m + 1) ≤ ctx.M := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM2
  obtain ⟨σ1, e1, a1, a2, a3, a4⟩ := colors_spec (ctx := ctx) σ hci hmM σ rfl
  have hci1 := hci.frA a2 (by decide) (by decide)
  have hei1 := hei.frA a2 (by decide) (by decide)
  have hMk1 := hMk.frA a2 (by decide) (by decide)
  set σ2 := (σ1.setN 472 0).tick with hσ2
  have f2 : FrL [472] σ1 σ2 := fun a ha => by simp at ha; simp [σ2, ha]
  have hci2 := hci1.frA (FrL.toFrA (ls := [472]) (As := []) f2 (fun a h => Or.inl h))
    (by decide) (by decide)
  have hei2 := hei1.frA (FrL.toFrA (ls := [472]) (As := []) f2 (fun a h => Or.inl h))
    (by decide) (by decide)
  have hMk2 := hMk1.frA (FrL.toFrA (ls := [472]) (As := []) f2 (fun a h => Or.inl h))
    (by decide) (by decide)
  have hgc := code_lt ((genSet Ad d mask).map ρ.toEmbedding)
  have hgc' := gcode_eq ρ Ad d mask
  unfold gcode at hgc'
  obtain ⟨σ3, e3, b1, b2, b3, b4⟩ := codeL_spec (ctx := ctx) (n := n) σ2 (color Ad d mask)
    (fun l => ρ (.inl l)) 0 (by simp [σ2]) hci2.2.2.2.2.1 hci2.2.2.2.2.2.1
    (fun l => by rw [arr_def, f2.get (by simp), ← arr_def]; exact a1 l) hei2.2.2.2.1
    (fun l => (ρ (.inl l)).isLt) hmn hM2 (by
      have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    σ2 rfl
  have fb : FrA [458, 459, 461, 462, 472] [] σ2 σ3 := FrL.toFrA b2 (fun a h => Or.inl h)
  have hci3 := hci2.frA fb (by decide) (by decide)
  have hei3 := hei2.frA fb (by decide) (by decide)
  have hMk3 := hMk2.frA fb (by decide) (by decide)
  obtain ⟨σ4, e4, c1, c2, c3, c4⟩ := codeR_spec (ctx := ctx) (n := n) σ3 (color Ad d mask) (Ad d)
    (fun r => ρ (.inr r)) _ b1 hci3.2.2.2.2.1 hei3.1 hei3.2.2.1
    (fun l => by rw [arr_def, b2.get (by simp), f2.get (by simp), ← arr_def]; exact a1 l)
    hei3.2.2.2.2 (fun r => (ρ (.inr r)).isLt) hkn hM2 (by
      have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    σ3 rfl
  have fc : FrA [457, 459, 461, 462, 472] [] σ3 σ4 := FrL.toFrA c2 (fun a h => Or.inl h)
  have hci4 := hci3.frA fc (by decide) (by decide)
  have hei4 := hei3.frA fc (by decide) (by decide)
  have hMk4 := hMk3.frA fc (by decide) (by decide)
  have hcard : S.card + 1 ≤ ctx.M := by
    have : S ⊆ Finset.range (2 ^ n) := fun c hc => Finset.mem_range.2 (hS c hc)
    have := Finset.card_le_card this
    simp at this
    have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨σ5, e5, d1, d2, d3, d4⟩ := insertC_spec (ctx := ctx) σ4 S _ hMk4 c1 hci4.2.2.2.2.1
    hei4.2.1 hcard σ4 rfl
  refine ⟨σ5, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ (.nconst _ 472 0 (by norm_num) (Nat.zero_le _))
    (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 e5))), ?_, ?_, ?_, ?_⟩
  · unfold gcode; rw [hgc']; simpa using d1
  · have fd : FrA [459, 450] [16, 17] σ4 σ5 := FrL.toFrA d2 (by
      intro a ha; simp at ha
      rcases ha with h | h | h | h
      · left; simp [h]
      · left; simp [h]
      · right; exact ⟨16, by simp, _, h⟩
      · right; exact ⟨17, by simp, _, h⟩)
    have f2' : FrA [472] [] σ1 σ2 := FrL.toFrA f2 (fun a h => Or.inl h)
    exact ((((a2.mono (ls' := LMB) (As' := [22, 16, 17]) (by decide) (by decide)).trans
      (f2'.mono (ls' := LMB) (As' := [22, 16, 17]) (by decide) (by decide))).trans
      (fb.mono (ls' := LMB) (As' := [22, 16, 17]) (by decide) (by decide))).trans
      (fc.mono (ls' := LMB) (As' := [22, 16, 17]) (by decide) (by decide))).trans
      (fd.mono (ls' := LMB) (As' := [22, 16, 17]) (by decide) (by decide))
  · have h1 : m * (10 * m + 21) ≤ n * (10 * n + 21) := Nat.mul_le_mul hmn (by omega)
    have h2 : m * (3 * n + 9) ≤ n * (3 * n + 9) := Nat.mul_le_mul_right _ hmn
    have h3 : k * (3 * n + 10) ≤ n * (3 * n + 10) := Nat.mul_le_mul_right _ hkn
    have := cost_mb n
    simp [σ2] at b3
    omega
  · rw [d4, c4, b4]; simp [σ2, a4]
theorem maskLoop_spec {ctx : Ctx} (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k)
    (d : Load m) (S : Finset ℕ) (σ₀ : HState) (hci : CI0 Ad d σ₀)
    (hei : EI ρ Ad d σ₀) (hMk : Mk S σ₀) (hS : ∀ c ∈ S, c < 2 ^ n)
    (h465 : σ₀.nat 465 = (rootList d).length) (hmn : m ≤ n) (hkn : k ≤ n)
    (hM : 4 ^ (n + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) maskLoop (fun σ =>
      Mk (S ∪ (Finset.range (2 ^ (rootList d).length)).image (gcode ρ Ad d)) σ ∧
      FrA [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450, 466, 467]
        [22, 16, 17] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 3 * m + 5 + 2 ^ (rootList d).length * (64 * (n + 1) ^ 2 + 2) ∧
      σ.out = σ₀.out) := by
  rintro σ rfl
  have hlen := rootList_length_le d
  have hM2 : 2 ^ (n + 1) ≤ ctx.M := le_trans (by have := @two_pow_le_four n; omega) hM
  have hbM : 2 ^ ((rootList d).length + 1) ≤ ctx.M :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM2
  obtain ⟨σ1, e1, a1, a2, a3, a4⟩ := pow2_spec (ctx := ctx) (x := 466) (e := 465) (t := 462)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ
    (by rw [h465]; exact hbM) σ rfl
  rw [h465] at a1 a3
  set N := 2 ^ (rootList d).length with hN
  have fa : FrA [466, 462] [] σ σ1 := FrL.toFrA a2 (fun a h => Or.inl h)
  have hci1 := hci.frA fa (by decide) (by decide)
  have hei1 := hei.frA fa (by decide) (by decide)
  have hMk1 := hMk.frA fa (by decide) (by decide)
  have hNM : N ≤ ctx.M := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hbM
  have hcode : ∀ c ∈ S ∪ (Finset.range N).image (gcode ρ Ad d), c < 2 ^ n := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact hS c h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h; exact code_lt _
  have LS : [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450, 466, 467] =
      [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450, 466, 467] := rfl
  have hloop : HT ctx (fun τ => τ = σ1) (forUp 467 466 maskBody)
    (fun τ => Mk (S ∪ (Finset.range N).image (gcode ρ Ad d)) τ ∧
      FrA [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450, 466, 467]
        [22, 16, 17] σ1 τ ∧ τ.clk ≤ σ1.clk + 2 + N * (64 * (n + 1) ^ 2 + 2) ∧ τ.out = σ1.out) := by
   refine ht_forUp N
    (fun j τ => Mk (S ∪ (Finset.range j).image (gcode ρ Ad d)) τ ∧
      FrA [458, 468, 469, 470, 476, 459, 471, 477, 478, 480, 472, 461, 462, 457, 450, 466, 467]
        [22, 16, 17] σ1 τ ∧ τ.clk ≤ σ1.clk + 1 + j * (64 * (n + 1) ^ 2 + 2) ∧ τ.out = σ1.out)
    (by norm_num) (by norm_num) (by norm_num) hNM ?_ ?_ ?_
   · rintro τ rfl
     refine ⟨a1, ?_, ?_, by simp, by simp⟩
     · have : S ∪ (Finset.range 0).image (gcode ρ Ad d) = S := by simp
       rw [this]
       exact hMk1.frA (ls := [467]) (As := []) (fun a ha _ => by simp at ha; simp [ha])
         (by decide) (by decide)
     · intro a ha _; simp at ha; simp [ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
   · intro j hj σ' ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
     subst hσ
     have hciτ : CI Ad d j τ.tick := CI.of0 (hci1.frA q2 (by decide) (by decide)) hτi hj
     have heiτ : EI ρ Ad d τ.tick := hei1.frA q2 (by decide) (by decide)
     obtain ⟨σ', e, r1, r2, r3, r4⟩ := maskBody_spec (ctx := ctx) ρ Ad d j _ τ.tick hciτ heiτ q1
       (fun c hc => hcode c (Finset.union_subset_union (le_refl _) (Finset.image_subset_image
         (Finset.range_subset_range.2 (le_of_lt hj))) hc)) hmn hkn hM τ.tick rfl
     refine ⟨σ', e, by rw [r2.get (a := 467) (by decide) (by norm_num)]; exact hτi,
       by rw [r2.get (a := 466) (by decide) (by norm_num)]; exact hτe, ?_, ?_, ?_, ?_⟩
     · have : S ∪ (Finset.range (j + 1)).image (gcode ρ Ad d) =
           insert (gcode ρ Ad d j) (S ∪ (Finset.range j).image (gcode ρ Ad d)) := by
         rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
       rw [this]
       exact r1.frA (ls := [467]) (As := []) (fun a ha _ => by simp at ha; simp [ha])
         (by decide) (by decide)
     · intro a ha hb
       simp only [tick_nat, setN_nat]
       rw [if_neg (fun h => ha (by simp [h]))]
       rw [r2 a (fun h => ha (by simp at h ⊢; omega)) hb]
       exact q2 a ha hb
     · simp; simp at r3; nlinarith
     · simp [r4, q4]
   · rintro τ ⟨q1, q2, q3, q4⟩ _ _
     exact ⟨q1, q2, by simp; omega, q4⟩
  obtain ⟨σ2, e2, b1, b2, b3, b4⟩ := hloop σ1 rfl
  refine ⟨σ2, .seq _ _ _ _ _ e1 e2, b1, ?_, ?_, ?_⟩
  · exact (fa.mono (by decide) (by decide)).trans b2
  · omega
  · rw [b4, a4]
end PTSP.P4

end


