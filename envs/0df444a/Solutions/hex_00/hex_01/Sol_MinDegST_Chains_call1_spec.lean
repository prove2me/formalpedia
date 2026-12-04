-- Prove2me | solution 1 for MinDegST.Chains.call1_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:02:14.71643+00:00
-- url     : https://prove2.me/submissions/170ac93e-95e7-4495-a7e9-81dce62bd1c5

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-- **Counted loop rule**: register `x` holds the iteration number `m`, register `y` holds `N`,
the body (cost at most `c`) advances `x` by one and keeps `y`. -/
theorem r_count {V x y N c : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (h0 : I 0 σ) (hx : σ x = 0) (hy : σ y = N)
    (hstep : ∀ m < N, ∀ σ, I m σ → σ x = m → σ y = N →
      Runs V body σ (fun k σ' => k ≤ c ∧ I (m + 1) σ' ∧ σ' x = (m + 1 : ℕ) ∧ σ' y = N))
    (hQ : ∀ k σ', k ≤ N * (c + 2) + 1 → I N σ' → σ' x = N → σ' y = N → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  refine r_while (fun σ => ∃ m ≤ N, I m σ ∧ σ x = (m : ℕ) ∧ σ y = N)
    (fun σ => (N - (σ x).toNat) * (c + 2)) ⟨0, by omega, h0, by simpa using hx, hy⟩ ?_ ?_
  · rintro τ ⟨m, hm, hI, hxm, hyN⟩ hlt
    have hmN : m < N := by rw [hxm, hyN] at hlt; exact_mod_cast hlt
    refine r_mono (hstep m hmN τ hI hxm hyN) ?_
    rintro k τ' ⟨hk, hI', hx', hy'⟩
    refine ⟨⟨m + 1, by omega, hI', hx', hy'⟩, ?_⟩
    simp only [hx', hxm, Int.toNat_natCast]
    have e : N - m = (N - (m + 1)) + 1 := by omega
    rw [e, add_mul, one_mul]
    omega
  · rintro k τ ⟨m, hm, hI, hxm, hyN⟩ hnlt hk
    have hmN : m = N := by
      rw [hxm, hyN] at hnlt
      have : ¬ m < N := by exact_mod_cast hnlt
      omega
    subst hmN
    refine hQ k τ ?_ hI hxm hyN
    simp only [hx, Int.toNat_zero, Nat.sub_zero] at hk
    omega

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.L161

open MinDegST.RAM MinDegST.Enc Function

variable {V : ℕ}

theorem r_mulN {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop} {d a b : ℕ} (x y : ℕ) (ha : σ a = x)
    (hb : σ b = y) (hV : x * y ≤ V) (h : Q 1 (update σ d ((x * y : ℕ) : ℤ))) :
    Runs V (.mul d a b) σ Q := by
  refine r_mul ?_ ?_
  · rw [ha, hb, Int.natAbs_mul]; simpa using hV
  · rwa [ha, hb, ← Nat.cast_mul]

theorem copyW_spec {V s d c S D L : ℕ} {σ : Regs} {l : List ℤ} (hs : σ s = (S : ℤ))
    (hd : σ d = (D : ℤ)) (hc : σ c = (L : ℤ)) (h1 : σ 116 = ((1 : ℕ) : ℤ)) (hl : l.length = L)
    (hsrc : ∀ i (h : i < l.length), σ (S + i) = l[i])
    (hreg : s ≠ 140 ∧ s ≠ 141 ∧ s ≠ 142 ∧ d ≠ 140 ∧ d ≠ 141 ∧ d ≠ 142 ∧ c ≠ 140 ∧ c ≠ 141 ∧
      c ≠ 142 ∧ s < 200 ∧ d < 200 ∧ c < 200)
    (hS : 200 ≤ S) (hD : 200 ≤ D) (hdis : S + L ≤ D ∨ D + L ≤ S)
    (hV : S + D + L + 10 ≤ V) (hvals : ∀ z ∈ l, z.natAbs ≤ V) :
    Runs V (copyW s d c) σ (fun k σ' => k ≤ 7 * L + 5 ∧
      (∀ i (h : i < l.length), σ' (D + i) = l[i]) ∧
      (∀ y, y ≠ 140 → y ≠ 141 → y ≠ 142 → (y < D ∨ D + L ≤ y) → σ' y = σ y)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, ls, ld, lc⟩ := hreg
  unfold copyW
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update σ 140 ((0 : ℕ) : ℤ) with hσ1
  refine r_count (N := L) (c := 5)
    (fun m τ => (∀ i (h : i < l.length), i < m → τ (D + i) = l[i]) ∧
      (∀ y, y ≠ 140 → y ≠ 141 → y ≠ 142 → (y < D ∨ D + L ≤ y) → τ y = σ y))
    ⟨fun i _ h => absurd h (Nat.not_lt_zero _), fun y y1 _ _ _ => by rw [hσ1, update_of_ne y1]⟩
    (by rw [hσ1, update_self]; rfl)
    (by rw [hσ1, update_of_ne r7]; exact hc) (fun m hm τ hI t140 tc => ?_)
    (fun k σ' hk hI _ _ => ⟨by omega, fun i hi => hI.1 i hi (by omega), hI.2⟩)
  · obtain ⟨hdone, hfr⟩ := hI
    have keep : ∀ y, y < 200 → y ≠ 140 → y ≠ 141 → y ≠ 142 → τ y = σ y := fun y hy a b c' =>
      hfr y a b c' (Or.inl (by omega))
    have src : τ (S + m) = l[m]'(by omega) := by
      rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
      exact hsrc m (by omega)
    refine r_seq (r_addN S m (by rw [keep s ls r1 r2 r3]; exact hs) t140 (by omega) ?_)
    refine r_seq (r_loadN (S + m) (l[m]'(by omega)) (by rw [update_self])
      (by rw [update_of_ne (by omega)]; exact src) ?_)
    refine r_seq (r_addN D m
      (by rw [update_of_ne r5, update_of_ne r5, keep d ld r4 r5 r6]; exact hd)
      (by rw [update_of_ne (by omega), update_of_ne (by omega)]; exact t140) (by omega) ?_)
    refine r_seq (r_storeN (D + m) (l[m]'(by omega)) (by rw [update_self])
      (by rw [update_of_ne (by omega), update_self]) ?_)
    set τ4 := update (update (update (update τ 141 ((S + m : ℕ) : ℤ)) 141 (l[m]'(by omega))) 142
      ((D + m : ℕ) : ℤ)) (D + m) (l[m]'(by omega)) with hτ4
    have q : ∀ y, y ≠ 141 → y ≠ 142 → y ≠ D + m → τ4 y = τ y := fun y a b c' => by
      rw [hτ4, update_of_ne c', update_of_ne b, update_of_ne a, update_of_ne a]
    have u140 : τ4 140 = (m : ℤ) := by rw [q 140 (by omega) (by omega) (by omega)]; exact t140
    have u116 : τ4 116 = ((1 : ℕ) : ℤ) := by
      rw [q 116 (by omega) (by omega) (by omega), keep 116 (by omega) (by omega) (by omega)
        (by omega)]
      exact h1
    refine r_addN m 1 u140 u116 (by omega) ?_
    refine ⟨by omega, ⟨fun i hi him => ?_, fun y a b c' e => ?_⟩, by rw [update_self], ?_⟩
    · rw [update_of_ne (by omega)]
      by_cases e : i = m
      · subst e; rw [hτ4, update_self]
      · rw [q _ (by omega) (by omega) (by omega)]
        exact hdone i hi (by omega)
    · rw [update_of_ne a, q y b c' (by omega)]
      exact hfr y a b c' e
    · rw [update_of_ne r7, q c r8 r9 (by omega)]
      exact tc

end MinDegST.L161
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.L161

open MinDegST.RAM MinDegST.Enc Function

variable {C : Consts} {V n k B : ℕ}

theorem _root_.MinDegST.Chains.chk_call1_spec {m a θ V1 V2 b1 b2 H : ℕ} {σ : Regs} {Bd len : ℕ} {Good : List ℤ → Prop}
    (h : DReg n m k a B σ) (hs : DSize V1 V2 b1 b2 H σ) (hθ : σ 125 = (θ : ℤ))
    {fsp : List ℕ} (hfs : Seg σ (B + 3 + 2 * m + 2) fsp) (hfl : fsp.length = 2 * a)
    (s : CallSpec C.c3 len V1 (C.N1 * (n + 1)) ([n, k, θ, a] ++ fsp) Bd Good)
    (hz : ∀ y, b1 ≤ y → σ y = 0) (hB : 200 ≤ B) (hb1 : B + 3 + 2 * m + 2 + 2 * a < b1)
    (hV : 2 * b1 + V1 * V1 + 2 * V1 + 2 + C.N1 * (n + 1) + C.N1 + n + k + θ + 10 * a + 20 ≤ V) :
    Runs V (call1S C) σ (fun t σ' =>
      t ≤ (4 * len + 48) * (Bd + 1) + 5 + (14 * a + 40) ∧
      (∀ y, (y < 100 ∨ 116 ≤ y) → (y < 133 ∨ 143 ≤ y) → (y < b1 ∨ b1 + V1 < y) → σ' y = σ y) ∧
      ∃ out : List ℤ, Good out ∧ ∀ l : List ℕ, out = Z l → l ≠ [] →
        σ' b1 = (l.length : ℤ) ∧ Seg σ' (b1 + 1) l ∧ l.length ≤ V1 ∧ (∀ x ∈ l, x ≤ V1)) := by
  have lenW := s.lenle
  have valW := s.vals
  have lI : ([n, k, θ, a] ++ fsp).length = 4 + 2 * a := by simp [hfl]; omega
  rw [lI] at lenW
  unfold call1S
  refine r_seq (r_addN a a h.r120 h.r120 (by omega) ?_)
  refine r_seq (r_constN 4 (by omega) ?_)
  refine r_seq (r_addN 4 (a + a) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_storeN b1 ((4 + (a + a) : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, hs.r126])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN b1 1 (by simp (disch := omega) only [update_of_ne, hs.r126])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  refine r_seq (r_storeN (b1 + 1) (n : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r117]) ?_)
  refine r_seq (r_addN (b1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  refine r_seq (r_storeN (b1 + 1 + 1) (k : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r119]) ?_)
  refine r_seq (r_addN (b1 + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  refine r_seq (r_storeN (b1 + 1 + 1 + 1) (θ : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hθ]) ?_)
  refine r_seq (r_addN (b1 + 1 + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  refine r_seq (r_storeN (b1 + 1 + 1 + 1 + 1) (a : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r120]) ?_)
  refine r_seq (r_addN (b1 + 1 + 1 + 1 + 1) 1
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  set σ1 := update (update (update (update (update (update (update (update (update (update (update
    (update (update σ 136 ((a + a : ℕ) : ℤ)) 133 ((4 : ℕ) : ℤ)) 133
    ((4 + (a + a) : ℕ) : ℤ)) b1 ((4 + (a + a) : ℕ) : ℤ)) 137 ((b1 + 1 : ℕ) : ℤ)) (b1 + 1) (n : ℤ))
    137 ((b1 + 1 + 1 : ℕ) : ℤ)) (b1 + 1 + 1) (k : ℤ)) 137 ((b1 + 1 + 1 + 1 : ℕ) : ℤ))
    (b1 + 1 + 1 + 1) (θ : ℤ)) 137 ((b1 + 1 + 1 + 1 + 1 : ℕ) : ℤ)) (b1 + 1 + 1 + 1 + 1) (a : ℤ))
    137 ((b1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) with hσ1
  have g0 : σ1 b1 = ((4 + 2 * a : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]; congr 1; omega
  have g1 : σ1 (b1 + 1) = (n : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g2 : σ1 (b1 + 1 + 1) = (k : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g3 : σ1 (b1 + 1 + 1 + 1) = (θ : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g4 : σ1 (b1 + 1 + 1 + 1 + 1) = (a : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g137 : σ1 137 = ((b1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g136 : σ1 136 = ((2 * a : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]; congr 1; omega
  have fr1 : ∀ y, y ≠ 133 → y ≠ 136 → y ≠ 137 → (y < b1 ∨ b1 + 5 ≤ y) → σ1 y = σ y := by
    intro y a1 a2 a3 a4
    rw [hσ1]
    repeat rw [update_of_ne (by omega)]
  clear hσ1
  have fsv : ∀ x ∈ Z fsp, x.natAbs ≤ V := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    have := valW v (List.mem_append_right _ hv)
    have : V1 ≤ V1 * V1 := Nat.le_mul_self _
    simp only [Int.natAbs_natCast]; omega
  have V1sq : V1 ≤ V1 * V1 := Nat.le_mul_self _
  refine r_seq (r_mono (copyW_spec (V := V) (s := 123) (d := 137) (c := 136)
    (S := B + 3 + 2 * m + 2) (D := b1 + 5) (L := 2 * a) (σ := σ1) (l := Z fsp)
    (by rw [fr1 123 (by omega) (by omega) (by omega) (by omega)]; exact h.r123)
    (by rw [g137]) g136
    (by rw [fr1 116 (by omega) (by omega) (by omega) (by omega)]; exact h.r116)
    (by simp [hfl]) (fun i hi => by
      rw [List.length_map] at hi
      rw [fr1 _ (by omega) (by omega) (by omega) (by omega), hfs i hi, List.getElem_map])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) fsv) ?_)
  rintro t2 σ2 ⟨ht2, cp, fr2⟩
  have fr2' : ∀ y, (y < 133 ∨ 143 ≤ y) → (y < b1 ∨ b1 + 5 + 2 * a ≤ y) → σ2 y = σ y := by
    intro y a1 a2
    rw [fr2 y (by omega) (by omega) (by omega) (by omega),
      fr1 y (by omega) (by omega) (by omega) (by omega)]
  have low : ∀ y, b1 ≤ y → y < b1 + 5 → σ2 y = σ1 y := fun y a1 a2 =>
    fr2 y (by omega) (by omega) (by omega) (by omega)
  have e126 : σ2 126 = (b1 : ℤ) := by rw [fr2' 126 (by omega) (by omega)]; exact hs.r126
  have e127 : σ2 127 = (V1 : ℤ) := by rw [fr2' 127 (by omega) (by omega)]; exact hs.r127
  have e117 : σ2 117 = (n : ℤ) := by rw [fr2' 117 (by omega) (by omega)]; exact h.r117
  have e116 : σ2 116 = ((1 : ℕ) : ℤ) := by rw [fr2' 116 (by omega) (by omega)]; exact h.r116
  refine r_seq (r_copy ?_)
  rw [e126]
  refine r_seq (r_copy ?_)
  rw [show update σ2 100 (b1 : ℤ) 127 = (V1 : ℤ) by rw [update_of_ne (by omega)]; exact e127]
  refine r_seq (r_addN n 1 (by simp (disch := omega) only [update_of_ne, e117])
    (by simp (disch := omega) only [update_of_ne, e116]) (by omega) ?_)
  refine r_seq (r_constN C.N1 (by omega) ?_)
  have T1V : C.N1 * (n + 1) ≤ V := by omega
  refine r_seq (r_mulN C.N1 (n + 1) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) T1V ?_)
  set σ3 := update (update (update (update (update σ2 100 (b1 : ℤ)) 106 (V1 : ℤ)) 134
    ((n + 1 : ℕ) : ℤ)) 133 (C.N1 : ℤ)) 105 ((C.N1 * (n + 1) : ℕ) : ℤ) with hσ3
  have h100 : σ3 100 = (b1 : ℤ) := by
    rw [hσ3]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have h106 : σ3 106 = (V1 : ℤ) := by
    rw [hσ3]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have h105 : σ3 105 = ((C.N1 * (n + 1) : ℕ) : ℤ) := by rw [hσ3, update_self]
  have fr3 : ∀ y, y ≠ 100 → y ≠ 105 → y ≠ 106 → y ≠ 133 → y ≠ 134 → σ3 y = σ2 y := by
    intro y a1 a2 a3 a4 a5
    rw [hσ3]
    repeat rw [update_of_ne (by omega)]
  clear hσ3
  clear_value σ3
  have blk : ∀ y, b1 ≤ y → σ3 y = σ2 y := fun y a =>
    fr3 y (by omega) (by omega) (by omega) (by omega) (by omega)
  refine r_mono (s.run b1 V _ h100 h106 h105 (by omega) (by omega) T1V
    (by rw [blk _ le_rfl, low _ le_rfl (by omega), g0, lI]) ?_ ?_) ?_
  · intro i hi
    rw [lI] at hi
    rw [blk _ (by omega)]
    match i, hi with
    | 0, _ => rw [Nat.add_zero, low _ (by omega) (by omega), g1]; rfl
    | 1, _ => rw [low _ (by omega) (by omega), g2]; rfl
    | 2, _ => rw [show b1 + 1 + 2 = b1 + 1 + 1 + 1 by omega, low _ (by omega) (by omega), g3]; rfl
    | 3, _ =>
      rw [show b1 + 1 + 3 = b1 + 1 + 1 + 1 + 1 by omega, low _ (by omega) (by omega), g4]; rfl
    | j + 4, hj =>
      have := cp j (by simp [hfl]; omega)
      rw [List.getElem_map] at this
      rw [show b1 + 1 + (j + 4) = b1 + 5 + j by omega, this]
      rfl
  · intro j hj _
    rw [lI] at hj
    rw [blk _ (by omega), fr2' _ (by omega) (by omega)]
    exact hz _ (by omega)
  · rintro t3 σ4 ⟨ht3, fr4, out⟩
    refine ⟨?_, ?_, out⟩
    · omega
    · intro y a1 a2 a3
      rw [fr4 y (by omega) a3, fr3 y (by omega) (by omega) (by omega) (by omega) (by omega),
        fr2 y (by omega) (by omega) (by omega) (by omega),
        fr1 y (by omega) (by omega) (by omega) (by omega)]

end MinDegST.L161
end

theorem solution : type_of% @MinDegST.Chains.chk_call1_spec := @MinDegST.Chains.chk_call1_spec
