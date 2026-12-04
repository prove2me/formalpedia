-- Prove2me | solution 1 for MinDegST.Chains.mols_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:22:44.243034+00:00
-- url     : https://prove2.me/submissions/6ae7e8ba-2969-4dfd-a4b7-a59277b5dc09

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

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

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

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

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

theorem Arr.frame {σ σ' : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f)
    (e : ∀ x, a ≤ x → x < a + len → σ' x = σ x) : Arr σ' a len f := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Arr.update {σ : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f) (i v : ℕ) :
    Arr (Function.update σ (a + i) (v : ℤ)) a len (Function.update f i v) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne (by omega), update_of_ne e]; exact h j hj

theorem Seg.get {σ : Regs} {a x p : ℕ} {I pre post : List ℕ} (h : Seg σ a I)
    (e : I = pre ++ x :: post) (hp : p = a + pre.length) : σ p = (x : ℤ) := by
  subst e hp
  rw [h pre.length (by simp)]
  simp

theorem triples_length (ms : List (ℕ × ℕ × ℕ)) : (triples ms).length = 3 * ms.length := by
  induction ms with
  | nil => rfl
  | cons e t ih =>
    simp only [triples, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem triples_get {σ : Regs} {a : ℕ} {ms : List (ℕ × ℕ × ℕ)} (h : Seg σ a (triples ms)) (i : ℕ)
    (hi : i < ms.length) : σ (a + 3 * i) = ((ms[i]).1 : ℤ) ∧ σ (a + 3 * i + 1) = ((ms[i]).2.1 : ℤ) ∧
      σ (a + 3 * i + 2) = ((ms[i]).2.2 : ℤ) := by
  have e : triples ms = triples (ms.take i) ++ (ms[i]).1 :: (ms[i]).2.1 :: (ms[i]).2.2 ::
      triples (ms.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i ms, List.drop_eq_getElem_cons hi]
    unfold triples
    rw [List.flatMap_append, List.flatMap_cons]
    rfl
  have l : (triples (ms.take i)).length = 3 * i := by
    rw [triples_length, List.length_take]; omega
  refine ⟨h.get e (by omega), h.get (pre := triples (ms.take i) ++ [(ms[i]).1])
    (post := (ms[i]).2.2 :: triples (ms.drop (i + 1))) ?_ (by simp [l]; omega),
    h.get (pre := triples (ms.take i) ++ [(ms[i]).1, (ms[i]).2.1])
    (post := triples (ms.drop (i + 1))) ?_ (by simp [l]; omega)⟩
  · rw [e]; simp
  · rw [e]; simp

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

set_option maxHeartbeats 2000000 in
theorem _root_.MinDegST.Chains.chk_mols_spec {V n H ma : ℕ} {σ : Regs} {ms : List (ℕ × ℕ × ℕ)} {reg : ℕ → ℕ}
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (h11 : σ 11 = ((0 : ℕ) : ℤ)) (h12 : σ 12 = ((2 : ℕ) : ℤ))
    (h21 : σ 21 = ((H + n : ℕ) : ℤ)) (h22 : σ 22 = ((H + 2 * n : ℕ) : ℤ))
    (h23 : σ 23 = ((H + 3 * n : ℕ) : ℤ)) (h24 : σ 24 = ((H + 4 * n : ℕ) : ℤ))
    (h35 : σ 35 = (ma : ℤ)) (hmol : Seg σ ma (ms.length :: triples ms))
    (hlt : ∀ m ∈ ms, m.2.1 < n ∧ m.2.2 < n) (hnd : (ms.map fun m => m.2.1).Nodup)
    (hlen : ms.length ≤ n)
    (hreg : Arr σ (H + n) n reg) (hregle : ∀ v, reg v ≤ n)
    (hz1 : Arr σ (H + 2 * n) n (fun _ => 0)) (hz2 : Arr σ (H + 4 * n) n (fun _ => 0))
    (hH : 100 ≤ H) (hmaH : ma + 3 * ms.length + 1 ≤ H) (hma : 100 ≤ ma)
    (hV : H + 6 * n + 10 ≤ V) :
    Runs V mols σ (fun t σ' => t ≤ 30 * ms.length + 10 ∧
      (∃ pc ent, MInv n H ms reg σ ms.length pc ent σ')) := by
  have hc : σ ma = (ms.length : ℤ) := by
    have := hmol 0 (by simp)
    first
      | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
      | simpa using this
  have htr : Seg σ (ma + 1) (triples ms) := by
    intro i hi
    have := hmol (i + 1) (by simpa using hi)
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    first
      | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
      | simpa using this
  unfold mols
  refine r_seq (r_loadN ma (ms.length : ℤ) h35 hc ?_)
  refine r_seq (r_addN ma 1 (by simp (disch := omega) only [update_of_ne, h35])
    (by simp (disch := omega) only [update_of_ne, h10]) (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update (update (update (update σ 60 (ms.length : ℤ)) 61 ((ma + 1 : ℕ) : ℤ)) 62
    ((0 : ℕ) : ℤ)) 70 ((0 : ℕ) : ℤ) with hσ1
  have o1 : ∀ a, a ≠ 60 → a ≠ 61 → a ≠ 62 → a ≠ 70 → σ1 a = σ a := fun a a1 a2 a3 a4 => by
    rw [hσ1, update_of_ne a4, update_of_ne a3, update_of_ne a2, update_of_ne a1]
  have s60 : σ1 60 = (ms.length : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have s61 : σ1 61 = ((ma + 1 + 3 * 0 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have s62 : σ1 62 = 0 := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; rfl
  have s70 : σ1 70 = ((0 : ℕ) : ℤ) := by rw [hσ1, update_self]
  refine r_count (N := ms.length) (c := 26) (fun i τ => (∃ pc ent, MInv n H ms reg σ i pc ent τ) ∧
      τ 61 = ((ma + 1 + 3 * i : ℕ) : ℤ))
    ⟨⟨fun _ => 0, fun _ => 0, ?_, by simp, fun _ _ => rfl, ?_, fun _ => Or.inl rfl, by simp,
      fun _ _ h => absurd h (Nat.not_lt_zero _), s70, fun a a1 _ => o1 a (by omega) (by omega)
      (by omega) (by omega)⟩, s61⟩
    s62 s60 ?_ ?_
  · exact hz1.frame (fun x h1 h2 => o1 x (by omega) (by omega) (by omega) (by omega))
  · exact hz2.frame (fun x h1 h2 => o1 x (by omega) (by omega) (by omega) (by omega))
  swap
  · rintro k σ' hk ⟨h, _⟩ _ _
    exact ⟨by omega, h⟩
  rintro i hi τ ⟨⟨pc, ent, h⟩, h61⟩ h62 h60
  have reg_ : ∀ x, x < 60 → τ x = σ x := fun x hx => h.frame x (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [reg_ 10 (by omega)]; exact h10
  have t11 : τ 11 = ((0 : ℕ) : ℤ) := by rw [reg_ 11 (by omega)]; exact h11
  have t12 : τ 12 = ((2 : ℕ) : ℤ) := by rw [reg_ 12 (by omega)]; exact h12
  have t21 : τ 21 = ((H + n : ℕ) : ℤ) := by rw [reg_ 21 (by omega)]; exact h21
  have t22 : τ 22 = ((H + 2 * n : ℕ) : ℤ) := by rw [reg_ 22 (by omega)]; exact h22
  have t23 : τ 23 = ((H + 3 * n : ℕ) : ℤ) := by rw [reg_ 23 (by omega)]; exact h23
  have t24 : τ 24 = ((H + 4 * n : ℕ) : ℤ) := by rw [reg_ 24 (by omega)]; exact h24
  obtain ⟨tag, x, y, hm⟩ : ∃ tag x y, ms[i] = (tag, x, y) := ⟨_, _, _, rfl⟩
  have xn : x < n := by have := (hlt _ (List.getElem_mem hi)).1; rwa [hm] at this
  have yn : y < n := by have := (hlt _ (List.getElem_mem hi)).2; rwa [hm] at this
  have tg := triples_get htr i hi
  rw [hm] at tg
  have inp : ∀ a, ma + 1 ≤ a → a < ma + 1 + 3 * ms.length → τ a = σ a := fun a h1 h2 =>
    h.frame a (by omega) (by omega)
  have c1 : τ (ma + 1 + 3 * i) = (tag : ℤ) := by rw [inp _ (by omega) (by omega)]; exact tg.1
  have c2 : τ (ma + 1 + 3 * i + 1) = (x : ℤ) := by rw [inp _ (by omega) (by omega)]; exact tg.2.1
  have c3 : τ (ma + 1 + 3 * i + 1 + 1) = (y : ℤ) := by
    rw [inp _ (by omega) (by omega)]; exact tg.2.2
  -- facts about the molecule being processed
  have fresh : ∀ m ∈ ms.take i, m.2.1 ≠ x := by
    intro m hmem e
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hmem
    rw [List.length_take] at hl
    rw [List.getElem_take] at e
    have := (List.Nodup.getElem_inj_iff hnd (i := l) (j := i)
      (hi := by simp; omega) (hj := by simpa using hi)).1 (by simp [e, hm])
    omega
  have etake : ms.take (i + 1) = ms.take i ++ [(tag, x, y)] := by
    rw [List.take_succ_eq_append_getElem hi, hm]
  unfold molBody
  refine r_seq (r_loadN (ma + 1 + 3 * i) (tag : ℤ) h61 c1 ?_)
  refine r_seq (r_addN (ma + 1 + 3 * i) 1 (by simp (disch := omega) only [update_of_ne, h61])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_loadN (ma + 1 + 3 * i + 1) (x : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, c2]) ?_)
  refine r_seq (r_addN (ma + 1 + 3 * i + 1) 1
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_loadN (ma + 1 + 3 * i + 1 + 1) (y : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, c3]) ?_)
  refine r_seq (r_addN (ma + 1 + 3 * i + 1 + 1) 1
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_addN (H + 2 * n) x (by simp (disch := omega) only [update_of_ne, t22])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  set τ1 := update (update (update (update (update (update (update τ 63 (tag : ℤ)) 61
    ((ma + 1 + 3 * i + 1 : ℕ) : ℤ)) 64 (x : ℤ)) 61 ((ma + 1 + 3 * i + 1 + 1 : ℕ) : ℤ)) 65
    (y : ℤ)) 61 ((ma + 1 + 3 * i + 1 + 1 + 1 : ℕ) : ℤ)) 66 ((H + 2 * n + x : ℕ) : ℤ) with hτ1
  have p1 : ∀ a, a ≠ 61 → a ≠ 63 → a ≠ 64 → a ≠ 65 → a ≠ 66 → τ1 a = τ a := by
    intro a a1 a2 a3 a4 a5
    rw [hτ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5]
  have p61 : τ1 61 = ((ma + 1 + 3 * (i + 1) : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]; congr 1
  have p63 : τ1 63 = (tag : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p64 : τ1 64 = (x : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p65 : τ1 65 = (y : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p66 : τ1 66 = ((H + 2 * n + x : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  clear_value τ1
  have q1 : ∀ a, a < 60 → τ1 a = τ a := fun a ha =>
    p1 a (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the effect of the branch
  have branch : Runs V (.ifle 63 11 (.seq (.add 67 65 12) (.store 66 67)) specialMol) τ1
      (fun t σ' => t ≤ 11 ∧
        Arr σ' (H + 2 * n) n (update pc x (srcCode (tag, x, y))) ∧
        (∃ ent', Arr σ' (H + 4 * n) n ent' ∧ (∀ j, ent' j = 0 ∨ ent' j = 1) ∧
          (∀ j, ent' j = 1 ↔ ent j = 1 ∨ (tag ≠ 0 ∧ reg x = j + 1))) ∧
        (∀ a, a ≠ 66 → a ≠ 67 → a ≠ 68 → a ≠ 71 → (a < H + 2 * n ∨ H + 3 * n ≤ a) →
          (a < H + 4 * n ∨ H + 5 * n ≤ a) → σ' a = τ1 a)) := by
    have par1 : Arr τ1 (H + 2 * n) n pc :=
      h.par.frame (fun a h1 h2 => p1 a (by omega) (by omega) (by omega) (by omega) (by omega))
    have ent1' : Arr τ1 (H + 4 * n) n ent :=
      h.enta.frame (fun a h1 h2 => p1 a (by omega) (by omega) (by omega) (by omega) (by omega))
    refine r_ifle (fun hle => ?_) (fun hle => ?_)
    · have tag0 : tag = 0 := by
        rw [p63, q1 11 (by omega), t11] at hle
        exact_mod_cast Nat.le_zero.1 (by exact_mod_cast hle)
      have code : srcCode (tag, x, y) = y + 2 := by simp [srcCode, tag0]
      refine r_seq (r_addN y 2 p65 (by rw [q1 12 (by omega)]; exact t12) (by omega) ?_)
      refine r_storeN (H + 2 * n + x) ((y + 2 : ℕ) : ℤ)
        (by simp (disch := omega) only [update_of_ne, p66])
        (by simp (disch := omega) only [update_self]) ?_
      refine ⟨by omega, ?_, ⟨ent, ?_, h.ent01, fun j => by simp [tag0]⟩, ?_⟩
      · rw [code]
        exact (par1.frame (fun a h1 h2 => update_of_ne (by omega) _ _)).update x (y + 2)
      · refine ent1'.frame (fun a h1 h2 => ?_)
        rw [update_of_ne (by omega), update_of_ne (by omega)]
      · intro a a1 a2 a3 a4 a5 a6
        rw [update_of_ne (by omega), update_of_ne a2]
    · have tag1 : tag ≠ 0 := by
        rw [p63, q1 11 (by omega), t11] at hle
        intro e; exact hle (by simp [e])
      have code : srcCode (tag, x, y) = 1 := by simp [srcCode, tag1]
      unfold specialMol
      refine r_seq (r_storeN (H + 2 * n + x) ((1 : ℕ) : ℤ) p66 (by rw [q1 10 (by omega)]; exact t10) ?_)
      refine r_seq (r_addN (H + n) x
        (by simp (disch := omega) only [update_of_ne, q1 21 (by omega), t21])
        (by simp (disch := omega) only [update_of_ne, p64]) (by omega) ?_)
      have rx : τ1 (H + n + x) = (reg x : ℤ) := by
        rw [p1 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          h.frame _ (by omega) (by omega)]
        exact hreg x xn
      refine r_seq (r_loadN (H + n + x) (reg x : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, rx]) ?_)
      set τ2 := update (update (update τ1 (H + 2 * n + x) ((1 : ℕ) : ℤ)) 68 ((H + n + x : ℕ) : ℤ))
        68 (reg x : ℤ) with hτ2
      have w2 : ∀ a, a ≠ H + 2 * n + x → a ≠ 68 → τ2 a = τ1 a := fun a a1 a2 => by
        rw [hτ2, update_of_ne a2, update_of_ne a2, update_of_ne a1]
      have w68 : τ2 68 = (reg x : ℤ) := by rw [hτ2, update_self]
      have par2 : Arr τ2 (H + 2 * n) n (update pc x 1) := by
        have := par1.update x 1
        refine this.frame (fun a h1 h2 => ?_)
        rw [hτ2, update_of_ne (by omega), update_of_ne (by omega)]
      have ent2 : Arr τ2 (H + 4 * n) n ent :=
        ent1'.frame (fun a h1 h2 => w2 a (by omega) (by omega))
      clear_value τ2
      refine r_ifle (fun hr => ?_) (fun hr => ?_)
      · have r0 : reg x = 0 := by
          rw [w68, w2 11 (by omega) (by omega), q1 11 (by omega), t11] at hr
          exact Nat.le_zero.1 (by exact_mod_cast hr)
        refine r_skip ⟨by omega, code ▸ par2, ⟨ent, ent2, h.ent01, fun j => by simp [r0]⟩, ?_⟩
        intro a a1 a2 a3 a4 a5 a6
        exact w2 a (by omega) a3
      · have r0 : reg x ≠ 0 := by
          rw [w68, w2 11 (by omega) (by omega), q1 11 (by omega), t11] at hr
          intro e; exact hr (by simp [e])
        have rle := hregle x
        refine r_seq (r_addN (H + 4 * n) (reg x)
          (by rw [w2 24 (by omega) (by omega), q1 24 (by omega)]; exact t24) w68 (by omega) ?_)
        refine r_seq (r_subN (H + 4 * n + reg x) 1 (by simp (disch := omega) only [update_self])
          (by simp (disch := omega) only [update_of_ne, w2 10, q1 10, t10]) (by omega) (by omega) ?_)
        have eaddr : H + 4 * n + reg x - 1 = H + 4 * n + (reg x - 1) := by omega
        refine r_storeN (H + 4 * n + (reg x - 1)) ((1 : ℕ) : ℤ)
          (by rw [update_self, eaddr])
          (by simp (disch := omega) only [update_of_ne, w2 10, q1 10, t10]) ?_
        refine ⟨by omega, ?_, ⟨update ent (reg x - 1) 1, ?_, ?_, ?_⟩, ?_⟩
        · rw [code]
          refine par2.frame (fun a h1 h2 => ?_)
          rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
        · refine (ent2.frame (fun a h1 h2 => ?_)).update (reg x - 1) 1
          rw [update_of_ne (by omega), update_of_ne (by omega)]
        · intro j
          rw [update_apply]; split
          · exact Or.inr rfl
          · exact h.ent01 j
        · intro j
          rw [update_apply]
          split_ifs with e
          · exact ⟨fun _ => Or.inr ⟨tag1, by omega⟩, fun _ => rfl⟩
          · refine ⟨Or.inl, fun hh => hh.elim id (fun hh => absurd ?_ e)⟩
            omega
        · intro a a1 a2 a3 a4 a5 a6
          rw [update_of_ne (by omega), update_of_ne a4, update_of_ne a4]
          exact w2 a (by omega) a3
  refine r_seq (r_mono branch ?_)
  rintro k τ2 ⟨hk, par2, ⟨ent', enta', e01, e1⟩, w⟩
  have w' : ∀ a, a < 100 → a ≠ 66 → a ≠ 67 → a ≠ 68 → a ≠ 71 → τ2 a = τ1 a := fun a ha a1 a2 a3 a4 =>
    w a a1 a2 a3 a4 (by omega) (by omega)
  have u23 : τ2 23 = ((H + 3 * n : ℕ) : ℤ) := by
    rw [w' 23 (by omega) (by omega) (by omega) (by omega) (by omega), q1 23 (by omega)]; exact t23
  have u70 : τ2 70 = (i : ℤ) := by
    rw [w' 70 (by omega) (by omega) (by omega) (by omega) (by omega),
      p1 70 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r70
  have u64 : τ2 64 = (x : ℤ) := by
    rw [w' 64 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact p64
  have u10 : τ2 10 = ((1 : ℕ) : ℤ) := by
    rw [w' 10 (by omega) (by omega) (by omega) (by omega) (by omega), q1 10 (by omega)]; exact t10
  have u62 : τ2 62 = (i : ℤ) := by
    rw [w' 62 (by omega) (by omega) (by omega) (by omega) (by omega),
      p1 62 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h62
  have u60 : τ2 60 = (ms.length : ℤ) := by
    rw [w' 60 (by omega) (by omega) (by omega) (by omega) (by omega),
      p1 60 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h60
  have u61 : τ2 61 = ((ma + 1 + 3 * (i + 1) : ℕ) : ℤ) := by
    rw [w' 61 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact p61
  refine r_seq (r_addN (H + 3 * n) i u23 u70 (by omega) ?_)
  refine r_seq (r_storeN (H + 3 * n + i) (x : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, u64]) ?_)
  refine r_seq (r_addN i 1 (by simp (disch := omega) only [update_of_ne, u70])
    (by simp (disch := omega) only [update_of_ne, u10]) (by omega) ?_)
  refine r_addN i 1 (by simp (disch := omega) only [update_of_ne, u62])
    (by simp (disch := omega) only [update_of_ne, u10]) (by omega) ?_
  set τ3 := update (update (update (update τ2 67 ((H + 3 * n + i : ℕ) : ℤ)) (H + 3 * n + i)
    (x : ℤ)) 70 ((i + 1 : ℕ) : ℤ)) 62 ((i + 1 : ℕ) : ℤ) with hτ3
  have z : ∀ a, a ≠ 62 → a ≠ 67 → a ≠ 70 → a ≠ H + 3 * n + i → τ3 a = τ2 a := by
    intro a a1 a2 a3 a4
    rw [hτ3, update_of_ne a1, update_of_ne a3, update_of_ne a4, update_of_ne a2]
  have z70 : τ3 70 = ((i + 1 : ℕ) : ℤ) := by
    rw [hτ3, update_of_ne (by omega), update_self]
  have z62 : τ3 62 = ((i + 1 : ℕ) : ℤ) := by rw [hτ3, update_self]
  have zq : τ3 (H + 3 * n + i) = (x : ℤ) := by
    rw [hτ3, update_of_ne (by omega), update_of_ne (by omega), update_self]
  clear_value τ3
  refine ⟨by omega, ⟨⟨update pc x (srcCode (tag, x, y)), ent', ?_, ?_, ?_, ?_, e01, ?_, ?_, z70, ?_⟩,
    ?_⟩, z62, ?_⟩
  · exact par2.frame (fun a h1 h2 => z a (by omega) (by omega) (by omega) (by omega))
  · intro m hmem
    rw [etake, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | rfl
    · rw [update_of_ne (fresh m hmem)]; exact h.pc1 m hmem
    · rw [update_self]
  · intro v hv
    rw [etake] at hv
    have vx : v ≠ x := fun e => hv (tag, x, y) (by simp) e.symm
    rw [update_of_ne vx]
    exact h.pc0 v (fun m hm => hv m (List.mem_append_left _ hm))
  · exact enta'.frame (fun a h1 h2 => z a (by omega) (by omega) (by omega) (by omega))
  · intro j
    rw [e1, h.ent1, etake]
    constructor
    · rintro (⟨m, hm, hh⟩ | hh)
      · exact ⟨m, List.mem_append_left _ hm, hh⟩
      · exact ⟨(tag, x, y), by simp, hh⟩
    · rintro ⟨m, hm, hh⟩
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact Or.inl ⟨m, hm, hh⟩
      · exact Or.inr hh
  · intro l hl hli
    by_cases e : l = i
    · subst e; rw [zq, hm]
    · rw [z _ (by omega) (by omega) (by omega) (by omega),
        w _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        p1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h.q l hl (by omega)
  · intro a a1 a2
    rw [z a (by omega) (by omega) (by omega) (by omega),
      w a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      p1 a (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.frame a a1 a2
  · rw [z 61 (by omega) (by omega) (by omega) (by omega)]; exact u61
  · rw [z 60 (by omega) (by omega) (by omega) (by omega)]; exact u60

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_mols_spec := @MinDegST.Chains.chk_mols_spec
