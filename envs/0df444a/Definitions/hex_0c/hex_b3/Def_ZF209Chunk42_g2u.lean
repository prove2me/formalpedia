-- Prove2me | Definitions.hex_0c.hex_b3.Def_ZF209Chunk42_g2u
-- name    : ZF209Chunk42_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:42:02.213183+00:00
-- url     : https://prove2.me/theorems/0cb38070-05d8-5272-be39-70cc966ea252
-- title:
--   ZF209Chunk42_g2u
-- statement:
--   ZF209Chunk42_g2u is a chunk in the ZF209 exact-theory development, the 42 successor importing the published Def_ZF209Chunk41r_g2u module (public and public meta) and Def_ZF209AesopInit (plus Mathlib). It continues the kernel, codes, connectives, model and halting machinery required for the 209-stage construction.

module

public import Definitions.hex_45.hex_8e.Def_ZF209Chunk41r_g2u
public meta import Definitions.hex_45.hex_8e.Def_ZF209Chunk41r_g2u
public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.PFun
public import Mathlib.Computability.Halting
public import Mathlib.Init

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: Foundation.Vorspiel.Part (from Vendor/Foundation/Vorspiel/Part.lean) -/


section

namespace Part

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma mem_vector_mOfFn {α : Type*} : ∀ {n : ℕ} {w : List.Vector α n} {v : Fin n →. α},
    w ∈ List.Vector.mOfFn v ↔ ∀ i, w.get i ∈ v i
  |     0, _, _ => by simp [List.Vector.mOfFn, List.Vector.eq_nil]
  | n + 1, w, v => by
    suffices (∃ a ∈ v 0, ∃ u, (∀ (i : Fin n), u.get i ∈ v i.succ) ∧ w = a ::ᵥ u) ↔
        ∀ (i : Fin (n + 1)), w.get i ∈ v i by
      simpa [List.Vector.mOfFn, @mem_vector_mOfFn _ n]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩ i; cases i using Fin.cases <;> simp [ha, hv]
    · intro h; exact ⟨w.head, by simpa using h 0, w.tail, fun i ↦ by simpa using h i.succ, by simp⟩

lemma unit_dom_iff (x : Part Unit) : x.Dom ↔ () ∈ x := by
  simp [dom_iff_mem, show ∀ x : Unit, x = () by intro x; rfl]

end Part
end

section
/-! unit: Foundation.Vorspiel.Computability (from Vendor/Foundation/Vorspiel/Computability.lean) -/


section

namespace Nat.Partrec

open Part _root_.Primrec

lemma projection {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    (unif : ∀ {m n₁ n₂ a₁ a₂ : ℕ}, a₁ ∈ f (m.pair n₁) → a₂ ∈ f (m.pair n₂) → a₁ = a₂) :
    ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ (∀ a m, a ∈ g m ↔ ∃ z, a ∈ f (m.pair z)) := by
  obtain ⟨cf, rfl⟩ := Code.exists_code.1 hf
  let F : ℕ → ℕ → Option ℕ :=
    fun m n ↦ Nat.rec .none (fun x ih ↦ ih.casesOn (cf.evaln n (m.pair x)) .some) n
  have : Primrec₂ F := .to₂ <| Primrec.nat_rec' Primrec.snd (.const Option.none)
      (Primrec.option_casesOn (Primrec.snd.comp .snd)
        (Code.primrec_evaln.comp <| _root_.Primrec.pair
          (_root_.Primrec.pair (snd.comp .fst) (.const cf))
          (Primrec₂.natPair.comp (fst.comp fst) (fst.comp snd)))
        (Primrec.option_some.comp snd).to₂).to₂
  have hF : ∀ {m n a}, a ∈ F m n ↔ ∃ x < n, a ∈ cf.evaln n (m.pair x) := by
    suffices ∀ m n s a : ℕ,
      Nat.rec Option.none (fun x ih ↦ ih.casesOn (cf.evaln s (m.pair x)) Option.some) n =
        Option.some a ↔
      ∃ x < n, cf.evaln s (m.pair x) = .some a from fun m n a ↦ this m n n a
    intro m n s a
    induction n generalizing a
    case zero => simp
    case succ n ih =>
      cases hC : @Nat.rec (fun _ ↦ Option ℕ) Option.none
        (fun x ih ↦ ih.rec (cf.evaln s (m.pair x)) Option.some) n
      · suffices
          Code.evaln s cf (Nat.pair m n) = Option.some a
          ↔ ∃ x < n + 1, Code.evaln s cf (Nat.pair m x) = Option.some a by simpa [hC]
        constructor
        · intro h; exact ⟨n, by simp, h⟩
        · rintro ⟨x, hx, Hx⟩
          rcases eq_or_lt_of_le (le_of_lt_succ hx) with (rfl | hx)
          · exact Hx
          · exfalso; simpa using ((ih _).mpr ⟨x, hx, Hx⟩).symm.trans hC
      case some i =>
        suffices i = a ↔ ∃ x < n + 1, Code.evaln s cf (Nat.pair m x) = Option.some a by simpa [hC]
        constructor
        · rintro rfl;
          rcases (ih _).mp hC with ⟨x, hx, Hx⟩
          exact ⟨x, lt_trans hx (by simp), Hx⟩
        · rintro ⟨x, _, Hx⟩
          rcases (ih _).mp hC with ⟨y, _, Hy⟩
          exact unif (Nat.Partrec.Code.evaln_sound Hy) (Nat.Partrec.Code.evaln_sound Hx)
  have mono : ∀ {a m n₁ n₂ : ℕ}, n₁ ≤ n₂ → a ∈ F m n₁ → a ∈ F m n₂ := by
    intro a m n₁ n₂ hn h₁
    rcases hF.mp h₁ with ⟨x, hx, H⟩
    apply hF.mpr ⟨x, lt_of_lt_of_le hx hn, Code.evaln_mono hn H⟩
  have : Partrec (fun m ↦ rfindOpt (F m)) := Partrec.rfindOpt <| this.to_comp
  exact ⟨_, this, by
    intro a m
    suffices (∃ n, F m n = .some a) ↔ ∃ z, a ∈ cf.eval (m.pair z) by
      simpa [Nat.rfindOpt_mono mono]
    constructor
    · rintro ⟨n, H⟩
      obtain ⟨x, _, H⟩ := hF.mp H
      exact ⟨x, Code.evaln_sound H⟩
    · rintro ⟨x, H⟩
      obtain ⟨s, Hs⟩ := Code.evaln_complete.mp H
      exact ⟨max s x + 1, (@hF m (max s x + 1) a).mpr
        ⟨x, by simp [Nat.lt_succ_iff],
          Code.evaln_mono (le_trans (Nat.le_max_left s x) (le_add_right (max s x) 1)) Hs⟩⟩⟩

end Nat.Partrec

namespace Partrec

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma projection {f : α → β →. γ} (hf : Partrec₂ f)
    (unif : ∀ {a b₁ b₂ c₁ c₂}, c₁ ∈ f a b₁ → c₂ ∈ f a b₂ → c₁ = c₂) :
    ∃ g : α →. γ, Partrec g ∧ (∀ c a, c ∈ g a ↔ ∃ b, c ∈ f a b) := by
  have := Nat.Partrec.projection (Partrec.bind_decode₂_iff.mp hf)
    (by intro m n₁ n₂ c₁ c₂; simp only [Part.mem_bind_iff, Part.mem_ofOption,
          Option.mem_def, Encodable.decode₂_eq_some, Part.mem_map_iff, Prod.exists,
          Encodable.encode_prod_val, Nat.pair_eq_pair, forall_exists_index, and_imp]
        rintro a b₁ rfl rfl c₁ h₁ rfl a b₂ e rfl c₂ h₂ rfl
        rcases Encodable.encode_inj.mp e
        rw [unif h₁ h₂])
  rcases this with ⟨g, hg, H⟩
  let g' : α →. γ := fun a ↦ (g (Encodable.encode a)).bind fun n ↦ Encodable.decode (α := γ) n
  refine ⟨g', ((nat_iff.2 hg).comp Computable.encode).bind
    (Computable.decode.ofOption.comp Computable.snd).to₂, ?_⟩
  have H : ∀ {c a : ℕ}, c ∈ g a ↔
      ∃ a' b, Encodable.encode a' = a ∧ ∃ c' ∈ f a' b, Encodable.encode c' = c := by
    have H : ∀ (a m : ℕ),
      a ∈ g m ↔ ∃ z a' b, (Encodable.encode a' = m ∧ Encodable.encode b = z) ∧
        ∃ a'' ∈ f a' b, Encodable.encode a'' = a := by
      simpa [Encodable.decode₂_eq_some] using H
    intro c a; constructor
    · intro h; rcases (H c a).mp h with ⟨b, a, b, ⟨rfl, rfl⟩, ⟨c, H, rfl⟩⟩
      exact ⟨a, b, rfl, c, H, rfl⟩
    · rintro ⟨a, b, rfl, c, hc, rfl⟩
      exact (H _ _).mpr ⟨Encodable.encode b, a, b, ⟨rfl, rfl⟩, c, hc, rfl⟩
  intro c a
  suffices (∃ c' ∈ g (Encodable.encode a), Encodable.decode c' = some c) ↔ ∃ b, c ∈ f a b by
    simpa [g']
  constructor
  · rintro ⟨c', h, hc⟩
    rcases H.mp h with ⟨a, b, ae, c, habc, rfl⟩;
    rcases by simpa using hc
    rcases Encodable.encode_inj.mp ae
    exact ⟨b, habc⟩
  · rintro ⟨b, habc⟩
    exact ⟨Encodable.encode c, H.mpr ⟨a, b, rfl, c, habc, rfl⟩, by simp⟩

end Partrec

namespace REPred

variable {α β : Type*} [Primcodable α] [Primcodable β] {p q : α → Prop}

@[simp]
protected lemma const (p : Prop) : REPred fun _ : α ↦ p := by
  by_cases h : p
  · simpa [h] using Partrec.some.dom_re
  · simpa [h] using (Partrec.none (α := α) (σ := α)).dom_re

lemma iff : REPred p ↔ ∃ f : α →. Unit, Partrec f ∧ p = fun x ↦ (f x).Dom :=
  ⟨fun h ↦ ⟨_, h, by ext x; simp [Part.assert]⟩, by rintro ⟨f, hf, rfl⟩; exact hf.dom_re⟩

lemma iff' : REPred p ↔ ∃ f : α →. Unit, Partrec f ∧ ∀ x, p x ↔ (f x).Dom :=
  ⟨fun h ↦ ⟨_, h, by intro x; simp [Part.assert]⟩,
    by rintro ⟨f, hf, H⟩; exact hf.dom_re.of_eq (by simp [H])⟩

lemma and (hp : REPred p) (hq : REPred q) : REPred fun x ↦ p x ∧ q x := by
  rcases REPred.iff.mp hp with ⟨f, hf, rfl⟩
  rcases REPred.iff.mp hq with ⟨g, hg, rfl⟩
  let h : α →. Unit := fun x ↦ (f x).bind fun _ ↦ (g x).map fun _ ↦ ()
  have : Partrec h :=
    Partrec.bind hf <| Partrec.to₂ <| Partrec.map (hg.comp Computable.fst) (Computable.const ()).to₂
  exact REPred.iff.mpr ⟨_, this, by funext x; simp [h]⟩

lemma or (hp : REPred p) (hq : REPred q) : REPred fun x ↦ p x ∨ q x := by
  rcases REPred.iff.mp hp with ⟨f, hf, rfl⟩
  rcases REPred.iff.mp hq with ⟨g, hg, rfl⟩
  rcases hf.merge hg (by intro a x; simp) with ⟨k, hk, h⟩
  exact REPred.iff.mpr ⟨k, hk, by funext x; simp [Part.unit_dom_iff, h]⟩

lemma projection {p : α × β → Prop} (hp : REPred p) : REPred fun x ↦ ∃ y, p (x, y) := by
  rcases REPred.iff.mp hp with ⟨f, hf, rfl⟩
  have : Partrec₂ fun a b ↦ f (a, b) := hf.comp <| Computable.pair .fst .snd
  obtain ⟨g, hg, Hg⟩ := Partrec.projection this (by simp)
  exact REPred.iff.mpr ⟨g, hg, by funext x; simp [Part.unit_dom_iff, Hg]⟩

protected lemma comp {f : α → β} (hf : Computable f) {p : β → Prop} (hp : REPred p) :
    REPred fun x ↦ p (f x) := by
  rcases REPred.iff.mp hp with ⟨p, pp, rfl⟩
  exact REPred.iff'.mpr ⟨_, pp.comp hf, by intro x; simp⟩

end REPred

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β] {p q : α → Prop}

@[simp] protected lemma const (p : Prop) : ComputablePred fun _ : α ↦ p :=
  computable_iff_re_compl_re'.mpr ⟨REPred.const _, REPred.const _⟩

lemma and : ComputablePred p → ComputablePred q → ComputablePred fun x ↦ p x ∧ q x := by
  simp_rw [computable_iff_re_compl_re']
  rintro ⟨hp, hnp⟩
  rintro ⟨hq, hnq⟩
  refine ⟨hp.and hq, (hnp.or hnq).of_eq <| by grind⟩

lemma or : ComputablePred p → ComputablePred q → ComputablePred fun x ↦ p x ∨ q x := by
  simp_rw [computable_iff_re_compl_re']
  rintro ⟨hp, hnp⟩
  rintro ⟨hq, hnq⟩
  refine ⟨hp.or hq, (hnp.and hnq).of_eq <| by grind⟩

lemma of_graph_rePred {g : α → ℕ}
    (h : REPred fun p : α × ℕ ↦ p.2 = g p.1) :
    Computable g := by
  have hF : Partrec₂
      fun (a : α) (b : ℕ) ↦ (Part.assert (b = g a) fun _ ↦ Part.some ()).map fun _ ↦ b :=
    (Partrec.map h ((Computable.snd.comp Computable.fst).to₂)).to₂
  obtain ⟨k, hk, Hk⟩ := Partrec.projection hF (by
    rintro a b₁ b₂ c₁ c₂ h₁ h₂
    simp only [Part.mem_map_iff, Part.mem_assert_iff] at h₁ h₂
    obtain ⟨-, ⟨rfl, -⟩, rfl⟩ := h₁
    obtain ⟨-, ⟨rfl, -⟩, rfl⟩ := h₂
    rfl)
  refine hk.of_eq_tot fun a ↦ ?_
  exact (Hk (g a) a).mpr ⟨g a, by simp [Part.mem_map_iff, Part.mem_assert_iff]⟩

end ComputablePred

namespace Nat

variable {f : ℕ → ℕ}

def boundedMax (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (f 0) (fun k ih ↦ max ih (f (k + 1))) n

lemma computable_boundedMax (hf : Computable f) : Computable (boundedMax f) := by
  have h : Computable fun q : ℕ × (ℕ × ℕ) ↦ max q.2.2 (f (q.2.1 + 1)) :=
    Computable₂.comp Primrec.nat_max.to_comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  exact Computable.nat_rec Computable.id (Computable.const (f 0)) h.to₂

lemma le_boundedMax {k n : ℕ} (h : k ≤ n) : f k ≤ boundedMax f n := by
  induction n with
  | zero => simp_all [boundedMax]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · simp [boundedMax]
    · exact (ih (Nat.le_of_lt_succ h)).trans (Nat.le_max_left _ _)

end Nat

section
open Primrec

theorem Primrec.nat_natToList : Primrec Nat.natToList := by
  have step : Primrec₂ fun (_ : Unit) (l : List (List ℕ)) ↦
      (Nat.casesOn l.length (some []) fun e ↦
        (l[e.unpair.2]?).map fun t ↦ e.unpair.1 :: t : Option (List ℕ)) := by aesop (config := primrecConfig) (rule_sets := [Primrec])
  have main : Primrec₂ fun (_ : Unit) (n : ℕ) ↦ Nat.natToList n := by
    refine Primrec.nat_strong_rec _ step ?_
    rintro ⟨⟩ (_ | e)
    · simp [Nat.natToList]
    · have hlen : ((List.range (e + 1)).map Nat.natToList).length = e + 1 := by simp
      have hlt : e.unpair.2 < e + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le e)
      simp [hlen, List.getElem?_map, hlt, Nat.natToList]
  simpa using main.comp (const ()) Primrec.id

@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
lemma Primrec.nat_natToList' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a ↦ Nat.natToList (f a) := Primrec.nat_natToList.comp hf

end

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.PrimrecCoding (from Vendor/Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean) -/


section
/-!
# `Primcodable` for `Semiterm` and `Semiformula` (issue #506)

`Semiterm.ofNat`/`Semiformula.ofNat` are strong recursions on the code: the `func` branch reads an
argument vector out of the code and calls itself on each entry. Their `Primrec` versions go
through `Primrec.nat_strong_rec` (terms) and `Primrec.nat_omega_rec'` (formulas), whose step
functions this file builds. Two design points:

Everything happens at the level of codes. The table entry for a sub-code `j` is
`encode (ofNat n j)`, and `encode` on `Option` is `0` for `none` and `encode t + 1` for `some t`,
so a successful entry already contains the argument's `toNat`, one less than itself, and the
argument-vector code is rebuilt by arithmetic alone. No term is ever reconstructed, and nothing
here needs `L` or `ξ` decidable.

`Option` is kept out of the folds. `stepVec` returns `ℕ` with `0` for failure and `r + 1` for
success with value `r`: with `Option ℕ` as the fold's accumulator, the `Primrec` combinators must
synthesise `Primcodable` for towers of products ending in `Option ℕ`, and elaboration diverges.
The `ℕ` encoding costs one `- 1` per lookup and elaborates immediately.

`Nat.natToList` (`Vorspiel/Nat/Matrix.lean`) is used throughout for the same reason:
`Nat.natToVec` produces a `Fin k → ℕ` whose length lives in its type, which no `Primrec`
combinator can consume, so `natToList` is the same decoding without the dependency, and
`natToVec_eq_some_iff` lets the correctness proofs move between them.
-/

namespace Matrix

/-- The equation lemma that keeps reasoning out of `Option`'s applicative layer: at `Option`,
`getM`'s recursive step is a `bind` of a `map`. -/
lemma getM_option_succ {n : ℕ} {β : Type*} (f : Fin (n + 1) → Option β) :
    Matrix.getM f
      = (f 0).bind fun a ↦ (Matrix.getM fun j ↦ f j.succ).map fun w ↦ Fin.cases a w := by
  rw [Matrix.getM]
  rcases f 0 with _ | a
  · rfl
  · rcases Matrix.getM (fun j ↦ f j.succ) with _ | w <;> rfl

/-- `getM` at `Option` succeeds exactly when every component does. This is what turns the `func`
branch of `ofNat` into a statement about each argument separately. -/
lemma getM_option_eq_some_iff {n : ℕ} {β : Type*} {f : Fin n → Option β} {v : Fin n → β} :
    Matrix.getM f = some v ↔ ∀ i, f i = some (v i) := by
  induction n with
  | zero =>
    refine ⟨fun _ i ↦ i.elim0, fun _ ↦ ?_⟩
    rw [Matrix.getM]
    exact congrArg some (funext fun i ↦ i.elim0)
  | succ n ih =>
    rw [getM_option_succ]
    constructor
    · intro h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, hm⟩ := h
      rw [Option.map_eq_some_iff] at hm
      obtain ⟨w, hw, rfl⟩ := hm
      intro i
      exact i.cases (by simpa using ha) (by simpa using ih.mp hw)
    · intro h
      refine Option.bind_eq_some_iff.mpr ⟨v 0, by simpa using h 0, ?_⟩
      refine Option.map_eq_some_iff.mpr
        ⟨fun j ↦ v j.succ, ih.mpr fun j ↦ by simpa using h j.succ, ?_⟩
      exact funext fun i ↦ i.cases (by simp) (by simp)

end Matrix

namespace FFL.FirstOrder

open Encodable _root_.Nat

/-- Primitive-recursiveness of a language's symbol encodings, uniformly in the arity.

This is strictly stronger than `[(k : ℕ) → Primcodable (L.Func k)]`, necessarily so:
`Semiterm.ofNat` reads the arity `k` *out of the code being decoded* and then calls
`decode : ℕ → Option (L.Func k)` at that `k`, so simulating it needs
`(k, e) ↦ encode (decode e : Option (L.Func k))` to be primitive recursive as a function of the
pair. A per-arity family gives primitive recursiveness only at each fixed `k`, with no uniformity
across `k`. -/
protected class Language.Primcodable (L : Language) [L.Encodable] where
  func : Primrec₂ fun k e : ℕ ↦ Encodable.encode (Encodable.decode e : Option (L.Func k))
  rel : Primrec₂ fun k e : ℕ ↦ Encodable.encode (Encodable.decode e : Option (L.Rel k))

section

variable (L : Language) [L.Encodable] [L.Primcodable]

instance (k : ℕ) : Primcodable (L.Func k) where
  toEncodable := Language.Encodable.func k
  prim := Primrec.nat_iff.mp <| (Language.Primcodable.func (L := L)).comp
    (Primrec.const k) Primrec.id

instance (k : ℕ) : Primcodable (L.Rel k) where
  toEncodable := Language.Encodable.rel k
  prim := Primrec.nat_iff.mp <| (Language.Primcodable.rel (L := L)).comp
    (Primrec.const k) Primrec.id

example (k : ℕ) : (inferInstance : Primcodable (L.Func k)).toEncodable
    = (inferInstance : Encodable (L.Func k)) := by with_reducible_and_instances rfl

variable {α : Type*} [Primcodable α] {k e : α → ℕ}

@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
lemma Language.Primcodable.func' (hk : Primrec k) (he : Primrec e) :
    Primrec fun a ↦ Encodable.encode (Encodable.decode (e a) : Option (L.Func (k a))) :=
  (Language.Primcodable.func (L := L)).comp hk he

@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
lemma Language.Primcodable.rel' (hk : Primrec k) (he : Primrec e) :
    Primrec fun a ↦ Encodable.encode (Encodable.decode (e a) : Option (L.Rel (k a))) :=
  (Language.Primcodable.rel (L := L)).comp hk he

end

/-- `ℒₒᵣ` satisfies the uniform condition: `encode ∘ decode` is
`fun k e ↦ if (k = 0 ∨ k = 2) ∧ e < 2 then e + 1 else 0`. -/
instance : Language.Primcodable ℒₒᵣ where
  func := by
    have h : Primrec fun p : ℕ × ℕ ↦ if (p.1 = 0 ∨ p.1 = 2) ∧ p.2 < 2 then p.2 + 1 else 0 := by
      aesop (config := primrecConfig) (rule_sets := [Primrec])
    refine h.of_eq ?_
    rintro ⟨k, e⟩
    match k, e with
    |     0,     0 => rfl
    |     0,     1 => rfl
    |     0, _ + 2 => simp [Encodable.decode]
    |     1,     _ => simp [Encodable.decode]
    |     2,     0 => rfl
    |     2,     1 => rfl
    |     2, _ + 2 => simp [Encodable.decode]
    | _ + 3,     _ => simp [Encodable.decode]
  rel := by
    have h : Primrec fun p : ℕ × ℕ ↦ if p.1 = 2 ∧ p.2 < 2 then p.2 + 1 else 0 := by aesop (config := primrecConfig) (rule_sets := [Primrec])
    refine h.of_eq ?_
    rintro ⟨k, e⟩
    match k, e with
    |     0,     _ => simp [Encodable.decode]
    |     1,     _ => simp [Encodable.decode]
    |     2,     0 => rfl
    |     2,     1 => rfl
    |     2, _ + 2 => simp [Encodable.decode]
    | _ + 3,     _ => simp [Encodable.decode]

namespace Semiterm

/-- The argument-vector fold of the `func` branch. `T` is the table of values already computed by
the strong recursion, `l` the list of argument codes.

The result is `0` for failure and `r + 1` for success with vector code `r`; see the module
docstring for why this is `ℕ` and not `Option ℕ`. A lookup that is absent or `0` — that is, an
argument whose own decoding failed — fails the whole fold. -/
def stepVec (T : List ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun j acc ↦
    if T.getD j 0 = 0 ∨ acc = 0 then 0
    else Nat.pair (T.getD j 0 - 1) (acc - 1) + 2) 1

@[simp] lemma stepVec_nil (T : List ℕ) : stepVec T [] = 1 := rfl

lemma stepVec_cons (T : List ℕ) (j : ℕ) (l : List ℕ) :
    stepVec T (j :: l) =
      if T.getD j 0 = 0 ∨ stepVec T l = 0 then 0
      else Nat.pair (T.getD j 0 - 1) (stepVec T l - 1) + 2 := rfl

/-- With every lookup present and non-zero, the fold rebuilds the `vecToNat` code of the
arguments. -/
lemma stepVec_ofFn {T : List ℕ} {a : ℕ} {w u : Fin a → ℕ}
    (h : ∀ i, T.getD (w i) 0 = u i + 1) :
    stepVec T (List.ofFn w) = Matrix.vecToNat u + 1 := by
  induction a with
  | zero => simp [Matrix.vecToNat]
  | succ a ih =>
    rw [List.ofFn_succ, stepVec_cons,
      ih (w := fun i ↦ w i.succ) (u := fun i ↦ u i.succ) fun i ↦ by simpa using h i.succ,
      h 0, if_neg (by simp)]
    simp only [Nat.add_sub_cancel]
    simpa using (Matrix.encode_succ (u 0) (fun i ↦ u i.succ)).symm

/-- One absent-or-zero lookup anywhere kills the fold. -/
lemma stepVec_eq_zero {T : List ℕ} {l : List ℕ} {j : ℕ} (hj : j ∈ l)
    (h : T.getD j 0 = 0) : stepVec T l = 0 := by
  induction l with
  | nil => simp at hj
  | cons b l ih =>
    rw [stepVec_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact if_pos (Or.inl h)
    · exact if_pos (Or.inr (ih hj'))

-- `primrec` cannot unify `Primrec.list_foldr` with a concrete fold, so its arguments are named.
lemma primrec₂_stepVec : Primrec₂ stepVec :=
  Primrec.list_foldr (β := ℕ) (σ := ℕ)
    (f := fun p : List ℕ × List ℕ ↦ p.2) (g := fun _ ↦ (1 : ℕ))
    (h := fun p x ↦ if p.1.getD x.1 0 = 0 ∨ x.2 = 0 then 0
      else Nat.pair (p.1.getD x.1 0 - 1) (x.2 - 1) + 2)
    Primrec.snd (Primrec.const _) (by aesop (config := primrecConfig) (rule_sets := [Primrec]))

@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
lemma primrec_stepVec {α : Type*} [Primcodable α] {T l : α → List ℕ}
    (hT : Primrec T) (hl : Primrec l) : Primrec fun a ↦ stepVec (T a) (l a) :=
  primrec₂_stepVec.comp hT hl

variable {L : Language} [L.Encodable] [L.Primcodable] {ξ : Type*} [Primcodable ξ]

/-- The four branches of `Semiterm.ofNat` at the level of codes, with `d + 1` the code being
decoded. Branch `2` is the `func` case: it checks that the argument vector decodes to the recorded
arity, that the function symbol decodes, and that every argument's own decoding succeeded — the
last through `stepVec`, reading the table. -/
def stepBody (n : ℕ) (T : List ℕ) (d : ℕ) : ℕ :=
    if d.unpair.1 = 0 then
      (if d.unpair.2 < n then Nat.pair 0 d.unpair.2 + 2 else 0)
    else if d.unpair.1 = 1 then
      (if (encode (decode d.unpair.2 : Option ξ)) = 0 then 0
        else Nat.pair 1 ((encode (decode d.unpair.2 : Option ξ)) - 1) + 2)
    else if d.unpair.1 = 2 then
      (if (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 ∧
          (encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Func d.unpair.2.unpair.1))) ≠ 0 ∧
          stepVec T (Nat.natToList d.unpair.2.unpair.2.unpair.2) ≠ 0 then
        Nat.pair 2 (Nat.pair d.unpair.2.unpair.1
          (Nat.pair ((encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Func d.unpair.2.unpair.1))) - 1)
            (stepVec T (Nat.natToList d.unpair.2.unpair.2.unpair.2) - 1))) + 2
        else 0)
    else 0

/-- One step of the course-of-values recursion, at the level of codes: given the table `T` of the
values `encode (ofNat n j)` for every `j < T.length`, it returns `encode (ofNat n T.length)`. -/
def step (n : ℕ) (T : List ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ ↦ ℕ) T.length 0 (stepBody (L := L) (ξ := ξ) n T)

theorem primrec_step : Primrec₂ (step (L := L) (ξ := ξ)) := by
  unfold step stepBody;
  aesop (config := primrecConfig) (rule_sets := [Primrec])

abbrev table (n e : ℕ) : List ℕ :=
  (List.range e).map fun j ↦ encode (ofNat (L := L) (ξ := ξ) n j)

omit [L.Primcodable] in
@[simp] lemma table_length (n e : ℕ) : (table (L := L) (ξ := ξ) n e).length = e := by simp [table]

omit [L.Primcodable] in
lemma table_getD {n e j : ℕ} (h : j < e) :
    (table (L := L) (ξ := ξ) n e).getD j 0 = encode (ofNat (L := L) (ξ := ξ) n j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

omit [L.Primcodable] in
/-- On the table of all previously computed values, the step function returns the next one — the
obligation `Primrec.nat_strong_rec` asks for.

Four branches, matching `ofNat`'s; the two atomic ones are arithmetic. In the `func` branch,
`natToVec` succeeding is tested as `natToList` having the recorded length
(`natToVec_isSome_of_length`/`natToVec_eq_none_of_length`), the function symbol's decoding is read
off `encode ∘ decode` being non-zero, and each argument's decoding is read out of the table, so
the branch never reconstructs a term; the argument-vector code comes from `stepVec_ofFn`, and when
an argument fails to decode, its table entry is `0` and `stepVec_eq_zero` collapses the fold,
matching `Matrix.getM` returning `none` on the other side. -/
theorem step_table (n e : ℕ) :
    step (L := L) (ξ := ξ) n (table (L := L) (ξ := ξ) n e) =
      encode (ofNat (L := L) (ξ := ξ) n e) := by
  rw [step, table_length]
  cases e with
  | zero => simp [ofNat]
  | succ d =>
  change stepBody (L := L) (ξ := ξ) n (table (L := L) (ξ := ξ) n (d + 1)) d = _
  rw [stepBody, ofNat]
  by_cases h0 : (Nat.unpair d).1 = 0
  · rw [if_pos h0, h0]
    by_cases hz : (Nat.unpair d).2 < n
    · rw [if_pos hz, dif_pos hz]
      simp [encode_eq_toNat, toNat]
    · rw [if_neg hz, dif_neg hz]
      simp
  by_cases h1 : (Nat.unpair d).1 = 1
  · rw [if_neg h0, if_pos h1, h1]
    rcases hx : (decode (Nat.unpair d).2 : Option ξ) with _ | x
    · simp
    · rw [if_neg (by simp)]
      simp [encode_eq_toNat, toNat]
  by_cases h2 : (Nat.unpair d).1 = 2
  · rw [if_neg h0, if_neg h1, if_pos h2, h2]
    simp only []
    rcases hv : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToVec
        (Nat.unpair (Nat.unpair d).2).1 with _ | v'
    · rw [if_neg ?_]
      · simp
      · rintro ⟨hlen, -, -⟩
        obtain ⟨w, hw⟩ := Nat.natToVec_isSome_of_length hlen
        rw [hw] at hv
        exact absurd hv (by simp)
    · have hl : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList = List.ofFn v' :=
        Nat.natToVec_eq_some_iff.mp hv
      have hlen : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList.length
          = (Nat.unpair (Nat.unpair d).2).1 := by rw [hl]; simp
      have hlt : ∀ i, v' i < d + 1 := fun i ↦
        Nat.lt_succ_iff.mpr <| le_trans (le_of_lt <| Nat.lt_of_eq_natToVec hv i)
          <| le_trans (Nat.unpair_right_le _) <| le_trans (Nat.unpair_right_le _)
          <| Nat.unpair_right_le _
      rcases hf : (decode (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).1 :
          Option (L.Func (Nat.unpair (Nat.unpair d).2).1)) with _ | f
      · rw [if_neg ?_]
        · simp
        · rintro ⟨-, hne, -⟩
          exact hne (by simp)
      · rcases hg : (Matrix.getM fun i ↦ ofNat (L := L) (ξ := ξ) n (v' i)) with _ | t
        · obtain ⟨i₀, hi₀⟩ : ∃ i, ofNat (L := L) (ξ := ξ) n (v' i) = none := by
            by_contra hcon
            push Not at hcon
            choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hcon i)
            rw [Matrix.getM_option_eq_some_iff.mpr ht] at hg
            exact absurd hg (by simp)
          rw [if_neg ?_]
          · simp [hg]
          · rintro ⟨-, -, hne⟩
            refine hne (stepVec_eq_zero (j := v' i₀) ?_ ?_)
            · rw [hl]; exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
            · rw [table_getD (hlt i₀), hi₀]; simp
        · have hT : ∀ i, (table (L := L) (ξ := ξ) n (d + 1)).getD (v' i) 0
              = encode (t i) + 1 := fun i ↦ by
            rw [table_getD (hlt i), Matrix.getM_option_eq_some_iff.mp hg i]
            simp
          have hsv : stepVec (table (L := L) (ξ := ξ) n (d + 1))
              (Nat.natToList (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2)
              = Matrix.vecToNat (fun i ↦ encode (t i)) + 1 := by
            rw [hl]; exact stepVec_ofFn hT
          rw [if_pos ⟨hlen, by simp, by rw [hsv]; simp⟩, hsv]
          simp [hg, encode_eq_toNat, toNat]
  · rw [if_neg h0, if_neg h1, if_neg h2]
    match hi : (Nat.unpair d).1 with
    | 0 => exact absurd hi h0
    | 1 => exact absurd hi h1
    | 2 => exact absurd hi h2
    | k + 3 => simp

/-- `fun n e ↦ encode (Semiterm.ofNat n e)` is primitive recursive: the term half of
issue #506. -/
theorem encode_ofNat_primrec :
    Primrec₂ fun n e : ℕ ↦ encode (ofNat (L := L) (ξ := ξ) n e) :=
  Primrec.nat_strong_rec _ (g := fun n T ↦ some (step (L := L) (ξ := ξ) n T))
    (Primrec.option_some.comp primrec_step) fun n e ↦ congrArg some (step_table n e)

@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
lemma encode_decode_primrec {α : Type*} [Primcodable α] {n e : α → ℕ}
    (hn : Primrec n) (he : Primrec e) :
    Primrec fun a ↦ encode (decode (e a) : Option (Semiterm L ξ (n a))) :=
  ((encode_ofNat_primrec (L := L) (ξ := ξ)).comp hn he).of_eq fun _ ↦ rfl

/-- The instance sits on the `Encodable` instance already in `Basic/Coding.lean`, so nothing
downstream sees a new `encode`; the examples below check that, and that `decode` is still
`ofNat`. -/
instance primcodable {n : ℕ} : Primcodable (Semiterm L ξ n) where
  toEncodable := Semiterm.encodable
  prim := Primrec.nat_iff.mp <|
    (encode_ofNat_primrec (L := L) (ξ := ξ)).comp (Primrec.const n) Primrec.id

example {n : ℕ} : (Semiterm.primcodable (L := L) (ξ := ξ) (n := n)).toEncodable
    = Semiterm.encodable := by with_reducible_and_instances rfl

example {n : ℕ} (t : Semiterm L ξ n) : encode t = toNat t := rfl

example {n : ℕ} (e : ℕ) : (decode e : Option (Semiterm L ξ n)) = ofNat n e := rfl

example {n : ℕ} (t : Semiterm L ξ n) : (decode (encode t) : Option (Semiterm L ξ n)) = some t :=
  Encodable.encodek t

end Semiterm

namespace Semiformula

open FFL.FirstOrder.Semiterm

variable {L : Language} [L.Encodable] [L.Primcodable] {ξ : Type*} [Primcodable ξ]

/-- The `rel`/`nrel` argument fold, the term-decoding sibling of `Semiterm.stepVec`. Where the
term version reads each argument out of the strong-recursion table, this decodes each argument
code as a term of `Semiterm L ξ n` — the arguments of a relation are terms, not sub-formulas, so
they are in no table. `0` is failure and `r + 1` success, as there. -/
def stepVecT (n : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun j acc ↦
    if encode (decode j : Option (Semiterm L ξ n)) = 0 ∨ acc = 0 then 0
    else Nat.pair (encode (decode j : Option (Semiterm L ξ n)) - 1) (acc - 1) + 2) 1

omit [L.Primcodable] in
@[simp] lemma stepVecT_nil (n : ℕ) : stepVecT (L := L) (ξ := ξ) n [] = 1 := rfl

omit [L.Primcodable] in
lemma stepVecT_cons (n : ℕ) (j : ℕ) (l : List ℕ) :
    stepVecT (L := L) (ξ := ξ) n (j :: l) =
      if encode (decode j : Option (Semiterm L ξ n)) = 0 ∨ stepVecT (L := L) (ξ := ξ) n l = 0 then 0
      else Nat.pair (encode (decode j : Option (Semiterm L ξ n)) - 1)
        (stepVecT (L := L) (ξ := ξ) n l - 1) + 2 := rfl

omit [L.Primcodable] in
lemma stepVecT_ofFn {n a : ℕ} {w u : Fin a → ℕ}
    (h : ∀ i, encode (decode (w i) : Option (Semiterm L ξ n)) = u i + 1) :
    stepVecT (L := L) (ξ := ξ) n (List.ofFn w) = Matrix.vecToNat u + 1 := by
  induction a with
  | zero => simp [Matrix.vecToNat]
  | succ a ih =>
    rw [List.ofFn_succ, stepVecT_cons,
      ih (w := fun i ↦ w i.succ) (u := fun i ↦ u i.succ) fun i ↦ by simpa using h i.succ,
      h 0, if_neg (by simp)]
    simp only [Nat.add_sub_cancel]
    simpa using (Matrix.encode_succ (u 0) (fun i ↦ u i.succ)).symm

omit [L.Primcodable] in
lemma stepVecT_eq_zero {n : ℕ} {l : List ℕ} {j : ℕ} (hj : j ∈ l)
    (h : encode (decode j : Option (Semiterm L ξ n)) = 0) : stepVecT (L := L) (ξ := ξ) n l = 0 := by
  induction l with
  | nil => simp at hj
  | cons b l ih =>
    rw [stepVecT_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact if_pos (Or.inl h)
    · exact if_pos (Or.inr (ih hj'))

-- See `Semiterm.primrec₂_stepVec`.
lemma primrec₂_stepVecT : Primrec₂ (stepVecT (L := L) (ξ := ξ)) :=
  Primrec.list_foldr (β := ℕ) (σ := ℕ)
    (f := fun p : ℕ × List ℕ ↦ p.2) (g := fun _ ↦ (1 : ℕ))
    (h := fun p x ↦ if encode (decode x.1 : Option (Semiterm L ξ p.1)) = 0 ∨ x.2 = 0 then 0
      else Nat.pair (encode (decode x.1 : Option (Semiterm L ξ p.1)) - 1) (x.2 - 1) + 2)
    Primrec.snd (Primrec.const _) (by aesop (config := primrecConfig) (rule_sets := [Primrec]))

@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
lemma primrec_stepVecT {α : Type*} [Primcodable α] {n : α → ℕ} {l : α → List ℕ}
    (hn : Primrec n) (hl : Primrec l) :
    Primrec fun a ↦ stepVecT (L := L) (ξ := ξ) (n a) (l a) :=
  primrec₂_stepVecT.comp hn hl

/-! ### The formula step function

`Semiformula.ofNat` cannot use `Primrec.nat_strong_rec`: the `∀`/`∃` branches recurse at
`ofNat (n + 1)`, so the arity changes as the recursion descends, while `nat_strong_rec` holds its
parameter fixed and tabulates one arity only. The recursion is therefore run by
`Primrec.nat_omega_rec'` over pairs `(n, e)`, with `e` as the measure and `subArgs` naming the
immediate sub-formulas — two at the same arity for `⋏`/`⋎`, one at the successor arity for
`∀`/`∃`, and none elsewhere. The measure obligation `subArgs_ord` is `ofNat`'s own internal
`< e + 1` bounds read back.

`step` is written with an `if` rather than a `Nat.casesOn`: a `casesOn` adds a level to the tower
of products the ambient argument lives in (`((ℕ × ℕ) × List ℕ) × ℕ` instead of
`(ℕ × ℕ) × List ℕ`), and elaboration of the `Primrec` combinators diverges on it, exactly as it
did on an `Option`-valued fold in the term half. -/

def stepBody (n d : ℕ) (vs : List ℕ) : ℕ :=
    if d.unpair.1 = 0 then
      (if (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 ∧
          (encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) ≠ 0 ∧
          stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) ≠ 0 then
        Nat.pair 0 (Nat.pair d.unpair.2.unpair.1
          (Nat.pair ((encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) - 1)
            (stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) - 1))) + 2
        else 0)
    else if d.unpair.1 = 1 then
      (if (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 ∧
          (encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) ≠ 0 ∧
          stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) ≠ 0 then
        Nat.pair 1 (Nat.pair d.unpair.2.unpair.1
          (Nat.pair ((encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) - 1)
            (stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) - 1))) + 2
        else 0)
    else if d.unpair.1 = 2 then Nat.pair 2 0 + 2
    else if d.unpair.1 = 3 then Nat.pair 3 0 + 2
    else if d.unpair.1 = 4 then
      (if vs.getD 0 0 = 0 ∨ vs.getD 1 0 = 0 then 0
        else Nat.pair 4 (Nat.pair (vs.getD 0 0 - 1) (vs.getD 1 0 - 1)) + 2)
    else if d.unpair.1 = 5 then
      (if vs.getD 0 0 = 0 ∨ vs.getD 1 0 = 0 then 0
        else Nat.pair 5 (Nat.pair (vs.getD 0 0 - 1) (vs.getD 1 0 - 1)) + 2)
    else if d.unpair.1 = 6 then
      (if vs.getD 0 0 = 0 then 0 else Nat.pair 6 (vs.getD 0 0 - 1) + 2)
    else if d.unpair.1 = 7 then
      (if vs.getD 0 0 = 0 then 0 else Nat.pair 7 (vs.getD 0 0 - 1) + 2)
    else 0

def step (n e : ℕ) (vs : List ℕ) : ℕ :=
  if e = 0 then 0 else stepBody (L := L) (ξ := ξ) n (e - 1) vs

def subArgs (b : ℕ × ℕ) : List (ℕ × ℕ) :=
  Nat.casesOn (motive := fun _ ↦ List (ℕ × ℕ)) b.2 [] fun d ↦
    if d.unpair.1 = 4 ∨ d.unpair.1 = 5 then [(b.1, d.unpair.2.unpair.1), (b.1, d.unpair.2.unpair.2)]
    else if d.unpair.1 = 6 ∨ d.unpair.1 = 7 then [(b.1 + 1, d.unpair.2)]
    else []

omit [L.Primcodable] in
lemma subArgs_succ (n d : ℕ) : subArgs (n, d + 1) =
    (if d.unpair.1 = 4 ∨ d.unpair.1 = 5 then
        [(n, d.unpair.2.unpair.1), (n, d.unpair.2.unpair.2)]
      else if d.unpair.1 = 6 ∨ d.unpair.1 = 7 then [(n + 1, d.unpair.2)] else []) := rfl

omit [L.Primcodable] in
private lemma vs_bin (n d : ℕ) (h : d.unpair.1 = 4 ∨ d.unpair.1 = 5) :
    (subArgs (n, d + 1)).map (fun b ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2))
      = [encode (ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.1),
         encode (ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.2)] := by
  rw [subArgs_succ, if_pos h]; simp

omit [L.Primcodable] in
private lemma vs_quant (n d : ℕ) (h45 : ¬(d.unpair.1 = 4 ∨ d.unpair.1 = 5))
    (h : d.unpair.1 = 6 ∨ d.unpair.1 = 7) :
    (subArgs (n, d + 1)).map (fun b ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2))
      = [encode (ofNat (L := L) (ξ := ξ) (n + 1) d.unpair.2)] := by
  rw [subArgs_succ, if_neg h45, if_pos h]; simp

lemma subArgs_ord (b : ℕ × ℕ) : ∀ b' ∈ subArgs b, b'.2 < b.2 := by
  rcases b with ⟨n, e⟩
  cases e with
  | zero => simp [subArgs]
  | succ d =>
    rw [subArgs_succ]
    by_cases h4 : d.unpair.1 = 4 ∨ d.unpair.1 = 5
    · rw [if_pos h4]
      intro b' hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      have h1 : d.unpair.2.unpair.1 ≤ d := le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)
      have h2 : d.unpair.2.unpair.2 ≤ d := le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)
      rcases hb' with rfl | rfl <;> simp <;> omega
    · rw [if_neg h4]
      by_cases h6 : d.unpair.1 = 6 ∨ d.unpair.1 = 7
      · rw [if_pos h6]
        intro b' hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        have : d.unpair.2 ≤ d := Nat.unpair_right_le _
        rcases hb' with rfl; simp; omega
      · rw [if_neg h6]; simp

omit [L.Primcodable] in
theorem step_correct (n e : ℕ) :
    step (L := L) (ξ := ξ) n e
      ((subArgs (n, e)).map (fun b ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2)))
      = encode (ofNat (L := L) (ξ := ξ) n e) := by
  cases e with
  | zero => simp [step, ofNat]
  | succ d =>
  rw [step, if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel, stepBody, ofNat]
  by_cases h4 : d.unpair.1 = 4
  · rw [vs_bin n d (Or.inl h4), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos h4, h4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rcases hφ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.1 with _ | φ
    · simp
    · rcases hψ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.2 with _ | ψ
      · simp
      · rw [if_neg (by simp)]
        simp [encode_eq_toNat, toNat]
  by_cases h5 : d.unpair.1 = 5
  · rw [vs_bin n d (Or.inr h5), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h5, h5]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rcases hφ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.1 with _ | φ
    · simp
    · rcases hψ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.2 with _ | ψ
      · simp
      · rw [if_neg (by simp)]
        simp [encode_eq_toNat, toNat]
  by_cases h6 : d.unpair.1 = 6
  · rw [vs_quant n d (by simp [h6]) (Or.inl h6), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos h6, h6]
    simp only [List.getD_cons_zero]
    rcases hφ : ofNat (L := L) (ξ := ξ) (n + 1) d.unpair.2 with _ | φ
    · simp
    · rw [if_neg (by simp)]
      simp [encode_eq_toNat, toNat]
  by_cases h7 : d.unpair.1 = 7
  · rw [vs_quant n d (by simp [h7]) (Or.inr h7), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos h7, h7]
    simp only [List.getD_cons_zero]
    rcases hφ : ofNat (L := L) (ξ := ξ) (n + 1) d.unpair.2 with _ | φ
    · simp
    · rw [if_neg (by simp)]
      simp [encode_eq_toNat, toNat]
  by_cases h2 : d.unpair.1 = 2
  · rw [if_neg (by omega), if_neg (by omega), if_pos h2, h2]
    simp [encode_eq_toNat, toNat]
  by_cases h3 : d.unpair.1 = 3
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos h3, h3]
    simp [encode_eq_toNat, toNat]
  by_cases h0 : d.unpair.1 = 0
  · rw [if_pos h0, h0]
    simp only []
    rcases hv : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToVec
        (Nat.unpair (Nat.unpair d).2).1 with _ | v'
    · rw [if_neg ?_]
      · simp
      · rintro ⟨hlen, -, -⟩
        obtain ⟨w, hw⟩ := Nat.natToVec_isSome_of_length hlen
        rw [hw] at hv; exact absurd hv (by simp)
    · have hl : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList = List.ofFn v' :=
        Nat.natToVec_eq_some_iff.mp hv
      have hlen : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList.length
          = (Nat.unpair (Nat.unpair d).2).1 := by rw [hl]; simp
      rcases hR : (decode (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).1 :
          Option (L.Rel (Nat.unpair (Nat.unpair d).2).1)) with _ | R
      · rw [if_neg ?_]
        · simp
        · rintro ⟨-, hne, -⟩; exact hne (by simp)
      · rcases hg : (Matrix.getM fun i ↦ (decode (v' i) : Option (Semiterm L ξ n))) with _ | t
        · obtain ⟨i₀, hi₀⟩ : ∃ i, (decode (v' i) : Option (Semiterm L ξ n)) = none := by
            by_contra hcon
            push Not at hcon
            choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hcon i)
            rw [Matrix.getM_option_eq_some_iff.mpr ht] at hg; exact absurd hg (by simp)
          rw [if_neg ?_]
          · simp [hg]
          · rintro ⟨-, -, hne⟩
            refine hne (stepVecT_eq_zero (j := v' i₀) ?_ ?_)
            · rw [hl]; exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
            · rw [hi₀]; simp
        · have hT : ∀ i, encode (decode (v' i) : Option (Semiterm L ξ n)) = encode (t i) + 1 :=
            fun i ↦ by rw [Matrix.getM_option_eq_some_iff.mp hg i]; simp
          have hsv : stepVecT (L := L) (ξ := ξ) n
              (Nat.natToList (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2)
              = Matrix.vecToNat (fun i ↦ encode (t i)) + 1 := by rw [hl]; exact stepVecT_ofFn hT
          rw [if_pos ⟨hlen, by simp, by rw [hsv]; simp⟩, hsv]
          simp [hg, encode_eq_toNat, toNat]
  by_cases h1 : d.unpair.1 = 1
  · rw [if_neg h0, if_pos h1, h1]
    simp only []
    rcases hv : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToVec
        (Nat.unpair (Nat.unpair d).2).1 with _ | v'
    · rw [if_neg ?_]
      · simp
      · rintro ⟨hlen, -, -⟩
        obtain ⟨w, hw⟩ := Nat.natToVec_isSome_of_length hlen
        rw [hw] at hv; exact absurd hv (by simp)
    · have hl : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList = List.ofFn v' :=
        Nat.natToVec_eq_some_iff.mp hv
      have hlen : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList.length
          = (Nat.unpair (Nat.unpair d).2).1 := by rw [hl]; simp
      rcases hR : (decode (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).1 :
          Option (L.Rel (Nat.unpair (Nat.unpair d).2).1)) with _ | R
      · rw [if_neg ?_]
        · simp
        · rintro ⟨-, hne, -⟩; exact hne (by simp)
      · rcases hg : (Matrix.getM fun i ↦ (decode (v' i) : Option (Semiterm L ξ n))) with _ | t
        · obtain ⟨i₀, hi₀⟩ : ∃ i, (decode (v' i) : Option (Semiterm L ξ n)) = none := by
            by_contra hcon
            push Not at hcon
            choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hcon i)
            rw [Matrix.getM_option_eq_some_iff.mpr ht] at hg; exact absurd hg (by simp)
          rw [if_neg ?_]
          · simp [hg]
          · rintro ⟨-, -, hne⟩
            refine hne (stepVecT_eq_zero (j := v' i₀) ?_ ?_)
            · rw [hl]; exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
            · rw [hi₀]; simp
        · have hT : ∀ i, encode (decode (v' i) : Option (Semiterm L ξ n)) = encode (t i) + 1 :=
            fun i ↦ by rw [Matrix.getM_option_eq_some_iff.mp hg i]; simp
          have hsv : stepVecT (L := L) (ξ := ξ) n
              (Nat.natToList (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2)
              = Matrix.vecToNat (fun i ↦ encode (t i)) + 1 := by rw [hl]; exact stepVecT_ofFn hT
          rw [if_pos ⟨hlen, by simp, by rw [hsv]; simp⟩, hsv]
          simp [hg, encode_eq_toNat, toNat]
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
      if_neg h5, if_neg h6, if_neg h7]
    match hi : d.unpair.1 with
    | 0 => exact absurd hi h0
    | 1 => exact absurd hi h1
    | 2 => exact absurd hi h2
    | 3 => exact absurd hi h3
    | 4 => exact absurd hi h4
    | 5 => exact absurd hi h5
    | 6 => exact absurd hi h6
    | 7 => exact absurd hi h7
    | k + 8 => simp

theorem primrec_subArgs : Primrec subArgs := by
  unfold subArgs;
  aesop (config := primrecConfig) (rule_sets := [Primrec])

theorem primrec_step :
    Primrec fun q : (ℕ × ℕ) × List ℕ ↦ step (L := L) (ξ := ξ) q.1.1 q.1.2 q.2 := by
  unfold step stepBody;
  aesop (config := primrecConfig) (rule_sets := [Primrec])

/-- `fun n e ↦ encode (Semiformula.ofNat n e)` is primitive recursive. With
`Semiterm.encode_ofNat_primrec` this closes issue #506: `Primcodable` instances for both
`Semiterm L ξ n` and `Semiformula L ξ n`, for every language satisfying the uniform-in-arity
condition `Language.Primcodable`. -/
theorem encode_ofNat_primrec :
    Primrec₂ fun n e : ℕ ↦ encode (ofNat (L := L) (ξ := ξ) n e) :=
  Primrec.nat_omega_rec' (fun b : ℕ × ℕ ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2))
    (m := fun b ↦ b.2) (l := subArgs)
    (g := fun b vs ↦ some (step (L := L) (ξ := ξ) b.1 b.2 vs))
    Primrec.snd primrec_subArgs (Primrec.option_some.comp primrec_step)
    subArgs_ord (fun b ↦ congrArg some (step_correct b.1 b.2))

/-- As with the term instance, this sits on `Semiformula.encodable` rather than introducing a
second `Encodable`; the examples below check that, and that `encode` and `decode` are still
`toNat` and `ofNat` definitionally. -/
instance primcodable {n : ℕ} : Primcodable (Semiformula L ξ n) where
  toEncodable := Semiformula.encodable
  prim := Primrec.nat_iff.mp <|
    (encode_ofNat_primrec (L := L) (ξ := ξ)).comp (Primrec.const n) Primrec.id

example {n : ℕ} : (Semiformula.primcodable (L := L) (ξ := ξ) (n := n)).toEncodable
    = Semiformula.encodable := by with_reducible_and_instances rfl

example {n : ℕ} (φ : Semiformula L ξ n) : encode φ = toNat φ := rfl

example {n : ℕ} (e : ℕ) : (decode e : Option (Semiformula L ξ n)) = ofNat n e := rfl

example {n : ℕ} (φ : Semiformula L ξ n) :
    (decode (encode φ) : Option (Semiformula L ξ n)) = some φ := Encodable.encodek φ

-- `encode`, not `toNat`: the two differ at `reducible` transparency.
theorem primrec₂_and {n : ℕ} : Primrec₂ (fun φ ψ : Semiformula L ξ n ↦ φ ⋏ ψ) :=
  Primrec₂.encode_iff.mp <| Primrec₂.of_eq
    (f := fun φ ψ : Semiformula L ξ n ↦ Nat.pair 4 ((encode φ).pair (encode ψ)) + 1)
    (by aesop (config := primrecConfig) (rule_sets := [Primrec])) fun φ ψ ↦ (encode_and φ ψ).symm

theorem primrec₂_or {n : ℕ} : Primrec₂ (fun φ ψ : Semiformula L ξ n ↦ φ ⋎ ψ) :=
  Primrec₂.encode_iff.mp <| Primrec₂.of_eq
    (f := fun φ ψ : Semiformula L ξ n ↦ Nat.pair 5 ((encode φ).pair (encode ψ)) + 1)
    (by aesop (config := primrecConfig) (rule_sets := [Primrec])) fun φ ψ ↦ (encode_or φ ψ).symm

end Semiformula

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Fixpoint (from Vendor/Foundation/FirstOrder/Arithmetic/HFS/Fixpoint.lean) -/


section
/-!

# Fixpoint Construction

This is a version of the Knaster-Tarski theorem on fixpoints for $\mathsf I\Sigma_1$.

This is described in theorems 2.15 – 2.16 of [NS26].

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace Fixpoint

-- `Fixpoint` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Arithmetic.Fixpoint.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Fixpoint`).
set_option linter.dupNamespace false

structure Blueprint (k : ℕ) where
  core : 𝚫ᴬ₁.Semisentence (k + 2)

namespace Blueprint

variable {k} (φ : Blueprint k)

instance : Coe (Blueprint k) (𝚫ᴬ₁.Semisentence (k + 2)) := ⟨Blueprint.core⟩

def succDef : 𝚺ᴬ₁.Semisentence (k + 3) := .mkSigma
  (Semiformula.ballLT (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 3)]) (φ.core.sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 4))))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 3)]) (φ.core.pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 4)))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]))))

def prBlueprint : PR.Blueprint k where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  succ := φ.succDef

def limSeqDef : 𝚺ᴬ₁.Semisentence (k + 2) := (φ.prBlueprint).resultDef

def fixpointDef : 𝚺ᴬ₁.Semisentence (k + 1) :=
  .mkSigma (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ.limSeqDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 3))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 2), (Semiterm.bvar 0)]))))

def fixpointDefΔ₁ : 𝚫ᴬ₁.Semisentence (k + 1) := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ.limSeqDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 2))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ.limSeqDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 2))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))

end Blueprint

variable (V)

structure Construction {k : ℕ} (φ : Blueprint k) where
  /-- `c.Φ v Y x` states that `x ∈ Φ(Y)`. -/
  Φ : (Fin k → V) → Set V → V → Prop
  defined : 𝚫ᴬ₁.Defined (fun v ↦ Φ (v ·.succ.succ) {x | x ∈ v 1} (v 0)) φ.core
  monotone {C C' : Set V} (h : C ⊆ C') {v x} : Φ v C x → Φ v C' x

class Construction.Finite {k : ℕ} {φ : Blueprint k} (c : Construction V φ) where
  finite {C : Set V} {v x} : c.Φ v C x → ∃ m, c.Φ v {y ∈ C | y < m} x

class Construction.StrongFinite {k : ℕ} {φ : Blueprint k} (c : Construction V φ) where
  strong_finite {C : Set V} {v x} : c.Φ v C x → c.Φ v {y ∈ C | y < x} x

instance {k : ℕ} {φ : Blueprint k} (c : Construction V φ) [c.StrongFinite] : c.Finite where
  finite {_ _ x} := fun h ↦ ⟨x, Construction.StrongFinite.strong_finite h⟩

variable {V}

namespace Construction

variable {k : ℕ} {φ : Blueprint k} (c : Construction V φ) (v : Fin k → V)

lemma eval_formula (v : Fin k.succ.succ → V) :
    φ.core.val.Evalb v ↔ c.Φ (v ·.succ.succ) {x | x ∈ v 1} (v 0) := c.defined.iff

lemma succ_existsUnique (s ih : V) :
    ∃! u : V, ∀ x, (x ∈ u ↔ x ≤ s ∧ c.Φ v {z | z ∈ ih} x) := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ x ≤ s ∧ c.Φ v {z | z ∈ ih} x := by
    apply Bounding.HierarchySymbol.Definable.and (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      ⟨φ.core.sigma.rew <| Rew.embSubsts (#0 :> &ih :> fun i ↦ &(v i)),
        by intro x; simp [Bounding.HierarchySymbol.Semiformula.val_sigma, c.eval_formula]⟩
  exact finite_comprehension₁! this
    ⟨s + 1, fun i ↦ by rintro ⟨hi, _⟩; exact lt_succ_iff_le.mpr hi⟩

noncomputable def succ (s ih : V) : V := Classical.choose! (c.succ_existsUnique v s ih)

variable {v}

lemma mem_succ_iff {v : Fin k → V} {s ih x : V} :
    x ∈ c.succ v s ih ↔ x ≤ s ∧ c.Φ v {z | z ∈ ih} x :=
  Classical.choose!_spec (c.succ_existsUnique v s ih) x

private lemma succ_graph {u v s ih} :
    u = c.succ v s ih ↔ ∀ x < u + (s + 1), x ∈ u ↔ x ≤ s ∧ c.Φ v {z | z ∈ ih} x :=
  ⟨by rintro rfl x _; simp [mem_succ_iff], by
    intro h; apply mem_ext
    intro x; constructor
    · intro hx; exact c.mem_succ_iff.mpr <| h x (lt_of_lt_of_le (lt_of_mem hx) (by simp)) |>.mp hx
    · intro hx
      exact h x (lt_of_lt_of_le (lt_succ_iff_le.mpr (c.mem_succ_iff.mp hx).1)
        (by simp)) |>.mpr (c.mem_succ_iff.mp hx)⟩

lemma succ_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin (k + 2) → V ↦ c.succ (v ·.succ.succ) (v 1) (v 0)) φ.succDef :=
  .mk fun v ↦ by
  simp [Blueprint.succDef, succ_graph, Bounding.HierarchySymbol.Semiformula.val_sigma,
    c.eval_formula,
    c.defined.proper.iff', -and_imp,  BinderNotation.finSuccItr]
  grind

lemma eval_succDef (v : Fin (k + 3) → V) :
    φ.succDef.val.Evalb v ↔ v 0 = c.succ (v ·.succ.succ.succ) (v 2) (v 1) := c.succ_defined.iff

noncomputable def prConstruction : PR.Construction V φ.prBlueprint where
  zero := fun _ ↦ ∅
  succ := c.succ
  zero_defined := .mk fun v ↦ by simp [Blueprint.prBlueprint, emptyset_def]
  succ_defined := .mk fun v ↦ by simp [Blueprint.prBlueprint, c.eval_succDef]

variable (v)

noncomputable def limSeq (s : V) : V := c.prConstruction.result v s

variable {v}

@[simp] lemma limSeq_zero : c.limSeq v 0 = ∅ := by simp [limSeq, prConstruction]

lemma limSeq_succ (s : V) : c.limSeq v (s + 1) = c.succ v s (c.limSeq v s) := by
  simp [limSeq, prConstruction]

lemma termSet_defined : 𝚺ᴬ₁.DefinedFunction (fun v ↦ c.limSeq (v ·.succ) (v 0)) φ.limSeqDef := .mk
  fun v ↦ by simp [c.prConstruction.result_defined_iff, Blueprint.limSeqDef]; rfl

@[simp] lemma eval_limSeqDef (v : Fin (k + 2) → V) :
    φ.limSeqDef.val.Evalb v ↔ v 0 = c.limSeq (v ·.succ.succ) (v 1) := c.termSet_defined.iff

instance limSeq_definable :
  𝚺ᴬ₁.DefinableFunction (fun v ↦ c.limSeq (v ·.succ) (v 0)) := c.termSet_defined.to_definable

@[simp, aesop 10 (rule_sets := [Definability]) safe] instance limSeq_definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1].DefinableFunction (fun v ↦ c.limSeq (v ·.succ) (v 0)) :=
  c.limSeq_definable.of_sigmaOne

lemma mem_limSeq_succ_iff {x s : V} :
    x ∈ c.limSeq v (s + 1) ↔ x ≤ s ∧ c.Φ v {z | z ∈ c.limSeq v s} x := by
  simp [limSeq_succ, mem_succ_iff]

lemma limSeq_cumulative {s s' : V} : s ≤ s' → c.limSeq v s ⊆ c.limSeq v s' := by
  induction s' using ISigma1.sigma1_succ_induction generalizing s
  · apply Bounding.HierarchySymbol.Definable.arithmetic_ball_le (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
    apply Bounding.HierarchySymbol.Definable.comp₂
    · exact ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i)),
      by intro v; simp [c.eval_limSeqDef]⟩
    · exact ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #2 :> fun i ↦ &(v i)),
      by intro v; simp [c.eval_limSeqDef]⟩
  case zero =>
    simp only [nonpos_iff_eq_zero, limSeq_zero]; rintro rfl; simp
  case succ s' ih =>
    intro hs u hu
    rcases zero_or_succ s with (rfl | ⟨s, rfl⟩)
    · simp at hu
    have hs : s ≤ s' := by simpa using hs
    rcases c.mem_limSeq_succ_iff.mp hu with ⟨hu, Hu⟩
    exact c.mem_limSeq_succ_iff.mpr ⟨_root_.le_trans hu hs, c.monotone (fun z hz ↦ ih hs hz) Hu⟩

lemma mem_limSeq_self [c.StrongFinite] {u s : V} :
    u ∈ c.limSeq v s → u ∈ c.limSeq v (u + 1) := by
  induction u using ISigma1.pi1_order_induction generalizing s
  · apply Bounding.HierarchySymbol.Definable.all
    apply Bounding.HierarchySymbol.Definable.imp
    · apply Bounding.HierarchySymbol.Definable.comp₂
        ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i)),
          by intro v; simp [c.eval_limSeqDef]⟩
        (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
    · apply Bounding.HierarchySymbol.Definable.comp₂
        ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> fun i ↦ &(v i)),
          by intro v; simp [c.eval_limSeqDef]⟩
        (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
  case ind u ih =>
    rcases zero_or_succ s with (rfl | ⟨s, rfl⟩)
    · simp
    intro hu
    rcases c.mem_limSeq_succ_iff.mp hu with ⟨_, Hu⟩
    have : c.Φ v {z | z ∈ c.limSeq v s ∧ z < u} u := StrongFinite.strong_finite Hu
    have : c.Φ v {z | z ∈ c.limSeq v u} u :=
      c.monotone (by
        simp only [Set.ofPred_subset_ofPred, and_imp]
        intro z hz hzu
        exact c.limSeq_cumulative (succ_le_iff_lt.mpr hzu) (ih z hzu hz))
        this
    exact c.mem_limSeq_succ_iff.mpr ⟨by rfl, this⟩

variable (v)

/-- `c.Fixpoint v x` states that `x ∈ Φ_Fix` (for a specific witness `Φ_Fix`). -/
def Fixpoint (x : V) : Prop := ∃ s, x ∈ c.limSeq v s

variable {v}

lemma fixpoint_iff [c.StrongFinite] {x : V} : c.Fixpoint v x ↔ x ∈ c.limSeq v (x + 1) :=
  ⟨by rintro ⟨s, hs⟩; exact c.mem_limSeq_self hs, fun h ↦ ⟨x + 1, h⟩⟩

lemma fixpoint_iff_succ {x : V} : c.Fixpoint v x ↔ ∃ u, x ∈ c.limSeq v (u + 1) :=
  ⟨by
    rintro ⟨u, h⟩
    rcases zero_or_succ u with (rfl | ⟨u, rfl⟩)
    · simp at h
    · exact ⟨u, h⟩, by rintro ⟨u, h⟩; exact ⟨u + 1, h⟩⟩

lemma finite_upperbound (m : V) : ∃ s, ∀ z < m, c.Fixpoint v z → z ∈ c.limSeq v s := by
  have : ∃ F : V, ∀ x, x ∈ F ↔ x < m ∧ c.Fixpoint v x := by
    have : 𝚺ᴬ₁-Predicate fun x ↦ x < m ∧ c.Fixpoint v x :=
      Bounding.HierarchySymbol.Definable.and (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
        (Bounding.HierarchySymbol.Definable.exs
          (Bounding.HierarchySymbol.Definable.comp₂
            ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i)),
              by intro v; simp [c.eval_limSeqDef]⟩
            (by aesop (config := { terminal := true }) (rule_sets := [Definability]))))
    exact finite_comprehension₁! this ⟨m, fun i hi ↦ hi.1⟩ |>.exists
  rcases this with ⟨F, hF⟩
  have : ∀ x ∈ F, ∃ u, x ∈ c.limSeq v u := by
    intro x hx; exact hF x |>.mp hx |>.2
  have : ∃ f, IsMapping f ∧ domain f = F ∧ ∀ (x y : V), (pair (x) (y)) ∈ f →
      x ∈ c.limSeq v y := sigmaOne_skolem
    (by apply Bounding.HierarchySymbol.Definable.comp₂
          ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #2 :> fun i ↦ &(v i)),
            by intro v; simp [c.eval_limSeqDef]⟩
          (by aesop (config := { terminal := true }) (rule_sets := [Definability]))) this
  rcases this with ⟨f, mf, rfl, hf⟩
  exact ⟨f, by
    intro z hzm hz
    have : ∃ u, (pair (z) (u)) ∈ f := mf.get_exists_uniq ((hF z).mpr ⟨hzm, hz⟩) |>.exists
    rcases this with ⟨u, hu⟩
    have : z ∈ c.limSeq v u := hf z u hu
    exact c.limSeq_cumulative (le_of_lt <| lt_of_mem_rng hu) this⟩

theorem case [c.Finite] {x : V} : c.Fixpoint v x ↔ c.Φ v {z | c.Fixpoint v z} x :=
  ⟨by intro h
      rcases c.fixpoint_iff_succ.mp h with ⟨u, hu⟩
      have : c.Φ v {z | z ∈ c.limSeq v u} x := (c.mem_limSeq_succ_iff.mp hu).2
      exact c.monotone (fun z hx ↦ by exact ⟨u, hx⟩) this,
   by intro hx
      rcases Finite.finite hx with ⟨m, hm⟩
      have : ∃ s, ∀ z < m, c.Fixpoint v z → z ∈ c.limSeq v s := c.finite_upperbound m
      rcases this with ⟨s, hs⟩
      have : c.Φ v {z | z ∈ c.limSeq v s} x :=
        c.monotone (by
          simp only [Set.ofPred_subset_ofPred, and_imp]
          intro z hz hzm; exact hs z hzm hz)
          hm
      exact ⟨max s x + 1,
        c.mem_limSeq_succ_iff.mpr <| ⟨by simp,
          c.monotone (fun z hz ↦ c.limSeq_cumulative (by simp) hz) this⟩⟩⟩

section

lemma fixpoint_defined : 𝚺ᴬ₁.Defined (fun v ↦ c.Fixpoint (v ·.succ) (v 0)) φ.fixpointDef :=
  .mk fun v ↦ by
  simp [Blueprint.fixpointDef, c.eval_limSeqDef]; rfl

@[simp] lemma eval_fixpointDef (v : Fin (k + 1) → V) :
    φ.fixpointDef.val.Evalb v ↔ c.Fixpoint (v ·.succ) (v 0) := c.fixpoint_defined.iff

lemma fixpoint_definedΔ₁ [c.StrongFinite] :
    𝚫ᴬ₁.Defined (fun v ↦ c.Fixpoint (v ·.succ) (v 0)) φ.fixpointDefΔ₁ :=
  ⟨by intro v; simp [Blueprint.fixpointDefΔ₁, c.eval_limSeqDef],
   by intro v; simp [Blueprint.fixpointDefΔ₁, c.eval_limSeqDef, fixpoint_iff]⟩

@[simp] lemma eval_fixpointDefΔ₁ [c.StrongFinite] (v : Fin (k + 1) → V) :
    φ.fixpointDefΔ₁.val.Evalb v ↔ c.Fixpoint (v ·.succ) (v 0) := c.fixpoint_definedΔ₁.iff

end

theorem induction [c.StrongFinite] {Γ : Polarity} {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (H : ∀ C : Set V, (∀ x ∈ C, c.Fixpoint v x ∧ P x) → ∀ x, c.Φ v C x → P x) :
    ∀ x, c.Fixpoint v x → P x := by
  apply InductionOnHierarchy.order_induction_sigma (Γ := Γ) (s := 1)
    (P := fun x ↦ c.Fixpoint v x → P x)
  · apply Bounding.HierarchySymbol.Definable.imp
      (Bounding.HierarchySymbol.DefinablePred.comp
        (by
          apply Bounding.HierarchySymbol.Definable.of_deltaOne
          exact ⟨φ.fixpointDefΔ₁.rew <| Rew.embSubsts <| #0 :> fun x ↦ &(v x),
            c.fixpoint_definedΔ₁.proper.rew' _,
            by intro v; simp [c.eval_fixpointDefΔ₁]⟩)
        (by aesop (config := { terminal := true }) (rule_sets := [Definability])))
      (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
  intro x ih hx
  have : c.Φ v {y | c.Fixpoint v y ∧ y < x} x := StrongFinite.strong_finite (c.case.mp hx)
  exact H {y | c.Fixpoint v y ∧ y < x} (by intro y ⟨hy, hyx⟩; exact ⟨hy, ih y hyx hy⟩) x this

end Construction

attribute [irreducible] Blueprint.fixpointDef

end Fixpoint

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Vec (from Vendor/Foundation/FirstOrder/Arithmetic/HFS/Vec.lean) -/


section
set_option autoImplicit true
/-!

# Vec

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section adjoin

noncomputable instance : Adjoin V V := ⟨(fun a b ↦ (pair a b) + 1)⟩

scoped infixr:67 " ∷ " => adjoin

lemma adjoin_def (x v : V) : x ∷ v = (pair (x) (v)) + 1 := rfl

@[simp] lemma fstIdx_adjoin (x v : V) : fstIdx (x ∷ v) = x := by simp [adjoin_def, fstIdx]

@[simp] lemma sndIdx_adjoin (x v : V) : sndIdx (x ∷ v) = v := by simp [adjoin_def, sndIdx]

lemma succ_eq_adjoin (x : V) : x + 1 = π₁ x ∷ π₂ x := by simp [adjoin_def]

@[simp] lemma lt_adjoin (x v : V) : x < x ∷ v := by simp [adjoin_def, lt_succ_iff_le]

@[simp] lemma lt_adjoin' (x v : V) : v < x ∷ v := by simp [adjoin_def, lt_succ_iff_le]

@[simp] lemma zero_lt_adjoin (x v : V) : 0 < x ∷ v := by simp [adjoin_def]

@[simp] lemma adjoin_ne_zero (x v : V) : x ∷ v ≠ 0 := by simp [adjoin_def]

@[simp] lemma zero_ne_adjoin (x v : V) : 0 ≠ x ∷ v := by symm; simp [adjoin_def]

lemma nil_or_adjoin (z : V) : z = 0 ∨ ∃ x v, z = x ∷ v := by
  rcases zero_or_succ z with (rfl | ⟨z, rfl⟩)
  · left; rfl
  · right; exact ⟨π₁ z, π₂ z, by simp [succ_eq_adjoin]⟩

@[simp] lemma adjoin_inj (x₁ x₂ v₁ v₂ : V) :
    x₁ ∷ v₁ = x₂ ∷ v₂ ↔ x₁ = x₂ ∧ v₁ = v₂ := by simp [adjoin_def]

lemma adjoin_le_adjoin {x₁ x₂ v₁ v₂ : V} (hx : x₁ ≤ x₂) (hv : v₁ ≤ v₂) :
    x₁ ∷ v₁ ≤ x₂ ∷ v₂ := by simpa [adjoin_def] using pair_le_pair hx hv

section

def _root_.FFL.FirstOrder.Arithmetic.adjoinDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))

instance adjoin_defined : 𝚺ᴬ₀-Function₂ (adjoin : V → V → V) via adjoinDef := .mk fun v ↦ by
  simp_all [adjoinDef, adjoin_def]

instance adjoin_definable : 𝚺ᴬ₀-Function₂ (adjoin : V → V → V) := adjoin_defined.to_definable

instance adjoin_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (adjoin : V → V → V) := adjoin_definable.of_zero

def _root_.FFL.FirstOrder.Arithmetic.mkVec₁Def : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (adjoinDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> (![])))))

instance mkVec₁_defined : 𝚺ᴬ₀-Function₁ (fun x : V ↦ (adjoin (x) (0))) via mkVec₁Def := .mk fun v ↦ by
  simp [mkVec₁Def]

instance mkVec₁_definable : 𝚺ᴬ₀-Function₁ (fun x : V ↦ (adjoin (x) (0))) := mkVec₁_defined.to_definable

instance mkVec₁_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (fun x : V ↦ (adjoin (x) (0))) := mkVec₁_definable.of_zero

def _root_.FFL.FirstOrder.Arithmetic.mkVec₂Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkVec₁Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (adjoinDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))

instance mkVec₂_defined : 𝚺ᴬ₁-Function₂ (fun x y : V ↦ (adjoin (x) ((adjoin (y) (0))))) via mkVec₂Def := .mk fun v ↦ by
  simp [mkVec₂Def]

instance mkVec₂_definable : 𝚺ᴬ₁-Function₂ (fun x y : V ↦ (adjoin (x) ((adjoin (y) (0))))) := mkVec₂_defined.to_definable

instance mkVec₂_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (fun x y : V ↦ (adjoin (x) ((adjoin (y) (0))))) :=
  mkVec₂_definable.of_sigmaOne

end

end adjoin

/-!

### N-th element of List

-/

namespace Nth

def Phi (C : Set V) (pr : V) : Prop :=
  (∃ v, pr = (pair (v) ((pair (0) (fstIdx v))))) ∨ (∃ v i x, pr = (pair (v) ((pair (i + 1) (x)))) ∧ (pair (sndIdx v) ((pair (i) (x)))) ∈ C)

private lemma phi_iff (C pr : V) :
    Phi {x | x ∈ C} pr ↔
    (∃ v ≤ pr, ∃ fst ≤ v, fst = fstIdx v ∧ pr = (pair (v) ((pair (0) (fst))))) ∨
    (∃ v ≤ pr, ∃ i ≤ pr, ∃ x ≤ pr, pr = (pair (v) ((pair (i + 1) (x)))) ∧
      ∃ snd ≤ v, snd = sndIdx v ∧ ∃ six < C, six = (pair (snd) ((pair (i) (x)))) ∧ six ∈ C) := by
  constructor
  · rintro (⟨v, rfl⟩ | ⟨v, i, x, rfl, hC⟩)
    · left; exact ⟨v, by simp, _, by simp, rfl, rfl⟩
    · right; exact ⟨v, by simp,
        i, le_trans (le_trans (by simp) (le_pair_left _ _)) (le_pair_right _ _),
        x, le_trans (by simp) (le_pair_right _ _), rfl, _, by simp, rfl, _, lt_of_mem hC, rfl, hC⟩
  · rintro (⟨v, _, _, _, rfl, rfl⟩ | ⟨v, _, i, _, x, _, rfl, _, _, rfl, _, _, rfl, hC⟩)
    · left; exact ⟨v, rfl⟩
    · right; exact ⟨v, i, x, rfl, hC⟩

def blueprint : Fixpoint.Blueprint 0 where
  core := .ofZero
    (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (pair₃Def ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![]))))))))) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 0) :> (![])))))) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sndIdxDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (Semiformula.bexsLT (Semiterm.bvar 5) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 6)]))))))))))
    (by simp))
    _

def adjointruction : Fixpoint.Construction V blueprint where
  Φ := fun _ ↦ Phi
  defined := .of_zero <| .mk fun v ↦ by simp [phi_iff]
  monotone := by
    rintro C C' hC _ x (h | ⟨v, i, x, rfl, h⟩)
    · left; exact h
    · right; exact ⟨v, i, x, rfl, hC h⟩

instance : adjointruction.Finite V where
  finite := by
    rintro C v x (h | ⟨v, i, x, rfl, h⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨(pair (sndIdx v) ((pair (i) (x)))) + 1, Or.inr ⟨v, i, x, rfl, h, by simp⟩⟩

def Graph : V → Prop := adjointruction.Fixpoint ![]

section

def graphDef : 𝚺ᴬ₁.Semisentence 1 := blueprint.fixpointDef

instance graph_defined : 𝚺ᴬ₁-Predicate (Graph : V → Prop) via graphDef :=
  adjointruction.fixpoint_defined

instance graph_definable : 𝚺ᴬ₁-Predicate (Graph : V → Prop) := graph_defined.to_definable

instance graph_definable' : 𝚺ᴬ_[0 + 1]-Predicate (Graph : V → Prop) := graph_definable

end

/-- TODO: move -/
@[simp] lemma zero_ne_add_one (x : V) : 0 ≠ x + 1 := ne_of_lt (by simp)

lemma graph_case {pr : V} :
    Graph pr ↔
    (∃ v, pr = (pair (v) ((pair (0) (fstIdx v))))) ∨ (∃ v i x, pr = (pair (v) ((pair (i + 1) (x)))) ∧ Graph (pair (sndIdx v) ((pair (i) (x))))) :=
  adjointruction.case

lemma graph_zero {v x : V} :
    Graph (pair (v) ((pair (0) (x)))) ↔ x = fstIdx v := by
  constructor
  · intro h
    rcases graph_case.mp h with (⟨w, h⟩ | ⟨w, i, x, h, _⟩)
    · rcases show v = w ∧ x = fstIdx w by simpa using h with ⟨rfl, rfl, rfl⟩; rfl
    · simp at h
  · rintro rfl; exact graph_case.mpr <| Or.inl ⟨v, rfl⟩

lemma graph_succ {v i x : V} :
    Graph (pair (v) ((pair (i + 1) (x)))) ↔ Graph (pair (sndIdx v) ((pair (i) (x)))) := by
  constructor
  · intro h
    rcases graph_case.mp h with (⟨w, h⟩ | ⟨w, j, y, h, hw⟩)
    · simp at h
    · rcases show v = w ∧ i = j ∧ x = y by simpa using h with ⟨rfl, rfl, rfl⟩; exact hw
  · intro h; exact graph_case.mpr <| Or.inr ⟨v, i, x, rfl, h⟩

lemma graph_exists (v i : V) : ∃ x, Graph (pair (v) ((pair (i) (x)))) := by
  suffices ∀ i' ≤ i, ∀ v' ≤ v, ∃ x, Graph (pair (v') ((pair (i') (x)))) from this i (by simp) v (by simp)
  intro i' hi'
  induction i' using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    intro v' _
    exact ⟨fstIdx v', graph_case.mpr <| Or.inl ⟨v', rfl⟩⟩
  case succ i' ih =>
    intro v' hv'
    rcases ih (le_trans le_self_add hi') (sndIdx v') (le_trans (by simp) hv') with ⟨x, hx⟩
    exact ⟨x, graph_case.mpr <| Or.inr ⟨v', i', x, rfl, hx⟩⟩

lemma graph_unique {v i x₁ x₂ : V} : Graph (pair (v) ((pair (i) (x₁)))) → Graph (pair (v) ((pair (i) (x₂)))) → x₁ = x₂ := by
  induction i using ISigma1.pi1_succ_induction generalizing v x₁ x₂
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    simp only [graph_zero]
    rintro rfl rfl; rfl
  case succ i ih =>
    simp only [graph_succ]
    exact ih

lemma graph_existsUnique (v i : V) : ∃! x, Graph (pair (v) ((pair (i) (x)))) := by
  rcases graph_exists v i with ⟨x, hx⟩
  exact ExistsUnique.intro x hx (fun y hy ↦ graph_unique hy hx)

end Nth

section nth

open Nth

noncomputable def nth (v i : V) : V := Classical.choose! (graph_existsUnique v i)

scoped notation:max v:max ".[" i "]" => nth v i

lemma nth_graph (v i : V) : Graph (pair (v) ((pair (i) (v.[i])))) :=
  Classical.choose!_spec (graph_existsUnique v i)

lemma nth_eq_of_graph {v i x : V} (h : Graph (pair (v) ((pair (i) (x))))) : nth v i = x :=
  graph_unique (nth_graph v i) h

lemma nth_zero (v : V) : v.[0] = fstIdx v := nth_eq_of_graph (graph_zero.mpr rfl)

lemma nth_succ (v i : V) : v.[i + 1] = (sndIdx v).[i] :=
  nth_eq_of_graph (graph_succ.mpr <| nth_graph _ _)

@[simp] lemma nth_adjoin_zero (x v : V) : (x ∷ v).[0] = x := by
  simp [nth_zero]

@[simp] lemma nth_adjoin_succ (x v i : V) : (x ∷ v).[i + 1] = v.[i] := by
  simp [nth_succ]

@[simp] lemma nth_adjoin_one (x v : V) : (x ∷ v).[1] = v.[0] := by
  simpa using nth_adjoin_succ x v 0

@[simp] lemma nth_adjoin_two (x v : V) : (x ∷ v).[2] = v.[1] := by
  simpa [-nth_adjoin_succ, one_add_one_eq_two] using nth_adjoin_succ x v 1

lemma adjoin_cases (x : V) : x = 0 ∨ ∃ y v, x = y ∷ v := by
  rcases zero_or_succ x with (rfl | ⟨z, rfl⟩)
  · simp
  · right; exact ⟨π₁ z, π₂ z, by simp [adjoin]⟩

lemma adjoin_induction (Γ) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (nil : P 0) (adjoin : ∀ x v, P v → P (x ∷ v)) : ∀ v, P v :=
  ISigma1.order_induction Γ hP (by
    intro v ih
    rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩)
    · exact nil
    · exact adjoin _ _ (ih v (by simp)))

@[elab_as_elim]
lemma adjoin_ISigma1.sigma1_succ_induction {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (nil : P 0) (adjoin : ∀ x v, P v → P (x ∷ v)) : ∀ v, P v :=
  adjoin_induction 𝚺 hP nil adjoin

@[elab_as_elim]
lemma adjoin_ISigma1.pi1_succ_induction {P : V → Prop} (hP : 𝚷ᴬ₁-Predicate P)
    (nil : P 0) (adjoin : ∀ x v, P v → P (x ∷ v)) : ∀ v, P v :=
  adjoin_induction 𝚷 hP nil adjoin

section

def _root_.FFL.FirstOrder.Arithmetic.nthDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))) (graphDef ⇜ ((Semiterm.bvar 0) :> (![])))))

set_option linter.flexible false in
instance nth_defined : 𝚺ᴬ₁-Function₂ (nth : V → V → V) via nthDef := .mk fun v ↦ by
  simp [nthDef]
  constructor
  · intro h; simp [nth_eq_of_graph h]
  · intro h; rw [h]; exact nth_graph _ _

instance nth_definable : 𝚺ᴬ₁-Function₂ (nth : V → V → V) := nth_defined.to_definable

instance nth_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (nth : V → V → V) := nth_definable.of_sigmaOne

end

lemma adjoin_absolute (a v : ℕ) : ((a ∷ v : ℕ) : V) = (a : V) ∷ (v : V) := by
  simpa using DefinedFunction.sigmaZero_absolute_func V adjoin_defined adjoin_defined ![a, v]

/-- TODO: move -/
lemma pi₁_zero : π₁ (0 : V) = 0 := nonpos_iff_eq_zero.mp (pi₁_le_self 0)

lemma pi₂_zero : π₂ (0 : V) = 0 := nonpos_iff_eq_zero.mp (pi₂_le_self 0)

@[simp] lemma nth_zero_idx (i : V) : (0).[i] = 0 := by
  induction i using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp [nth_zero, fstIdx, pi₁_zero]
  case succ i ih => simp [nth_succ, sndIdx, pi₂_zero, ih]

lemma nth_lt_of_pos {v} (hv : 0 < v) (i : V) : v.[i] < v := by
  induction i using ISigma1.pi1_succ_induction generalizing v
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    rcases zero_or_succ v with (rfl | ⟨v, rfl⟩)
    · simp at hv
    · simp [succ_eq_adjoin]
  case succ i ih =>
    rcases zero_or_succ v with (rfl | ⟨v, rfl⟩)
    · simp at hv
    · simp only [succ_eq_adjoin v, nth_adjoin_succ]
      rcases eq_zero_or_pos (π₂ v) with (h | h)
      · simp [h]
      · exact lt_trans (ih h) (by simp)

@[simp] lemma nth_le (v i : V) : v.[i] ≤ v := by
  rcases eq_zero_or_pos v with (h | h)
  · simp [h]
  · exact le_of_lt <| nth_lt_of_pos h i

end nth


/-!

### Inductivly Construction of Function on List

-/

namespace VecRec

structure Blueprint (arity : ℕ) where
  nil : 𝚺ᴬ₁.Semisentence (arity + 1)
  adjoin : 𝚺ᴬ₁.Semisentence (arity + 4)

namespace Blueprint

variable {arity : ℕ} (β : Blueprint arity)

def blueprint : Fixpoint.Blueprint arity where
  core := .mkDelta
    (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (β.nil ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 3)))) (pairDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![]))))))) (Semiformula.bexsLT (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 3) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (β.adjoin ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 7))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (memRelOpr.operator ![(Semiterm.bvar 6), (Semiterm.bvar 3), (Semiterm.bvar 2)]))))))))))
      (by simp))
    (.mkPi (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (β.nil ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 3)))) (pairDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![]))))))) (Semiformula.bexsLT (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 3) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (adjoinDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (β.adjoin ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 7))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (memRelOpr.operator ![(Semiterm.bvar 6), (Semiterm.bvar 3), (Semiterm.bvar 2)]))))))))))
      (by simp))

def graphDef : 𝚺ᴬ₁.Semisentence (arity + 1) := β.blueprint.fixpointDef

def resultDef : 𝚺ᴬ₁.Semisentence (arity + 2) :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (β.graphDef ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 3))))))

end Blueprint

variable (V)

structure Construction {arity : ℕ} (β : Blueprint arity) where
  nil (param : Fin arity → V) : V
  adjoin (param : Fin arity → V) (x xs ih) : V
  nil_defined : 𝚺ᴬ₁.DefinedFunction nil β.nil
  adjoin_defined :
    𝚺ᴬ₁.DefinedFunction (fun v ↦ adjoin (v ·.succ.succ.succ) (v 0) (v 1) (v 2)) β.adjoin

variable {V}

namespace Construction

variable {arity : ℕ} {β : Blueprint arity} (c : Construction V β)

def Phi (param : Fin arity → V) (C : Set V) (pr : V) : Prop :=
  pr = (pair (0) (c.nil param)) ∨ (∃ x xs ih, pr = (pair (x ∷ xs) (c.adjoin param x xs ih)) ∧ (pair (xs) (ih)) ∈ C)

private lemma phi_iff (param : Fin arity → V) (C pr : V) :
    c.Phi param {x | x ∈ C} pr ↔
    pr = (pair (0) (c.nil param)) ∨
    (∃ x < pr, ∃ xs < pr, ∃ ih < C, pr = (pair (x ∷ xs) (c.adjoin param x xs ih)) ∧ (pair (xs) (ih)) ∈ C) := by
  constructor
  · rintro (h | ⟨x, xs, ih, rfl, hC⟩)
    · left; exact h
    · right
      exact ⟨x, lt_of_lt_of_le (by simp) (le_pair_left _ _),
        xs, lt_of_lt_of_le (by simp) (le_pair_left _ _), ih, lt_of_mem_rng hC, rfl , hC⟩
  · rintro (h | ⟨x, _, xs, _, ih, _, rfl, hC⟩)
    · left; exact h
    · right; exact ⟨x, xs, ih, rfl, hC⟩

def adjointruction : Fixpoint.Construction V β.blueprint where
  Φ := c.Phi
  defined := .mk ⟨by
    intro v; simp [Blueprint.blueprint, c.nil_defined.iff, c.adjoin_defined.iff], by
    intro v
    symm
    simpa [Blueprint.blueprint, c.nil_defined.iff, c.adjoin_defined.iff] using c.phi_iff _ _ _⟩
  monotone := by
    rintro C C' hC _ x (h | ⟨v, i, hv, rfl, h⟩)
    · left; exact h
    · right; exact ⟨v, i, hv, rfl, hC h⟩

instance : c.adjointruction.Finite V where
  finite := by
    rintro C v x (h | ⟨x, xs, ih, rfl, h⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨(pair (xs) (ih)) + 1, Or.inr ⟨x, xs, ih, rfl, h, by simp⟩⟩

variable (param : Fin arity → V)

def Graph : V → Prop := c.adjointruction.Fixpoint param

section

lemma graph_defined : 𝚺ᴬ₁.Defined (fun v ↦ c.Graph (v ·.succ) (v 0)) β.graphDef :=
  c.adjointruction.fixpoint_defined

instance graph_definable : 𝚺ᴬ₁.Definable (fun v ↦ c.Graph (v ·.succ) (v 0)) :=
  c.graph_defined.to_definable

instance graph_definable' (param) : 𝚺ᴬ₁-Predicate (c.Graph param) := by
  simpa using Bounding.HierarchySymbol.Definable.retractiont (n := 1)
    c.graph_definable (#0 :> fun i ↦ &(param i))

instance graph_definable'' (param) : 𝚺ᴬ_[0 + 1]-Predicate (c.Graph param) :=
  c.graph_definable' param

end

variable {param}

lemma graph_case {pr : V} :
    c.Graph param pr ↔ pr = (pair (0) (c.nil param)) ∨
      (∃ x xs ih, pr = (pair (x ∷ xs) (c.adjoin param x xs ih)) ∧ c.Graph param (pair (xs) (ih))) :=
  c.adjointruction.case

lemma graph_nil {l : V} :
    c.Graph param (pair (0) (l)) ↔ l = c.nil param := by
  constructor
  · intro h
    rcases c.graph_case.mp h with (h | ⟨x, xs, ih, h, _⟩)
    · rcases show l = c.nil param by simpa using h with ⟨rfl, rfl⟩; rfl
    · simp at h
  · rintro rfl; exact c.graph_case.mpr <| Or.inl rfl

lemma graph_adjoin {x xs y : V} :
    c.Graph param (pair (x ∷ xs) (y)) ↔ ∃ y', y = c.adjoin param x xs y' ∧ c.Graph param (pair (xs) (y')) := by
  constructor
  · intro h
    rcases c.graph_case.mp h with (h | ⟨z, zs, v, h, hg⟩)
    · simp at h
    · rcases show (x = z ∧ xs = zs) ∧ y = c.adjoin param z zs v by simpa using h with
        ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨v, rfl, hg⟩
  · rintro ⟨y, rfl, h⟩; exact c.graph_case.mpr <| Or.inr ⟨x, xs, y, rfl, h⟩

variable (param)

lemma graph_exists (xs : V) : ∃ y, c.Graph param (pair (xs) (y)) := by
  induction xs using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil =>
    exact ⟨c.nil param, c.graph_nil.mpr rfl⟩
  case adjoin x xs ih =>
    · rcases ih with ⟨y, hy⟩
      exact ⟨c.adjoin param x xs y, c.graph_adjoin.mpr ⟨y, rfl, hy⟩⟩

variable {param}

lemma graph_unique {xs y₁ y₂ : V} : c.Graph param (pair (xs) (y₁)) → c.Graph param (pair (xs) (y₂)) → y₁ = y₂ := by
  induction xs using adjoin_ISigma1.pi1_succ_induction generalizing y₁ y₂
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil =>
    simp only [graph_nil]; rintro rfl rfl; rfl
  case adjoin x v ih =>
    simp only [graph_adjoin, forall_exists_index, and_imp]
    rintro l₁ rfl h₁ l₂ rfl h₂
    rcases ih h₁ h₂; rfl

variable (param)

lemma graph_existsUnique (xs : V) : ∃! y, c.Graph param (pair (xs) (y)) := by
  rcases c.graph_exists param xs with ⟨y, hy⟩
  exact ExistsUnique.intro y hy (fun y' hy' ↦ c.graph_unique hy' hy)

noncomputable def result (xs : V) : V := Classical.choose! (c.graph_existsUnique param xs)

lemma result_graph (xs : V) : c.Graph param (pair (xs) (c.result param xs)) :=
  Classical.choose!_spec (c.graph_existsUnique param xs)

lemma result_eq_of_graph {xs y : V} (h : c.Graph param (pair (xs) (y))) : c.result param xs = y :=
  c.graph_unique (c.result_graph param xs) h

@[simp] lemma result_nil : c.result param (0 : V) = c.nil param :=
  c.result_eq_of_graph param (c.graph_nil.mpr rfl)

@[simp] lemma result_adjoin (x xs : V) :
    c.result param (x ∷ xs) = c.adjoin param x xs (c.result param xs) :=
  c.result_eq_of_graph param (c.graph_adjoin.mpr ⟨_, rfl, c.result_graph param xs⟩)

section

set_option linter.flexible false in
lemma result_defined :
    𝚺ᴬ₁.DefinedFunction (fun v ↦ c.result (v ·.succ) (v 0)) β.resultDef := .mk fun v ↦ by
  simp [Blueprint.resultDef, c.graph_defined.iff]
  constructor
  · intro h; symm; simpa using c.result_eq_of_graph _ h
  · intro h; rw [h]; exact c.result_graph _ _

@[simp] lemma eval_resultDef (v : Fin (arity + 2) → V) :
    β.resultDef.val.Evalb v ↔ v 0 = c.result (v ·.succ.succ) (v 1) := c.result_defined.iff

instance result_definable : 𝚺ᴬ₁.DefinableFunction (fun v ↦ c.result (v ·.succ) (v 0)) :=
  c.result_defined.to_definable

instance result_definable' (Γ m) :
    Γᴬ_[m + 1].DefinableFunction (fun v ↦ c.result (v ·.succ) (v 0)) :=
  c.result_definable.of_sigmaOne

end

end Construction

end VecRec

/-!

### Length of List

-/

namespace Len

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  adjoin := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 3), (Semiterm.numeral 1)])])

def adjointruction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin _ _ _ ih := ih + 1
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end Len

section len

open Len

noncomputable def len (v : V) : V := adjointruction.result ![] v

@[simp] lemma len_nil : len (0 : V) = 0 := by simp [len, adjointruction]

@[simp] lemma len_adjoin (x v : V) : len (x ∷ v) = len v + 1 := by simp [len, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.lenDef : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance len_defined : 𝚺ᴬ₁-Function₁ (len : V → V) via lenDef := adjointruction.result_defined

instance len_definable : 𝚺ᴬ₁-Function₁ (len : V → V) := len_defined.to_definable

instance len_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (len : V → V) := len_definable.of_sigmaOne

end

@[simp] lemma len_zero_iff_eq_nil {v : V} : len v = 0 ↔ v = 0 := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp

lemma nth_lt_len {v i : V} (hl : len v ≤ i) : v.[i] = 0 := by
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp at hl
    simpa using ih (by simpa using hl)

@[simp] lemma len_le (v : V) : len v ≤ v := by
  induction v using adjoin_ISigma1.pi1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih =>
    simp only [len_adjoin]
    simp only [adjoin, add_le_add_iff_right]
    exact le_trans ih (le_pair_right x v)

end len

lemma nth_ext {v₁ v₂ : V} (hl : len v₁ = len v₂) (H : ∀ i < len v₁, v₁.[i] = v₂.[i]) : v₁ = v₂ := by
  induction v₁ using adjoin_ISigma1.pi1_succ_induction generalizing v₂
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil =>
    exact Eq.symm <| len_zero_iff_eq_nil.mp (by simp [←hl])
  case adjoin x₁ v₁ ih =>
    rcases nil_or_adjoin v₂ with (rfl | ⟨x₂, v₂, rfl⟩)
    · simp at hl
    have hx : x₁ = x₂ := by simpa using H 0 (by simp)
    have hv : v₁ = v₂ :=
      ih (by simpa using hl) (by intro i hi; simpa using H (i + 1) (by simpa using hi))
    simp [hx, hv]

lemma nth_ext' (l : V) {v₁ v₂ : V} (hl₁ : len v₁ = l) (hl₂ : len v₂ = l)
    (H : ∀ i < l, v₁.[i] = v₂.[i]) : v₁ = v₂ := by
  rcases hl₂; exact nth_ext hl₁ (by simpa [hl₁] using H)

lemma le_of_nth_le_nth {v₁ v₂ : V} (hl : len v₁ = len v₂) (H : ∀ i < len v₁, v₁.[i] ≤ v₂.[i]) :
    v₁ ≤ v₂ := by
  induction v₁ using adjoin_ISigma1.pi1_succ_induction generalizing v₂
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x₁ v₁ ih =>
    rcases nil_or_adjoin v₂ with (rfl | ⟨x₂, v₂, rfl⟩)
    · simp at hl
    have hx : x₁ ≤ x₂ := by simpa using H 0 (by simp)
    have hv : v₁ ≤ v₂ :=
      ih (by simpa using hl) (by intro i hi; simpa using H (i + 1) (by simpa using hi))
    exact adjoin_le_adjoin hx hv

lemma nth_lt_self {v i : V} (hi : i < len v) : v.[i] < v := by
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp at hi
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simpa using lt_trans (ih (by simpa using hi)) (by simp)

theorem sigmaOne_skolem_vec {R : V → V → Prop} (hP : 𝚺ᴬ₁-Relation R) {l}
    (H : ∀ x < l, ∃ y, R x y) : ∃ v, len v = l ∧ ∀ i < l, R i v.[i] := by
  have : ∀ k ≤ l, ∃ v, len v = k ∧ ∀ i < k, R (l - k + i) v.[i] := by
    intro k hk
    induction k using ISigma1.sigma1_succ_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero => exact ⟨0, by simp⟩
    case succ k ih =>
      rcases ih (le_trans (by simp) hk) with ⟨v, hvk, hv⟩
      have : ∃ y, R (l - (k + 1)) y := H (l - (k + 1)) (by simp [tsub_lt_iff_left hk])
      rcases this with ⟨y, hy⟩
      exact ⟨y ∷ v, by simp [hvk], fun i hi ↦ by
        rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
        · simpa using hy
        · simpa [sub_succ_add_succ (succ_le_iff_lt.mp hk) i] using hv i (by simpa using hi)⟩
  simpa using this l (by rfl)

lemma eq_singleton_iff_len_eq_one {v : V} : len v = 1 ↔ ∃ x, v = (adjoin (x) (0)) := by
  constructor
  · intro h; exact ⟨v.[0], nth_ext (by simp [h]) (by simp [h])⟩
  · rintro ⟨x, rfl⟩; simp

lemma eq_doubleton_of_len_eq_two {v : V} : len v = 2 ↔ ∃ x y, v = (adjoin (x) ((adjoin (y) (0)))) := by
  constructor
  · intro h; exact ⟨v.[0], v.[1],
      nth_ext (by simp [h, one_add_one_eq_two])
        (by simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, h])⟩
  · rintro ⟨x, y, rfl⟩; simp [one_add_one_eq_two]


/-!

### Maximum of List

-/

namespace ListMax

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  adjoin := .mkSigma (max.dfn ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin _ x _ ih := max x ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end ListMax

section listMax

open ListMax

noncomputable def listMax (v : V) : V := adjointruction.result ![] v

@[simp] lemma listMax_nil : listMax (0 : V) = 0 := by simp [listMax, adjointruction]

@[simp] lemma listMax_adjoin (x v : V) : listMax (x ∷ v) = max x (listMax v) := by
  simp [listMax, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.listMaxDef : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance listMax_defined : 𝚺ᴬ₁-Function₁ (listMax : V → V) via listMaxDef :=
  adjointruction.result_defined

instance listMax_definable : 𝚺ᴬ₁-Function₁ (listMax : V → V) := listMax_defined.to_definable

instance listMax_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (listMax : V → V) :=
  listMax_definable.of_sigmaOne

end

lemma nth_le_listMax {i v : V} (h : i < len v) : v.[i] ≤ listMax v := by
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simp [ih (by simpa using h)]

lemma listMaxss_le {v z : V} (h : ∀ i < len v, v.[i] ≤ z) : listMax v ≤ z := by
  induction v using adjoin_ISigma1.pi1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih =>
    simp only [listMax_adjoin, max_le_iff]
    constructor
    · simpa using h 0 (by simp)
    · exact ih (fun i hi ↦ by simpa using h (i + 1) (by simp [hi]))

lemma listMaxss_le_iff {v z : V} : listMax v ≤ z ↔ ∀ i < len v, v.[i] ≤ z := by
  constructor
  · intro h i hi; exact le_trans (nth_le_listMax hi) h
  · exact listMaxss_le

/-
lemma nth_le_listMaxs (v : V) (hv : v ≠ 0) : ∃ i < len v, v.[i] = listMax v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp at hv
  case adjoin x v ih =>
    simp
-/

end listMax

/-!

### Take Last k-Element

-/

namespace TakeLast

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  adjoin := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 5)]) (adjoinDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 5), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 4)])))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin (param x xs ih) := if len xs < param 0 then x ∷ xs else ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by
    suffices
      (len (v 2) < v 4 → v 0 = v 1 ∷ v 2) ∧ (v 4 ≤ len (v 2) → v 0 = v 3) ↔
      (v 0 = if len (v 2) < v 4 then v 1 ∷ v 2 else v 3) by
      simpa [blueprint, Fin.isValue]
    rcases lt_or_ge (len (v 2)) (v 4) with (hv | hv)
    · simp [hv]
    · simp [hv, not_lt_of_ge hv]

end TakeLast

section takeLast

open TakeLast

noncomputable def takeLast (v k : V) : V := adjointruction.result ![k] v

@[simp] lemma takeLast_nil : takeLast (0 : V) k = 0 := by simp [takeLast, adjointruction]

lemma takeLast_adjoin (x v : V) :
    takeLast (x ∷ v) k = if len v < k then x ∷ v else takeLast v k := by
  simp [takeLast, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.takeLastDef : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultDef

instance takeLast_defined : 𝚺ᴬ₁-Function₂ (takeLast : V → V → V) via takeLastDef :=
  adjointruction.result_defined

instance takeLast_definable : 𝚺ᴬ₁-Function₂ (takeLast : V → V → V) := takeLast_defined.to_definable

instance takeLast_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (takeLast : V → V → V) :=
  takeLast_definable.of_sigmaOne

end

lemma len_takeLast {v k : V} (h : k ≤ len v) : len (takeLast v k) = k := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp_all
  case adjoin x v ih =>
    have : k = len v + 1 ∨ k ≤ len v := by
      rcases eq_or_lt_of_le h with (h | h)
      · left; simpa using h
      · right; simpa [lt_succ_iff_le] using h
    rcases this with (rfl | hkv)
    · simp [takeLast_adjoin]
    · simp [takeLast_adjoin, not_lt_of_ge hkv, ih hkv]

@[simp] lemma takeLast_len_self (v : V) : takeLast v (len v) = v := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp [takeLast_adjoin]

/-- TODO: move -/
@[simp] lemma add_sub_add (a b c : V) : (a + c) - (b + c) = a - b :=
  add_tsub_add_eq_tsub_right a c b

@[simp] lemma takeLast_zero (v : V) : takeLast v 0 = 0 := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih => simp [takeLast_adjoin, ih]

lemma takeLast_succ_of_lt {i v : V} (h : i < len v) :
    takeLast v (i + 1) = v.[len v - (i + 1)] ∷ takeLast v i := by
  induction v using adjoin_ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp at h
  case adjoin x v ih =>
    rcases show i = len v ∨ i < len v from eq_or_lt_of_le (by simpa [lt_succ_iff_le] using h) with
      (rfl | hi)
    · simp [takeLast_adjoin]
    · have : len v - i = len v - (i + 1) + 1 := by
        rw [←Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (lt_iff_succ_le.mp hi))]
      simpa [takeLast_adjoin, lt_succ_iff_le, not_le_of_gt hi, this, not_lt_of_gt hi] using ih hi

end takeLast

/-!

### Concatation

-/

namespace Concat

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma (adjoinDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> (![])))))
  adjoin := .mkSigma (adjoinDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil param := (adjoin (param 0) (0))
  adjoin (_ x _ ih) := x ∷ ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint, Fin.isValue]

end Concat

section concat

open Concat

noncomputable def concat (v z : V) : V := adjointruction.result ![z] v

@[simp] lemma concat_nil (z : V) : concat 0 z = (adjoin (z) (0)) := by simp [concat, adjointruction]

@[simp] lemma concat_adjoin (x v z : V) : concat (x ∷ v) z = x ∷ concat v z := by
  simp [concat, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.concatDef : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultDef

instance concat_defined : 𝚺ᴬ₁-Function₂ (concat : V → V → V) via concatDef :=
  adjointruction.result_defined

instance concat_definable : 𝚺ᴬ₁-Function₂ (concat : V → V → V) := concat_defined.to_definable

instance concat_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (concat : V → V → V) :=
  concat_definable.of_sigmaOne

end

@[simp] lemma len_concat (v z : V) : len (concat v z) = len v + 1 := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih => simp [ih]

lemma concat_nth_lt (v z : V) {i} (hi : i < len v) : (concat v z).[i] = v.[i] := by
  induction v using adjoin_ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp at hi
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simp [ih (by simpa using hi)]

@[simp] lemma concat_nth_len (v z : V) : (concat v z).[len v] = z := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin x v ih => simp [ih]

lemma concat_nth_len' (v z : V) {i} (hi : len v = i) : (concat v z).[i] = z := by
  rcases hi; simp

end concat

/-!

### Membership

-/

section vec_membership

def MemVec (x v : V) : Prop := ∃ i < len v, x = v.[i]

scoped infix:40 " ∈ᵥ " => MemVec

@[simp] lemma not_memVec_empty (x : V) : ¬x ∈ᵥ 0 := by rintro ⟨i, h, _⟩; simp at h

lemma nth_mem_memVec {i v : V} (h : i < len v) : v.[i] ∈ᵥ v := ⟨i, by simp [h]⟩

@[simp] lemma memVec_insert_fst {x v : V} : x ∈ᵥ x ∷ v := ⟨0, by simp⟩

@[simp] lemma memVec_adjoin_iff {x y v : V} : x ∈ᵥ y ∷ v ↔ x = y ∨ x ∈ᵥ v := by
  constructor
  · rintro ⟨i, h, rfl⟩
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · right; simpa using nth_mem_memVec (by simpa using h)
  · rintro (rfl | hx)
    · simp
    · rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i + 1, by simp [hi]⟩

lemma le_of_memVec {x v : V} (h : x ∈ᵥ v) : x ≤ v := by
  rcases h with ⟨i, _, rfl⟩; simp

section

def _root_.FFL.FirstOrder.Arithmetic.memVecDef : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.bexsLT (Semiterm.bvar 0) (nthDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![])))))))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.bexsLT (Semiterm.bvar 0) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 0)])))))))

instance memVec_defined : 𝚫ᴬ₁-Relation (MemVec : V → V → Prop) via memVecDef :=
  ⟨by intro v; simp [memVecDef], by intro v; simp [memVecDef, MemVec]⟩

instance memVec_definable : 𝚫ᴬ₁-Relation (MemVec : V → V → Prop) := memVec_defined.to_definable

instance memVec_definable' (Γ m) : Γᴬ_[m + 1]-Relation (MemVec : V → V → Prop) :=
  memVec_definable.of_deltaOne

end

end vec_membership

/-!

### Subset

-/

section vec_subset

def SubsetVec (v w : V) : Prop := ∀ x, x ∈ᵥ v → x ∈ᵥ w

scoped infix:30 " ⊆ᵥ " => SubsetVec

@[simp, refl] lemma SubsetVec.refl (v : V) : v ⊆ᵥ v := fun _ hx ↦ hx

@[simp] lemma subsetVec_insert_tail (x v : V) : v ⊆ᵥ x ∷ v := by intro y hy; simp [hy]

section

def _root_.FFL.FirstOrder.Arithmetic.subsetVecDef : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (memVecDef.pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (memVecDef.sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))
  (.mkPi (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (memVecDef.sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (memVecDef.pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))

set_option linter.flexible false in
instance subsetVec_defined : 𝚫ᴬ₁-Relation (SubsetVec : V → V → Prop) via subsetVecDef :=
  ⟨by intro v; simp [subsetVecDef, Bounding.HierarchySymbol.Semiformula.val_sigma,
    memVec_defined.proper.iff'],
   by intro v
      simp [subsetVecDef, Bounding.HierarchySymbol.Semiformula.val_sigma,
        memVec_defined.proper.iff']
      constructor
      · intro h x hx; exact h x (le_of_memVec hx) hx
      · intro h x _; exact h x⟩

instance subsetVec_definable : 𝚫ᴬ₁-Relation (SubsetVec : V → V → Prop) :=
  subsetVec_defined.to_definable

instance subsetVec_definable' (Γ m) : Γᴬ_[m + 1]-Relation (SubsetVec : V → V → Prop) :=
  subsetVec_definable.of_deltaOne

end

end vec_subset

/-!

### Repeat

-/

section repaetVec

def repeatVec.blueprint : PR.Blueprint 1 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  succ := .mkSigma (adjoinDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))

noncomputable def repeatVec.adjointruction : PR.Construction V repeatVec.blueprint where
  zero := fun _ ↦ 0
  succ := fun x _ ih ↦ x 0 ∷ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `repeatVec x k = x ∷ x ∷ x ∷ ... k times ... ∷ 0` -/
noncomputable def repeatVec (x k : V) : V := repeatVec.adjointruction.result ![x] k

@[simp] lemma repeatVec_zero (x : V) : repeatVec x 0 = 0 := by
  simp [repeatVec, repeatVec.adjointruction]

@[simp] lemma repeatVec_succ (x k : V) : repeatVec x (k + 1) = x ∷ repeatVec x k := by
  simp [repeatVec, repeatVec.adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.repeatVecDef : 𝚺ᴬ₁.Semisentence 3 :=
  repeatVec.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance repeatVec_defined : 𝚺ᴬ₁-Function₂ (repeatVec : V → V → V) via repeatVecDef := .mk
  fun v ↦ by simp [repeatVec.adjointruction.result_defined_iff, repeatVecDef]; rfl

instance repeatVec_definable : 𝚺ᴬ₁-Function₂ (repeatVec : V → V → V) :=
  repeatVec_defined.to_definable

instance repeatVec_definable' (Γ) : Γᴬ_[m + 1]-Function₂ (repeatVec : V → V → V) :=
  repeatVec_definable.of_sigmaOne

end

@[simp] lemma len_repeatVec (x k : V) : len (repeatVec x k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case succ k ih => simp [ih]

@[simp] lemma le_repaetVec (x k : V) : k ≤ repeatVec x k := by
  simpa using len_le (repeatVec x k)

lemma nth_repeatVec (x k : V) {i} (h : i < k) : (repeatVec x k).[i] = x := by
  induction k using ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp at h
  case succ k ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simpa using ih (by simpa using h)

lemma len_repeatVec_of_nth_le {v m : V} (H : ∀ i < len v, v.[i] ≤ m) : v ≤ repeatVec m (len v) :=
  le_of_nth_le_nth (by simp) (fun i hi ↦ by simp [nth_repeatVec m (len v) hi, H i hi])

end repaetVec

/-!

### Convert to Set

-/

namespace VecToSet

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  adjoin := .mkSigma (insertDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil _ := ∅
  adjoin (_ x _ ih) := insert x ih
  nil_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end VecToSet

section vecToSet

open VecToSet

noncomputable def vecToSet (v : V) : V := adjointruction.result ![] v

@[simp] lemma vecToSet_nil : vecToSet (0 : V) = ∅ := by simp [vecToSet, adjointruction]

@[simp] lemma vecToSet_adjoin (x v : V) :
    vecToSet (x ∷ v) = insert x (vecToSet v) := by simp [vecToSet, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.vecToSetDef : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance vecToSet_defined : 𝚺ᴬ₁-Function₁ (vecToSet : V → V) via vecToSetDef :=
  adjointruction.result_defined

instance vecToSet_definable : 𝚺ᴬ₁-Function₁ (vecToSet : V → V) := vecToSet_defined.to_definable

instance vecToSet_definable' (Γ) : Γᴬ_[m + 1]-Function₁ (vecToSet : V → V) :=
  vecToSet_definable.of_sigmaOne

end

lemma mem_vecToSet_iff {v x : V} : x ∈ vecToSet v ↔ ∃ i < len v, x = v.[i] := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case nil => simp
  case adjoin y v ih =>
    simp only [vecToSet_adjoin, mem_bitInsert_iff, ih, len_adjoin]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨i + 1, by simp [hi]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp
      · right; exact ⟨i, by simpa using hi, by simp⟩

@[simp] lemma nth_mem_vecToSet {v i : V} (h : i < len v) : v.[i] ∈ vecToSet v :=
  mem_vecToSet_iff.mpr ⟨i, h, rfl⟩

end vecToSet

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Coding (from Vendor/Foundation/FirstOrder/Arithmetic/HFS/Coding.lean) -/


section
namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def finsetArithmetizeAux : List V → V
  |      [] => ∅
  | x :: xs => insert x (finsetArithmetizeAux xs)

@[simp] lemma finsetArithmetizeAux_nil : finsetArithmetizeAux ([] : List V) = ∅ := rfl

@[simp] lemma finsetArithmetizeAux_cons (x : V) (xs) :
    finsetArithmetizeAux (x :: xs) = insert x (finsetArithmetizeAux xs) := rfl

@[simp] lemma mem_finsetArithmetizeAux_iff {x : V} {s : List V} :
    x ∈ finsetArithmetizeAux s ↔ x ∈ s := by induction s <;> simp [*]

noncomputable def _root_.Finset.arithmetize (s : Finset V) : V := finsetArithmetizeAux s.toList

@[simp] lemma mem_finsetArithmetize_iff {x : V} {s : Finset V} :
    x ∈ s.arithmetize ↔ x ∈ s := by
  simp [Finset.arithmetize]

@[simp] lemma finset_empty_arithmetize : (∅ : Finset V).arithmetize = ∅ := by
  simp [Finset.arithmetize]

@[simp] lemma finset_insert_arithmetize (a : V) (s : Finset V) :
    (insert a s).arithmetize = insert a s.arithmetize := mem_ext <| by
  intro x; simp

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS (from Vendor/Foundation/FirstOrder/Arithmetic/HFS.lean) -/

end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Language.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
/-! # Internalized languages of first-order logic -/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable]

instance (k) : Semiterm.Operator.GödelNumber ℒₒᵣ (L.Func k) :=
  ⟨fun f ↦ Semiterm.Operator.numeral ℒₒᵣ (Encodable.encode f)⟩

instance (k) : Semiterm.Operator.GödelNumber ℒₒᵣ (L.Rel k) :=
  ⟨fun r ↦ Semiterm.Operator.numeral ℒₒᵣ (Encodable.encode r)⟩

variable (L)

protected class _root_.FFL.FirstOrder.Language.LORDefinable where
  func : 𝚺ᴬ₀.Semisentence 2
  rel : 𝚺ᴬ₀.Semisentence 2
  func_iff {k c : ℕ} :
    c ∈ Set.range (Encodable.encode : L.Func k → ℕ) ↔ ℕ ⊧/![k, c] func.val
  rel_iff {k c : ℕ} :
    c ∈ Set.range (Encodable.encode : L.Rel k → ℕ) ↔ ℕ ⊧/![k, c] rel.val

alias _root_.FFL.FirstOrder.Language.isFunc := Language.LORDefinable.func
alias _root_.FFL.FirstOrder.Language.isRel := Language.LORDefinable.rel
alias _root_.FFL.FirstOrder.Language.iff_isFunc := Language.LORDefinable.func_iff
alias _root_.FFL.FirstOrder.Language.iff_isRel := Language.LORDefinable.rel_iff

variable {V : Type*} [ORingStructure V] [L.LORDefinable]

def _root_.FFL.FirstOrder.Language.IsFunc (arity f : V) : Prop := V ⊧/![arity, f] L.isFunc.val

def _root_.FFL.FirstOrder.Language.IsRel (arity f : V) : Prop := V ⊧/![arity, f] L.isRel.val

variable {L}

lemma isFunc_def (k f : V) : L.IsFunc k f ↔ V ⊧/![k, f] L.isFunc.val := by rfl

lemma isRel_def (k R : V) : L.IsRel k R ↔ V ⊧/![k, R] L.isRel.val := by rfl

@[simp] lemma eval_func (v : Fin 2 → V) :
    L.isFunc.val.Evalb v ↔ L.IsFunc (v 0) (v 1) := by
  simp [Language.IsFunc, ← Matrix.fun_eq_vec_two]

@[simp] lemma eval_rel_iff (v : Fin 2 → V) :
    L.isRel.val.Evalb v ↔ L.IsRel (v 0) (v 1) := by
  simp [Language.IsRel, ← Matrix.fun_eq_vec_two]

instance _root_.FFL.FirstOrder.Language.IsFunc.defined :
    𝚺ᴬ₀-Relation (L.IsFunc (V := V)) via L.isFunc := .mk fun v ↦ by simp

instance _root_.FFL.FirstOrder.Language.IsRel.defined :
    𝚺ᴬ₀-Relation (L.IsRel (V := V)) via L.isRel := .mk fun v ↦ by simp

instance _root_.FFL.FirstOrder.Language.IsFunc.definable : 𝚺ᴬ₀-Relation (L.IsFunc (V := V)) :=
  Language.IsFunc.defined.to_definable

instance _root_.FFL.FirstOrder.Language.IsRel.definable : 𝚺ᴬ₀-Relation (L.IsRel (V := V)) :=
  Language.IsRel.defined.to_definable

@[simp,
  aesop 10 (rule_sets := [Definability]) safe] instance _root_.FFL.FirstOrder.Language.IsFunc.definable'
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation (L.IsFunc (V := V)) :=
  Bounding.HierarchySymbol.Definable.of_zero Language.IsFunc.definable

@[simp,
  aesop 10 (rule_sets := [Definability]) safe] instance _root_.FFL.FirstOrder.Language.IsRel.definable'
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation (L.IsRel (V := V)) :=
  Bounding.HierarchySymbol.Definable.of_zero Language.IsRel.definable

section

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

instance gödelQuoteFunc (k) : GödelQuote (L.Func k) V := ⟨fun f ↦ ↑(Encodable.encode f)⟩

instance gödelQuoteRel (k) : GödelQuote (L.Rel k) V := ⟨fun R ↦ ↑(Encodable.encode R)⟩

omit [L.LORDefinable] in
lemma quote_func_def {k : ℕ} (f : L.Func k) : (⌜f⌝ : V) = ↑(Encodable.encode f) := rfl

omit [L.LORDefinable] in
lemma quote_rel_def {k : ℕ} (R : L.Rel k) : (⌜R⌝ : V) = ↑(Encodable.encode R) := rfl

lemma isFunc_quote_quote {k x : ℕ} :
    L.IsFunc (V := V) k x ↔ ∃ f : L.Func k, Encodable.encode f = x :=
  have : V ⊧/![k, x] L.isFunc.val ↔ ℕ ⊧/![k, x] L.isFunc.val := by
    simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using models_iff_of_Sigma0 (V := V) (σ := L.isFunc.val) (by simp) (e := ![k, x])
  Iff.trans this <| Iff.trans L.iff_isFunc.symm <| by simp

lemma isRel_quote_quote {k x : ℕ} : L.IsRel (V := V) k x ↔ ∃ R : L.Rel k, Encodable.encode R = x :=
  have : V ⊧/![k, x] L.isRel.val ↔ ℕ ⊧/![k, x] L.isRel.val := by
    simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using models_iff_of_Sigma0 (V := V) (σ := L.isRel.val) (by simp) (e := ![k, x])
  Iff.trans this <| Iff.trans L.iff_isRel.symm <| by simp

@[simp] lemma codeIn_func_quote {k : ℕ} (f : L.Func k) : L.IsFunc (V := V) k ⌜f⌝ :=
  (isFunc_quote_quote (V := V)).mpr ⟨f, rfl⟩

@[simp] lemma codeIn_rel_quote {k : ℕ} (r : L.Rel k) : L.IsRel (V := V) k ⌜r⌝ :=
  (isRel_quote_quote (V := V)).mpr ⟨r, rfl⟩

omit [L.LORDefinable]

@[simp] lemma quote_func_inj {k : ℕ} (f₁ f₂ : L.Func k) : (⌜f₁⌝ : V) = (⌜f₂⌝ : V) ↔ f₁ = f₂ := by
  simp [quote_func_def]

@[simp] lemma quote_rel_inj {k : ℕ} (R₁ R₂ : L.Rel k) : (⌜R₁⌝ : V) = (⌜R₂⌝ : V) ↔ R₁ = R₂ := by
  simp [quote_rel_def]

@[simp] lemma coe_quote_func_nat {k : ℕ} (f : L.Func k) : ((⌜f⌝ : ℕ) : V) = (⌜f⌝ : V) := by
  simp [quote_func_def]

@[simp] lemma coe_quote_rel_nat {k : ℕ} (R : L.Rel k) : ((⌜R⌝ : ℕ) : V) = (⌜R⌝ : V) := by
  simp [quote_rel_def]

end

lemma _root_.FFL.FirstOrder.Language.ORing.of_mem_range_encode_func {k f : ℕ} :
    f ∈ Set.range (Encodable.encode : FirstOrder.Language.Func ℒₒᵣ k → ℕ) ↔
    (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1) := by
  constructor
  · rintro ⟨f, rfl⟩
    match k, f with
    | 0, Language.ORing.Func.zero => simp; rfl
    | 0, Language.ORing.Func.one => simp; rfl
    | 2, Language.ORing.Func.add => simp; rfl
    | 2, Language.ORing.Func.mul => simp; rfl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Language.ORing.Func.zero, rfl⟩
    · exact ⟨Language.ORing.Func.one, rfl⟩
    · exact ⟨Language.ORing.Func.add, rfl⟩
    · exact ⟨Language.ORing.Func.mul, rfl⟩

/-- TODO: move to Basic/Syntax/Bootstrapping.Language.lean -/
lemma _root_.FFL.FirstOrder.Language.ORing.of_mem_range_encode_rel {k r : ℕ} :
    r ∈ Set.range (Encodable.encode : FirstOrder.Language.Rel ℒₒᵣ k → ℕ) ↔
    (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) := by
  constructor
  · rintro ⟨r, rfl⟩
    match k, r with
    | 2, Language.ORing.Rel.eq => simp; rfl
    | 2, Language.ORing.Rel.lt => simp; rfl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Language.ORing.Rel.eq, rfl⟩
    · exact ⟨Language.ORing.Rel.lt, rfl⟩

instance : (ℒₒᵣ).LORDefinable where
  func := .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)])))))
  rel  := .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)])))
  func_iff {k c} := by
    simpa [models_iff] using! Language.ORing.of_mem_range_encode_func
  rel_iff {k c} := by
    simpa [models_iff] using! Language.ORing.of_mem_range_encode_rel

namespace Arithmetic

-- `Arithmetic` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Bootstrapping.Arithmetic.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Arithmetic`).
set_option linter.dupNamespace false

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def zeroIndex : ℕ := Encodable.encode (Language.Zero.zero : (ℒₒᵣ : FirstOrder.Language).Func 0)

def oneIndex : ℕ := Encodable.encode (Language.One.one : (ℒₒᵣ : FirstOrder.Language).Func 0)

def addIndex : ℕ := Encodable.encode (Language.Add.add : (ℒₒᵣ : FirstOrder.Language).Func 2)

def mulIndex : ℕ := Encodable.encode (Language.Mul.mul : (ℒₒᵣ : FirstOrder.Language).Func 2)

def eqIndex : ℕ := Encodable.encode (Language.Eq.eq : (ℒₒᵣ : FirstOrder.Language).Rel 2)

def ltIndex : ℕ := Encodable.encode (Language.LT.lt : (ℒₒᵣ : FirstOrder.Language).Rel 2)

@[simp] lemma LOR_func_zeroIndex : (ℒₒᵣ).IsFunc 0 (zeroIndex : V) := by
  simpa using! codeIn_func_quote (V := V) (L := ℒₒᵣ) Language.Zero.zero

@[simp] lemma LOR_func_oneIndex : (ℒₒᵣ).IsFunc 0 (oneIndex : V) := by
  simpa using! codeIn_func_quote (V := V) (L := ℒₒᵣ) Language.One.one

@[simp] lemma LOR_func_addIndex : (ℒₒᵣ).IsFunc 2 (addIndex : V) := by
  simpa using! codeIn_func_quote (V := V) (L := ℒₒᵣ) Language.Add.add

@[simp] lemma LOR_func_mulIndex : (ℒₒᵣ).IsFunc 2 (mulIndex : V) := by
  simpa using! codeIn_func_quote (V := V) (L := ℒₒᵣ) Language.Mul.mul

@[simp] lemma LOR_rel_eqIndex : (ℒₒᵣ).IsRel 2 (eqIndex : V) := by
  simpa using! codeIn_rel_quote (V := V) (L := ℒₒᵣ) Language.Eq.eq

@[simp] lemma LOR_rel_ltIndex : (ℒₒᵣ).IsRel 2 (ltIndex : V) := by
  simpa using! codeIn_rel_quote (V := V) (L := ℒₒᵣ) Language.LT.lt

@[simp] lemma zeroIndex_ne_oneIndex : zeroIndex ≠ oneIndex := Encodable.encode_injective.ne nofun

@[simp] lemma addIndex_ne_mulIndex : addIndex ≠ mulIndex := Encodable.encode_injective.ne nofun

@[simp] lemma eqIndex_ne_ltIndex : eqIndex ≠ ltIndex := Encodable.encode_injective.ne nofun

private lemma func_def_LOR :
    (ℒₒᵣ).isFunc =
      .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)]))))) := rfl

private lemma rel_def_LOR : (ℒₒᵣ).isRel = .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)]))) := rfl

private lemma coe_zeroIndex_eq : (zeroIndex : V) = 0 := rfl

private lemma coe_oneIndex_eq : (oneIndex : V) = 1 := by simp [oneIndex]; rfl

private lemma coe_addIndex_eq : (addIndex : V) = 0 := rfl

private lemma coe_mulIndex_eq : (mulIndex : V) = 1 := by simp [mulIndex]; rfl

@[reducible] instance gödelQuoteFuncLOR (k) : GödelQuote ((ℒₒᵣ).Func k) V := gödelQuoteFunc k

@[reducible] instance gödelQuoteRelLOR (k) : GödelQuote ((ℒₒᵣ).Rel k) V := gödelQuoteRel k

lemma quote_func_zero : (⌜(Language.ORing.Func.zero : (ℒₒᵣ).Func 0)⌝ : V) = zeroIndex := rfl

lemma quote_func_one : (⌜(Language.ORing.Func.one : (ℒₒᵣ).Func 0)⌝ : V) = oneIndex := rfl

lemma quote_func_add : (⌜(Language.ORing.Func.add : (ℒₒᵣ).Func 2)⌝ : V) = addIndex := rfl

lemma quote_func_mul : (⌜(Language.ORing.Func.mul : (ℒₒᵣ).Func 2)⌝ : V) = mulIndex := rfl

lemma isFunc_iff_LOR {k f : V} :
    (ℒₒᵣ).IsFunc k f ↔
    (k = 0 ∧ f = ⌜(Language.Zero.zero : (ℒₒᵣ).Func 0)⌝) ∨
    (k = 0 ∧ f = ⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝) ∨
    (k = 2 ∧ f = ⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝) ∨
    (k = 2 ∧ f = ⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝) := by
  rw [isFunc_def (L := ℒₒᵣ), func_def_LOR]
  suffices
    k = 0 ∧ f = 0 ∨ k = 0 ∧ f = 1 ∨ k = 2 ∧ f = 0 ∨ k = 2 ∧ f = 1 ↔ _ by simpa
  apply iff_of_eq
  congr
  · calc
      (1 : V) = (1 : ℕ) := by simp
      _       = ⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝ := by rfl
  · calc
      (1 : V) = (1 : ℕ) := by simp
      _       = ⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ := by rfl

lemma isRel_iff_LOR {k R : V} :
    (ℒₒᵣ).IsRel k R ↔
    (k = 2 ∧ R = ⌜(Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝) ∨
    (k = 2 ∧ R = ⌜(Language.LT.lt : (ℒₒᵣ).Rel 2)⌝) := by
  rw [isRel_def (L := ℒₒᵣ), rel_def_LOR]
  suffices
    k = 2 ∧ R = 0 ∨ k = 2 ∧ R = 1 ↔ _ by simpa
  apply iff_of_eq
  congr
  · calc (1 : V) = (1 : ℕ) := by simp

end Arithmetic

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Foundation.Vorspiel.Tactic.Disj (from Vendor/Foundation/Vorspiel/Tactic/Disj.lean) -/

-- disj handler removed: use sites rewritten to right/left chains (see fix42_all.py).
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term/Basic.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

section term

noncomputable def qqBvar (z : V) : V := (pair (0) (z)) + 1

noncomputable def qqFvar (x : V) : V := (pair (1) (x)) + 1

noncomputable def qqFunc (k f v : V) : V := (pair (2) ((pair (k) ((pair (f) (v)))))) + 1

def qqFuncN (k f v : ℕ) : ℕ := (Nat.pair 2 <| Nat.pair k <| Nat.pair f v) + 1

scoped prefix:max "^#" => qqBvar

scoped prefix:max "^&" => qqFvar

scoped prefix:max "^func " => qqFunc

lemma qqFuncN_eq_qqFunc (k f v : ℕ) : qqFuncN k f v = qqFunc k f v := by
  simp [qqFunc, qqFuncN, nat_pair_eq]

@[simp] lemma var_lt_qqBvar (z : V) : z < ^#z := lt_succ_iff_le.mpr <| le_pair_right 0 z

@[simp] lemma var_lt_qqFvar (x : V) : x < ^&x := lt_succ_iff_le.mpr <| le_pair_right 1 x

@[simp] lemma arity_lt_qqFunc (k f v : V) : k < ^func k f v :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right 2 k) <| pair_le_pair_right 2 <| le_pair_left k (pair (f) (v))

@[simp] lemma func_lt_qqFunc (k f v : V) : f < ^func k f v :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left f v) <|
    le_trans (le_pair_right k (pair (f) (v))) <| le_pair_right 2 (pair (k) ((pair (f) (v))))

@[simp] lemma terms_lt_qqFunc (k f v : V) : v < ^func k f v :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right f v) <|
    le_trans (le_pair_right k (pair (f) (v))) <| le_pair_right 2 (pair (k) ((pair (f) (v))))

lemma nth_lt_qqFunc_of_lt {i k f v : V} (hi : i < len v) : v.[i] < ^func k f v :=
  lt_trans (nth_lt_self hi) (terms_lt_qqFunc _ _ _)

@[simp] lemma qqBvar_inj {z z' : V} : ^#z = ^#z' ↔ z = z' := by simp [qqBvar]

@[simp] lemma qqFvar_inj {x x' : V} : ^&x = ^&x' ↔ x = x' := by simp [qqFvar]

@[simp] lemma qqFunc_inj {k f v k' f' w : V} :
    ^func k f v = ^func k' f' w ↔ k = k' ∧ f = f' ∧ v = w := by simp [qqFunc]

def _root_.FFL.FirstOrder.Arithmetic.qqBvarDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLT (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))

instance qqBvar_defined : 𝚺ᴬ₀-Function₁ (qqBvar : V → V) via qqBvarDef :=
  .mk fun _ ↦ by simp_all [qqBvarDef, qqBvar]

def _root_.FFL.FirstOrder.Arithmetic.qqFvarDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLT (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 1) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))

instance qqFvar_defined : 𝚺ᴬ₀-Function₁ (qqFvar : V → V) via qqFvarDef :=
  .mk fun v ↦ by simp_all [qqFvarDef, qqFvar]

private lemma qqFunc_graph {x k f v : V} :
    x = ^func k f v ↔
      ∃ fv < x, fv = (pair (f) (v)) ∧ ∃ kfv < x, kfv = (pair (k) (fv)) ∧ ∃ x' < x, x' = (pair (2) (kfv)) ∧ x = x' + 1 :=
  ⟨by rintro rfl
      exact ⟨(pair (f) (v)), lt_succ_iff_le.mpr <| le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
        (pair (k) ((pair (f) (v)))), lt_succ_iff_le.mpr <| by simp, rfl,
        (pair (2) ((pair (k) ((pair (f) (v)))))), by simp [qqFunc], rfl, rfl⟩,
   by rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩; rfl⟩

def _root_.FFL.FirstOrder.Arithmetic.qqFuncDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  (Semiformula.bexsLT (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.bexsLT (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 2) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))))))

instance qqFunc_defined : 𝚺ᴬ₀-Function₃ (qqFunc : V → V → V → V) via qqFuncDef :=
  .mk fun v ↦ by simp [qqFuncDef, qqFunc_graph]

namespace FormalizedTerm

variable (L)

def Phi (C : Set V) (t : V) : Prop :=
  (∃ z, t = ^#z) ∨ (∃ x, t = ^&x) ∨
  (∃ k f v : V, L.IsFunc k f ∧ k = len v ∧ (∀ i < k, v.[i] ∈ C) ∧ t = ^func k f v)

private lemma phi_iff (C : V) (t : V) :
    Phi L {x | x ∈ C} t ↔
    (∃ z < t, t = ^#z) ∨
    (∃ x < t, t = ^&x) ∨
    (∃ k < t, ∃ f < t, ∃ v < t,
      L.IsFunc k f ∧ k = len v ∧ (∀ i < k, v.[i] ∈ C) ∧ t = ^func k f v) where
  mp := by
    rintro (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hkf, hk, hv, rfl⟩);
    · left; exact ⟨z, lt_succ_iff_le.mpr <| by simp, rfl⟩;
    · right; left; exact ⟨x, lt_succ_iff_le.mpr <| by simp, rfl⟩;
    · right; right; exact ⟨k, by simp, f, by simp, v, by simp, hkf, hk, hv, rfl⟩;
  mpr := by
    unfold Phi;
    rintro (⟨z, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨k, _, f, _, v, _, hkf, hk, hv, rfl⟩);
    · left; exact ⟨z, rfl⟩;
    · right; left; exact ⟨x, rfl⟩;
    · right; right; exact ⟨k, f, v, hkf, hk, hv, rfl⟩;

def blueprint : Fixpoint.Blueprint 0 where
  core := .mkDelta
    (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 0) (qqBvarDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 0) (qqFvarDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (Semiformula.bexsLT (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (L.isFunc ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.ballLT (Semiterm.bvar 2) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 6)])))) (qqFuncDef ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))
    (by simp))
    (.mkPi (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 0) (qqBvarDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 0) (qqFvarDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (Semiformula.bexsLT (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (L.isFunc ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 0)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.ballLT (Semiterm.bvar 2) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 6)])))) (qqFuncDef ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))
    (by simp))

def construction : Fixpoint.Construction V (blueprint L) where
  Φ := fun _ ↦ Phi L
  defined := ⟨by intro v; simp [blueprint], by intro v; simp [blueprint, phi_iff]⟩
  monotone := by
    rintro C C' hC _ x (h | h | ⟨k, f, v, hkf, hk, h, rfl⟩);
    · left; exact h;
    · right; left; exact h;
    · right; right; exact ⟨k, f, v, hkf, hk, fun i hi ↦ hC (h i hi), rfl⟩;

instance : (construction L).StrongFinite V where
  strong_finite := by
    rintro C v x (h | h | ⟨k, f, v, hkf, hk, h, rfl⟩);
    · left; exact h;
    · right; left; exact h;
    · right; right;
      exact ⟨k, f, v, hkf, hk, fun i hi ↦ ⟨h i hi, lt_of_le_of_lt (nth_le _ _) (by simp)⟩, rfl⟩;

end FormalizedTerm

open FormalizedTerm

variable (L)

def IsUTerm : V → Prop := (construction L).Fixpoint ![]

/-- Note: `noncomputable` attribute to prohibit compilation of a large term.
This is necessary for Zoo and integration with Verso. -/
noncomputable def isUTerm : 𝚫ᴬ₁.Semisentence 1 := (blueprint L).fixpointDefΔ₁

variable {L}

namespace IsUTerm

variable {Γ : Polarity} {m : ℕ}

instance defined : 𝚫ᴬ₁-Predicate (IsUTerm L (V := V)) via (isUTerm L) :=
  (construction L).fixpoint_definedΔ₁

instance definable : 𝚫ᴬ₁-Predicate (IsUTerm L (V := V)) := defined.to_definable

instance definable' (Γ) : Γᴬ_[m + 1]-Predicate (IsUTerm L (V := V)) := definable.of_deltaOne

end IsUTerm

variable (L)

def IsUTermVec (n w : V) : Prop := n = len w ∧ ∀ i < n, IsUTerm L w.[i]

noncomputable def isUTermVec : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) ((isUTerm L).sigma ⇜ ((Semiterm.bvar 0) :> (![]))))))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))) (Semiformula.ballLT (Semiterm.bvar 0) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) ((isUTerm L).pi ⇜ ((Semiterm.bvar 0) :> (![]))))))))

variable {L}

namespace IsUTermVec

variable {v : V}

protected lemma lh {n w : V} (h : IsUTermVec L n w) : n = len w := h.1

lemma nth {n w : V} (h : IsUTermVec L n w) {i} : i < n → IsUTerm L w.[i] := h.2 i

@[simp] lemma empty : IsUTermVec (V := V) L 0 0 := ⟨by simp, by simp⟩

@[simp] lemma empty_iff : IsUTermVec L 0 v ↔ v = 0 := by
  constructor
  · intro h; exact len_zero_iff_eq_nil.mp h.lh.symm
  · rintro rfl; simp

lemma two_iff {v : V} :
    IsUTermVec L 2 v ↔ ∃ t₁ t₂, IsUTerm L t₁ ∧ IsUTerm L t₂ ∧ v = t₁ ∷ t₂ ∷ 0 := by
  constructor
  · intro h
    rcases eq_doubleton_of_len_eq_two.mp h.lh.symm with ⟨t₁, t₂, rfl⟩
    exact ⟨t₁, t₂, by simpa using h.nth (show 0 < 2 by simp),
      by simpa using h.nth (show 1 < 2 by simp), rfl⟩
  · rintro ⟨t₁, t₂, h₁, h₂, rfl⟩
    exact ⟨by simp [one_add_one_eq_two],
      by simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, h₁, h₂]⟩

@[simp] lemma adjoin {n w t : V} (h : IsUTermVec L n w) (ht : IsUTerm L t) :
    IsUTermVec L (n + 1) (t ∷ w) :=
  ⟨by simp [h.lh], fun i hi ↦ by
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simpa
    · simpa using h.nth (by simpa using hi)⟩

@[simp] lemma adjoin₁_iff {t : V} :
    IsUTermVec L 1 (t ∷ 0 : V) ↔ IsUTerm L t := by
  constructor
  · intro h; simpa using h.nth (i := 0) (by simp)
  · intro h; simpa using empty.adjoin h

@[simp] lemma mkSeq₂_iff {t₁ t₂ : V} :
    IsUTermVec L 2 (t₁ ∷ t₂ ∷ 0 : V) ↔ IsUTerm L t₁ ∧ IsUTerm L t₂ := by
  constructor
  · intro h
    exact ⟨by simpa using h.nth (i := 0) (by simp), by simpa using h.nth (i := 1) (by simp)⟩
  · rintro ⟨h₁, h₂⟩
    simpa [one_add_one_eq_two] using (adjoin₁_iff.mpr h₂).adjoin h₁

section

instance defined : 𝚫ᴬ₁-Relation (IsUTermVec (V := V) L) via (isUTermVec L) :=
  ⟨by intro v; simp [isUTermVec, Bounding.HierarchySymbol.Semiformula.val_sigma,
    IsUTerm.defined.proper.iff'],
   by intro v; simp [isUTermVec, Bounding.HierarchySymbol.Semiformula.val_sigma, IsUTermVec]⟩

instance definable : 𝚫ᴬ₁-Relation (IsUTermVec (V := V) L) := defined.to_definable

instance definable' (Γ) {m : ℕ} : Γᴬ_[m + 1]-Relation (IsUTermVec (V := V) L) :=
  definable.of_deltaOne

end

end IsUTermVec

namespace IsUTerm

lemma case_iff {t : V} :
    IsUTerm L t ↔
    (∃ z, t = ^#z) ∨
    (∃ x, t = ^&x) ∨
    (∃ k f v : V, L.IsFunc k f ∧ IsUTermVec L k v ∧ t = ^func k f v) := by
  simpa [construction, Phi, IsUTermVec, and_assoc] using! (construction L).case

alias ⟨case, mk⟩ := case_iff

@[simp] lemma bvar {z : V} : IsUTerm L ^#z :=
  mk (by left; exact ⟨z, rfl⟩)

@[simp] lemma fvar (x : V) : IsUTerm L ^&x :=
  mk (by right; left; exact ⟨x, rfl⟩)

@[simp] lemma func_iff {k f v : V} :
    IsUTerm L (^func k f v) ↔ L.IsFunc k f ∧ IsUTermVec L k v :=
  ⟨by intro h
      rcases h.case with (⟨_, h⟩ | ⟨x, h⟩ | ⟨k', f', w, hkf, ⟨hk, hv⟩, h⟩)
      · simp [qqFunc, qqBvar] at h
      · simp [qqFunc, qqFvar] at h
      · rcases (show k = k' ∧ f = f' ∧ v = w by simpa [qqFunc] using h) with ⟨rfl, rfl, rfl⟩
        exact ⟨hkf, hk, hv⟩,
   by rintro ⟨hkf, hk, hv⟩; apply mk; right; right; exact ⟨k, f, v, hkf, ⟨hk, hv⟩, rfl⟩⟩

lemma func {k f v : V} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    IsUTerm L (^func k f v) := func_iff.mpr ⟨hkf, hv⟩

lemma induction (Γ : Polarity) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (hbvar : ∀ z, P (^#z)) (hfvar : ∀ x, P (^&x))
    (hfunc : ∀ k f v, L.IsFunc k f → IsUTermVec L k v → (∀ i < k, P v.[i]) → P (^func k f v)) :
    ∀ t, IsUTerm L t → P t :=
  (construction L).induction (v := ![]) hP (by
    rintro C hC x (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hkf, hk, h, rfl⟩)
    · exact hbvar z
    · exact hfvar x
    · exact hfunc k f v hkf ⟨hk, fun i hi ↦ hC _ (h i hi) |>.1⟩ (fun i hi ↦ hC _ (h i hi) |>.2))

end IsUTerm

end term

namespace Language.TermRec

structure Blueprint (arity : ℕ) where
  bvar : 𝚺ᴬ₁.Semisentence (arity + 2)
  fvar : 𝚺ᴬ₁.Semisentence (arity + 2)
  func : 𝚺ᴬ₁.Semisentence (arity + 5)

namespace Blueprint

variable {arity : ℕ} (L) (β : Blueprint arity)

noncomputable def blueprint : Fixpoint.Blueprint arity := ⟨.mkDelta
  (.mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTerm L).sigma ⇜ ((Semiterm.bvar 1) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))) (β.bvar ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 5))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFvarDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))) (β.fvar ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 5))))))) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 2) (Semiformula.bexsLT (Semiterm.bvar 3) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (repeatVecDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![])))) (Semiformula.ballLT (Semiterm.bvar 4) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (memRelOpr.operator ![(Semiterm.bvar 11), (Semiterm.bvar 1), (Semiterm.bvar 0)]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFuncDef ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![])))))) (β.func ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 9)))))))))))))))))))))))
  (.mkPi (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTerm L).pi ⇜ ((Semiterm.bvar 1) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))) (β.bvar.graphDelta.pi ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 5))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFvarDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))) (β.fvar.graphDelta.pi ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 5))))))) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 2) (Semiformula.bexsLT (Semiterm.bvar 3) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (repeatVecDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (lenDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (Semiformula.ballLT (Semiterm.bvar 4) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (memRelOpr.operator ![(Semiterm.bvar 11), (Semiterm.bvar 1), (Semiterm.bvar 0)]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFuncDef ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![])))))) (β.func.graphDelta.pi ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 9)))))))))))))))))))))))⟩

noncomputable def graph : 𝚺ᴬ₁.Semisentence (arity + 2) := .mkSigma
  (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), (Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) ((β.blueprint L).fixpointDef ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 3))))))

noncomputable def result : 𝚺ᴬ₁.Semisentence (arity + 2) := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow ((isUTerm L).pi ⇜ ((Semiterm.bvar 1) :> (![]))) ((β.graph L) ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 2)))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde ((isUTerm L).sigma ⇜ ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

noncomputable def resultVec : 𝚺ᴬ₁.Semisentence (arity + 3) := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow ((isUTermVec L).pi ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))) (Semiformula.ballLT (Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) ((β.graph L).val ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 6)))))))))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde ((isUTermVec L).sigma ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

end Blueprint

variable (L V)

structure Construction {k : ℕ} (φ : Blueprint k) where
  bvar : (Fin k → V) → V → V
  fvar : (Fin k → V) → V → V
  func : (Fin k → V) → V → V → V → V → V
  bvar_defined : 𝚺ᴬ₁.DefinedFunction (fun v ↦ bvar (v ·.succ) (v 0)) φ.bvar
  fvar_defined : 𝚺ᴬ₁.DefinedFunction (fun v ↦ fvar (v ·.succ) (v 0)) φ.fvar
  func_defined :
    𝚺ᴬ₁.DefinedFunction (fun v ↦ func (v ·.succ.succ.succ.succ) (v 0) (v 1) (v 2) (v 3)) φ.func

variable {V}

namespace Construction

variable {arity : ℕ} {β : Blueprint arity} (c : Construction V β)
variable {α : Type*} {y : V}

def Phi (param : Fin arity → V) (C : Set V) (pr : V) : Prop :=
  IsUTerm L (π₁ pr) ∧
  ( (∃ z, pr = (pair (^#z) (c.bvar param z))) ∨
    (∃ x, pr = (pair (^&x) (c.fvar param x))) ∨
    (∃ k f v w,
      (k = len w ∧ ∀ i < k, (pair (v.[i]) (w.[i])) ∈ C) ∧ pr = (pair (^func k f v) (c.func param k f v w))) )

lemma seq_bound {k s m : V} (Ss : Seq s) (hk : k = lh s) (hs : ∀ i z, (pair (i) (z)) ∈ s → z < m) :
    s < Exp.exp ((k + m + 1)^2) := lt_exp_iff.mpr <| fun p hp ↦ by
  have : p < (pair (k) (m)) := by
    simpa [hk] using
      pair_lt_pair (Ss.lt_lh_of_mem (show (pair (π₁ p) (π₂ p)) ∈ s by simpa using hp))
        (hs (π₁ p) (π₂ p) (by simpa using hp))
  exact lt_of_lt_of_le this (by simp)

private lemma phi_iff (param : Fin arity → V) (C pr : V) :
    c.Phi L param {x | x ∈ C} pr ↔
    ∃ t ≤ pr, ∃ y ≤ pr, pr = (pair (t) (y)) ∧ IsUTerm L t ∧
    ( (∃ z < t, t = ^#z ∧ y = c.bvar param z) ∨
      (∃ x < t, t = ^&x ∧ y = c.fvar param x) ∨
      (∃ k < t, ∃ f < t, ∃ v < t, ∃ w ≤ repeatVec C k,
        (k = len w ∧ ∀ i < k, (pair (v.[i]) (w.[i])) ∈ C) ∧
        t = ^func k f v ∧ y = c.func param k f v w) ) := by
  constructor
  · rintro ⟨ht, H⟩
    refine ⟨π₁ pr, by simp, π₂ pr, by simp, by simp, ht, ?_⟩
    rcases H with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, w, ⟨hk, hw⟩, hk, rfl⟩)
    · left; exact ⟨z, by simp⟩;
    · right; left; exact ⟨x, by simp⟩;
    · right; right;
      refine ⟨k, by simp, f, by simp, v, by simp, w, ?_, ⟨hk, hw⟩, by simp⟩
      · rcases hk; apply len_repeatVec_of_nth_le (fun i hi ↦ le_of_lt <| lt_of_mem_rng <| hw i hi)
  · rintro ⟨t, _, y, _, rfl, ht, H⟩
    refine ⟨by simpa using ht, ?_⟩
    rcases H with
      (⟨z, _, rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩ | ⟨k, _, f, _, v, _, w, _, ⟨hk, hw⟩, rfl, rfl⟩)
    · left; exact ⟨z, rfl⟩;
    · right; left; exact ⟨x, rfl⟩;
    · right; right; exact ⟨k, f, v, w, ⟨hk, fun i hi ↦ hw i hi⟩, rfl⟩;

/-- TODO: move -/
@[simp] lemma cons_app_9 {n : ℕ} (a : α)
    (s : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) : (a :> s) 9 = s 8 := rfl

@[simp] lemma cons_app_10 {n : ℕ} (a : α)
    (s : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) : (a :> s) 10 = s 9 := rfl

@[simp] lemma cons_app_11 {n : ℕ} (a : α)
    (s : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    (a :> s) 11 = s 10 := rfl

def construction : Fixpoint.Construction V (β.blueprint L) where
  Φ := c.Phi L
  defined := .mk <| by
    constructor
    · intro v
      simp [Blueprint.blueprint,
        c.bvar_defined.iff,
        c.bvar_defined.graph_delta.iff_delta_pi,
        c.fvar_defined.iff,
        c.fvar_defined.graph_delta.iff_delta_pi,
        c.func_defined.iff,
        c.func_defined.graph_delta.iff_delta_pi]
    · intro v
      symm
      simpa [Blueprint.blueprint, c.bvar_defined.iff, c.fvar_defined.iff, c.func_defined.iff]
        using c.phi_iff L _ _ _
  monotone := by
    unfold Phi
    rintro C C' hC v pr ⟨ht, H⟩
    refine ⟨ht, ?_⟩
    rcases H with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, w, ⟨hk, hw⟩, rfl⟩)
    · left; exact ⟨z, rfl⟩;
    · right; left; exact ⟨x, rfl⟩;
    · right; right; exact ⟨k, f, v, w, ⟨hk, fun i hi ↦ hC (hw i hi)⟩, rfl⟩;

instance : (c.construction L).Finite where
  finite {C param pr h} := by
    rcases h with ⟨hp, (h | h | ⟨k, f, v, w, ⟨hk, hw⟩, rfl⟩)⟩
    · exact ⟨0, hp, by left; exact h⟩;
    · exact ⟨0, hp, by right; left; exact h⟩;
    · exact ⟨(pair (v) (w)) + 1, hp, by right; right; exact ⟨k, f, v, w,
        ⟨hk, fun i hi ↦ ⟨hw i hi, lt_succ_iff_le.mpr <| pair_le_pair (by simp) (by simp)⟩⟩, rfl⟩⟩;

def Graph (param : Fin arity → V) (x y : V) : Prop := (c.construction L).Fixpoint param (pair (x) (y))

variable {param : Fin arity → V} {n : V}

variable {L c}

lemma Graph.case_iff {t y : V} :
    c.Graph L param t y ↔
    IsUTerm L t ∧
    ( (∃ z, t = ^#z ∧ y = c.bvar param z) ∨
      (∃ x, t = ^&x ∧ y = c.fvar param x) ∨
      (∃ k f v w, (k = len w ∧ ∀ i < k, c.Graph L param v.[i] w.[i]) ∧
      t = ^func k f v ∧ y = c.func param k f v w) ) :=
  Iff.trans (c.construction L).case (by apply and_congr (by simp); simp; rfl)

variable (c)

lemma graph_defined : 𝚺ᴬ₁.Defined (fun v ↦ c.Graph L (v ·.succ.succ) (v 0) (v 1)) (β.graph L) :=
  .mk fun v ↦ by
  simp [Blueprint.graph, (c.construction L).fixpoint_defined.iff, Graph]

@[simp] lemma eval_graphDef (v : Fin (arity + 2) → V) :
    (β.graph L).val.Evalb v ↔ c.Graph L (v ·.succ.succ) (v 0) (v 1) := (graph_defined c).iff

instance graph_definable : 𝚺ᴬ₁.Definable fun v ↦ c.Graph L (v ·.succ.succ) (v 0) (v 1) :=
  (graph_defined c).to_definable

instance graph_definable₂ (param) : 𝚺ᴬ_[0 + 1]-Relation (c.Graph L param) := by
  simpa using Bounding.HierarchySymbol.Definable.retractiont (n := 2) (graph_definable
    c) (#0 :> #1 :> fun i ↦ &(param i))

lemma graph_dom_isUTerm {t y} :
    c.Graph L param t y → IsUTerm L t := fun h ↦ Graph.case_iff.mp h |>.1

lemma graph_bvar_iff {z} :
    c.Graph L param ^#z y ↔ y = c.bvar param z := by
  constructor
  · intro H
    rcases Graph.case_iff.mp H with ⟨_, (⟨_, h, rfl⟩ | ⟨_, h, _⟩ | ⟨_, _, _, _, _, h, _⟩)⟩
    · rcases (by simpa using h); rfl
    · simp [qqBvar, qqFvar] at h
    · simp [qqBvar, qqFunc] at h
  · rintro rfl; exact Graph.case_iff.mpr ⟨by simp, by left; exact ⟨z, by simp⟩⟩

lemma graph_fvar_iff (x) :
    c.Graph L param ^&x y ↔ y = c.fvar param x := by
  constructor
  · intro H
    rcases Graph.case_iff.mp H with ⟨_, (⟨_, h, _⟩ | ⟨_, h, rfl⟩ | ⟨_, _, _, _, _, h, _⟩)⟩
    · simp [qqFvar, qqBvar] at h
    · rcases (by simpa using h); rfl
    · simp [qqFvar, qqFunc] at h
  · rintro rfl; exact Graph.case_iff.mpr ⟨by simp, by right; left; exact ⟨x, by simp⟩⟩

lemma graph_func {k f v w} (hkr : L.IsFunc k f) (hv : IsUTermVec L k v)
    (hkw : k = len w) (hw : ∀ i < k, c.Graph L param v.[i] w.[i]) :
    c.Graph L param (^func k f v) (c.func param k f v w) := by
  exact Graph.case_iff.mpr
    ⟨by simp [hkr, hv], by right; right; exact ⟨k, f, v, w, ⟨hkw, hw⟩, by simp⟩⟩

lemma graph_func_inv {k f v y} :
    c.Graph L param (^func k f v) y → ∃ w,
      (k = len w ∧ ∀ i < k, c.Graph L param v.[i] w.[i]) ∧
      y = c.func param k f v w := by
  intro H
  rcases Graph.case_iff.mp H with ⟨_, (⟨_, h, _⟩ | ⟨_, h, rfl⟩ | ⟨k', f', v', w, hw, h, rfl⟩)⟩
  · simp [qqFunc, qqBvar] at h
  · simp [qqFunc, qqFvar] at h
  · rcases show k = k' ∧ f = f' ∧ v = v' by simpa [qqFunc, qqFunc] using h with ⟨rfl, rfl, rfl⟩
    exact ⟨w, hw, by rfl⟩

variable {c} (param n)

lemma graph_exists {t : V} : IsUTerm L t → ∃ y, c.Graph L param t y := by
  apply IsUTerm.induction 𝚺 (P := fun t ↦ ∃ y, c.Graph L param t y) (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
  case hbvar =>
    intro z; exact ⟨c.bvar param z, by simp [c.graph_bvar_iff]⟩
  case hfvar =>
    intro x; exact ⟨c.fvar param x, by simp [c.graph_fvar_iff]⟩
  case hfunc =>
    intro k f v hkf hv ih
    have : ∃ w, len w = k ∧ ∀ i < k, c.Graph L param v.[i] w.[i] :=
      sigmaOne_skolem_vec (by aesop (config := { terminal := true }) (rule_sets := [Definability])) ih
    rcases this with ⟨w, hwk, hvw⟩
    exact ⟨c.func param k f v w, c.graph_func hkf hv (Eq.symm hwk) hvw⟩

lemma graph_unique {t y₁ y₂ : V} : c.Graph L param t y₁ → c.Graph L param t y₂ → y₁ = y₂ := by
  revert y₁ y₂
  suffices IsUTerm L t → ∀ y₁ y₂, c.Graph L param t y₁ → c.Graph L param t y₂ → y₁ = y₂
  by intro u₁ u₂ h₁ h₂; exact this (c.graph_dom_isUTerm h₁) u₁ u₂ h₁ h₂
  intro ht
  apply IsUTerm.induction 𝚷 ?_ ?_ ?_ ?_ t ht
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z; simp [c.graph_bvar_iff]
  · intro x; simp [c.graph_fvar_iff]
  · intro k f v _ _ ih y₁ y₂ h₁ h₂
    rcases c.graph_func_inv h₁ with ⟨w₁, ⟨hk₁, hv₁⟩, rfl⟩
    rcases c.graph_func_inv h₂ with ⟨w₂, ⟨hk₂, hv₂⟩, rfl⟩
    have : w₁ = w₂ :=
      nth_ext (by simp [←hk₁, ←hk₂]) (fun i hi ↦
        ih i (by simpa [hk₁] using hi) _ _
          (hv₁ i (by simpa [hk₁] using hi)) (hv₂ i (by simpa [hk₁] using hi)))
    rw [this]

variable (L c)

lemma graph_existsUnique {t : V} (ht : IsUTerm L t) : ∃! y, c.Graph L param t y := by
  rcases graph_exists param ht with ⟨y, hy⟩
  exact ExistsUnique.intro y hy (fun y' h' ↦ graph_unique param h' hy)

lemma graph_existsUnique_total (t : V) : ∃! y,
    (IsUTerm L t → c.Graph L param t y) ∧ (¬IsUTerm L t → y = 0) := by
  by_cases ht : IsUTerm L t <;> simp [ht, c.graph_existsUnique L param]

noncomputable def result (t : V) : V := Classical.choose! (c.graph_existsUnique_total L param t)

theorem result_prop {t : V} (ht : IsUTerm L t) : c.Graph L param t (c.result L param t) :=
  Classical.choose!_spec (c.graph_existsUnique_total L param t) |>.1 ht

theorem result_prop_not {t : V} (ht : ¬IsUTerm L t) : c.result L param t = 0 :=
  Classical.choose!_spec (c.graph_existsUnique_total L param t) |>.2 ht

variable {L c param}

lemma result_eq_of_graph {t y} (ht : IsUTerm L t) (h : c.Graph L param t y) :
    c.result L param t = y :=
  Eq.symm <| Classical.choose_uniq (c.graph_existsUnique_total L param t) (by simp [h, ht])

@[simp] lemma result_bvar (z) : c.result L param (^#z) = c.bvar param z :=
  c.result_eq_of_graph (by simp) (by simp [c.graph_bvar_iff])

@[simp] lemma result_fvar (x) : c.result L param (^&x) = c.fvar param x :=
  c.result_eq_of_graph (by simp) (by simp [c.graph_fvar_iff])

lemma result_func {k f v w} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v)
    (hkw : k = len w) (hw : ∀ i < k, c.result L param v.[i] = w.[i]) :
    c.result L param (^func k f v) = c.func param k f v w :=
  c.result_eq_of_graph (by simp [hkf, hv]) (c.graph_func hkf hv hkw (fun i hi ↦ by
    simpa [hw i hi] using c.result_prop L param (hv.nth hi)))

section vec

lemma graph_existsUnique_vec {k w : V} (hw : IsUTermVec L k w) :
    ∃! w' : V, k = len w' ∧ ∀ i < k, c.Graph L param w.[i] w'.[i] := by
  have : ∀ i < k, ∃ y, c.Graph L param w.[i] y := by
    intro i hi; exact ⟨c.result L param w.[i], c.result_prop L param (hw.nth hi)⟩
  rcases sigmaOne_skolem_vec (by aesop (config := { terminal := true }) (rule_sets := [Definability])) this
    with ⟨w', hw'k, hw'⟩
  refine ExistsUnique.intro w' ⟨hw'k.symm, hw'⟩ ?_
  intro w'' ⟨hkw'', hw''⟩
  refine nth_ext (by simp [hw'k, ←hkw'']) (by
    intro i hi;
    exact c.graph_unique param (hw'' i (by simpa [hkw''] using hi))
      (hw' i (by simpa [hkw''] using hi)))

variable (L c param)

lemma graph_existsUnique_vec_total (k w : V) : ∃! w',
    (IsUTermVec L k w → k = len w' ∧ ∀ i < k, c.Graph L param w.[i] w'.[i]) ∧
    (¬IsUTermVec L k w → w' = 0) := by
  by_cases h : IsUTermVec L k w <;> simp [h, c.graph_existsUnique_vec]

noncomputable def resultVec (k w : V) : V :=
  Classical.choose! (c.graph_existsUnique_vec_total L param k w)

@[simp] lemma resultVec_lh {k w : V} (hw : IsUTermVec L k w) : len (c.resultVec L param k w) = k :=
  Eq.symm <| Classical.choose!_spec (c.graph_existsUnique_vec_total L param k w) |>.1 hw |>.1

lemma graph_of_mem_resultVec {k w : V} (hw : IsUTermVec L k w) {i : V} (hi : i < k) :
    c.Graph L param w.[i] (c.resultVec L param k w).[i] :=
  Classical.choose!_spec (c.graph_existsUnique_vec_total L param k w) |>.1 hw |>.2 i hi

lemma nth_resultVec {k w i : V} (hw : IsUTermVec L k w) (hi : i < k) :
    (c.resultVec L param k w).[i] = c.result L param w.[i] :=
  c.result_eq_of_graph (hw.nth hi) (c.graph_of_mem_resultVec L param hw hi) |>.symm

@[simp] theorem resultVec_of_not {k w : V} (hw : ¬IsUTermVec L k w) : c.resultVec L param k w = 0 :=
  Classical.choose!_spec (c.graph_existsUnique_vec_total L param k w) |>.2 hw

@[simp] lemma resultVec_nil :
    c.resultVec L param 0 0 = 0 := len_zero_iff_eq_nil.mp (by simp)

lemma resultVec_cons {k w t : V} (hw : IsUTermVec L k w) (ht : IsUTerm L t) :
    c.resultVec L param (k + 1) (t ∷ w) = c.result L param t ∷ c.resultVec L param k w :=
  nth_ext (by simp [hw, hw.adjoin ht]) (by
    intro i hi
    have hi : i < k + 1 := by simpa [hw.adjoin ht, resultVec_lh] using hi
    rw [c.nth_resultVec L param (hw.adjoin ht) hi]
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simp [c.nth_resultVec L param hw (by simpa using hi)])

end vec

variable (c)

@[simp] lemma result_func' {k f v} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    c.result L param (^func k f v) = c.func param k f v (c.resultVec L param k v) :=
  c.result_func hkf hv (by simp [hv]) (fun i hi ↦ c.nth_resultVec L param hv hi |>.symm)

section

lemma result_defined : 𝚺ᴬ₁.DefinedFunction (fun v ↦ c.result L (v ·.succ) (v 0))
  (β.result L) := .mk fun v ↦ by
  simp [Blueprint.result, Bounding.HierarchySymbol.Semiformula.val_sigma,
    IsUTerm.defined.proper.iff',
    c.eval_graphDef, result, Classical.choose!_eq_iff_right]

@[simp] lemma result_graphDef (v : Fin (arity + 2) → V) :
    (β.result L).val.Evalb v ↔ v 0 = c.result L (v ·.succ.succ) (v 1) := (result_defined c).iff

private lemma resultVec_graph {w' k w} :
    w' = c.resultVec L param k w ↔
    ( (IsUTermVec L k w → k = len w' ∧ ∀ i < k, c.Graph L param w.[i] w'.[i]) ∧
      (¬IsUTermVec L k w → w' = 0) ) :=
  Classical.choose!_eq_iff_right (c.graph_existsUnique_vec_total L param k w)

lemma resultVec_defined :
    𝚺ᴬ₁.DefinedFunction (fun v ↦ c.resultVec L (v ·.succ.succ) (v 0) (v 1)) (β.resultVec L) :=
  .mk fun v ↦ by
  symm
  simpa [Blueprint.resultVec, Bounding.HierarchySymbol.Semiformula.val_sigma,
    IsUTermVec.defined.proper.iff',
    c.eval_graphDef] using c.resultVec_graph

lemma eval_resultVec (v : Fin (arity + 3) → V) :
    (β.resultVec L).val.Evalb v ↔ v 0 = c.resultVec L (v ·.succ.succ.succ) (v 1) (v 2) :=
  c.resultVec_defined.iff

end

end Construction

end Language.TermRec

namespace IsUTerm.BV

def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])
  fvar := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
  func := .mkSigma (listMaxDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![]))))

/- Keep the substitution proof generic so kernel checking does not normalize
    the large closed listMax formula. No formula or semantic statement changes. -/
omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem liftLastArgument (φ : 𝚺ᴬ₁.Semisentence 2) (f : V → V)
    (h : 𝚺ᴬ₁-Function₁ f via φ) :
    𝚺ᴬ₁.DefinedFunction (fun (v : Fin 4 → V) => f (v 3))
      (.mkSigma (φ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![]))))) := .mk fun v => by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs]
  exact h.iff

variable (L)

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z)        := z + 1
  fvar (_ _)        := 0
  func (_ _ _ _ v') := listMax v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := liftLastArgument listMaxDef listMax listMax_defined

end IsUTerm.BV

section bv

open IsUTerm.BV

variable (L)

noncomputable def termBV (t : V) : V := construction.result L ![] t

noncomputable def termBVVec (k v : V) : V := construction.resultVec L ![] k v

noncomputable def termBVGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.result L

noncomputable def termBVVecGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultVec L

variable {L}
variable {Γ : Polarity} {k : V}

@[simp] lemma termBV_bvar (z : V) :
    termBV L ^#z = z + 1 := by simp [termBV, construction]

@[simp] lemma termBV_fvar (x : V) :
    termBV L ^&x = 0 := by simp [termBV, construction]

@[simp] lemma termBV_func {k f v : V} (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termBV L (^func k f v) = listMax (termBVVec L k v) := by
  simp [termBV, construction, hkf, hv]; rfl

@[simp] lemma len_termBVVec {v : V} (hv : IsUTermVec L k v) :
    len (termBVVec L k v) = k := construction.resultVec_lh L _ hv

@[simp] lemma nth_termBVVec {v : V} (hv : IsUTermVec L k v) {i} (hi : i < k) :
    (termBVVec L k v).[i] = termBV L v.[i] := construction.nth_resultVec L _ hv hi

@[simp] lemma termBVVec_nil : termBVVec L 0 0 = 0 := construction.resultVec_nil L _

lemma termBVVec_cons {k t ts : V} (ht : IsUTerm L t) (hts : IsUTermVec L k ts) :
    termBVVec L (k + 1) (t ∷ ts) = termBV L t ∷ termBVVec L k ts :=
  construction.resultVec_cons L ![] hts ht

section

instance termBV.defined : 𝚺ᴬ₁-Function₁ (termBV (V := V) L) via (termBVGraph L) :=
  construction.result_defined

instance termBV.definable : 𝚺ᴬ₁-Function₁ (termBV (V := V) L) := termBV.defined.to_definable

instance termBV.definable' {k : ℕ} : Γᴬ_[k + 1]-Function₁ (termBV (V := V) L) :=
  termBV.definable.of_sigmaOne

instance termBVVec.defined : 𝚺ᴬ₁-Function₂ (termBVVec (V := V) L) via (termBVVecGraph L) :=
  construction.resultVec_defined

instance termBVVec.definable : 𝚺ᴬ₁-Function₂ (termBVVec (V := V) L) :=
  termBVVec.defined.to_definable

instance termBVVec.definable' {i : ℕ} : Γᴬ_[i + 1]-Function₂ (termBVVec (V := V) L) :=
  termBVVec.definable.of_sigmaOne

end

end bv

section isSemiterm

variable (L)
variable {n k w t : V}

class IsSemiterm (n t : V) : Prop where
  isUTerm : IsUTerm L t
  bv : termBV L t ≤ n

class IsSemitermVec (k n v : V) : Prop where
  isUTermVec : IsUTermVec L k v
  bv : ∀  {i}, i < k → termBV L v.[i] ≤ n

noncomputable def isSemiterm : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTerm L).sigma ⇜ ((Semiterm.bvar 1) :> (![]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termBVGraph L) ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTerm L).pi ⇜ ((Semiterm.bvar 1) :> (![]))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((termBVGraph L) ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))))

noncomputable def isSemitermVec : 𝚫ᴬ₁.Semisentence 3 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTermVec L).sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termBVGraph L) ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 4)]))))))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isUTermVec L).pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.ballLT (Semiterm.bvar 0) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (nthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((termBVGraph L) ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 4)]))))))))

abbrev IsTerm (t : V) : Prop := IsSemiterm L 0 t

abbrev IsTermVec (k v : V) : Prop := IsSemitermVec L k 0 v

variable {L}

lemma IsSemiterm.def {n} {t : V} : IsSemiterm L n t ↔ IsUTerm L t ∧ termBV L t ≤ n :=
  ⟨by rintro ⟨h, bv⟩; exact ⟨h, bv⟩, by rintro ⟨h, bv⟩; exact ⟨h, bv⟩⟩

lemma IsSemitermVec.def {v : V} :
    IsSemitermVec L k n v ↔ IsUTermVec L k v ∧ ∀ i < k, termBV (V := V) L v.[i] ≤ n :=
  ⟨by rintro ⟨h, bv⟩; exact ⟨h, fun _ ↦ bv⟩, by rintro ⟨h, bv⟩; exact ⟨h, bv _⟩⟩

@[simp] lemma IsSemitermVec.isUTerm {k n v : V} (h : IsSemitermVec L k n v) :
    IsUTermVec L k v := h.1

lemma IsSemitermVec.lh {k n v : V} (h : IsSemitermVec L k n v) : len v = k := h.isUTerm.lh.symm

lemma IsSemitermVec.nth {k n v : V} (h : IsSemitermVec L k n v) {i} (hi : i < k) :
    IsSemiterm L n v.[i] := ⟨h.isUTerm.nth hi, h.bv hi⟩

lemma IsUTerm.isSemiterm {t : V} (h : IsUTerm L t) : IsSemiterm L (termBV L t) t := ⟨h, by simp⟩

lemma IsUTermVec.isSemitermVec {k v : V} (h : IsUTermVec L k v) :
    IsSemitermVec L k (listMax (termBVVec L k v)) v :=
  ⟨h, fun {i} hi ↦
    le_trans (by rw [nth_termBVVec h hi]) (nth_le_listMax (i := i) (by simp [h, hi]))⟩

lemma IsSemitermVec.iff {k n v : V} :
    IsSemitermVec L k n v ↔ (len v = k ∧ ∀ i < k, IsSemiterm L n v.[i]) := by
  constructor
  · intro h; exact ⟨h.lh, fun i hi ↦ h.nth hi⟩
  · intro ⟨hk, h⟩; exact ⟨⟨hk.symm, fun i hi ↦ h i hi |>.isUTerm⟩, fun hi ↦ h _ hi |>.bv⟩

@[simp] lemma IsSemiterm.bvar {n z : V} :
    IsSemiterm L n ^#z ↔ z < n := by simp [IsSemiterm.def, succ_le_iff_lt]

@[simp] lemma IsSemiterm.fvar (n x : V) :
    IsSemiterm L n ^&x := by simp [IsSemiterm.def]

@[simp] lemma IsSemiterm.func {n k f v : V} :
    IsSemiterm L n (^func k f v) ↔ L.IsFunc k f ∧ IsSemitermVec L k n v := by
  simp only [IsSemiterm.def, IsUTerm.func_iff]
  constructor
  · rintro ⟨⟨hf, hbv⟩, hv⟩
    exact ⟨hf, hbv, by
      intro i hi
      have : listMax (termBVVec L k v) ≤ n := by simpa [termBV_func, hf, hbv] using hv
      simpa [hbv, hi] using listMaxss_le_iff.mp this i (by simp [hbv, hi])⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, h.isUTerm⟩, by
      simp only [hf, h.isUTerm, termBV_func]
      apply listMaxss_le_iff.mpr
      intro i hi
      have hi : i < k := by simpa [hf, h.isUTerm] using hi
      simpa [hf, h.isUTerm, hi] using (h.nth hi).bv⟩

@[simp] lemma IsSemitermVec.empty (n : V) : IsSemitermVec L 0 n 0 := ⟨by simp, by simp⟩

@[simp] lemma IsSemitermVec.empty_iff {v : V} : IsSemitermVec L 0 n v ↔ v = 0 := by
  constructor
  · intro h; exact len_zero_iff_eq_nil.mp h.lh
  · rintro rfl; simp

@[simp] lemma IsSemitermVec.cons_iff :
    IsSemitermVec L (k + 1) n (t ∷ w) ↔ IsSemiterm L n t ∧ IsSemitermVec L k n w := by
  constructor
  · intro h
    exact ⟨by simpa using h.nth (i := 0) (by simp),
      IsSemitermVec.iff.mpr
        ⟨by simpa using h.lh, fun i hi ↦ by simpa using h.nth (show i + 1 < k + 1 by simp [hi])⟩⟩
  · rintro ⟨ht, hw⟩
    exact ⟨hw.isUTerm.adjoin ht.isUTerm, by
    intro i hi
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp [ht.bv]
    · simpa using hw.nth (by simpa using hi) |>.bv⟩

lemma SemitermVec.adjoin {n m w t : V} (h : IsSemitermVec L n m w) (ht : IsSemiterm L m t) :
    IsSemitermVec L (n + 1) m (t ∷ w) :=
  IsSemitermVec.cons_iff.mpr ⟨ht, h⟩

@[simp] lemma IsSemitermVec.singleton {n t : V} :
    IsSemitermVec L 1 n (t ∷ 0) ↔ IsSemiterm L n t := by
  rw [show (1 : V) = 0 + 1 by simp, IsSemitermVec.cons_iff]; simp

@[simp] lemma IsSemitermVec.doubleton {n t₁ t₂ : V} :
    IsSemitermVec L 2 n (t₁ ∷ t₂ ∷ 0) ↔ IsSemiterm L n t₁ ∧ IsSemiterm L n t₂ := by
  rw [show (2 : V) = 1 + 1 by simp [one_add_one_eq_two], IsSemitermVec.cons_iff]; simp

section

instance IsSemiterm.defined : 𝚫ᴬ₁-Relation (IsSemiterm (V := V) L) via (isSemiterm L) := .mk <| by
  refine ⟨?_, ?_⟩
  · intro v
    simp [isSemiterm, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v
    simp [isSemiterm, IsSemiterm.def, Bounding.HierarchySymbol.Semiformula.val_sigma]

instance IsSemiterm.definable : 𝚫ᴬ₁-Relation (IsSemiterm (V := V) L) :=
  IsSemiterm.defined.to_definable

instance IsSemiterm.definable' (Γ : Polarity) (m : ℕ) :
    Γᴬ_[m + 1]-Relation (IsSemiterm (V := V) L) := IsSemiterm.definable.of_deltaOne

instance IsSemitermVec.defined : 𝚫ᴬ₁-Relation₃ (IsSemitermVec (V := V) L) via (isSemitermVec L) :=
  .mk <| by
  refine ⟨?_, ?_⟩
  · intro v
    simp [isSemitermVec, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v
    simp [isSemitermVec, IsSemitermVec.def, Bounding.HierarchySymbol.Semiformula.val_sigma]

instance IsSemitermVec.definable : 𝚫ᴬ₁-Relation₃ (IsSemitermVec (V := V) L) :=
  IsSemitermVec.defined.to_definable

instance IsSemitermVec.definable' (Γ : Polarity) (m : ℕ) :
    Γᴬ_[m + 1]-Relation₃ (IsSemitermVec (V := V) L) := IsSemitermVec.definable.of_deltaOne

end

lemma IsSemiterm.case_iff {n t : V} :
    IsSemiterm L n t ↔
    (∃ z < n, t = ^#z) ∨
    (∃ x, t = ^&x) ∨
    (∃ k f v : V, L.IsFunc k f ∧ IsSemitermVec L k n v ∧ t = ^func k f v) := by
  constructor
  · intro h
    rcases h.isUTerm.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, _, rfl⟩)
    · left; exact ⟨z, by simpa [succ_le_iff_lt] using h.bv, rfl⟩;
    · right; left; exact ⟨x, rfl⟩;
    · right; right; exact ⟨k, f, v, hf, by simp_all, rfl⟩;
  · rintro (⟨z, hz, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩)
    · simp [hz]
    · simp
    · simp [hf, hv]

alias ⟨IsSemiterm.case, IsSemiterm.mk'⟩ := IsSemiterm.case_iff

lemma IsSemiterm.induction (Γ : Polarity) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (hbvar : ∀ z < n, P (^#z)) (hfvar : ∀ x, P (^&x))
    (hfunc : ∀ k f v, L.IsFunc k f → IsSemitermVec L k n v → (∀ i < k, P v.[i]) → P (^func k f v)) :
    ∀ t, IsSemiterm L n t → P t := by
  intro t ht
  suffices IsSemiterm L n t → P t by exact this ht
  apply IsUTerm.induction Γ ?_ ?_ ?_ ?_ t ht.isUTerm
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z; simp only [bvar]; exact hbvar z
  · intro x _; exact hfvar x
  · intro k f v hf _ ih h
    have hv : IsSemitermVec L k n v := by simp_all
    exact hfunc k f v hf hv (fun i hi ↦ ih i hi (hv.nth hi))

@[simp] lemma IsSemitermVec.nil (k : V) : IsSemitermVec L 0 k 0 := ⟨by simp, by simp⟩

@[simp] lemma IsSemitermVec.adjoin {k n w t : V} (h : IsSemitermVec L n k w)
    (ht : IsSemiterm L k t) : IsSemitermVec L (n + 1) k (t ∷ w) :=
  ⟨h.isUTerm.adjoin ht.isUTerm, by
    intro i hi
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp [ht.bv]
    · simp [h.bv (by simpa using hi)]⟩

lemma IsSemiterm.sigma1_induction {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hbvar : ∀ z < n, P (^#z)) (hfvar : ∀ x, P (^&x))
    (hfunc : ∀ k f v, L.IsFunc k f → IsSemitermVec L k n v → (∀ i < k, P v.[i]) → P (^func k f v)) :
    ∀ t, IsSemiterm L n t → P t := IsSemiterm.induction 𝚺 hP hbvar hfvar hfunc

end isSemiterm

end FFL.FirstOrder.Arithmetic.Bootstrapping
end


