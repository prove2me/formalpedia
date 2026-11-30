-- Prove2me | solution 1 for Lax689794Proofs.Fun.E3B.attachPlans_runs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:04:08.140052+00:00
-- url     : https://prove2.me/submissions/7dc145e6-c963-49de-af61-b89b2017f8bf

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

@[simp] theorem toVal_true : toVal true = Val.nat 1 := by rfl

@[simp] theorem toVal_false : toVal false = Val.nat 0 := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

@[simp] theorem toVal_some (a : α) : toVal (some a) = Val.cons (Val.nat 1) (toVal a) := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

@[simp] theorem toVal_empty_finset : toVal (∅ : Finset ℕ) = Val.nat 0 := by
  rw [toVal_finset]; simp

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

end sizes

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

theorem mono {c' : ℕ} (h : Runs Δ B f xs y c) (hc : c ≤ c') : Runs Δ B f xs y c' := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hb, d, Nat.le_trans hd hc, e⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46

-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_take : Δ fTake = some takeTm := rfl

theorem Δ_drop : Δ fDrop = some dropTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_filter : Δ fFilter = some filterTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

theorem Δ_rangeAux : Δ fRangeAux = some rangeAuxTm := rfl

theorem Δ_range : Δ fRange = some rangeTm := rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
    · simp; omega

theorem take_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fTake [toVal n, toVal xs] (toVal (xs.take n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.lit; omega; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs7103_18 ?hrun7103_18);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
         (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · simp; omega

theorem drop_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fDrop [toVal n, toVal xs] (toVal (xs.drop n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.var; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs7608_15 ?hrun7608_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.sub); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLe.lit); (on_goal 8 => apply EvLL.cons);
         (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem filter_runs (fid : ℕ) (ctx : Val) (p : α → Bool) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (p a)) (cf a)) :
    Runs Δ' B fFilter [.nat fid, ctx, toVal l] (toVal (l.filter p)) (24 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp
    · simp only [hp] at h1
      simp only [List.filter_cons, hp, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft8950_7 ?hargs8950_7 ?hrun8950_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.cons; apply EvLe.fst;
         apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs8950_23 ?hrun8950_23);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp; omega
    · simp only [hp] at h1
      simp only [List.filter_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft9069_7 ?hargs9069_7 ?hrun9069_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply Runs.evle ?hargs9069_20 ?hrun9069_20; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp; omega

theorem flatMap_runs (fid : ℕ) (ctx : Val) (g : α → List β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fFlatMap [.nat fid, ctx, toVal l] (toVal (l.flatMap g))
      ((l.map (fun a => cf a + 10 * (g a).length + 20)).sum + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := append_runs hΔ B (g a) (l.flatMap g)
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10712_6 ?hrun10712_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle_v ?hft10712_8 ?hargs10712_8 ?hrun10712_8);
       (on_goal 8 => apply EvLe.var); (on_goal 7 => rfl); (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs10712_21 ?hrun10712_21);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp; omega

theorem rangeAux_runs (k : ℕ) : ∀ (i : ℕ), i + k + 2 < B →
    Runs Δ' B fRangeAux [toVal i, toVal (i + k)] (toVal (List.range' i k)) (24 * k + 10) := by
  induction k with
  | zero =>
    intro i hB
    refine Runs.mk (hΔ _ _ Δ_rangeAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.lit; omega; rfl)
    · simp
  | succ k ih =>
    intro i hB
    have ih := ih (i + 1) (by omega)
    rw [show i + 1 + k = i + (k + 1) by omega] at ih
    refine Runs.mk (hΔ _ _ Δ_rangeAux) ?_
    rw [List.range'_succ]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply Runs.evle ?hargs12124_10 ?hrun12124_10);
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.add);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => assumption); rfl)
    · simp; omega

theorem range_runs (n : ℕ) (hB : n + 2 < B) :
    Runs Δ' B fRange [toVal n] (toVal (List.range n)) (24 * n + 16) := by
  have h := rangeAux_runs hΔ B n 0 (by omega)
  simp only [Nat.zero_add] at h
  rw [List.range_eq_range']
  refine Runs.mk (hΔ _ _ Δ_range) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs12436_0 ?hrun12436_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

-- Lax689794Proofs.Fun.Lib2
section SourceModule48

/-!
# F1, layer 2: `foldr`, `reverse`, `dedup`, insertion sort (= `List.mergeSort` on total preorders)

Ids `32 …`.  Extends `Lib1.Δ` through `layerΔ`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib2

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 32 => some foldrTm | 33 => some revAuxTm | 34 => some reverseTm | 35 => some dedupTm
  | 36 => some insTm | 37 => some isortTm | _ => none

/-- The layer-2 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib1.Δ 32 tbl

abbrev size : ℕ := 38

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 38 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have : ¬ 32 ≤ f → Lib1.Δ f = none := fun h32 => by omega
    by_cases h32 : 32 ≤ f
    · simp only [h32, if_true]; unfold tbl; split <;> first | rfl | omega
    · omega
  rw [this] at h; cases h

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib1.Δ_lt h; simp [Lib1.size] at this; omega)

theorem Δ_foldr : Δ fFoldr = some foldrTm := by simp [Δ, layerΔ_ge tbl (show 32 ≤ fFoldr by decide)]; rfl

/-- total cost of the calls made by a right fold. -/
def foldrCost {α β : Type} (g : α → β → β) (cf : α → β → ℕ) (z : β) : List α → ℕ
  | [] => 0
  | a :: l => cf a (l.foldr g z) + foldrCost g cf z l

theorem foldr_inv {α β : Type} (g : α → β → β) (P : β → Prop) (z : β) (hP : P z) :
    ∀ l : List α, (∀ a b, a ∈ l → P b → P (g a b)) → P (l.foldr g z)
  | [], _ => hP
  | a :: l, h => h a _ (by simp) (foldr_inv g P z hP l (fun a' b ha' hb => h a' b (List.mem_cons_of_mem _ ha') hb))

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem foldr_runs (fid : ℕ) (ctx : Val) (g : α → β → β) (cf : α → β → ℕ) (P : β → Prop) (z : β)
    (l : List α) (hP : P z) (hstep : ∀ a b, a ∈ l → P b → P (g a b))
    (hf : ∀ a b, a ∈ l → P b → Runs Δ' B fid [ctx, toVal a, toVal b] (toVal (g a b)) (cf a b)) :
    Runs Δ' B fFoldr [.nat fid, ctx, toVal z, toVal l] (toVal (l.foldr g z))
      (14 * l.length + 6 + foldrCost g cf z l) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_foldr) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [foldrCost]
  | cons a l ih =>
    have ih := ih (fun a' b ha' hb => hstep a' b (List.mem_cons_of_mem _ ha') hb)
      (fun a' b ha' hb => hf a' b (List.mem_cons_of_mem _ ha') hb)
    have hP' : P (l.foldr g z) :=
      foldr_inv g P z hP l (fun a' b ha' hb => hstep a' b (List.mem_cons_of_mem _ ha') hb)
    have h1 := hf a (l.foldr g z) (List.mem_cons_self ..) hP'
    refine Runs.mk (hΔ _ _ Δ_foldr) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle_v ?hft6286_6 ?hargs6286_6 ?hrun6286_6; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs6286_15 ?hrun6286_15);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 7 => rfl);
       (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp [foldrCost]; omega

end proofs

end Lib2

end Lax689794Proofs.Fun

end SourceModule48

-- Lax689794Proofs.Fun.Lib4
section SourceModule49

/-! ### `Lax689794Proofs.Fun.Lib3` -/

section

/-!
# F1, layer 3: `Finset ℕ` as strictly sorted lists — membership, insert, erase, union, inter, diff, subset

Ids `48 …`.  The functions run on raw lists (`unionL`, …, no sortedness needed for the *cost*); on strictly sorted lists
they implement the `Finset` operations (`toVal (S ∪ T)` etc.).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib3

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 48 => some memSTm | 49 => some insertSTm | 50 => some eraseSTm | 51 => some unionSTm
  | 52 => some interSTm | 53 => some diffSTm | 54 => some subsetSTm | _ => none

/-- The layer-3 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib2.Δ 48 tbl

abbrev size : ℕ := 55

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 55 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h48 : 48 ≤ f := by omega
    simp only [h48, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib2.Δ_lt h; simp [Lib2.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib2.ext1 ext2

theorem Δ_insertS : Δ fInsertS = some insertSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fInsertS by decide)]; rfl

theorem Δ_unionS : Δ fUnionS = some unionSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fUnionS by decide)]; rfl

theorem Δ_diffS : Δ fDiffS = some diffSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fDiffS by decide)]; rfl

theorem Δ_subsetS : Δ fSubsetS = some subsetSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fSubsetS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

/-- `a ∈ xs`, scanning a sorted list only up to the first element `≥ a`. -/
def memL (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if a < x then false else if a = x then true else memL a xs

def insertL (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a < x then a :: x :: xs else if a = x then x :: xs else x :: insertL a xs

def unionL : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionL xs (y :: ys) else if y < x then y :: unionL (x :: xs) ys else x :: unionL xs ys
termination_by xs ys => xs.length + ys.length

def diffL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: diffL xs (y :: ys) else if y < x then diffL (x :: xs) ys else diffL xs ys
termination_by xs ys => xs.length + ys.length

def subsetL : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then false else if y < x then subsetL (x :: xs) ys else subsetL xs ys
termination_by xs ys => xs.length + ys.length

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem unionL_runs (xs ys : List ℕ) :
    Runs Δ' B fUnionS [toVal xs, toVal ys] (toVal (unionL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction unionL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6448_25 ?hrun6448_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6594_35 ?hrun6594_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6740_35 ?hrun6740_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem diffL_runs (xs ys : List ℕ) :
    Runs Δ' B fDiffS [toVal xs, toVal ys] (toVal (diffL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction diffL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs8071_25 ?hrun8071_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs8216_32 ?hrun8216_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs8361_32 ?hrun8361_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

theorem subsetL_runs (hB : 1 < B) (xs ys : List ℕ) :
    Runs Δ' B fSubsetS [toVal xs, toVal ys] (toVal (subsetL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction subsetL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | case3 x xs y ys hxy =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.lit; omega; rfl)
    · simp
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs9017_32 ?hrun9017_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs9164_32 ?hrun9164_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

theorem insertL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal xs] (toVal (insertL a xs)) (40 * xs.length + 20) := by
  fun_induction insertL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs9754_27 ?hrun9754_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

end proofs

theorem mem_unionL (xs ys : List ℕ) (a : ℕ) : a ∈ unionL xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  fun_induction unionL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih => simp [ih]; tauto
  | case4 x xs y ys hxy hyx ih => simp [ih]; tauto
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    simp [ih]; tauto

theorem sorted_unionL (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (unionL xs ys).Pairwise (· < ·) := by
  fun_induction unionL xs ys with
  | case1 ys => simpa using hy
  | case2 x xs => simpa using hx
  | case3 x xs y ys hxy ih =>
    rw [List.pairwise_cons] at hx ⊢
    refine ⟨fun a ha => ?_, ih hx.2 hy⟩
    rw [mem_unionL] at ha
    rcases ha with ha | ha
    · exact hx.1 a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact lt_trans hxy ((List.pairwise_cons.mp hy).1 a ha)
  | case4 x xs y ys hxy hyx ih =>
    rw [List.pairwise_cons] at hy ⊢
    refine ⟨fun a ha => ?_, ih hx hy.2⟩
    rw [mem_unionL] at ha
    rcases ha with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hyx
      · exact lt_trans hyx ((List.pairwise_cons.mp hx).1 a ha)
    · exact hy.1 a ha
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    rw [List.pairwise_cons] at hx hy ⊢
    refine ⟨fun a ha => ?_, ih hx.2 hy.2⟩
    rw [mem_unionL] at ha
    rcases ha with ha | ha
    · exact hx.1 a ha
    · exact hy.1 a ha

theorem diffL_sublist (xs ys : List ℕ) : (diffL xs ys).Sublist xs := by
  fun_induction diffL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih => exact ih.cons_cons _
  | case4 x xs y ys hxy hyx ih => exact ih
  | case5 x xs y ys hxy hyx ih => exact ih.trans (List.sublist_cons_self _ _)

theorem mem_diffL (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (a : ℕ) :
    a ∈ diffL xs ys ↔ a ∈ xs ∧ a ∉ ys := by
  fun_induction diffL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih =>
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [List.mem_cons, ih hx'.2 hy]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)
  | case4 x xs y ys hxy hyx ih =>
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx'.2 hy'.2]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)

theorem subsetL_iff (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    subsetL xs ys = true ↔ ∀ a ∈ xs, a ∈ ys := by
  fun_induction subsetL xs ys with
  | case1 ys => simp
  | case2 x xs =>
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd (h x (by simp)) (by simp)
  | case3 x xs y ys hxy =>
    have hy' := List.pairwise_cons.mp hy
    simp only [Bool.false_eq_true, false_iff, not_forall]
    refine ⟨x, List.mem_cons_self .., fun h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := hy'.1 x h; omega
  | case4 x xs y ys hxy hyx ih =>
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    constructor
    · intro h a ha; exact List.mem_cons_of_mem _ (h a ha)
    · intro h a ha
      rcases List.mem_cons.mp (h a ha) with e | h'
      · exfalso
        rcases List.mem_cons.mp ha with e' | ha'
        · omega
        · have := (List.pairwise_cons.mp hx).1 a ha'; omega
      · exact h'
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx'.2 hy'.2]
    constructor
    · intro h a ha
      rcases List.mem_cons.mp ha with e | ha'
      · subst e; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h a ha')
    · intro h a ha
      rcases List.mem_cons.mp (h a (List.mem_cons_of_mem _ ha)) with e | h'
      · exfalso; have := hx'.1 a ha; omega
      · exact h'

theorem mem_insertL (a : ℕ) (xs : List ℕ) (b : ℕ) : b ∈ insertL a xs ↔ b = a ∨ b ∈ xs := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h => simp
  | case3 => simp
  | case4 x xs h1 h2 ih => simp [ih]; tauto

theorem sorted_insertL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) : (insertL a xs).Pairwise (· < ·) := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hx⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · have := hx'.1 b hb; omega
  | case3 => simpa using hx
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    have := ih hx'.2
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, this⟩
    have hb' : b = a ∨ b ∈ xs := (mem_insertL a xs b).mp hb
    rcases hb' with rfl | hb'
    · omega
    · exact hx'.1 b hb'

/-! ### the `Finset` operations -/

theorem sorted_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have h2 := Finset.sort_nodup S (· ≤ ·)
  have := (List.pairwise_and_iff.mpr ⟨h1, List.nodup_iff_pairwise_ne.mp h2⟩)
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

/-- a strictly sorted list with the members of `S` is the view of `S`. -/
theorem toVal_finset_of_sorted {S : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ a, a ∈ S ↔ a ∈ l) :
    toVal S = toVal l := by
  have hS : S = l.toFinset := by ext a; simp [h]
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hs : S.sort (· ≤ ·) = l := by
    rw [hS]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp (fun h => le_of_lt h))
  rw [toVal_finset, hs]

theorem toVal_sort_mem (S : Finset ℕ) (a : ℕ) : a ∈ S.sort (· ≤ ·) ↔ a ∈ S := Finset.mem_sort _

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem union_runs (S T : Finset ℕ) :
    Runs Δ' B fUnionS [toVal S, toVal T] (toVal (S ∪ T)) (60 * (S.card + T.card) + 20) := by
  have h := unionL_runs hΔ B (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : toVal (S ∪ T) = toVal (unionL (S.sort (· ≤ ·)) (T.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_unionL _ _ (sorted_sort S) (sorted_sort T))
      (fun a => by simp [mem_unionL])
  rw [e]; exact h

theorem sdiff_runs (S T : Finset ℕ) :
    Runs Δ' B fDiffS [toVal S, toVal T] (toVal (S \ T)) (60 * (S.card + T.card) + 20) := by
  have h := diffL_runs hΔ B (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : toVal (S \ T) = toVal (diffL (S.sort (· ≤ ·)) (T.sort (· ≤ ·))) :=
    toVal_finset_of_sorted ((sorted_sort S).sublist (diffL_sublist _ _))
      (fun a => by simp [mem_diffL _ _ (sorted_sort S) (sorted_sort T)])
  rw [e]; exact h

theorem subset_runs (hB : 1 < B) (S T : Finset ℕ) (b : Bool) (hb : b = true ↔ S ⊆ T) :
    Runs Δ' B fSubsetS [toVal S, toVal T] (toVal b) (60 * (S.card + T.card) + 20) := by
  have h := subsetL_runs hΔ B hB (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : subsetL (S.sort (· ≤ ·)) (T.sort (· ≤ ·)) = b := by
    have h1 := subsetL_iff _ _ (sorted_sort S) (sorted_sort T)
    simp only [toVal_sort_mem] at h1
    exact Bool.eq_iff_iff.mpr (h1.trans (by rw [hb, Finset.subset_iff]))
  rw [e] at h; exact h

theorem insert_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal S] (toVal (insert a S)) (40 * S.card + 20) := by
  have h := insertL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (insert a S) = toVal (insertL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_insertL _ _ (sorted_sort S))
      (fun b => by simp [mem_insertL])
  rw [e]; exact h

end proofs2

end Lib3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib4` -/

section

/-!
# F1, layer 4: `find?`, `findSome?`, `filterMap`, `sum`, `head?`, `toFinset`, `sublists`, `card`

Ids `64 …`.  `Option`: `none = nat 0`, `some a = cons (nat 1) (toVal a)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib4

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 64 => some findTm | 65 => some findSomeTm | 66 => some filterMapTm | 67 => some sumTm
  | 68 => some headTm | 69 => some toFinsetTm | 70 => some sublistsTm | 71 => some pairUpTm | _ => none

/-- The layer-4 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib3.Δ 64 tbl

abbrev size : ℕ := 72

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 72 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h64 : 64 ≤ f := by omega
    simp only [h64, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib3.Δ_lt h; simp [Lib3.size] at this; omega)

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib3.ext2 ext3

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

theorem Δ_toFinset : Δ fToFinset = some toFinsetTm := by simp [Δ, layerΔ_ge tbl (show 64 ≤ fToFinset by decide)]; rfl

theorem Δ_sublists : Δ fSublists = some sublistsTm := by simp [Δ, layerΔ_ge tbl (show 64 ≤ fSublists by decide)]; rfl

theorem Δ_pairUp : Δ fPairUp = some pairUpTm := by simp [Δ, layerΔ_ge tbl (show 64 ≤ fPairUp by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem toFinset_runs (l : List ℕ) :
    Runs Δ' B fToFinset [toVal l] (toVal l.toFinset) (60 * (l.length + 1) ^ 2) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_toFinset) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a l ih =>
    have h2 := Lib3.insert_runs (Ext.trans ext3 hΔ) B a l.toFinset
    have hc : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    refine Runs.mk (hΔ _ _ Δ_toFinset) ?_
    rw [List.toFinset_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs28499_6 ?hrun28499_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs28499_11 ?hrun28499_11);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]
      nlinarith [Nat.zero_le l.length]

theorem pairUp_runs (a : α) (x : List α) (hB : 0 < B) :
    Runs Δ' B fPairUp [toVal a, toVal x] (toVal [x, a :: x]) 12 := by
  refine Runs.mk (hΔ _ _ Δ_pairUp) ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
     rfl; rfl; rfl; omega; rfl)
  · simp

theorem sublists_runs (hB : 72 < B) (l : List α) :
    Runs Δ' B fSublists [toVal l] (toVal l.sublists) (100 * 2 ^ l.length) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_sublists) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl)
    · simp
  | cons a l ih =>
    have h2 := Lib1.flatMap_runs (Ext.trans ext1 hΔ) B fPairUp (toVal a) (fun x : List α => [x, a :: x])
      (fun _ => 12) l.sublists (fun x _ => pairUp_runs hΔ B a x (by omega))
    have hl : l.sublists.length = 2 ^ l.length := List.length_sublists l
    have hsum : (l.sublists.map (fun x => 12 + 10 * ([x, a :: x] : List (List α)).length + 20)).sum
        = 52 * 2 ^ l.length := by
      have : ∀ (m : List (List α)), (m.map (fun x => 12 + 10 * ([x, a :: x] : List (List α)).length + 20)).sum = 52 * m.length := by
        intro m; induction m with
        | nil => simp
        | cons x m ih => simp [ih]; omega
      rw [this, hl]
    rw [hsum] at h2
    have hp : (List.sublists (a :: l)) = l.sublists.flatMap (fun x => [x, a :: x]) := rfl
    have hpu : fPairUp < B := by show 71 < B; omega
    refine Runs.mk (hΔ _ _ Δ_sublists) ?_
    rw [hp]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs29935_6 ?hrun29935_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?hargs29935_13 ?hrun29935_13);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 10 => exact EvLL.nil); (on_goal 8 => rfl);
       (on_goal 8 => assumption); (on_goal 6 => exact EvLL.nil); (on_goal 2 => omega);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons, Nat.pow_succ]
      have := Nat.one_le_two_pow (n := l.length)
      nlinarith

theorem card_runs (S : Finset ℕ) (hB : 8 * S.card + 8 < B) :
    Runs Δ' B Lib1.fLength [toVal S] (toVal S.card) (8 * S.card + 5) := by
  have h := Lib1.length_runs (Ext.trans ext1 hΔ) B (S.sort (· ≤ ·)) (by rw [Finset.length_sort]; exact hB)
  rw [Finset.length_sort] at h
  exact h

end proofs

end Lib4

end Lax689794Proofs.Fun

end

end SourceModule49

-- Lax689794Proofs.Fun.Lib
section SourceModule50

/-! ### `Lax689794Proofs.Fun.Embeds` -/

/-! ### `Fits` -/

/-! ### term-level embeddings -/

/-! ### `Lax689794Proofs.Fun.Lib` -/

section

/-!
# The F library as one table

`Lib.entries` is the library as a finite association list (ids `0 … 71`; **ids `0 … 127` are reserved for the
library**), `Lib.Δ = lookupL Lib.entries`.  Algorithm-specific functions use ids `≥ 128`:

    def eTbl : ℕ → Option Tm := …            -- ids ≥ 128 only
    def algΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 eTbl       -- `Lib.Δ ⊑ algΔ`   (`Lib.ext_layer`)

Several owners: give each a disjoint id range and a table `eTbl₁, eTbl₂ : ℕ → Option Tm`; the assembly uses
`layerΔ Lib.Δ 128 (orElseΔ eTbl₁ eTbl₂)` and `Ext.layer_mono (Ext.orElse_left …)` /
`Ext.layer_mono (Ext.orElse_right …)` to see that it extends each owner's own `layerΔ Lib.Δ 128 eTbl_i`.
All library lemmas take `hΔ : Lib_i.Δ ⊑ Δ'`; `Lib.ext1 … Lib.ext4` turn `Lib.Δ ⊑ Δ'` into that.
-/

namespace Lax689794Proofs.Fun

namespace Lib

open Lib1 Lib2 Lib3 Lib4

theorem entries_lt : ∀ p ∈ entries, p.1 < reserved := by
  unfold entries; decide

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < reserved := lookupL_lt entries_lt h

/-- the layered tables of the individual files are all contained in the library table -/
theorem ext4 : Lib4.Δ ⊑ Δ := by
  intro f b h
  have hf : f < Lib4.size := Lib4.Δ_lt h
  have h72 : f < 72 := hf
  interval_cases f <;> first | (rw [← h]; rfl) | (exfalso; simp [Lib4.Δ, layerΔ, Lib3.Δ, Lib2.Δ, Lib1.Δ, Lib4.tbl, Lib3.tbl, Lib2.tbl] at h)

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.trans Lib4.ext3 ext4

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib4.ext2 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

end Lib

end Lax689794Proofs.Fun

end

end SourceModule50

-- Lax689794Proofs.Fun.ToValAlg
section SourceModule60

/-!
# `ToVal` instances for the data types of the algorithm

Types that flow through `tables`, `extract`, `realIntro`, `realJoin`, `niceOf`, `compress`, `NT.addEverywhere`,
`NT.encode`, `improveC`, `decomposeC`, `introPlans`, `joinC`, `ringTypList`, `mergeReal`, `analyze`:

| type | view |
|---|---|
| `CT` (`node S y ks`) | `cons (S) (cons (y) (ks))`, `ks` the ordinary list view |
| `RT` (`node X ks`) | `cons (X) (ks)` |
| `NT` | `leaf = 0`, `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))` (right-nested `cons`) |
| `CNode` | `cons bag junk` |
| `AR` (`run S chain ks`) | `cons S (cons chain ks)` |
| `Cut` | `t1 f = (1, f)`, `t2 f = (2, f)` |
| `WPlan` | `endAt c = (1, c)`, `whole ps = (2, ps)` |
| `Plan` | `att c chain M = (1, (c, (chain, M)))`, `top pre w = (2, (pre, w))` |
| `WithTop ℕ` (`CT.key`) | as `Option ℕ` (`⊤ = 0`, `↑n = (1, n)`) |

Everything else is already an instance of `Prod/List/Option/ℕ/Bool/Finset ℕ`: `LState = List ℕ × List (ℕ × ℕ)`,
`List (List ℕ × Plan × CT)` (`introPlans`), `Option RT`, `Option (List AR)`, lattice paths `List (ℕ × ℕ)`, …
`Adj` (a function) is *not* a value: the machine receives the graph word `x` and reads adjacency off it (`adjOfWord`).

Injectivity of the nested ones is proved by mutual structural recursion.  After each instance a `toVal_*` simp lemma
gives the view in terms of the *ordinary* list/option views (`encCTL ks = toVal ks` etc.).
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## `CT` -/

theorem encCTL_eq : ∀ ks : List CT, encCTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encCTL, toVal_cons]; rw [encCTL_eq ks]; rfl

@[simp] theorem toVal_ct (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    toVal (CT.node S y ks) = Val.cons (toVal S) (Val.cons (toVal y) (toVal ks)) := by
  show encCT _ = _
  simp only [encCT, encCTL_eq]

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## `CNode`, `AR` -/

/-! ## `CT.Cut`, `CT.WPlan`, `CT.Plan` -/

@[simp] theorem toVal_cut_t1 (f : ℕ) : toVal (CT.Cut.t1 f) = Val.cons (.nat 1) (.nat f) := by rfl

@[simp] theorem toVal_cut_t2 (f : ℕ) : toVal (CT.Cut.t2 f) = Val.cons (.nat 2) (.nat f) := by rfl

@[simp] theorem toVal_plan_att (c : Option CT.Cut) (ch : List (Finset ℕ)) (M : Finset ℕ) :
    toVal (CT.Plan.att c ch M) = Val.cons (.nat 1) (Val.cons (toVal c) (Val.cons (toVal ch) (toVal M))) := by rfl

/-! ## `WithTop ℕ` (the key of `CT.key`) -/

end Lax689794Proofs.Fun

end SourceModule60

-- Lax689794Proofs.Size.RealC
section SourceModule62

/-! ### `Lax689794Proofs.Size.RealA` -/

/-!
# Size bounds (P1), part 7: sizes of real trees (1): the measure `AR.nsz`

`AR.nsz` counts the nodes of `AR.toRT`: `chsz` of the chains (a chain node plus the size of its junk subtrees; an empty chain
still yields one node) plus the `w` of the kids.

* `toRT_size`      : `(AR.toRT r).size = r.nsz`;
* `analyze_w_le`   : `(analyze B t).w ≤ t.size` (so `(analyze B t).toRT.size ≤ t.size`).
-/

/-! ### `Lax689794Proofs.Size.RealB` -/

/-!
# Size bounds (P1), part 8: sizes of real trees (2): `applyPlan`

`planCost` bounds the growth of `AR.nsz` (= size of the reassembled tree) under `applyRun`:
a first-type cut duplicates one chain node (`dupAfter`), a region plan adds one node per `endAt`, a new branch adds its
`branchRT` (`chain.length + 1` nodes).  For a plan of `introPlans v N T` the number of `endAt`'s is at most the number of
leaf runs of `T` (`wcost_le_leaves`: the `endAt`'s of a plan form an antichain of runs).
-/

/-! ## chains -/

/-! ## region plans -/

/-! ## plans -/

/-! ### `Lax689794Proofs.Size.RealC` -/

section

/-!
# Size bounds (P1), part 9: the cost of the plans of `introPlans`

For a run tree `T` all of whose labels have at most `b` vertices, every plan `pl` of `introPlans v N T` satisfies
`planCost pl ≤ leaves T + b + 3` (`planCost_le_of_mem_introPlans`): a region plan has at most `leaves T` `endAt`'s
(`wcost_le_leaves`) and a new branch has a chain of at most `|S| + 1` sets (`allChains_chain_length_le`).
`leaves` and the labels are invariant under `DomC` (`DomC.leaves_eq`, `DomC.LB`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

/-! ## labels -/

/-! ## `DomC` preserves shape -/

/-! ## leaves -/

/-! ## `wcost ≤ leaves` -/

theorem chainsGo_chain_length_le (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ)
    (chain : List (Finset ℕ)), ∀ x ∈ chainsGo cands fuel bound chain, x.1.length ≤ chain.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_map] at hx
    obtain ⟨M, _, rfl⟩ := hx
    simp
  | succ f ih =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨M, _, rfl⟩ | ⟨X, _, hx⟩
    · simp
    · have := ih X (chain ++ [X]) x hx
      simp only [List.length_append, List.length_singleton] at this
      omega

theorem allChains_chain_length_le (S N : Finset ℕ) : ∀ x ∈ allChains S N, x.1.length ≤ S.card + 1 := by
  intro x hx
  unfold allChains at hx
  have := chainsGo_chain_length_le _ _ _ _ x hx
  simpa using this

end CT

end Lax689794Proofs.Chars

end

end SourceModule62

-- Lax689794Proofs.Size.PlanSize
section SourceModule65

/-!
# Size bounds (P1), part 12: the size of the (un-normalised) results of `introPlans`

If every run of `t` has at most `b` label vertices and at most `Y ≥ 1` sequence entries then every result `r` of
`introPlans v N t` satisfies `RB (b+1) Y r` and `count r ≤ 2·count t + b + 4`, hence
`vsz r + 1 ≤ (2·count t + b + 4)(2b + 2Y + 8)` (`introPlans_vsz_le`).  This is the size of the input of the `norm` call
inside `introC`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

/-! ## chains -/

theorem mem_chainCands_sub {S N : Finset ℕ} (hN : N ⊆ S) {X : Finset ℕ} (hX : X ∈ chainCands S N) : X ⊆ S := by
  unfold chainCands at hX
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hX
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact hN hx
  · have := (List.mem_sublists.1 hc).subset (List.mem_toFinset.1 hx)
    exact (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 this)).1

theorem chainsGo_sub (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ)),
    ∀ x ∈ chainsGo cands fuel bound chain, x.2 ⊆ bound ∧ ∀ X ∈ x.1, X ∈ chain ∨ X ⊆ bound := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨M, ⟨-, hM⟩, rfl⟩ := hx
    exact ⟨hM, fun X hX => Or.inl hX⟩
  | succ f ih =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      Bool.and_eq_true, Bool.or_eq_true] at hx
    rcases hx with ⟨M, ⟨-, hM⟩, rfl⟩ | ⟨X, ⟨-, hXb, -⟩, hx⟩
    · exact ⟨hM, fun X hX => Or.inl hX⟩
    · obtain ⟨h1, h2⟩ := ih X (chain ++ [X]) x hx
      refine ⟨h1.trans hXb, fun Y hY => ?_⟩
      rcases h2 Y hY with hY | hY
      · rcases List.mem_append.1 hY with hY | hY
        · exact Or.inl hY
        · right; rw [List.mem_singleton.1 hY]; exact hXb
      · right; exact hY.trans hXb

theorem allChains_sub (S N : Finset ℕ) : ∀ x ∈ allChains S N, x.2 ⊆ S ∧ ∀ X ∈ x.1, X ⊆ S := by
  intro x hx
  unfold allChains at hx
  obtain ⟨h1, h2⟩ := chainsGo_sub _ _ _ _ x hx
  exact ⟨h1, fun X hX => by rcases h2 X hX with h | h <;> simp_all⟩

/-! ## region plans -/

/-! ## the size of the plans themselves -/

end CT

end Lax689794Proofs.Chars

end SourceModule65

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

theorem sz_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (CT.node S y ks) = sz S + (sz y + sz ks + 1) + 1 := by
  simp only [sz, toVal_ct, Val.size]

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

theorem mx_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    mx (CT.node S y ks) = max (mx S) (max (mx y) (mx ks)) := by
  simp only [mx, toVal_ct, Val.maxNat]

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E3
section SourceModule69

/-! ### `Lax689794Proofs.Fun.E3DefsA` -/

section

/-!
# E3 (layer A): helpers, `winPlans`, `kidChoices` — the terms (ids `256 …`)

| id | function | arguments |
|---|---|---|
| 256 `fPlus1` | `plus1 y` | `[y]` |
| 257 `fRangeP` | `List.range' lo n` | `[lo, n]` |
| 258 `fEnds1` | the first-type end plans of `winPlans` (`map` callee) | `[(v,lo,t), f]` |
| 259 `fEnds2` | the second-type end plans | `[(v,lo,t), f]` |
| 260 `fFstF` | `x.1` (`map` callee) | `[_, x]` |
| 261 `fSndFstF` | `x.2.1` | `[_, x]` |
| 262 `fUnionStep` | `acc ∪ x.2.2` (`foldl` callee) | `[_, acc, x]` |
| 263 `fWhole` | the whole-plans of `winPlans` (`map` callee) | `[(v,lo,t), combo]` |
| 264 `fWinPlans` | `CT.winPlans` | `[v, lo, t]` |
| 265 `fSomeF` | `(some p.1, p.2.1, p.2.2)` | `[_, p]` |
| 266 `fConsF` | `o :: x` (`map` callee, context `o`) | `[o, x]` |
| 267 `fKcLam` | `(kidChoices v ks).map (o :: ·)` (`flatMap` callee, context = that list) | `[kc, o]` |
| 268 `fKidChoices` | `CT.kidChoices` | `[v, ks]` |
-/

namespace Lax689794Proofs.Fun

namespace E3A

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 256 ≤ f ∧ f < 269 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

theorem extLib : Lib.Δ ⊑ Δ := Ext.layer tbl (fun f b h => Lib.Δ_lt h)

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < 269 := by
  unfold Δ layerΔ at h
  by_cases hf : 128 ≤ f
  · rw [if_pos hf] at h; exact (tbl_lt h).2
  · omega

theorem ids_lt {B : ℕ} (h : 300 < B) :
    fPlus1 < B ∧ fRangeP < B ∧ fEnds1 < B ∧ fEnds2 < B ∧ fFstF < B ∧ fSndFstF < B ∧ fUnionStep < B ∧
      fWhole < B ∧ fWinPlans < B ∧ fSomeF < B ∧ fConsF < B ∧ fKcLam < B ∧ fKidChoices < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.lt_of_le_of_lt (by decide) h

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsB` -/

section

/-!
# E3 (layer B): `wtopPlans`, `allChains`, `attachPlans` — the terms (ids `288 …`)

| id | function | arguments |
|---|---|---|
| 288 `fTopDirect` | `(top none p.1, p.2.1, p.2.2)` (`map` callee) | `[_, p]` |
| 289 `fPre1In` | first-type pre-cut result (`map` callee, context `(f, v, t)`) | `[(f,v,t), p]` |
| 290 `fPre1` | `f ↦ (winPlans v f t).map …` (`flatMap` callee, context `(v, t)`) | `[(v,t), f]` |
| 291 `fPre2In` | second-type pre-cut result | `[(f,v,t), p]` |
| 292 `fPre2` | `f ↦ (winPlans v (f+1) t).map …` | `[(v,t), f]` |
| 293 `fWtopPlans` | `CT.wtopPlans` | `[v, t]` |
| 294 `fCandFn` | `c ↦ N ∪ c.toFinset` (context `N`) | `[N, c]` |
| 295 `fChainCands` | `CT.chainCands` | `[S, N]` |
| 296 `fPairCh` | `M ↦ (chain, M)` (context `chain`) | `[chain, M]` |
| 297 `fSubOf` | `X ↦ decide (X ⊆ bound)` (context `bound`) | `[bound, X]` |
| 298 `fSel` | `X ↦ X ⊆ bound && (chain.isEmpty || X ⊂ bound)` (context `(bound, chain)`) | `[(bound,chain), X]` |
| 299 `fGoStep` | `X ↦ chainsGo cands fuel X (chain ++ [X])` (context `(cands, fuel, chain)`) | `[ctx, X]` |
| 300 `fChainsGo` | `CT.chainsGo` | `[cands, fuel, bound, chain]` |
| 301 `fAllChains` | `CT.allChains` | `[S, N]` |
| 302 `fPathStep` | `node X [X.card] [acc]` (`foldr` callee) | `[_, X, acc]` |
| 303 `fPathSubtree` | `CT.pathSubtree` | `[v, chain, M]` |
| 304 `fAttIn1` | first-type cut result of `attachPlans` (context `(br, cm, t)`) | `[ctx, f]` |
| 305 `fAttIn2` | second-type cut result | `[ctx, f]` |
| 306 `fAtt` | `cm ↦ …` (`flatMap` callee, context `(v, t)`) | `[(v,t), cm]` |
| 307 `fAttachPlans` | `CT.attachPlans` | `[v, N, t]` |
-/

namespace Lax689794Proofs.Fun

namespace E3B

open Lib1

theorem extA : E3A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E3A.Δ_lt h; omega)

theorem Δ_candFn : Δ fCandFn = some candFnTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fCandFn by decide)]; rfl

theorem Δ_chainCands : Δ fChainCands = some chainCandsTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fChainCands by decide)]; rfl

theorem Δ_pairCh : Δ fPairCh = some pairChTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPairCh by decide)]; rfl

theorem Δ_subOf : Δ fSubOf = some subOfTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fSubOf by decide)]; rfl

theorem Δ_sel : Δ fSel = some selTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fSel by decide)]; rfl

theorem Δ_goStep : Δ fGoStep = some goStepTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fGoStep by decide)]; rfl

theorem Δ_chainsGo : Δ fChainsGo = some chainsGoTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fChainsGo by decide)]; rfl

theorem Δ_allChains : Δ fAllChains = some allChainsTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fAllChains by decide)]; rfl

theorem Δ_pathStep : Δ fPathStep = some pathStepTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPathStep by decide)]; rfl

theorem Δ_pathSubtree : Δ fPathSubtree = some pathSubtreeTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fPathSubtree by decide)]; rfl

theorem Δ_attIn1 : Δ fAttIn1 = some attIn1Tm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fAttIn1 by decide)]; rfl

theorem Δ_attIn2 : Δ fAttIn2 = some attIn2Tm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fAttIn2 by decide)]; rfl

theorem Δ_att : Δ fAtt = some attTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fAtt by decide)]; rfl

theorem Δ_attachPlans : Δ fAttachPlans = some attachPlansTm := by simp [Δ, layerΔ_ge tbl (show 288 ≤ fAttachPlans by decide)]; rfl

theorem ids_lt {B : ℕ} (h : 400 < B) :
    fTopDirect < B ∧ fPre1In < B ∧ fPre1 < B ∧ fPre2In < B ∧ fPre2 < B ∧ fWtopPlans < B ∧ fCandFn < B ∧
      fChainCands < B ∧ fPairCh < B ∧ fSubOf < B ∧ fSel < B ∧ fGoStep < B ∧ fChainsGo < B ∧ fAllChains < B ∧
      fPathStep < B ∧ fPathSubtree < B ∧ fAttIn1 < B ∧ fAttIn2 < B ∧ fAtt < B ∧ fAttachPlans < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.lt_of_le_of_lt (by decide) h

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsC` -/

/-!
# E3 (layer C): `introKids`, `introPlans`, `maxEntry`, `introC` — the terms (ids `320 …`)

| id | function | arguments |
|---|---|---|
| 320 `fSubN` | `p ↦ decide (N ⊆ p.2.2)` (`filter` callee, context `N`) | `[N, p]` |
| 321 `fMk1` | `p ↦ ([], p.1, p.2.1)` (`map` callee) | `[_, p]` |
| 322 `fMk2` | `p ↦ ([], p.1, p.2)` (`map` callee) | `[_, p]` |
| 323 `fKid` | `r ↦ (pre.length :: r.1, r.2.1, node S y (pre ++ r.2.2 :: post))` (context `(pre.length, S, y, pre, post)`) | `[ctx, r]` |
| 324 `fIntroKids` | `CT.introKids` | `[v, N, S, y, pre, ks]` |
| 325 `fIntroPlans` | `CT.introPlans` | `[v, N, t]` |
| 326 `fMaxL` | `l.foldr max 0` | `[l]` |
| 327 `fMaxEntryL` | `CT.maxEntryL` | `[ks]` |
| 328 `fMaxEntry` | `CT.maxEntry` | `[c]` |
| 329 `fNormOf` | `r ↦ norm r.2.2` (`map` callee; calls the id `fNormId = 166` of `E2`) | `[_, r]` |
| 330 `fLeKC` | `c ↦ decide (c.maxEntry ≤ kmax)` (`filter` callee, context `kmax`) | `[kmax, c]` |
| 331 `fIntroC` | `CT.introC` | `[kmax, v, N, t]` |
| 332 `fIntroCUn` | `CT.introC` on the packed argument `(kmax, v, N, t)` | `[p]` |

The id of `CT.norm` in the table of E2 is `fNormId = 166` (`E2.fNorm`).
-/

/-! ### `Lax689794Proofs.Fun.E3Util` -/

section

/-!
# E3: small utilities (size / `mx` facts about the data the enumerations manipulate)
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars

/-- the pieces of a well-bounded characteristic node -/
theorem ct_node_facts {U : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT}
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) :
    S.card ≤ U ∧ y.length ≤ U ∧ sz ks + 1 ≤ U ∧ mx S ≤ U ∧ mx y ≤ U ∧ mx ks ≤ U ∧ sz S ≤ U ∧ sz y ≤ U := by
  rw [sz_ct_node] at hU
  rw [mx_ct_node] at hM
  have h1 := sz_finset S
  have h2 := sz_list_nat y
  have h3 := sz_pos ks
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sum_map_le {α : Type} (f : α → ℕ) (c : ℕ) (l : List α) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem foldrCost_le {α β : Type} (g : α → β → β) (cf : α → β → ℕ) (P : β → Prop) (z : β) (c : ℕ) (hz : P z) :
    ∀ (l : List α), (∀ a b, a ∈ l → P b → P (g a b)) → (∀ a b, a ∈ l → P b → cf a b ≤ c) →
      Lib2.foldrCost g cf z l ≤ l.length * c
  | [], _, _ => by simp [Lib2.foldrCost]
  | a :: l, hs, hc => by
    have hP : P (l.foldr g z) :=
      Lib2.foldr_inv g P z hz l (fun a' b ha' hb => hs a' b (List.mem_cons_of_mem _ ha') hb)
    have h1 := hc a _ (List.mem_cons_self ..) hP
    have h2 := foldrCost_le g cf P z c hz l (fun a' b ha' hb => hs a' b (List.mem_cons_of_mem _ ha') hb)
      (fun a' b ha' hb => hc a' b (List.mem_cons_of_mem _ ha') hb)
    simp only [Lib2.foldrCost, List.length_cons]
    nlinarith

theorem sum_affine_le {α β : Type} (g : α → List β) (cf : α → ℕ) (a b : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, cf x + 10 * (g x).length + 20 ≤ a * (g x).length + b) →
      (l.map (fun x => cf x + 10 * (g x).length + 20)).sum ≤ a * (l.flatMap g).length + b * l.length
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := sum_affine_le g cf a b l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

theorem filter_len_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | a :: l, h => by
    have ih := filter_len_le_of_imp p q l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    by_cases hp : p a = true
    · have hq := ha hp
      simp [List.filter_cons, hp, hq]; omega
    · by_cases hq : q a = true
      · simp [List.filter_cons, hp, hq]; omega
      · simp [List.filter_cons, hp, hq]; omega

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3MathA` -/

/-!
# E3: facts about `winPlans` / `kidChoices` used by the cost analysis

* every vertex set in the output is contained in `verts` of the input (so its cardinality is `≤ sz`);
* `card_verts_le_sz`;
* every combination has one entry per kid, and `kidChoices` is never empty;
* the `whole` part of `winPlans` is at least as long as `kidChoices`.
-/

/-! ### `Lax689794Proofs.Fun.E3A1` -/

/-! ### `Lax689794Proofs.Fun.E3A2` -/

/-! ### `Lax689794Proofs.Fun.E3B1` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3B

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem xA : E3A.Δ ⊑ Δ' := Ext.trans extA hΔ

theorem y1 : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans E3A.extLib (xA hΔ))

theorem y2 : Lib2.Δ ⊑ Δ' := Ext.trans Lib.ext2 (Ext.trans E3A.extLib (xA hΔ))

theorem y3 : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 (Ext.trans E3A.extLib (xA hΔ))

theorem y4 : Lib4.Δ ⊑ Δ' := Ext.trans Lib.ext4 (Ext.trans E3A.extLib (xA hΔ))

end proofs

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3B2` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3B

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem candFn_runs (U : ℕ) (N : Finset ℕ) (c : List ℕ) (hN : N.card ≤ U) (hc : c.length ≤ U) :
    Runs Δ' B fCandFn [toVal N, toVal c] (toVal (N ∪ c.toFinset)) (200 * ((U + 1) * (U + 1))) := by
  have h1 := Lib4.toFinset_runs (y4 hΔ) B c
  have h2 := Lib3.union_runs (y3 hΔ) B N c.toFinset
  have hc2 : c.toFinset.card ≤ U := le_trans (List.toFinset_card_le c) hc
  refine Runs.mk (hΔ _ _ Δ_candFn) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs72405_0 ?hrun72405_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
     (on_goal 3 => apply Runs.evle ?hargs72405_4 ?hrun72405_4); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · have e1 : (c.length + 1) ^ 2 ≤ (U + 1) * (U + 1) := by nlinarith
    have e2 : U + 1 ≤ (U + 1) * (U + 1) := by nlinarith
    omega

theorem chainCands_runs (U : ℕ) (S N : Finset ℕ) (hS : S.card ≤ U) (hN : N.card ≤ U) (hB : 10 * U + 400 < B) :
    Runs Δ' B fChainCands [toVal S, toVal N] (toVal (chainCands S N))
      (500 * ((U + 1) * (U + 1)) * (chainCands S N).length) := by
  have hd := Lib3.sdiff_runs (y3 hΔ) B S N
  have hcard : ((S \ N).sort (· ≤ ·)).length ≤ U := by
    rw [Finset.length_sort]; exact le_trans (Finset.card_le_card Finset.sdiff_subset) hS
  have hsub := Lib4.sublists_runs (y4 hΔ) B (by omega) ((S \ N).sort (· ≤ ·))
  have hmap := map_runs (y1 hΔ) B fCandFn (toVal N)
    (fun c : List ℕ => N ∪ c.toFinset) (fun _ => 200 * ((U + 1) * (U + 1)))
    ((S \ N).sort (· ≤ ·)).sublists
    (fun c hc => candFn_runs hΔ B U N c hN
      (le_trans (List.mem_sublists.1 hc).length_le hcard))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
  have hid := ids_lt (B := B) (by omega)
  have hlen : (chainCands S N).length = 2 ^ ((S \ N).sort (· ≤ ·)).length := by
    simp [chainCands, List.length_sublists]
  have hpos : 1 ≤ (chainCands S N).length := by rw [hlen]; exact Nat.one_le_two_pow
  have hshow : chainCands S N = ((S \ N).sort (· ≤ ·)).sublists.map (fun c : List ℕ => N ∪ c.toFinset) := rfl
  rw [hshow] at hlen hpos ⊢
  refine Runs.mk (hΔ _ _ Δ_chainCands) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs73896_0 ?hrun73896_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply Runs.evle ?hargs73896_6 ?hrun73896_6);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply Runs.evle ?hargs73896_8 ?hrun73896_8);
     (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
     (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
     (on_goal 11 => exact EvLL.nil); (on_goal 9 => rfl); (on_goal 9 => rfl);
     (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil); (on_goal 7 => assumption);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · simp only [List.length_map, List.length_sublists] at hlen hpos ⊢ hmap
    set T := 2 ^ ((S \ N).sort fun x1 x2 => x1 ≤ x2).length with hT
    have hT1 : 1 ≤ T := Nat.one_le_two_pow
    have hf1 : U + 1 ≤ (U + 1) * (U + 1) := by nlinarith
    have e1 : T * (200 * ((U + 1) * (U + 1))) = 200 * (T * ((U + 1) * (U + 1))) := by ring
    have e2 : 500 * ((U + 1) * (U + 1)) * T = 500 * (T * ((U + 1) * (U + 1))) := by ring
    have e3 : (U + 1) * (U + 1) ≤ T * ((U + 1) * (U + 1)) := Nat.le_mul_of_pos_left _ (by omega)
    have e4 : T ≤ T * ((U + 1) * (U + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem subOf_runs (bound X : Finset ℕ) (b : Bool) (hb : b = true ↔ X ⊆ bound) (hB : 1 < B) :
    Runs Δ' B fSubOf [toVal bound, toVal X] (toVal b) (60 * (X.card + bound.card) + 30) := by
  have h1 := Lib3.subset_runs (y3 hΔ) B hB X bound b hb
  refine Runs.mk (hΔ _ _ Δ_subOf) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs74835_0 ?hrun74835_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem pairCh_runs (chain : List (Finset ℕ)) (M : Finset ℕ) :
    Runs Δ' B fPairCh [toVal chain, toVal M] (toVal (chain, M)) 3 := by
  refine Runs.mk (hΔ _ _ Δ_pairCh) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
  · omega

theorem sel_runs (bound X : Finset ℕ) (chain : List (Finset ℕ)) (hB : 1 < B) :
    Runs Δ' B fSel [toVal (bound, chain), toVal X]
      (toVal (decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound))))
      (120 * (X.card + bound.card) + 60) := by
  have h1 := Lib3.subset_runs (y3 hΔ) B hB X bound (decide (X ⊆ bound)) (by simp)
  have h2 := Lib3.subset_runs (y3 hΔ) B hB bound X (decide (bound ⊆ X)) (by simp)
  refine Runs.mk (hΔ _ _ Δ_sel) ?_
  simp only [toVal_pair]
  by_cases hX : X ⊆ bound
  · simp only [hX, decide_true] at h1 ⊢
    cases chain with
    | nil =>
      simp only [toVal_nil, List.isEmpty_nil, Bool.true_or, Bool.and_true, decide_true, toVal_true] 
      apply EvLe.mono
      · (apply EvLe.iteT; apply Runs.evle ?hargs75818_1 ?hrun75818_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.snd;
         apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
      · omega
    | cons c cs =>
      by_cases hb : bound ⊆ X
      · have hne : ¬ X ⊂ bound := fun h => (Finset.ssubset_def.1 h).2 hb
        simp only [hb, decide_true] at h2
        simp only [List.isEmpty_cons, Bool.false_or, Bool.true_and, hne, decide_false, toVal_false]
        apply EvLe.mono
        · (apply EvLe.iteT; apply Runs.evle ?hargs76138_1 ?hrun76138_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl; apply EvLe.sub;
           apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs76138_21 ?hrun76138_21);
           (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 5 => rfl);
           (on_goal 5 => rfl); (on_goal 5 => assumption); omega; rfl; rfl)
        · omega
      · have hss : X ⊂ bound := Finset.ssubset_def.2 ⟨hX, hb⟩
        simp only [hb, decide_false] at h2
        simp only [List.isEmpty_cons, Bool.false_or, Bool.true_and, hss, decide_true, toVal_true]
        apply EvLe.mono
        · (apply EvLe.iteT; apply Runs.evle ?hargs76400_1 ?hrun76400_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl; apply EvLe.sub;
           apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs76400_21 ?hrun76400_21);
           (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 5 => rfl);
           (on_goal 5 => rfl); (on_goal 5 => assumption); omega; rfl; rfl)
        · omega
  · simp only [hX, decide_false, Bool.false_and, toVal_false] at h1 ⊢
    apply EvLe.mono
    · (apply EvLe.iteF; apply Runs.evle ?hargs76517_1 ?hrun76517_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
    · omega

theorem goStep_runs (cands : List (Finset ℕ)) (f : ℕ) (chain : List (Finset ℕ)) (X : Finset ℕ)
    (res : List (List (Finset ℕ) × Finset ℕ)) (cc : ℕ)
    (hc : Runs Δ' B fChainsGo [toVal cands, toVal f, toVal X, toVal (chain ++ [X])] (toVal res) cc) (hB : 0 < B) :
    Runs Δ' B fGoStep [toVal (cands, f, chain), toVal X] (toVal res) (cc + 10 * chain.length + 30) := by
  have h1 := append_runs (y1 hΔ) B chain [X]
  simp only [toVal_cons, toVal_nil] at h1
  refine Runs.mk (hΔ _ _ Δ_goStep) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs77094_0 ?hrun77094_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply Runs.evle ?hargs77094_11 ?hrun77094_11);
     (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
     (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.cons);
     (on_goal 13 => apply EvLe.var); (on_goal 14 => apply EvLe.lit);
     (on_goal 18 => exact EvLL.nil); (on_goal 10 => rfl); (on_goal 10 => rfl);
     (on_goal 10 => omega); (on_goal 10 => rfl); (on_goal 10 => assumption);
     (on_goal 8 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem chainsGo_runs (U Qc : ℕ) (cands : List (Finset ℕ)) (hcands : ∀ X ∈ cands, X.card ≤ U)
    (hQc : 1000 * ((U + 1) * (cands.length + 1)) ≤ Qc) (hB : 10 * U + 400 < B) :
    ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ)), bound.card ≤ U → chain.length + fuel ≤ U →
      Runs Δ' B fChainsGo [toVal cands, toVal fuel, toVal bound, toVal chain]
        (toVal (chainsGo cands fuel bound chain))
        (Qc * (fuel + 1) * (2 * (chainsGo cands fuel bound chain).length + 1)) := by
  have hid := ids_lt (B := B) (by omega)
  have hid' := E3A.ids_lt (B := B) (by omega)
  have arithN : cands.length * (120 * U + 30) + cands.length * (240 * U + 60) + 48 * cands.length + 200
      ≤ 1000 * ((U + 1) * (cands.length + 1)) := by nlinarith
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain hb hf
    have hfil := filter_runs (y1 hΔ) B fSubOf (toVal bound) (fun X : Finset ℕ => decide (X ⊆ bound))
      (fun X => 60 * (X.card + bound.card) + 30) cands
      (fun X _ => subOf_runs hΔ B bound X _ (by simp) (by omega))
    have hsum := sum_map_le (fun X : Finset ℕ => 60 * (X.card + bound.card) + 30) (120 * U + 30) cands
      (fun X hX => by have := hcands X hX; omega)
    have hmap := map_runs (y1 hΔ) B fPairCh (toVal chain) (fun M : Finset ℕ => (chain, M))
      (fun _ => 3) (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound)))
      (fun M _ => pairCh_runs hΔ B chain M)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
    have hshow : chainsGo cands 0 bound chain =
        (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound))).map (fun M : Finset ℕ => (chain, M)) := rfl
    rw [hshow]
    refine Runs.mk (hΔ _ _ Δ_chainsGo) ?_
    simp only [List.length_map] 
    apply EvLe.mono
    · apply EvLe.letE
      · (apply Runs.evle ?hargs78939_0 ?hrun78939_0; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply Runs.evle ?hargs78939_6 ?hrun78939_6);
         (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => exact EvLL.nil); (on_goal 8 => omega); (on_goal 8 => rfl);
         (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => assumption);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption))
      · (apply EvLe.iteT; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega;
         rfl; rfl; simp; apply EvLe.var; rfl)
    · set m := (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound))).length with hm
      have e : Qc * (0 + 1) * (2 * m + 1) = 2 * (Qc * m) + Qc := by ring
      have hq : 23 ≤ Qc := by nlinarith
      have hqm : 23 * m ≤ Qc * m := Nat.mul_le_mul_right _ hq
      omega
  | succ f ih =>
    intro bound chain hb hf
    have hfil := filter_runs (y1 hΔ) B fSubOf (toVal bound) (fun X : Finset ℕ => decide (X ⊆ bound))
      (fun X => 60 * (X.card + bound.card) + 30) cands
      (fun X _ => subOf_runs hΔ B bound X _ (by simp) (by omega))
    have hsum := sum_map_le (fun X : Finset ℕ => 60 * (X.card + bound.card) + 30) (120 * U + 30) cands
      (fun X hX => by have := hcands X hX; omega)
    have hmap := map_runs (y1 hΔ) B fPairCh (toVal chain) (fun M : Finset ℕ => (chain, M))
      (fun _ => 3) (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound)))
      (fun M _ => pairCh_runs hΔ B chain M)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
    have hsel := filter_runs (y1 hΔ) B fSel (toVal (bound, chain))
      (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))
      (fun X => 120 * (X.card + bound.card) + 60) cands
      (fun X _ => sel_runs hΔ B bound X chain (by omega))
    have hsum2 := sum_map_le (fun X : Finset ℕ => 120 * (X.card + bound.card) + 60) (240 * U + 60) cands
      (fun X hX => by have := hcands X hX; omega)
    have hlen12 : (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))).length ≤
        (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound))).length :=
      filter_len_le_of_imp _ _ cands (fun X _ h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact h.1)
    have hgo : ∀ X ∈ cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound))),
        Runs Δ' B fGoStep [toVal (cands, f, chain), toVal X] (toVal (chainsGo cands f X (chain ++ [X])))
          (2 * (Qc * (f + 1)) * (chainsGo cands f X (chain ++ [X])).length + (Qc * (f + 1) + 10 * U + 30)) := by
      intro X hX
      have hXc : X ∈ cands := (List.mem_filter.1 hX).1
      have hch := ih X (chain ++ [X]) (hcands X hXc) (by simp only [List.length_append, List.length_singleton]; omega)
      have h3 := goStep_runs hΔ B cands f chain X _ _ hch (by omega)
      refine h3.mono ?_
      have e : Qc * (f + 1) * (2 * (chainsGo cands f X (chain ++ [X])).length + 1) =
          2 * (Qc * (f + 1)) * (chainsGo cands f X (chain ++ [X])).length + Qc * (f + 1) := by ring
      omega
    have hfm := flatMap_runs (y1 hΔ) B fGoStep (toVal (cands, f, chain))
      (fun X : Finset ℕ => chainsGo cands f X (chain ++ [X]))
      (fun X => 2 * (Qc * (f + 1)) * (chainsGo cands f X (chain ++ [X])).length + (Qc * (f + 1) + 10 * U + 30))
      (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))) hgo
    have hsm := sum_affine_le (fun X : Finset ℕ => chainsGo cands f X (chain ++ [X]))
      (fun X => 2 * (Qc * (f + 1)) * (chainsGo cands f X (chain ++ [X])).length + (Qc * (f + 1) + 10 * U + 30))
      (2 * (Qc * (f + 1)) + 10) (Qc * (f + 1) + 10 * U + 50)
      (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound))))
      (fun X _ => by
        have e : (2 * (Qc * (f + 1)) + 10) * (chainsGo cands f X (chain ++ [X])).length =
            2 * (Qc * (f + 1)) * (chainsGo cands f X (chain ++ [X])).length +
              10 * (chainsGo cands f X (chain ++ [X])).length := by ring
        omega)
    have happ := append_runs (y1 hΔ) B
      ((cands.filter (fun X : Finset ℕ => decide (X ⊆ bound))).map (fun M : Finset ℕ => (chain, M)))
      ((cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))).flatMap
        (fun X : Finset ℕ => chainsGo cands f X (chain ++ [X])))
    have hshow : chainsGo cands (f + 1) bound chain =
        (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound))).map (fun M : Finset ℕ => (chain, M)) ++
        (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))).flatMap
          (fun X : Finset ℕ => chainsGo cands f X (chain ++ [X])) := rfl
    rw [hshow]
    refine Runs.mk (hΔ _ _ Δ_chainsGo) ?_
    simp only [toVal_pair] at hsel hfm
    apply EvLe.mono
    · apply EvLe.letE
      · (apply Runs.evle ?hargs83403_0 ?hrun83403_0; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply Runs.evle ?hargs83403_6 ?hrun83403_6);
         (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => exact EvLL.nil); (on_goal 8 => omega); (on_goal 8 => rfl);
         (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => assumption);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption))
      · (apply EvLe.iteF; apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega;
         rfl; rfl; rfl; apply Runs.evle ?hargs83419_9 ?hrun83419_9;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply Runs.evle ?hargs83419_13 ?hrun83419_13);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.cons);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.cons);
         (on_goal 8 => apply EvLe.sub); (on_goal 8 => apply EvLe.var);
         (on_goal 9 => apply EvLe.lit); (on_goal 14 => apply EvLe.var);
         (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply Runs.evle ?hargs83419_25 ?hrun83419_25);
         (on_goal 22 => apply EvLL.cons); (on_goal 20 => apply EvLe.lit);
         (on_goal 22 => apply EvLL.cons); (on_goal 22 => apply EvLe.cons);
         (on_goal 22 => apply EvLe.var); (on_goal 23 => apply EvLe.var);
         (on_goal 26 => apply EvLL.cons); (on_goal 26 => apply EvLe.var);
         (on_goal 27 => exact EvLL.nil); (on_goal 20 => omega); (on_goal 20 => rfl);
         (on_goal 20 => rfl); (on_goal 20 => rfl); (on_goal 20 => rfl);
         (on_goal 20 => assumption); (on_goal 18 => exact EvLL.nil); (on_goal 5 => omega);
         (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => omega);
         (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => rfl);
         (on_goal 5 => assumption); (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
    · simp only [List.length_append, List.length_map] at hsm ⊢
      set n := cands.length with hn
      set m := (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound))).length with hm
      set m2 := (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))).length with hm2
      set SL := (List.flatMap (fun X : Finset ℕ => chainsGo cands f X (chain ++ [X]))
        (cands.filter (fun X : Finset ℕ => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound))))).length with hSL
      set W := Qc * (f + 1) with hW
      have hW2 : Qc * (f + 1 + 1) = W + Qc := by rw [hW]; ring
      have eR : (W + Qc) * (2 * (m + SL) + 1) = 2 * (W * m) + 2 * (W * SL) + W + 2 * (Qc * m) + 2 * (Qc * SL) + Qc := by ring
      have eA : (2 * W + 10) * SL = 2 * (W * SL) + 10 * SL := by ring
      have eB : (W + 10 * U + 50) * m2 = W * m2 + (10 * U + 50) * m2 := by ring
      have f1 : W * m2 ≤ W * m := Nat.mul_le_mul_left _ hlen12
      have f2 : (10 * U + 50) * m2 ≤ (10 * U + 50) * m := Nat.mul_le_mul_left _ hlen12
      have hq1 : 10 * U + 83 ≤ Qc := by nlinarith
      have hqm : (10 * U + 83) * m ≤ Qc * m := Nat.mul_le_mul_right _ hq1
      have hqs : 10 * SL ≤ Qc * SL := Nat.mul_le_mul_right _ (by omega)
      have hqm2 : (10 * U + 83) * m = (10 * U + 50) * m + 33 * m := by ring
      rw [hW2, eR]
      omega

theorem allChains_runs (U Qc : ℕ) (S N : Finset ℕ) (hNS : N ⊆ S) (hS : S.card + 1 ≤ U)
    (hQc : 1000 * ((U + 1) * ((chainCands S N).length + 1)) ≤ Qc) (hB : 10 * U + 400 < B) :
    Runs Δ' B fAllChains [toVal S, toVal N] (toVal (allChains S N))
      (Qc * (U + 1) * (2 * (allChains S N).length + 2)) := by
  have hid := ids_lt (B := B) (by omega)
  have hcc := chainCands_runs hΔ B U S N (by omega) (le_trans (Finset.card_le_card hNS) (by omega)) hB
  have hlen := Lib4.card_runs (y4 hΔ) B S (by omega)
  have hgo := (chainsGo_runs hΔ B U Qc (chainCands S N)
    (fun X hX => le_trans (Finset.card_le_card (mem_chainCands_sub hNS hX)) (by omega)) hQc hB
    (S.card + 1) S [] (by omega) (by simp; omega)).mono (show Qc * (S.card + 1 + 1) * (2 * (chainsGo (chainCands S N) (S.card + 1) S []).length + 1) ≤
      Qc * (U + 1) * (2 * (chainsGo (chainCands S N) (S.card + 1) S []).length + 1) from
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hshow : allChains S N = chainsGo (chainCands S N) (S.card + 1) S [] := rfl
  rw [hshow]
  refine Runs.mk (hΔ _ _ Δ_allChains) ?_
  apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?hargs85940_1 ?hrun85940_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply Runs.evle ?hargs85940_10 ?hrun85940_10;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
     (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.add);
     (on_goal 3 => apply Runs.evle ?hargs85940_15 ?hrun85940_15); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => apply EvLe.lit); (on_goal 8 => apply EvLL.cons);
     (on_goal 8 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
     (on_goal 11 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · set L := (chainsGo (chainCands S N) (S.card + 1) S []).length with hL
    set n := (chainCands S N).length with hn
    have e : Qc * (U + 1) * (2 * L + 2) = Qc * (U + 1) * (2 * L + 1) + Qc * (U + 1) := by ring
    have e2 : 500 * ((U + 1) * (U + 1)) * n + 8 * S.card + 100 ≤ Qc * (U + 1) := by nlinarith
    omega

theorem pathStep_runs (U : ℕ) (X : Finset ℕ) (acc : CT) (hX : X.card ≤ U) (hB : 10 * U + 400 < B) :
    Runs Δ' B fPathStep [Val.nat 0, toVal X, toVal acc] (toVal (CT.node X [X.card] [acc])) (8 * U + 30) := by
  have h1 := Lib4.card_runs (y4 hΔ) B X (by omega)
  refine Runs.mk (hΔ _ _ Δ_pathStep) ?_
  simp only [toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
     (on_goal 2 => apply Runs.evle ?hargs86642_4 ?hrun86642_4); (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLe.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit); rfl; omega; rfl; rfl; omega;
     rfl)
  · omega

theorem pathSubtree_runs (U v : ℕ) (chain : List (Finset ℕ)) (M : Finset ℕ) (hch : ∀ X ∈ chain, X.card ≤ U)
    (hlen : chain.length ≤ U) (hM : M.card ≤ U) (hv : v ≤ U) (hB : 10 * U + 400 < B) :
    Runs Δ' B fPathSubtree [toVal v, toVal chain, toVal M] (toVal (pathSubtree v chain M))
      (300 * ((U + 1) * (U + 1))) := by
  have hid := ids_lt (B := B) (by omega)
  have h1 := Lib3.insert_runs (y3 hΔ) B v M
  have h2 := Lib4.card_runs (y4 hΔ) B M (by omega)
  have hfold := Lib2.foldr_runs (y2 hΔ) B fPathStep (Val.nat 0)
    (fun (X : Finset ℕ) (acc : CT) => CT.node X [X.card] [acc])
    (fun (X : Finset ℕ) (acc : CT) => 8 * U + 30) (fun _ => True)
    (CT.node (insert v M) [M.card + 1] []) chain trivial (fun _ _ _ _ => trivial)
    (fun X acc hX _ => pathStep_runs hΔ B U X acc (hch X hX) hB)
  have hfc := foldrCost_le (fun (X : Finset ℕ) (acc : CT) => CT.node X [X.card] [acc])
    (fun (X : Finset ℕ) (acc : CT) => 8 * U + 30) (fun _ => True) (CT.node (insert v M) [M.card + 1] [])
    (8 * U + 30) trivial chain (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_rfl)
  have hshow : pathSubtree v chain M =
      chain.foldr (fun (X : Finset ℕ) (acc : CT) => CT.node X [X.card] [acc]) (CT.node (insert v M) [M.card + 1] []) := rfl
  rw [hshow]
  refine Runs.mk (hΔ _ _ Δ_pathSubtree) ?_
  simp only [toVal_ct, toVal_cons, toVal_nil] at hfold ⊢
  apply EvLe.mono
  · (apply Runs.evle ?hargs88065_0 ?hrun88065_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply Runs.evle ?hargs88065_7 ?hrun88065_7); (on_goal 10 => apply EvLL.cons);
     (on_goal 8 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
     (on_goal 10 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => rfl);
     (on_goal 8 => assumption); (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply EvLe.add); (on_goal 6 => apply Runs.evle ?hargs88065_19 ?hrun88065_19);
     (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
     (on_goal 9 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => assumption);
     (on_goal 6 => apply EvLe.lit); (on_goal 11 => apply EvLe.lit);
     (on_goal 15 => apply EvLe.lit); (on_goal 18 => apply EvLL.cons);
     (on_goal 18 => apply EvLe.var); (on_goal 19 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · have e1 : chain.length * (8 * U + 30) ≤ U * (8 * U + 30) := Nat.mul_le_mul_right _ hlen
    have e2 : U * (8 * U + 30) + 100 * U + 300 ≤ 300 * ((U + 1) * (U + 1)) := by nlinarith
    omega

theorem attIn1_runs (U f : ℕ) (br : CT) (chain : List (Finset ℕ)) (M : Finset ℕ) (S : Finset ℕ) (y : List ℕ)
    (ks : List CT) (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hf : f ≤ U)
    (hB : 10 * U + 400 < B) :
    Runs Δ' B fAttIn1 [toVal (br, (chain, M), CT.node S y ks), toVal f]
      (toVal (((CT.Plan.att (some (CT.Cut.t1 f)) chain M, CT.node S (y.take (f + 1)) [br, CT.node S (y.drop f) ks]) :
        CT.Plan × CT))) (100 * (U + 1)) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h1 := take_runs (y1 hΔ) B (f + 1) y (by omega)
  have h2 := drop_runs (y1 hΔ) B f y (by omega)
  have h3 : min (f + 1) y.length ≤ U := by omega
  have h4 : min f y.length ≤ U := by omega
  refine Runs.mk (hΔ _ _ Δ_attIn1) ?_
  simp only [toVal_pair, toVal_plan_att, toVal_some, toVal_cut_t1, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLe.cons); (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.fst);
     (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.fst); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.var); (on_goal 16 => apply EvLe.cons);
     (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.snd);
     (on_goal 16 => apply EvLe.snd); (on_goal 16 => apply EvLe.var);
     (on_goal 20 => apply EvLe.cons);
     (on_goal 20 => apply Runs.evle ?hargs89191_24 ?hrun89191_24);
     (on_goal 23 => apply EvLL.cons); (on_goal 21 => apply EvLe.add);
     (on_goal 21 => apply EvLe.var); (on_goal 22 => apply EvLe.lit);
     (on_goal 28 => apply EvLL.cons); (on_goal 28 => apply EvLe.fst);
     (on_goal 28 => apply EvLe.snd); (on_goal 28 => apply EvLe.snd);
     (on_goal 28 => apply EvLe.snd); (on_goal 28 => apply EvLe.var);
     (on_goal 33 => exact EvLL.nil); (on_goal 21 => rfl); (on_goal 21 => omega);
     (on_goal 21 => rfl); (on_goal 21 => omega); (on_goal 21 => rfl); (on_goal 21 => rfl);
     (on_goal 21 => assumption); (on_goal 20 => apply EvLe.cons); (on_goal 20 => apply EvLe.fst);
     (on_goal 20 => apply EvLe.var); (on_goal 22 => apply EvLe.cons);
     (on_goal 22 => apply EvLe.cons); (on_goal 22 => apply EvLe.fst);
     (on_goal 22 => apply EvLe.snd); (on_goal 22 => apply EvLe.snd);
     (on_goal 22 => apply EvLe.var); (on_goal 26 => apply EvLe.cons);
     (on_goal 26 => apply Runs.evle ?hargs89191_53 ?hrun89191_53);
     (on_goal 29 => apply EvLL.cons); (on_goal 27 => apply EvLe.var);
     (on_goal 28 => apply EvLL.cons); (on_goal 28 => apply EvLe.fst);
     (on_goal 28 => apply EvLe.snd); (on_goal 28 => apply EvLe.snd);
     (on_goal 28 => apply EvLe.snd); (on_goal 28 => apply EvLe.var);
     (on_goal 33 => exact EvLL.nil); (on_goal 27 => rfl); (on_goal 27 => rfl);
     (on_goal 27 => assumption); (on_goal 26 => apply EvLe.snd); (on_goal 26 => apply EvLe.snd);
     (on_goal 26 => apply EvLe.snd); (on_goal 26 => apply EvLe.snd);
     (on_goal 26 => apply EvLe.var); (on_goal 31 => apply EvLe.lit); omega; rfl; omega; rfl;
     omega; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; omega; rfl)
  · omega

theorem attIn2_runs (U f : ℕ) (br : CT) (chain : List (Finset ℕ)) (M : Finset ℕ) (S : Finset ℕ) (y : List ℕ)
    (ks : List CT) (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hf : f ≤ U)
    (hB : 10 * U + 400 < B) :
    Runs Δ' B fAttIn2 [toVal (br, (chain, M), CT.node S y ks), toVal f]
      (toVal (((CT.Plan.att (some (CT.Cut.t2 f)) chain M, CT.node S (y.take (f + 1)) [br, CT.node S (y.drop (f + 1)) ks]) :
        CT.Plan × CT))) (100 * (U + 1)) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have h1 := take_runs (y1 hΔ) B (f + 1) y (by omega)
  have h2 := drop_runs (y1 hΔ) B (f + 1) y (by omega)
  have h3 : min (f + 1) y.length ≤ U := by omega
  refine Runs.mk (hΔ _ _ Δ_attIn2) ?_
  simp only [toVal_pair, toVal_plan_att, toVal_some, toVal_cut_t2, toVal_ct, toVal_cons, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLe.cons); (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.fst);
     (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.fst); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.var); (on_goal 16 => apply EvLe.cons);
     (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.snd);
     (on_goal 16 => apply EvLe.snd); (on_goal 16 => apply EvLe.var);
     (on_goal 20 => apply EvLe.cons);
     (on_goal 20 => apply Runs.evle ?hargs90097_24 ?hrun90097_24);
     (on_goal 23 => apply EvLL.cons); (on_goal 21 => apply EvLe.add);
     (on_goal 21 => apply EvLe.var); (on_goal 22 => apply EvLe.lit);
     (on_goal 28 => apply EvLL.cons); (on_goal 28 => apply EvLe.fst);
     (on_goal 28 => apply EvLe.snd); (on_goal 28 => apply EvLe.snd);
     (on_goal 28 => apply EvLe.snd); (on_goal 28 => apply EvLe.var);
     (on_goal 33 => exact EvLL.nil); (on_goal 21 => rfl); (on_goal 21 => omega);
     (on_goal 21 => rfl); (on_goal 21 => omega); (on_goal 21 => rfl); (on_goal 21 => rfl);
     (on_goal 21 => assumption); (on_goal 20 => apply EvLe.cons); (on_goal 20 => apply EvLe.fst);
     (on_goal 20 => apply EvLe.var); (on_goal 22 => apply EvLe.cons);
     (on_goal 22 => apply EvLe.cons); (on_goal 22 => apply EvLe.fst);
     (on_goal 22 => apply EvLe.snd); (on_goal 22 => apply EvLe.snd);
     (on_goal 22 => apply EvLe.var); (on_goal 26 => apply EvLe.cons);
     (on_goal 26 => apply Runs.evle ?hargs90097_53 ?hrun90097_53);
     (on_goal 29 => apply EvLL.cons); (on_goal 27 => apply EvLe.add);
     (on_goal 27 => apply EvLe.var); (on_goal 28 => apply EvLe.lit);
     (on_goal 34 => apply EvLL.cons); (on_goal 34 => apply EvLe.fst);
     (on_goal 34 => apply EvLe.snd); (on_goal 34 => apply EvLe.snd);
     (on_goal 34 => apply EvLe.snd); (on_goal 34 => apply EvLe.var);
     (on_goal 39 => exact EvLL.nil); (on_goal 27 => rfl); (on_goal 27 => omega);
     (on_goal 27 => rfl); (on_goal 27 => omega); (on_goal 27 => rfl); (on_goal 27 => rfl);
     (on_goal 27 => assumption); (on_goal 26 => apply EvLe.snd); (on_goal 26 => apply EvLe.snd);
     (on_goal 26 => apply EvLe.snd); (on_goal 26 => apply EvLe.snd);
     (on_goal 26 => apply EvLe.var); (on_goal 31 => apply EvLe.lit); omega; rfl; omega; rfl;
     omega; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; omega; rfl)
  · omega

theorem att_runs (U v : ℕ) (chain : List (Finset ℕ)) (M : Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U)
    (hch : ∀ X ∈ chain, X.card ≤ U) (hlen : chain.length ≤ U) (hMc : M.card ≤ U) (hB : 10 * U + 400 < B) :
    Runs Δ' B fAtt [toVal (v, CT.node S y ks), toVal (chain, M)]
      (toVal (((CT.Plan.att none chain M, CT.node S y (ks ++ [pathSubtree v chain M])) ::
        (List.range y.length).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t1 f)) chain M,
            CT.node S (y.take (f + 1)) [pathSubtree v chain M, CT.node S (y.drop f) ks]) : CT.Plan × CT))) ++
        (List.range (y.length - 1)).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t2 f)) chain M,
            CT.node S (y.take (f + 1)) [pathSubtree v chain M, CT.node S (y.drop (f + 1)) ks]) : CT.Plan × CT))))
      (800 * ((U + 1) * (U + 1))) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have hid := ids_lt (B := B) (by omega)
  have hbr := pathSubtree_runs hΔ B U v chain M hch hlen hMc hv hB
  have hks : ks.length ≤ U := le_trans (length_le_sz ks) (by omega)
  have hlenr := length_runs (y1 hΔ) B y (by omega)
  have hr1 := range_runs (y1 hΔ) B y.length (by omega)
  have hr2 := range_runs (y1 hΔ) B (y.length - 1) (by omega)
  have hm1 := map_runs (y1 hΔ) B fAttIn1 (toVal (pathSubtree v chain M, (chain, M), CT.node S y ks))
    (fun f : ℕ => ((CT.Plan.att (some (CT.Cut.t1 f)) chain M,
            CT.node S (y.take (f + 1)) [pathSubtree v chain M, CT.node S (y.drop f) ks]) : CT.Plan × CT))
    (fun _ => 100 * (U + 1)) (List.range y.length)
    (fun f hf => attIn1_runs hΔ B U f _ chain M S y ks hU hM (by rw [List.mem_range] at hf; omega) hB)
  have hm2 := map_runs (y1 hΔ) B fAttIn2 (toVal (pathSubtree v chain M, (chain, M), CT.node S y ks))
    (fun f : ℕ => ((CT.Plan.att (some (CT.Cut.t2 f)) chain M,
            CT.node S (y.take (f + 1)) [pathSubtree v chain M, CT.node S (y.drop (f + 1)) ks]) : CT.Plan × CT))
    (fun _ => 100 * (U + 1)) (List.range (y.length - 1))
    (fun f hf => attIn2_runs hΔ B U f _ chain M S y ks hU hM (by rw [List.mem_range] at hf; omega) hB)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range] at hm1 hm2
  have hap1 := append_runs (y1 hΔ) B ks [pathSubtree v chain M]
  have hap2 := append_runs (y1 hΔ) B
    ((CT.Plan.att none chain M, CT.node S y (ks ++ [pathSubtree v chain M])) ::
        (List.range y.length).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t1 f)) chain M,
            CT.node S (y.take (f + 1)) [pathSubtree v chain M, CT.node S (y.drop f) ks]) : CT.Plan × CT)))
    ((List.range (y.length - 1)).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t2 f)) chain M,
            CT.node S (y.take (f + 1)) [pathSubtree v chain M, CT.node S (y.drop (f + 1)) ks]) : CT.Plan × CT)))
  simp only [toVal_cons, toVal_nil] at hap1
  refine Runs.mk (hΔ _ _ Δ_att) ?_
  simp only [toVal_pair, toVal_ct, toVal_plan_att, toVal_none, toVal_cons, toVal_nil] at hm1 hm2 hap2 ⊢
  apply EvLe.mono
  · apply EvLe.letE
    · (apply Runs.evle ?hargs93304_0 ?hrun93304_0; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption))
    · (apply Runs.evle ?hargs93318_0 ?hrun93318_0; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.lit);
       (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 14 => apply EvLe.cons);
       (on_goal 14 => apply EvLe.fst); (on_goal 14 => apply EvLe.snd);
       (on_goal 14 => apply EvLe.var); (on_goal 17 => apply EvLe.cons);
       (on_goal 17 => apply EvLe.fst); (on_goal 17 => apply EvLe.snd);
       (on_goal 17 => apply EvLe.snd); (on_goal 17 => apply EvLe.var);
       (on_goal 21 => apply Runs.evle ?hargs93318_22 ?hrun93318_22);
       (on_goal 25 => apply EvLL.cons); (on_goal 23 => apply EvLe.snd);
       (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.snd);
       (on_goal 23 => apply EvLe.var); (on_goal 27 => apply EvLL.cons);
       (on_goal 27 => apply EvLe.cons); (on_goal 27 => apply EvLe.var);
       (on_goal 28 => apply EvLe.lit); (on_goal 32 => exact EvLL.nil); (on_goal 23 => rfl);
       (on_goal 23 => rfl); (on_goal 23 => omega); (on_goal 23 => rfl);
       (on_goal 23 => assumption); (on_goal 23 => apply Runs.evle ?hargs93318_38 ?hrun93318_38);
       (on_goal 27 => apply EvLL.cons); (on_goal 25 => apply EvLe.lit);
       (on_goal 27 => apply EvLL.cons); (on_goal 27 => apply EvLe.cons);
       (on_goal 27 => apply EvLe.var); (on_goal 28 => apply EvLe.cons);
       (on_goal 28 => apply EvLe.var); (on_goal 29 => apply EvLe.snd);
       (on_goal 29 => apply EvLe.var); (on_goal 34 => apply EvLL.cons);
       (on_goal 34 => apply Runs.evle ?hargs93318_49 ?hrun93318_49);
       (on_goal 38 => apply EvLL.cons);
       (on_goal 36 => apply Runs.evle ?hargs93318_51 ?hrun93318_51);
       (on_goal 40 => apply EvLL.cons); (on_goal 38 => apply EvLe.fst);
       (on_goal 38 => apply EvLe.snd); (on_goal 38 => apply EvLe.snd);
       (on_goal 38 => apply EvLe.var); (on_goal 42 => exact EvLL.nil); (on_goal 38 => rfl);
       (on_goal 38 => assumption); (on_goal 36 => exact EvLL.nil); (on_goal 36 => assumption);
       (on_goal 34 => exact EvLL.nil); (on_goal 25 => omega); (on_goal 25 => rfl);
       (on_goal 25 => rfl); (on_goal 25 => rfl); (on_goal 25 => rfl);
       (on_goal 25 => assumption); (on_goal 23 => apply EvLL.cons);
       (on_goal 23 => apply Runs.evle ?hargs93318_70 ?hrun93318_70);
       (on_goal 27 => apply EvLL.cons); (on_goal 25 => apply EvLe.lit);
       (on_goal 27 => apply EvLL.cons); (on_goal 27 => apply EvLe.cons);
       (on_goal 27 => apply EvLe.var); (on_goal 28 => apply EvLe.cons);
       (on_goal 28 => apply EvLe.var); (on_goal 29 => apply EvLe.snd);
       (on_goal 29 => apply EvLe.var); (on_goal 34 => apply EvLL.cons);
       (on_goal 34 => apply Runs.evle ?hargs93318_81 ?hrun93318_81);
       (on_goal 38 => apply EvLL.cons); (on_goal 36 => apply EvLe.sub);
       (on_goal 36 => apply Runs.evle ?hargs93318_84 ?hrun93318_84);
       (on_goal 40 => apply EvLL.cons); (on_goal 38 => apply EvLe.fst);
       (on_goal 38 => apply EvLe.snd); (on_goal 38 => apply EvLe.snd);
       (on_goal 38 => apply EvLe.var); (on_goal 42 => exact EvLL.nil); (on_goal 38 => rfl);
       (on_goal 38 => assumption); (on_goal 36 => apply EvLe.lit);
       (on_goal 40 => exact EvLL.nil); (on_goal 36 => omega); (on_goal 36 => rfl);
       (on_goal 36 => rfl); (on_goal 36 => assumption); (on_goal 34 => exact EvLL.nil);
       (on_goal 25 => omega); (on_goal 25 => rfl); (on_goal 25 => rfl); (on_goal 25 => rfl);
       (on_goal 25 => rfl); (on_goal 25 => assumption); (on_goal 23 => exact EvLL.nil);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
  · simp only [List.length_cons, List.length_map, List.length_range]
    have e1 : y.length * (100 * (U + 1)) ≤ U * (100 * (U + 1)) := Nat.mul_le_mul_right _ hc2
    have e2 : (y.length - 1) * (100 * (U + 1)) ≤ U * (100 * (U + 1)) := Nat.mul_le_mul_right _ (by omega)
    have e3 : U * (100 * (U + 1)) + U * (100 * (U + 1)) + 300 * ((U + 1) * (U + 1)) + 200 * U + 300 ≤ 800 * ((U + 1) * (U + 1)) := by nlinarith
    clear hm1 hm2 hap1 hap2 hbr hlenr hr1 hr2 hid
    have hs1 : y.length - 1 ≤ y.length := Nat.sub_le _ _
    have hks10 : 10 * ks.length ≤ 10 * U := by omega
    have hs : 24 * (y.length - 1) ≤ 24 * y.length := by omega
    linarith

theorem verified_attachPlans_runs (U Qc v : ℕ) (N S : Finset ℕ) (y : List ℕ) (ks : List CT) (hNS : N ⊆ S)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U)
    (hQc : 1000 * ((U + 1) * ((chainCands S N).length + 1)) ≤ Qc) (hB : 10 * U + 400 < B) :
    Runs Δ' B fAttachPlans [toVal v, toVal N, toVal (CT.node S y ks)] (toVal (attachPlans v N (CT.node S y ks)))
      (2 * (Qc * (U + 1) * (2 * (allChains S N).length + 2))) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
  have hU5 : 5 ≤ U := by
    have := sz_pos ks; have := sz_pos y; have := sz_pos S
    rw [sz_ct_node] at hU; omega
  have hS : S.card + 1 ≤ U := by have := sz_finset S; omega
  have hid := ids_lt (B := B) (by omega)
  have hac := allChains_runs hΔ B U Qc S N hNS hS hQc hB
  have hatt := flatMap_runs (y1 hΔ) B fAtt (toVal (v, CT.node S y ks))
    (fun cm : List (Finset ℕ) × Finset ℕ =>
      ((CT.Plan.att none cm.1 cm.2, CT.node S y (ks ++ [pathSubtree v cm.1 cm.2])) ::
        (List.range y.length).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t1 f)) cm.1 cm.2,
            CT.node S (y.take (f + 1)) [pathSubtree v cm.1 cm.2, CT.node S (y.drop f) ks]) : CT.Plan × CT))) ++
        (List.range (y.length - 1)).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t2 f)) cm.1 cm.2,
            CT.node S (y.take (f + 1)) [pathSubtree v cm.1 cm.2, CT.node S (y.drop (f + 1)) ks]) : CT.Plan × CT)))
    (fun _ => 800 * ((U + 1) * (U + 1))) (allChains S N)
    (fun cm hcm => by
      obtain ⟨chain, M⟩ := cm
      obtain ⟨h1, h2⟩ := allChains_sub S N _ hcm
      have h3 := allChains_chain_length_le S N _ hcm
      exact att_runs hΔ B U v chain M S y ks hU hM hv
        (fun X hX => le_trans (Finset.card_le_card (h2 X hX)) (by omega)) (by simp only at h3; omega)
        (le_trans (Finset.card_le_card h1) (by omega)) hB)
  have hsum := sum_map_le
    (fun cm : List (Finset ℕ) × Finset ℕ => 800 * ((U + 1) * (U + 1)) + 10 *
      (((CT.Plan.att none cm.1 cm.2, CT.node S y (ks ++ [pathSubtree v cm.1 cm.2])) ::
        (List.range y.length).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t1 f)) cm.1 cm.2,
            CT.node S (y.take (f + 1)) [pathSubtree v cm.1 cm.2, CT.node S (y.drop f) ks]) : CT.Plan × CT))) ++
        (List.range (y.length - 1)).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t2 f)) cm.1 cm.2,
            CT.node S (y.take (f + 1)) [pathSubtree v cm.1 cm.2, CT.node S (y.drop (f + 1)) ks]) : CT.Plan × CT))).length + 20)
    (900 * ((U + 1) * (U + 1))) (allChains S N)
    (fun cm _ => by
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range]
      have : U ≤ (U + 1) * (U + 1) := by nlinarith
      omega)
  have hshow : attachPlans v N (CT.node S y ks) = (allChains S N).flatMap
    (fun cm : List (Finset ℕ) × Finset ℕ =>
      ((CT.Plan.att none cm.1 cm.2, CT.node S y (ks ++ [pathSubtree v cm.1 cm.2])) ::
        (List.range y.length).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t1 f)) cm.1 cm.2,
            CT.node S (y.take (f + 1)) [pathSubtree v cm.1 cm.2, CT.node S (y.drop f) ks]) : CT.Plan × CT))) ++
        (List.range (y.length - 1)).map (fun f : ℕ =>
          ((CT.Plan.att (some (CT.Cut.t2 f)) cm.1 cm.2,
            CT.node S (y.take (f + 1)) [pathSubtree v cm.1 cm.2, CT.node S (y.drop (f + 1)) ks]) : CT.Plan × CT))) := rfl
  rw [hshow]
  refine Runs.mk (hΔ _ _ Δ_attachPlans) ?_
  simp only [toVal_pair, toVal_ct] at hatt ⊢
  apply EvLe.mono
  · apply EvLe.letE
    · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · (apply Runs.evle ?hargs97598_0 ?hrun97598_0; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs97598_6 ?hrun97598_6);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
       (on_goal 7 => apply EvLe.var); (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply EvLe.var); (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl);
       (on_goal 7 => rfl); (on_goal 7 => assumption); (on_goal 5 => exact EvLL.nil);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · set A := (allChains S N).length with hA
    have e : Qc * (U + 1) * (2 * A + 2) ≥ 2000 * ((U + 1) * (U + 1)) * (A + 1) := by
      have h1 : 1000 * (U + 1) ≤ Qc := by nlinarith
      have h2 : 1000 * (U + 1) * (U + 1) ≤ Qc * (U + 1) := Nat.mul_le_mul_right _ h1
      nlinarith
    have e2 : A * (900 * ((U + 1) * (U + 1))) + 100 ≤ 2000 * ((U + 1) * (U + 1)) * (A + 1) := by nlinarith
    omega

end proofs

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3MathC` -/

/-!
# E3: facts about `wtopPlans` used by the cost analysis of `introPlans`
-/

/-! ### `Lax689794Proofs.Fun.E3C1` -/

/-! ### `maxEntry` -/

/-! ### `Lax689794Proofs.Fun.E3C2` -/

/-! ### `Lax689794Proofs.Fun.E3C3` -/

/-! ### `Lax689794Proofs.Fun.E3D` -/

/-!
# E3 (assembly, part 1): discharging the length hypotheses of `introPlans_runs` with the bounds of P1

For a well-formed characteristic `t` (`Wf Bs kmax t`), with `b = |Bs|` and `M = runBound b`:

* `AM = (4·kmax+3)·(4·kmax+4)^(2M) + (2^b+1)^(b+2)·(4·kmax+3)`,
* `G = M·AM + 1`, `Ω = 2^b + 1`,

and every sub-run-tree `ν` (`Good Bs ν`, `maxEntry ν ≤ kmax`, `count ν ≤ M`) satisfies the hypotheses `hG`, `hΩ` of
`introPlans_runs` (`wtopPlans`, `allChains`, `attachPlans`, `introPlans` have fewer than `G` elements,
`chainCands` fewer than `Ω`).
-/

/-! ### `Lax689794Proofs.Fun.E3Arith` -/

/-!
# E3 (assembly, part 2): the pure arithmetic of the final cost bound
-/

/-! ### `Lax689794Proofs.Fun.E3Final` -/

/-!
# E3 (assembly, part 3): the `Runs` theorem for `CT.introC` with the closed-form cost

`introCCost W s = 10^16 · W^15 · 2^(128 s³)` with `W = U + 1` (`U ≥` all sizes and naturals of the input) and
`s = |B| + kmax + 2`: polynomial in the size times `2^{O((|B|+kmax+2)^3)}`.
-/

/-! ### `Lax689794Proofs.Fun.E3` -/

/-!
# E3: the assembled interface — table `e3Tbl` (ids `256 … 332`), `Runs` / `Embeds` for `CT.introC`

The table is `e3Tbl = orElseΔ E3A.tbl (orElseΔ E3B.tbl E3C.tbl)`; `E3C.Δ` is the layered table used in the proofs and
`ext_e3 : E3C.Δ ⊑ layerΔ Lib.Δ 128 e3Tbl`.  **How the assembler uses this.**  Let `Δ'` be a table with
`hΔ : layerΔ Lib.Δ 128 e3Tbl ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ e2Tbl e3Tbl))` obtain `hΔ` by
`Ext.layer_mono (Ext.orElse_right …)` from the disjointness fact `e3Tbl_lt : e3Tbl f = some _ → 256 ≤ f ∧ f < 333`);
then `Ext.trans ext_e3 hΔ : E3C.Δ ⊑ Δ'` is the hypothesis of every theorem of the `E3A/E3B/E3C` layers.
The function `norm` is *not* part of this table: its id is `E3C.fNormId = 166` (= `E2.fNorm`); the theorems take its
behaviour as a hypothesis (`hnorm`), discharged by `E2.norm_runs_e12` (cost `6200 (s+1)^5`), and `hnsz` by `E2.sz_norm_le`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `plus1`, `List.range'` | 256, 257 | `[y]`, `[lo, n]` | `E3A.plus1_runs`, `rangeP_runs` | `12|y|+6`, `14 n+6` |
| `CT.winPlans` | 264 | `[v, lo, t]` | `E3A.winPlans_runs` | `Q (3 count t - 1) (|out|+1)`, `Q ≥ 1000 (U+1)^2` (output-sensitive) |
| `CT.kidChoices` | 268 | `[v, ks]` | `E3A.kidChoices_runs` | `Q (3 countL ks + 1) (|out|+1)` |
| `CT.wtopPlans` | 293 | `[v, t]` | `E3B.wtopPlans_runs` | `100 P (|out|+1)`, `P ≥ Q (3 count t - 1)` |
| `CT.chainCands` | 295 | `[S, N]` | `E3B.chainCands_runs` | `500 (U+1)^2 · 2^{|S \ N|}` |
| `CT.chainsGo` | 300 | `[cands, fuel, bound, chain]` | `E3B.chainsGo_runs` | `Qc (fuel+1)(2|out|+1)`, `Qc ≥ 1000 (U+1)(|cands|+1)` |
| `CT.allChains` | 301 | `[S, N]` | `E3B.allChains_runs` | `Qc (U+1)(2|out|+2)` |
| `CT.pathSubtree` | 303 | `[v, chain, M]` | `E3B.pathSubtree_runs` | `300 (U+1)^2` |
| `CT.attachPlans` | 307 | `[v, N, t]` | `E3B.attachPlans_runs` | `2 Qc (U+1) (2|allChains|+2)` |
| `CT.introKids` | 324 | `[v, N, S, y, pre, ks]` | `E3C.introKids_runs` | `Q₀ (3 countL ks + 1)` |
| `CT.introPlans` | 325 | `[v, N, t]` | `E3C.introPlans_runs` | `Q₀ (3 count t - 1)` |
| `CT.maxEntry` | 328 | `[c]` | `E3C.maxEntry_runs` | `40 sz c` |
| `CT.introC` | 331 | `[kmax, v, N, t]` | `E3C.introC_runs`, **`E3C.introC_runs_wf`** | `introCCost (U+1) (|B|+kmax+2) = 10^16 (U+1)^15 2^{128 (|B|+kmax+2)^3}` |
| `CT.introC` (packed) | 332 | `[(kmax, v, N, t)]` | `introCUn_runs`, **`introC_embeds`** | `introCCost (sz p + mx p + 1) (|verts t|+kmax+2) + 20` |
-/

end SourceModule69


theorem solution : type_of% @Lax689794Proofs.Fun.E3B.verified_attachPlans_runs := @Lax689794Proofs.Fun.E3B.verified_attachPlans_runs

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
