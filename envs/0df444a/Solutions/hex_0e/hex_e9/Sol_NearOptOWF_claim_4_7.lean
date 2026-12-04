-- Prove2me | solution 1 for NearOptOWF.claim_4_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T14:04:16.239157+00:00
-- url     : https://prove2.me/submissions/de36efca-15cf-4b5e-8b78-e2bcd30e8c45

import Mathlib
import Definitions.hex_21.hex_49.Def_LaconicBarrier_MCircuit
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_6d.hex_11.Def_NearOptOWF_obfPad
import Definitions.hex_bf.hex_b2.Def_NearOptOWF_accepts
import Definitions.hex_99.hex_37.Def_LaconicBarrier_coinAvg
import Definitions.hex_e2.hex_04.Def_NearOptOWF_MIOScheme_IsSubexpIO
import Definitions.hex_84.hex_1a.Def_NearOptOWF_PPRF_IsSubexpPPRF
import Definitions.hex_92.hex_16.Def_NearOptOWF_comp
import Definitions.hex_1b.hex_05.Def_NearOptOWF_famH
import Definitions.hex_52.hex_f6.Def_NearOptOWF_famHprime
import Definitions.hex_3c.hex_42.Def_NearOptOWF_Inverter_IsPPT
import Definitions.hex_bc.hex_4f.Def_NearOptOWF_sampA
import Definitions.hex_e3.hex_94.Def_NearOptOWF_idealDist
import Definitions.hex_5f.hex_ea.Def_HybridXorLift_tvDist
import Definitions.hex_29.hex_18.Def_NearOptOWF_invProb
import Definitions.hex_4f.hex_7b.Def_NearOptOWF_IsPolyLen
import Definitions.hex_4d.hex_e0.Def_NearOptOWF_FunEquiv
import Definitions.hex_dd.hex_fc.Def_LaconicBarrier_RunsWithin
import Definitions.hex_ab.hex_08.Def_LaconicBarrier_PolyTimeOn
universe u

section
namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Formula

/-- The value of one gate on the wire values. -/
def gval (vals : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(vals.getD i false)
  | .and i j => vals.getD i false && vals.getD j false
  | .or i j => vals.getD i false || vals.getD j false

def runG (gs : List Gate) (vals : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [gval vals g]) vals

lemma wires_eq {n : ℕ} (C : MCircuit n) (x : List Bool) : C.wires x = runG C.base.gates x := by
  unfold MCircuit.wires runG
  congr 1

lemma runG_append (gs hs : List Gate) (v : List Bool) : runG (gs ++ hs) v = runG hs (runG gs v) := by
  simp [runG, List.foldl_append]

lemma runG_length (gs : List Gate) (v : List Bool) : (runG gs v).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp [runG]
  | cons g gs ih =>
    have : runG (g :: gs) v = runG gs (v ++ [gval v g]) := rfl
    rw [this, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma runG_prefix (gs : List Gate) (v : List Bool) : v <+: runG gs v := by
  induction gs generalizing v with
  | nil => simp [runG]
  | cons g gs ih =>
    have : runG (g :: gs) v = runG gs (v ++ [gval v g]) := rfl
    rw [this]
    exact (List.prefix_append _ _).trans (ih _)

lemma runG_getD_lt (gs : List Gate) (v : List Bool) (i : ℕ) (h : i < v.length) :
    (runG gs v).getD i false = v.getD i false := by
  obtain ⟨t, ht⟩ := runG_prefix gs v
  rw [← ht, List.getD_append _ _ _ _ h]

/-- Well-formedness relative to `n` inputs: gate `g` reads only wires `< n + g`. -/
def WF (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (g : ℕ) (hg : g < gs.length), ∀ i ∈ (gs[g]).refs, i < n + g

lemma WF_nil (n : ℕ) : WF n [] := by
  intro g hg; simp at hg

lemma WF_snoc {n : ℕ} {gs : List Gate} (h : WF n gs) (g : Gate)
    (hg : ∀ i ∈ g.refs, i < n + gs.length) : WF n (gs ++ [g]) := by
  intro k hk i hi
  by_cases hk' : k < gs.length
  · rw [List.getElem_append_left hk'] at hi
    exact h k hk' i hi
  · have : k = gs.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
    subst this
    simp at hi
    exact hg i hi

inductive Fm where
  | var (i : ℕ)
  | tru
  | neg (a : Fm)
  | conj (a b : Fm)
  | disj (a b : Fm)

def Fm.ev (x : List Bool) : Fm → Bool
  | .var i => x.getD i false
  | .tru => true
  | .neg a => !(a.ev x)
  | .conj a b => a.ev x && b.ev x
  | .disj a b => a.ev x || b.ev x

def Fm.sz : Fm → ℕ
  | .var _ => 1
  | .tru => 1
  | .neg a => a.sz + 1
  | .conj a b => a.sz + b.sz + 1
  | .disj a b => a.sz + b.sz + 1

def Fm.Below (n : ℕ) : Fm → Prop
  | .var i => i < n
  | .tru => True
  | .neg a => a.Below n
  | .conj a b => a.Below n ∧ b.Below n
  | .disj a b => a.Below n ∧ b.Below n

/-- Append to `gs` the gates computing the formula; return the new gate list and the output wire. -/
def Fm.comp (n : ℕ) : Fm → List Gate → List Gate × ℕ
  | .var i, gs => (gs ++ [.or i i], n + gs.length)
  | .tru, gs => (gs ++ [.const true], n + gs.length)
  | .neg a, gs =>
      let r := a.comp n gs
      (r.1 ++ [.not r.2], n + r.1.length)
  | .conj a b, gs =>
      let r := a.comp n gs
      let s := b.comp n r.1
      (s.1 ++ [.and r.2 s.2], n + s.1.length)
  | .disj a b, gs =>
      let r := a.comp n gs
      let s := b.comp n r.1
      (s.1 ++ [.or r.2 s.2], n + s.1.length)

lemma step_spec (gs1 : List Gate) (g : Gate) (x : List Bool) (n : ℕ) (hx : x.length = n) :
    (runG (gs1 ++ [g]) x).getD (n + gs1.length) false = gval (runG gs1 x) g := by
  rw [runG_append]
  have : runG [g] (runG gs1 x) = runG gs1 x ++ [gval (runG gs1 x) g] := rfl
  rw [this, List.getD_append_right _ _ _ _ (by rw [runG_length]; omega)]
  rw [runG_length, hx]
  simp

lemma comp_spec (n : ℕ) (x : List Bool) (hx : x.length = n) (f : Fm) :
    ∀ gs : List Gate, WF n gs → f.Below n →
      WF n (f.comp n gs).1 ∧ gs <+: (f.comp n gs).1 ∧
      (f.comp n gs).1.length = gs.length + f.sz ∧
      (f.comp n gs).2 < n + (f.comp n gs).1.length ∧
      (runG (f.comp n gs).1 x).getD (f.comp n gs).2 false = f.ev x := by
  induction f with
  | var i =>
    intro gs hgs hb
    simp only [Fm.Below] at hb
    refine ⟨WF_snoc hgs _ (by simp [Gate.refs]; omega), List.prefix_append _ _, by simp [Fm.comp, Fm.sz],
      by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, Bool.or_self, Fm.ev]
    exact runG_getD_lt _ _ _ (by omega)
  | tru =>
    intro gs hgs _
    refine ⟨WF_snoc hgs _ (by simp [Gate.refs]), List.prefix_append _ _, by simp [Fm.comp, Fm.sz],
      by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    rfl
  | neg a iha =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb
    refine ⟨WF_snoc h1 _ (by simpa [Gate.refs] using h4), h2.trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, h3, Nat.add_assoc], by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, h5, Fm.ev]
  | conj a b iha ihb =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ihb _ h1 hb.2
    have hlt : (a.comp n gs).2 < n + (b.comp n (a.comp n gs).1).1.length := by
      have := k2.length_le; omega
    have hkeep : (runG (b.comp n (a.comp n gs).1).1 x).getD (a.comp n gs).2 false = a.ev x := by
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length]; omega)]
      exact h5
    refine ⟨WF_snoc k1 _ (by simp [Gate.refs]; exact ⟨hlt, k4⟩),
      (h2.trans k2).trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, k3, h3]; omega, by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, hkeep, k5, Fm.ev]
  | disj a b iha ihb =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ihb _ h1 hb.2
    have hlt : (a.comp n gs).2 < n + (b.comp n (a.comp n gs).1).1.length := by
      have := k2.length_le; omega
    have hkeep : (runG (b.comp n (a.comp n gs).1).1 x).getD (a.comp n gs).2 false = a.ev x := by
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length]; omega)]
      exact h5
    refine ⟨WF_snoc k1 _ (by simp [Gate.refs]; exact ⟨hlt, k4⟩),
      (h2.trans k2).trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, k3, h3]; omega, by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, hkeep, k5, Fm.ev]

/-- Big conjunction. -/
def conjL : List Fm → Fm
  | [] => .tru
  | f :: fs => .conj f (conjL fs)

lemma conjL_ev (x : List Bool) (l : List Fm) : (conjL l).ev x = true ↔ ∀ f ∈ l, f.ev x = true := by
  induction l with
  | nil => simp [conjL, Fm.ev]
  | cons a l ih => simp [conjL, Fm.ev, ih]

lemma conjL_below (n : ℕ) (l : List Fm) (h : ∀ f ∈ l, f.Below n) : (conjL l).Below n := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a (by simp), ih (fun f hf => h f (by simp [hf]))⟩

lemma conjL_sz (l : List Fm) (B : ℕ) (h : ∀ f ∈ l, f.sz ≤ B) : (conjL l).sz ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [conjL, Fm.sz]
  | cons a l ih =>
    simp only [conjL, Fm.sz, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun f hf => h f (by simp [hf]))
    rw [Nat.add_mul]
    omega

end Dev.Formula
end NearOptOWF
end

section
/-!
# A time-bounded oracle machine (empty oracle) is simulated by a polynomial-size circuit

The `P ⊆ P/poly` construction (Arora–Barak, Theorem 6.6): one layer of gates per time step over a
window of tape cells, for both tapes.
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Compiler
open Dev.Formula

/-! ## Formula helpers -/

def fls : Fm := .neg .tru

@[simp] lemma fls_ev (x : List Bool) : fls.ev x = false := rfl
@[simp] lemma fls_sz : fls.sz = 2 := rfl
lemma fls_below (n : ℕ) : fls.Below n := trivial

def lit (P : Prop) [Decidable P] : Fm := if P then .tru else fls

@[simp] lemma lit_ev (P : Prop) [Decidable P] (x : List Bool) : (lit P).ev x = decide P := by
  unfold lit; split <;> simp [Fm.ev, *]

lemma lit_sz (P : Prop) [Decidable P] : (lit P).sz ≤ 2 := by
  unfold lit; split <;> simp [Fm.sz]

lemma lit_below (n : ℕ) (P : Prop) [Decidable P] : (lit P).Below n := by
  unfold lit; split
  · trivial
  · exact fls_below n

def disjL : List Fm → Fm
  | [] => fls
  | f :: fs => .disj f (disjL fs)

lemma disjL_ev (x : List Bool) (l : List Fm) :
    (disjL l).ev x = true ↔ ∃ f ∈ l, f.ev x = true := by
  induction l with
  | nil => simp [disjL]
  | cons a l ih => simp [disjL, Fm.ev, ih]

lemma disjL_below (n : ℕ) (l : List Fm) (h : ∀ f ∈ l, f.Below n) : (disjL l).Below n := by
  induction l with
  | nil => exact fls_below n
  | cons a l ih => exact ⟨h a (by simp), ih (fun f hf => h f (by simp [hf]))⟩

lemma disjL_sz (l : List Fm) (B : ℕ) (h : ∀ f ∈ l, f.sz ≤ B) :
    (disjL l).sz ≤ l.length * (B + 1) + 2 := by
  induction l with
  | nil => simp [disjL]
  | cons a l ih =>
    simp only [disjL, Fm.sz, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun f hf => h f (by simp [hf]))
    rw [Nat.add_mul]
    omega

noncomputable def bigOr {α : Type} [Fintype α] (f : α → Fm) : Fm :=
  disjL (Finset.univ.toList.map f)

lemma bigOr_ev {α : Type} [Fintype α] (f : α → Fm) (x : List Bool) :
    (bigOr f).ev x = true ↔ ∃ a, (f a).ev x = true := by
  simp [bigOr, disjL_ev]

lemma bigOr_below {α : Type} [Fintype α] (n : ℕ) (f : α → Fm) (h : ∀ a, (f a).Below n) :
    (bigOr f).Below n := by
  apply disjL_below
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨a, _, rfl⟩ := hg
  exact h a

lemma bigOr_sz {α : Type} [Fintype α] (f : α → Fm) (B : ℕ) (h : ∀ a, (f a).sz ≤ B) :
    (bigOr f).sz ≤ Fintype.card α * (B + 1) + 2 := by
  have := disjL_sz (Finset.univ.toList.map f) B (by
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨a, _, rfl⟩ := hg
    exact h a)
  simpa [bigOr] using this

/-! ## Appending a layer of gates -/

lemma WF_append {n : ℕ} {gs hs : List Gate} (h1 : WF n gs) (h2 : WF (n + gs.length) hs) :
    WF n (gs ++ hs) := by
  intro g hg i hi
  by_cases h : g < gs.length
  · rw [List.getElem_append_left h] at hi
    exact h1 g h i hi
  · rw [List.getElem_append_right (by omega)] at hi
    have := h2 (g - gs.length) (by simp at hg; omega) i hi
    omega

lemma compile_list (m : ℕ) (fs : List Fm) (hfs : ∀ f ∈ fs, f.Below m) :
    ∀ gs : List Gate, WF m gs →
      ∃ hs : List Gate, ∃ os : List ℕ, WF m hs ∧ gs <+: hs ∧
        hs.length = gs.length + (fs.map Fm.sz).sum ∧ os.length = fs.length ∧
        (∀ o ∈ os, o < m + hs.length) ∧
        ∀ x : List Bool, x.length = m →
          os.map (fun o => (runG hs x).getD o false) = fs.map (fun f => f.ev x) := by
  induction fs with
  | nil =>
    intro gs hgs
    exact ⟨gs, [], hgs, List.prefix_refl _, by simp, rfl, by simp, by simp⟩
  | cons f fs ih =>
    intro gs hgs
    have hb : f.Below m := hfs f (by simp)
    have c0 := comp_spec m (List.replicate m false) (by simp) f gs hgs hb
    obtain ⟨hs, os, k1, k2, k3, k4, k5, k6⟩ :=
      ih (fun g hg => hfs g (by simp [hg])) (f.comp m gs).1 c0.1
    have hlt : (f.comp m gs).2 < m + hs.length := by
      have := k2.length_le
      have := c0.2.2.2.1
      omega
    refine ⟨hs, (f.comp m gs).2 :: os, k1, c0.2.1.trans k2, ?_, by simp [k4], ?_, ?_⟩
    · rw [k3, c0.2.2.1]; simp [Nat.add_assoc]
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hlt
      · exact k5 o ho
    · intro x hx
      have c := comp_spec m x hx f gs hgs hb
      simp only [List.map_cons]
      rw [k6 x hx]
      congr 1
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length, hx]; exact c.2.2.2.1)]
      exact c.2.2.2.2

/-- Appending to `gs` a layer that computes the family `fs` of formulas in the wires of `gs`. -/
lemma layer {κ : Type} [Fintype κ] (n : ℕ) (gs : List Gate) (hgs : WF n gs) (fs : κ → Fm)
    (hfs : ∀ k, (fs k).Below (n + gs.length)) (B : ℕ) (hB : ∀ k, (fs k).sz ≤ B) :
    ∃ gs' : List Gate, ∃ w : κ → ℕ, WF n gs' ∧
      gs'.length ≤ gs.length + Fintype.card κ * B ∧
      (∀ k, w k < n + gs'.length) ∧
      ∀ x : List Bool, x.length = n → ∀ k, (runG gs' x).getD (w k) false = (fs k).ev (runG gs x) := by
  classical
  set e := Fintype.equivFin κ with he
  set l : List Fm := List.ofFn (fun i => fs (e.symm i)) with hl
  have hlb : ∀ f ∈ l, f.Below (n + gs.length) := by
    intro f hf
    rw [hl, List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    exact hfs _
  obtain ⟨hs, os, k1, _, k3, k4, k5, k6⟩ := compile_list (n + gs.length) l hlb [] (WF_nil _)
  have hol : os.length = Fintype.card κ := by rw [k4, hl, List.length_ofFn]
  have hsum : (l.map Fm.sz).sum ≤ Fintype.card κ * B := by
    have := List.sum_le_card_nsmul (l.map Fm.sz) B (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨f, hf, rfl⟩ := ha
      rw [hl, List.mem_ofFn] at hf
      obtain ⟨i, rfl⟩ := hf
      exact hB _)
    simpa [hl] using this
  refine ⟨gs ++ hs, fun k => os[(e k).val]'(by rw [hol]; exact (e k).isLt),
    WF_append hgs k1, ?_, ?_, ?_⟩
  · simp only [List.length_append, k3, List.length_nil]; omega
  · intro k
    have := k5 _ (List.getElem_mem (l := os) (n := (e k).val) (by rw [hol]; exact (e k).isLt))
    simp only [List.length_append]; omega
  · intro x hx k
    have hx' : (runG gs x).length = n + gs.length := by rw [runG_length, hx]
    have h := k6 _ hx'
    rw [runG_append]
    have hi : (e k).val < os.length := by rw [hol]; exact (e k).isLt
    have h' := congrArg (fun L => L[(e k).val]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h'
    have hk : l[(e k).val]? = some (fs k) := by
      rw [hl, List.getElem?_ofFn]
      simp [(e k).isLt]
    rw [hk] at h'
    simpa using h'

/-! ## The flat description of configurations -/

structure ACfg (M : OracleTM) where
  q : M.Q
  h : Bool → ℤ
  f : Bool → ℤ → Option M.Γ

def mv : CookPvsNP.Move → Fin 3
  | .left => 0
  | .right => 2

/-- New state and, for each tape (`false` work, `true` query), written symbol and move. -/
def trans (M : OracleTM) (q : M.Q) (a b : Option M.Γ) : M.Q × (Bool → Option M.Γ × Fin 3) :=
  if q = M.qaccept ∨ q = M.qreject then (q, fun τ => (cond τ b a, 1))
  else if q = M.qquery then (M.qno, fun τ => (cond τ b a, 1))
  else
    let r := M.δ q a b
    (r.1, fun τ => cond τ (r.2.2.1, mv r.2.2.2) (r.2.1.1, mv r.2.1.2))

def cur {M : OracleTM} (c : ACfg M) : M.Q × (Bool → Option M.Γ × Fin 3) :=
  trans M c.q (c.f false (c.h false)) (c.f true (c.h true))

def astep {M : OracleTM} (c : ACfg M) : ACfg M where
  q := (cur c).1
  h := fun τ => c.h τ + (((cur c).2 τ).2.val : ℤ) - 1
  f := fun τ => Function.update (c.f τ) (c.h τ) ((cur c).2 τ).1

structure Rep {Γ : Type} (t : Tape Γ) (h : ℤ) (f : ℤ → Option Γ) : Prop where
  hd : t.head = f h
  lf : ∀ k : ℕ, t.left.getD k none = f (h - 1 - k)
  rt : ∀ k : ℕ, t.right.getD k none = f (h + 1 + k)

lemma rep_stay {Γ : Type} {t : Tape Γ} {h : ℤ} {f : ℤ → Option Γ} (r : Rep t h f) (d : Fin 3)
    (hd : d = 1) : Rep t (h + (d.val : ℤ) - 1) (Function.update f h t.head) := by
  subst hd
  have e1 : h + ((1 : Fin 3).val : ℤ) - 1 = h := by simp
  have e2 : Function.update f h t.head = f := by rw [r.hd, Function.update_eq_self]
  rw [e1, e2]; exact r

lemma rep_move {Γ : Type} {t : Tape Γ} {h : ℤ} {f : ℤ → Option Γ} (r : Rep t h f)
    (s : Option Γ) (m : CookPvsNP.Move) :
    Rep (t.move s m) (h + ((mv m).val : ℤ) - 1) (Function.update f h s) := by
  cases m with
  | right =>
    have e : h + ((mv .right).val : ℤ) - 1 = h + 1 := by
      have : (mv .right).val = 2 := rfl
      rw [this]; push_cast; ring
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · show t.right.headD none = _
      rw [Function.update_of_ne (by omega)]
      have := r.rt 0
      simp only [Nat.cast_zero, add_zero] at this
      rw [← this]
      cases t.right <;> rfl
    · intro k
      show (s :: t.left).getD k none = _
      cases k with
      | zero => simp
      | succ k =>
        rw [List.getD_cons_succ, r.lf, Function.update_of_ne (by omega)]
        congr 1; push_cast; ring
    · intro k
      show t.right.tail.getD k none = _
      have : t.right.tail.getD k none = t.right.getD (k + 1) none := by
        cases t.right <;> simp
      rw [this, r.rt, Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
  | left =>
    have e : h + ((mv .left).val : ℤ) - 1 = h - 1 := by
      have : (mv .left).val = 0 := rfl
      rw [this]; push_cast; ring
    rw [e]
    have key : (t.move s .left).head = t.left.getD 0 none ∧
        (∀ k, (t.move s .left).left.getD k none = t.left.getD (k + 1) none) ∧
        (t.move s .left).right = s :: t.right := by
      obtain ⟨l, a, rr⟩ := t
      cases l <;> simp [Tape.move]
    refine ⟨?_, ?_, ?_⟩
    · rw [key.1, r.lf, Function.update_of_ne (by omega)]
      simp
    · intro k
      rw [key.2.1, r.lf, Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
    · intro k
      rw [key.2.2]
      cases k with
      | zero => simp
      | succ k =>
        rw [List.getD_cons_succ, r.rt, Function.update_of_ne (by omega)]
        congr 1; push_cast; ring

structure Sim {M : OracleTM} (c : M.Cfg) (a : ACfg M) : Prop where
  st : c.state = a.q
  wk : Rep c.work (a.h false) (a.f false)
  qu : Rep c.query (a.h true) (a.f true)

lemma sim_step (M : OracleTM) (c : M.Cfg) (a : ACfg M) (s : Sim c a) :
    Sim (M.step ∅ c) (astep a) := by
  have hw : c.work.head = a.f false (a.h false) := s.wk.hd
  have hq : c.query.head = a.f true (a.h true) := s.qu.hd
  have hcur : cur a = trans M c.state c.work.head c.query.head := by
    unfold cur; rw [s.st, hw, hq]
  have stay : ∀ q' : M.Q, cur a = (q', fun τ => (cond τ c.query.head c.work.head, 1)) →
      Sim { c with state := q' } (astep a) := by
    intro q' h
    refine ⟨?_, ?_, ?_⟩
    · simp [astep, h]
    · simpa only [astep, h, cond_false] using rep_stay s.wk 1 rfl
    · simpa only [astep, h, cond_true] using rep_stay s.qu 1 rfl
  unfold OracleTM.step
  split_ifs with h1 h2 h3
  · exact stay c.state (by rw [hcur]; unfold trans; rw [if_pos h1])
  · exact absurd h3 (Set.notMem_empty _)
  · exact stay M.qno (by rw [hcur]; unfold trans; rw [if_neg h1, if_pos h2])
  · have h : cur a = ((M.δ c.state c.work.head c.query.head).1, fun τ =>
        cond τ ((M.δ c.state c.work.head c.query.head).2.2.1,
            mv (M.δ c.state c.work.head c.query.head).2.2.2)
          ((M.δ c.state c.work.head c.query.head).2.1.1,
            mv (M.δ c.state c.work.head c.query.head).2.1.2)) := by
      rw [hcur]; unfold trans; rw [if_neg h1, if_neg h2]
    refine ⟨?_, ?_, ?_⟩
    · simp [astep, h]
    · simpa only [astep, h, cond_false] using rep_move s.wk _ _
    · simpa only [astep, h, cond_true] using rep_move s.qu _ _

lemma sim_iter (M : OracleTM) (c : M.Cfg) (a : ACfg M) (s : Sim c a) (t : ℕ) :
    Sim (M.run ∅ t c) (astep^[t] a) := by
  unfold OracleTM.run
  induction t with
  | zero => exact s
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sim_step M _ _ ih

/-! ## Initial configuration -/

def initTape (M : OracleTM) (e : List (Option Bool)) (z : ℤ) : Option M.Γ :=
  if 0 ≤ z then (e.map (fun s => some (M.ι s))).getD z.toNat none else none

def ainit (M : OracleTM) (e : List (Option Bool)) : ACfg M where
  q := M.q₀
  h := fun _ => 0
  f := fun τ z => cond τ none (initTape M e z)

lemma sim_init (M : OracleTM) (e : List (Option Bool)) : Sim (M.init e) (ainit M e) := by
  refine ⟨rfl, ?_, ?_⟩
  · set l := e.map (fun s => some (M.ι s)) with hl
    refine ⟨?_, ?_, ?_⟩
    · show l.headD none = initTape M e 0
      unfold initTape
      rw [if_pos le_rfl, ← hl]
      cases l <;> rfl
    · intro k
      show ([] : List (Option M.Γ)).getD k none = initTape M e (0 - 1 - k)
      unfold initTape
      rw [if_neg (by omega)]
      simp
    · intro k
      show l.tail.getD k none = initTape M e (0 + 1 + k)
      unfold initTape
      have : (0 + 1 + (k : ℤ)).toNat = k + 1 := by omega
      rw [if_pos (by omega), this, ← hl]
      cases l <;> simp
  · exact ⟨rfl, fun k => by simp [OracleTM.init, ainit], fun k => by simp [OracleTM.init, ainit]⟩

structure Inv {M : OracleTM} (N t : ℕ) (a : ACfg M) : Prop where
  lo : ∀ τ, -(t : ℤ) ≤ a.h τ
  hi : ∀ τ, a.h τ ≤ t
  supp : ∀ τ z, a.f τ z ≠ none → -(t : ℤ) ≤ z ∧ z ≤ (N : ℤ) + t

lemma inv_init (M : OracleTM) (N : ℕ) (e : List (Option Bool)) (he : e.length ≤ N) :
    Inv N 0 (ainit M e) := by
  refine ⟨fun _ => by simp [ainit], fun _ => by simp [ainit], ?_⟩
  intro τ z hz
  cases τ
  · simp only [ainit, cond_false, initTape] at hz
    split_ifs at hz with h0
    · by_cases hlt : z.toNat < e.length
      · omega
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hlt)] at hz
        exact absurd rfl hz
    · exact absurd rfl hz
  · exact absurd rfl hz

lemma inv_step {M : OracleTM} {N t : ℕ} {a : ACfg M} (i : Inv N t a) : Inv N (t + 1) (astep a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    have := i.lo τ
    simp only [astep]
    push_cast
    omega
  · intro τ
    have := i.hi τ
    have := ((cur a).2 τ).2.isLt
    simp only [astep]
    push_cast
    omega
  · intro τ z hz
    simp only [astep] at hz
    by_cases h : z = a.h τ
    · have := i.lo τ
      have := i.hi τ
      push_cast
      omega
    · rw [Function.update_of_ne h] at hz
      have := i.supp τ z hz
      push_cast
      omega

lemma inv_iter (M : OracleTM) (N : ℕ) (e : List (Option Bool)) (he : e.length ≤ N) (t : ℕ) :
    Inv N t (astep^[t] (ainit M e)) := by
  induction t with
  | zero => exact inv_init M N e he
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step ih

/-! ## Wires of one time layer -/

section Layers
variable (M : OracleTM) (N T : ℕ)

/-- Width of the window of tape cells. -/
abbrev Wd : ℕ := N + 2 * T + 3

/-- The tape position of window cell `p`. -/
def pos (p : Fin (Wd N T)) : ℤ := (p.val : ℤ) - (T + 1)

lemma exists_pos (z : ℤ) (h1 : -((T : ℤ) + 1) ≤ z) (h2 : z ≤ (N : ℤ) + T + 1) :
    ∃ p : Fin (Wd N T), pos N T p = z := by
  refine ⟨⟨(z + (T + 1)).toNat, by unfold Wd; omega⟩, ?_⟩
  unfold pos
  simp only
  omega

/-- Names of the wires of a layer: the state, and per tape and cell the head flag (`none`) and the
symbol indicators (`some s`). -/
abbrev Key : Type := M.Q ⊕ (Bool × Fin (Wd N T) × Option (Option M.Γ))

def val (a : ACfg M) : Key M N T → Bool
  | .inl q => decide (a.q = q)
  | .inr (τ, p, none) => decide (a.h τ = pos N T p)
  | .inr (τ, p, some s) => decide (a.f τ (pos N T p) = s)

variable (w : Key M N T → ℕ)

noncomputable def Hd (τ : Bool) (z : ℤ) : Fm :=
  bigOr (fun p : Fin (Wd N T) => if pos N T p = z then .var (w (.inr (τ, p, none))) else fls)

noncomputable def scan (τ : Bool) (s : Option M.Γ) : Fm :=
  bigOr (fun p : Fin (Wd N T) =>
    .conj (.var (w (.inr (τ, p, none)))) (.var (w (.inr (τ, p, some s)))))

noncomputable def T3 (x : M.Q × Option M.Γ × Option M.Γ) : Fm :=
  .conj (.var (w (.inl x.1))) (.conj (scan M N T w false x.2.1) (scan M N T w true x.2.2))

noncomputable def sel (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] : Fm :=
  bigOr (fun x : M.Q × Option M.Γ × Option M.Γ =>
    if P (trans M x.1 x.2.1 x.2.2) then T3 M N T w x else fls)

noncomputable def nextF : Key M N T → Fm
  | .inl q => sel M N T w (fun r => r.1 = q)
  | .inr (τ, p, none) =>
      .disj (.conj (Hd M N T w τ (pos N T p - 1)) (sel M N T w (fun r => (r.2 τ).2 = 2)))
        (.disj (.conj (Hd M N T w τ (pos N T p)) (sel M N T w (fun r => (r.2 τ).2 = 1)))
          (.conj (Hd M N T w τ (pos N T p + 1)) (sel M N T w (fun r => (r.2 τ).2 = 0))))
  | .inr (τ, p, some s) =>
      .disj (.conj (Hd M N T w τ (pos N T p)) (sel M N T w (fun r => (r.2 τ).1 = s)))
        (.conj (.neg (Hd M N T w τ (pos N T p))) (.var (w (.inr (τ, p, some s)))))

variable (a : ACfg M) (x : List Bool)

lemma Hd_ev (hw : ∀ k, x.getD (w k) false = val M N T a k) (τ : Bool) (z : ℤ)
    (h1 : -((T : ℤ) + 1) ≤ a.h τ) (h2 : a.h τ ≤ (N : ℤ) + T + 1) :
    (Hd M N T w τ z).ev x = decide (a.h τ = z) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Hd, bigOr_ev]
  constructor
  · rintro ⟨p, hp⟩
    split_ifs at hp with h
    · simp only [Fm.ev, hw, val, decide_eq_true_iff] at hp
      exact hp.trans h
    · simp at hp
  · intro h
    obtain ⟨p, hp⟩ := exists_pos N T _ h1 h2
    refine ⟨p, ?_⟩
    rw [if_pos (hp.trans h)]
    simp only [Fm.ev, hw, val, hp, decide_true]

lemma scan_ev (hw : ∀ k, x.getD (w k) false = val M N T a k) (τ : Bool) (s : Option M.Γ)
    (h1 : -((T : ℤ) + 1) ≤ a.h τ) (h2 : a.h τ ≤ (N : ℤ) + T + 1) :
    (scan M N T w τ s).ev x = decide (a.f τ (a.h τ) = s) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, scan, bigOr_ev]
  simp only [Fm.ev, hw, val, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨p, hp, hs⟩
    rw [hp]; exact hs
  · intro h
    obtain ⟨p, hp⟩ := exists_pos N T _ h1 h2
    exact ⟨p, hp.symm, by rw [hp]; exact h⟩

lemma sel_ev (hw : ∀ k, x.getD (w k) false = val M N T a k)
    (hh : ∀ τ, -((T : ℤ) + 1) ≤ a.h τ ∧ a.h τ ≤ (N : ℤ) + T + 1)
    (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] :
    (sel M N T w P).ev x = decide (P (cur a)) := by
  have key : ∀ y : M.Q × Option M.Γ × Option M.Γ, (T3 M N T w y).ev x = true ↔
      y = (a.q, a.f false (a.h false), a.f true (a.h true)) := by
    intro y
    obtain ⟨q, s, t⟩ := y
    simp only [T3, Fm.ev, scan_ev M N T w a x hw _ _ (hh _).1 (hh _).2, hw, val,
      Bool.and_eq_true, decide_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sel, bigOr_ev]
  constructor
  · rintro ⟨y, hy⟩
    split_ifs at hy with h
    · rw [key] at hy
      subst hy
      exact h
    · simp at hy
  · intro h
    refine ⟨(a.q, a.f false (a.h false), a.f true (a.h true)), ?_⟩
    simp only
    rw [if_pos (by exact h), key]

lemma nextF_ev (hw : ∀ k, x.getD (w k) false = val M N T a k)
    (hh : ∀ τ, -((T : ℤ) + 1) ≤ a.h τ ∧ a.h τ ≤ (N : ℤ) + T + 1) (k : Key M N T) :
    (nextF M N T w k).ev x = val M N T (astep a) k := by
  have hH : ∀ τ z, (Hd M N T w τ z).ev x = decide (a.h τ = z) :=
    fun τ z => Hd_ev M N T w a x hw τ z (hh τ).1 (hh τ).2
  have hS := fun (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] =>
    sel_ev M N T w a x hw hh P
  rcases k with q | ⟨τ, p, _ | s⟩
  · show (sel M N T w (fun r => r.1 = q)).ev x = decide ((astep a).q = q)
    rw [hS]
    exact decide_eq_decide.2 Iff.rfl
  · show _ = decide ((astep a).h τ = pos N T p)
    simp only [nextF, Fm.ev, hH, hS]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    have key : ∀ d : Fin 3, (a.h τ + (d.val : ℤ) - 1 = pos N T p) ↔
        (a.h τ = pos N T p - 1 ∧ d = 2) ∨ (a.h τ = pos N T p ∧ d = 1) ∨
          (a.h τ = pos N T p + 1 ∧ d = 0) := by
      intro d
      have h3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases h3 with rfl | rfl | rfl <;> simp <;> omega
    exact (key ((cur a).2 τ).2).symm
  · show _ = decide ((astep a).f τ (pos N T p) = s)
    simp only [nextF, Fm.ev, hH, hS, hw, val]
    by_cases h : a.h τ = pos N T p
    · have e : (astep a).f τ (pos N T p) = ((cur a).2 τ).1 := by
        show Function.update (a.f τ) (a.h τ) ((cur a).2 τ).1 (pos N T p) = _
        rw [← h, Function.update_self]
      simp [e, h]
    · have e : (astep a).f τ (pos N T p) = a.f τ (pos N T p) :=
        Function.update_of_ne (Ne.symm h) _ _
      simp [e, h]

lemma Hd_below (n : ℕ) (hn : ∀ k, w k < n) (τ : Bool) (z : ℤ) : (Hd M N T w τ z).Below n := by
  apply bigOr_below
  intro p
  split_ifs
  · exact hn _
  · exact fls_below n

lemma scan_below (n : ℕ) (hn : ∀ k, w k < n) (τ : Bool) (s : Option M.Γ) :
    (scan M N T w τ s).Below n :=
  bigOr_below _ _ (fun _ => ⟨hn _, hn _⟩)

lemma sel_below (n : ℕ) (hn : ∀ k, w k < n)
    (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] :
    (sel M N T w P).Below n := by
  apply bigOr_below
  intro y
  split_ifs
  · exact ⟨hn _, scan_below M N T w n hn _ _, scan_below M N T w n hn _ _⟩
  · exact fls_below n

lemma nextF_below (n : ℕ) (hn : ∀ k, w k < n) (k : Key M N T) : (nextF M N T w k).Below n := by
  have hH := Hd_below M N T w n hn
  have hS := fun (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] =>
    sel_below M N T w n hn P
  rcases k with q | ⟨τ, p, _ | s⟩
  · exact sel_below M N T w n hn (fun r => r.1 = q)
  · exact ⟨⟨hH _ _, hS _⟩, ⟨hH _ _, hS _⟩, ⟨hH _ _, hS _⟩⟩
  · exact ⟨⟨hH _ _, hS _⟩, hH _ _, hn _⟩

lemma Hd_sz (τ : Bool) (z : ℤ) : (Hd M N T w τ z).sz ≤ 3 * Wd N T + 2 := by
  have := bigOr_sz (fun p : Fin (Wd N T) =>
    if pos N T p = z then Fm.var (w (.inr (τ, p, none))) else fls) 2 (by
      intro p; split_ifs <;> simp [Fm.sz])
  rw [Fintype.card_fin] at this
  unfold Hd
  omega

lemma scan_sz (τ : Bool) (s : Option M.Γ) : (scan M N T w τ s).sz ≤ 4 * Wd N T + 2 := by
  have := bigOr_sz (fun p : Fin (Wd N T) =>
    Fm.conj (.var (w (.inr (τ, p, none)))) (.var (w (.inr (τ, p, some s))))) 3 (by
      intro p; simp [Fm.sz])
  rw [Fintype.card_fin] at this
  unfold scan
  omega

/-- The number of (state, work symbol, query symbol) triples. -/
abbrev Kt : ℕ := Fintype.card (M.Q × Option M.Γ × Option M.Γ)

lemma sel_sz (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] :
    (sel M N T w P).sz ≤ Kt M * (8 * Wd N T + 8) + 2 := by
  have := bigOr_sz (fun x : M.Q × Option M.Γ × Option M.Γ =>
    if P (trans M x.1 x.2.1 x.2.2) then T3 M N T w x else fls) (8 * Wd N T + 7) (by
      intro y
      split_ifs
      · have h1 := scan_sz M N T w false y.2.1
        have h2 := scan_sz M N T w true y.2.2
        simp only [T3, Fm.sz]
        omega
      · simp)
  exact this

/-- Per-formula size bound of a time layer, divided by the width. -/
abbrev Aconst : ℕ := 100 * (Kt M + 1)

lemma nextF_sz (k : Key M N T) : (nextF M N T w k).sz ≤ Aconst M * Wd N T := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hH := Hd_sz M N T w
  have hS := fun (P : M.Q × (Bool → Option M.Γ × Fin 3) → Prop) [DecidablePred P] =>
    sel_sz M N T w P
  have hSb : Kt M * (8 * Wd N T + 8) + 2 ≤ 11 * (Kt M * Wd N T) + 2 := by
    have : Kt M * (8 * Wd N T + 8) ≤ Kt M * (11 * Wd N T) := Nat.mul_le_mul_left _ (by omega)
    rw [show 11 * (Kt M * Wd N T) = Kt M * (11 * Wd N T) by ring]
    omega
  have hA : Aconst M * Wd N T = 100 * (Kt M * Wd N T) + 100 * Wd N T := by
    unfold Aconst; ring
  rw [hA]
  rcases k with q | ⟨τ, p, _ | s⟩
  · have := hS (fun r => r.1 = q)
    simp only [nextF]
    omega
  · have h1 := hH τ (pos N T p - 1)
    have h2 := hH τ (pos N T p)
    have h3 := hH τ (pos N T p + 1)
    have s1 := hS (fun r => (r.2 τ).2 = 2)
    have s2 := hS (fun r => (r.2 τ).2 = 1)
    have s3 := hS (fun r => (r.2 τ).2 = 0)
    simp only [nextF, Fm.sz]
    omega
  · have h2 := hH τ (pos N T p)
    have s1 := hS (fun r => (r.2 τ).1 = s)
    simp only [nextF, Fm.sz]
    omega

/-! ## The initial layer -/

/-- Input bit `i`, read as `false` beyond the input. -/
def inp (i : ℕ) : Fm := if i < N then .var i else fls

lemma inp_ev (i : ℕ) (x : List Bool) (hx : x.length = N) : (inp N i).ev x = x.getD i false := by
  unfold inp
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

lemma inp_below (i : ℕ) : (inp N i).Below N := by
  unfold inp
  split_ifs with h
  · exact h
  · exact fls_below N

lemma inp_sz (i : ℕ) : (inp N i).sz ≤ 2 := by
  unfold inp; split_ifs <;> simp [Fm.sz]

/-- Some input bit at position `≥ i` is set. -/
noncomputable def suff (i : ℕ) : Fm :=
  bigOr (fun k : Fin N => if i ≤ k.val then .var k.val else fls)

lemma suff_ev (i : ℕ) (x : List Bool) :
    (suff N i).ev x = true ↔ ∃ k, k < N ∧ i ≤ k ∧ x.getD k false = true := by
  rw [suff, bigOr_ev]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with h
    · exact ⟨k.val, k.isLt, h, hk⟩
    · simp at hk
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨⟨k, h1⟩, ?_⟩
    simp only
    rw [if_pos h2]
    exact h3

lemma suff_below (i : ℕ) : (suff N i).Below N := by
  apply bigOr_below
  intro k
  split_ifs
  · exact k.isLt
  · exact fls_below N

lemma suff_sz (i : ℕ) : (suff N i).sz ≤ 3 * N + 2 := by
  have := bigOr_sz (fun k : Fin N => if i ≤ k.val then Fm.var k.val else fls) 2 (by
    intro k; split_ifs <;> simp [Fm.sz])
  rw [Fintype.card_fin] at this
  unfold suff
  omega

/-- Work-tape cell `j ≥ 0` holds the non-blank symbol `g` initially. -/
noncomputable def symF (j : ℕ) (g : M.Γ) : Fm :=
  .conj (suff N (2 * j + 3))
    (.disj (.conj (inp N (2 * j)) (.conj (inp N (2 * j + 1)) (lit (M.ι (some true) = g))))
      (.disj (.conj (inp N (2 * j)) (.conj (.neg (inp N (2 * j + 1))) (lit (M.ι (some false) = g))))
        (.conj (.neg (inp N (2 * j))) (lit (M.ι none = g)))))

noncomputable def cellF (j : ℕ) : Option M.Γ → Fm
  | none => .neg (suff N (2 * j + 3))
  | some g => symF M N j g

noncomputable def initF : Key M N T → Fm
  | .inl q => lit (M.q₀ = q)
  | .inr (_, p, none) => lit ((0 : ℤ) = pos N T p)
  | .inr (true, _, some s) => lit (none = s)
  | .inr (false, p, some s) =>
      if 0 ≤ pos N T p then cellF M N (pos N T p).toNat s else lit (none = s)

lemma cellF_below (j : ℕ) (s : Option M.Γ) : (cellF M N j s).Below N := by
  cases s with
  | none => exact suff_below N _
  | some g =>
    have hi := inp_below N
    exact ⟨suff_below N _, ⟨hi _, hi _, lit_below _ _⟩, ⟨hi _, hi _, lit_below _ _⟩,
      hi (2 * j), lit_below _ _⟩

lemma initF_below (k : Key M N T) : (initF M N T k).Below N := by
  rcases k with q | ⟨τ, p, _ | s⟩
  · exact lit_below _ _
  · exact lit_below _ _
  · cases τ
    · simp only [initF]
      split_ifs
      · exact cellF_below M N _ _
      · exact lit_below _ _
    · exact lit_below _ _

lemma initF_sz (k : Key M N T) : (initF M N T k).sz ≤ Aconst M * Wd N T := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hNW : N ≤ Wd N T := by unfold Wd; omega
  have hA : 100 * Wd N T ≤ Aconst M * Wd N T :=
    Nat.mul_le_mul_right _ (by unfold Aconst; omega)
  refine le_trans ?_ hA
  have hlit : ∀ (P : Prop) [Decidable P], (lit P).sz ≤ 100 * Wd N T :=
    fun P _ => le_trans (lit_sz P) (by omega)
  have hcell : ∀ j s, (cellF M N j s).sz ≤ 100 * Wd N T := by
    intro j s
    have hs := suff_sz N (2 * j + 3)
    cases s with
    | none => simp only [cellF, Fm.sz]; omega
    | some g =>
      have h1 := inp_sz N (2 * j)
      have h2 := inp_sz N (2 * j + 1)
      have l1 := lit_sz (M.ι (some true) = g)
      have l2 := lit_sz (M.ι (some false) = g)
      have l3 := lit_sz (M.ι none = g)
      simp only [cellF, symF, Fm.sz]
      omega
  rcases k with q | ⟨τ, p, _ | s⟩
  · exact hlit _
  · exact hlit _
  · cases τ
    · simp only [initF]
      split_ifs
      · exact hcell _ _
      · exact hlit _
    · exact hlit _

end Layers

/-! ## The input encoding -/

def blk : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

lemma tup_cons (u : List Bool) (l : List (List Bool)) :
    QAdvFew.PoQOracle.tup (u :: l) =
      (u.map some ++ [none]).flatMap blk ++ QAdvFew.PoQOracle.tup l := by
  have h : ∀ u : List Bool, (u.map some).flatMap blk = u.flatMap (fun b => [true, b]) := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih => simp [blk, ih]
  unfold QAdvFew.PoQOracle.tup
  rw [List.flatMap_cons, List.flatMap_append, h]
  simp [blk]

lemma tup_eq : ∀ w : List (List Bool), w ≠ [] →
    QAdvFew.PoQOracle.tup w = (tupleEnc w ++ [none]).flatMap blk
  | [], h => absurd rfl h
  | [u], _ => by
    rw [tup_cons]
    have : tupleEnc [u] = u.map some := by simp [tupleEnc, List.intercalate]
    rw [this]
    simp [QAdvFew.PoQOracle.tup]
  | u :: v :: l, _ => by
    rw [tup_cons, tup_eq (v :: l) (by simp), ← List.flatMap_append]
    have : tupleEnc (u :: v :: l) = u.map some ++ [none] ++ tupleEnc (v :: l) := by
      simp [tupleEnc, List.intercalate]
    rw [this]
    simp [List.append_assoc]

lemma blk_length (l : List (Option Bool)) : (l.flatMap blk).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : (blk a).length = 2 := by cases a <;> rfl
    simp [List.flatMap_cons, ih, this]
    omega

lemma blk_get (l : List (Option Bool)) :
    ∀ (j : ℕ) (hj : j < l.length), (l.flatMap blk).getD (2 * j) false = (l[j]).isSome ∧
      (l.flatMap blk).getD (2 * j + 1) false = (l[j]).getD false := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj
    have ha : ∃ p q, blk a = [p, q] ∧ p = a.isSome ∧ q = a.getD false := by
      cases a <;> simp [blk]
    obtain ⟨p, q, h1, h2, h3⟩ := ha
    cases j with
    | zero => simp [List.flatMap_cons, h1, h2, h3]
    | succ j =>
      have := ih j (by simpa using hj)
      have e1 : 2 * (j + 1) = (2 * j) + 1 + 1 := by ring
      have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by ring
      rw [e2, e1]
      simp only [List.flatMap_cons, h1, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getElem_cons_succ]
      exact this

lemma tup_length_ge (w : List (List Bool)) :
    (tupleEnc w).length ≤ (QAdvFew.PoQOracle.tup w).length := by
  by_cases h : w = []
  · subst h; simp [tupleEnc, List.intercalate, QAdvFew.PoQOracle.tup]
  · rw [tup_eq w h, blk_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma padIn_eq (N : ℕ) (s : List Bool) (h : s.length < N) :
    padIn N s = s ++ true :: List.replicate (N - s.length - 1) false := by
  unfold padIn
  rw [List.take_append, List.take_of_length_le h.le]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, N - s.length = m + 1 := ⟨N - s.length - 1, by omega⟩
  rw [hm, List.take_succ_cons, List.take_replicate]
  congr 2
  omega

section Pad
variable (N : ℕ) (s : List Bool) (h : s.length < N)
include h

lemma padIn_length : (padIn N s).length = N := by
  rw [padIn_eq N s h]; simp; omega

lemma padIn_lt (k : ℕ) (hk : k < s.length) : (padIn N s).getD k false = s.getD k false := by
  rw [padIn_eq N s h, List.getD_append _ _ _ _ hk]

lemma padIn_mark : (padIn N s).getD s.length false = true := by
  rw [padIn_eq N s h, List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma padIn_gt (k : ℕ) (hk : s.length < k) : (padIn N s).getD k false = false := by
  rw [padIn_eq N s h, List.getD_append_right _ _ _ _ hk.le]
  obtain ⟨m, hm⟩ : ∃ m, k - s.length = m + 1 := ⟨k - s.length - 1, by omega⟩
  rw [hm, List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

lemma suff_pad (i : ℕ) : (suff N i).ev (padIn N s) = true ↔ i ≤ s.length := by
  rw [suff_ev]
  constructor
  · rintro ⟨k, _, h2, h3⟩
    by_contra hc
    rw [padIn_gt N s h k (by omega)] at h3
    exact Bool.false_ne_true h3
  · intro hi
    exact ⟨s.length, h, hi, padIn_mark N s h⟩

end Pad

section Init
variable (M : OracleTM) (N T : ℕ) (w : List (List Bool))
  (hlen : (QAdvFew.PoQOracle.tup w).length < N)
include hlen

lemma cellF_ev (j : ℕ) (s : Option M.Γ) :
    (cellF M N j s).ev (padIn N (QAdvFew.PoQOracle.tup w)) =
      decide (((tupleEnc w).map (fun c => some (M.ι c))).getD j none = s) := by
  set x := padIn N (QAdvFew.PoQOracle.tup w) with hx
  have hxl : x.length = N := padIn_length N _ hlen
  have hS : (suff N (2 * j + 3)).ev x = decide (j < (tupleEnc w).length) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hx, suff_pad N _ hlen]
    by_cases hw : w = []
    · subst hw; simp [tupleEnc, List.intercalate, QAdvFew.PoQOracle.tup]
    · rw [tup_eq w hw, blk_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  by_cases hj : j < (tupleEnc w).length
  · have hw : w ≠ [] := by
      rintro rfl
      simp [tupleEnc, List.intercalate] at hj
    have hget : ((tupleEnc w).map (fun c => some (M.ι c))).getD j none
        = some (M.ι (tupleEnc w)[j]) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    have hj' : j < (tupleEnc w ++ [none]).length := by simp; omega
    have hb := blk_get (tupleEnc w ++ [none]) j hj'
    rw [← tup_eq w hw, List.getElem_append_left hj] at hb
    have hl : 2 * j + 1 < (QAdvFew.PoQOracle.tup w).length := by
      rw [tup_eq w hw, blk_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have h0 : (inp N (2 * j)).ev x = ((tupleEnc w)[j]).isSome := by
      rw [inp_ev N _ x hxl, hx, padIn_lt N _ hlen _ (by omega), hb.1]
    have h1 : (inp N (2 * j + 1)).ev x = ((tupleEnc w)[j]).getD false := by
      rw [inp_ev N _ x hxl, hx, padIn_lt N _ hlen _ hl, hb.2]
    rw [hget]
    cases s with
    | none => simp [cellF, Fm.ev, hS, hj]
    | some g =>
      simp only [cellF, symF, Fm.ev, hS, h0, h1, lit_ev, hj, decide_true, Bool.true_and,
        Option.some.injEq]
      rcases (tupleEnc w)[j] with _ | b
      · simp
      · cases b <;> simp
  · have hget : ((tupleEnc w).map (fun c => some (M.ι c))).getD j none = none := by
      rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj)]
    rw [hget]
    cases s with
    | none => simp [cellF, Fm.ev, hS, hj]
    | some g => simp [cellF, symF, Fm.ev, hS, hj]

lemma initF_ev (k : Key M N T) :
    (initF M N T k).ev (padIn N (QAdvFew.PoQOracle.tup w)) = val M N T (ainit M (tupleEnc w)) k := by
  rcases k with q | ⟨τ, p, _ | s⟩
  · simp only [initF, val, ainit, lit_ev]
    exact decide_eq_decide.2 Iff.rfl
  · simp only [initF, val, ainit, lit_ev]
    exact decide_eq_decide.2 Iff.rfl
  · cases τ
    · simp only [initF, val, ainit, cond_false, initTape]
      split_ifs with h0
      · exact cellF_ev M N w hlen _ _
      · simp only [lit_ev]
    · simp only [initF, val, ainit, lit_ev, cond_true]
      exact decide_eq_decide.2 Iff.rfl

end Init

/-! ## All time layers -/

/-- Size of one layer. -/
abbrev layerSize (M : OracleTM) (N T : ℕ) : ℕ :=
  (Fintype.card M.Q + 2 * (Wd N T * (Fintype.card (Option M.Γ) + 1))) * (Aconst M * Wd N T)

lemma card_Key (M : OracleTM) (N T : ℕ) :
    Fintype.card (Key M N T)
      = Fintype.card M.Q + 2 * (Wd N T * (Fintype.card (Option M.Γ) + 1)) := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]

lemma time_layers (M : OracleTM) (N T : ℕ) (t : ℕ) (ht : t ≤ T) :
    ∃ gs : List Gate, ∃ wm : Key M N T → ℕ, WF N gs ∧
      gs.length ≤ (t + 1) * layerSize M N T ∧
      (∀ k, wm k < N + gs.length) ∧
      ∀ w : List (List Bool), (QAdvFew.PoQOracle.tup w).length < N → ∀ k,
        (runG gs (padIn N (QAdvFew.PoQOracle.tup w))).getD (wm k) false
          = val M N T (astep^[t] (ainit M (tupleEnc w))) k := by
  induction t with
  | zero =>
    obtain ⟨gs, wm, h1, h2, h3, h4⟩ := layer N [] (WF_nil N) (initF M N T)
      (fun k => by simpa using initF_below M N T k) _ (initF_sz M N T)
    refine ⟨gs, wm, h1, ?_, h3, ?_⟩
    · rw [card_Key] at h2
      simpa [layerSize] using h2
    · intro w hw k
      rw [h4 _ (padIn_length N _ hw)]
      exact initF_ev M N T w hw k
  | succ t ih =>
    obtain ⟨gs, wm, h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨gs', wm', k1, k2, k3, k4⟩ := layer N gs h1 (nextF M N T wm)
      (fun k => nextF_below M N T wm _ h3 k) _ (nextF_sz M N T wm)
    refine ⟨gs', wm', k1, ?_, k3, ?_⟩
    · rw [card_Key] at k2
      rw [show (t + 1 + 1) * layerSize M N T = (t + 1) * layerSize M N T + layerSize M N T by ring]
      unfold layerSize at h2 ⊢
      omega
    · intro w hw k
      rw [k4 _ (padIn_length N _ hw), Function.iterate_succ_apply']
      have hlen : (tupleEnc w).length ≤ N := le_trans (tup_length_ge w) hw.le
      have inv := inv_iter M N (tupleEnc w) hlen t
      refine nextF_ev M N T wm _ _ (h4 w hw) (fun τ => ?_) k
      have := inv.lo τ
      have := inv.hi τ
      omega

/-! ## The output layer -/

section Out
variable (M : OracleTM) (N T : ℕ) (wm : Key M N T → ℕ)

/-- Cell at position `z` holds the symbol `ι b`. -/
noncomputable def has (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] : Fm :=
  bigOr (fun y : Fin (Wd N T) × Option M.Γ =>
    if pos N T y.1 = z ∧ P y.2 then .var (wm (.inr (false, y.1, some y.2))) else fls)

def isBit (s : Option M.Γ) : Prop := s = some (M.ι (some true)) ∨ s = some (M.ι (some false))

instance : DecidablePred (isBit M) := fun s => by unfold isBit; infer_instance

/-- All cells `z, …, z + j` hold bits. -/
noncomputable def runF (z : ℤ) (j : ℕ) : Fm :=
  conjL ((List.range (j + 1)).map (fun i : ℕ => has M N T wm (z + i) (isBit M)))

noncomputable def longF (j : ℕ) : Fm :=
  bigOr (fun p : Fin (Wd N T) =>
    .conj (.var (wm (.inr (false, p, none)))) (runF M N T wm (pos N T p) j))

noncomputable def oneF (j : ℕ) : Fm :=
  bigOr (fun p : Fin (Wd N T) =>
    .conj (.var (wm (.inr (false, p, none))))
      (.conj (runF M N T wm (pos N T p) j)
        (has M N T wm (pos N T p + j) (fun s => s = some (M.ι (some true))))))

noncomputable def prevF : ℕ → Fm
  | 0 => .tru
  | j + 1 => longF M N T wm j

noncomputable def outF (j : ℕ) : Fm :=
  .disj (oneF M N T wm j) (.conj (prevF M N T wm j) (.neg (longF M N T wm j)))

lemma has_below (n : ℕ) (hn : ∀ k, wm k < n) (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] :
    (has M N T wm z P).Below n := by
  apply bigOr_below
  intro y
  split_ifs
  · exact hn _
  · exact fls_below n

lemma runF_below (n : ℕ) (hn : ∀ k, wm k < n) (z : ℤ) (j : ℕ) : (runF M N T wm z j).Below n := by
  apply conjL_below
  intro f hf
  simp only [List.mem_map] at hf
  obtain ⟨i, _, rfl⟩ := hf
  exact has_below M N T wm n hn _ _

lemma outF_below (n : ℕ) (hn : ∀ k, wm k < n) (j : ℕ) : (outF M N T wm j).Below n := by
  have hl : ∀ j, (longF M N T wm j).Below n := fun j =>
    bigOr_below _ _ (fun p => ⟨hn _, runF_below M N T wm n hn _ _⟩)
  have ho : (oneF M N T wm j).Below n :=
    bigOr_below _ _ (fun p => ⟨hn _, runF_below M N T wm n hn _ _, has_below M N T wm n hn _ _⟩)
  have hp : (prevF M N T wm j).Below n := by
    cases j with
    | zero => trivial
    | succ j => exact hl j
  exact ⟨ho, hp, hl j⟩

/-- Number of symbols of the full tape alphabet. -/
abbrev Sc : ℕ := Fintype.card (Option M.Γ)

lemma has_sz (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] :
    (has M N T wm z P).sz ≤ 3 * (Wd N T * Sc M) + 2 := by
  have := bigOr_sz (fun y : Fin (Wd N T) × Option M.Γ =>
    if pos N T y.1 = z ∧ P y.2 then Fm.var (wm (.inr (false, y.1, some y.2))) else fls) 2 (by
      intro y; split_ifs <;> simp [Fm.sz])
  rw [Fintype.card_prod, Fintype.card_fin] at this
  unfold has Sc
  omega

lemma Sc_pos : 1 ≤ Sc M := Fintype.card_pos

lemma runF_sz (z : ℤ) (j : ℕ) (hj : j < Wd N T) :
    (runF M N T wm z j).sz ≤ 7 * Sc M * Wd N T ^ 2 := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hS := Sc_pos M
  have := conjL_sz ((List.range (j + 1)).map (fun i : ℕ => has M N T wm (z + i) (isBit M)))
    (3 * (Wd N T * Sc M) + 2) (by
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨i, _, rfl⟩ := hf
      exact has_sz M N T wm _ _)
  rw [List.length_map, List.length_range] at this
  unfold runF
  refine le_trans this ?_
  have h1 : (j + 1) * (3 * (Wd N T * Sc M) + 2 + 1) ≤ Wd N T * (6 * (Wd N T * Sc M)) := by
    apply Nat.mul_le_mul (by omega)
    have : 3 ≤ Wd N T * Sc M := le_trans hW (Nat.le_mul_of_pos_right _ hS)
    omega
  have h2 : 1 ≤ Sc M * Wd N T ^ 2 :=
    Nat.mul_pos hS (Nat.pow_pos (by omega))
  have e : Wd N T * (6 * (Wd N T * Sc M)) = 6 * (Sc M * Wd N T ^ 2) := by ring
  rw [show 7 * Sc M * Wd N T ^ 2 = 7 * (Sc M * Wd N T ^ 2) by ring]
  omega

lemma outF_sz (j : ℕ) (hj : j < Wd N T) :
    (outF M N T wm j).sz ≤ 100 * Sc M * Wd N T ^ 3 := by
  have hW : 3 ≤ Wd N T := by unfold Wd; omega
  have hS := Sc_pos M
  set X := Sc M * Wd N T ^ 2 with hX
  have hXW : Wd N T * Sc M ≤ X := by
    rw [hX, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hX9 : 9 ≤ X := by
    have : 3 ^ 2 ≤ Wd N T ^ 2 := Nat.pow_le_pow_left hW 2
    have h2 : Wd N T ^ 2 ≤ X := Nat.le_mul_of_pos_left _ hS
    omega
  have hr : ∀ z j, j < Wd N T → (runF M N T wm z j).sz ≤ 7 * X := by
    intro z j hj
    have := runF_sz M N T wm z j hj
    rwa [show 7 * Sc M * Wd N T ^ 2 = 7 * X by rw [hX]; ring] at this
  have hl : ∀ j, j < Wd N T → (longF M N T wm j).sz ≤ Wd N T * (10 * X) + 2 := by
    intro j hj
    have := bigOr_sz (fun p : Fin (Wd N T) =>
      Fm.conj (.var (wm (.inr (false, p, none)))) (runF M N T wm (pos N T p) j)) (7 * X + 2) (by
        intro p
        have := hr (pos N T p) j hj
        simp only [Fm.sz]; omega)
    rw [Fintype.card_fin] at this
    unfold longF
    refine le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have ho : (oneF M N T wm j).sz ≤ Wd N T * (14 * X) + 2 := by
    have := bigOr_sz (fun p : Fin (Wd N T) =>
      Fm.conj (.var (wm (.inr (false, p, none))))
        (.conj (runF M N T wm (pos N T p) j)
          (has M N T wm (pos N T p + j) (fun s => s = some (M.ι (some true))))))
      (10 * X + 5) (by
        intro p
        have h1 := hr (pos N T p) j hj
        have h2 := has_sz M N T wm (pos N T p + j) (fun s => s = some (M.ι (some true)))
        simp only [Fm.sz]; omega)
    rw [Fintype.card_fin] at this
    unfold oneF
    refine le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hp : (prevF M N T wm j).sz ≤ Wd N T * (10 * X) + 2 := by
    cases j with
    | zero => simp [prevF, Fm.sz]
    | succ j => exact hl j (by omega)
  have hlj := hl j hj
  have e : 100 * Sc M * Wd N T ^ 3 = 100 * (Wd N T * X) := by rw [hX]; ring
  have e10 : Wd N T * (10 * X) = 10 * (Wd N T * X) := by ring
  have e14 : Wd N T * (14 * X) = 14 * (Wd N T * X) := by ring
  have h27 : 27 ≤ Wd N T * X := Nat.mul_le_mul hW hX9
  simp only [outF, Fm.sz]
  omega

variable (a : ACfg M) (x : List Bool) (hw : ∀ k, x.getD (wm k) false = val M N T a k)
  (inv : Inv N T a)
include hw inv

lemma has_ev (z : ℤ) (P : Option M.Γ → Prop) [DecidablePred P] (hP : ¬ P none) :
    (has M N T wm z P).ev x = decide (P (a.f false z)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, has, bigOr_ev]
  constructor
  · rintro ⟨⟨p, s⟩, h⟩
    split_ifs at h with hc
    · simp only [Fm.ev, hw, val, decide_eq_true_iff] at h
      obtain ⟨h1, h2⟩ := hc
      simp only at h1 h2
      rw [← h1, h]; exact h2
    · simp at h
  · intro h
    have hne : a.f false z ≠ none := fun e => hP (e ▸ h)
    have hz := inv.supp false z hne
    obtain ⟨p, hp⟩ := exists_pos N T z (by omega) (by omega)
    refine ⟨(p, a.f false z), ?_⟩
    simp only
    rw [if_pos ⟨hp, h⟩]
    simp only [Fm.ev, hw, val, hp, decide_true]

lemma runF_ev (z : ℤ) (j : ℕ) :
    (runF M N T wm z j).ev x = true ↔ ∀ i ≤ j, isBit M (a.f false (z + i)) := by
  have hn : ¬ isBit M none := by simp [isBit]
  unfold runF
  rw [conjL_ev]
  constructor
  · intro h i hi
    have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
    rwa [has_ev M N T wm a x hw inv _ _ hn, decide_eq_true_iff] at this
  · intro h f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    rw [has_ev M N T wm a x hw inv _ _ hn, decide_eq_true_iff]
    exact h i (by omega)

lemma head_ev (G : ℤ → Fm) :
    (bigOr (fun p : Fin (Wd N T) =>
      Fm.conj (.var (wm (.inr (false, p, none)))) (G (pos N T p)))).ev x = true
      ↔ (G (a.h false)).ev x = true := by
  rw [bigOr_ev]
  simp only [Fm.ev, hw, val, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨p, h1, h2⟩
    rwa [h1]
  · intro h
    have := inv.lo false
    have := inv.hi false
    obtain ⟨p, hp⟩ := exists_pos N T (a.h false) (by omega) (by omega)
    exact ⟨p, hp.symm, by rwa [hp]⟩

end Out

lemma takeWhile_lt {α : Type} (P : α → Bool) (d : α) (hd : P d = false) (l : List α) :
    ∀ j, j < (l.takeWhile P).length ↔ ∀ i ≤ j, P (l.getD i d) = true := by
  induction l with
  | nil =>
    intro j
    simp only [List.takeWhile_nil, List.length_nil, Nat.not_lt_zero, false_iff]
    intro h
    have := h 0 (Nat.zero_le _)
    simp [hd] at this
  | cons a l ih =>
    intro j
    by_cases ha : P a = true
    · rw [List.takeWhile_cons_of_pos ha]
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rw [ih]
        constructor
        · intro h i hi
          cases i with
          | zero => simpa using ha
          | succ i => simpa using h i (by omega)
        · intro h i hi
          simpa using h (i + 1) (by omega)
    · rw [List.takeWhile_cons_of_neg ha]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff]
      intro h
      have := h 0 (Nat.zero_le _)
      simp at this
      exact ha this

lemma takeWhile_getD {α : Type} (P : α → Bool) (d : α) (l : List α) (j : ℕ)
    (h : j < (l.takeWhile P).length) : (l.takeWhile P)[j] = l.getD j d := by
  have hp := List.takeWhile_prefix (l := l) P
  have hl : j < l.length := lt_of_lt_of_le h hp.length_le
  rw [List.getD_eq_getElem _ _ hl]
  exact hp.getElem h

section Bits
variable (M : OracleTM) (t : Tape M.Γ) (h : ℤ) (f : ℤ → Option M.Γ) (r : Rep t h f)
include r

lemma rep_getD (i : ℕ) : (t.head :: t.right).getD i none = f (h + i) := by
  cases i with
  | zero => simp [r.hd]
  | succ i =>
    rw [List.getD_cons_succ, r.rt]
    congr 1; push_cast; ring

lemma bits_lt (j : ℕ) : j < (t.bits M.ι).length ↔ ∀ i ≤ j, isBit M (f (h + i)) := by
  unfold Tape.bits
  rw [List.length_map, takeWhile_lt _ none (by simp)]
  simp only [rep_getD M t h f r, decide_eq_true_iff, isBit]

lemma bits_getD (j : ℕ) (hj : j < (t.bits M.ι).length) :
    (t.bits M.ι).getD j false = decide (f (h + j) = some (M.ι (some true))) := by
  rw [List.getD_eq_getElem _ _ hj]
  unfold Tape.bits at hj ⊢
  rw [List.getElem_map, takeWhile_getD _ none _ _ (by simpa using hj), rep_getD M t h f r]

end Bits

lemma unpad_spec (out : List Bool) (k : ℕ) :
    unpadOut (out ++ true :: List.replicate k false) = out := by
  have h : ∀ (k : ℕ) (l : List Bool),
      (List.replicate k false ++ true :: l).dropWhile (fun b => !b) = true :: l := by
    intro k l
    induction k with
    | zero => simp
    | succ k ih => simpa [List.replicate_succ] using ih
  unfold unpadOut
  rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append, h]
  simp

/-! ## The theorem -/

/-- Constant factor of the size bound; it depends on the machine only. -/
def sizeConst (M : OracleTM) : ℕ :=
  8 * ((Fintype.card M.Q + 2 * (Sc M + 1)) * Aconst M) + 1616 * Sc M + 2

lemma size_arith (M : OracleTM) (N T g : ℕ)
    (hg : g ≤ (T + 1) * layerSize M N T + Wd N T * (100 * Sc M * Wd N T ^ 3)) :
    g + Wd N T ≤ sizeConst M * (N + T + 2) ^ 4 := by
  set m := N + T + 2 with hm
  have hm1 : 1 ≤ m := by omega
  have hW : Wd N T ≤ 2 * m := by unfold Wd; omega
  have hW1 : 1 ≤ Wd N T := by unfold Wd; omega
  set B := Fintype.card M.Q + 2 * (Sc M + 1) with hB
  have hL : layerSize M N T ≤ (B * Aconst M) * (4 * m ^ 2) := by
    have h1 : Fintype.card M.Q + 2 * (Wd N T * (Sc M + 1)) ≤ B * Wd N T := by
      have : Fintype.card M.Q ≤ Fintype.card M.Q * Wd N T := Nat.le_mul_of_pos_right _ hW1
      have e : 2 * (Wd N T * (Sc M + 1)) = 2 * (Sc M + 1) * Wd N T := by ring
      rw [e, hB, Nat.add_mul (Fintype.card M.Q)]
      exact Nat.add_le_add_right this _
    have h2 : layerSize M N T ≤ (B * Wd N T) * (Aconst M * Wd N T) :=
      Nat.mul_le_mul_right _ h1
    refine le_trans h2 ?_
    have e : (B * Wd N T) * (Aconst M * Wd N T) = (B * Aconst M) * Wd N T ^ 2 := by ring
    rw [e]
    apply Nat.mul_le_mul_left
    have := Nat.pow_le_pow_left hW 2
    rw [mul_pow] at this
    simpa using this
  have h1 : (T + 1) * layerSize M N T ≤ (4 * (B * Aconst M)) * m ^ 4 := by
    have h2 : (T + 1) * layerSize M N T ≤ m * ((B * Aconst M) * (4 * m ^ 2)) :=
      Nat.mul_le_mul (by omega) hL
    refine le_trans h2 ?_
    have e : m * ((B * Aconst M) * (4 * m ^ 2)) = (4 * (B * Aconst M)) * m ^ 3 := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 (by omega))
  have h3 : Wd N T * (100 * Sc M * Wd N T ^ 3) ≤ (1600 * Sc M) * m ^ 4 := by
    have e : Wd N T * (100 * Sc M * Wd N T ^ 3) = (100 * Sc M) * Wd N T ^ 4 := by ring
    have e' : (1600 * Sc M) * m ^ 4 = (100 * Sc M) * (2 * m) ^ 4 := by ring
    rw [e, e']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 4)
  have h4 : Wd N T ≤ 2 * m ^ 4 :=
    le_trans hW (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
  have e : sizeConst M * m ^ 4 = (4 * (B * Aconst M)) * m ^ 4 + (4 * (B * Aconst M)) * m ^ 4
      + (1600 * Sc M) * m ^ 4 + (16 * Sc M) * m ^ 4 + 2 * m ^ 4 := by
    unfold sizeConst
    rw [← hB]
    ring
  omega

/-- A circuit of size `O((N + T + 2)^4)` simulating `T` steps of `M`. -/
lemma exists_circuit_explicit (M : OracleTM) (N T : ℕ) :
    ∃ C : MCircuit N, C.size ≤ sizeConst M * (N + T + 2) ^ 4 ∧
      ∀ (w : List (List Bool)) (out : List Bool),
        (QAdvFew.PoQOracle.tup w).length < N → RunsWithin M w out T →
          unpadOut (C.eval (padIn N (QAdvFew.PoQOracle.tup w))) = out := by
  obtain ⟨gs, wm, h1, h2, h3, h4⟩ := time_layers M N T T le_rfl
  obtain ⟨gs', om, k1, k2, k3, k4⟩ := layer N gs h1 (fun j : Fin (Wd N T) => outF M N T wm j.val)
    (fun j => outF_below M N T wm _ h3 _) _ (fun j => outF_sz M N T wm j.val j.isLt)
  rw [Fintype.card_fin] at k2
  refine ⟨{ base := ⟨gs', k1⟩, outs := List.ofFn om, outs_wf := ?_ }, ?_, ?_⟩
  · intro i hi
    rw [List.mem_ofFn] at hi
    obtain ⟨j, rfl⟩ := hi
    exact k3 j
  · simp only [MCircuit.size, List.length_ofFn]
    exact size_arith M N T _ (le_trans k2 (Nat.add_le_add_right h2 _))
  · intro w out hw hrun
    set x := padIn N (QAdvFew.PoQOracle.tup w) with hx
    have hxl : x.length = N := padIn_length N _ hw
    set a := astep^[T] (ainit M (tupleEnc w)) with ha
    have hlen : (tupleEnc w).length ≤ N := le_trans (tup_length_ge w) hw.le
    have inv : Inv N T a := inv_iter M N (tupleEnc w) hlen T
    have sim : Sim (M.run ∅ T (M.init (tupleEnc w))) a :=
      sim_iter M _ _ (sim_init M _) T
    have rep := sim.wk
    have hout : (M.run ∅ T (M.init (tupleEnc w))).work.bits M.ι = out := hrun.2
    set y := runG gs x with hy
    have hwm : ∀ k, y.getD (wm k) false = val M N T a k := h4 w hw
    have hlong : ∀ j, (longF M N T wm j).ev y = decide (j < out.length) := by
      intro j
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hout, bits_lt M _ _ _ rep]
      unfold longF
      rw [head_ev M N T wm a y hwm inv (fun z => runF M N T wm z j),
        runF_ev M N T wm a y hwm inv]
    have hone : ∀ j, (oneF M N T wm j).ev y
        = (decide (j < out.length) && out.getD j false) := by
      intro j
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff]
      unfold oneF
      rw [head_ev M N T wm a y hwm inv (fun z => Fm.conj (runF M N T wm z j)
        (has M N T wm (z + j) (fun s => s = some (M.ι (some true)))))]
      simp only [Fm.ev, Bool.and_eq_true]
      rw [runF_ev M N T wm a y hwm inv, ← bits_lt M _ _ _ rep, hout,
        has_ev M N T wm a y hwm inv _ _ (by simp), decide_eq_true_iff]
      refine and_congr_right (fun hj => ?_)
      rw [← hout] at hj ⊢
      rw [bits_getD M _ _ _ rep j hj, decide_eq_true_iff]
    have hbound : out.length < Wd N T := by
      by_contra hc
      have hj : N + 2 * T + 1 < out.length := by unfold Wd at hc; omega
      rw [← hout, bits_lt M _ _ _ rep] at hj
      have hb := hj _ le_rfl
      have hne : a.f false (a.h false + ((N + 2 * T + 1 : ℕ) : ℤ)) ≠ none := by
        intro e
        rw [e] at hb
        simp [isBit] at hb
      have := inv.supp false _ hne
      have := inv.lo false
      push_cast at this
      omega
    have heval : MCircuit.eval
        ({ base := ⟨gs', k1⟩, outs := List.ofFn om, outs_wf := by
            intro i hi
            rw [List.mem_ofFn] at hi
            obtain ⟨j, rfl⟩ := hi
            exact k3 j } : MCircuit N) x
        = out ++ true :: List.replicate (Wd N T - out.length - 1) false := by
      unfold MCircuit.eval
      simp only [wires_eq, List.map_ofFn]
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_replicate]
        omega
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj1
        simp only [List.getElem_ofFn, Function.comp]
        rw [k4 x hxl ⟨j, hj1⟩, ← hy]
        have hprev : (prevF M N T wm j).ev y = decide (j ≤ out.length) := by
          cases j with
          | zero => simp [prevF, Fm.ev]
          | succ j =>
            simp only [prevF, hlong]
            exact decide_eq_decide.2 (by omega)
        simp only [outF, Fm.ev, hone, hprev, hlong]
        rcases lt_trichotomy j out.length with h | h | h
        · rw [List.getElem_append_left h]
          simp [h, h.le, List.getD_eq_getElem?_getD]
        · subst h
          rw [List.getElem_append_right le_rfl]
          simp
        · rw [List.getElem_append_right h.le]
          obtain ⟨d, hd⟩ : ∃ d, j - out.length = d + 1 := ⟨j - out.length - 1, by omega⟩
          simp only [hd, List.getElem_cons_succ, List.getElem_replicate]
          simp [Nat.not_lt.2 h.le, Nat.not_le.2 h]
    rw [heval, unpad_spec]

/-- **`P ⊆ P/poly` for the published machine model** (Arora–Barak, Theorem 6.6). -/
theorem exists_circuit_of_oracleTM (M : OracleTM) :
    ∃ d : ℕ, ∀ N T : ℕ, ∃ C : MCircuit N, C.size ≤ (N + T + 2) ^ d ∧
      ∀ (w : List (List Bool)) (out : List Bool),
        (QAdvFew.PoQOracle.tup w).length < N → RunsWithin M w out T →
          unpadOut (C.eval (padIn N (QAdvFew.PoQOracle.tup w))) = out := by
  refine ⟨sizeConst M + 4, fun N T => ?_⟩
  obtain ⟨C, h1, h2⟩ := exists_circuit_explicit M N T
  refine ⟨C, le_trans h1 ?_, h2⟩
  rw [pow_add]
  apply Nat.mul_le_mul_right
  exact le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) _)

end Dev.Compiler
end NearOptOWF
end

section
/-!
# Straight-line programs: composition, pairing, wiring
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-- `f` is computed on vectors of length `L` by at most `B` gates. -/
def Prog (L : ℕ) (f : List Bool → List Bool) (B : ℕ) : Prop :=
  ∃ P : List Gate, ∃ os : List ℕ, WF L P ∧ P.length ≤ B ∧ (∀ o ∈ os, o < L + P.length) ∧
    ∀ v : List Bool, v.length = L → os.map (fun o => (runG P v).getD o false) = f v

lemma Prog.mono {L f B B'} (h : Prog L f B) (hB : B ≤ B') : Prog L f B' := by
  obtain ⟨P, os, h1, h2, h3, h4⟩ := h
  exact ⟨P, os, h1, h2.trans hB, h3, h4⟩

lemma Prog.congr {L f g B} (h : Prog L f B) (hfg : ∀ v : List Bool, v.length = L → f v = g v) :
    Prog L g B := by
  obtain ⟨P, os, h1, h2, h3, h4⟩ := h
  exact ⟨P, os, h1, h2, h3, fun v hv => (h4 v hv).trans (hfg v hv)⟩

lemma map_getD_range (v : List Bool) (L : ℕ) (h : v.length = L) :
    (List.range L).map (fun i => v.getD i false) = v := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

lemma Prog.select (L : ℕ) (idx : List ℕ) (h : ∀ i ∈ idx, i < L) :
    Prog L (fun v => idx.map (fun i => v.getD i false)) 0 :=
  ⟨[], idx, WF_nil L, le_rfl, by simpa using h, fun v _ => by simp [runG]⟩

lemma Prog.proj (L a k : ℕ) (h : a + k ≤ L) :
    Prog L (fun v => (List.range k).map (fun i => v.getD (a + i) false)) 0 := by
  have := Prog.select L ((List.range k).map (a + ·)) (by
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    omega)
  simpa [List.map_map, Function.comp_def] using this

lemma Prog.id (L : ℕ) : Prog L (fun v => v) 0 :=
  (Prog.proj L 0 L (by omega)).congr (fun v hv => by
    simp only [Nat.zero_add]; exact map_getD_range v L hv)

lemma Prog.formulas (L : ℕ) (fs : List Fm) (s : ℕ) (hb : ∀ f ∈ fs, f.Below L)
    (hs : ∀ f ∈ fs, f.sz ≤ s) :
    Prog L (fun v => fs.map (fun f => f.ev v)) (fs.length * s) := by
  obtain ⟨P, os, k1, _, k3, _, k5, k6⟩ := compile_list L fs hb [] (WF_nil _)
  refine ⟨P, os, k1, ?_, k5, k6⟩
  have := List.sum_le_card_nsmul (fs.map Fm.sz) s (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    exact hs f hf)
  simp only [List.length_nil, Nat.zero_add] at k3
  rw [k3]
  simpa using this

lemma Prog.forms (L k s : ℕ) (F : ℕ → Fm) (hb : ∀ j < k, (F j).Below L)
    (hs : ∀ j < k, (F j).sz ≤ s) :
    Prog L (fun v => (List.range k).map (fun j => (F j).ev v)) (k * s) := by
  have := Prog.formulas L ((List.range k).map F) s (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    exact hb j hj) (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    exact hs j hj)
  simpa [List.map_map, Function.comp_def] using this

def gmap (r : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (r i)
  | .and i j => .and (r i) (r j)
  | .or i j => .or (r i) (r j)

lemma gmap_refs (r : ℕ → ℕ) (g : Gate) : (gmap r g).refs = g.refs.map r := by
  cases g <;> rfl

lemma gval_gmap (r : ℕ → ℕ) (g : Gate) (u v : List Bool)
    (h : ∀ i ∈ g.refs, u.getD (r i) false = v.getD i false) :
    gval u (gmap r g) = gval v g := by
  cases g with
  | const b => rfl
  | not i => simp only [gmap, gval, h i (by simp [Gate.refs])]
  | and i j =>
    simp only [gmap, gval, h i (by simp [Gate.refs]), h j (by simp [Gate.refs])]
  | or i j =>
    simp only [gmap, gval, h i (by simp [Gate.refs]), h j (by simp [Gate.refs])]

lemma runG_snoc (gs : List Gate) (g : Gate) (v : List Bool) :
    runG (gs ++ [g]) v = runG gs v ++ [gval (runG gs v) g] := by
  rw [runG_append]; rfl

lemma relabel (L M K : ℕ) (os : List ℕ) (hos : os.length = K) (hlt : ∀ o ∈ os, o < L + M)
    (v u : List Bool) (hv : v.length = L + M)
    (hu : os.map (fun o => v.getD o false) = u) (P : List Gate) (hP : WF K P) :
    let r := fun i => if i < K then os.getD i 0 else L + M + (i - K)
    (∀ i < K + P.length, r i < L + M + P.length) ∧ WF (L + M) (P.map (gmap r)) ∧
      ∀ i < K + P.length, (runG (P.map (gmap r)) v).getD (r i) false = (runG P u).getD i false := by
  intro r
  have hul : u.length = K := by rw [← hu]; simpa using hos
  have hr : ∀ (n i : ℕ), i < K + n → r i < L + M + n := by
    intro n i hi
    simp only [r]
    split
    · rename_i h
      have : os.getD i 0 ∈ os := by
        rw [List.getD_eq_getElem os 0 (by omega)]; exact List.getElem_mem _
      have := hlt _ this
      omega
    · omega
  refine ⟨fun i hi => hr _ i hi, ?_, ?_⟩
  · intro g hg i hi
    rw [List.length_map] at hg
    rw [List.getElem_map, gmap_refs, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hr g j (hP g hg j hj)
  · induction P using List.reverseRecOn with
    | nil =>
      intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      simp only [List.map_nil, runG, List.foldl_nil]
      have : r i = os.getD i 0 := if_pos hi
      rw [this, ← hu]
      have hi' : i < os.length := by omega
      simp [List.getD_eq_getElem?_getD, hi']
    | append_singleton P g ih =>
      have hP' : WF K P := by
        intro k hk i hi
        have := hP k (by simp; omega) i
        rw [List.getElem_append_left hk] at this
        exact this hi
      have hg : ∀ i ∈ g.refs, i < K + P.length := by
        intro i hi
        have := hP P.length (by simp) i
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
        exact this hi
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      rw [List.map_append, List.map_cons, List.map_nil, runG_snoc, runG_snoc]
      have hl1 : (runG (P.map (gmap r)) v).length = L + M + P.length := by
        rw [runG_length, List.length_map, hv]
      have hl2 : (runG P u).length = K + P.length := by rw [runG_length, hul]
      by_cases h : i < K + P.length
      · rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hr _ i h),
          List.getD_append _ _ _ _ (by rw [hl2]; exact h)]
        exact ih hP' i h
      · have hi' : i = K + P.length := by omega
        have hri : r i = L + M + P.length := by
          simp only [r]; rw [if_neg (by omega)]; omega
        rw [List.getD_append_right _ _ _ _ (by rw [hl1, hri]),
          List.getD_append_right _ _ _ _ (by rw [hl2, hi'])]
        rw [hl1, hl2, hri, hi', Nat.sub_self, Nat.sub_self]
        simp only [List.getD_cons_zero]
        apply gval_gmap
        intro j hj
        exact ih hP' j (hg j hj)

lemma Prog.comp {L K f g B1 B2} (h1 : Prog L f B1) (h2 : Prog K g B2)
    (hK : ∀ v : List Bool, v.length = L → (f v).length = K) :
    Prog L (fun v => g (f v)) (B1 + B2) := by
  obtain ⟨P1, os1, a1, a2, a3, a4⟩ := h1
  obtain ⟨P2, os2, b1, b2, b3, b4⟩ := h2
  have hos : os1.length = K := by
    have h := hK (List.replicate L false) (by simp)
    rw [← a4 _ (by simp), List.length_map] at h
    exact h
  set r := fun i => if i < K then os1.getD i 0 else L + P1.length + (i - K) with hr
  have key : ∀ v : List Bool, v.length = L → _ := fun v hv =>
    relabel L P1.length K os1 hos a3 (runG P1 v) (f v) (by rw [runG_length, hv]) (a4 v hv) P2 b1
  have k0 := key (List.replicate L false) (by simp)
  refine ⟨P1 ++ P2.map (gmap r), os2.map r, WF_append a1 k0.2.1, by simp; omega, ?_, ?_⟩
  · intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    have := k0.1 i (b3 i hi)
    simp only [List.length_append, List.length_map]
    rw [← Nat.add_assoc]
    exact this
  · intro v hv
    dsimp only
    rw [← b4 (f v) (hK v hv), List.map_map, runG_append]
    apply List.map_congr_left
    intro i hi
    exact (key v hv).2.2 i (b3 i hi)

lemma Prog.append {L f g B1 B2} (h1 : Prog L f B1) (h2 : Prog L g B2) :
    Prog L (fun v => f v ++ g v) (B1 + B2) := by
  obtain ⟨P1, os1, a1, a2, a3, a4⟩ := h1
  obtain ⟨P2, os2, b1, b2, b3, b4⟩ := h2
  set r := fun i => if i < L then (List.range L).getD i 0 else L + P1.length + (i - L) with hr
  have key : ∀ v : List Bool, v.length = L → _ := fun v hv =>
    relabel L P1.length L (List.range L) (by simp)
      (fun o ho => by rw [List.mem_range] at ho; omega) (runG P1 v) v (by rw [runG_length, hv])
      (by
        refine Eq.trans ?_ (map_getD_range v L hv)
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        exact runG_getD_lt _ _ _ (by omega)) P2 b1
  have k0 := key (List.replicate L false) (by simp)
  refine ⟨P1 ++ P2.map (gmap r), os1 ++ os2.map r, WF_append a1 k0.2.1, by simp; omega, ?_, ?_⟩
  · intro o ho
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 ho with ho | ho
    · have := a3 o ho; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      have := k0.1 i (b3 i hi)
      rw [← Nat.add_assoc]
      exact this
  · intro v hv
    dsimp only
    rw [List.map_append, ← a4 v hv, ← b4 v hv, List.map_map, runG_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      exact runG_getD_lt _ _ _ (by rw [runG_length, hv]; exact a3 i hi)
    · apply List.map_congr_left
      intro i hi
      exact (key v hv).2.2 i (b3 i hi)

lemma Prog.circuit {n : ℕ} (C : MCircuit n) : Prog n C.eval C.base.gates.length :=
  ⟨C.base.gates, C.outs, C.base.wf, le_rfl, C.outs_wf, fun v _ => by
    unfold MCircuit.eval
    rw [wires_eq]⟩

lemma Prog.toCircuit {L f B} (h : Prog L f B) (m : ℕ)
    (hm : ∀ v : List Bool, v.length = L → (f v).length = m) :
    ∃ C : MCircuit L, C.base.gates.length ≤ B ∧ C.outs.length = m ∧
      ∀ v : List Bool, v.length = L → C.eval v = f v := by
  obtain ⟨P, os, a1, a2, a3, a4⟩ := h
  refine ⟨{ base := ⟨P, a1⟩, outs := os, outs_wf := a3 }, a2, ?_, ?_⟩
  · have := hm (List.replicate L false) (by simp)
    rw [← a4 _ (by simp), List.length_map] at this
    exact this
  · intro v hv
    unfold MCircuit.eval
    rw [wires_eq]
    exact a4 v hv

/-! ## Wirings: every output bit is a constant or an input bit -/

def wire (c : List Bool) : Bool ⊕ ℕ → Bool := Sum.elim (fun b => b) (fun i => c.getD i false)

def Wiring (K : ℕ) (f : List Bool → List Bool) : Prop :=
  ∃ spec : List (Bool ⊕ ℕ), (∀ i, Sum.inr i ∈ spec → i < K) ∧
    ∀ c : List Bool, c.length = K → f c = spec.map (wire c)

lemma Wiring.const (K : ℕ) (s : List Bool) : Wiring K (fun _ => s) :=
  ⟨s.map Sum.inl, by simp, fun c _ => by simp [wire, Function.comp_def]⟩

lemma Wiring.bit (K i : ℕ) (h : i < K) : Wiring K (fun c => [c.getD i false]) :=
  ⟨[Sum.inr i], by simpa using h, fun c _ => rfl⟩

lemma Wiring.append {K f g} (h1 : Wiring K f) (h2 : Wiring K g) :
    Wiring K (fun c => f c ++ g c) := by
  obtain ⟨s1, a1, a2⟩ := h1
  obtain ⟨s2, b1, b2⟩ := h2
  refine ⟨s1 ++ s2, fun i hi => ?_, fun c hc => by simp [a2 c hc, b2 c hc]⟩
  rcases List.mem_append.1 hi with h | h
  exacts [a1 i h, b1 i h]

lemma Wiring.flatMap {α : Type} {K} (l : List α) (f : α → List Bool → List Bool)
    (h : ∀ a ∈ l, Wiring K (f a)) : Wiring K (fun c => l.flatMap (fun a => f a c)) := by
  induction l with
  | nil => simpa using Wiring.const K []
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih (fun b hb => h b (by simp [hb])))

lemma Wiring.proj (K a k : ℕ) (h : a + k ≤ K) :
    Wiring K (fun c => (List.range k).map (fun i => c.getD (a + i) false)) := by
  refine ⟨(List.range k).map (fun i => Sum.inr (a + i)), fun i hi => ?_, fun c _ => by
    simp [wire, Function.comp_def]⟩
  simp only [List.mem_map, List.mem_range, Sum.inr.injEq] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  omega

lemma Wiring.congr {K f g} (h : Wiring K f) (hfg : ∀ c : List Bool, c.length = K → f c = g c) :
    Wiring K g := by
  obtain ⟨s, a1, a2⟩ := h
  exact ⟨s, a1, fun c hc => (hfg c hc).symm.trans (a2 c hc)⟩

lemma Wiring.id (K : ℕ) : Wiring K (fun c => c) :=
  (Wiring.proj K 0 K (by omega)).congr (fun c hc => by
    simp only [Nat.zero_add]; exact map_getD_range c K hc)

lemma Wiring.take {K f} (N : ℕ) (h : Wiring K f) : Wiring K (fun c => (f c).take N) := by
  obtain ⟨s, a1, a2⟩ := h
  exact ⟨s.take N, fun i hi => a1 i (List.mem_of_mem_take hi), fun c hc => by
    simp [a2 c hc, List.map_take]⟩

lemma Wiring.double {K f} (h : Wiring K f) :
    Wiring K (fun c => (f c).flatMap (fun b => [true, b])) := by
  obtain ⟨s, a1, a2⟩ := h
  refine ⟨s.flatMap (fun e => [Sum.inl true, e]), fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.mem_flatMap, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false,
      false_or] at hi
    obtain ⟨e, he, rfl⟩ := hi
    exact a1 i he
  · simp only [a2 c hc, List.flatMap_map, List.map_flatMap]
    congr 1

lemma Wiring.tup_nil (K : ℕ) : Wiring K (fun _ => QAdvFew.PoQOracle.tup []) := Wiring.const K _

lemma Wiring.tup_cons {K u} {l : List Bool → List (List Bool)} (h1 : Wiring K u)
    (h2 : Wiring K (fun c => QAdvFew.PoQOracle.tup (l c))) :
    Wiring K (fun c => QAdvFew.PoQOracle.tup (u c :: l c)) := by
  have := (h1.double.append (Wiring.const K [false, false])).append h2
  exact this.congr (fun c _ => by simp [QAdvFew.PoQOracle.tup, List.flatMap_cons])

lemma Wiring.padIn {K f} (N : ℕ) (h : Wiring K f) : Wiring K (fun c => LaconicBarrier.padIn N (f c)) :=
  (h.append (Wiring.const K (true :: List.replicate N false))).take N

lemma Wiring.prog {K f} (h : Wiring K f) : Prog K f 4 := by
  obtain ⟨s, a1, a2⟩ := h
  have h1 : Prog K (fun v => v ++ [true, false]) 4 := by
    have := (Prog.id K).append (Prog.formulas K [Fm.tru, fls] 2
      (by simp [Fm.Below, fls]) (by simp [Fm.sz, fls]))
    exact (this.mono (by simp)).congr (fun v _ => by simp [Fm.ev])
  let idx : Bool ⊕ ℕ → ℕ := Sum.elim (fun b => cond b K (K + 1)) (fun i => i)
  have h2 := Prog.select (K + 2) (s.map idx) (by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    rcases e with b | j
    · cases b <;> simp [idx]
    · have := a1 j he
      simp only [idx, Sum.elim_inr]; omega)
  refine ((h1.comp h2 (fun v hv => by simp [hv])).mono (by omega)).congr (fun v hv => ?_)
  rw [a2 v hv, List.map_map]
  apply List.map_congr_left
  intro e he
  rcases e with b | j
  · cases b
    · simp [idx, wire, List.getD_eq_getElem?_getD, hv]
    · simp [idx, wire, List.getD_eq_getElem?_getD, hv]
  · have := a1 j he
    simp only [Function.comp, idx, Sum.elim_inr, wire]
    rw [List.getD_append _ _ _ _ (by omega)]

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# A universal circuit for padded circuit codes
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-! ## Reading the code -/

def enc (u : List Bool) : List Bool := u.flatMap (fun b => [true, b])

lemma enc_length (u : List Bool) : (enc u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [enc, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

lemma enc_get (u : List Bool) : ∀ j < u.length,
    (enc u).getD (2 * j) false = true ∧ (enc u).getD (2 * j + 1) false = u.getD j false := by
  induction u with
  | nil => intro j hj; simp at hj
  | cons a u ih =>
    intro j hj
    have e : enc (a :: u) = true :: a :: enc u := by simp [enc]
    cases j with
    | zero => simp [e]
    | succ j =>
      have h := ih j (by simpa using hj)
      have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      rw [e, e1]
      simpa only [List.getD_cons_succ] using h

lemma getD_app_r (a b : List Bool) (p q : ℕ) (h : p = a.length + q) :
    (a ++ b).getD p false = b.getD q false := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

lemma getD_app_l (a b : List Bool) (p : ℕ) (h : p < a.length) :
    (a ++ b).getD p false = a.getD p false := List.getD_append _ _ _ _ h

lemma flatMap_block {α : Type} (l : List α) (f : α → List Bool) (L : ℕ)
    (h : ∀ a ∈ l, (f a).length = L) :
    (l.flatMap f).length = l.length * L ∧
    ∀ (j : ℕ) (hj : j < l.length) (r : ℕ), r < L →
      (l.flatMap f).getD (j * L + r) false = (f l[j]).getD r false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨?_, ?_⟩
    · simp [List.flatMap_cons, ha, h1, Nat.add_mul, Nat.add_comm]
    · intro j hj r hr
      rw [List.flatMap_cons]
      cases j with
      | zero => rw [getD_app_l _ _ _ (by omega)]; simp
      | succ j =>
        rw [getD_app_r _ _ _ (j * L + r) (by rw [ha, Nat.succ_mul]; omega)]
        simpa using h2 j (by simpa using hj) r hr

lemma gateCode_length (β : ℕ) (g : Gate) : (gateCode β g).length = 3 + 2 * β := by
  cases g <;> simp [gateCode, binW] <;> omega

lemma binW_length (β v : ℕ) : (binW β v).length = β := by simp [binW]

lemma binW_getD (β v t : ℕ) (h : t < β) : (binW β v).getD t false = v.testBit (β - 1 - t) := by
  simp [binW, List.getD_eq_getElem?_getD, h]

/-! ## The code of a circuit -/

section Code
variable {n : ℕ} (P : MCircuit n)

abbrev gc : ℕ := P.base.gates.length

abbrev bw : ℕ := Nat.size (n + gc P)

abbrev cc : List Bool := circuitCode n (gc P) P.base

lemma cc_eq : cc P = P.base.gates.flatMap (gateCode (bw P)) := by
  simp [cc, circuitCode, List.flatten_eq_flatMap, List.flatMap_map, gc, bw]

lemma cc_length : (cc P).length = gc P * (3 + 2 * bw P) := by
  rw [cc_eq]
  exact (flatMap_block _ _ _ (fun g _ => gateCode_length _ g)).1

lemma cc_get (g : ℕ) (hg : g < gc P) (r : ℕ) (hr : r < 3 + 2 * bw P) :
    (cc P).getD (g * (3 + 2 * bw P) + r) false = (gateCode (bw P) (P.base.gates[g])).getD r false := by
  rw [cc_eq]
  exact (flatMap_block _ _ _ (fun g _ => gateCode_length _ g)).2 g hg r hr

def outBlk (β o : ℕ) : List Bool := enc (binW β o) ++ [false, false]

lemma outBlk_length (β o : ℕ) : (outBlk β o).length = 2 * β + 2 := by
  simp [outBlk, enc_length, binW_length]

lemma code_eq : P.code =
    enc (unary n) ++ ([false, false] ++ (enc (unary (gc P)) ++ ([false, false] ++
      (enc (cc P) ++ ([false, false] ++ P.outs.flatMap (outBlk (bw P))))))) := by
  have : ∀ l : List ℕ, (l.map (binW (bw P))).flatMap
      (fun u => u.flatMap (fun b => [true, b]) ++ [false, false]) = l.flatMap (outBlk (bw P)) := by
    intro l
    rw [List.flatMap_map]
    rfl
  unfold MCircuit.code QAdvFew.PoQOracle.tup
  rw [List.flatMap_append, this]
  simp [enc, List.flatMap_cons, gc, cc, bw]

def c0 (n s : ℕ) : ℕ := 2 * n + 2 * s + 4

variable (rest : List Bool)

lemma code_unary (j : ℕ) (hj : j < gc P) :
    (P.code ++ rest).getD (2 * n + 2 + 2 * j) false = true := by
  rw [code_eq]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (2 + 2 * j) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * j) (by simp),
    getD_app_l _ _ _ (by simp [enc_length, unary]; omega)]
  exact (enc_get _ j (by simpa [unary] using hj)).1

lemma code_unary_end :
    (P.code ++ rest).getD (2 * n + 2 + 2 * gc P) false = false := by
  rw [code_eq]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (2 + 2 * gc P) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * gc P) (by simp),
    getD_app_r _ _ _ 0 (by simp [enc_length, unary])]
  simp

lemma code_cc (i : ℕ) (hi : i < (cc P).length) :
    (P.code ++ rest).getD (c0 n (gc P) + 2 * i + 1) false = (cc P).getD i false := by
  rw [code_eq]
  simp only [List.append_assoc]
  unfold c0
  rw [getD_app_r _ _ _ (2 * gc P + 4 + 2 * i + 1) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * gc P + 2 + 2 * i + 1) (by simp; omega),
    getD_app_r _ _ _ (2 + 2 * i + 1) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * i + 1) (by simp; omega),
    getD_app_l _ _ _ (by rw [enc_length]; omega)]
  exact (enc_get _ i hi).2

lemma code_out (j : ℕ) (hj : j < P.outs.length) (t : ℕ) (ht : t < bw P) :
    (P.code ++ rest).getD
      (c0 n (gc P) + 2 * (gc P * (3 + 2 * bw P)) + 2 + j * (2 * bw P + 2) + 2 * t + 1) false
      = (binW (bw P) (P.outs[j])).getD t false := by
  obtain ⟨hl, hg⟩ := flatMap_block P.outs (outBlk (bw P)) _ (fun o _ => outBlk_length _ o)
  have hlt : j * (2 * bw P + 2) + (2 * t + 1) < P.outs.length * (2 * bw P + 2) := by
    have : (j + 1) * (2 * bw P + 2) ≤ P.outs.length * (2 * bw P + 2) :=
      Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul] at this
    omega
  rw [code_eq]
  simp only [List.append_assoc]
  unfold c0
  set q := j * (2 * bw P + 2) + (2 * t + 1) with hq
  have hcc := cc_length P
  rw [getD_app_r _ _ _ (2 * gc P + 4 + 2 * (cc P).length + 2 + q)
      (by simp [enc_length, unary, hcc]; omega),
    getD_app_r _ _ _ (2 * gc P + 2 + 2 * (cc P).length + 2 + q) (by simp; omega),
    getD_app_r _ _ _ (2 + 2 * (cc P).length + 2 + q) (by simp [enc_length, unary]; omega),
    getD_app_r _ _ _ (2 * (cc P).length + 2 + q) (by simp; omega),
    getD_app_r _ _ _ (2 + q) (by simp [enc_length]; omega),
    getD_app_r _ _ _ q (by simp),
    getD_app_l _ _ _ (by rw [hl]; exact hlt), hq, hg j hj (2 * t + 1) (by omega)]
  unfold outBlk
  rw [getD_app_l _ _ _ (by rw [enc_length, binW_length]; omega)]
  exact (enc_get _ t (by rw [binW_length]; exact ht)).2

lemma gc_le_code : gc P ≤ P.code.length := by
  rw [code_eq]
  simp [enc_length, unary]
  omega

end Code

/-! ## The evaluator formulas -/

section Eval
variable (n m W : ℕ)

def Af (i : ℕ) : Fm := if i < W then .var i else fls

lemma Af_below (k i : ℕ) (h : W ≤ k) : (Af W i).Below k := by
  unfold Af; split
  · simp only [Fm.Below]; omega
  · exact fls_below _

lemma Af_sz (i : ℕ) : (Af W i).sz ≤ 2 := by
  unfold Af; split <;> simp [Fm.sz]

lemma Af_ev (a t : List Bool) (ha : a.length = W) (i : ℕ) :
    (Af W i).ev (a ++ t) = a.getD i false := by
  unfold Af; split
  · rename_i h
    simp only [Fm.ev]
    rw [getD_app_l _ _ _ (by omega)]
  · rw [fls_ev, List.getD_eq_default _ _ (by omega)]

def isS (s : ℕ) : Fm :=
  .conj (conjL ((List.range s).map (fun j => Af W (2 * n + 2 + 2 * j))))
    (.neg (Af W (2 * n + 2 + 2 * s)))

def feq (β : ℕ) (pos : ℕ → Fm) (w : ℕ) : Fm :=
  conjL ((List.range β).map (fun t => if w.testBit (β - 1 - t) then pos t else .neg (pos t)))

def refF (β N : ℕ) (pos : ℕ → Fm) : Fm :=
  disjL ((List.range N).map (fun w => .conj (feq β pos w) (.var (W + w))))

def gateF (s g : ℕ) : Fm :=
  let β := Nat.size (n + s)
  let cb := fun i => Af W (c0 n s + 2 * i + 1)
  let base := g * (3 + 2 * β)
  let ty1 := cb (base + 1)
  let ty2 := cb (base + 2)
  let cv := cb (base + 3 + (β - 1))
  let r1 := refF W β (n + g) (fun t => cb (base + 3 + t))
  let r2 := refF W β (n + g) (fun t => cb (base + 3 + β + t))
  .disj (.disj (.conj (.conj (.neg ty1) (.neg ty2)) cv)
      (.conj (.conj (.neg ty1) ty2) (.neg r1)))
    (.disj (.conj (.conj ty1 (.neg ty2)) (.conj r1 r2))
      (.conj (.conj ty1 ty2) (.disj r1 r2)))

def outF' (s j : ℕ) : Fm :=
  let β := Nat.size (n + s)
  refF W β (n + s)
    (fun t => Af W (c0 n s + 2 * (s * (3 + 2 * β)) + 2 + j * (2 * β + 2) + 2 * t + 1))

lemma feq_below (k β : ℕ) (pos : ℕ → Fm) (w : ℕ) (h : ∀ t, (pos t).Below k) :
    (feq β pos w).Below k := by
  apply conjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨t, _, rfl⟩ := hf
  split
  · exact h t
  · exact h t

lemma feq_sz (β : ℕ) (pos : ℕ → Fm) (w : ℕ) (h : ∀ t, (pos t).sz ≤ 2) :
    (feq β pos w).sz ≤ β * 4 + 1 := by
  have := conjL_sz ((List.range β).map
    (fun t => if w.testBit (β - 1 - t) then pos t else .neg (pos t))) 3 (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨t, _, rfl⟩ := hf
    have := h t
    split
    · omega
    · simp only [Fm.sz]; omega)
  simpa [feq] using this

lemma refF_below (k β N : ℕ) (pos : ℕ → Fm) (h : ∀ t, (pos t).Below k) (hk : W + N ≤ k) :
    (refF W β N pos).Below k := by
  apply disjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨w, hw, rfl⟩ := hf
  refine ⟨feq_below _ _ _ _ h, ?_⟩
  simp only [Fm.Below]; omega

lemma refF_sz (β N : ℕ) (pos : ℕ → Fm) (h : ∀ t, (pos t).sz ≤ 2) :
    (refF W β N pos).sz ≤ N * (β * 4 + 5) + 2 := by
  have := disjL_sz ((List.range N).map (fun w => .conj (feq β pos w) (.var (W + w))))
    (β * 4 + 3) (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨w, _, rfl⟩ := hf
    have := feq_sz β pos w h
    simp only [Fm.sz]; omega)
  simp only [List.length_map, List.length_range] at this
  refine le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

lemma isS_below (k s : ℕ) (h : W ≤ k) : (isS n W s).Below k := by
  refine ⟨?_, Af_below W k _ h⟩
  apply conjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨t, _, rfl⟩ := hf
  exact Af_below W k _ h

lemma isS_sz (s : ℕ) : (isS n W s).sz ≤ s * 3 + 5 := by
  have := conjL_sz ((List.range s).map (fun j => Af W (2 * n + 2 + 2 * j))) 2 (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨t, _, rfl⟩ := hf
    exact Af_sz W _)
  simp only [List.length_map, List.length_range] at this
  have h2 := Af_sz W (2 * n + 2 + 2 * s)
  simp only [isS, Fm.sz]
  omega

lemma gateF_below (s g : ℕ) : (gateF n W s g).Below (W + n + g) := by
  have h : ∀ i, (Af W i).Below (W + n + g) := fun i => Af_below W _ i (by omega)
  have hr : ∀ β (pos : ℕ → Fm), (∀ t, (pos t).Below (W + n + g)) →
      (refF W β (n + g) pos).Below (W + n + g) :=
    fun β pos hp => refF_below W _ _ _ _ hp (by omega)
  simp only [gateF, Fm.Below]
  refine ⟨⟨⟨⟨h _, h _⟩, h _⟩, ⟨⟨h _, h _⟩, hr _ _ (fun _ => h _)⟩⟩,
    ⟨⟨⟨h _, h _⟩, hr _ _ (fun _ => h _), hr _ _ (fun _ => h _)⟩,
      ⟨⟨h _, h _⟩, hr _ _ (fun _ => h _), hr _ _ (fun _ => h _)⟩⟩⟩

lemma gateF_sz (s g : ℕ) :
    (gateF n W s g).sz ≤ 6 * ((n + g) * (Nat.size (n + s) * 4 + 5) + 2) + 60 := by
  have h := fun i => Af_sz W i
  have hr := fun (pos : ℕ → Fm) (hp : ∀ t, (pos t).sz ≤ 2) =>
    refF_sz W (Nat.size (n + s)) (n + g) pos hp
  simp only [gateF, Fm.sz]
  set β := Nat.size (n + s)
  set base := g * (3 + 2 * β)
  have h1 := hr (fun t => Af W (c0 n s + 2 * (base + 3 + t) + 1)) (fun _ => h _)
  have h2 := hr (fun t => Af W (c0 n s + 2 * (base + 3 + β + t) + 1)) (fun _ => h _)
  have h3 := h (c0 n s + 2 * (base + 1) + 1)
  have h4 := h (c0 n s + 2 * (base + 2) + 1)
  have h5 := h (c0 n s + 2 * (base + 3 + (β - 1)) + 1)
  omega

lemma outF'_below (s j : ℕ) : (outF' n W s j).Below (W + n + s) := by
  exact refF_below W _ _ _ _ (fun _ => Af_below W _ _ (by omega)) (by omega)

lemma outF'_sz (s j : ℕ) : (outF' n W s j).sz ≤ (n + s) * (Nat.size (n + s) * 4 + 5) + 2 :=
  refF_sz W _ _ _ (fun _ => Af_sz W _)

end Eval

/-! ## Semantics of the formulas on the code of a circuit -/

section Sem
variable {n : ℕ} (W : ℕ) (P : MCircuit n) (rest : List Bool)
  (ha : (P.code ++ rest).length = W)
include ha

lemma isS_ev (s : ℕ) (t : List Bool) :
    (isS n W s).ev (P.code ++ rest ++ t) = decide (s = gc P) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [isS, Fm.ev, Bool.and_eq_true, Bool.not_eq_true', conjL_ev]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Af_ev W _ _ ha] at h2
    rcases lt_trichotomy s (gc P) with h | h | h
    · rw [code_unary P rest s h] at h2; exact absurd h2 (by simp)
    · exact h
    · have := h1 (Af W (2 * n + 2 + 2 * gc P)) (by
        simp only [List.mem_map, List.mem_range]; exact ⟨_, h, rfl⟩)
      rw [Af_ev W _ _ ha, code_unary_end P rest] at this
      exact absurd this (by simp)
  · rintro rfl
    refine ⟨fun f hf => ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range] at hf
      obtain ⟨j, hj, rfl⟩ := hf
      rw [Af_ev W _ _ ha]
      exact code_unary P rest j hj
    · rw [Af_ev W _ _ ha]
      exact code_unary_end P rest

omit ha in
lemma refF_ev (β N w0 : ℕ) (pos : ℕ → Fm) (y vals : List Bool)
    (hpos : ∀ t < β, (pos t).ev y = (binW β w0).getD t false)
    (hw0 : w0 < N) (hN : N ≤ 2 ^ β)
    (hy : ∀ w < N, y.getD (W + w) false = vals.getD w false) :
    (refF W β N pos).ev y = vals.getD w0 false := by
  have hfeq : ∀ w < N, ((feq β pos w).ev y = true ↔ w = w0) := by
    intro w hw
    unfold feq
    rw [conjL_ev]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    have key : ∀ t < β, ((if w.testBit (β - 1 - t) = true then pos t else (pos t).neg).ev y = true
        ↔ w.testBit (β - 1 - t) = w0.testBit (β - 1 - t)) := by
      intro t ht
      have h := hpos t ht
      rw [binW_getD _ _ _ ht] at h
      split
      · rename_i hb; rw [h, hb]; exact eq_comm
      · rename_i hb
        have hb' : w.testBit (β - 1 - t) = false := by simpa using hb
        simp only [Fm.ev, h, Bool.not_eq_true', hb']
        exact eq_comm
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < β
      · have e : β - 1 - (β - 1 - i) = i := by omega
        have := (key (β - 1 - i) (by omega)).1 (hall _ (by omega))
        rwa [e] at this
      · have hp : 2 ^ β ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    · rintro rfl t ht
      exact (key t ht).2 rfl
  rw [Bool.eq_iff_iff]
  unfold refF
  rw [disjL_ev]
  constructor
  · rintro ⟨f, hf, he⟩
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨w, hw, rfl⟩ := hf
    simp only [Fm.ev, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := he
    rw [hfeq w hw] at h1
    subst h1
    rwa [hy w hw] at h2
  · intro h
    refine ⟨_, List.mem_map.2 ⟨w0, List.mem_range.2 hw0, rfl⟩, ?_⟩
    simp only [Fm.ev, Bool.and_eq_true]
    exact ⟨(hfeq w0 hw0).2 rfl, by rw [hy w0 hw0]; exact h⟩

lemma gateF_ev (g : ℕ) (hg : g < gc P) (vals : List Bool) :
    (gateF n W (gc P) g).ev (P.code ++ rest ++ vals) = gval vals (P.base.gates[g]) := by
  set a := P.code ++ rest with haa
  set β := bw P with hβ
  have hβ' : Nat.size (n + gc P) = β := rfl
  have hβ1 : 1 ≤ β := Nat.size_pos.2 (by omega)
  have hpow : n + gc P < 2 ^ β := Nat.lt_size_self _
  have hcb : ∀ r < 3 + 2 * β,
      (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + r) + 1)).ev (a ++ vals)
        = (gateCode β (P.base.gates[g])).getD r false := by
    intro r hr
    have hlen : g * (3 + 2 * β) + r < (cc P).length := by
      have e : bw P = β := rfl
      rw [cc_length, e]
      have : (g + 1) * (3 + 2 * β) ≤ gc P * (3 + 2 * β) := Nat.mul_le_mul_right _ hg
      rw [Nat.add_mul] at this
      omega
    rw [Af_ev W _ _ ha, haa, code_cc P rest _ hlen]
    exact cc_get P g hg r hr
  have hy : ∀ w < n + g, (a ++ vals).getD (W + w) false = vals.getD w false :=
    fun w _ => getD_app_r _ _ _ _ (by rw [ha])
  have hwf : ∀ i ∈ (P.base.gates[g]).refs, i < n + g := P.base.wf g hg
  have e1 : (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 1) + 1)).ev (a ++ vals) = _ :=
    hcb 1 (by omega)
  have e2 : (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 2) + 1)).ev (a ++ vals) = _ :=
    hcb 2 (by omega)
  have ec : (Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 3 + (β - 1)) + 1)).ev (a ++ vals)
      = (gateCode β (P.base.gates[g])).getD (3 + (β - 1)) false := by
    rw [Nat.add_assoc (g * (3 + 2 * β)) 3]
    exact hcb _ (by omega)
  have r1 : ∀ w0 w1 : ℕ, ∀ pre : List Bool, pre.length = 3 →
      gateCode β (P.base.gates[g]) = pre ++ binW β w0 ++ binW β w1 →
      (w0 < n + g →
        (refF W β (n + g) (fun t => Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 3 + t) + 1))).ev
          (a ++ vals) = vals.getD w0 false) ∧
      (w1 < n + g →
        (refF W β (n + g) (fun t => Af W (c0 n (gc P) + 2 * (g * (3 + 2 * β) + 3 + β + t) + 1))).ev
          (a ++ vals) = vals.getD w1 false) := by
    intro w0 w1 pre hpre hc
    constructor
    · intro hw
      refine refF_ev W β (n + g) w0 _ _ vals (fun t ht => ?_) hw (by omega) hy
      rw [Nat.add_assoc (g * (3 + 2 * β)) 3, hcb _ (by omega), hc,
        getD_app_l _ _ _ (by simp [binW_length, hpre, ht]), getD_app_r _ _ _ t (by rw [hpre])]
    · intro hw
      refine refF_ev W β (n + g) w1 _ _ vals (fun t ht => ?_) hw (by omega) hy
      have e : g * (3 + 2 * β) + 3 + β + t = g * (3 + 2 * β) + (3 + β + t) := by omega
      rw [e, hcb _ (by omega), hc, getD_app_r _ _ _ t (by simp [binW_length, hpre])]
  simp only [gateF, Fm.ev, hβ', e1, e2, ec]
  cases hgate : P.base.gates[g] with
  | const c =>
    have : (binW β (if c then 1 else 0)).getD (β - 1) false = c := by
      rw [binW_getD _ _ _ (by omega), Nat.sub_self]
      cases c <;> simp
    have e : (gateCode β (Gate.const c)).getD (3 + (β - 1)) false = c := by
      unfold gateCode
      dsimp only
      rw [getD_app_l _ _ _ (by simp [binW_length]; omega), getD_app_r _ _ _ (β - 1) (by simp)]
      exact this
    rw [e]
    simp [gateCode, gval]
  | not i =>
    have hi : i < n + g := hwf i (by rw [hgate]; simp [Gate.refs])
    have h := (r1 i 0 [true, false, true] rfl (by rw [hgate]; rfl)).1 hi
    rw [h]
    simp [gateCode, gval]
  | and i j =>
    have hi : i < n + g := hwf i (by rw [hgate]; simp [Gate.refs])
    have hj : j < n + g := hwf j (by rw [hgate]; simp [Gate.refs])
    have h := r1 i j [true, true, false] rfl (by rw [hgate]; rfl)
    rw [h.1 hi, h.2 hj]
    simp [gateCode, gval]
  | or i j =>
    have hi : i < n + g := hwf i (by rw [hgate]; simp [Gate.refs])
    have hj : j < n + g := hwf j (by rw [hgate]; simp [Gate.refs])
    have h := r1 i j [true, true, true] rfl (by rw [hgate]; rfl)
    rw [h.1 hi, h.2 hj]
    simp [gateCode, gval]

lemma outF'_ev (j : ℕ) (hj : j < P.outs.length) (vals : List Bool) :
    (outF' n W (gc P) j).ev (P.code ++ rest ++ vals) = vals.getD (P.outs[j]) false := by
  have hpow : n + gc P < 2 ^ bw P := Nat.lt_size_self _
  refine refF_ev W (bw P) (n + gc P) (P.outs[j]) _ _ vals (fun t ht => ?_)
    (P.outs_wf _ (List.getElem_mem hj)) (by omega)
    (fun w _ => getD_app_r _ _ _ _ (by rw [ha]))
  rw [Af_ev W _ _ ha]
  exact code_out P rest j hj t ht

end Sem

/-! ## The evaluator as a program -/

def runS (n W s : ℕ) : ℕ → List Bool → List Bool
  | 0, v => v
  | g + 1, v => runS n W s g v ++ [(gateF n W s g).ev (runS n W s g v)]

lemma runS_length (n W s g : ℕ) (v : List Bool) : (runS n W s g v).length = v.length + g := by
  induction g with
  | zero => rfl
  | succ g ih => simp [runS, ih, Nat.add_assoc]

lemma runS_prog (n W s B : ℕ) : ∀ g, (∀ i < g, (gateF n W s i).sz ≤ B) →
    Prog (W + n) (runS n W s g) (g * B) := by
  intro g
  induction g with
  | zero => intro _; exact (Prog.id (W + n)).mono (by omega)
  | succ g ih =>
    intro hB
    have h1 := ih (fun i hi => hB i (by omega))
    have h2 : Prog (W + n + g) (fun u => u ++ [(gateF n W s g).ev u]) (0 + B) := by
      refine (Prog.id _).append ?_
      have := Prog.formulas (W + n + g) [gateF n W s g] B
        (by simpa using gateF_below n W s g) (by simpa using hB g (by omega))
      exact (this.mono (by simp)).congr (fun _ _ => rfl)
    exact (h1.comp h2 (fun v hv => by rw [runS_length, hv])).mono (by rw [Nat.succ_mul]; omega)

/-- The output of the evaluator under the guess `s` for the number of gates. -/
def evS (n m W s : ℕ) (v : List Bool) : List Bool :=
  (List.range m).map (fun j => (Fm.conj (isS n W s) (outF' n W s j)).ev (runS n W s s v))

lemma evS_prog (n m W s B : ℕ) (hB : ∀ i < s, (gateF n W s i).sz ≤ B)
    (hB' : ∀ j, (Fm.conj (isS n W s) (outF' n W s j)).sz ≤ B) :
    Prog (W + n) (evS n m W s) (s * B + m * B) := by
  have h1 := runS_prog n W s B s hB
  have h2 := Prog.forms (W + n + s) m B (fun j => Fm.conj (isS n W s) (outF' n W s j))
    (fun j _ => ⟨isS_below n W _ s (by omega), outF'_below n W s j⟩) (fun j _ => hB' j)
  exact h1.comp h2 (fun v hv => by rw [runS_length, hv])

lemma prog_or {L f g B1 B2} (m : ℕ) (h1 : Prog L f B1) (h2 : Prog L g B2)
    (hf : ∀ v : List Bool, v.length = L → (f v).length = m)
    (hg : ∀ v : List Bool, v.length = L → (g v).length = m) :
    Prog L (fun v => (List.range m).map (fun j => (f v).getD j false || (g v).getD j false))
      (B1 + B2 + m * 3) := by
  have h3 := Prog.forms (m + m) m 3 (fun j => Fm.disj (.var j) (.var (m + j)))
    (fun j hj => by simp only [Fm.Below]; omega) (fun j _ => by simp [Fm.sz])
  refine ((h1.append h2).comp h3 (fun v hv => by rw [List.length_append, hf v hv, hg v hv])).congr
    (fun v hv => List.map_congr_left (fun j hj => ?_))
  rw [List.mem_range] at hj
  simp only [Fm.ev]
  rw [getD_app_l _ _ _ (by rw [hf v hv]; exact hj),
    getD_app_r _ _ (m + j) j (by rw [hf v hv])]

def anyS (n m W k : ℕ) (v : List Bool) : List Bool :=
  (List.range m).map (fun j => (List.range k).any (fun s => (evS n m W s v).getD j false))

lemma anyS_prog (n m W B : ℕ) : ∀ k, (∀ s < k, ∀ i < s, (gateF n W s i).sz ≤ B) →
    (∀ s < k, ∀ j, (Fm.conj (isS n W s) (outF' n W s j)).sz ≤ B) →
    Prog (W + n) (anyS n m W k) (m * 2 + k * (k * B + m * B + m * 3)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    have := Prog.forms (W + n) m 2 (fun _ => fls) (fun _ _ => fls_below _) (fun _ _ => le_rfl)
    exact (this.mono (by omega)).congr (fun v _ => by simp [anyS])
  | succ k ih =>
    intro h1 h2
    have p1 := ih (fun s hs => h1 s (by omega)) (fun s hs => h2 s (by omega))
    have p2 := evS_prog n m W k B (h1 k (by omega)) (h2 k (by omega))
    have p := prog_or m p1 p2 (fun v _ => by simp [anyS]) (fun v _ => by simp [evS])
    refine (p.mono ?_).congr (fun v _ => ?_)
    · rw [Nat.succ_mul]
      have : k * (k * B + m * B + m * 3) ≤ k * ((k + 1) * B + m * B + m * 3) :=
        Nat.mul_le_mul_left _ (by rw [Nat.succ_mul]; omega)
      have : k * B ≤ (k + 1) * B := Nat.mul_le_mul_right _ (by omega)
      omega
    · unfold anyS
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      rw [List.range_succ, List.any_append]
      simp [List.getD_eq_getElem?_getD, hj]

/-- The universal circuit: input `a ++ x` with `a` a padded code of length `W`. -/
def univ (n m W : ℕ) (v : List Bool) : List Bool := anyS n m W (W + 1) v

lemma univ_length (n m W : ℕ) (v : List Bool) : (univ n m W v).length = m := by
  simp [univ, anyS]

def uBound (M : ℕ) : ℕ := 1000 * M ^ 5

lemma univ_prog (n m W : ℕ) : Prog (W + n) (univ n m W) (uBound (n + m + W + 2)) := by
  set M := n + m + W + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hsize : ∀ s ≤ W, Nat.size (n + s) * 4 + 5 ≤ 7 * M := by
    intro s hs
    have : Nat.size (n + s) ≤ n + s := Nat.size_le.2 (Nat.lt_two_pow_self)
    omega
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have h4 : 4 ≤ M * M := Nat.mul_le_mul hM2 hM2
  have hprod : ∀ g s, g ≤ s → s ≤ W → (n + g) * (Nat.size (n + s) * 4 + 5) ≤ 7 * (M * M) := by
    intro g s h1 h2
    have := Nat.mul_le_mul (show n + g ≤ M by omega) (hsize s h2)
    have e : M * (7 * M) = 7 * (M * M) := by ring
    omega
  have p := anyS_prog n m W (100 * (M * M)) (W + 1) (by
    intro s hs i hi
    have := gateF_sz n W s i
    have := hprod i s (by omega) (by omega)
    omega) (by
    intro s hs j
    have h1 := isS_sz n W s
    have h2 := outF'_sz n W s j
    have h3 := hprod s s le_rfl (by omega)
    simp only [Fm.sz]
    omega)
  refine p.mono ?_
  set B := 100 * (M * M) with hB
  have hk : W + 1 ≤ M := by omega
  have hm : m ≤ M := by omega
  have e1 : (W + 1) * B ≤ M * B := Nat.mul_le_mul_right _ hk
  have e2 : m * B ≤ M * B := Nat.mul_le_mul_right _ hm
  have e3 : m * 3 ≤ M * B := Nat.mul_le_mul hm (by omega)
  have e4 : (W + 1) * ((W + 1) * B + m * B + m * 3) ≤ M * (3 * (M * B)) :=
    Nat.mul_le_mul hk (by omega)
  have e5 : M * (3 * (M * B)) = 300 * M ^ 4 := by rw [hB]; ring
  have e6 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have e7 : M ≤ M ^ 5 := Nat.le_self_pow (by omega) _
  unfold uBound
  omega

lemma runS_code {n : ℕ} (W : ℕ) (P : MCircuit n) (rest : List Bool)
    (ha : (P.code ++ rest).length = W) (x : List Bool) (hx : x.length = n) :
    ∀ g ≤ gc P, runS n W (gc P) g (P.code ++ rest ++ x)
      = P.code ++ rest ++ runG (P.base.gates.take g) x := by
  intro g
  induction g with
  | zero => intro _; simp [runS, runG]
  | succ g ih =>
    intro hg
    have hg' : g < gc P := by omega
    rw [runS, ih (by omega), gateF_ev W P rest ha g hg', List.append_assoc]
    congr 1
    rw [List.take_succ_eq_append_getElem hg', runG_snoc]

lemma univ_spec {n m : ℕ} (W : ℕ) (P : MCircuit n) (rest : List Bool)
    (ha : (P.code ++ rest).length = W) (hm : P.outs.length = m)
    (x : List Bool) (hx : x.length = n) :
    univ n m W (P.code ++ rest ++ x) = P.eval x := by
  have hs : gc P < W + 1 := by
    have := gc_le_code P
    rw [List.length_append] at ha
    omega
  have hev : ∀ s, ∀ j < m, (evS n m W s (P.code ++ rest ++ x)).getD j false
      = (decide (s = gc P) && (outF' n W s j).ev (runS n W s s (P.code ++ rest ++ x))) := by
    intro s j hj
    have : ∃ t, runS n W s s (P.code ++ rest ++ x) = P.code ++ rest ++ t := by
      have h : ∀ g, ∃ t, runS n W s g (P.code ++ rest ++ x) = P.code ++ rest ++ t := by
        intro g
        induction g with
        | zero => exact ⟨x, rfl⟩
        | succ g ih =>
          obtain ⟨t, ht⟩ := ih
          rw [runS, ht, List.append_assoc]
          exact ⟨_, rfl⟩
      exact h s
    obtain ⟨t, ht⟩ := this
    unfold evS
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some, Fm.ev]
    rw [ht, isS_ev W P rest ha]
  unfold univ anyS MCircuit.eval
  apply List.ext_getElem
  · simp [hm]
  · intro j h1 h2
    have hj : j < m := by simpa using h1
    have hj' : j < P.outs.length := by omega
    simp only [List.getElem_map, List.getElem_range]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    have key : (evS n m W (gc P) (P.code ++ rest ++ x)).getD j false
        = (P.wires x).getD (P.outs[j]) false := by
      rw [hev _ j hj, runS_code W P rest ha x hx _ le_rfl, outF'_ev W P rest ha j hj']
      simp only [decide_true, Bool.true_and]
      rw [wires_eq, List.take_of_length_le le_rfl]
    constructor
    · rintro ⟨s, _, h⟩
      rw [hev s j hj, Bool.and_eq_true, decide_eq_true_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [← key, hev _ j hj]
      simpa using h
    · intro h
      exact ⟨gc P, List.mem_range.2 hs, by rw [key]; exact h⟩

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# The hybrid template and the distinguisher circuits
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-! ## Comparisons -/

def iffF (a b : Fm) : Fm := .disj (.conj a b) (.conj (.neg a) (.neg b))

lemma iffF_ev (a b : Fm) (y : List Bool) : (iffF a b).ev y = (a.ev y == b.ev y) := by
  simp only [iffF, Fm.ev]
  cases a.ev y <;> cases b.ev y <;> rfl

def eqF (i j k : ℕ) : Fm :=
  conjL ((List.range k).map (fun t => iffF (.var (i + t)) (.var (j + t))))

lemma eqF_sz (i j k : ℕ) : (eqF i j k).sz ≤ k * 10 + 1 := by
  have := conjL_sz ((List.range k).map (fun t => iffF (.var (i + t)) (.var (j + t)))) 9 (by
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨t, _, rfl⟩ := hf
    simp [iffF, Fm.sz])
  simpa [eqF] using this

lemma eqF_below (N i j k : ℕ) (hi : i + k ≤ N) (hj : j + k ≤ N) : (eqF i j k).Below N := by
  apply conjL_below
  intro f hf
  simp only [List.mem_map, List.mem_range] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  have h1 : i + t < N := by omega
  have h2 : j + t < N := by omega
  exact ⟨⟨h1, h2⟩, ⟨h1, h2⟩⟩

lemma eqF_ev (y a b : List Bool) (i j : ℕ) (h : a.length = b.length)
    (hi : ∀ t < a.length, y.getD (i + t) false = a.getD t false)
    (hj : ∀ t < b.length, y.getD (j + t) false = b.getD t false) :
    (eqF i j a.length).ev y = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold eqF
  rw [conjL_ev]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, iffF_ev, Fm.ev, beq_iff_eq]
  constructor
  · intro hh
    apply List.ext_getElem h
    intro t h1 h2
    have := hh t h1
    rw [hi t h1, hj t h2] at this
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  · rintro rfl t ht
    rw [hi t ht, hj t ht]

/-! ## The template program -/

section Template
variable (n m Wa Wb : ℕ)

lemma map_range_getD (y : List Bool) (p : ℕ) (a : List Bool) (k : ℕ) (hk : a.length = k)
    (h : ∀ t < k, y.getD (p + t) false = a.getD t false) :
    (List.range k).map (fun t => y.getD (p + t) false) = a := by
  rw [← map_getD_range a k hk]
  exact List.map_congr_left (fun t ht => h t (List.mem_range.1 ht))

end Template

/-! ## The template circuit -/

lemma runG_consts (l : List Bool) : ∀ v : List Bool, runG (l.map Gate.const) v = v ++ l := by
  induction l with
  | nil => simp [runG]
  | cons b l ih =>
    intro v
    have : runG ((b :: l).map Gate.const) v = runG (l.map Gate.const) (v ++ [b]) := rfl
    rw [this, ih]
    simp

def constGates (K : ℕ) (c : List Bool) : List Gate :=
  (List.range K).map (fun i => Gate.const (c.getD i false))

lemma constGates_eq (K : ℕ) (c : List Bool) (h : c.length = K) :
    constGates K c = c.map Gate.const := by
  conv_rhs => rw [← map_getD_range c K h]
  simp [constGates, List.map_map, Function.comp_def]

def mkT (n K : ℕ) (P : List Gate) (os : List ℕ) (hP : WF (n + K) P)
    (ho : ∀ o ∈ os, o < n + K + P.length) (c : List Bool) : MCircuit n where
  base :=
    { gates := constGates K c ++ P
      wf := by
        have : WF n (constGates K c ++ P) := by
          refine WF_append (fun g hg i hi => ?_) (by simpa [constGates] using hP)
          simp [constGates, Gate.refs] at hi
        exact this }
  outs := os
  outs_wf := fun i hi => by
    have := ho i hi
    simp only [List.length_append, constGates, List.length_map, List.length_range]
    omega

section MkT
variable {n K : ℕ} {P : List Gate} {os : List ℕ} {hP : WF (n + K) P}
  {ho : ∀ o ∈ os, o < n + K + P.length}

lemma mkT_eval (c x : List Bool) (hc : c.length = K) :
    (mkT n K P os hP ho c).eval x = os.map (fun o => (runG P (x ++ c)).getD o false) := by
  unfold MCircuit.eval
  rw [wires_eq]
  simp only [mkT]
  rw [runG_append, constGates_eq K c hc, runG_consts]

end MkT

/-! ## Codes -/

lemma tup_append (l l' : List (List Bool)) :
    QAdvFew.PoQOracle.tup (l ++ l') = QAdvFew.PoQOracle.tup l ++ QAdvFew.PoQOracle.tup l' := by
  simp [QAdvFew.PoQOracle.tup, List.flatMap_append]

lemma tup_length (l : List (List Bool)) :
    (QAdvFew.PoQOracle.tup l).length = (l.map (fun u => 2 * u.length + 2)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : QAdvFew.PoQOracle.tup (a :: l) =
        enc a ++ [false, false] ++ QAdvFew.PoQOracle.tup l := by
      simp [QAdvFew.PoQOracle.tup, enc]
    rw [e]
    simp [ih, enc_length]
    omega

lemma code_length {n : ℕ} (C : MCircuit n) : C.code.length =
    2 * n + 2 * C.base.gates.length + 6 +
      2 * (C.base.gates.length * (3 + 2 * Nat.size (n + C.base.gates.length))) +
      C.outs.length * (2 * Nat.size (n + C.base.gates.length) + 2) := by
  have h := cc_length C
  unfold cc gc bw at h
  have : (C.outs.map (binW (Nat.size (n + C.base.gates.length)))).map (fun u => 2 * u.length + 2)
      = List.replicate C.outs.length (2 * Nat.size (n + C.base.gates.length) + 2) := by
    rw [List.map_map, ← List.map_const']
    exact List.map_congr_left (fun a _ => by simp [binW_length])
  unfold MCircuit.code
  rw [tup_length, List.map_append, List.sum_append, this, List.sum_replicate]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
    List.length_replicate, h, smul_eq_mul, gc, bw]
  ring

lemma size_le_code {n : ℕ} (C : MCircuit n) : C.size ≤ C.code.length := by
  rw [code_length, MCircuit.size]
  have : C.outs.length * 1 ≤ C.outs.length * (2 * Nat.size (n + C.base.gates.length) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma two_le_code {n : ℕ} (C : MCircuit n) : 2 ≤ C.code.length := by
  rw [code_length]; omega

lemma code_le {n : ℕ} (C : MCircuit n) : C.code.length ≤ 20 * (n + C.size + 2) ^ 2 := by
  rw [code_length]
  set g := C.base.gates.length with hg
  set o := C.outs.length with ho
  have hs : C.size = g + o := rfl
  set T := n + C.size + 2 with hT
  have hβ : Nat.size (n + g) ≤ T := le_trans (Nat.size_le.2 Nat.lt_two_pow_self) (by omega)
  have h1 : g * (3 + 2 * Nat.size (n + g)) ≤ T * (5 * T) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : o * (2 * Nat.size (n + g) + 2) ≤ T * (4 * T) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : T ≤ T * T := Nat.le_mul_self T
  have e1 : T * (5 * T) = 5 * (T * T) := by ring
  have e2 : T * (4 * T) = 4 * (T * T) := by ring
  rw [sq]
  omega

lemma code_wiring {n : ℕ} (K : ℕ) (C : List Bool → MCircuit n) (rest : List Gate) (os : List ℕ)
    (hg : ∀ c, (C c).base.gates = constGates K c ++ rest) (ho : ∀ c, (C c).outs = os) :
    Wiring K (fun c => (C c).code) := by
  set G := K + rest.length with hG
  set β := Nat.size (n + G) with hβ
  have hlen : ∀ c, (C c).base.gates.length = G := fun c => by
    rw [hg c]; simp [constGates, hG]
  have hcc : ∀ c, circuitCode n G (C c).base =
      (List.range K).flatMap (fun i => gateCode β (.const (c.getD i false)))
        ++ rest.flatMap (gateCode β) := by
    intro c
    unfold circuitCode
    rw [hlen c, Nat.sub_self, Nat.zero_mul, List.replicate_zero, List.append_nil, hg c, ← hβ]
    simp [constGates, List.map_map, List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def]
  have hcode : ∀ c, (C c).code = QAdvFew.PoQOracle.tup ([unary n, unary G]) ++
      QAdvFew.PoQOracle.tup [(List.range K).flatMap (fun i => gateCode β (.const (c.getD i false)))
        ++ rest.flatMap (gateCode β)] ++
      QAdvFew.PoQOracle.tup (os.map (binW β)) := by
    intro c
    unfold MCircuit.code
    rw [hlen c, ho c, ← hβ, hcc c, ← tup_append, ← tup_append]
    rfl
  refine Wiring.congr ?_ (fun c _ => (hcode c).symm)
  refine ((Wiring.const K _).append ?_).append (Wiring.const K _)
  refine Wiring.tup_cons (l := fun _ => []) ?_ (Wiring.tup_nil K)
  refine Wiring.append ?_ (Wiring.const K _)
  refine Wiring.flatMap _ _ (fun i hi => ?_)
  rw [List.mem_range] at hi
  have hbin : Wiring K (fun c => binW β (if c.getD i false = true then 1 else 0)) := by
    have : Wiring K (fun c => (List.finRange β).flatMap
        (fun j : Fin β => if β - 1 - (j : ℕ) = 0 then [c.getD i false] else [false])) := by
      refine Wiring.flatMap _ _ (fun j _ => ?_)
      split
      · exact Wiring.bit K i hi
      · exact Wiring.const K _
    refine this.congr (fun c _ => ?_)
    have e : binW β (if c.getD i false = true then 1 else 0) = (List.finRange β).map
        (fun j : Fin β => (if c.getD i false = true then 1 else 0 : ℕ).testBit (β - 1 - j)) := by
      rw [binW, List.ofFn_eq_map]
    rw [e, List.map_eq_flatMap]
    congr 1
    funext j
    split
    · rename_i h
      rw [h]
      cases c.getD i false <;> rfl
    · rename_i h
      cases c.getD i false
      · simp
      · simp only [if_true, List.cons.injEq, and_true]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [hd, Nat.testBit_succ]
        simp
  exact (((Wiring.const K [true, false, false]).append hbin).append
    (Wiring.const K (binW β 0))).congr (fun c _ => rfl)

/-! ## Reading padded outputs -/

lemma of_unpadOut (o : List Bool) (h : unpadOut o ≠ []) :
    ∃ j, o = unpadOut o ++ true :: List.replicate j false := by
  unfold unpadOut at h ⊢
  have hsplit := List.takeWhile_append_dropWhile (p := fun b => !b) (l := o.reverse)
  have htake : o.reverse.takeWhile (fun b => !b) =
      List.replicate (o.reverse.takeWhile (fun b => !b)).length false := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.mem_takeWhile_imp hb
    simpa using this
  cases hd : o.reverse.dropWhile (fun b => !b) with
  | nil => rw [hd] at h; simp at h
  | cons a r =>
    have ha : a = true := by
      have := List.head_dropWhile_not (fun b => !b) (l := o.reverse) (by rw [hd]; simp)
      simpa [hd] using this
    refine ⟨(o.reverse.takeWhile (fun b => !b)).length, ?_⟩
    rw [hd, htake, ha] at hsplit
    have := congrArg List.reverse hsplit
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.reverse_reverse, List.append_assoc, List.singleton_append] at this
    simpa using this.symm

lemma padIn_unpad (k : ℕ) (o : List Bool) (h : unpadOut o ≠ []) :
    padIn k (unpadOut o) =
      (List.range k).map (fun i => (o ++ [false]).getD (min i o.length) false) := by
  obtain ⟨j, hj⟩ := of_unpadOut o h
  set s := unpadOut o with hs
  have hpl : (padIn k s).length = k := by
    simp [padIn]
    omega
  apply List.ext_getElem
  · simp [hpl]
  intro i h1 h2
  have hik : i < k := by omega
  have e1 : (padIn k s)[i] = (s ++ true :: List.replicate k false).getD i false := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp [padIn]
  have e2 : (o ++ [false]).getD (min i o.length) false = o.getD i false := by
    by_cases hi : i < o.length
    · rw [Nat.min_eq_left hi.le, getD_app_l _ _ _ hi]
    · rw [Nat.min_eq_right (by omega), getD_app_r _ _ _ 0 (by omega),
        List.getD_eq_default o false (by omega : o.length ≤ i)]
      rfl
  simp only [List.getElem_map, List.getElem_range]
  rw [e1, e2, hj]
  have rep : ∀ a b : ℕ, (true :: List.replicate a false).getD b false
      = (true :: List.replicate 0 false).getD b false := by
    intro a b
    cases b with
    | zero => rfl
    | succ b =>
      have : ∀ c : ℕ, (List.replicate c false).getD b false = false := by
        intro c
        by_cases hb : b < c
        · simp [List.getD_eq_getElem?_getD, hb]
        · rw [List.getD_eq_default _ _ (by simpa using hb)]
      simp only [List.getD_cons_succ, this]
  by_cases hi : i < s.length
  · rw [getD_app_l _ _ _ hi, getD_app_l _ _ _ hi]
  · rw [getD_app_r _ _ _ (i - s.length) (by omega), getD_app_r _ _ _ (i - s.length) (by omega),
      rep k, rep j]

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# The distinguisher circuit of the security reductions
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

lemma prog_const (L : ℕ) (s : List Bool) : Prog L (fun _ => s) (s.length * 2) := by
  have := Prog.formulas L (s.map (fun b => lit (b = true))) 2 (by
    intro f hf
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hf
    exact lit_below _ _) (by
    intro f hf
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hf
    exact lit_sz _)
  refine (this.mono (by simp)).congr (fun v _ => ?_)
  rw [List.map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left (fun b _ => by cases b <;> simp)

/-! ## Front end: from `tup [kp, w]` to the input of the punctured-circuit machine -/

def alive (N j : ℕ) : Fm := conjL ((List.range j).map (fun t => inp N (2 * t)))

lemma alive_below (N j : ℕ) : (alive N j).Below N := by
  apply conjL_below
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
  exact inp_below _ _

lemma alive_sz (N j : ℕ) : (alive N j).sz ≤ j * 3 + 1 := by
  have := conjL_sz ((List.range j).map (fun t => inp N (2 * t))) 2 (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
    exact inp_sz _ _)
  simpa [alive] using this

def uF (N : ℕ) (P : List Bool) (r : ℕ) : Fm :=
  if r < P.length then lit (P.getD r false = true)
  else
    let t := r - P.length
    .disj (.conj (alive N (t / 2)) (inp N t))
      (.conj (lit (t % 2 = 0 ∧ 2 ≤ t)) (.conj (alive N (t / 2 - 1)) (.neg (alive N (t / 2)))))

def vF (N Lk j : ℕ) : Fm :=
  disjL ((List.range (Lk + 1)).map (fun L =>
    .conj (.conj (alive N L) (.neg (inp N (2 * L)))) (inp N (2 * L + 2 + 2 * j + 1))))

lemma uF_below (N : ℕ) (P : List Bool) (r : ℕ) : (uF N P r).Below N := by
  unfold uF
  split
  · exact lit_below _ _
  · exact ⟨⟨alive_below _ _, inp_below _ _⟩, lit_below _ _,
      alive_below _ _, alive_below _ _⟩

lemma uF_sz (N : ℕ) (P : List Bool) (r : ℕ) : (uF N P r).sz ≤ 9 * r + 20 := by
  unfold uF
  split
  · have := lit_sz (P.getD r false = true); omega
  · simp only [Fm.sz]
    have ht : r - P.length ≤ r := Nat.sub_le _ _
    set t := r - P.length
    have := alive_sz N (t / 2)
    have := alive_sz N (t / 2 - 1)
    have := inp_sz N t
    have := lit_sz (t % 2 = 0 ∧ 2 ≤ t)
    omega

lemma vF_below (N Lk j : ℕ) : (vF N Lk j).Below N := by
  apply disjL_below
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
  exact ⟨⟨alive_below _ _, inp_below _ _⟩, inp_below _ _⟩

lemma vF_sz (N Lk j : ℕ) : (vF N Lk j).sz ≤ (Lk + 1) * (3 * Lk + 20) + 2 := by
  have := disjL_sz ((List.range (Lk + 1)).map (fun L =>
      Fm.conj (.conj (alive N L) (.neg (inp N (2 * L)))) (inp N (2 * L + 2 + 2 * j + 1))))
    (3 * Lk + 19) (by
    intro f hf
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hf
    rw [List.mem_range] at hL
    have := alive_sz N L
    have := inp_sz N (2 * L)
    have := inp_sz N (2 * L + 2 + 2 * j + 1)
    simp only [Fm.sz]
    omega)
  simpa [vF] using this

section Front
variable (N Lk m : ℕ) (kp w : List Bool) (hkp : kp.length ≤ Lk) (hw : w.length = m)
  (hN : N = 2 * Lk + 2 * m + 5)
include hkp hw hN

lemma front_len : (QAdvFew.PoQOracle.tup [kp, w]).length < N := by
  rw [tup_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

omit hkp hw hN in
lemma tup_two : QAdvFew.PoQOracle.tup [kp, w] =
    QAdvFew.PoQOracle.tup [kp] ++ QAdvFew.PoQOracle.tup [w] := by
  rw [← tup_append]; rfl

omit hkp hw hN in
lemma tup_one (u : List Bool) : QAdvFew.PoQOracle.tup [u] = enc u ++ [false, false] := by
  simp [QAdvFew.PoQOracle.tup, enc]

lemma inp_y (i : ℕ) : (inp N i).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w]))
    = (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD i false :=
  inp_ev _ _ _ (padIn_length _ _ (front_len N Lk m kp w hkp hw hN))

lemma y_low (i : ℕ) (hi : i < 2 * kp.length + 2) :
    (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD i false
      = (QAdvFew.PoQOracle.tup [kp]).getD i false := by
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  rw [padIn_lt _ _ (front_len N Lk m kp w hkp hw hN) i (by
      rw [tup_two, List.length_append]; omega),
    tup_two, getD_app_l _ _ _ (by omega)]

lemma y_even (j : ℕ) (hj : j ≤ kp.length) :
    (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD (2 * j) false = decide (j < kp.length) := by
  rw [y_low N Lk m kp w hkp hw hN _ (by omega), tup_one]
  rcases lt_or_eq_of_le hj with h | h
  · rw [getD_app_l _ _ _ (by rw [enc_length]; omega), (enc_get kp j h).1]
    simp [h]
  · rw [getD_app_r _ _ _ 0 (by rw [enc_length]; omega)]
    simp [h]

lemma alive_y (j : ℕ) :
    (alive N j).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w])) = decide (j ≤ kp.length) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold alive
  rw [conjL_ev]
  constructor
  · intro h
    by_contra hc
    have := h (inp N (2 * kp.length))
      (List.mem_map.2 ⟨kp.length, List.mem_range.2 (by omega), rfl⟩)
    rw [inp_y N Lk m kp w hkp hw hN, y_even N Lk m kp w hkp hw hN _ le_rfl] at this
    simp at this
  · intro hj f hf
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
    rw [List.mem_range] at ht
    rw [inp_y N Lk m kp w hkp hw hN, y_even N Lk m kp w hkp hw hN _ (by omega)]
    simp; omega

lemma vF_y (j : ℕ) (hj : j < m) :
    (vF N Lk j).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w])) = w.getD j false := by
  have hval : (padIn N (QAdvFew.PoQOracle.tup [kp, w])).getD (2 * kp.length + 2 + 2 * j + 1) false
      = w.getD j false := by
    have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
      rw [tup_one]; simp [enc_length]
    have hl' : (QAdvFew.PoQOracle.tup [w]).length = 2 * w.length + 2 := by
      rw [tup_one]; simp [enc_length]
    rw [padIn_lt _ _ (front_len N Lk m kp w hkp hw hN) _ (by
        rw [tup_two, List.length_append]; omega),
      tup_two, getD_app_r _ _ _ (2 * j + 1) (by omega), tup_one,
      getD_app_l _ _ _ (by rw [enc_length]; omega)]
    exact (enc_get w j (by omega)).2
  have key : ∀ L, (Fm.conj (.conj (alive N L) (.neg (inp N (2 * L)))) (inp N (2 * L + 2 + 2 * j + 1))).ev
      (padIn N (QAdvFew.PoQOracle.tup [kp, w])) = true ↔
      L = kp.length ∧ w.getD j false = true := by
    intro L
    simp only [Fm.ev, Bool.and_eq_true, Bool.not_eq_true', alive_y N Lk m kp w hkp hw hN,
      inp_y N Lk m kp w hkp hw hN, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [y_even N Lk m kp w hkp hw hN L h1, decide_eq_false_iff_not] at h2
      have : L = kp.length := by omega
      subst this
      rw [hval] at h3
      exact ⟨rfl, h3⟩
    · rintro ⟨rfl, h⟩
      refine ⟨⟨le_rfl, ?_⟩, by rw [hval]; exact h⟩
      rw [y_even N Lk m kp w hkp hw hN _ le_rfl]
      simp
  rw [Bool.eq_iff_iff]
  unfold vF
  rw [disjL_ev]
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨L, _, rfl⟩ := List.mem_map.1 hf
    exact ((key L).1 he).2
  · intro h
    exact ⟨_, List.mem_map.2 ⟨kp.length, List.mem_range.2 (by omega), rfl⟩, (key _).2 ⟨rfl, h⟩⟩

lemma uF_y (P : List Bool) (r : ℕ) :
    (uF N P r).ev (padIn N (QAdvFew.PoQOracle.tup [kp, w]))
      = (P ++ QAdvFew.PoQOracle.tup [kp] ++ [true]).getD r false := by
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  unfold uF
  split
  · rename_i h
    rw [lit_ev, List.append_assoc, getD_app_l _ _ _ h]
    simp
  · rename_i h
    obtain ⟨t, rfl⟩ : ∃ t, r = P.length + t := ⟨r - P.length, by omega⟩
    simp only [Nat.add_sub_cancel_left, Fm.ev, lit_ev, alive_y N Lk m kp w hkp hw hN,
      inp_y N Lk m kp w hkp hw hN]
    rw [List.append_assoc, getD_app_r _ _ _ t rfl]
    rcases lt_trichotomy t (2 * kp.length + 2) with ht | ht | ht
    · have h1 : t / 2 ≤ kp.length := by omega
      have h2 : t / 2 - 1 ≤ kp.length := by omega
      rw [y_low N Lk m kp w hkp hw hN t ht, getD_app_l _ _ _ (by omega)]
      simp [h1]
    · have h1 : ¬ t / 2 ≤ kp.length := by omega
      have h2 : t / 2 - 1 ≤ kp.length := by omega
      have h3 : t % 2 = 0 ∧ 2 ≤ t := by omega
      rw [getD_app_r _ _ _ 0 (by omega)]
      simp [h1, h2, h3]
    · have h1 : ¬ t / 2 ≤ kp.length := by omega
      have h3 : ¬ ((t % 2 = 0 ∧ 2 ≤ t) ∧ t / 2 - 1 ≤ kp.length) := by omega
      rw [List.getD_eq_default (QAdvFew.PoQOracle.tup [kp] ++ [true]) false
        (by simp [hl]; omega : _ ≤ t)]
      simp only [h1, decide_false, Bool.false_and, Bool.false_or, Bool.not_false,
        Bool.and_true]
      rw [← Bool.decide_and, decide_eq_false h3]

end Front

lemma padIn_prefix (Np : ℕ) (s : List Bool) (h : s.length < Np) (r : ℕ) (hr : r < Np) :
    (padIn Np s).getD r false = (s ++ [true]).getD r false := by
  rcases lt_trichotomy r s.length with h' | h' | h'
  · rw [padIn_lt _ _ h r h', getD_app_l _ _ _ h']
  · subst h'
    rw [padIn_mark _ _ h, getD_app_r _ _ _ 0 (by omega)]
    rfl
  · rw [padIn_gt _ _ h r h', List.getD_eq_default _ _ (by simp; omega)]

/-- The front end as a program. -/
lemma front_prog (Lk m Np : ℕ) (P : List Bool) (hNp : P.length + 2 * Lk + 2 < Np) :
    ∃ f : List Bool → List Bool,
      Prog (2 * Lk + 2 * m + 5) f
        (Np * (9 * Np + 20) + m * ((Lk + 1) * (3 * Lk + 20) + 2)) ∧
      (∀ y, (f y).length = Np + m) ∧
      ∀ kp w : List Bool, kp.length ≤ Lk → w.length = m →
        f (padIn (2 * Lk + 2 * m + 5) (QAdvFew.PoQOracle.tup [kp, w]))
          = padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) ++ w := by
  set N := 2 * Lk + 2 * m + 5 with hN
  have h1 := Prog.forms N Np (9 * Np + 20) (uF N P) (fun j _ => uF_below _ _ _)
    (fun j hj => le_trans (uF_sz N P j) (by omega))
  have h2 := Prog.forms N m ((Lk + 1) * (3 * Lk + 20) + 2) (vF N Lk) (fun j _ => vF_below _ _ _)
    (fun j _ => vF_sz _ _ _)
  refine ⟨_, h1.append h2, fun y => by simp, fun kp w hkp hw => ?_⟩
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  have hs : (P ++ QAdvFew.PoQOracle.tup [kp]).length < Np := by
    rw [List.length_append]; omega
  congr 1
  · refine Eq.trans ?_ (map_getD_range _ Np (padIn_length _ _ hs))
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    rw [uF_y N Lk m kp w hkp hw hN, padIn_prefix _ _ hs r hr]
  · refine Eq.trans ?_ (map_getD_range _ m hw)
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact vF_y N Lk m kp w hkp hw hN j hj

/-- Front end, punctured-circuit machine and the constants of the other key. -/
lemma consts_prog (Lk m Np : ℕ) (P : List Bool) (hNp : P.length + 2 * Lk + 2 < Np)
    (CP : MCircuit Np) (pre post xs : List Bool) :
    ∃ f : List Bool → List Bool,
      Prog (2 * Lk + 2 * m + 5) f
        (2 * (Np * (9 * Np + 20) + m * ((Lk + 1) * (3 * Lk + 20) + 2)) + CP.base.gates.length
          + (pre.length + post.length + xs.length) * 2) ∧
      (∀ y, y.length = 2 * Lk + 2 * m + 5 →
        (f y).length = pre.length + CP.outs.length + post.length + m + xs.length) ∧
      ∀ kp w : List Bool, kp.length ≤ Lk → w.length = m →
        f (padIn (2 * Lk + 2 * m + 5) (QAdvFew.PoQOracle.tup [kp, w]))
          = pre ++ CP.eval (padIn Np (P ++ QAdvFew.PoQOracle.tup [kp])) ++ post ++ w ++ xs := by
  obtain ⟨f, hf, hfl, hfs⟩ := front_prog Lk m Np P hNp
  have take : Prog (Np + m) (fun z => CP.eval ((List.range Np).map (fun i => z.getD (0 + i) false)))
      CP.base.gates.length :=
    ((Prog.proj (Np + m) 0 Np (by omega)).comp (Prog.circuit CP) (fun _ _ => by simp)).mono
      (by omega)
  have rest := Prog.proj (Np + m) Np m le_rfl
  have g1 := hf.comp take (fun y _ => hfl y)
  have g2 := hf.comp rest (fun y _ => hfl y)
  have all := ((((prog_const (2 * Lk + 2 * m + 5) pre).append g1).append
    (prog_const (2 * Lk + 2 * m + 5) post)).append g2).append
    (prog_const (2 * Lk + 2 * m + 5) xs)
  refine ⟨_, all.mono (by omega), fun y _ => by simp [MCircuit.eval]; omega, ?_⟩
  intro kp w hkp hw
  have h := hfs kp w hkp hw
  have hl : (QAdvFew.PoQOracle.tup [kp]).length = 2 * kp.length + 2 := by
    rw [tup_one]; simp [enc_length]
  have hs : (P ++ QAdvFew.PoQOracle.tup [kp]).length < Np := by
    rw [List.length_append]; omega
  have hp := padIn_length Np _ hs
  simp only [h]
  have e1 : (List.range Np).map
      (fun i => (padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) ++ w).getD (0 + i) false)
        = padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) :=
    map_range_getD _ 0 _ Np hp (fun t ht => by rw [Nat.zero_add, getD_app_l _ _ _ (by omega)])
  have e2 : (List.range m).map
      (fun i => (padIn Np (P ++ QAdvFew.PoQOracle.tup [kp]) ++ w).getD (Np + i) false) = w :=
    map_range_getD _ Np w m hw (fun t _ => getD_app_r _ _ _ _ (by rw [hp]))
  rw [e1, e2]

/-! ## Back end: obfuscate the template and run the given distinguisher -/

lemma padTo_size {n : ℕ} (S : ℕ) (C : MCircuit n) (h : C.size ≤ S) : (padTo S C).size = S := by
  unfold padTo MCircuit.size at *
  simp only [List.length_append, List.length_replicate]
  omega

lemma coinAvg_cast (coins : ℕ → ℕ) (s S : ℕ) (h : s = S) (Q : (Fin (coins s) → Bool) → ℝ) :
    coinAvg (coins S) (fun ρ => Q (fun i => ρ (Fin.cast (congrArg coins h) i)))
      = coinAvg (coins s) Q := by
  subst h
  rfl

lemma obfPad_eq (O : MIOScheme) (lam n S : ℕ) (C : MCircuit n)
    (ρ : Fin (O.coins lam n S) → Bool) (h : (padTo S C).size = S) :
    obfPad O lam n S C ρ =
      O.obf lam n (padTo S C) (fun i => ρ (Fin.cast (congrArg (O.coins lam n) h) i)) := by
  unfold obfPad
  rw [dif_pos h]

lemma bits_cast {a b : ℕ} (h : a = b) (ρ : Fin b → Bool) :
    bits (fun i => ρ (Fin.cast h i)) = bits ρ := by
  subst h
  rfl

lemma back_prog (O : MIOScheme) (MO : OracleTM) (lam n S K : ℕ) (T : List Bool → MCircuit n)
    (hT : Wiring K (fun c => (padTo S (T c)).code))
    (hTs : ∀ c, (padTo S (T c)).size = S)
    (Lc : ℕ) (hLc : ∀ c, (padTo S (T c)).code.length = Lc)
    (No To : ℕ) (CO : MCircuit No)
    (hCO : ∀ (w : List (List Bool)) (out : List Bool),
        (QAdvFew.PoQOracle.tup w).length < No → RunsWithin MO w out To →
          unpadOut (CO.eval (padIn No (QAdvFew.PoQOracle.tup w))) = out)
    (hrun : ∀ (C : MCircuit n) (ρ : Fin (O.coins lam n C.size) → Bool), C.size = S →
      C.code.length = Lc →
      RunsWithin MO [unary lam, C.code, bits ρ] (O.obf lam n C ρ).code To)
    (hNo : 2 * (lam + Lc + O.coins lam n S) + 6 < No)
    (k : ℕ) (D : MCircuit k) (ρ : Fin (O.coins lam n S) → Bool) :
    ∃ f : List Bool → List Bool,
      Prog K f (CO.base.gates.length + D.base.gates.length + 10) ∧
      (∀ c, (f c).length = 1) ∧
      ∀ c : List Bool, c.length = K →
        accepts D (obfPad O lam n S (T c) ρ).code = if f c = [true] then 1 else 0 := by
  -- the obfuscator input
  have w1 : Wiring K (fun c => padIn No (QAdvFew.PoQOracle.tup
      [unary lam, (padTo S (T c)).code, bits ρ])) := by
    refine Wiring.padIn No ?_
    refine Wiring.tup_cons (l := fun c => [(padTo S (T c)).code, bits ρ]) (Wiring.const K _) ?_
    refine Wiring.tup_cons (l := fun _ => [bits ρ]) hT ?_
    exact Wiring.const K _
  set w := fun c => padIn No (QAdvFew.PoQOracle.tup [unary lam, (padTo S (T c)).code, bits ρ])
    with hw
  have htl : ∀ c, (QAdvFew.PoQOracle.tup [unary lam, (padTo S (T c)).code, bits ρ]).length < No := by
    intro c
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLc c, unary, bits,
      List.length_replicate, List.length_ofFn]
    omega
  have hwl : ∀ c, (w c).length = No := fun c => padIn_length _ _ (htl c)
  have p1 := w1.prog.comp (Prog.circuit CO) (fun c _ => hwl c)
  have hol : ∀ z, (CO.eval z).length = CO.outs.length := fun z => by simp [MCircuit.eval]
  set Wo := CO.outs.length with hWo
  have p2 := p1.append (prog_const K [false])
  have sel := Prog.select (Wo + 1) ((List.range k).map (fun i => min i Wo)) (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
    omega)
  have p3 := p2.comp sel (fun c _ => by rw [List.length_append, hol]; rfl)
  have p4 := p3.comp (Prog.circuit D) (fun c _ => by simp)
  have hd : Prog D.outs.length (fun z => [z.headD false]) 2 := by
    by_cases h : D.outs.length = 0
    · have := Prog.formulas D.outs.length [fls] 2 (by simp [fls_below]) (by simp)
      refine (this.mono (by simp)).congr (fun z hz => ?_)
      have : z = [] := List.length_eq_zero_iff.1 (hz.trans h)
      simp [this]
    · have := Prog.formulas D.outs.length [Fm.var 0] 2 (by
        simp only [List.mem_singleton, forall_eq, Fm.Below]; omega) (by simp [Fm.sz])
      refine (this.mono (by simp)).congr (fun z hz => ?_)
      cases z with
      | nil => simp at hz; omega
      | cons a z => simp [Fm.ev]
  have p5 := p4.comp hd (fun c _ => by simp [MCircuit.eval])
  refine ⟨_, p5.mono (by simp; omega), fun c => rfl, fun c hc => ?_⟩
  have key : ∀ (C : MCircuit n) (ρ' : Fin (O.coins lam n C.size) → Bool), C.size = S →
      C.code.length = Lc → bits ρ' = bits ρ → C.code = (padTo S (T c)).code →
      RunsWithin MO [unary lam, (padTo S (T c)).code, bits ρ] (O.obf lam n C ρ').code To := by
    intro C ρ' h1 h2 h3 h4
    have := hrun C ρ' h1 h2
    rwa [h3, h4] at this
  set ρ' : Fin (O.coins lam n (padTo S (T c)).size) → Bool :=
    fun i => ρ (Fin.cast (congrArg (O.coins lam n) (hTs c)) i) with hρ'
  have hb : bits ρ' = bits ρ := bits_cast _ ρ
  have hu := hCO _ _ (htl c) (key _ ρ' (hTs c) (hLc c) hb rfl)
  rw [obfPad_eq O lam n S (T c) ρ (hTs c), ← hρ']
  set code := (O.obf lam n (padTo S (T c)) ρ').code with hcode
  have hu' : unpadOut (CO.eval (w c)) = code := hu
  have hne : unpadOut (CO.eval (w c)) ≠ [] := by
    rw [hu']
    intro h
    have := two_le_code (O.obf lam n (padTo S (T c)) ρ')
    rw [← hcode, h] at this
    simp at this
  have hp := padIn_unpad k _ hne
  rw [hu', hol] at hp
  have e : (List.map (fun i => min i Wo) (List.range k)).map
      (fun i => (CO.eval (w c) ++ [false]).getD i false) = padIn k code := by
    rw [hp, List.map_map]
    rfl
  unfold accepts
  simp only [e, List.cons.injEq, and_true]

/-! ## The whole distinguisher -/

lemma dist_circuit {N K Bf Bb : ℕ} {f g : List Bool → List Bool} (hf : Prog N f Bf)
    (hg : Prog K g Bb) (hfl : ∀ y : List Bool, y.length = N → (f y).length = K)
    (hgl : ∀ c, (g c).length = 1) :
    ∃ D' : MCircuit N, D'.size ≤ Bf + Bb + 1 ∧
      ∀ s : List Bool, s.length < N → ∀ c : List Bool, c.length = K → f (padIn N s) = c →
        ∀ a : ℝ, a = (if g c = [true] then 1 else 0) → a = accepts D' s := by
  obtain ⟨D', h1, h2, h3⟩ := (hf.comp hg hfl).toCircuit 1 (fun y _ => hgl _)
  refine ⟨D', by unfold MCircuit.size; omega, fun s hs c _ hfc a ha => ?_⟩
  rw [ha]
  unfold accepts
  rw [h3 _ (padIn_length _ _ hs), hfc]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hgl c)
  rw [hb]
  cases b <;> simp

end Dev.Hybrid
end NearOptOWF
end

section
/-!
# Lemma 3.5 (Canetti–Chen–Reyzin): the hybrid argument
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Hybrid
open Dev.Formula Dev.Compiler

/-! ## Machines and polynomials -/

lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma runs_mono {M : OracleTM} {w : List (List Bool)} {out : List Bool} {t t' : ℕ}
    (h : t ≤ t') (hr : RunsWithin M w out t) : RunsWithin M w out t' := by
  have e : M.run ∅ t' (M.init (tupleEnc w)) = M.run ∅ t (M.init (tupleEnc w)) := by
    obtain ⟨d, rfl⟩ : ∃ d, t' = d + t := ⟨t' - t, by omega⟩
    unfold OracleTM.run
    rw [Function.iterate_add_apply]
    apply Function.iterate_fixed
    have : ((M.step ∅)^[t] (M.init (tupleEnc w))).state = M.qaccept ∨
        ((M.step ∅)^[t] (M.init (tupleEnc w))).state = M.qreject := hr.1
    have fix : ∀ c : M.Cfg, c.state = M.qaccept ∨ c.state = M.qreject → M.step ∅ c = c := by
      intro c hc
      unfold OracleTM.step
      exact if_pos hc
    exact fix _ this
  unfold RunsWithin OracleTM.HaltsWithin at *
  rw [e]
  exact hr

lemma runs_time {M : OracleTM} {w : List (List Bool)} {out : List Bool} {c E : ℕ}
    (hE : (QAdvFew.PoQOracle.tup w).length ≤ E)
    (hr : RunsWithin M w out (((tupleEnc w).length + 2) ^ c)) :
    RunsWithin M w out ((E + 2) ^ c) :=
  runs_mono (Nat.pow_le_pow_left (by have := tup_length_ge w; omega) _) hr

noncomputable def pR (c d : ℕ) (e : Polynomial ℕ) : Polynomial ℕ := (e + (e + 2) ^ c + 3) ^ d

lemma pR_eval (c d : ℕ) (e : Polynomial ℕ) (x : ℕ) :
    (pR c d e).eval x = (e.eval x + (e.eval x + 2) ^ c + 3) ^ d := by
  simp [pR]

/-- Outputs of a time-bounded machine are short. -/
lemma out_len (M : OracleTM) : ∃ d : ℕ, ∀ (w : List (List Bool)) (out : List Bool) (c E : ℕ),
    RunsWithin M w out (((tupleEnc w).length + 2) ^ c) →
    (QAdvFew.PoQOracle.tup w).length ≤ E → out.length ≤ (E + (E + 2) ^ c + 3) ^ d := by
  obtain ⟨d, hd⟩ := exists_circuit_of_oracleTM M
  refine ⟨d, fun w out c E hr hE => ?_⟩
  obtain ⟨C, h1, h2⟩ := hd (E + 1) ((E + 2) ^ c)
  have h := h2 w out (by omega) (runs_time hE hr)
  have hl : (unpadOut (C.eval (padIn (E + 1) (QAdvFew.PoQOracle.tup w)))).length ≤ C.outs.length := by
    unfold unpadOut
    rw [List.length_reverse, List.length_drop]
    refine le_trans (Nat.sub_le _ _) (le_trans (List.length_dropWhile_le _ _) ?_)
    simp [MCircuit.eval]
  rw [h] at hl
  have e : E + 1 + (E + 2) ^ c + 2 = E + (E + 2) ^ c + 3 := by omega
  rw [e] at h1
  unfold MCircuit.size at h1
  omega

/-! ## The points of `{0,1}ⁿ` in lexicographic order -/

def pts : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (pts n).map (false :: ·) ++ (pts n).map (true :: ·)

lemma pts_length (n : ℕ) : (pts n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pts, ih, pow_succ, Nat.mul_two]

lemma mem_pts (n : ℕ) : ∀ x : List Bool, x ∈ pts n ↔ x.length = n := by
  induction n with
  | zero => intro x; simp [pts]
  | succ n ih =>
    intro x
    simp only [pts, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [(ih y).1 hy]
    · intro h
      cases x with
      | nil => simp at h
      | cons a x =>
        have hx := (ih x).2 (by simpa using h)
        cases a
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩

/-! ## Averages -/

lemma ca_comm (a b : ℕ) (f : (Fin a → Bool) → (Fin b → Bool) → ℝ) :
    coinAvg a (fun x => coinAvg b (fun y => f x y))
      = coinAvg b (fun y => coinAvg a (fun x => f x y)) := by
  unfold coinAvg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

lemma ca_const (m : ℕ) (c : ℝ) : coinAvg m (fun _ => c) = c := by
  unfold coinAvg
  simp

lemma ca_le (m : ℕ) (f g : (Fin m → Bool) → ℝ) (ε : ℝ) (h : ∀ r, |f r - g r| ≤ ε) :
    |coinAvg m f - coinAvg m g| ≤ ε := by
  unfold coinAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
    div_le_iff₀ (by positivity)]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun r _ => h r)) ?_
  simp [mul_comm]

lemma funEquiv_padTo {n : ℕ} (S : ℕ) (C : MCircuit n) (x : List Bool) (hx : x.length = n) :
    (padTo S C).eval x = C.eval x := by
  unfold MCircuit.eval
  apply List.map_congr_left
  intro i hi
  have h := C.outs_wf i hi
  rw [wires_eq, wires_eq]
  simp only [padTo]
  rw [runG_append, runG_getD_lt]
  rw [runG_length, hx]
  exact h

/-- One use of the security of `iO`. -/
lemma io_step (O : MIOScheme) (lam n S k : ℕ) (D : MCircuit k) (ε : ℝ)
    (h : ∀ (C₀ C₁ : MCircuit n), FunEquiv C₀ C₁ → C₀.size = C₁.size → C₀.size = S →
        |coinAvg (O.coins lam n C₀.size) (fun ρ => accepts D (O.obf lam n C₀ ρ).code) -
          coinAvg (O.coins lam n C₁.size) (fun ρ => accepts D (O.obf lam n C₁ ρ).code)| ≤ ε)
    (C C' : MCircuit n) (hfe : ∀ x : List Bool, x.length = n → C.eval x = C'.eval x)
    (hC : C.size ≤ S) (hC' : C'.size ≤ S) :
    |coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C ρ).code) -
      coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C' ρ).code)| ≤ ε := by
  have e : ∀ C : MCircuit n, C.size ≤ S →
      coinAvg (O.coins lam n S) (fun ρ => accepts D (obfPad O lam n S C ρ).code)
        = coinAvg (O.coins lam n (padTo S C).size)
          (fun ρ => accepts D (O.obf lam n (padTo S C) ρ).code) := by
    intro C hC
    have hs := padTo_size S C hC
    simp only [obfPad_eq O lam n S C _ hs]
    exact coinAvg_cast (O.coins lam n) (padTo S C).size S hs
      (fun ρ => accepts D (O.obf lam n (padTo S C) ρ).code)
  rw [e C hC, e C' hC']
  refine h (padTo S C) (padTo S C') (fun x hx => ?_)
    (by rw [padTo_size S C hC, padTo_size S C' hC']) (padTo_size S C hC)
  rw [funEquiv_padTo S C x hx, funEquiv_padTo S C' x hx]
  exact hfe x hx

lemma eps_le (lam : ℕ) (hl : 1 ≤ lam) (c δ : ℝ) (h : c ≤ δ) :
    (2 : ℝ) ^ (-(lam : ℝ) ^ δ) ≤ (2 : ℝ) ^ (-(lam : ℝ) ^ c) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply neg_le_neg
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) h

/-! ## Bounds for one puncturable PRF -/

/-- What the efficiency and correctness of a puncturable PRF give, uniformly. -/
lemma pprf_data (F : PPRF) (hF : F.IsSubexpPPRF) :
    ∃ codeP LP CP : Polynomial ℕ,
      (∀ (lam n m : ℕ) (k : Fin (F.keyLen lam n m) → Bool),
        (F.circ lam n m k).size ≤ codeP.eval (lam + n + m)) ∧
      (∀ (lam n m : ℕ) (k : Fin (F.keyLen lam n m) → Bool) (xs : List Bool), xs.length = n →
        (F.punc lam n m k xs).length ≤ LP.eval (lam + n + m)) ∧
      (∀ lam n m : ℕ, ∃ C : MCircuit (2 * (lam + n + m) + 2 * LP.eval (lam + n + m) + 9),
        C.base.gates.length + C.outs.length ≤ CP.eval (lam + n + m) ∧
        ∀ (k : Fin (F.keyLen lam n m) → Bool) (xs : List Bool), xs.length = n →
          ∃ rest : List Bool,
            C.eval (padIn (2 * (lam + n + m) + 2 * LP.eval (lam + n + m) + 9)
              (QAdvFew.PoQOracle.tup [unary lam, unary n, unary m, F.punc lam n m k xs]))
            = (F.pcirc lam n m (F.punc lam n m k xs)).code ++ rest) := by
  obtain ⟨⟨q, hq⟩, ⟨c1, M1, h1⟩, ⟨c2, M2, h2⟩, ⟨c3, M3, h3⟩, _, _, _⟩ := hF
  obtain ⟨d1, hd1⟩ := out_len M1
  obtain ⟨d2, hd2⟩ := out_len M2
  obtain ⟨d3, hd3⟩ := exists_circuit_of_oracleTM M3
  set codeP := pR c1 d1 (2 * Polynomial.X + 2 * q + 8) with hcodeP
  set LP := pR c2 d2 (4 * Polynomial.X + 2 * q + 10) with hLP
  set e3 : Polynomial ℕ := 2 * Polynomial.X + 2 * LP + 8 with he3
  set CP := pR c3 d3 e3 with hCP
  have hpunc : ∀ (lam n m : ℕ) (k : Fin (F.keyLen lam n m) → Bool) (xs : List Bool),
      xs.length = n → (F.punc lam n m k xs).length ≤ LP.eval (lam + n + m) := by
    intro lam n m k xs hxs
    have hr := h2 ⟨lam, n, m, (k, ⟨xs, hxs⟩)⟩
    dsimp only at hr
    rw [hLP, pR_eval]
    refine hd2 _ _ c2 _ hr ?_
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
      List.length_replicate, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, hxs]
    have := hq lam n m
    omega
  refine ⟨codeP, LP, CP, ?_, hpunc, ?_⟩
  · intro lam n m k
    have hr := h1 ⟨lam, n, m, k⟩
    dsimp only at hr
    refine le_trans (size_le_code _) ?_
    rw [hcodeP, pR_eval]
    refine hd1 _ _ c1 _ hr ?_
    rw [tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
      List.length_replicate, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have := hq lam n m
    omega
  · intro lam n m
    set s := lam + n + m with hs
    set N := 2 * s + 2 * LP.eval s + 9 with hN
    have heval : e3.eval s = 2 * s + 2 * LP.eval s + 8 := by
      rw [he3]; simp
    obtain ⟨C, hC1, hC2⟩ := hd3 N ((e3.eval s + 2) ^ c3)
    refine ⟨C, ?_, fun k xs hxs => ?_⟩
    · rw [hCP, pR_eval]
      have e : N + (e3.eval s + 2) ^ c3 + 2 = e3.eval s + (e3.eval s + 2) ^ c3 + 3 := by omega
      rw [e] at hC1
      exact hC1
    · have hr := h3 ⟨lam, n, m, (k, ⟨xs, hxs⟩)⟩
      dsimp only at hr
      have hl : (QAdvFew.PoQOracle.tup [unary lam, unary n, unary m, F.punc lam n m k xs]).length
          ≤ e3.eval s := by
        rw [heval, tup_length]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
          List.length_replicate]
        have := hpunc lam n m k xs hxs
        rw [← hs] at this
        omega
      have h := hC2 _ _ (by omega) (runs_time hl hr)
      have hne : unpadOut (C.eval (padIn N (QAdvFew.PoQOracle.tup
          [unary lam, unary n, unary m, F.punc lam n m k xs]))) ≠ [] := by
        rw [h]
        intro e
        have := two_le_code (F.pcirc lam n m (F.punc lam n m k xs))
        rw [e] at this
        simp at this
      obtain ⟨j, hj⟩ := of_unpadOut _ hne
      rw [h] at hj
      exact ⟨_, hj⟩

/-! ## The lemma -/

end Dev.Hybrid

end NearOptOWF
end

section
/-!
# Claim 4.6: the composed circuit `g ∘ h`
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim46
open Dev.Formula Dev.Compiler Dev.Hybrid

lemma mk_gates {n : ℕ} (gs : List Gate) (outs : List ℕ) (h : WF n gs) :
    (mkMCircuit n gs outs).base.gates = gs := by
  simp only [mkMCircuit]
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  exact if_pos (h i h2)

lemma mk_outs {n : ℕ} (gs : List Gate) (outs : List ℕ) (h : ∀ o ∈ outs, o < n + gs.length) :
    (mkMCircuit n gs outs).outs = outs := by
  simp only [mkMCircuit]
  rw [List.filter_eq_self]
  simpa using h

lemma runG_copies (l : List ℕ) : ∀ w : List Bool, (∀ o ∈ l, o < w.length) →
    runG (l.map (fun o => Gate.or o o)) w = w ++ l.map (fun o => w.getD o false) := by
  induction l with
  | nil => simp [runG]
  | cons a l ih =>
    intro w h
    have e : runG ((a :: l).map (fun o => Gate.or o o)) w
        = runG (l.map (fun o => Gate.or o o)) (w ++ [gval w (Gate.or a a)]) := rfl
    have eg : gval w (Gate.or a a) = w.getD a false := by simp [gval]
    rw [e, eg, ih _ (fun o ho => by
      have := h o (List.mem_cons_of_mem _ ho)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)]
    rw [List.append_assoc, List.map_cons, List.singleton_append]
    congr 2
    apply List.map_congr_left
    intro o ho
    exact List.getD_append _ _ _ _ (h o (List.mem_cons_of_mem _ ho))

lemma comp_facts {n N : ℕ} (g : MCircuit N) (h : MCircuit n) (hN : h.outs.length = N) :
    (∀ x : List Bool, x.length = n → (comp g h).eval x = g.eval (h.eval x)) ∧
    (comp g h).size ≤ h.base.gates.length + N + g.base.gates.length + g.outs.length := by
  set hg := h.base.gates with hhg
  set copies := h.outs.map (fun o => Gate.or o o) with hcop
  set off := n + hg.length with hoff
  set rel : ℕ → ℕ := fun w => if w < N then off + w else off + h.outs.length + (w - N) with hrel
  set sh := g.base.gates.map (gmap rel) with hsh
  have ecomp : comp g h = mkMCircuit n (hg ++ copies ++ sh) (g.outs.map rel) := by
    have e : sh = g.base.gates.map (fun gt => match gt with
        | .const b => Gate.const b
        | .not i => .not (rel i)
        | .and i j => .and (rel i) (rel j)
        | .or i j => .or (rel i) (rel j)) := by
      rw [hsh]
      apply List.map_congr_left
      intro gt _
      cases gt <;> rfl
    rw [e]
    rfl
  have hclen : copies.length = N := by simp [hcop, hN]
  have wf1 : WF n (hg ++ copies) := by
    refine WF_append h.base.wf (fun i hi j hj => ?_)
    simp only [hcop, List.getElem_map, Gate.refs, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at hj
    simp only [hcop, List.length_map] at hi
    have := h.outs_wf _ (List.getElem_mem hi)
    rw [← hhg] at this
    omega
  set os := (List.range N).map (fun i => off + i) with hos
  have hosl : os.length = N := by simp [hos]
  have erel : rel = fun i => if i < N then os.getD i 0 else n + (hg.length + N) + (i - N) := by
    funext i
    simp only [hrel]
    split
    · rename_i hi
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [hos]
    · rw [hN, hoff]
      omega
  have key : ∀ x : List Bool, x.length = n →
      (∀ i < N + g.base.gates.length, rel i < n + (hg.length + N) + g.base.gates.length) ∧
      WF (n + (hg.length + N)) sh ∧
      ∀ i < N + g.base.gates.length,
        (runG sh (runG (hg ++ copies) x)).getD (rel i) false
          = (runG g.base.gates (h.eval x)).getD i false := by
    intro x hx
    have hv : (runG (hg ++ copies) x).length = n + (hg.length + N) := by
      rw [runG_length, List.length_append, hclen, hx]
    have hu : os.map (fun o => (runG (hg ++ copies) x).getD o false) = h.eval x := by
      have hl : (runG hg x).length = off := by rw [runG_length, hx]
      have ec : runG (hg ++ copies) x = runG hg x ++ h.eval x := by
        rw [runG_append, hcop, runG_copies _ _ (fun o ho => by
          have := h.outs_wf o ho
          rw [← hhg] at this
          rw [hl]; omega)]
        unfold MCircuit.eval
        rw [wires_eq, ← hhg]
      have hel : (h.eval x).length = N := by simp [MCircuit.eval, hN]
      rw [ec, hos, List.map_map]
      refine Eq.trans ?_ (map_getD_range (h.eval x) N hel)
      apply List.map_congr_left
      intro i _
      exact getD_app_r _ _ _ i (by rw [hl])
    have r := relabel n (hg.length + N) N os hosl (fun o ho => by
      simp only [hos, List.mem_map, List.mem_range] at ho
      obtain ⟨i, hi, rfl⟩ := ho
      omega) (runG (hg ++ copies) x) (h.eval x) hv hu g.base.gates g.base.wf
    dsimp only at r
    have e2 : ∀ i, (if i < N then os.getD i 0 else n + (hg.length + N) + (i - N)) = rel i :=
      fun i => (congrFun erel i).symm
    simp only [e2] at r
    exact r
  have k0 := key (List.replicate n false) (by simp)
  have wfall : WF n (hg ++ copies ++ sh) := by
    refine WF_append wf1 ?_
    rw [List.length_append, hclen]
    exact k0.2.1
  have hlen : (hg ++ copies ++ sh).length = hg.length + N + g.base.gates.length := by
    simp only [List.length_append, hclen, hsh, List.length_map]
  have houts : ∀ o ∈ g.outs.map rel, o < n + (hg ++ copies ++ sh).length := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    have := k0.1 i (g.outs_wf i hi)
    rw [hlen]
    omega
  have eg := mk_gates (n := n) _ (g.outs.map rel) wfall
  have eo := mk_outs _ _ houts
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [ecomp]
    unfold MCircuit.eval
    rw [wires_eq, wires_eq, eg, eo, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [runG_append]
    have := (key x hx).2.2 i (g.outs_wf i hi)
    unfold MCircuit.eval at this
    rw [wires_eq] at this
    exact this
  · rw [ecomp]
    unfold MCircuit.size
    rw [eg, eo, hlen, List.length_map]

end Dev.Claim46
end NearOptOWF
end

section
/-!
# Claim 4.6: the `2^n` hybrid from `iO(F_k)` to `iO(G ∘ H_{k₂})`, for a fixed injective `H_{k₂}`
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim46
open Dev.Formula Dev.Compiler Dev.Hybrid

section Template
variable (n m Wa Wb N : ℕ) (e : List Bool → List Bool)

end Template

/-! ## The hybrids -/

end Dev.Claim46
end NearOptOWF
end

section
/-!
# Claim 4.6: `{iO(F)}` and `{iO(G ∘ H)}` are indistinguishable
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim46
open Dev.Formula Dev.Compiler Dev.Hybrid

/-! ## Averages -/

lemma ca_split (a b : ℕ) (f : (Fin (a + b) → Bool) → ℝ) :
    coinAvg (a + b) f = coinAvg a (fun x => coinAvg b (fun y => f (Fin.append x y))) := by
  have e : ∑ r : Fin (a + b) → Bool, f r
      = ∑ x : Fin a → Bool, ∑ y : Fin b → Bool, f (Fin.append x y) := by
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Fin.appendEquiv a b) f).symm
  unfold coinAvg
  rw [e, ← Finset.sum_div, div_div, pow_add, mul_comm ((2 : ℝ) ^ b)]

lemma ca_mono (m : ℕ) (f g : (Fin m → Bool) → ℝ) (h : ∀ r, f r ≤ g r) :
    coinAvg m f ≤ coinAvg m g := by
  unfold coinAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _ => h r)) (by positivity)

lemma ca_nonneg (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ r, 0 ≤ f r) : 0 ≤ coinAvg m f := by
  unfold coinAvg
  exact div_nonneg (Finset.sum_nonneg (fun r _ => h r)) (by positivity)

lemma ca_le_one (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ r, f r ≤ 1) : coinAvg m f ≤ 1 :=
  le_trans (ca_mono m f (fun _ => 1) h) (le_of_eq (ca_const m 1))

lemma ca_add (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => f r + g r) = coinAvg m f + coinAvg m g := by
  unfold coinAvg
  rw [Finset.sum_add_distrib, add_div]

lemma ca_sum {α : Type*} (s : Finset α) (m : ℕ) (f : α → (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => ∑ a ∈ s, f a r) = ∑ a ∈ s, coinAvg m (f a) := by
  unfold coinAvg
  rw [Finset.sum_comm, Finset.sum_div]

/-- A fixed string of length `m` is hit by a uniform one with probability `2^{-m}`. -/
lemma ca_point (m : ℕ) (s : List Bool) (hs : s.length = m) :
    coinAvg m (fun u => if s = bits u then 1 else 0) = 1 / 2 ^ m := by
  subst hs
  have e : ∀ u : Fin s.length → Bool, (s = bits u) ↔ s.get = u := by
    intro u
    unfold bits
    constructor
    · intro h
      have : List.ofFn s.get = List.ofFn u := by rw [List.ofFn_get]; exact h
      exact List.ofFn_injective this
    · rintro rfl
      exact (List.ofFn_get s).symm
  unfold coinAvg
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp

/-! ## `H_k` is injective except with small probability -/

def Inj (H : PPRF) (lam n : ℕ) (k : Fin (H.keyLen lam n (10 * n)) → Bool) : Prop :=
  ∀ x x' : List Bool, x.length = n → x'.length = n →
    (H.circ lam n (10 * n) k).eval x = (H.circ lam n (10 * n) k).eval x' → x = x'

open Classical in
lemma collision (H : PPRF) (hH : H.IsSubexpPPRF) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℕ, ∀ᶠ lam : ℕ in Filter.atTop, ∀ n : ℕ, n ≤ p.eval lam →
      coinAvg (H.keyLen lam n (10 * n)) (fun k => if Inj H lam n k then 0 else 1) ≤
        2 ^ n * 2 ^ n * (1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lam : ℝ) ^ δ)) := by
  obtain ⟨_, LP, CP, _, hpunc, hC⟩ := pprf_data H hH
  obtain ⟨_, _, _, _, hm, hcorr, δ, hδ, hsec⟩ := hH
  set pD : Polynomial ℕ :=
    2 * ((22 * Polynomial.X + 2 * LP + 9) * (9 * (22 * Polynomial.X + 2 * LP + 9) + 20)
        + 10 * Polynomial.X * ((LP + 1) * (3 * LP + 20) + 2))
      + CP + 2 * Polynomial.X + 1000 * (11 * Polynomial.X + CP + 2) ^ 5
      + 100 * Polynomial.X + 10 with hpD
  refine ⟨δ, hδ, fun p => ?_⟩
  set p' : Polynomial ℕ := pD.comp (Polynomial.X + 11 * p) + 11 * p with hp'
  filter_upwards [hsec p'] with lam hs n hn
  set s := lam + n + 10 * n with hs0
  have hp'e : p'.eval lam = pD.eval (lam + 11 * p.eval lam) + 11 * p.eval lam := by
    rw [hp']
    simp [Polynomial.eval_comp]
  have hn' : n ≤ p'.eval lam := by omega
  have h10n : 10 * n ≤ p'.eval lam := by omega
  have key : ∀ x x' : List Bool, x.length = n → x'.length = n → x ≠ x' →
      coinAvg (H.keyLen lam n (10 * n)) (fun k =>
        if (H.circ lam n (10 * n) k).eval x' = (H.circ lam n (10 * n) k).eval x then 1 else 0) ≤
        1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lam : ℝ) ^ δ) := by
    intro x x' hx hx' hne
    have hC' := hC lam n (10 * n)
    rw [← hs0] at hC'
    obtain ⟨Np, hNp⟩ : ∃ N, N = 2 * s + 2 * LP.eval s + 9 := ⟨_, rfl⟩
    rw [← hNp] at hC'
    obtain ⟨CPH, hCPH1, hCPH2⟩ := hC'
    set Wc := CPH.outs.length with hWc
    have hWcle : Wc ≤ CP.eval s := by omega
    set PP := QAdvFew.PoQOracle.tup [unary lam, unary n, unary (10 * n)] with hPP
    have hPPl : PP.length = 2 * s + 6 := by
      rw [hPP, tup_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
        List.length_replicate]
      omega
    obtain ⟨f, hf, hfl, hfs⟩ := consts_prog (LP.eval s) (10 * n) Np PP (by omega) CPH [] [] x'
    set K := Wc + 10 * n + n with hK
    -- the comparison
    have inA := (Prog.proj K 0 Wc (by omega)).append (Prog.proj K (Wc + 10 * n) n (by omega))
    have ev := inA.comp (univ_prog n (10 * n) Wc) (fun _ _ => by simp)
    have pw := Prog.proj K Wc (10 * n) (by omega)
    have both := ev.append pw
    have cmp := Prog.formulas (10 * n + 10 * n) [eqF 0 (10 * n) (10 * n)] (10 * n * 10 + 1) (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        exact eqF_below _ _ _ _ (by omega) (by omega)) (by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        exact eqF_sz _ _ _)
    have g := both.comp cmp (fun _ _ => by simp [univ_length])
    obtain ⟨D', hD1, hD2⟩ := dist_circuit hf g (fun y hy => by
      rw [hfl y hy, hK, hx']
      simp only [List.length_nil]
      omega) (fun _ => rfl)
    have hD : D'.size ≤ p'.eval lam := by
      refine le_trans hD1 ?_
      set t := lam + 11 * p.eval lam with ht
      have hst : s ≤ t := by omega
      have hnt : n ≤ t := by omega
      have hL : LP.eval s ≤ LP.eval t := poly_mono _ hst
      have hW : Wc ≤ CP.eval t := le_trans hWcle (poly_mono _ hst)
      have hg : CPH.base.gates.length ≤ CP.eval t := by
        have : CPH.base.gates.length ≤ CP.eval s := by omega
        exact le_trans this (poly_mono _ hst)
      have e : pD.eval t = 2 * ((22 * t + 2 * LP.eval t + 9) * (9 * (22 * t + 2 * LP.eval t + 9) + 20)
            + 10 * t * ((LP.eval t + 1) * (3 * LP.eval t + 20) + 2))
          + CP.eval t + 2 * t + 1000 * (11 * t + CP.eval t + 2) ^ 5 + 100 * t + 10 := by
        rw [hpD]; simp
      have h1 : Np * (9 * Np + 20) ≤
          (22 * t + 2 * LP.eval t + 9) * (9 * (22 * t + 2 * LP.eval t + 9) + 20) := by
        have : Np ≤ 22 * t + 2 * LP.eval t + 9 := by omega
        gcongr
      have h2 : 10 * n * ((LP.eval s + 1) * (3 * LP.eval s + 20) + 2) ≤
          10 * t * ((LP.eval t + 1) * (3 * LP.eval t + 20) + 2) := by gcongr
      have h3 : uBound (n + 10 * n + Wc + 2) ≤ 1000 * (11 * t + CP.eval t + 2) ^ 5 := by
        unfold uBound
        have : n + 10 * n + Wc + 2 ≤ 11 * t + CP.eval t + 2 := by omega
        gcongr
      simp only [List.length_nil, List.length_cons]
      rw [hp'e]
      omega
    have hsecx := hs n (10 * n) hn' h10n x hx _ D' hD
    have hacc : ∀ (k : Fin (H.keyLen lam n (10 * n)) → Bool) (w : List Bool), w.length = 10 * n →
        accepts D' (QAdvFew.PoQOracle.tup [H.punc lam n (10 * n) k x, w])
          = if (H.circ lam n (10 * n) k).eval x' = w then 1 else 0 := by
      intro k w hw
      have hkp : (H.punc lam n (10 * n) k x).length ≤ LP.eval s := hpunc lam n (10 * n) k x hx
      set a := CPH.eval (padIn Np (PP ++ QAdvFew.PoQOracle.tup [H.punc lam n (10 * n) k x]))
        with ha
      have hal : a.length = Wc := by simp [ha, MCircuit.eval, hWc]
      have hout : ∀ z, ((H.circ lam n (10 * n) k).eval z).length = 10 * n := fun z => by
        simp [MCircuit.eval, hm lam n (10 * n) k]
      have hu : univ n (10 * n) Wc (a ++ x') = (H.circ lam n (10 * n) k).eval x' := by
        obtain ⟨rest, hrest⟩ := hCPH2 k x hx
        have e : a = (H.pcirc lam n (10 * n) (H.punc lam n (10 * n) k x)).code ++ rest := by
          rw [← hrest, ha, hPP, ← tup_append]
          rfl
        have hc := hcorr lam n (10 * n) k x x' hx hx' (Ne.symm hne)
        have houts : (H.pcirc lam n (10 * n) (H.punc lam n (10 * n) k x)).outs.length = 10 * n := by
          have := congrArg List.length hc
          rw [hout] at this
          simpa [MCircuit.eval] using this
        rw [e, univ_spec Wc _ rest (by rw [← e]; exact hal) houts x' hx', hc]
      have hfv := hfs (H.punc lam n (10 * n) k x) w hkp hw
      simp only [List.nil_append, List.append_nil, ← ha] at hfv
      set c := a ++ w ++ x' with hc
      have hcl : c.length = K := by
        rw [hc, hK, List.length_append, List.length_append, hal, hw, hx']
      have eA : (List.range Wc).map (fun i => c.getD (0 + i) false) = a :=
        map_range_getD _ 0 _ Wc hal (fun t ht => by
          rw [Nat.zero_add, hc, List.append_assoc, getD_app_l _ _ _ (by omega)])
      have eW : (List.range (10 * n)).map (fun i => c.getD (Wc + i) false) = w :=
        map_range_getD _ Wc w (10 * n) hw (fun t ht => by
          rw [hc, List.append_assoc, getD_app_r _ _ _ t (by omega), getD_app_l _ _ _ (by omega)])
      have eX : (List.range n).map (fun i => c.getD (Wc + 10 * n + i) false) = x' :=
        map_range_getD _ (Wc + 10 * n) x' n hx' (fun t ht => by
          rw [hc, getD_app_r _ _ _ t (by simp [hal, hw])])
      refine (hD2 _ (front_len _ (LP.eval s) (10 * n) _ w hkp hw rfl) c hcl hfv _ ?_).symm
      simp only [eA, eW, eX, hu, List.map_cons, List.map_nil]
      set v := (H.circ lam n (10 * n) k).eval x' with hv
      have hvl : v.length = 10 * n := hout x'
      have heq : (eqF 0 (10 * n) (10 * n)).ev (v ++ w) = decide (v = w) := by
        have := eqF_ev (v ++ w) v w 0 (10 * n) (by omega) (fun t ht => by
          rw [Nat.zero_add, getD_app_l _ _ _ ht]) (fun t _ => getD_app_r _ _ _ _ (by rw [hvl]))
        rwa [hvl] at this
      rw [heq]
      simp
    have e1 : ∀ k, accepts D' (QAdvFew.PoQOracle.tup
        [H.punc lam n (10 * n) k x, (H.circ lam n (10 * n) k).eval x])
        = if (H.circ lam n (10 * n) k).eval x' = (H.circ lam n (10 * n) k).eval x then 1 else 0 :=
      fun k => hacc k _ (by simp [MCircuit.eval, hm lam n (10 * n) k])
    have e2 : ∀ k, coinAvg (10 * n) (fun u => accepts D' (QAdvFew.PoQOracle.tup
        [H.punc lam n (10 * n) k x, bits u])) = 1 / 2 ^ (10 * n) := by
      intro k
      have : ∀ u : Fin (10 * n) → Bool, accepts D' (QAdvFew.PoQOracle.tup
          [H.punc lam n (10 * n) k x, bits u])
          = if (H.circ lam n (10 * n) k).eval x' = bits u then 1 else 0 :=
        fun u => hacc k _ (by simp [bits])
      simp only [this]
      exact ca_point _ _ (by simp [MCircuit.eval, hm lam n (10 * n) k])
    simp only [e1, e2, ca_const] at hsecx
    have := (abs_le.1 hsecx).2
    linarith
  -- union bound
  set X := (pts n).toFinset with hX
  have hXc : X.card ≤ 2 ^ n := le_trans (List.toFinset_card_le _) (le_of_eq (pts_length n))
  have hmem : ∀ x : List Bool, x ∈ X ↔ x.length = n := fun x => by
    rw [hX, List.mem_toFinset, mem_pts]
  set E : List Bool → List Bool → (Fin (H.keyLen lam n (10 * n)) → Bool) → ℝ := fun x x' k =>
    if x ≠ x' ∧ (H.circ lam n (10 * n) k).eval x' = (H.circ lam n (10 * n) k).eval x then 1 else 0
    with hE
  have hE0 : ∀ x x' k, 0 ≤ E x x' k := fun x x' k => by
    simp only [hE]; split <;> norm_num
  have hun : ∀ k, (if Inj H lam n k then (0 : ℝ) else 1) ≤ ∑ x ∈ X, ∑ x' ∈ X, E x x' k := by
    intro k
    split
    · exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun x' _ => hE0 _ _ _))
    · rename_i h
      unfold Inj at h
      simp only [not_forall] at h
      obtain ⟨x, x', hx, hx', he, hne⟩ := h
      have h1 : E x x' k = 1 := by
        simp only [hE]
        exact if_pos ⟨hne, he.symm⟩
      rw [← h1]
      refine le_trans ?_ (Finset.single_le_sum
        (fun x _ => Finset.sum_nonneg (fun x' _ => hE0 x x' k)) ((hmem x).2 hx))
      exact Finset.single_le_sum (fun x' _ => hE0 x x' k) ((hmem x').2 hx')
  set B : ℝ := 1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lam : ℝ) ^ δ) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hpair : ∀ x ∈ X, ∀ x' ∈ X, coinAvg (H.keyLen lam n (10 * n)) (E x x') ≤ B := by
    intro x hx x' hx'
    by_cases h : x = x'
    · have : E x x' = fun _ => 0 := by
        funext k
        simp [hE, h]
      rw [this, ca_const]
      exact hB0
    · have : E x x' = fun k => if (H.circ lam n (10 * n) k).eval x'
          = (H.circ lam n (10 * n) k).eval x then 1 else 0 := by
        funext k
        simp [hE, h]
      rw [this]
      exact key x x' ((hmem x).1 hx) ((hmem x').1 hx') h
  refine le_trans (ca_mono _ _ _ hun) ?_
  rw [ca_sum]
  simp only [ca_sum]
  refine le_trans (Finset.sum_le_card_nsmul X _ (X.card • B) (fun x hx =>
    Finset.sum_le_card_nsmul X _ B (fun x' hx' => hpair x hx x' hx'))) ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  have : (X.card : ℝ) ≤ 2 ^ n := by exact_mod_cast hXc
  exact mul_le_mul_of_nonneg_right (mul_le_mul this this (by positivity) (by positivity)) hB0

/-! ## The claim -/

end Dev.Claim46

end NearOptOWF
end

section
/-!
# Claim 4.7: shared tools

A polynomial-size circuit that, reading the code of a circuit of variable length, simulates the
PPT inverter on it; and the resulting use of `iO` security.
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim47
open Dev.Formula Dev.Compiler Dev.Hybrid Dev.Claim46

/-! ## Programs -/

lemma prog_flat {α : Type} (L B : ℕ) (l : List α) (f : α → List Bool → List Bool)
    (h : ∀ a ∈ l, Prog L (f a) B) :
    Prog L (fun v => l.flatMap (fun a => f a v)) (l.length * B) := by
  induction l with
  | nil => exact (prog_const L []).mono (by simp)
  | cons a l ih =>
    have := (h a (by simp)).append (ih (fun b hb => h b (by simp [hb])))
    refine (this.mono (by simp [Nat.add_mul]; omega)).congr (fun v _ => by simp)

lemma prog_fm (L : ℕ) (f : Fm) (s : ℕ) (hb : f.Below L) (hs : f.sz ≤ s) :
    Prog L (fun v => [f.ev v]) s := by
  have := Prog.formulas L [f] s (by simpa using hb) (by simpa using hs)
  exact (this.mono (by simp)).congr (fun v _ => by simp)

/-- Compare the output of a program with a constant string. -/
lemma prog_eqConst {L K B : ℕ} {f : List Bool → List Bool} (hf : Prog L f B)
    (hK : ∀ v : List Bool, v.length = L → (f v).length = K) (s : List Bool) :
    Prog L (fun v => [decide (f v = s)]) (B + (5 * K + 3)) := by
  by_cases hs : s.length = K
  swap
  · refine ((prog_fm L fls 2 (fls_below _) (by simp [fls, Fm.sz])).mono (by omega)).congr
      (fun v hv => ?_)
    have : f v ≠ s := fun e => hs (by rw [← e]; exact hK v hv)
    simp [this, fls, Fm.ev]
  set F : Fm := conjL ((List.range K).map (fun i =>
    if s.getD i false = true then Fm.var i else .neg (.var i))) with hF
  have hFb : F.Below K := by
    refine conjL_below _ _ (fun g hg => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hi
    split <;> exact hi
  have hFs : F.sz ≤ 5 * K + 3 := by
    have := conjL_sz ((List.range K).map (fun i =>
      if s.getD i false = true then Fm.var i else .neg (.var i))) 4 (by
        intro g hg
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
        split <;> simp [Fm.sz])
    simp only [List.length_map, List.length_range] at this
    rw [hF]; omega
  refine (hf.comp (prog_fm K F _ hFb hFs) hK).congr (fun v hv => ?_)
  have hv' := hK v hv
  have : F.ev (f v) = decide (f v = s) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hF, conjL_ev]
    constructor
    · intro h
      refine List.ext_getElem (by omega) (fun i h1 h2 => ?_)
      have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
      rw [List.getD_eq_getElem _ _ h2] at this
      split at this
      · rename_i e
        simp only [Fm.ev, List.getD_eq_getElem _ _ h1] at this
        rw [this, e]
      · rename_i e
        simp only [Fm.ev, List.getD_eq_getElem _ _ h1, Bool.not_eq_true'] at this
        rw [this]
        simpa using e
    · intro h g hg
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
      rw [← h]
      split
      · rename_i e; exact e
      · rename_i e; simpa [Fm.ev] using e
  rw [this]

lemma prog_and {L B1 B2 : ℕ} {f g : List Bool → Bool} (h1 : Prog L (fun v => [f v]) B1) (h2 : Prog L (fun v => [g v]) B2) :
    Prog L (fun v => [f v && g v]) (B1 + B2 + 3) := by
  have := (h1.append h2).comp (prog_fm 2 (.conj (.var 0) (.var 1)) 3
    ⟨by simp [Fm.Below], by simp [Fm.Below]⟩ (by simp [Fm.sz])) (fun _ _ => rfl)
  exact this.congr (fun v _ => by simp [Fm.ev])

/-! ## Reading the length of a padded string -/

/-- On `padIn N s` (with `|s| < N`): is `|s| = n`? -/
def lenF (N n : ℕ) : Fm :=
  .conj (.var n) (conjL ((List.range (N - n - 1)).map (fun j => .neg (.var (n + 1 + j)))))

lemma lenF_below (N n : ℕ) (h : n < N) : (lenF N n).Below N := by
  refine ⟨h, conjL_below _ _ (fun g hg => ?_)⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  rw [List.mem_range] at hi
  show n + 1 + i < N
  omega

lemma lenF_sz (N n : ℕ) : (lenF N n).sz ≤ 4 * N + 5 := by
  have := conjL_sz ((List.range (N - n - 1)).map (fun j => Fm.neg (.var (n + 1 + j)))) 2 (by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
    simp [Fm.sz])
  simp only [List.length_map, List.length_range] at this
  simp only [lenF, Fm.sz]
  omega

lemma lenF_ev (N n : ℕ) (s : List Bool) (hs : s.length < N) (hn : n < N) :
    (lenF N n).ev (padIn N s) = decide (s.length = n) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [lenF, Fm.ev, Bool.and_eq_true, conjL_ev]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy s.length n with h | h | h
    · rw [padIn_gt N s hs n h] at h1
      exact absurd h1 (by simp)
    · exact h
    · have := h2 _ (List.mem_map.2 ⟨s.length - n - 1, List.mem_range.2 (by omega), rfl⟩)
      have e : n + 1 + (s.length - n - 1) = s.length := by omega
      simp only [Fm.ev, e, padIn_mark N s hs] at this
      exact absurd this (by simp)
  · intro h
    refine ⟨by rw [← h]; exact padIn_mark N s hs, fun g hg => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
    simp only [Fm.ev, padIn_gt N s hs _ (by omega : s.length < n + 1 + i), Bool.not_false]

lemma unpad_nil (o : List Bool) (h : unpadOut o = []) (i : ℕ) (hi : 1 ≤ i) :
    o.getD i false = false := by
  unfold unpadOut at h
  rw [List.reverse_eq_nil_iff] at h
  have hsplit := List.takeWhile_append_dropWhile (p := fun b => !b) (l := o.reverse)
  have htake : ∀ b ∈ o.reverse.takeWhile (fun b => !b), b = false := fun b hb => by
    simpa using List.mem_takeWhile_imp hb
  have hlen : (o.reverse.dropWhile (fun b => !b)).length ≤ 1 := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  have ho : o = (o.reverse.dropWhile (fun b => !b)).reverse
      ++ (o.reverse.takeWhile (fun b => !b)).reverse := by
    have := congrArg List.reverse hsplit
    rw [List.reverse_append, List.reverse_reverse] at this
    exact this.symm
  rw [ho, List.getD_append_right _ _ _ _ (by rw [List.length_reverse]; omega)]
  by_cases hb : i - (o.reverse.dropWhile (fun b => !b)).reverse.length
      < (o.reverse.takeWhile (fun b => !b)).reverse.length
  · rw [List.getD_eq_getElem _ _ hb]
    exact htake _ (List.mem_reverse.1 (List.getElem_mem hb))
  · exact List.getD_eq_default _ _ (by omega)

lemma unpad_len (o : List Bool) : (unpadOut o).length ≤ o.length := by
  unfold unpadOut
  rw [List.length_reverse, List.length_drop]
  refine le_trans (Nat.sub_le _ _) (le_trans (List.length_dropWhile_le _ _) ?_)
  simp

/-! ## Coins -/

lemma bits_take {a b : ℕ} (h : a ≤ b) (R : Fin b → Bool) :
    (bits R).take a = bits (fun i : Fin a => R (Fin.castLE h i)) := by
  unfold bits
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [Fin.castLE]

lemma ca_take (a b : ℕ) (h : a ≤ b) (G : List Bool → ℝ) :
    coinAvg a (fun r => G (bits r)) = coinAvg b (fun R => G ((bits R).take a)) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [ca_split]
  have : ∀ (x : Fin a → Bool) (y : Fin d → Bool),
      (bits (Fin.append x y)).take a = bits x := by
    intro x y
    unfold bits
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < a := by simpa using h2
      simp only [List.getElem_take, List.getElem_ofFn]
      exact Fin.append_left x y ⟨i, hi⟩
  simp only [this, ca_const]

lemma tupleEnc_three (a b c : List Bool) :
    (tupleEnc [a, b, c]).length = a.length + b.length + c.length + 2 := by
  simp [tupleEnc, List.intercalate]
  omega

/-! ## The inverter inside a circuit -/

lemma inv_dist (A : Inverter) (hA : A.IsPPT) : ∃ pA qR : Polynomial ℕ,
    ∀ (M n Lc : ℕ) (y : List Bool) (P : List Bool → Bool), 1 ≤ n → n ≤ M → Lc ≤ M →
      y.length ≤ M → Prog n (fun u => [P u]) M →
      (∀ c : List Bool, c.length ≤ Lc →
        A.coins (tupleEnc [unary n, c, y]).length ≤ qR.eval M) ∧
      ∀ R : Fin (qR.eval M) → Bool, ∃ D : MCircuit (Lc + 1), D.size ≤ pA.eval M ∧
        ∀ c : List Bool, c.length ≤ Lc →
          accepts D c =
            if (A.run [unary n, c, y]
                ((bits R).take (A.coins (tupleEnc [unary n, c, y]).length))).length = n ∧
              P (A.run [unary n, c, y]
                ((bits R).take (A.coins (tupleEnc [unary n, c, y]).length))) = true
            then 1 else 0 := by
  obtain ⟨⟨qA, hqA⟩, cA, MA, hMA⟩ := hA
  obtain ⟨dA, hdA⟩ := exists_circuit_of_oracleTM MA
  set qR : Polynomial ℕ := qA.comp (3 * Polynomial.X + 2) with hqR
  set pE : Polynomial ℕ := 2 * (3 * Polynomial.X + qR) + 8 with hpE
  set pCA : Polynomial ℕ := (pE + 1 + (pE + 2) ^ cA + 2) ^ dA with hpCA
  set pA : Polynomial ℕ :=
    (Polynomial.X + 1) * (5 * pCA + 20 * Polynomial.X + 100) + 4 * Polynomial.X + 100 with hpA
  refine ⟨pA, qR, fun M n Lc y P hn hnM hLM hyM hP => ?_⟩
  have hcoins : ∀ c : List Bool, c.length ≤ Lc →
      A.coins (tupleEnc [unary n, c, y]).length ≤ qR.eval M := by
    intro c hc
    refine le_trans (hqA _) ?_
    rw [hqR, Polynomial.eval_comp]
    refine poly_mono _ ?_
    rw [tupleEnc_three]
    simp [unary]
    omega
  refine ⟨hcoins, fun R => ?_⟩
  set E := pE.eval M with hE
  have hEe : E = 2 * (3 * M + qR.eval M) + 8 := by rw [hE, hpE]; simp
  set T := (E + 2) ^ cA with hT
  obtain ⟨CA, hCA1, hCA2⟩ := hdA (E + 1) T
  set Wo := CA.outs.length with hWo
  have hpCAe : pCA.eval M = (E + 1 + T + 2) ^ dA := by rw [hpCA, hT, hE]; simp
  have hWoM : Wo ≤ pCA.eval M := by
    rw [hpCAe]; refine le_trans ?_ hCA1; unfold MCircuit.size; omega
  have hCAg : CA.base.gates.length ≤ pCA.eval M := by
    rw [hpCAe]; refine le_trans ?_ hCA1; unfold MCircuit.size; omega
  set Nx := Wo + n + 1 with hNx
  set K := Lc + 1 with hK
  set rr : ℕ → List Bool := fun lc => (bits R).take (A.coins (n + lc + y.length + 2)) with hrr
  -- the branch for code length `lc`
  set res : ℕ → List Bool → Bool := fun lc z =>
    let w := padIn (E + 1) (QAdvFew.PoQOracle.tup [unary n, z.take lc, y, rr lc])
    let v := (List.range Nx).map (fun i => (CA.eval w ++ [false]).getD (min i Wo) false)
    (lenF K lc).ev z && ((lenF Nx n).ev v && P (v.take n)) with hres
  have hbranch : ∀ lc ∈ List.range K, Prog K (fun z => [res lc z])
      (5 * pCA.eval M + 20 * M + 90) := by
    intro lc hlc
    rw [List.mem_range] at hlc
    have w1 : Wiring K (fun z => padIn (E + 1)
        (QAdvFew.PoQOracle.tup [unary n, z.take lc, y, rr lc])) := by
      refine Wiring.padIn _ ?_
      refine Wiring.tup_cons (l := fun z => [z.take lc, y, rr lc]) (Wiring.const K _) ?_
      refine Wiring.tup_cons (l := fun _ => [y, rr lc]) (Wiring.take lc (Wiring.id K)) ?_
      exact Wiring.const K _
    have hwl : ∀ z : List Bool, z.length = K → (padIn (E + 1)
        (QAdvFew.PoQOracle.tup [unary n, z.take lc, y, rr lc])).length = E + 1 := by
      intro z hz
      refine padIn_length _ _ ?_
      rw [tup_length]
      have h1 : (z.take lc).length ≤ M := by rw [List.length_take]; omega
      have h2 : (rr lc).length ≤ qR.eval M := by simp [hrr, bits]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
        List.length_replicate]
      omega
    have p1 := w1.prog.comp (Prog.circuit CA) hwl
    have p2 := p1.append (prog_const K [false])
    have sel := Prog.select (Wo + 1) ((List.range Nx).map (fun i => min i Wo)) (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
      omega)
    have p3 := p2.comp sel (fun z _ => by
      rw [List.length_append]; simp [MCircuit.eval, hWo])
    have hlenok := prog_fm Nx (lenF Nx n) _ (lenF_below _ _ (by omega)) (lenF_sz Nx n)
    have htake := (Prog.proj Nx 0 n (by omega)).comp hP (fun _ _ => by simp)
    have q := prog_and hlenok htake
    have p4 := p3.comp q (fun z _ => by simp)
    have p5 := prog_and (prog_fm K (lenF K lc) _ (lenF_below _ _ hlc) (lenF_sz K lc)) p4
    refine (p5.mono ?_).congr (fun z hz => ?_)
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [hres, List.map_map, Function.comp_def]
      have e : ∀ v : List Bool, v.length = Nx →
          (List.range n).map (fun i => v.getD (0 + i) false) = v.take n := by
        intro v hv
        refine map_range_getD v 0 (v.take n) n (by simp [hv]; omega) (fun t ht => ?_)
        rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt ht]
      rw [e _ (by simp)]
  have all := prog_flat K _ (List.range K) (fun lc z => [res lc z]) hbranch
  set orF : Fm := disjL ((List.range K).map Fm.var) with horF
  have por := prog_fm K orF (3 * K + 2) (disjL_below _ _ (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      rw [List.mem_range] at hi
      exact hi)) (by
      have := disjL_sz ((List.range K).map Fm.var) 1 (by
        intro g hg
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
        simp [Fm.sz])
      simp only [List.length_map, List.length_range] at this
      rw [horF]; omega)
  have fm : ∀ z : List Bool, (List.range K).flatMap (fun lc => [res lc z])
      = (List.range K).map (fun lc => res lc z) := fun z => by
    rw [List.map_eq_flatMap]
  have tot := all.comp por (fun z _ => by rw [fm]; simp)
  obtain ⟨D, hD1, hD2, hD3⟩ := tot.toCircuit 1 (fun _ _ => rfl)
  refine ⟨D, ?_, fun c hc => ?_⟩
  · have e : pA.eval M = (M + 1) * (5 * pCA.eval M + 20 * M + 100) + 4 * M + 100 := by
      rw [hpA]; simp
    have h1 : K * (5 * pCA.eval M + 20 * M + 90) ≤ (M + 1) * (5 * pCA.eval M + 20 * M + 100) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [List.length_range] at hD1
    unfold MCircuit.size
    omega
  · set z := padIn K c with hz
    have hcK : c.length < K := by omega
    have hzl : z.length = K := padIn_length _ _ hcK
    set x := A.run [unary n, c, y] ((bits R).take (A.coins (tupleEnc [unary n, c, y]).length))
      with hx
    have hlt : (tupleEnc [unary n, c, y]).length = n + c.length + y.length + 2 := by
      rw [tupleEnc_three]; simp [unary]
    have htc : z.take c.length = c := by
      rw [hz, padIn_eq K c hcK, List.take_left']
      rfl
    have hrc : rr c.length = (bits R).take (A.coins (tupleEnc [unary n, c, y]).length) := by
      rw [hlt]
    have hmain : res c.length z = (decide (x.length = n) && P x) := by
      have hle := hcoins c hc
      set r' : Fin (A.coins (tupleEnc [unary n, c, y]).length) → Bool :=
        fun i => R (Fin.castLE hle i) with hr'
      have hbr : bits r' = (bits R).take (A.coins (tupleEnc [unary n, c, y]).length) :=
        (bits_take hle R).symm
      have hrun := hMA ⟨[unary n, c, y], r'⟩
      dsimp only at hrun
      rw [hbr, ← hx, ← hrc] at hrun
      have hE' : (QAdvFew.PoQOracle.tup [unary n, c, y, rr c.length]).length ≤ E := by
        rw [tup_length]
        have h2 : (rr c.length).length ≤ qR.eval M := by simp [hrr, bits]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
          List.length_replicate]
        omega
      have hrun' : RunsWithin MA [unary n, c, y, rr c.length] x T := runs_time hE' hrun
      have hout := hCA2 _ _ (by omega) hrun'
      set w := padIn (E + 1) (QAdvFew.PoQOracle.tup [unary n, c, y, rr c.length]) with hw
      set o := CA.eval w with ho
      have hol : o.length = Wo := by simp [ho, MCircuit.eval, hWo]
      have hxW : x.length ≤ Wo := by
        rw [← hout, ← hol]; exact unpad_len _
      set v := (List.range Nx).map (fun i => (o ++ [false]).getD (min i Wo) false) with hv
      have hres' : res c.length z = ((lenF Nx n).ev v && P (v.take n)) := by
        have h1 : (lenF K c.length).ev z = true := by
          rw [hz, lenF_ev K _ c hcK hcK]; simp
        simp only [hres, htc, ← hw, ← ho, ← hv, h1, Bool.true_and]
      rw [hres']
      by_cases hx0 : x = []
      · have hvn : v.getD n false = false := by
          have : v.getD n false = (o ++ [false]).getD (min n Wo) false := by
            rw [hv, List.getD_eq_getElem _ _ (by simp; omega)]
            simp
          rw [this]
          by_cases h : n < Wo
          · rw [Nat.min_eq_left h.le, getD_app_l _ _ _ (by omega)]
            exact unpad_nil o (by rw [hout, hx0]) n hn
          · rw [Nat.min_eq_right (by omega), getD_app_r _ _ _ 0 (by omega)]
            rfl
        have h1 : (lenF Nx n).ev v = false := by
          simp only [lenF, Fm.ev, hvn, Bool.false_and]
        have h2 : decide (x.length = n) = false := by
          rw [hx0]; simp; omega
        rw [h1, h2, Bool.false_and, Bool.false_and]
      · have hne : unpadOut o ≠ [] := by rw [hout]; exact hx0
        have hpad := padIn_unpad Nx o hne
        rw [hout, hol, ← hv] at hpad
        have hxN : x.length < Nx := by omega
        rw [← hpad, lenF_ev Nx n x hxN (by omega)]
        by_cases h : x.length = n
        · have : (padIn Nx x).take n = x := by
            rw [padIn_eq Nx x hxN, List.take_left' h]
          rw [this]
        · simp [h]
    have hbit : D.eval z = [decide (x.length = n) && P x] := by
      rw [hD3 z hzl]
      simp only [fm]
      congr 1
      rw [Bool.eq_iff_iff]
      rw [horF, disjL_ev]
      have hg : ∀ lc < K, (Fm.var lc).ev ((List.range K).map (fun lc => res lc z)) = res lc z := by
        intro lc hlc
        simp only [Fm.ev]
        rw [List.getD_eq_getElem _ _ (by simpa using hlc)]
        simp
      constructor
      · rintro ⟨g, hg1, hg2⟩
        obtain ⟨lc, hlc, rfl⟩ := List.mem_map.1 hg1
        rw [List.mem_range] at hlc
        rw [hg lc hlc] at hg2
        have h1 : (lenF K lc).ev z = true := by
          simp only [hres, Bool.and_eq_true] at hg2
          exact hg2.1
        rw [hz, lenF_ev K lc c hcK hlc, decide_eq_true_iff] at h1
        rw [← h1, hmain] at hg2
        exact hg2
      · intro h
        refine ⟨.var c.length, List.mem_map.2 ⟨_, List.mem_range.2 hcK, rfl⟩, ?_⟩
        rw [hg _ hcK, hmain]
        exact h
    unfold accepts
    rw [← hz, hbit]
    simp only [List.headD_cons, Bool.and_eq_true, decide_eq_true_iff]

/-! ## The obfuscated code is short -/

lemma obf_len (O : MIOScheme) (hO : O.IsSubexpIO) : ∃ pL : Polynomial ℕ,
    ∀ (M lam n S : ℕ) (C : MCircuit n) (ρ : Fin (O.coins lam n S) → Bool),
      lam ≤ M → n ≤ M → S ≤ M → C.size ≤ S → (obfPad O lam n S C ρ).code.length ≤ pL.eval M := by
  obtain ⟨⟨qO, hqO⟩, ⟨cO, MO, hMO⟩, _, _⟩ := hO
  obtain ⟨d, hd⟩ := out_len MO
  set pE : Polynomial ℕ := 2 * Polynomial.X + 2 * (20 * (2 * Polynomial.X + 2) ^ 2)
    + 2 * qO.comp (3 * Polynomial.X) + 6 with hpE
  refine ⟨pR cO d pE, fun M lam n S C ρ hl hn hS hC => ?_⟩
  have hsz : (padTo S C).size = S := padTo_size S C hC
  rw [obfPad_eq O lam n S C ρ hsz, pR_eval]
  have hr := hMO ⟨lam, n, padTo S C, fun i => ρ (Fin.cast (congrArg (O.coins lam n) hsz) i)⟩
  dsimp only at hr
  refine hd _ _ cO _ hr ?_
  rw [bits_cast (congrArg (O.coins lam n) hsz) ρ, tup_length]
  have h1 : (padTo S C).code.length ≤ 20 * (2 * M + 2) ^ 2 := by
    refine le_trans (code_le _) ?_
    rw [hsz]
    have : n + S + 2 ≤ 2 * M + 2 := by omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)
  have h2 : O.coins lam n S ≤ qO.eval (3 * M) :=
    le_trans (hqO _ _ _) (poly_mono _ (by omega))
  have e : pE.eval M = 2 * M + 2 * (20 * (2 * M + 2) ^ 2) + 2 * qO.eval (3 * M) + 6 := by
    rw [hpE]; simp [Polynomial.eval_comp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
    List.length_replicate, List.length_ofFn]
  omega

/-! ## The probability that the inverter's answer satisfies `P` -/

noncomputable def invE (O : MIOScheme) (A : Inverter) (lam n S : ℕ) (y : List Bool)
    (P : List Bool → Bool) (C : MCircuit n) : ℝ :=
  coinAvg (O.coins lam n S) fun ρ =>
    coinAvg (A.coins (tupleEnc [unary n, (obfPad O lam n S C ρ).code, y]).length) fun r =>
      if (A.run [unary n, (obfPad O lam n S C ρ).code, y] (bits r)).length = n ∧
        P (A.run [unary n, (obfPad O lam n S C ρ).code, y] (bits r)) = true then 1 else 0

/-- `invE` as an average of circuit distinguishers on the obfuscated code. -/
lemma invE_dist (O : MIOScheme) (hO : O.IsSubexpIO) (A : Inverter) (hA : A.IsPPT) :
    ∃ pD qR pL : Polynomial ℕ,
      ∀ (M lam n S : ℕ) (y : List Bool) (P : List Bool → Bool), 1 ≤ n → lam ≤ M → n ≤ M → S ≤ M →
        y.length ≤ M → Prog n (fun u => [P u]) M →
        (∀ (C : MCircuit n) (ρ : Fin (O.coins lam n S) → Bool), C.size ≤ S →
          (obfPad O lam n S C ρ).code.length ≤ pL.eval M) ∧
        ∃ D : (Fin (qR.eval M) → Bool) → MCircuit (pL.eval M + 1),
          (∀ R, (D R).size ≤ pD.eval M) ∧
          ∀ C : MCircuit n, C.size ≤ S →
            invE O A lam n S y P C = coinAvg (qR.eval M) (fun R =>
              coinAvg (O.coins lam n S) (fun ρ => accepts (D R) (obfPad O lam n S C ρ).code)) := by
  obtain ⟨pA, qR, hinv⟩ := inv_dist A hA
  obtain ⟨pL, hL⟩ := obf_len O hO
  set pM : Polynomial ℕ := Polynomial.X + pL with hpM
  refine ⟨pA.comp pM, qR.comp pM, pL, fun M lam n S y P hn hl hnM hS hy hP => ?_⟩
  have hlen : ∀ (C : MCircuit n) (ρ : Fin (O.coins lam n S) → Bool), C.size ≤ S →
      (obfPad O lam n S C ρ).code.length ≤ pL.eval M :=
    fun C ρ hC => hL M lam n S C ρ hl hnM hS hC
  refine ⟨hlen, ?_⟩
  have eM : pM.eval M = M + pL.eval M := by rw [hpM]; simp
  obtain ⟨hco, hD⟩ := hinv (pM.eval M) n (pL.eval M) y P hn (by omega) (by omega) (by omega)
    (hP.mono (by omega))
  rw [Polynomial.eval_comp, Polynomial.eval_comp]
  choose D hD1 hD2 using hD
  refine ⟨D, hD1, fun C hC => ?_⟩
  rw [ca_comm]
  unfold invE
  congr 1
  funext ρ
  have hc := hlen C ρ hC
  set c := (obfPad O lam n S C ρ).code with hcd
  have h1 := ca_take _ _ (hco c hc) (fun r => if (A.run [unary n, c, y] r).length = n ∧
    P (A.run [unary n, c, y] r) = true then (1 : ℝ) else 0)
  rw [h1]
  congr 1
  funext R
  rw [hD2 R c hc]

/-- Sub-exponential security of `iO`, at one security parameter. -/
def IOAt (O : MIOScheme) (lam bound : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) (C₀ C₁ : MCircuit n), FunEquiv C₀ C₁ → C₀.size = C₁.size →
    n ≤ bound → C₀.size ≤ bound → ∀ (k : ℕ) (D : MCircuit k), D.size ≤ bound →
      |coinAvg (O.coins lam n C₀.size) (fun ρ => accepts D (O.obf lam n C₀ ρ).code) -
        coinAvg (O.coins lam n C₁.size) (fun ρ => accepts D (O.obf lam n C₁ ρ).code)| ≤ ε

lemma invE_io (O : MIOScheme) (hO : O.IsSubexpIO) (A : Inverter) (hA : A.IsPPT) :
    ∃ pD : Polynomial ℕ, ∀ (M lam n S bound : ℕ) (ε : ℝ) (y : List Bool) (P : List Bool → Bool),
      1 ≤ n → lam ≤ M → n ≤ M → S ≤ M → y.length ≤ M → Prog n (fun u => [P u]) M →
      IOAt O lam bound ε → n ≤ bound → S ≤ bound → pD.eval M ≤ bound →
      ∀ C C' : MCircuit n, (∀ x : List Bool, x.length = n → C.eval x = C'.eval x) →
        C.size ≤ S → C'.size ≤ S →
        |invE O A lam n S y P C - invE O A lam n S y P C'| ≤ ε := by
  obtain ⟨pD, qR, pL, h⟩ := invE_dist O hO A hA
  refine ⟨pD, fun M lam n S bound ε y P hn hl hnM hS hy hP hio hnb hSb hDb C C' hfe hC hC' => ?_⟩
  obtain ⟨_, D, hD, hE⟩ := h M lam n S y P hn hl hnM hS hy hP
  rw [hE C hC, hE C' hC']
  refine ca_le _ _ _ _ (fun R => ?_)
  refine io_step O lam n S _ (D R) ε (fun C₀ C₁ h1 h2 h3 => ?_) C C' hfe hC hC'
  exact hio n C₀ C₁ h1 h2 hnb (by omega) _ (D R) (le_trans (hD R) hDb)

end Dev.Claim47
end NearOptOWF
end

section
/-!
# Claim 4.7, clause 3: functional equivalence
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim47
open Dev.Formula Dev.Compiler Dev.Hybrid Dev.Claim46

/-! ## `sampA` through `invE` -/

lemma eval_len {n k : ℕ} (C : MCircuit n) (h : C.outs.length = k) (x : List Bool) :
    (C.eval x).length = k := by
  simp [MCircuit.eval, h]

lemma getD_ofFn_eq {N : ℕ} (w : List Bool) (hw : w.length = N) (z : Fin N → Bool) :
    (fun i : Fin N => w.getD (i : ℕ) false) = z ↔ w = List.ofFn z := by
  constructor
  · rintro rfl
    apply List.ext_getElem
    · simp [hw]
    · intro i h1 h2
      simp [List.getD_eq_getElem?_getD, h1]
  · rintro rfl
    funext i
    simp [List.getD_eq_getElem?_getD]

section Samp
variable (O : MIOScheme) (H : PPRF) (Astar : Inverter) (lam S n : ℕ) (g : MCircuit (10 * n))
  (y : List Bool)
  (hH : ∀ k : Fin (H.keyLen lam n (10 * n)) → Bool, (H.circ lam n (10 * n) k).outs.length = 10 * n)
include hH

lemma sampA_some (z : Fin (10 * n) → Bool) :
    sampA O H Astar lam S n g y (some z) =
      coinAvg (H.keyLen lam n (10 * n)) (fun k =>
        invE O Astar lam n S y
          (fun x => decide (g.eval ((H.circ lam n (10 * n) k).eval x) = y ∧
            (H.circ lam n (10 * n) k).eval x = List.ofFn z))
          (comp g (H.circ lam n (10 * n) k))) := by
  unfold sampA invE
  congr 1; funext k
  congr 1; funext ρ
  show coinAvg _ _ = coinAvg _ _
  congr 1; funext r
  refine if_congr ?_ rfl rfl
  unfold sampRun sampInput
  dsimp only
  generalize Astar.run [unary n, (obfPad O lam n S (comp g (H.circ lam n (10 * n) k)) ρ).code, y]
    (bits (m := Astar.coins (tupleEnc [unary n, (obfPad O lam n S
      (comp g (H.circ lam n (10 * n) k)) ρ).code, y]).length) r) = x
  have hl := eval_len _ (hH k) x
  rw [decide_eq_true_iff]
  by_cases h : x.length = n ∧ g.eval ((H.circ lam n (10 * n) k).eval x) = y
  · rw [if_pos h]
    simp only [Option.map_some, Option.some.injEq, getD_ofFn_eq _ hl]
    exact ⟨fun e => ⟨h.1, h.2, e⟩, fun e => e.2.2⟩
  · rw [if_neg h]
    simp only [Option.map_none, reduceCtorEq, false_iff]
    exact fun e => h ⟨e.1, e.2.1⟩

omit hH in
lemma sampA_none :
    sampA O H Astar lam S n g y none =
      coinAvg (H.keyLen lam n (10 * n)) (fun k =>
        1 - invE O Astar lam n S y
          (fun x => decide (g.eval ((H.circ lam n (10 * n) k).eval x) = y))
          (comp g (H.circ lam n (10 * n) k))) := by
  unfold sampA invE
  congr 1; funext k
  have sub : ∀ (m : ℕ) (f : (Fin m → Bool) → ℝ),
      1 - coinAvg m f = coinAvg m (fun r => 1 - f r) := by
    intro m f
    unfold coinAvg
    rw [Finset.sum_sub_distrib, sub_div]
    simp
  rw [sub]
  congr 1; funext ρ
  rw [sub]
  show coinAvg _ _ = coinAvg _ _
  congr 1; funext r
  unfold sampRun sampInput
  dsimp only
  generalize Astar.run [unary n, (obfPad O lam n S (comp g (H.circ lam n (10 * n) k)) ρ).code, y]
    (bits (m := Astar.coins (tupleEnc [unary n, (obfPad O lam n S
      (comp g (H.circ lam n (10 * n) k)) ρ).code, y]).length) r) = x
  simp only [decide_eq_true_iff]
  by_cases h : x.length = n ∧ g.eval ((H.circ lam n (10 * n) k).eval x) = y
  · rw [if_pos h, if_pos h]
    simp
  · rw [if_neg h, if_neg h]
    simp

omit hH in
lemma sampA_sum : ∑ o, sampA O H Astar lam S n g y o = 1 := by
  have key : ∀ {ι : Type} [Fintype ι] (m : ℕ) (f : ι → (Fin m → Bool) → ℝ),
      (∀ r, ∑ o, f o r = 1) → ∑ o, coinAvg m (f o) = 1 := by
    intro ι _ m f h
    rw [← ca_sum]
    simp only [h, ca_const]
  unfold sampA
  refine key _ _ (fun k => key _ _ (fun ρ => ?_))
  -- the number of coins does not depend on the outcome
  refine key _ _ (fun r => ?_)
  rw [Finset.sum_ite_eq]
  simp

end Samp

/-! ## Programs for the predicates -/

lemma prog_gH {n N : ℕ} (g : MCircuit N) (h : MCircuit n) (hN : h.outs.length = N)
    (y : List Bool) :
    Prog n (fun x => [decide (g.eval (h.eval x) = y)])
      (h.size + g.size + 5 * g.size + 3) := by
  have p := (Prog.circuit h).comp (Prog.circuit g) (fun x _ => eval_len _ hN x)
  refine (prog_eqConst p (K := g.outs.length) (fun x _ => eval_len _ rfl _) y).mono ?_
  unfold MCircuit.size
  omega

lemma prog_gHz {n N : ℕ} (g : MCircuit N) (h : MCircuit n) (hN : h.outs.length = N)
    (y z : List Bool) :
    Prog n (fun x => [decide (g.eval (h.eval x) = y ∧ h.eval x = z)])
      (2 * h.size + 6 * g.size + 5 * N + 9) := by
  have p2 := prog_eqConst (Prog.circuit h) (K := N) (fun x _ => eval_len _ hN x) z
  refine ((prog_and (prog_gH g h hN y) p2).mono ?_).congr (fun x _ => by
    rw [Bool.decide_and])
  unfold MCircuit.size
  omega

lemma funEquiv_outs {n : ℕ} (g g' : MCircuit n) (h : FunEquiv g g') :
    g.outs.length = g'.outs.length := by
  have := congrArg List.length (h (List.replicate n false) (by simp))
  simpa [MCircuit.eval] using this

lemma invE_false (O : MIOScheme) (A : Inverter) (lam n S : ℕ) (y : List Bool)
    (P : List Bool → Bool) (C : MCircuit n) (hP : ∀ x, P x = false) :
    invE O A lam n S y P C = 0 := by
  unfold invE
  simp only [hP, Bool.false_eq_true, and_false, if_false, ca_const]

/-! ## Clause 3 -/

theorem claim_fe (O : MIOScheme) (hO : O.IsSubexpIO) (H : PPRF) (hH : H.IsSubexpPPRF)
    (m : ℕ → ℕ) (A : Inverter) (hA : A.IsPPT) :
    ∃ c : ℝ, 0 < c ∧ ∃ S₀ : Polynomial ℕ, ∀ lam S : ℕ → ℕ,
      (∃ r : Polynomial ℕ, ∀ n, lam n ≤ r.eval n ∧ S n ≤ r.eval n) →
      (∀ n, n ≤ lam n) → (∀ n, S₀.eval (lam n + n + m n) ≤ S n) →
      ∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ g g' : MCircuit (10 * n), FunEquiv g g' →
        g.size ≤ p.eval n → g'.size ≤ p.eval n →
        g.size + S₀.eval (lam n + n + m n) ≤ S n → g'.size + S₀.eval (lam n + n + m n) ≤ S n →
        ∀ y : List Bool,
          HybridXorLift.tvDist (sampA O H A (lam n) (S n) n g y)
              (sampA O H A (lam n) (S n) n g' y) ≤
            2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c) := by
  obtain ⟨codeH, _, _, hHsize, _, _⟩ := pprf_data H hH
  obtain ⟨_, _, _, _, hHm, _, _⟩ := hH
  obtain ⟨pD, hio⟩ := invE_io O hO A hA
  obtain ⟨_, _, _, δ, hδ, hOsec⟩ := hO
  set S₀ : Polynomial ℕ := codeH.comp (12 * Polynomial.X) + 10 * Polynomial.X with hS₀
  refine ⟨δ, hδ, S₀, fun lam S hr hnlam hS p => ?_⟩
  obtain ⟨r, hr⟩ := hr
  set pM : Polynomial ℕ := 200 * Polynomial.X + r + 20 * p + 2 * codeH.comp (12 * Polynomial.X)
    + 100 with hpM
  set p' : Polynomial ℕ := pD.comp pM + r + Polynomial.X with hp'
  have htend : Filter.Tendsto lam Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hnlam Filter.tendsto_id
  filter_upwards [htend.eventually (hOsec p'), Filter.eventually_ge_atTop 1] with n hOs hn
    g g' hfe hgp hg'p hgS hg'S y
  have hln := hnlam n
  set M := pM.eval (lam n) with hM
  have hMe : M = 200 * lam n + r.eval (lam n) + 20 * p.eval (lam n)
      + 2 * codeH.eval (12 * lam n) + 100 := by
    rw [hM, hpM]; simp [Polynomial.eval_comp]
  have hSr : S n ≤ r.eval (lam n) := le_trans (hr n).2 (poly_mono _ hln)
  have hpm : p.eval n ≤ p.eval (lam n) := poly_mono _ hln
  have hp'e : p'.eval (lam n) = pD.eval M + r.eval (lam n) + lam n := by
    rw [hp', hM]; simp [Polynomial.eval_comp]
  set ε : ℝ := (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ δ) with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hHout : ∀ k : Fin (H.keyLen (lam n) n (10 * n)) → Bool,
      (H.circ (lam n) n (10 * n) k).outs.length = 10 * n := fun k => hHm _ _ _ k
  have hHs : ∀ k : Fin (H.keyLen (lam n) n (10 * n)) → Bool,
      (H.circ (lam n) n (10 * n) k).size ≤ codeH.eval (12 * lam n) :=
    fun k => le_trans (hHsize _ _ _ k) (poly_mono _ (by omega))
  have hS₀ge : codeH.eval (12 * lam n) ≤ codeH.eval (12 * (lam n + n + m n)) :=
    poly_mono _ (by omega)
  have hS₀e : S₀.eval (lam n + n + m n)
      = codeH.eval (12 * (lam n + n + m n)) + 10 * (lam n + n + m n) := by
    rw [hS₀]; simp [Polynomial.eval_comp]
  have houts := funEquiv_outs g g' hfe
  have hcomp : ∀ k, (∀ x : List Bool, x.length = n →
        (comp g (H.circ (lam n) n (10 * n) k)).eval x
          = (comp g' (H.circ (lam n) n (10 * n) k)).eval x) ∧
      (comp g (H.circ (lam n) n (10 * n) k)).size ≤ S n ∧
      (comp g' (H.circ (lam n) n (10 * n) k)).size ≤ S n := by
    intro k
    obtain ⟨e1, s1⟩ := comp_facts g _ (hHout k)
    obtain ⟨e2, s2⟩ := comp_facts g' _ (hHout k)
    have hs := hHs k
    unfold MCircuit.size at hs hgS hg'S
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [e1 x hx, e2 x hx, hfe _ (eval_len _ (hHout k) x)]
    · omega
    · omega
  -- the predicates agree
  have hP : ∀ k x, g.eval ((H.circ (lam n) n (10 * n) k).eval x)
      = g'.eval ((H.circ (lam n) n (10 * n) k).eval x) :=
    fun k x => hfe _ (eval_len _ (hHout k) x)
  -- one call of `iO` security
  have step : y.length = g.outs.length → ∀ (k : Fin (H.keyLen (lam n) n (10 * n)) → Bool)
      (P : List Bool → Bool) (B : ℕ), Prog n (fun x => [P x]) B →
      B ≤ 2 * (H.circ (lam n) n (10 * n) k).size + 6 * g.size + 50 * n + 9 →
      |invE O A (lam n) n (S n) y P (comp g (H.circ (lam n) n (10 * n) k)) -
        invE O A (lam n) n (S n) y P (comp g' (H.circ (lam n) n (10 * n) k))| ≤ ε := by
    intro hy k P B hPp hB
    have hyl : y.length ≤ g.size := by unfold MCircuit.size; omega
    have hs := hHs k
    refine hio M (lam n) n (S n) (p'.eval (lam n)) ε y P hn (by omega) (by omega) (by omega)
      (by omega) (hPp.mono (by omega)) (fun n' C₀ C₁ h1 h2 h3 h4 k' D h5 =>
        hOs n' C₀ C₁ h1 h2 h3 h4 k' D h5) (by omega) (by omega) (by omega) _ _ (hcomp k).1
      (hcomp k).2.1 (hcomp k).2.2
  have bound : ∀ o, |sampA O H A (lam n) (S n) n g y o - sampA O H A (lam n) (S n) n g' y o|
      ≤ ε := by
    intro o
    cases o with
    | none =>
      rw [sampA_none, sampA_none]
      refine ca_le _ _ _ _ (fun k => ?_)
      have e : (fun x => decide (g'.eval ((H.circ (lam n) n (10 * n) k).eval x) = y))
          = (fun x => decide (g.eval ((H.circ (lam n) n (10 * n) k).eval x) = y)) := by
        funext x; rw [hP k x]
      rw [e, sub_sub_sub_cancel_left, abs_sub_comm]
      by_cases hy : y.length = g.outs.length
      · exact step hy k _ _ (prog_gH g _ (hHout k) y) (by omega)
      · have hf : ∀ x, decide (g.eval ((H.circ (lam n) n (10 * n) k).eval x) = y) = false := by
          intro x
          rw [decide_eq_false_iff_not]
          intro h
          exact hy (by rw [← h]; exact eval_len _ rfl _)
        rw [invE_false _ _ _ _ _ _ _ _ hf, invE_false _ _ _ _ _ _ _ _ hf]
        simpa using hε0
    | some z =>
      rw [sampA_some _ _ _ _ _ _ _ _ hHout, sampA_some _ _ _ _ _ _ _ _ hHout]
      refine ca_le _ _ _ _ (fun k => ?_)
      have e : (fun x => decide (g'.eval ((H.circ (lam n) n (10 * n) k).eval x) = y ∧
            (H.circ (lam n) n (10 * n) k).eval x = List.ofFn z))
          = (fun x => decide (g.eval ((H.circ (lam n) n (10 * n) k).eval x) = y ∧
            (H.circ (lam n) n (10 * n) k).eval x = List.ofFn z)) := by
        funext x; rw [hP k x]
      rw [e]
      by_cases hy : y.length = g.outs.length
      · exact step hy k _ _ (prog_gHz g _ (hHout k) y (List.ofFn z)) (by omega)
      · have hf : ∀ x, decide (g.eval ((H.circ (lam n) n (10 * n) k).eval x) = y ∧
            (H.circ (lam n) n (10 * n) k).eval x = List.ofFn z) = false := by
          intro x
          rw [decide_eq_false_iff_not]
          rintro ⟨h, _⟩
          exact hy (by rw [← h]; exact eval_len _ rfl _)
        rw [invE_false _ _ _ _ _ _ _ _ hf, invE_false _ _ _ _ _ _ _ _ hf]
        simpa using hε0
  unfold HybridXorLift.tvDist
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ ε (fun o _ => bound o)
  rw [Finset.card_univ, Fintype.card_option, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : (1 : ℝ) ≤ 2 ^ (10 * n) := one_le_pow₀ (by norm_num)
  have := mul_le_mul_of_nonneg_right h1 hε0
  push_cast at hsum
  rw [add_mul] at hsum
  linarith

end Dev.Claim47
end NearOptOWF
end

section
/-!
# Claim 4.7, clause 2: success probability
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim47
open Dev.Formula Dev.Compiler Dev.Hybrid Dev.Claim46
open scoped Classical

/-! ## Several values of a puncturable PRF -/

lemma prog_all {α : Type} (L B : ℕ) (l : List α) (f : α → List Bool → Bool)
    (h : ∀ a ∈ l, Prog L (fun v => [f a v]) B) :
    Prog L (fun v => [decide (∀ a ∈ l, f a v = true)]) (l.length * B + (3 * l.length + 1)) := by
  have p := prog_flat L B l (fun a v => [f a v]) h
  have e : ∀ v : List Bool, l.flatMap (fun a => [f a v]) = l.map (fun a => f a v) :=
    fun v => by rw [List.map_eq_flatMap]
  set F : Fm := conjL ((List.range l.length).map Fm.var) with hF
  have q := prog_fm l.length F (3 * l.length + 1) (conjL_below _ _ (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      rw [List.mem_range] at hi
      exact hi)) (by
      have := conjL_sz ((List.range l.length).map Fm.var) 1 (by
        intro g hg
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
        simp [Fm.sz])
      simp only [List.length_map, List.length_range] at this
      rw [hF]; omega)
  refine (p.comp q (fun v _ => by rw [e]; simp)).congr (fun v _ => ?_)
  rw [e]
  have : F.ev (l.map (fun a => f a v)) = decide (∀ a ∈ l, f a v = true) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hF, conjL_ev]
    constructor
    · intro h a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
      simp only [Fm.ev] at this
      rw [List.getD_eq_getElem _ _ (by simpa using hi)] at this
      simpa using this
    · intro h g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      rw [List.mem_range] at hi
      simp only [Fm.ev]
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      exact h _ (List.getElem_mem hi)
  rw [this]

lemma flat_block (n' : ℕ) (rest : List (List Bool)) (h : ∀ a ∈ rest, a.length = n') :
    rest.flatten.length = rest.length * n' ∧
    ∀ j (hj : j < rest.length) t, t < n' →
      rest.flatten.getD (j * n' + t) false = (rest[j]).getD t false := by
  induction rest with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨i1, i2⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨by simp [ha, i1, Nat.add_mul]; omega, fun j hj t ht => ?_⟩
    cases j with
    | zero =>
      rw [List.flatten_cons, Nat.zero_mul, Nat.zero_add, getD_app_l _ _ _ (by omega)]
      rfl
    | succ j =>
      rw [List.flatten_cons, getD_app_r _ _ _ (j * n' + t) (by rw [ha]; ring),
        i2 j (by simpa using hj) t ht]
      rfl

set_option maxHeartbeats 1000000 in
lemma multi (G : PPRF) (hG : G.IsSubexpPPRF) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℕ, ∀ᶠ lam : ℕ in Filter.atTop, ∀ n' m : ℕ,
      1 ≤ m → n' ≤ p.eval lam → m ≤ p.eval lam → ∀ l : List (List Bool), l ≠ [] → l.Nodup →
        (∀ a ∈ l, a.length = n') → l.length ≤ p.eval lam →
        coinAvg (G.keyLen lam n' m) (fun key =>
          if ∀ a ∈ l, ∀ b ∈ l, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b
          then 1 else 0) ≤ (1 / 2 ^ m) ^ (l.length - 1) + 2 * (2 : ℝ) ^ (-(lam : ℝ) ^ δ) := by
  obtain ⟨_, LP, CP, _, hpunc, hC⟩ := pprf_data G hG
  obtain ⟨_, _, _, _, hm, hcorr, δ, hδ, hsec⟩ := hG
  set sP : Polynomial ℕ → Polynomial ℕ := fun p => Polynomial.X + 2 * p with hsP
  set pD : Polynomial ℕ → Polynomial ℕ := fun p =>
    2 * ((2 * sP p + 2 * LP.comp (sP p) + 9) * (9 * (2 * sP p + 2 * LP.comp (sP p) + 9) + 20)
        + p * ((LP.comp (sP p) + 1) * (3 * LP.comp (sP p) + 20) + 2))
      + CP.comp (sP p) + 2 * (p * p)
      + (p * (1000 * (CP.comp (sP p) + 2 * p + 2) ^ 5 + 10 * p + 3) + 3 * p + 1) + 10 with hpD
  refine ⟨δ, hδ, fun p => ?_⟩
  filter_upwards [hsec (pD p + p)] with lam hs n' m hm1 hn hmp l hl hnd hlen hlp
  set η : ℝ := (2 : ℝ) ^ (-(lam : ℝ) ^ δ) with hη
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  set s := lam + n' + m with hs0
  have hpp : p.eval lam ≤ (pD p + p).eval lam := by simp
  have hout : ∀ (k : Fin (G.keyLen lam n' m) → Bool) z,
      ((G.circ lam n' m k).eval z).length = m := fun k z => eval_len _ (hm lam n' m k) z
  have hC' := hC lam n' m
  rw [← hs0] at hC'
  obtain ⟨Np, hNp⟩ : ∃ N, N = 2 * s + 2 * LP.eval s + 9 := ⟨_, rfl⟩
  rw [← hNp] at hC'
  obtain ⟨CPH, hCPH1, hCPH2⟩ := hC'
  set Wc := CPH.outs.length with hWc
  have hWcle : Wc ≤ CP.eval s := by omega
  set PP := QAdvFew.PoQOracle.tup [unary lam, unary n', unary m] with hPP
  have hPPl : PP.length = 2 * s + 6 := by
    rw [hPP, tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
      List.length_replicate]
    omega
  -- one puncturing step
  have step : ∀ (a0 : List Bool) (rest : List (List Bool)) (b0 : List Bool), b0 ∈ rest →
      a0 ∉ rest → a0.length = n' → (∀ a ∈ rest, a.length = n') → rest.length ≤ p.eval lam →
      coinAvg (G.keyLen lam n' m) (fun key =>
          if ∀ a ∈ rest, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval a0
          then 1 else 0)
        ≤ 1 / 2 ^ m * coinAvg (G.keyLen lam n' m) (fun key =>
          if ∀ a ∈ rest, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b0
          then 1 else 0) + η := by
    intro a0 rest b0 hb0 hnot ha0 hrest hrl
    set k := rest.length with hk
    obtain ⟨fl1, fl2⟩ := flat_block n' rest hrest
    set xs := rest.flatten with hxs
    obtain ⟨gf, hgf, hgfl, hgfs⟩ := consts_prog (LP.eval s) m Np PP (by omega) CPH [] [] xs
    set Kc' := Wc + m + k * n' with hK
    have one : ∀ j ∈ List.range k, Prog Kc' (fun c => [decide
        (univ n' m Wc ((List.range Wc).map (fun i => c.getD (0 + i) false)
            ++ (List.range n').map (fun i => c.getD (Wc + m + j * n' + i) false))
          = (List.range m).map (fun i => c.getD (Wc + i) false))])
        (uBound (n' + m + Wc + 2) + 10 * m + 3) := by
      intro j hj
      rw [List.mem_range] at hj
      have hjb : j * n' + n' ≤ k * n' := by
        have := Nat.mul_le_mul_right n' (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact this
      have inA := (Prog.proj Kc' 0 Wc (by omega)).append
        (Prog.proj Kc' (Wc + m + j * n') n' (by omega))
      have ev := inA.comp (univ_prog n' m Wc) (fun _ _ => by simp)
      have pw := Prog.proj Kc' Wc m (by omega)
      have both := ev.append pw
      have cmp := Prog.formulas (m + m) [eqF 0 m m] (m * 10 + 1) (by
          intro f hf
          simp only [List.mem_singleton] at hf
          subst hf
          exact eqF_below _ _ _ _ (by omega) (by omega)) (by
          intro f hf
          simp only [List.mem_singleton] at hf
          subst hf
          exact eqF_sz _ _ _)
      have g := both.comp cmp (fun _ _ => by simp [univ_length])
      refine (g.mono ?_).congr (fun c _ => ?_)
      · simp only [List.length_cons, List.length_nil]; omega
      · simp only [List.map_cons, List.map_nil]
        set u := univ n' m Wc ((List.range Wc).map (fun i => c.getD (0 + i) false)
          ++ (List.range n').map (fun i => c.getD (Wc + m + j * n' + i) false)) with hu
        set v := (List.range m).map (fun i => c.getD (Wc + i) false) with hv
        have hul : u.length = m := univ_length _ _ _ _
        have hvl : v.length = m := by simp [hv]
        have heq : (eqF 0 m m).ev (u ++ v) = decide (u = v) := by
          have := eqF_ev (u ++ v) u v 0 m (by omega) (fun t ht => by
            rw [Nat.zero_add, getD_app_l _ _ _ ht]) (fun t _ => getD_app_r _ _ _ _ (by rw [hul]))
          rwa [hul] at this
        rw [heq]
    have g := prog_all Kc' _ (List.range k) _ one
    obtain ⟨D', hD1, hD2⟩ := dist_circuit hgf g (fun y hy => by
      rw [hgfl y hy, hK, fl1]; simp only [List.length_nil, ← hWc, ← hk]; omega) (fun _ => rfl)
    have hD : D'.size ≤ (pD p + p).eval lam := by
      refine le_trans hD1 ?_
      set P := p.eval lam with hP
      set t := lam + 2 * P with ht
      have hst : s ≤ t := by omega
      have hsPe : (sP p).eval lam = t := by rw [hsP, ht, hP]; simp
      have hL : LP.eval s ≤ LP.eval t := poly_mono _ hst
      have hW : Wc ≤ CP.eval t := le_trans hWcle (poly_mono _ hst)
      have hg : CPH.base.gates.length ≤ CP.eval t := by
        have : CPH.base.gates.length ≤ CP.eval s := by omega
        exact le_trans this (poly_mono _ hst)
      have e : (pD p).eval lam = 2 * ((2 * t + 2 * LP.eval t + 9)
            * (9 * (2 * t + 2 * LP.eval t + 9) + 20)
            + P * ((LP.eval t + 1) * (3 * LP.eval t + 20) + 2))
          + CP.eval t + 2 * (P * P)
          + (P * (1000 * (CP.eval t + 2 * P + 2) ^ 5 + 10 * P + 3) + 3 * P + 1) + 10 := by
        rw [hpD]; simp [Polynomial.eval_comp, hsPe, ← hP]
      have h1 : Np * (9 * Np + 20) ≤
          (2 * t + 2 * LP.eval t + 9) * (9 * (2 * t + 2 * LP.eval t + 9) + 20) := by
        have : Np ≤ 2 * t + 2 * LP.eval t + 9 := by omega
        gcongr
      have h2 : m * ((LP.eval s + 1) * (3 * LP.eval s + 20) + 2) ≤
          P * ((LP.eval t + 1) * (3 * LP.eval t + 20) + 2) := by gcongr
      have h3 : uBound (n' + m + Wc + 2) ≤ 1000 * (CP.eval t + 2 * P + 2) ^ 5 := by
        unfold uBound
        have : n' + m + Wc + 2 ≤ CP.eval t + 2 * P + 2 := by omega
        gcongr
      have h4 : k * (uBound (n' + m + Wc + 2) + 10 * m + 3)
          ≤ P * (1000 * (CP.eval t + 2 * P + 2) ^ 5 + 10 * P + 3) :=
        Nat.mul_le_mul hrl (by omega)
      have h5 : xs.length ≤ P * P := by rw [fl1]; exact Nat.mul_le_mul hrl hn
      have e' : (pD p + p).eval lam = (pD p).eval lam + P := by rw [hP]; simp
      simp only [List.length_nil, List.length_range]
      omega
    have hacc : ∀ (key : Fin (G.keyLen lam n' m) → Bool) (w : List Bool), w.length = m →
        accepts D' (QAdvFew.PoQOracle.tup [G.punc lam n' m key a0, w])
          = if ∀ a ∈ rest, (G.circ lam n' m key).eval a = w then 1 else 0 := by
      intro key w hw
      have hkp : (G.punc lam n' m key a0).length ≤ LP.eval s := hpunc lam n' m key a0 ha0
      set b := CPH.eval (padIn Np (PP ++ QAdvFew.PoQOracle.tup [G.punc lam n' m key a0])) with hb
      have hbl : b.length = Wc := by simp [hb, MCircuit.eval, hWc]
      have hfv := hgfs (G.punc lam n' m key a0) w hkp hw
      simp only [List.nil_append, List.append_nil, ← hb] at hfv
      set c := b ++ w ++ xs with hc
      have hcl : c.length = Kc' := by
        rw [hc, hK, List.length_append, List.length_append, hbl, hw, fl1]
      refine (hD2 _ (front_len _ (LP.eval s) m _ w hkp hw rfl) c hcl hfv _ ?_).symm
      have eA : (List.range Wc).map (fun i => c.getD (0 + i) false) = b :=
        map_range_getD _ 0 _ Wc hbl (fun t ht => by
          rw [Nat.zero_add, hc, List.append_assoc, getD_app_l _ _ _ (by omega)])
      have eW : (List.range m).map (fun i => c.getD (Wc + i) false) = w :=
        map_range_getD _ Wc w m hw (fun t ht => by
          rw [hc, List.append_assoc, getD_app_r _ _ _ t (by omega), getD_app_l _ _ _ (by omega)])
      have key1 : ∀ j (hj : j < k), univ n' m Wc (b ++ (List.range n').map
            (fun i => c.getD (Wc + m + j * n' + i) false))
          = (G.circ lam n' m key).eval (rest[j]'(by omega)) := by
        intro j hj
        have hmem : rest[j]'(by omega) ∈ rest := List.getElem_mem _
        have hxl := hrest _ hmem
        have eX : (List.range n').map (fun i => c.getD (Wc + m + j * n' + i) false)
            = rest[j]'(by omega) :=
          map_range_getD _ _ _ n' hxl (fun t ht => by
            rw [hc, getD_app_r _ _ _ (j * n' + t) (by simp [hbl, hw]; omega)]
            exact fl2 j (by omega) t ht)
        rw [eX]
        have hne : rest[j]'(by omega) ≠ a0 := fun h => hnot (h ▸ hmem)
        obtain ⟨r', hr'⟩ := hCPH2 key a0 ha0
        have e : b = (G.pcirc lam n' m (G.punc lam n' m key a0)).code ++ r' := by
          rw [← hr', hb, hPP, ← tup_append]
          rfl
        have hc' := hcorr lam n' m key a0 _ ha0 hxl hne
        have houts : (G.pcirc lam n' m (G.punc lam n' m key a0)).outs.length = m := by
          have := congrArg List.length hc'
          rw [hout] at this
          simpa [MCircuit.eval] using this
        rw [e, univ_spec Wc _ r' (by rw [← e]; exact hbl) houts _ hxl, hc']
      have iff : (∀ j ∈ List.range k, decide (univ n' m Wc
              ((List.range Wc).map (fun i => c.getD (0 + i) false)
                ++ (List.range n').map (fun i => c.getD (Wc + m + j * n' + i) false))
            = (List.range m).map (fun i => c.getD (Wc + i) false)) = true)
          ↔ ∀ a ∈ rest, (G.circ lam n' m key).eval a = w := by
        rw [eA, eW]
        constructor
        · intro h a ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          have := h j (List.mem_range.2 (by omega))
          rwa [decide_eq_true_iff, key1 j (by omega)] at this
        · intro h j hj
          rw [List.mem_range] at hj
          rw [decide_eq_true_iff, key1 j hj]
          exact h _ (List.getElem_mem _)
      simp only [List.cons.injEq, and_true, decide_eq_true_iff]
      exact if_congr (by simpa only [decide_eq_true_iff] using iff.symm) rfl rfl
    have hsecx := hs n' m (le_trans hn hpp) (le_trans hmp hpp) a0 ha0 _ D' hD
    have e1 : ∀ key, accepts D' (QAdvFew.PoQOracle.tup
        [G.punc lam n' m key a0, (G.circ lam n' m key).eval a0])
        = if ∀ a ∈ rest, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval a0
          then 1 else 0 := fun key => hacc key _ (hout _ _)
    have e2 : ∀ key, coinAvg m (fun u => accepts D' (QAdvFew.PoQOracle.tup
        [G.punc lam n' m key a0, bits u]))
        = 1 / 2 ^ m * (if ∀ a ∈ rest, (G.circ lam n' m key).eval a
            = (G.circ lam n' m key).eval b0 then 1 else 0) := by
      intro key
      have h1 : ∀ u : Fin m → Bool, accepts D' (QAdvFew.PoQOracle.tup
          [G.punc lam n' m key a0, bits u])
          = (if ∀ a ∈ rest, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b0
              then 1 else 0)
            * (if (G.circ lam n' m key).eval b0 = bits u then 1 else 0) := by
        intro u
        rw [hacc key _ (by simp [bits])]
        by_cases h : ∀ a ∈ rest, (G.circ lam n' m key).eval a = bits u
        · have hb := h b0 hb0
          rw [if_pos h, if_pos (fun a ha => (h a ha).trans hb.symm), if_pos hb, one_mul]
        · rw [if_neg h]
          by_cases h' : ∀ a ∈ rest, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b0
          · rw [if_neg (fun e => h (fun a ha => (h' a ha).trans e)), mul_zero]
          · rw [if_neg h', zero_mul]
      have mulc : ∀ (c : ℝ) (j : ℕ) (f : (Fin j → Bool) → ℝ),
          coinAvg j (fun r => c * f r) = c * coinAvg j f := by
        intro c j f
        unfold coinAvg
        rw [← Finset.mul_sum, mul_div_assoc]
      simp only [h1]
      rw [mulc, ca_point m _ (hout _ _), mul_comm]
    simp only [e1, e2] at hsecx
    have mulc : ∀ (c : ℝ) (j : ℕ) (f : (Fin j → Bool) → ℝ),
        coinAvg j (fun r => c * f r) = c * coinAvg j f := by
      intro c j f
      unfold coinAvg
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [mulc] at hsecx
    have := (abs_le.1 hsecx).2
    linarith
  -- induction over the points
  have main : ∀ (l : List (List Bool)) (a0 : List Bool), (a0 :: l).Nodup →
      (∀ a ∈ a0 :: l, a.length = n') → l.length ≤ p.eval lam →
      coinAvg (G.keyLen lam n' m) (fun key =>
          if ∀ a ∈ l, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval a0 then 1 else 0)
        ≤ (1 / 2 ^ m) ^ l.length + 2 * η := by
    intro l
    induction l with
    | nil =>
      intro a0 _ _ _
      simp only [List.not_mem_nil, false_implies, implies_true, if_true, ca_const,
        List.length_nil, pow_zero]
      linarith
    | cons b0 l ih =>
      intro a0 hnd hlen hlp
      rw [List.nodup_cons] at hnd
      have hs := step a0 (b0 :: l) b0 (by simp) hnd.1 (hlen a0 (by simp))
        (fun a ha => hlen a (List.mem_cons_of_mem _ ha)) hlp
      have e : (fun key : Fin (G.keyLen lam n' m) → Bool =>
            if ∀ a ∈ b0 :: l, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b0
            then (1 : ℝ) else 0)
          = fun key => if ∀ a ∈ l, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b0
            then 1 else 0 := by
        funext key
        refine if_congr ?_ rfl rfl
        simp
      rw [e] at hs
      have hi := ih b0 hnd.2 (fun a ha => hlen a (List.mem_cons_of_mem _ ha))
        (by simp only [List.length_cons] at hlp; omega)
      have hq : (1 : ℝ) / 2 ^ m ≤ 1 / 2 := by
        refine one_div_le_one_div_of_le two_pos ?_
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm1
      have hq0 : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
      have h1 := mul_le_mul_of_nonneg_left hi hq0
      rw [List.length_cons, pow_succ']
      have h2 : 1 / 2 ^ m * (2 * η) ≤ η := by
        have := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ 2 * η)
        linarith
      rw [mul_add] at h1
      linarith
  cases l with
  | nil => exact absurd rfl hl
  | cons a0 l =>
    have e : (fun key : Fin (G.keyLen lam n' m) → Bool =>
          if ∀ a ∈ a0 :: l, ∀ b ∈ a0 :: l,
            (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval b
          then (1 : ℝ) else 0)
        = fun key => if ∀ a ∈ l, (G.circ lam n' m key).eval a = (G.circ lam n' m key).eval a0
          then 1 else 0 := by
      funext key
      refine if_congr ?_ rfl rfl
      constructor
      · intro h a ha
        exact h a (List.mem_cons_of_mem _ ha) a0 (by simp)
      · intro h a ha b hb
        have : ∀ c ∈ a0 :: l, (G.circ lam n' m key).eval c = (G.circ lam n' m key).eval a0 := by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · rfl
          · exact h c hc
        rw [this a ha, this b hb]
    rw [e, List.length_cons, Nat.add_sub_cancel]
    exact main l a0 hnd hlen (by simp only [List.length_cons] at hlp; omega)

/-! ## Maximum load -/

/-- Many preimages of one value give many tuples of distinct points with equal values. -/
lemma many_tuples {n : ℕ} (F : (Fin n → Bool) → List Bool) (y : List Bool) (t k : ℕ)
    (hkt : 2 * k ≤ t)
    (hy : t ≤ (Finset.univ.filter (fun x : Fin n → Bool => F x = y)).card) :
    ((t : ℝ) / 2) ^ k ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin k → (Fin n → Bool) =>
        Function.Injective x), (if ∀ j j', F (x j) = F (x j') then (1 : ℝ) else 0) := by
  set inj : Finset (Fin k → (Fin n → Bool)) :=
    Finset.univ.filter (fun x => Function.Injective x) with hinj
  set S := Finset.univ.filter (fun x : Fin n → Bool => F x = y) with hS
  have hsub : Finset.univ.image (fun e : Fin k ↪ S => fun j => ((e j : S) : Fin n → Bool)) ⊆
      inj.filter (fun x => ∀ j j', F (x j) = F (x j')) := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
    have hv : ∀ j, F ((e j : S) : Fin n → Bool) = y := fun j => (Finset.mem_filter.1 (e j).2).2
    refine Finset.mem_filter.2 ⟨?_, fun j j' => by rw [hv j, hv j']⟩
    rw [hinj, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Subtype.val_injective.comp e.injective⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (by
    intro e e' h
    ext1 j
    exact Subtype.val_injective (congrFun h j)), Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_coe] at hcard
  have h1 : (S.card + 1 - k) ^ k ≤ S.card.descFactorial k := Nat.pow_sub_le_descFactorial _ _
  have h2 : (t : ℝ) / 2 ≤ ((S.card + 1 - k : ℕ) : ℝ) := by
    have : t ≤ 2 * (S.card + 1 - k) := by omega
    have : (t : ℝ) ≤ 2 * ((S.card + 1 - k : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc ((t : ℝ) / 2) ^ k ≤ (((S.card + 1 - k : ℕ) : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) h2 k
    _ ≤ ((inj.filter (fun x => ∀ j j', F (x j) = F (x j'))).card : ℝ) := by
        exact_mod_cast h1.trans hcard
    _ = ∑ x ∈ inj, (if ∀ j j', F (x j) = F (x j') then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]

/-- Averaging over a uniform input, when every value has fewer than `t` preimages. -/
lemma load_avg {n m : ℕ} (F : (Fin n → Bool) → (Fin m → Bool)) (I : (Fin m → Bool) → ℝ)
    (hI : ∀ y, 0 ≤ I y) (t : ℕ)
    (ht : ∀ y, (Finset.univ.filter (fun x => F x = y)).card ≤ t) :
    coinAvg n (fun x => I (F x)) ≤ (t : ℝ) * 2 ^ m / 2 ^ n * coinAvg m I := by
  unfold coinAvg
  have : ∑ x, I (F x) ≤ (t : ℝ) * ∑ y, I y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => I y) (fun x hx => by
      rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht y) (hI y)
  refine le_trans (div_le_div_of_nonneg_right this (by positivity)) (le_of_eq ?_)
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-! ## Asymptotics -/

lemma poly_le_pow (q : Polynomial ℕ) : ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n → q.eval n ≤ C * n ^ d := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i, q.natDegree, fun n hn => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))

lemma gap (δ : ℝ) (hδ : 0 < δ) (m : ℕ → ℕ) (q : Polynomial ℕ) (hq : ∀ n, m n ≤ q.eval n) :
    ∀ᶠ n : ℕ in Filter.atTop, 8 ≤ (n : ℝ) ^ (3 * δ) ∧
      (2 : ℝ) * n * m n ≤ (2 : ℝ) ^ ((n : ℝ) ^ (3 * δ) - (n : ℝ) ^ (2 * δ)) := by
  obtain ⟨C, d, hCd⟩ := poly_le_pow q
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2δ : (0 : ℝ) < 2 * δ := by linarith
  have small := (isLittleO_log_rpow_atTop h2δ).bound
    (c := Real.log 2 / (d + 2)) (by positivity)
  have t1 : Filter.Tendsto (fun x : ℝ => x ^ δ) Filter.atTop Filter.atTop := tendsto_rpow_atTop hδ
  have t3 : Filter.Tendsto (fun x : ℝ => x ^ (3 * δ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  have ev : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x ∧ 2 ≤ x ^ δ ∧ 8 ≤ x ^ (3 * δ) ∧
      ‖Real.log x‖ ≤ Real.log 2 / (d + 2) * ‖x ^ (2 * δ)‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1, t1.eventually_ge_atTop 2,
      t3.eventually_ge_atTop 8, small] with x a b c e
    exact ⟨a, b, c, e⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev,
    Filter.eventually_ge_atTop (2 * C)] with n hn hnC
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨h3, ?_⟩
  have hn1 : 1 ≤ n := by exact_mod_cast h1
  have hx0 : (0 : ℝ) < n := by linarith
  have hm : 2 * n * m n ≤ n ^ (d + 2) := by
    have h := le_trans (hq n) (hCd n hn1)
    calc 2 * n * m n ≤ 2 * n * (C * n ^ d) := Nat.mul_le_mul_left _ h
      _ = (2 * C) * (n ^ d * n) := by ring
      _ ≤ n * (n ^ d * n) := Nat.mul_le_mul_right _ hnC
      _ = n ^ (d + 2) := by ring
  have hmR : (2 : ℝ) * n * m n ≤ (n : ℝ) ^ (d + 2) := by exact_mod_cast hm
  refine le_trans hmR ?_
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (pow_pos hx0 (d + 2)), Real.exp_le_exp,
    Real.log_pow]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity)] at h4
  have hd : (0 : ℝ) < d + 2 := by positivity
  have h5 : ((d : ℝ) + 2) * Real.log n ≤ Real.log 2 * (n : ℝ) ^ (2 * δ) := by
    have := mul_le_mul_of_nonneg_left h4 hd.le
    refine le_trans this (le_of_eq ?_)
    field_simp
  have h6 : (n : ℝ) ^ (2 * δ) ≤ (n : ℝ) ^ (3 * δ) - (n : ℝ) ^ (2 * δ) := by
    have e : (n : ℝ) ^ (3 * δ) = (n : ℝ) ^ (2 * δ) * (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hx0]
      congr 1; ring
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 * δ))
    rw [e]
    linarith
  push_cast
  exact le_trans h5 (mul_le_mul_of_nonneg_left h6 hlog2.le)

/-- The inversion probability against `H'`, key by key. -/
lemma invProb_split (O : MIOScheme) (G H : PPRF) (lam S m : ℕ → ℕ) (A : Inverter) (n : ℕ)
    (f : (Fin (G.keyLen (lam n) (10 * n) (m n)) → Bool) →
      (Fin (H.keyLen (lam n) n (10 * n)) → Bool) →
      (Fin (O.coins (lam n) n (S n)) → Bool) → MCircuit n)
    (hf : ∀ k1 k2 ρ, f k1 k2 ρ = obfPad O (lam n) n (S n)
      (comp (G.circ (lam n) (10 * n) (m n) k1) (H.circ (lam n) n (10 * n) k2)) ρ) :
    invProb (famHprime O G H lam S m) A n =
      coinAvg (G.keyLen (lam n) (10 * n) (m n)) (fun k1 =>
        coinAvg (H.keyLen (lam n) n (10 * n)) (fun k2 =>
          coinAvg (O.coins (lam n) n (S n)) (fun ρ =>
            coinAvg n (fun x =>
              coinAvg (A.coins (tupleEnc [unary n, (f k1 k2 ρ).code,
                  (f k1 k2 ρ).eval (bits x)]).length) (fun r =>
                if (A.run [unary n, (f k1 k2 ρ).code, (f k1 k2 ρ).eval (bits x)] (bits r)).length = n ∧
                    (f k1 k2 ρ).eval (A.run [unary n, (f k1 k2 ρ).code, (f k1 k2 ρ).eval (bits x)]
                      (bits r)) = (f k1 k2 ρ).eval (bits x)
                then 1 else 0))))) := by
  set Φ : MCircuit n → ℝ := fun C => coinAvg n (fun x =>
    coinAvg (A.coins (tupleEnc [unary n, C.code, C.eval (bits x)]).length) (fun r =>
      if (A.run [unary n, C.code, C.eval (bits x)] (bits r)).length = n ∧
          C.eval (A.run [unary n, C.code, C.eval (bits x)] (bits r)) = C.eval (bits x)
      then 1 else 0)) with hΦ
  have e0 : invProb (famHprime O G H lam S m) A n =
      coinAvg (G.keyLen (lam n) (10 * n) (m n) + H.keyLen (lam n) n (10 * n)
        + O.coins (lam n) n (S n)) (fun ρ => Φ ((famHprime O G H lam S m).samp n ρ)) := rfl
  have e1 : ∀ k1 k2 ρ, (famHprime O G H lam S m).samp n (Fin.append (Fin.append k1 k2) ρ)
      = f k1 k2 ρ := by
    intro k1 k2 ρ
    rw [hf]
    simp only [famHprime, Fin.append_left, Fin.append_right]
  rw [e0, ca_split, ca_split]
  simp only [e1]
  rfl

/-! ## Clause 2 -/

lemma obfPad_eval (O : MIOScheme) (hO : O.IsSubexpIO) (lam n S : ℕ) (C : MCircuit n)
    (ρ : Fin (O.coins lam n S) → Bool) (x : List Bool) (hx : x.length = n) :
    (obfPad O lam n S C ρ).eval x = C.eval x := by
  unfold obfPad
  split
  · rename_i h
    rw [hO.2.2.1 lam n (padTo S C) _ x hx, funEquiv_padTo S C x hx]
  · exact funEquiv_padTo S C x hx

lemma two_rpow_neg_le (x : ℝ) (e : ℕ) (h : (e : ℝ) ≤ x) : (2 : ℝ) ^ (-x) ≤ 1 / 2 ^ e := by
  rw [one_div, ← Real.rpow_natCast (2 : ℝ) e, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

set_option maxHeartbeats 1000000 in
theorem claim_succ (O : MIOScheme) (hO : O.IsSubexpIO) (G H : PPRF) (hG : G.IsSubexpPPRF)
    (hH : H.IsSubexpPPRF) (m : ℕ → ℕ) (hm : ∃ q : Polynomial ℕ, ∀ n, m n ≤ q.eval n) (δ : ℝ)
    (hδ : 0 < δ) (A : Inverter) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ lam S : ℕ → ℕ,
      (∀ n, n ≤ lam n) → (∀ n, (n + m n) ^ k₀ ≤ lam n) →
      ∀ᶠ n : ℕ in Filter.atTop,
        (2 : ℝ) ^ ((n : ℝ) ^ (3 * δ) - ((min n (m n) : ℕ) : ℝ)) <
            invProb (famHprime O G H lam S m) A n →
          (2 : ℝ) ^ ((n : ℝ) ^ (2 * δ) - (m n : ℝ)) ≤
            coinAvg (G.keyLen (lam n) (10 * n) (m n)) (fun k₁ => coinAvg (m n) (fun y =>
              ∑ z : Fin (10 * n) → Bool,
                if (G.circ (lam n) (10 * n) (m n) k₁).eval (List.ofFn z) = bits y then
                  sampA O H A (lam n) (S n) n (G.circ (lam n) (10 * n) (m n) k₁) (bits y) (some z)
                else 0)) := by
  obtain ⟨q, hq⟩ := hm
  obtain ⟨δH, hδH, hcol⟩ := collision H hH
  obtain ⟨δG, hδG, hmul⟩ := multi G hG
  obtain ⟨_, _, _, _, hGm, _, _⟩ := hG
  obtain ⟨_, _, _, _, hHm, _, _⟩ := hH
  set d := min δH δG with hd
  have hd0 : 0 < d := lt_min hδH hδG
  set k₀ := ⌈4 / d⌉₊ + 1 with hk₀
  have hk4 : 4 ≤ (k₀ : ℝ) * d := by
    have h1 : 4 / d ≤ (k₀ : ℝ) := by
      refine le_trans (Nat.le_ceil _) ?_
      rw [hk₀]; push_cast; linarith
    rwa [div_le_iff₀ hd0] at h1
  refine ⟨k₀, by omega, fun lam S hnlam hlam => ?_⟩
  have htend : Filter.Tendsto lam Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hnlam Filter.tendsto_id
  set p0 : Polynomial ℕ := 20 * Polynomial.X with hp0
  filter_upwards [htend.eventually (hcol p0), htend.eventually (hmul p0), gap δ hδ m q hq,
    Filter.eventually_ge_atTop 8] with n hcl hml hgap hn8 hinv
  set lm := lam n with hlm
  set M := m n with hM
  set Sn := S n with hSn
  obtain ⟨hg3, hgm⟩ := hgap
  set ε := invProb (famHprime O G H lam S m) A n with hε
  have hHout : ∀ k : Fin (H.keyLen lm n (10 * n)) → Bool,
      (H.circ lm n (10 * n) k).outs.length = 10 * n := fun k => hHm _ _ _ k
  have hGout : ∀ k : Fin (G.keyLen lm (10 * n) M) → Bool,
      (G.circ lm (10 * n) M k).outs.length = M := fun k => hGm _ _ _ k
  -- the objects
  set f : (Fin (G.keyLen lm (10 * n) M) → Bool) → (Fin (H.keyLen lm n (10 * n)) → Bool) →
      (Fin (O.coins lm n Sn) → Bool) → MCircuit n := fun k1 k2 ρ =>
    obfPad O lm n Sn (comp (G.circ lm (10 * n) M k1) (H.circ lm n (10 * n) k2)) ρ with hf
  set Inv : MCircuit n → List Bool → ℝ := fun C y =>
    coinAvg (A.coins (tupleEnc [unary n, C.code, y]).length) (fun r =>
      if (A.run [unary n, C.code, y] (bits r)).length = n ∧
        C.eval (A.run [unary n, C.code, y] (bits r)) = y then 1 else 0) with hInv
  set E : (Fin (G.keyLen lm (10 * n) M) → Bool) → (Fin (H.keyLen lm n (10 * n)) → Bool) →
      (Fin n → Bool) → List Bool := fun k1 k2 x =>
    (G.circ lm (10 * n) M k1).eval ((H.circ lm n (10 * n) k2).eval (bits x)) with hE
  have hEl : ∀ k1 k2 x, (E k1 k2 x).length = M := fun k1 k2 x => eval_len _ (hGout k1) _
  have hfe : ∀ k1 k2 ρ (x : List Bool), x.length = n → (f k1 k2 ρ).eval x =
      (G.circ lm (10 * n) M k1).eval ((H.circ lm n (10 * n) k2).eval x) := by
    intro k1 k2 ρ x hx
    simp only [hf]
    rw [obfPad_eval O hO _ _ _ _ _ x hx, (comp_facts _ _ (hHout k2)).1 x hx]
  have Inv01 : ∀ C y, 0 ≤ Inv C y ∧ Inv C y ≤ 1 := fun C y =>
    ⟨ca_nonneg _ _ (fun _ => by split <;> norm_num),
      ca_le_one _ _ (fun _ => by split <;> norm_num)⟩
  set succ := coinAvg (G.keyLen lm (10 * n) M) (fun k₁ => coinAvg M (fun y =>
      ∑ z : Fin (10 * n) → Bool,
        if (G.circ lm (10 * n) M k₁).eval (List.ofFn z) = bits y then
          sampA O H A lm Sn n (G.circ lm (10 * n) M k₁) (bits y) (some z)
        else 0)) with hsucc
  have hsucc' : succ = coinAvg (G.keyLen lm (10 * n) M) (fun k1 =>
      coinAvg (H.keyLen lm n (10 * n)) (fun k2 => coinAvg (O.coins lm n Sn) (fun ρ =>
        coinAvg M (fun y => Inv (f k1 k2 ρ) (bits y))))) := by
    rw [hsucc]
    congr 1; funext k1
    have inner : ∀ y : Fin M → Bool, (∑ z : Fin (10 * n) → Bool,
        if (G.circ lm (10 * n) M k1).eval (List.ofFn z) = bits y then
          sampA O H A lm Sn n (G.circ lm (10 * n) M k1) (bits y) (some z) else 0)
        = coinAvg (H.keyLen lm n (10 * n)) (fun k2 => coinAvg (O.coins lm n Sn) (fun ρ =>
            Inv (f k1 k2 ρ) (bits y))) := by
      intro y
      set g := G.circ lm (10 * n) M k1 with hg
      have e1 : ∀ z : Fin (10 * n) → Bool, (if g.eval (List.ofFn z) = bits y then
            sampA O H A lm Sn n g (bits y) (some z) else 0)
          = coinAvg (H.keyLen lm n (10 * n)) (fun k2 => invE O A lm n Sn (bits y)
              (fun x => decide (g.eval ((H.circ lm n (10 * n) k2).eval x) = bits y ∧
                (H.circ lm n (10 * n) k2).eval x = List.ofFn z))
              (comp g (H.circ lm n (10 * n) k2))) := by
        intro z
        rw [← sampA_some O H A lm Sn n g (bits y) hHout z]
        split
        · rfl
        · rename_i h
          rw [sampA_some O H A lm Sn n g (bits y) hHout z]
          have : ∀ k2 : Fin (H.keyLen lm n (10 * n)) → Bool, invE O A lm n Sn (bits y)
              (fun x => decide (g.eval ((H.circ lm n (10 * n) k2).eval x) = bits y ∧
                (H.circ lm n (10 * n) k2).eval x = List.ofFn z))
              (comp g (H.circ lm n (10 * n) k2)) = 0 := by
            intro k2
            refine invE_false _ _ _ _ _ _ _ _ (fun x => ?_)
            rw [decide_eq_false_iff_not]
            rintro ⟨h1, h2⟩
            exact h (by rw [← h2]; exact h1)
          simp only [this, ca_const]
      simp only [e1]
      rw [← ca_sum]
      congr 1; funext k2
      unfold invE
      rw [← ca_sum]
      congr 1; funext ρ
      rw [← ca_sum]
      simp only [hInv, hf, ← hg]
      congr 1; funext r
      have hfx := hfe k1 k2 ρ
      simp only [hf, ← hg] at hfx
      generalize A.run [unary n, (obfPad O lm n Sn (comp g (H.circ lm n (10 * n) k2)) ρ).code,
          bits y] (bits (m := A.coins (tupleEnc [unary n, (obfPad O lm n Sn
        (comp g (H.circ lm n (10 * n) k2)) ρ).code, bits y]).length) r) = x
      simp only [decide_eq_true_iff]
      by_cases hx : x.length = n
      · rw [hfx x hx]
        have hz : ((H.circ lm n (10 * n) k2).eval x).length = 10 * n := eval_len _ (hHout k2) _
        set w := (H.circ lm n (10 * n) k2).eval x with hw
        rw [Finset.sum_eq_single (fun i : Fin (10 * n) => w.getD (i : ℕ) false)]
        · have : w = List.ofFn (fun i : Fin (10 * n) => w.getD (i : ℕ) false) :=
            (getD_ofFn_eq w hz _).1 rfl
          refine if_congr ?_ rfl rfl
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, this⟩⟩
        · intro z _ hzne
          refine if_neg (fun h => hzne ?_)
          exact ((getD_ofFn_eq w hz z).2 h.2.2).symm
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [if_neg (fun h => hx h.1)]
        exact Finset.sum_eq_zero (fun z _ => if_neg (fun h => hx h.1))
    simp only [inner]
    rw [ca_comm]
    congr 1; funext k2
    rw [ca_comm]
  have hinv' : ε = coinAvg (G.keyLen lm (10 * n) M) (fun k1 =>
      coinAvg (H.keyLen lm n (10 * n)) (fun k2 => coinAvg (O.coins lm n Sn) (fun ρ =>
        coinAvg n (fun x => Inv (f k1 k2 ρ) ((f k1 k2 ρ).eval (bits x)))))) := by
    rw [hε]
    exact invProb_split O G H lam S m A n f (fun _ _ _ => rfl)
  -- bad keys
  set t := n * M * max 1 (2 ^ (n - M)) with ht
  set bad : (Fin (G.keyLen lm (10 * n) M) → Bool) → (Fin (H.keyLen lm n (10 * n)) → Bool) → Prop :=
    fun k1 k2 => ∃ y : Fin M → Bool,
      t ≤ (Finset.univ.filter (fun x : Fin n → Bool => E k1 k2 x = bits y)).card with hbad
  -- sizes
  have hε1 : ε ≤ 1 := by
    rw [hinv']
    exact ca_le_one _ _ (fun _ => ca_le_one _ _ (fun _ => ca_le_one _ _ (fun _ =>
      ca_le_one _ _ (fun _ => (Inv01 _ _).2))))
  have hmin : (n : ℝ) ^ (3 * δ) < ((min n M : ℕ) : ℝ) := by
    have h1 := lt_of_lt_of_le hinv hε1
    by_contra h
    exact absurd h1 (not_lt.2 (Real.one_le_rpow (by norm_num) (by linarith [not_lt.1 h])))
  have hM8 : 8 ≤ M := by
    have : (8 : ℝ) < ((min n M : ℕ) : ℝ) := lt_of_le_of_lt hg3 hmin
    have : 8 < min n M := by exact_mod_cast this
    omega
  have hlam' : (n + M) ^ k₀ ≤ lm := hlam n
  have hsum : n + M ≤ lm := le_trans (Nat.le_self_pow (by omega) _) hlam'
  have hl1 : 1 ≤ lm := by omega
  have hp0e : p0.eval lm = 20 * lm := by rw [hp0]; simp
  have hbig : ∀ δ' : ℝ, d ≤ δ' → (((n + M) ^ 4 : ℕ) : ℝ) ≤ (lm : ℝ) ^ δ' := by
    intro δ' hδ'
    have h1 : (((n + M : ℕ) : ℝ) ^ k₀) ≤ lm := by exact_mod_cast hlam'
    have h2 := Real.rpow_le_rpow (by positivity) h1 hd0.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    refine le_trans ?_ (le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl1) hδ'))
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + M)) (by
      exact_mod_cast hk4)
  have small : ∀ δ' : ℝ, d ≤ δ' → ∀ e : ℕ, e ≤ (n + M) ^ 4 →
      (2 : ℝ) ^ (-(lm : ℝ) ^ δ') ≤ 1 / 2 ^ e := fun δ' h e he =>
    two_rpow_neg_le _ e (le_trans (by exact_mod_cast he) (hbig δ' h))
  set k := n + M + 2 with hk
  have hexp : n * k + n + 3 ≤ (n + M) ^ 4 := by
    set s := n + M with hs
    have h1 : n * k ≤ s * (s + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 16 ≤ s := by omega
    have h3 : s * (s + 2) + s + 3 ≤ 3 * s ^ 2 := by nlinarith
    have h4 : 3 * s ^ 2 ≤ s ^ 4 := by
      have : 3 ≤ s ^ 2 := by nlinarith
      calc 3 * s ^ 2 ≤ s ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ this
        _ = s ^ 4 := by ring
    omega
  have hnM : 2 * k ≤ n * M := by
    have h1 : 8 * M ≤ n * M := Nat.mul_le_mul_right _ hn8
    have h2 : n * 8 ≤ n * M := Nat.mul_le_mul_left _ hM8
    omega
  have hnMt : n * M ≤ t := Nat.le_mul_of_pos_right _ (by positivity)
  have htk : 2 * k ≤ t := le_trans hnM hnMt
  have htR : (n : ℝ) * M * (2 ^ n / 2 ^ M) ≤ t := by
    have h : (2 : ℝ) ^ n / 2 ^ M ≤ ((max 1 (2 ^ (n - M)) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 ^ n ≤ max 1 (2 ^ (n - M)) * 2 ^ M := by
        refine le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ (n - M) + M)) ?_
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (le_max_right _ _)
      exact_mod_cast this
    rw [ht]
    push_cast at h ⊢
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  -- the probability of a large fibre, for injective `H`
  have hbad1 : ∀ k2, Inj H lm n k2 → coinAvg (G.keyLen lm (10 * n) M)
      (fun k1 => if bad k1 k2 then 1 else 0) ≤ 1 / 2 ^ (n + 1) := by
    intro k2 hinj
    set η : ℝ := (2 : ℝ) ^ (-(lm : ℝ) ^ δG) with hη
    have hη0 : 0 ≤ η := by rw [hη]; positivity
    set I := Finset.univ.filter (fun x : Fin k → (Fin n → Bool) => Function.Injective x) with hI
    have lower : ∀ k1, (if bad k1 k2 then (1 : ℝ) else 0) * ((t : ℝ) / 2) ^ k
        ≤ ∑ x ∈ I, (if ∀ j j', E k1 k2 (x j) = E k1 k2 (x j') then 1 else 0) := by
      intro k1
      split
      · rename_i h
        obtain ⟨y, hy⟩ := h
        rw [one_mul]
        exact many_tuples (E k1 k2) (bits y) t k htk hy
      · rw [zero_mul]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    have upper : ∀ x ∈ I, coinAvg (G.keyLen lm (10 * n) M)
        (fun k1 => if ∀ j j', E k1 k2 (x j) = E k1 k2 (x j') then 1 else 0)
        ≤ (1 / 2 ^ M) ^ (k - 1) + 2 * η := by
      intro x hx
      have hxi : Function.Injective x := by simpa [hI] using hx
      set l := List.ofFn (fun j => (H.circ lm n (10 * n) k2).eval (bits (x j))) with hl
      have hll : l.length = k := by rw [hl, List.length_ofFn]
      have hmem : ∀ a, a ∈ l ↔ ∃ j, (H.circ lm n (10 * n) k2).eval (bits (x j)) = a := by
        intro a
        rw [hl, List.mem_ofFn]
      have hnd : l.Nodup := by
        rw [hl, List.nodup_ofFn]
        intro j j' h
        have := hinj _ _ (by simp [bits]) (by simp [bits]) h
        exact hxi (List.ofFn_injective this)
      have h := hml (10 * n) M (by omega) (by omega) (by omega) l
        (fun h => by rw [h] at hll; simp only [List.length_nil] at hll; omega) hnd (fun a ha => by
          obtain ⟨j, rfl⟩ := (hmem a).1 ha
          exact eval_len _ (hHout k2) _) (by omega)
      rw [hll] at h
      refine le_trans (le_of_eq ?_) h
      congr 1; funext k1
      refine if_congr ?_ rfl rfl
      constructor
      · intro h a ha b hb
        obtain ⟨j, rfl⟩ := (hmem a).1 ha
        obtain ⟨j', rfl⟩ := (hmem b).1 hb
        exact h j j'
      · intro h j j'
        exact h _ ((hmem _).2 ⟨j, rfl⟩) _ ((hmem _).2 ⟨j', rfl⟩)
    have h1 := ca_mono _ _ _ lower
    rw [ca_sum] at h1
    have mulc : ∀ (c : ℝ) (j : ℕ) (g : (Fin j → Bool) → ℝ),
        coinAvg j (fun r => g r * c) = coinAvg j g * c := by
      intro c j g
      unfold coinAvg
      rw [← Finset.sum_mul, div_mul_eq_mul_div]
    rw [mulc] at h1
    have h2 := le_trans h1 (Finset.sum_le_card_nsmul I _ _ upper)
    rw [nsmul_eq_mul] at h2
    have hIc : (I.card : ℝ) ≤ 2 ^ (n * k) := by
      have : I.card ≤ 2 ^ (n * k) := by
        refine (Finset.card_le_univ _).trans (le_of_eq ?_)
        simp [pow_mul]
      exact_mod_cast this
    set P := coinAvg (G.keyLen lm (10 * n) M) (fun k1 => if bad k1 k2 then (1 : ℝ) else 0) with hP
    have h3 : P * ((t : ℝ) / 2) ^ k ≤ 2 ^ (n * k) * ((1 / 2 ^ M) ^ (k - 1) + 2 * η) :=
      le_trans h2 (mul_le_mul_of_nonneg_right hIc (by positivity))
    set w : ℝ := (2 / (t : ℝ)) ^ k with hw
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have h4 : P ≤ 2 ^ (n * k) * ((1 / 2 ^ M) ^ (k - 1) + 2 * η) * w := by
      have := mul_le_mul_of_nonneg_right h3 hw0
      have e : ((t : ℝ) / 2) ^ k * w = 1 := by
        rw [hw, ← mul_pow, show (t : ℝ) / 2 * (2 / t) = 1 by field_simp, one_pow]
      rwa [mul_assoc, e, mul_one] at this
    have main : 2 ^ (n * k) * (1 / 2 ^ M) ^ (k - 1) * w ≤ 1 / 2 ^ (n + 2) := by
      have hk1 : k - 1 + 1 = k := by omega
      have e : 2 ^ (n * k) * (1 / (2 : ℝ) ^ M) ^ (k - 1) * w
          = 2 ^ M * ((2 : ℝ) ^ n / 2 ^ M * (2 / t)) ^ k := by
        have e1 : (1 / (2 : ℝ) ^ M) ^ (k - 1) = 2 ^ M * (1 / 2 ^ M) ^ k := by
          conv_rhs => rw [← hk1, pow_succ]
          have : (2 : ℝ) ^ M ≠ 0 := by positivity
          field_simp
        rw [e1, hw, pow_mul, mul_pow, div_pow ((2 : ℝ) ^ n), div_pow 1 ((2 : ℝ) ^ M), one_pow]
        ring
      rw [e]
      have hb : (2 : ℝ) ^ n / 2 ^ M * (2 / t) ≤ 1 / 2 := by
        have h64 : (4 : ℝ) ≤ n * M := by
          have : 4 ≤ n * M := by omega
          exact_mod_cast this
        have h5 : 4 * ((2 : ℝ) ^ n / 2 ^ M) ≤ t :=
          le_trans (mul_le_mul_of_nonneg_right h64 (by positivity)) htR
        rw [← mul_div_assoc, div_le_iff₀ ht0]
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hb k) (by positivity)) (le_of_eq ?_)
      have : (2 : ℝ) ^ k = 2 ^ M * 2 ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [div_pow, one_pow, this]
      have : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp
    have err : 2 ^ (n * k) * (2 * η) * w ≤ 1 / 2 ^ (n + 2) := by
      have hw1 : w ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        rw [div_le_one ht0]
        exact_mod_cast (by omega : 2 ≤ t)
      have hη1 : η ≤ 1 / 2 ^ (n * k + n + 3) := small δG (min_le_right _ _) _ hexp
      calc 2 ^ (n * k) * (2 * η) * w ≤ 2 ^ (n * k) * (2 * (1 / 2 ^ (n * k + n + 3))) * 1 := by
            gcongr
        _ = 1 / 2 ^ (n + 2) := by
            rw [show n * k + n + 3 = n * k + (n + 2) + 1 by omega, pow_succ, pow_add]
            have : (2 : ℝ) ^ (n * k) ≠ 0 := by positivity
            field_simp
    have e : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ (n + 2) + 1 / 2 ^ (n + 2) := by
      rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
      ring
    rw [e]
    refine le_trans h4 ?_
    rw [mul_add, add_mul]
    exact add_le_add main err
  -- all keys
  have hbadA : coinAvg (G.keyLen lm (10 * n) M) (fun k1 =>
      coinAvg (H.keyLen lm n (10 * n)) (fun k2 => if bad k1 k2 then 1 else 0)) ≤ 1 / 2 ^ n := by
    rw [ca_comm]
    have hpt : ∀ k2, coinAvg (G.keyLen lm (10 * n) M) (fun k1 => if bad k1 k2 then (1 : ℝ) else 0)
        ≤ 1 / 2 ^ (n + 1) + (if Inj H lm n k2 then 0 else 1) := by
      intro k2
      by_cases h : Inj H lm n k2
      · rw [if_pos h, add_zero]
        exact hbad1 k2 h
      · rw [if_neg h]
        refine le_trans (ca_le_one _ _ (fun _ => by split <;> norm_num)) ?_
        have : (0 : ℝ) ≤ 1 / 2 ^ (n + 1) := by positivity
        linarith
    refine le_trans (ca_mono _ _ _ hpt) ?_
    rw [ca_add, ca_const]
    have hc := hcl n (by omega)
    have hη : (2 : ℝ) ^ (-(lm : ℝ) ^ δH) ≤ 1 / 2 ^ (3 * n + 2) := by
      refine small δH (min_le_left _ _) _ (le_trans ?_ hexp)
      have : n * 3 ≤ n * k := Nat.mul_le_mul_left _ (by omega)
      omega
    have h8 : (1 : ℝ) / 2 ^ (10 * n) ≤ 1 / 2 ^ (3 * n + 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hcol' : (2 : ℝ) ^ n * 2 ^ n * (1 / 2 ^ (10 * n) + (2 : ℝ) ^ (-(lm : ℝ) ^ δH))
        ≤ 1 / 2 ^ (n + 1) := by
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h8 hη) (by positivity)) (le_of_eq ?_)
      have e1 : (2 : ℝ) ^ (3 * n + 2) = 2 ^ n * 2 ^ n * 2 ^ (n + 1) * 2 := by
        rw [← pow_add, ← pow_add, ← pow_succ]
        congr 1; omega
      rw [e1]
      have : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring
    have e : (1 : ℝ) / 2 ^ n = 1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) := by
      rw [pow_succ]; ring
    rw [e]
    exact add_le_add le_rfl (le_trans hc hcol')
  -- split the inversion probability
  have hsplit : ε ≤ coinAvg (G.keyLen lm (10 * n) M) (fun k1 =>
        coinAvg (H.keyLen lm n (10 * n)) (fun k2 => if bad k1 k2 then 1 else 0))
      + (t : ℝ) * 2 ^ M / 2 ^ n * succ := by
    have mulc : ∀ (c : ℝ) (j : ℕ) (g : (Fin j → Bool) → ℝ),
        c * coinAvg j g = coinAvg j (fun r => c * g r) := by
      intro c j g
      unfold coinAvg
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hinv', hsucc', mulc, ← ca_add]
    refine ca_mono _ _ _ (fun k1 => ?_)
    rw [mulc, ← ca_add]
    refine ca_mono _ _ _ (fun k2 => ?_)
    set c : ℝ := (t : ℝ) * 2 ^ M / 2 ^ n with hc
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have e : (if bad k1 k2 then (1 : ℝ) else 0) + c * coinAvg (O.coins lm n Sn) (fun ρ =>
          coinAvg M (fun y => Inv (f k1 k2 ρ) (bits y)))
        = coinAvg (O.coins lm n Sn) (fun ρ => (if bad k1 k2 then (1 : ℝ) else 0)
          + c * coinAvg M (fun y => Inv (f k1 k2 ρ) (bits y))) := by
      rw [ca_add, ca_const, mulc]
    rw [e]
    refine ca_mono _ _ _ (fun ρ => ?_)
    have hnn : 0 ≤ coinAvg M (fun y => Inv (f k1 k2 ρ) (bits y)) :=
      ca_nonneg _ _ (fun _ => (Inv01 _ _).1)
    by_cases h : bad k1 k2
    · rw [if_pos h]
      have h1 : coinAvg n (fun x => Inv (f k1 k2 ρ) ((f k1 k2 ρ).eval (bits x))) ≤ 1 :=
        ca_le_one _ _ (fun _ => (Inv01 _ _).2)
      have := mul_nonneg hc0 hnn
      linarith
    · rw [if_neg h, zero_add]
      set F : (Fin n → Bool) → (Fin M → Bool) := fun x i => (E k1 k2 x).getD (i : ℕ) false with hF
      have hFb : ∀ x, E k1 k2 x = bits (F x) := fun x =>
        (getD_ofFn_eq _ (hEl _ _ _) (F x)).1 rfl
      have e1 : (fun x : Fin n → Bool => Inv (f k1 k2 ρ) ((f k1 k2 ρ).eval (bits x)))
          = fun x => Inv (f k1 k2 ρ) (bits (F x)) := by
        funext x
        rw [hfe k1 k2 ρ (bits x) (by simp [bits]), ← hFb]
      rw [e1]
      refine load_avg F (fun y => Inv (f k1 k2 ρ) (bits y)) (fun _ => (Inv01 _ _).1) t (fun y => ?_)
      have : Finset.univ.filter (fun x => F x = y)
          = Finset.univ.filter (fun x => E k1 k2 x = bits y) := by
        refine Finset.filter_congr (fun x _ => ?_)
        rw [hFb]
        exact ⟨fun h => by rw [h], fun h => List.ofFn_injective h⟩
      rw [this]
      exact le_of_lt (not_le.1 (fun hle => h ⟨y, hle⟩))
  -- conclude
  have hεbig : (2 : ℝ) / 2 ^ n ≤ ε := by
    refine le_trans ?_ hinv.le
    have h1 : (1 : ℝ) - n ≤ (n : ℝ) ^ (3 * δ) - ((min n M : ℕ) : ℝ) := by
      have : ((min n M : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left _ _
      linarith
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1)
    rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
  have hhalf : ε / 2 ≤ (t : ℝ) * 2 ^ M / 2 ^ n * succ := by
    have : (1 : ℝ) / 2 ^ n ≤ ε / 2 := by
      have e : (1 : ℝ) / 2 ^ n = (2 / 2 ^ n) / 2 := by ring
      rw [e]; linarith
    linarith
  have htmin : t = n * M * 2 ^ (n - min n M) := by
    rw [ht]
    congr 1
    have h1 : n - min n M = n - M := by omega
    rw [h1, max_eq_right (Nat.one_le_two_pow)]
  have htc : (t : ℝ) * 2 ^ M / 2 ^ n = n * M * 2 ^ M / 2 ^ (min n M) := by
    have h1 : (2 : ℝ) ^ (n - min n M) * 2 ^ (min n M) = 2 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
    rw [htmin]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), ← h1]
    ring
  rw [htc] at hhalf
  have hsucc0 : 0 ≤ succ := by
    rw [hsucc']
    exact ca_nonneg _ _ (fun _ => ca_nonneg _ _ (fun _ => ca_nonneg _ _ (fun _ =>
      ca_nonneg _ _ (fun _ => (Inv01 _ _).1))))
  have hnM0 : (0 : ℝ) < 2 * n * M := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    positivity
  -- the final inequality, multiplied out
  set a : ℝ := (n : ℝ) ^ (3 * δ) with ha
  set b : ℝ := (n : ℝ) ^ (2 * δ) with hb
  set u : ℝ := ((min n M : ℕ) : ℝ) with hu
  have hpu : (2 : ℝ) ^ (min n M) = (2 : ℝ) ^ u := by rw [hu, Real.rpow_natCast]
  have hpM : (2 : ℝ) ^ M = (2 : ℝ) ^ (M : ℝ) := by rw [Real.rpow_natCast]
  have h1 : (2 : ℝ) ^ (a - u) * (2 : ℝ) ^ u ≤ (2 * n * M) * (2 : ℝ) ^ (M : ℝ) * succ := by
    have h2 := le_trans (div_le_div_of_nonneg_right hinv.le two_pos.le) hhalf
    rw [hpu, hpM] at h2
    have hu0 : (0 : ℝ) < (2 : ℝ) ^ u := Real.rpow_pos_of_pos two_pos _
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ u)
    have e1 : (2 : ℝ) ^ (a - u) / 2 * (2 * (2 : ℝ) ^ u) = (2 : ℝ) ^ (a - u) * (2 : ℝ) ^ u := by ring
    have e2 : (n : ℝ) * M * (2 : ℝ) ^ (M : ℝ) / (2 : ℝ) ^ u * succ * (2 * (2 : ℝ) ^ u)
        = (2 * n * M) * (2 : ℝ) ^ (M : ℝ) * succ := by
      have := hu0.ne'
      field_simp
    rwa [e1, e2] at h3
  rw [← Real.rpow_add two_pos, show a - u + u = a by ring] at h1
  have h4 : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - b) * (2 : ℝ) ^ (b - M) * (2 : ℝ) ^ (M : ℝ) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [h4] at h1
  have h5 : (2 * n * M) * (2 : ℝ) ^ (b - M) * (2 : ℝ) ^ (M : ℝ)
      ≤ (2 * n * M) * (2 : ℝ) ^ (M : ℝ) * succ := by
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right hgm
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (b - M) * (2 : ℝ) ^ (M : ℝ))
    rw [mul_assoc, mul_assoc ((2 : ℝ) ^ (a - b))]
    exact this
  have hpos : (0 : ℝ) < (2 * n * M) * (2 : ℝ) ^ (M : ℝ) :=
    mul_pos hnM0 (Real.rpow_pos_of_pos two_pos _)
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h5) hpos
  ring

end Dev.Claim47
end NearOptOWF
end

section
/-!
# Claim 4.7, clause 4: uniformity on pre-images
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Claim47
open Dev.Formula Dev.Compiler Dev.Hybrid Dev.Claim46

/-! ## The patched circuit -/

/-- On `x ++ b ++ v`: `v` if `x = a`, else the punctured circuit described by `b`, at `x`. -/
def patch (n Wc : ℕ) (a x b v : List Bool) : List Bool :=
  if x = a then v else univ n (10 * n) Wc (b ++ x)

lemma patch_prog (n Wc : ℕ) (a : List Bool) : ∃ f : List Bool → List Bool,
    Prog (n + (Wc + 10 * n)) f (uBound (11 * n + Wc + 2) + 205 * n + 10) ∧
    (∀ z, (f z).length = 10 * n) ∧
    ∀ x b v : List Bool, x.length = n → b.length = Wc → v.length = 10 * n →
      f (x ++ (b ++ v)) = patch n Wc a x b v := by
  set L := n + (Wc + 10 * n) with hL
  have inH := (Prog.proj L n Wc (by omega)).append (Prog.proj L 0 n (by omega))
  have evH := inH.comp (univ_prog n (10 * n) Wc) (fun _ _ => by simp)
  have pv := Prog.proj L (n + Wc) (10 * n) (by omega)
  have cmp := prog_eqConst (Prog.proj L 0 n (by omega)) (K := n) (fun _ _ => by simp) a
  have all := (evH.append pv).append cmp
  have last := Prog.forms (10 * n + 10 * n + 1) (10 * n) 20 (fun j =>
      .disj (.conj (.var (10 * n + 10 * n)) (.var (10 * n + j)))
        (.conj (.neg (.var (10 * n + 10 * n))) (.var j)))
    (fun j hj => by
      simp only [Fm.Below]
      omega) (fun j _ => by simp [Fm.sz])
  have tot := all.comp last (fun y _ => by simp [univ_length]; omega)
  refine ⟨_, tot.mono ?_, fun z => by simp, fun x b v hx hb hv => ?_⟩
  · have e : n + 10 * n + Wc + 2 = 11 * n + Wc + 2 := by omega
    rw [e]
    omega
  · set y := x ++ (b ++ v) with hy
    have gx : ∀ t < n, y.getD (0 + t) false = x.getD t false := fun t ht => by
      rw [Nat.zero_add, hy, getD_app_l _ _ _ (by omega)]
    have gb : ∀ t < Wc, y.getD (n + t) false = b.getD t false := fun t ht => by
      rw [hy, getD_app_r _ _ _ t (by omega), getD_app_l _ _ _ (by omega)]
    have gv : ∀ t < 10 * n, y.getD (n + Wc + t) false = v.getD t false := fun t ht => by
      rw [hy, getD_app_r _ _ _ (Wc + t) (by omega), getD_app_r _ _ _ t (by omega)]
    have eB := map_range_getD y n b Wc hb gb
    have eV := map_range_getD y (n + Wc) v (10 * n) hv gv
    have eX := map_range_getD y 0 x n hx gx
    simp only [eB, eV, eX]
    set fv := univ n (10 * n) Wc (b ++ x) with hfv
    have lf : fv.length = 10 * n := univ_length _ _ _ _
    set u := fv ++ v ++ [decide (x = a)] with hu
    have u1 : ∀ j < 10 * n, u.getD j false = fv.getD j false := fun j hj => by
      rw [hu, List.append_assoc, getD_app_l _ _ _ (by omega)]
    have u2 : ∀ j < 10 * n, u.getD (10 * n + j) false = v.getD j false := fun j hj => by
      rw [hu, List.append_assoc, getD_app_r _ _ _ j (by omega), getD_app_l _ _ _ (by omega)]
    have u3 : u.getD (10 * n + 10 * n) false = decide (x = a) := by
      rw [hu, getD_app_r _ _ _ 0 (by simp [lf, hv])]
      rfl
    have lp : (patch n Wc a x b v).length = 10 * n := by
      unfold patch
      split
      · exact hv
      · exact univ_length _ _ _ _
    apply List.ext_getElem
    · simp [lp]
    intro j h1 h2
    have hj : j < 10 * n := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Fm.ev, u1 j hj, u2 j hj, u3]
    rw [← List.getD_eq_getElem _ false h2]
    unfold patch
    rw [← hfv]
    by_cases h : x = a
    · simp [h]
    · simp [h]

/-! ## Codes of compositions with a hard-wired circuit -/

lemma comp_wiring {n N K : ℕ} {P : List Gate} {os : List ℕ} {hP : WF (n + K) P}
    {ho : ∀ o ∈ os, o < n + K + P.length} (g : MCircuit N) (S : ℕ) :
    Wiring K (fun c => (padTo S (comp g (mkT n K P os hP ho c))).code) ∧
    ∀ c, (padTo S (comp g (mkT n K P os hP ho c))).code.length
      = (padTo S (comp g (mkT n K P os hP ho []))).code.length := by
  set T : List Bool → MCircuit n := fun c => mkT n K P os hP ho c with hT
  set off := n + (K + P.length) with hoff
  set rel : ℕ → ℕ := fun w => if w < N then off + w else off + os.length + (w - N) with hrel
  set B : List Gate := P ++ os.map (fun o => Gate.or o o) ++ g.base.gates.map (gmap rel) with hB
  have ecomp : ∀ c, comp g (T c) = mkMCircuit n (constGates K c ++ B) (g.outs.map rel) := by
    intro c
    have hl : (T c).base.gates.length = K + P.length := by simp [hT, mkT, constGates]
    have ho' : (T c).outs = os := rfl
    have hg' : (T c).base.gates = constGates K c ++ P := rfl
    have e : comp g (T c) = mkMCircuit n ((T c).base.gates
        ++ (T c).outs.map (fun o => Gate.or o o) ++ g.base.gates.map (gmap rel))
        (g.outs.map rel) := by
      have er : (fun w => if w < N then n + (T c).base.gates.length + w
          else n + (T c).base.gates.length + (T c).outs.length + (w - N)) = rel := by
        funext w
        rw [hl, ho']
      have e' : g.base.gates.map (gmap rel) = g.base.gates.map (fun gt => match gt with
          | .const b => Gate.const b
          | .not i => .not (rel i)
          | .and i j => .and (rel i) (rel j)
          | .or i j => .or (rel i) (rel j)) := by
        apply List.map_congr_left
        intro gt _
        cases gt <;> rfl
      rw [e', ← er]
      rfl
    rw [e, hg', ho', hB]
    simp only [List.append_assoc]
  have split : ∃ rest : List Gate, ∀ c, (comp g (T c)).base.gates = constGates K c ++ rest := by
    refine ⟨B.mapIdx (fun i gt => if ∀ j ∈ gt.refs, j < n + (i + K) then gt else Gate.const false),
      fun c => ?_⟩
    rw [ecomp]
    unfold mkMCircuit
    dsimp only
    rw [List.mapIdx_append]
    congr 1
    · apply List.ext_getElem
      · simp
      intro i h1 h2
      have hc : (constGates K c)[i]'h2 = Gate.const (c.getD i false) := by
        simp [constGates]
      simp only [List.getElem_mapIdx, hc, Gate.refs, List.not_mem_nil, false_implies,
        implies_true, if_true]
    · have : (constGates K c).length = K := by simp [constGates]
      rw [this]
  obtain ⟨rest, hrest⟩ := split
  have hlen : ∀ c, (comp g (T c)).base.gates.length = (comp g (T [])).base.gates.length := by
    intro c
    rw [hrest, hrest]
    simp [constGates]
  have houts : ∀ c, (comp g (T c)).outs = (comp g (T [])).outs := by
    intro c
    rw [ecomp, ecomp]
    unfold mkMCircuit
    simp [constGates]
  have hsize : ∀ c, (comp g (T c)).size = (comp g (T [])).size := fun c => by
    unfold MCircuit.size
    rw [hlen, houts]
  have w : Wiring K (fun c => (padTo S (comp g (T c))).code) := by
    refine code_wiring K (fun c => padTo S (comp g (T c)))
      (rest ++ List.replicate (S - (comp g (T [])).size) (Gate.const false))
      (comp g (T [])).outs (fun c => ?_) (fun c => houts c)
    show (comp g (T c)).base.gates ++ List.replicate (S - (comp g (T c)).size) (Gate.const false) = _
    rw [hrest, hsize, List.append_assoc]
  refine ⟨w, fun c => ?_⟩
  have : (padTo S (comp g (T c))).base.gates.length
      = (padTo S (comp g (T []))).base.gates.length := by
    simp only [padTo, List.length_append, List.length_replicate]
    rw [hlen, hsize]
  have e : (padTo S (comp g (T c))).outs.length = (padTo S (comp g (T []))).outs.length :=
    congrArg List.length (houts c)
  show (padTo S (comp g (T c))).code.length = (padTo S (comp g (T []))).code.length
  rw [code_length, code_length, this, e]

/-! ## Clause 4 -/

lemma exponent_gap (lam n k₀ : ℕ) (c δ : ℝ) (hc : 0 < c) (hcδ : c ≤ δ / 2) (hk : 8 ≤ (k₀ : ℝ) * δ)
    (hn : 2 ≤ n) (hlam : n ^ k₀ ≤ lam) :
    ((n + 3 : ℕ) : ℝ) + (lam : ℝ) ^ c ≤ (lam : ℝ) ^ δ := by
  have hδ : 0 < δ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : ((n : ℝ) ^ k₀) ≤ lam := by exact_mod_cast hlam
  have hl1 : (1 : ℝ) ≤ lam := le_trans (one_le_pow₀ hn1) hl
  set u := (lam : ℝ) ^ (δ / 2) with hu
  have huu : (lam : ℝ) ^ δ = u * u := by
    rw [hu, ← Real.rpow_add (by linarith)]
    congr 1; ring
  have hcu : (lam : ℝ) ^ c ≤ u := Real.rpow_le_rpow_of_exponent_le hl1 hcδ
  have hnu : (n : ℝ) ^ 4 ≤ u := by
    have h1 : ((n : ℝ) ^ k₀) ^ (δ / 2) ≤ u := Real.rpow_le_rpow (by positivity) hl (by linarith)
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast (n : ℝ) k₀, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    push_cast
    linarith
  have h3 : (8 : ℝ) * n ≤ (n : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ n)
    nlinarith
  rw [huu]
  push_cast
  nlinarith

set_option maxHeartbeats 1000000 in
theorem claim_unif (O : MIOScheme) (hO : O.IsSubexpIO) (H : PPRF) (hH : H.IsSubexpPPRF)
    (m : ℕ → ℕ) (A : Inverter) (hA : A.IsPPT) :
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (S₀ : Polynomial ℕ), 1 ≤ k₀ ∧ ∀ lam S : ℕ → ℕ,
      (∃ r : Polynomial ℕ, ∀ n, lam n ≤ r.eval n ∧ S n ≤ r.eval n) →
      (∀ n, n ≤ lam n) → (∀ n, n ^ k₀ ≤ lam n) → (∀ n, S₀.eval (lam n + n + m n) ≤ S n) →
      ∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ g : MCircuit (10 * n),
        g.size ≤ p.eval n → g.size + S₀.eval (lam n + n + m n) ≤ S n →
        ∀ y : List Bool, (∃ z : Fin (10 * n) → Bool, g.eval (List.ofFn z) = y) →
          HybridXorLift.tvDist (sampA O H A (lam n) (S n) n g y)
              (idealDist g y (sampA O H A (lam n) (S n) n g y none)) ≤
            2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c) := by
  obtain ⟨codeH, LP, CP, hHsize, hpunc, hHC⟩ := pprf_data H hH
  obtain ⟨_, _, _, _, hHm, hHcorr, δH, hδH, hHsec⟩ := hH
  obtain ⟨pD, qR, pL, hdist⟩ := invE_dist O hO A hA
  obtain ⟨pDio, hio⟩ := invE_io O hO A hA
  obtain ⟨⟨qO, hqO⟩, ⟨cO, MO, hMO⟩, _, δO, hδO, hOsec⟩ := hO
  obtain ⟨dO, hdO⟩ := exists_circuit_of_oracleTM MO
  set δ := min δH δO with hδd
  have hδ : 0 < δ := lt_min hδH hδO
  set k₀ := ⌈8 / δ⌉₊ + 1 with hk₀
  have hk8 : 8 ≤ (k₀ : ℝ) * δ := by
    have h1 : 8 / δ ≤ (k₀ : ℝ) := by
      refine le_trans (Nat.le_ceil _) ?_
      rw [hk₀]; push_cast; linarith
    rwa [div_le_iff₀ hδ] at h1
  set S₀ : Polynomial ℕ := (CP + 1000 * (CP + 11 * Polynomial.X + 2) ^ 5 + codeH
    + 300 * Polynomial.X + 100).comp (12 * Polynomial.X) with hS₀
  refine ⟨δ / 2, by linarith, k₀, S₀, by omega, fun lam S hr hnlam hklam hS p => ?_⟩
  obtain ⟨r, hr⟩ := hr
  -- the polynomial bounds, in terms of `λ`
  set pM : Polynomial ℕ := 300 * Polynomial.X + r + 20 * p + 2 * codeH.comp (12 * Polynomial.X)
    + 200 with hpM
  set sP : Polynomial ℕ := 12 * Polynomial.X with hsP
  set LPp := LP.comp sP with hLPp
  set CPp := CP.comp sP with hCPp
  set NpP : Polynomial ℕ := 2 * sP + 2 * LPp + 9 with hNpP
  set pNo : Polynomial ℕ := 2 * Polynomial.X + 2 * (20 * (2 * pM + 2) ^ 2)
    + 2 * qO.comp (3 * pM) + 7 with hpNo
  set pCO : Polynomial ℕ := (pNo + (pNo + 2) ^ cO + 2) ^ dO with hpCO
  set pD' : Polynomial ℕ := 2 * (NpP * (9 * NpP + 20)
      + 10 * Polynomial.X * ((LPp + 1) * (3 * LPp + 20) + 2)) + CPp + pCO + pD.comp pM
      + 100 * Polynomial.X + 100 with hpD'
  set p' : Polynomial ℕ := pD' + pDio.comp pM + r + 11 * Polynomial.X with hp'
  have htend : Filter.Tendsto lam Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hnlam Filter.tendsto_id
  filter_upwards [htend.eventually (hOsec p'), htend.eventually (hHsec p'),
    Filter.eventually_ge_atTop 2] with n hOs hHs hn2 g hgp hgS y hy
  have hn : 1 ≤ n := by omega
  have hln := hnlam n
  set M := pM.eval (lam n) with hM
  have hMe : M = 300 * lam n + r.eval (lam n) + 20 * p.eval (lam n)
      + 2 * codeH.eval (12 * lam n) + 200 := by
    rw [hM, hpM]; simp [hsP, Polynomial.eval_comp]
  have hSr : S n ≤ r.eval (lam n) := le_trans (hr n).2 (poly_mono _ hln)
  have hpm : p.eval n ≤ p.eval (lam n) := poly_mono _ hln
  have hp'e : p'.eval (lam n) = pD'.eval (lam n) + pDio.eval M + r.eval (lam n) + 11 * lam n := by
    rw [hp', hM]; simp [Polynomial.eval_comp]
  set lm := lam n with hlm
  set Sn := S n with hSn
  set ε : ℝ := (2 : ℝ) ^ (-(lm : ℝ) ^ δ) with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hl1 : 1 ≤ lm := by omega
  have εH : (2 : ℝ) ^ (-(lm : ℝ) ^ δH) ≤ ε := eps_le lm hl1 _ _ (min_le_left _ _)
  have εO : (2 : ℝ) ^ (-(lm : ℝ) ^ δO) ≤ ε := eps_le lm hl1 _ _ (min_le_right _ _)
  have hHout : ∀ k : Fin (H.keyLen lm n (10 * n)) → Bool,
      (H.circ lm n (10 * n) k).outs.length = 10 * n := fun k => hHm _ _ _ k
  set s := lm + n + 10 * n with hs
  have hs12 : s ≤ 12 * lm := by omega
  have hHsz : ∀ k : Fin (H.keyLen lm n (10 * n)) → Bool,
      (H.circ lm n (10 * n) k).size ≤ codeH.eval s := fun k => hHsize _ _ _ k
  have hHsz' : codeH.eval s ≤ codeH.eval (12 * lm) := poly_mono _ hs12
  set t := lm + n + m n with ht
  have hs12t : s ≤ 12 * t := by omega
  have hS₀e : S₀.eval t = CP.eval (12 * t) + 1000 * (CP.eval (12 * t) + 11 * (12 * t) + 2) ^ 5
      + codeH.eval (12 * t) + 300 * (12 * t) + 100 := by
    rw [hS₀]; simp [hsP, Polynomial.eval_comp]
  have hcodeS : codeH.eval s ≤ codeH.eval (12 * t) := poly_mono _ hs12t
  have hCPS : CP.eval s ≤ CP.eval (12 * t) := poly_mono _ hs12t
  obtain ⟨z0, hz0⟩ := hy
  have hyl : y.length = g.outs.length := by rw [← hz0]; exact eval_len _ rfl _
  have hyg : y.length ≤ g.size := by unfold MCircuit.size; omega
  -- the compiled punctured-circuit machine
  have hC' := hHC lm n (10 * n)
  rw [← hs] at hC'
  obtain ⟨Np, hNp⟩ : ∃ N, N = 2 * s + 2 * LP.eval s + 9 := ⟨_, rfl⟩
  rw [← hNp] at hC'
  obtain ⟨CPH, hCPH1, hCPH2⟩ := hC'
  set Wc := CPH.outs.length with hWc
  have hWcle : Wc ≤ CP.eval s := by omega
  set PP := QAdvFew.PoQOracle.tup [unary lm, unary n, unary (10 * n)] with hPP
  have hPPl : PP.length = 2 * s + 6 := by
    rw [hPP, tup_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
      List.length_replicate]
    omega
  set bk : (Fin (H.keyLen lm n (10 * n)) → Bool) → List Bool → List Bool := fun k a =>
    CPH.eval (padIn Np (PP ++ QAdvFew.PoQOracle.tup [H.punc lm n (10 * n) k a])) with hbk
  have hbkl : ∀ k a, (bk k a).length = Wc := fun k a => by simp [hbk, MCircuit.eval, hWc]
  -- the template, for each puncture point
  set K := Wc + 10 * n with hK
  have templ : ∀ a : List Bool, a.length = n → ∃ T : List Bool → MCircuit n,
      (∀ k (v : List Bool), v.length = 10 * n →
        (∀ x : List Bool, x.length = n → (comp g (T (bk k a ++ v))).eval x =
          g.eval (if x = a then v else (H.circ lm n (10 * n) k).eval x))) ∧
      (∀ c, (comp g (T c)).size ≤ Sn) ∧
      Wiring K (fun c => (padTo Sn (comp g (T c))).code) ∧
      (∀ c, (padTo Sn (comp g (T c))).code.length = (padTo Sn (comp g (T []))).code.length) := by
    intro a ha
    obtain ⟨f, hf, hfl, hfs⟩ := patch_prog n Wc a
    obtain ⟨P, os, hP, hPl, hos, hPf⟩ := hf
    have hosl : os.length = 10 * n := by
      have := hPf (List.replicate (n + K) false) (by simp [hK])
      have := congrArg List.length this
      simpa [hfl] using this
    refine ⟨fun c => mkT n K P os hP hos c, ?_, ?_, (comp_wiring g Sn).1, (comp_wiring g Sn).2⟩
    · intro k v hv x hx
      have hc : (bk k a ++ v).length = K := by rw [List.length_append, hbkl, hv]
      rw [(comp_facts g (mkT n K P os hP hos (bk k a ++ v)) hosl).1 x hx, mkT_eval _ x hc,
        hPf (x ++ (bk k a ++ v)) (by rw [List.length_append, hx, hc]),
        hfs x _ v hx (hbkl _ _) hv]
      congr 1
      unfold patch
      by_cases h : x = a
      · rw [if_pos h, if_pos h]
      rw [if_neg h, if_neg h]
      obtain ⟨rest, hrest⟩ := hCPH2 k a ha
      have e : bk k a = (H.pcirc lm n (10 * n) (H.punc lm n (10 * n) k a)).code ++ rest := by
        rw [← hrest, hbk]
        dsimp only
        rw [hPP, ← tup_append]
        rfl
      have hc' := hHcorr lm n (10 * n) k a x ha hx h
      have houts : (H.pcirc lm n (10 * n) (H.punc lm n (10 * n) k a)).outs.length = 10 * n := by
        have := congrArg List.length hc'
        rw [eval_len _ (hHout k)] at this
        simpa [MCircuit.eval] using this
      rw [e, univ_spec Wc _ rest (by rw [← e]; exact hbkl _ _) houts x hx, hc']
    · intro c
      have h1 := (comp_facts g (mkT n K P os hP hos c) hosl).2
      have h2 : uBound (11 * n + Wc + 2)
          ≤ 1000 * (CP.eval (12 * t) + 11 * (12 * t) + 2) ^ 5 := by
        unfold uBound
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have h3 : (mkT n K P os hP hos c).base.gates.length = K + P.length := by
        simp [mkT, constGates]
      unfold MCircuit.size at hgS h1 ⊢
      dsimp only
      omega
  -- the two uses of `iO`
  have hgsz : g.size ≤ p.eval lm := le_trans hgp hpm
  have hiostep : ∀ (P : List Bool → Bool) (B : ℕ), Prog n (fun x => [P x]) B → B ≤ M →
      ∀ C C' : MCircuit n, (∀ x : List Bool, x.length = n → C.eval x = C'.eval x) →
        C.size ≤ Sn → C'.size ≤ Sn →
        |invE O A lm n Sn y P C - invE O A lm n Sn y P C'| ≤ ε := by
    intro P B hPp hB C C' h1 h2 h3
    refine le_trans (hio M lm n Sn (p'.eval lm) _ y P hn (by omega) (by omega) (by omega)
      (by omega) (hPp.mono hB) (fun n' C₀ C₁ h4 h5 h6 h7 k' D h8 =>
        hOs n' C₀ C₁ h4 h5 h6 h7 k' D h8) (by omega) (by omega) (by omega) C C' h1 h2 h3) εO
  -- the predicate `x = a`
  have progA : ∀ a : List Bool, Prog n (fun x => [decide (x = a)]) (5 * n + 3) := by
    intro a
    exact ((prog_eqConst (Prog.id n) (K := n) (fun _ h => h) a).mono (by omega))
  -- the quantity for one puncture point
  set Q : List Bool → (Fin (10 * n) → Bool) → ℝ := fun a z =>
    coinAvg (H.keyLen lm n (10 * n)) (fun k =>
      (if (H.circ lm n (10 * n) k).eval a = List.ofFn z then 1 else 0) *
        invE O A lm n Sn y (fun x => decide (x = a)) (comp g (H.circ lm n (10 * n) k))) with hQ
  have main : ∀ a : List Bool, a.length = n → ∀ z1 z2 : Fin (10 * n) → Bool,
      g.eval (List.ofFn z1) = y → g.eval (List.ofFn z2) = y → |Q a z1 - Q a z2| ≤ 5 * ε := by
    intro a ha z1 z2 hz1 hz2
    obtain ⟨T, hTev, hTsz, hTw, hTlc⟩ := templ a ha
    set Cv : (Fin (H.keyLen lm n (10 * n)) → Bool) → List Bool → MCircuit n := fun k v =>
      comp g (T (bk k a ++ v)) with hCv
    set W : (Fin (H.keyLen lm n (10 * n)) → Bool) → List Bool → ℝ := fun k v =>
      invE O A lm n Sn y (fun x => decide (x = a)) (Cv k v) with hW
    have hHcomp : ∀ k, (comp g (H.circ lm n (10 * n) k)).size ≤ Sn := by
      intro k
      have h1 := (comp_facts g _ (hHout k)).2
      have h2 := hHsz k
      unfold MCircuit.size at h1 h2 hgS ⊢
      omega
    -- step 1: hard-wire the value of `H` at `a`
    have step1 : ∀ k, |invE O A lm n Sn y (fun x => decide (x = a)) (comp g (H.circ lm n (10 * n) k))
        - W k ((H.circ lm n (10 * n) k).eval a)| ≤ ε := by
      intro k
      refine hiostep _ _ (progA a) (by omega) _ _ (fun x hx => ?_) (hHcomp k) (hTsz _)
      rw [(comp_facts g _ (hHout k)).1 x hx, hCv]
      dsimp only
      rw [hTev k _ (eval_len _ (hHout k) a) x hx]
      by_cases h : x = a
      · rw [if_pos h, h]
      · rw [if_neg h]
    -- step 2: puncturable security of `H`
    set Φ : (Fin (H.keyLen lm n (10 * n)) → Bool) → (List Bool) → List Bool → ℝ := fun k v w =>
      (if v = w then 1 else 0) * W k v with hΦ
    have step2 : ∀ w : List Bool, w.length = 10 * n →
        |coinAvg (H.keyLen lm n (10 * n)) (fun k => Φ k ((H.circ lm n (10 * n) k).eval a) w) -
          coinAvg (H.keyLen lm n (10 * n)) (fun k => coinAvg (10 * n) (fun u =>
            Φ k (bits u) w))| ≤ ε := by
      intro w hw
      obtain ⟨_, DA, hDAs, hDAe⟩ := hdist M lm n Sn y (fun x => decide (x = a)) hn (by omega)
        (by omega) (by omega) (by omega) ((progA a).mono (by omega))
      set Lc := (padTo Sn (comp g (T []))).code.length with hLc
      have hLcc : ∀ c, (padTo Sn (comp g (T c))).code.length = Lc := hTlc
      have hTS : ∀ c, (padTo Sn (comp g (T c))).size = Sn := fun c => padTo_size _ _ (hTsz c)
      have hLcb : Lc ≤ 20 * (2 * M + 2) ^ 2 := by
        have h2 := code_le (padTo Sn (comp g (T [])))
        rw [hTS] at h2
        exact le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      -- the compiled obfuscator
      set No := 2 * (lm + Lc + O.coins lm n Sn) + 7 with hNo
      obtain ⟨CO, hCO1, hCO2⟩ := hdO No ((No + 2) ^ cO)
      have hrun : ∀ (C : MCircuit n) (ρ : Fin (O.coins lm n C.size) → Bool), C.size = Sn →
          C.code.length = Lc →
          RunsWithin MO [unary lm, C.code, bits ρ] (O.obf lm n C ρ).code ((No + 2) ^ cO) := by
        intro C ρ h1 h2
        have hr := hMO ⟨lm, n, C, ρ⟩
        dsimp only at hr
        refine runs_time ?_ hr
        rw [tup_length]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary, bits,
          List.length_replicate, List.length_ofFn, h1, h2]
        omega
      have hcoins : O.coins lm n Sn ≤ qO.eval (3 * M) :=
        le_trans (hqO lm n Sn) (poly_mono _ (by omega))
      have hCOb : CO.base.gates.length ≤ pCO.eval lm := by
        have e1 : pNo.eval lm = 2 * lm + 2 * (20 * (2 * M + 2) ^ 2) + 2 * qO.eval (3 * M) + 7 := by
          rw [hpNo, hM]; simp [Polynomial.eval_comp]
        have e2 : pCO.eval lm = (pNo.eval lm + (pNo.eval lm + 2) ^ cO + 2) ^ dO := by
          rw [hpCO]; simp
        have h1 : No ≤ pNo.eval lm := by omega
        refine le_trans (le_trans (Nat.le_add_right _ _) hCO1) ?_
        rw [e2]
        gcongr
      -- the distinguisher on `(k{a}, value)`
      have hD : ∀ (R : Fin (qR.eval M) → Bool) (ρ : Fin (O.coins lm n Sn) → Bool),
          ∃ (N : ℕ) (D' : MCircuit N), D'.size ≤ p'.eval lm ∧
            ∀ (k : Fin (H.keyLen lm n (10 * n)) → Bool) (v : List Bool), v.length = 10 * n →
              accepts D' (QAdvFew.PoQOracle.tup [H.punc lm n (10 * n) k a, v])
                = (if v = w then 1 else 0)
                  * accepts (DA R) (obfPad O lm n Sn (Cv k v) ρ).code := by
        intro R ρ
        obtain ⟨fb, hfb, hfbl, hfbs⟩ := back_prog O MO lm n Sn K (fun c => comp g (T c)) hTw hTS
          Lc hLcc No _ CO hCO2 hrun (by omega) _ (DA R) ρ
        have hfb' : Prog K (fun c => [(fb c).headD false])
            (CO.base.gates.length + (DA R).base.gates.length + 10) := by
          refine hfb.congr (fun c _ => ?_)
          obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hfbl c)
          rw [hb]; rfl
        have heq := prog_eqConst (Prog.proj K Wc (10 * n) (by omega)) (K := 10 * n)
          (fun _ _ => by simp) w
        have hgb := prog_and hfb' heq
        obtain ⟨gf, hgf, hgfl, hgfs⟩ := consts_prog (LP.eval s) (10 * n) Np PP (by omega) CPH
          [] [] []
        obtain ⟨D', hD1, hD2⟩ := dist_circuit hgf hgb (fun z hz => by
          rw [hgfl z hz, hK]; simp only [List.length_nil]; omega) (fun _ => rfl)
        refine ⟨_, D', ?_, fun k v hv => ?_⟩
        · refine le_trans hD1 ?_
          have hLPs : LP.eval s ≤ LP.eval (12 * lm) := poly_mono _ hs12
          have hCPs : CP.eval s ≤ CP.eval (12 * lm) := poly_mono _ hs12
          have eN : NpP.eval lm = 2 * (12 * lm) + 2 * LP.eval (12 * lm) + 9 := by
            rw [hNpP, hLPp, hsP]; simp [Polynomial.eval_comp]
          have eD : pD'.eval lm = 2 * (NpP.eval lm * (9 * NpP.eval lm + 20)
              + 10 * lm * ((LP.eval (12 * lm) + 1) * (3 * LP.eval (12 * lm) + 20) + 2))
              + CP.eval (12 * lm) + pCO.eval lm + pD.eval M + 100 * lm + 100 := by
            rw [hpD', hLPp, hCPp, hsP, hM]; simp [Polynomial.eval_comp]
          have hNpb : Np ≤ NpP.eval lm := by omega
          have h1 : Np * (9 * Np + 20) ≤ NpP.eval lm * (9 * NpP.eval lm + 20) := by gcongr
          have h2 : 10 * n * ((LP.eval s + 1) * (3 * LP.eval s + 20) + 2)
              ≤ 10 * lm * ((LP.eval (12 * lm) + 1) * (3 * LP.eval (12 * lm) + 20) + 2) := by
            gcongr
          have h3 : CPH.base.gates.length ≤ CP.eval (12 * lm) := by omega
          have h4 : (DA R).base.gates.length ≤ pD.eval M :=
            le_trans (Nat.le_add_right _ _) (hDAs R)
          simp only [List.length_nil]
          omega
        · have hkp := hpunc lm n (10 * n) k a ha
          rw [← hs] at hkp
          have hl : (bk k a ++ v).length = K := by rw [List.length_append, hbkl, hv]
          refine (hD2 _ (front_len _ (LP.eval s) (10 * n) _ v hkp hv rfl) (bk k a ++ v) hl ?_ _ ?_).symm
          · rw [hgfs _ _ hkp hv]
            simp only [List.nil_append, List.append_nil, hbk]
          · have eV : (List.range (10 * n)).map (fun i => (bk k a ++ v).getD (Wc + i) false) = v :=
              map_range_getD _ Wc v (10 * n) hv (fun t _ => getD_app_r _ _ _ _ (by rw [hbkl]))
            have e1 := hfbs (bk k a ++ v) hl
            obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hfbl (bk k a ++ v))
            rw [hb] at e1
            simp only [eV, hb, List.headD_cons, hCv]
            rw [e1]
            by_cases h : v = w
            · cases b <;> simp [h]
            · simp [h]
      choose N D' hD1 hD2 using hD
      set X : (Fin (qR.eval M) → Bool) → (Fin (O.coins lm n Sn) → Bool) →
          (Fin (H.keyLen lm n (10 * n)) → Bool) → List Bool → ℝ := fun R ρ k v =>
        accepts (D' R ρ) (QAdvFew.PoQOracle.tup [H.punc lm n (10 * n) k a, v]) with hX
      have hΦX : ∀ k (v : List Bool), v.length = 10 * n → Φ k v w =
          coinAvg (qR.eval M) (fun R => coinAvg (O.coins lm n Sn) (fun ρ => X R ρ k v)) := by
        intro k v hv
        have mulc : ∀ (c : ℝ) (j : ℕ) (f : (Fin j → Bool) → ℝ),
            c * coinAvg j f = coinAvg j (fun r => c * f r) := by
          intro c j f
          unfold coinAvg
          rw [← Finset.mul_sum, mul_div_assoc]
        simp only [hΦ, hW]
        rw [hDAe (Cv k v) (hTsz _), mulc]
        congr 1; funext R
        rw [mulc]
        congr 1; funext ρ
        simp only [hX]
        rw [hD2 R ρ k v hv]
      have e1 : coinAvg (H.keyLen lm n (10 * n))
            (fun k => Φ k ((H.circ lm n (10 * n) k).eval a) w)
          = coinAvg (qR.eval M) (fun R => coinAvg (O.coins lm n Sn) (fun ρ =>
              coinAvg (H.keyLen lm n (10 * n)) (fun k =>
                X R ρ k ((H.circ lm n (10 * n) k).eval a)))) := by
        simp only [fun k => hΦX k _ (eval_len _ (hHout k) a)]
        rw [ca_comm]
        congr 1; funext R
        rw [ca_comm]
      have e2 : coinAvg (H.keyLen lm n (10 * n))
            (fun k => coinAvg (10 * n) (fun u => Φ k (bits u) w))
          = coinAvg (qR.eval M) (fun R => coinAvg (O.coins lm n Sn) (fun ρ =>
              coinAvg (H.keyLen lm n (10 * n)) (fun k =>
                coinAvg (10 * n) (fun u => X R ρ k (bits u))))) := by
        have : ∀ (k : Fin (H.keyLen lm n (10 * n)) → Bool) (u : Fin (10 * n) → Bool),
            Φ k (bits u) w = coinAvg (qR.eval M) (fun R => coinAvg (O.coins lm n Sn)
              (fun ρ => X R ρ k (bits u))) := fun k u => hΦX k _ (by simp [bits])
        simp only [this]
        have inner : ∀ k : Fin (H.keyLen lm n (10 * n)) → Bool,
            coinAvg (10 * n) (fun u => coinAvg (qR.eval M) (fun R => coinAvg (O.coins lm n Sn)
              (fun ρ => X R ρ k (bits u))))
            = coinAvg (qR.eval M) (fun R => coinAvg (O.coins lm n Sn) (fun ρ =>
                coinAvg (10 * n) (fun u => X R ρ k (bits u)))) := by
          intro k
          rw [ca_comm]
          congr 1; funext R
          rw [ca_comm]
        simp only [inner]
        rw [ca_comm]
        congr 1; funext R
        rw [ca_comm]
      rw [e1, e2]
      refine ca_le _ _ _ _ (fun R => ca_le _ _ _ _ (fun ρ => ?_))
      exact le_trans (hHs n (10 * n) (by omega) (by omega) a ha _ (D' R ρ) (hD1 R ρ)) εH
    -- the average over a uniform value
    have unifv : ∀ w : Fin (10 * n) → Bool,
        coinAvg (H.keyLen lm n (10 * n)) (fun k => coinAvg (10 * n) (fun u =>
          Φ k (bits u) (List.ofFn w))) =
        coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn w)) / 2 ^ (10 * n) := by
      intro w
      have : ∀ k, coinAvg (10 * n) (fun u => Φ k (bits u) (List.ofFn w))
          = W k (List.ofFn w) / 2 ^ (10 * n) := by
        intro k
        have e : ∀ u : Fin (10 * n) → Bool, Φ k (bits u) (List.ofFn w)
            = if w = u then W k (List.ofFn w) else 0 := by
          intro u
          have : (bits u = List.ofFn w) ↔ w = u :=
            ⟨fun h => (List.ofFn_injective h).symm, fun h => by rw [h]; rfl⟩
          simp only [hΦ, this]
          split
          · rename_i h
            rw [one_mul, h]; rfl
          · rw [zero_mul]
        simp only [e]
        unfold coinAvg
        rw [Finset.sum_ite_eq]
        simp
      simp only [this]
      unfold coinAvg
      rw [← Finset.sum_div, div_right_comm]
    -- step 3: the two hard-wired circuits are equivalent
    have step3 : |coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z1)) -
        coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z2))| ≤ ε := by
      refine ca_le _ _ _ _ (fun k => ?_)
      refine hiostep _ _ (progA a) (by omega) _ _ (fun x hx => ?_) (hTsz _) (hTsz _)
      rw [hCv]
      dsimp only
      rw [hTev k _ (by simp) x hx, hTev k _ (by simp) x hx]
      by_cases h : x = a
      · rw [if_pos h, if_pos h, hz1, hz2]
      · rw [if_neg h, if_neg h]
    -- together
    have near : ∀ z : Fin (10 * n) → Bool,
        |Q a z - coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z)) / 2 ^ (10 * n)|
          ≤ 2 * ε := by
      intro z
      have h1 : |Q a z - coinAvg (H.keyLen lm n (10 * n))
          (fun k => Φ k ((H.circ lm n (10 * n) k).eval a) (List.ofFn z))| ≤ ε := by
        refine ca_le _ _ _ _ (fun k => ?_)
        simp only [hΦ]
        rw [← mul_sub, abs_mul]
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (step1 k)
        split <;> simp
      have h2 := step2 (List.ofFn z) (by simp)
      rw [unifv] at h2
      have := abs_sub_le (Q a z) (coinAvg (H.keyLen lm n (10 * n))
          (fun k => Φ k ((H.circ lm n (10 * n) k).eval a) (List.ofFn z)))
        (coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z)) / 2 ^ (10 * n))
      linarith
    have h3 : |coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z1)) / 2 ^ (10 * n) -
        coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z2)) / 2 ^ (10 * n)| ≤ ε := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (10 * n))]
      exact le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))) step3
    have n1 := near z1
    have n2 := near z2
    rw [abs_sub_comm] at n2
    have t1 := abs_sub_le (Q a z1)
      (coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z1)) / 2 ^ (10 * n)) (Q a z2)
    have t2 := abs_sub_le
      (coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z1)) / 2 ^ (10 * n))
      (coinAvg (H.keyLen lm n (10 * n)) (fun k => W k (List.ofFn z2)) / 2 ^ (10 * n)) (Q a z2)
    linarith
  -- sum over the puncture points
  set P : (Fin (10 * n) → Bool) → ℝ := fun z => sampA O H A lm Sn n g y (some z) with hP
  set X := (pts n).toFinset with hX
  have hXc : X.card ≤ 2 ^ n := le_trans (List.toFinset_card_le _) (le_of_eq (pts_length n))
  have hmem : ∀ x : List Bool, x ∈ X ↔ x.length = n := fun x => by
    rw [hX, List.mem_toFinset, mem_pts]
  have hPQ : ∀ z, g.eval (List.ofFn z) = y → P z = ∑ a ∈ X, Q a z := by
    intro z hz
    rw [hP]
    dsimp only
    rw [sampA_some _ _ _ _ _ _ _ _ hHout]
    simp only [hQ]
    rw [← ca_sum]
    congr 1; funext k
    unfold invE
    have pull : ∀ (a : List Bool), (if (H.circ lm n (10 * n) k).eval a = List.ofFn z then (1 : ℝ)
        else 0) = (fun v => v) (if (H.circ lm n (10 * n) k).eval a = List.ofFn z then (1 : ℝ)
        else 0) := fun _ => rfl
    have mulc : ∀ (c : ℝ) (j : ℕ) (f : (Fin j → Bool) → ℝ),
        c * coinAvg j f = coinAvg j (fun r => c * f r) := by
      intro c j f
      unfold coinAvg
      rw [← Finset.mul_sum, mul_div_assoc]
    simp only [mulc]
    rw [← ca_sum]
    congr 1; funext ρ
    rw [← ca_sum]
    congr 1; funext r
    generalize A.run [unary n, (obfPad O lm n Sn (comp g (H.circ lm n (10 * n) k)) ρ).code, y]
      (bits (m := A.coins (tupleEnc [unary n, (obfPad O lm n Sn
        (comp g (H.circ lm n (10 * n) k)) ρ).code, y]).length) r) = x
    simp only [decide_eq_true_iff]
    by_cases hx : x.length = n
    · rw [Finset.sum_eq_single x]
      · by_cases h : (H.circ lm n (10 * n) k).eval x = List.ofFn z
        · simp [hx, h, hz]
        · simp [h]
      · intro a _ hax
        simp [Ne.symm hax]
      · intro h
        exact absurd ((hmem x).2 hx) h
    · rw [if_neg (fun h => hx h.1)]
      symm
      refine Finset.sum_eq_zero (fun a _ => ?_)
      simp [hx]
  have hP0 : ∀ z, g.eval (List.ofFn z) ≠ y → P z = 0 := by
    intro z hz
    rw [hP]
    dsimp only
    rw [sampA_some _ _ _ _ _ _ _ _ hHout]
    have : ∀ k : Fin (H.keyLen lm n (10 * n)) → Bool, invE O A lm n Sn y
        (fun x => decide (g.eval ((H.circ lm n (10 * n) k).eval x) = y ∧
          (H.circ lm n (10 * n) k).eval x = List.ofFn z)) (comp g (H.circ lm n (10 * n) k)) = 0 := by
      intro k
      refine invE_false _ _ _ _ _ _ _ _ (fun x => ?_)
      rw [decide_eq_false_iff_not]
      rintro ⟨h1, h2⟩
      exact hz (by rw [← h2]; exact h1)
    simp only [this, ca_const]
  set B : ℝ := (2 : ℝ) ^ (-(lm : ℝ) ^ (δ / 2)) with hB
  have hbig : (2 : ℝ) ^ n * (5 * ε) ≤ B := by
    have h := exponent_gap lm n k₀ (δ / 2) δ (by linarith) le_rfl hk8 hn2 (hklam n)
    have h1 : (2 : ℝ) ^ (n + 3) * ε ≤ B := by
      rw [hε, hB, ← Real.rpow_natCast (2 : ℝ) (n + 3), ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine le_trans ?_ h1
    rw [pow_add]
    have : (0 : ℝ) ≤ 2 ^ n * ε := by positivity
    nlinarith
  have hpair : ∀ z1 z2, g.eval (List.ofFn z1) = y → g.eval (List.ofFn z2) = y →
      |P z1 - P z2| ≤ B := by
    intro z1 z2 h1 h2
    rw [hPQ z1 h1, hPQ z2 h2, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_card_nsmul X _ (5 * ε)
      (fun a ha => main a ((hmem a).1 ha) z1 z2 h1 h2)) (le_trans ?_ hbig))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hXc) (by positivity)
  -- compare with the average over the pre-images
  set F := Finset.univ.filter (fun z : Fin (10 * n) → Bool => g.eval (List.ofFn z) = y) with hF
  have hFne : F.Nonempty := ⟨z0, by simp [hF, hz0]⟩
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 hFne
  have hsumP : ∑ z ∈ F, P z = 1 - sampA O H A lm Sn n g y none := by
    have h1 := sampA_sum O H A lm Sn n g y
    rw [Fintype.sum_option] at h1
    have h2 : ∑ z ∈ F, P z = ∑ z, P z := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hP0 z ?_)
      simpa [hF] using hz
    rw [h2]
    simp only [hP]
    linarith
  set avg := (1 - sampA O H A lm Sn n g y none) / (F.card : ℝ) with havg
  have hclose : ∀ z ∈ F, |P z - avg| ≤ B := by
    intro z hz
    have hz' : g.eval (List.ofFn z) = y := by simpa [hF] using hz
    have e : P z - avg = (∑ w ∈ F, (P z - P w)) / (F.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumP, havg]
      field_simp
    rw [e, abs_div, abs_of_pos hFc, div_le_iff₀ hFc]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_card_nsmul F _ B
      (fun w hw => hpair z w hz' (by simpa [hF] using hw))) ?_)
    rw [nsmul_eq_mul, mul_comm]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold HybridXorLift.tvDist
  rw [Fintype.sum_option]
  have hnone : sampA O H A lm Sn n g y none
      - idealDist g y (sampA O H A lm Sn n g y none) none = 0 := by
    simp [idealDist]
  rw [hnone, abs_zero, zero_add]
  have hterm : ∀ z, |sampA O H A lm Sn n g y (some z)
      - idealDist g y (sampA O H A lm Sn n g y none) (some z)| ≤ B := by
    intro z
    simp only [idealDist]
    by_cases h : g.eval (List.ofFn z) = y
    · rw [if_pos h]
      exact hclose z (by simpa [hF] using h)
    · rw [if_neg h, sub_zero]
      have := hP0 z h
      simp only [hP] at this
      rw [this, abs_zero]
      exact hB0
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ B (fun z _ => hterm z)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  have h0 : (0 : ℝ) ≤ 2 ^ (10 * n) * B := by positivity
  linarith

end Dev.Claim47
end NearOptOWF
end

section
/-!
# Claim 4.7, clauses 2-4 together
-/

namespace NearOptOWF

open LaconicBarrier

namespace Dev.Claim47
open Dev.Hybrid

/-- Clauses 2, 3 and 4 of Claim 4.7, in the form of the published statement. -/
theorem claim47_security (O : MIOScheme) (hO : O.IsSubexpIO) (G H : PPRF) (hG : G.IsSubexpPPRF)
    (hH : H.IsSubexpPPRF) (m : ℕ → ℕ) (hm : IsPolyLen m) (δ : ℝ) (hδ : 0 < δ) (Astar : Inverter)
    (hA : Astar.IsPPT) :
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (S₀ : Polynomial ℕ), ∀ lam S : ℕ → ℕ,
      (∃ r : Polynomial ℕ, ∀ n, lam n ≤ r.eval n ∧ S n ≤ r.eval n) →
      (∀ n, (n + m n) ^ k₀ ≤ lam n) → (∀ n, S₀.eval (lam n + n + m n) ≤ S n) →
      (∀ᶠ n : ℕ in Filter.atTop,
        (2 : ℝ) ^ ((n : ℝ) ^ (3 * δ) - ((min n (m n) : ℕ) : ℝ)) <
            invProb (famHprime O G H lam S m) Astar n →
          (2 : ℝ) ^ ((n : ℝ) ^ (2 * δ) - (m n : ℝ)) ≤
            coinAvg (G.keyLen (lam n) (10 * n) (m n)) (fun k₁ => coinAvg (m n) (fun y =>
              ∑ z : Fin (10 * n) → Bool,
                if (G.circ (lam n) (10 * n) (m n) k₁).eval (List.ofFn z) = bits y then
                  sampA O H Astar (lam n) (S n) n (G.circ (lam n) (10 * n) (m n) k₁) (bits y) (some z)
                else 0))) ∧
      (∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ g g' : MCircuit (10 * n), FunEquiv g g' →
        g.size ≤ p.eval n → g'.size ≤ p.eval n →
        g.size + S₀.eval (lam n + n + m n) ≤ S n → g'.size + S₀.eval (lam n + n + m n) ≤ S n →
        ∀ y : List Bool,
          HybridXorLift.tvDist (sampA O H Astar (lam n) (S n) n g y) (sampA O H Astar (lam n) (S n) n g' y) ≤
            2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c)) ∧
      (∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ g : MCircuit (10 * n),
        g.size ≤ p.eval n → g.size + S₀.eval (lam n + n + m n) ≤ S n →
        ∀ y : List Bool, (∃ z : Fin (10 * n) → Bool, g.eval (List.ofFn z) = y) →
          HybridXorLift.tvDist (sampA O H Astar (lam n) (S n) n g y)
              (idealDist g y (sampA O H Astar (lam n) (S n) n g y none)) ≤
            2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c)) := by
  obtain ⟨k2, hk2, h2⟩ := claim_succ O hO G H hG hH m hm.1 δ hδ Astar
  obtain ⟨c3, hc3, S3, h3⟩ := claim_fe O hO H hH m Astar hA
  obtain ⟨c4, hc4, k4, S4, hk4, h4⟩ := claim_unif O hO H hH m Astar hA
  refine ⟨min c3 c4, lt_min hc3 hc4, max k2 k4, S3 + S4, fun lam S hr hlam hS => ?_⟩
  have hk : max k2 k4 ≠ 0 := by omega
  have hnlam : ∀ n, n ≤ lam n := fun n =>
    le_trans (Nat.le_add_right n (m n)) (le_trans (Nat.le_self_pow hk _) (hlam n))
  have hpow : ∀ k, 1 ≤ k → k ≤ max k2 k4 → ∀ n, (n + m n) ^ k ≤ lam n := by
    intro k hk1 hkm n
    rcases Nat.eq_zero_or_pos (n + m n) with h | h
    · rw [h, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact le_trans (Nat.pow_le_pow_right h hkm) (hlam n)
  have hS' : ∀ n, S3.eval (lam n + n + m n) ≤ S n ∧ S4.eval (lam n + n + m n) ≤ S n := by
    intro n
    have := hS n
    rw [Polynomial.eval_add] at this
    omega
  have weaken : ∀ (c' : ℝ), min c3 c4 ≤ c' → ∀ n, 1 ≤ n →
      (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c')
        ≤ 2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ (min c3 c4)) := by
    intro c' hc n hn
    exact mul_le_mul_of_nonneg_left (eps_le _ (le_trans hn (hnlam n)) _ _ hc) (by positivity)
  refine ⟨h2 lam S hnlam (hpow k2 hk2 (le_max_left _ _)), fun p => ?_, fun p => ?_⟩
  · filter_upwards [h3 lam S hr hnlam (fun n => (hS' n).1) p, Filter.eventually_ge_atTop 1]
      with n h hn g g' hfe hg hg' hgS hg'S y
    rw [Polynomial.eval_add] at hgS hg'S
    exact le_trans (h g g' hfe hg hg' (by omega) (by omega) y) (weaken c3 (min_le_left _ _) n hn)
  · have hn4 : ∀ n, n ^ k4 ≤ lam n := fun n =>
      le_trans (Nat.pow_le_pow_left (Nat.le_add_right n (m n)) _) (hpow k4 hk4 (le_max_right _ _) n)
    filter_upwards [h4 lam S hr hnlam hn4 (fun n => (hS' n).2) p, Filter.eventually_ge_atTop 1]
      with n h hn g hg hgS y hy
    rw [Polynomial.eval_add] at hgS
    exact le_trans (h g hg (by omega) y hy) (weaken c4 (min_le_right _ _) n hn)

end Dev.Claim47
end NearOptOWF
end

section
/-!
# A structured stack language, compiled to the one-tape model `KarpLiptonOM.OracleTM`

The stacks are stored as parallel tracks of one tape, bottom of every stack at the origin cell.
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.TM


/-! ## The language -/

abbrev St (K : Type) := K → List Bool
abbrev Tops (K : Type) := K → Option Bool

def tops {K : Type} (s : St K) : Tops K := fun k => (s k).head?

inductive Code (K : Type) where
  | skip
  | push (k : K) (f : Tops K → Bool)
  | pop (k : K)
  | seq (a b : Code K)
  | ite (p : Tops K → Bool) (a b : Code K)
  | wh (p : Tops K → Bool) (a : Code K)

variable {K : Type} [DecidableEq K]

inductive Exec : Code K → St K → ℕ → St K → Prop
  | skip (s) : Exec .skip s 1 s
  | push (s k f) : Exec (.push k f) s 1 (Function.update s k (f (tops s) :: s k))
  | pop (s k) : Exec (.pop k) s 1 (Function.update s k (s k).tail)
  | seq {a b s mid out t u} (h1 : Exec a s t mid) (h2 : Exec b mid u out) :
      Exec (.seq a b) s (t + u) out
  | ite_true {p a b s t out} (hp : p (tops s) = true) (h : Exec a s t out) :
      Exec (.ite p a b) s (t + 1) out
  | ite_false {p a b s t out} (hp : p (tops s) = false) (h : Exec b s t out) :
      Exec (.ite p a b) s (t + 1) out
  | wh_false {p a s} (hp : p (tops s) = false) : Exec (.wh p a) s 1 s
  | wh_true {p a s mid out t u} (hp : p (tops s) = true) (h1 : Exec a s t mid)
      (h2 : Exec (.wh p a) mid u out) : Exec (.wh p a) s (t + u + 1) out

/-! ## The flat control -/

inductive Act (K : Type) (S : Type) where
  | goto (q : S)
  | push (k : K) (b : Bool) (q : S)
  | pop (k : K) (q : S)

def Act.map {S T : Type} (f : S → T) : Act K S → Act K T
  | .goto q => .goto (f q)
  | .push k b q => .push k b (f q)
  | .pop k q => .pop k (f q)

def Code.State : Code K → Type
  | .skip => Unit
  | .push _ _ => Unit
  | .pop _ => Unit
  | .seq a b => a.State ⊕ b.State
  | .ite _ a b => Unit ⊕ (a.State ⊕ b.State)
  | .wh _ a => Unit ⊕ a.State

def Code.fin : (c : Code K) → Fintype c.State
  | .skip => inferInstanceAs (Fintype Unit)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ => inferInstanceAs (Fintype Unit)
  | .seq a b =>
      letI := a.fin
      letI := b.fin
      inferInstanceAs (Fintype (a.State ⊕ b.State))
  | .ite _ a b =>
      letI := a.fin
      letI := b.fin
      inferInstanceAs (Fintype (Unit ⊕ (a.State ⊕ b.State)))
  | .wh _ a =>
      letI := a.fin
      inferInstanceAs (Fintype (Unit ⊕ a.State))

def Code.entry : (c : Code K) → c.State
  | .skip => ()
  | .push _ _ => ()
  | .pop _ => ()
  | .seq a _ => Sum.inl a.entry
  | .ite _ _ _ => Sum.inl ()
  | .wh _ _ => Sum.inl ()

def Code.tr : (c : Code K) → c.State → Tops K → Act K (Option c.State)
  | .skip, _, _ => .goto none
  | .push k f, _, v => .push k (f v) none
  | .pop k, _, _ => .pop k none
  | .seq a b, Sum.inl q, v =>
      (a.tr q v).map (fun o => o.elim (some (Sum.inr b.entry)) (fun q' => some (Sum.inl q')))
  | .seq _ b, Sum.inr q, v => (b.tr q v).map (fun o => o.map Sum.inr)
  | .ite p a b, Sum.inl _, v =>
      .goto (some (if p v then Sum.inr (Sum.inl a.entry) else Sum.inr (Sum.inr b.entry)))
  | .ite _ a _, Sum.inr (Sum.inl q), v =>
      (a.tr q v).map (fun o => o.map (fun q' => Sum.inr (Sum.inl q')))
  | .ite _ _ b, Sum.inr (Sum.inr q), v =>
      (b.tr q v).map (fun o => o.map (fun q' => Sum.inr (Sum.inr q')))
  | .wh p a, Sum.inl _, v => if p v then .goto (some (Sum.inr a.entry)) else .goto none
  | .wh _ a, Sum.inr q, v =>
      (a.tr q v).map (fun o => o.elim (some (Sum.inl ())) (fun q' => some (Sum.inr q')))

def apply {S : Type} (s : St K) : Act K (Option S) → Option S × St K
  | .goto q => (q, s)
  | .push k b q => (q, Function.update s k (b :: s k))
  | .pop k q => (q, Function.update s k (s k).tail)

def fstep {S : Type} (tr : S → Tops K → Act K (Option S)) (c : Option S × St K) :
    Option S × St K :=
  match c.1 with
  | none => c
  | some q => apply c.2 (tr q (tops c.2))

/-- The flat control runs a structured execution. -/
lemma flat_run {c : Code K} {s : St K} {t : ℕ} {out : St K} (h : Exec c s t out) :
    ∀ (S : Type) (tr : S → Tops K → Act K (Option S)) (f : c.State → S) (r : Option S),
      (∀ q v, tr (f q) v = (c.tr q v).map (fun o => o.elim r (fun q' => some (f q')))) →
      (fstep tr)^[t] (some (f c.entry), s) = (r, out) := by
  induction h with
  | skip s =>
    intro S tr f r hf
    simp only [Function.iterate_one, fstep]
    rw [hf]
    rfl
  | push s k g =>
    intro S tr f r hf
    simp only [Function.iterate_one, fstep]
    rw [hf]
    rfl
  | pop s k =>
    intro S tr f r hf
    simp only [Function.iterate_one, fstep]
    rw [hf]
    rfl
  | @seq a b s mid out t u h1 h2 ih1 ih2 =>
    intro S tr f r hf
    rw [Nat.add_comm, Function.iterate_add_apply]
    have e1 := ih1 S tr (fun q => f (Sum.inl q)) (some (f (Sum.inr b.entry))) (fun q v => by
      rw [hf (Sum.inl q) v]
      show ((a.tr q v).map _).map _ = _
      cases a.tr q v with
      | goto q' => cases q' <;> rfl
      | push k b q' => cases q' <;> rfl
      | pop k q' => cases q' <;> rfl)
    have e2 := ih2 S tr (fun q => f (Sum.inr q)) r (fun q v => by
      rw [hf (Sum.inr q) v]
      show ((b.tr q v).map _).map _ = _
      cases b.tr q v with
      | goto q' => cases q' <;> rfl
      | push k b q' => cases q' <;> rfl
      | pop k q' => cases q' <;> rfl)
    change (fstep tr)^[u] ((fstep tr)^[t] (some (f (Sum.inl a.entry)), s)) = (r, out)
    rw [e1, e2]
  | @ite_true p a b s t out hp h ih =>
    intro S tr f r hf
    rw [Function.iterate_succ_apply]
    have e0 : fstep tr (some (f (Code.ite p a b).entry), s)
        = (some (f (Sum.inr (Sum.inl a.entry))), s) := by
      simp only [fstep]
      rw [hf]
      show apply s ((Act.goto _).map _) = _
      simp only [hp, if_true]
      rfl
    rw [e0]
    exact ih S tr (fun q => f (Sum.inr (Sum.inl q))) r (fun q v => by
      rw [hf (Sum.inr (Sum.inl q)) v]
      show ((a.tr q v).map _).map _ = _
      cases a.tr q v with
      | goto q' => cases q' <;> rfl
      | push k b q' => cases q' <;> rfl
      | pop k q' => cases q' <;> rfl)
  | @ite_false p a b s t out hp h ih =>
    intro S tr f r hf
    rw [Function.iterate_succ_apply]
    have e0 : fstep tr (some (f (Code.ite p a b).entry), s)
        = (some (f (Sum.inr (Sum.inr b.entry))), s) := by
      simp only [fstep]
      rw [hf]
      show apply s ((Act.goto _).map _) = _
      simp only [hp, Bool.false_eq_true, if_false]
      rfl
    rw [e0]
    exact ih S tr (fun q => f (Sum.inr (Sum.inr q))) r (fun q v => by
      rw [hf (Sum.inr (Sum.inr q)) v]
      show ((b.tr q v).map _).map _ = _
      cases b.tr q v with
      | goto q' => cases q' <;> rfl
      | push k b q' => cases q' <;> rfl
      | pop k q' => cases q' <;> rfl)
  | @wh_false p a s hp =>
    intro S tr f r hf
    simp only [Function.iterate_one, fstep]
    rw [hf]
    show apply s ((if p (tops s) then _ else _ : Act K _).map _) = _
    simp only [hp, Bool.false_eq_true, if_false]
    rfl
  | @wh_true p a s mid out t u hp h1 h2 ih1 ih2 =>
    intro S tr f r hf
    rw [Function.iterate_succ_apply, Nat.add_comm, Function.iterate_add_apply]
    have e0 : fstep tr (some (f (Code.wh p a).entry), s) = (some (f (Sum.inr a.entry)), s) := by
      simp only [fstep]
      rw [hf]
      show apply s ((if p (tops s) then _ else _ : Act K _).map _) = _
      simp only [hp, if_true]
      rfl
    rw [e0]
    have e1 := ih1 S tr (fun q => f (Sum.inr q)) (some (f (Sum.inl ()))) (fun q v => by
      rw [hf (Sum.inr q) v]
      show ((a.tr q v).map _).map _ = _
      cases a.tr q v with
      | goto q' => cases q' <;> rfl
      | push k b q' => cases q' <;> rfl
      | pop k q' => cases q' <;> rfl)
    rw [e1]
    exact ih2 S tr f r hf

/-! ## The machine -/

variable [Fintype K]

abbrev Sym (K : Type) := Option Bool ⊕ (Bool × Tops K)

inductive Q (K S : Type) where
  | init0
  | init1
  | ret (q : Option S)
  | rd (q : S) (v : Tops K)
  | back (q : S) (v : Tops K)
  | bnc (a : Act K (Option S))
  | act (a : Act K (Option S))
  | era (k : K) (q : Option S)
  | out1
  | out2
  | out3
  | acc
  | rej
  | qq
  | qy
  | qn

def colOf (x : Option (Sym K)) : Tops K :=
  match x with
  | some (.inr (_, c)) => c
  | _ => fun _ => none

def orgOf (x : Option (Sym K)) : Bool :=
  match x with
  | some (.inr (b, _)) => b
  | _ => false

def cell (o : Bool) (c : Tops K) : Option (Sym K) := some (.inr (o, c))

def inCol (kd kb : K) (x : Option Bool) : Tops K := fun k =>
  if k = kd then some x.isSome else if k = kb then some (x.getD false) else none

open Classical in
noncomputable def nonEmpty (x : Option (Sym K)) : Bool :=
  orgOf x || decide (∃ k, colOf x k ≠ none)

def merge (v c : Tops K) : Tops K := fun k => (c k).or (v k)

section Machine
variable {S : Type} (tr : S → Tops K → Act K (Option S)) (e : S) (kd kb ko : K)

open CookPvsNP (Move)

/-- the work-tape part of the transition: new state, written symbol, direction -/
noncomputable def δw (q : Q K S) (x : Option (Sym K)) : Q K S × Option (Sym K) × Move :=
  let rdStep : S → Tops K → Q K S × Option (Sym K) × Move := fun q v =>
    if nonEmpty x then (.rd q (merge v (colOf x)), x, .right) else (.back q v, x, .left)
  let out1Step : Q K S × Option (Sym K) × Move :=
    if (colOf x ko).isSome then (.out1, x, .right)
    else if orgOf x then (.acc, some (.inl none), .right) else (.out2, some (.inl none), .left)
  match q with
  | .init0 =>
      match x with
      | some (.inl a) => (.init1, cell true (inCol kd kb a), .right)
      | _ => (.ret (some e), cell true (fun _ => none), .right)
  | .init1 =>
      match x with
      | some (.inl a) => (.init1, cell false (inCol kd kb a), .right)
      | _ => (.ret (some e), x, .left)
  | .ret o =>
      if orgOf x then
        match o with
        | some q => rdStep q (fun _ => none)
        | none => out1Step
      else (.ret o, x, .left)
  | .rd q v => rdStep q v
  | .back q v => if orgOf x then (.bnc (tr q v), x, .right) else (.back q v, x, .left)
  | .bnc a => (.act a, x, .left)
  | .act (.goto q) => (.ret q, x, .right)
  | .act (.push k b q) =>
      if (colOf x k).isSome then (.act (.push k b q), x, .right)
      else (.ret q, cell (orgOf x) (Function.update (colOf x) k (some b)), .right)
  | .act (.pop k q) =>
      if (colOf x k).isSome then (.act (.pop k q), x, .right)
      else if orgOf x then (.ret q, x, .right) else (.era k q, x, .left)
  | .era k q => (.ret q, cell (orgOf x) (Function.update (colOf x) k none), .right)
  | .out1 => out1Step
  | .out2 =>
      match colOf x ko with
      | some b => if orgOf x then (.out3, some (.inl (some b)), .right)
          else (.out2, some (.inl (some b)), .left)
      | none => (.rej, x, .right)
  | .out3 => (.acc, x, .left)
  | q => (q, x, .right)

end Machine

section Finite
variable {S : Type}

instance [Fintype S] : Finite (Act K (Option S)) := by
  refine Finite.of_surjective (α := Option S ⊕ (K × Bool × Option S) ⊕ (K × Option S))
    (fun x => match x with
      | .inl q => .goto q
      | .inr (.inl (k, b, q)) => .push k b q
      | .inr (.inr (k, q)) => .pop k q) ?_
  intro a
  cases a with
  | goto q => exact ⟨.inl q, rfl⟩
  | push k b q => exact ⟨.inr (.inl (k, b, q)), rfl⟩
  | pop k q => exact ⟨.inr (.inr (k, q)), rfl⟩

instance [Fintype S] : Finite (Q K S) := by
  have : Finite (Act K (Option S)) := inferInstance
  -- every state is determined by a tag and the data it carries
  let enc : Q K S → Fin 17 × (Option S × Option (S × Tops K) × Option (Act K (Option S))
      × Option (K × Option S)) := fun q => match q with
    | .init0 => (0, none, none, none, none)
    | .init1 => (1, none, none, none, none)
    | .ret o => (2, o, none, none, none)
    | .rd q v => (3, none, some (q, v), none, none)
    | .back q v => (4, none, some (q, v), none, none)
    | .bnc a => (5, none, none, some a, none)
    | .act a => (6, none, none, some a, none)
    | .era k q => (7, none, none, none, some (k, q))
    | .out1 => (8, none, none, none, none)
    | .out2 => (9, none, none, none, none)
    | .out3 => (10, none, none, none, none)
    | .acc => (11, none, none, none, none)
    | .rej => (12, none, none, none, none)
    | .qq => (13, none, none, none, none)
    | .qy => (14, none, none, none, none)
    | .qn => (15, none, none, none, none)
  refine Finite.of_injective enc (fun a b h => ?_)
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq, Fin.reduceEq, false_and, true_and,
    and_true, Option.some.injEq, reduceCtorEq, and_false] at h
  all_goals first
    | rfl
    | (subst h; rfl)
    | (obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl)

end Finite

noncomputable def machine {S : Type} [Fintype S] (tr : S → Tops K → Act K (Option S)) (e : S)
    (kd kb ko : K) : OracleTM :=
  haveI : Fintype (Q K S) := Fintype.ofFinite _
  haveI : DecidableEq (Q K S) := Classical.decEq _
  { Γ := Sym K
    finΓ := inferInstance
    decΓ := Classical.decEq _
    ι := ⟨Sum.inl, Sum.inl_injective⟩
    Q := Q K S
    q₀ := .init0
    qaccept := .acc
    qreject := .rej
    qquery := .qq
    qyes := .qy
    qno := .qn
    accept_ne_reject := nofun
    δ := fun q x _ => ((δw tr e kd kb ko q x).1,
      ((δw tr e kd kb ko q x).2.1, (δw tr e kd kb ko q x).2.2), (none, .right)) }

/-! ## Tapes -/

section Tape
variable {Γ : Type}

def Rep (t : Tape Γ) (p : ℕ) (f : ℕ → Option Γ) : Prop :=
  t.left = ((List.range p).map f).reverse ∧ t.head = f p ∧ ∀ i, t.right.getD i none = f (p + 1 + i)

lemma rep_right {t : Tape Γ} {p : ℕ} {f : ℕ → Option Γ} (h : Rep t p f) (w : Option Γ) :
    Rep (t.move w .right) (p + 1) (Function.update f p w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun i => ?_⟩
  · show w :: t.left = _
    rw [List.range_succ, List.map_append, List.reverse_append, h1]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      Function.update_self, List.singleton_append, List.cons.injEq, true_and]
    congr 1
    refine List.map_congr_left (fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [Function.update_of_ne (by omega)]
  · show t.right.headD none = _
    rw [Function.update_of_ne (by omega)]
    have := h3 0
    cases hr : t.right with
    | nil => rw [hr] at this; simpa using this
    | cons a l => rw [hr] at this; simpa using this
  · show t.right.tail.getD i none = _
    rw [Function.update_of_ne (by omega)]
    have := h3 (i + 1)
    rw [show p + 1 + (i + 1) = p + 1 + 1 + i by omega] at this
    rw [← this]
    cases t.right <;> simp

lemma rep_left {t : Tape Γ} {p : ℕ} {f : ℕ → Option Γ} (h : Rep t (p + 1) f) (w : Option Γ) :
    Rep (t.move w .left) p (Function.update f (p + 1) w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : t.left = f p :: ((List.range p).map f).reverse := by
    rw [h1, List.range_succ]
    simp
  have e : t.move w .left = ⟨((List.range p).map f).reverse, f p, w :: t.right⟩ := by
    unfold Tape.move
    rw [hl]
  rw [e]
  refine ⟨?_, ?_, fun i => ?_⟩
  · show ((List.range p).map f).reverse = _
    congr 1
    refine List.map_congr_left (fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [Function.update_of_ne (by omega)]
  · show f p = _
    rw [Function.update_of_ne (by omega)]
  · show (w :: t.right).getD i none = _
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, h3 i, Function.update_of_ne (by omega)]
      congr 1
      omega

end Tape

/-! ## Running the machine -/

section Run
variable {S : Type} [Fintype S] (tr : S → Tops K → Act K (Option S)) (e : S) (kd kb ko : K)

local notation "M" => machine tr e kd kb ko
local notation "δ'" => δw tr e kd kb ko

abbrev Tp (K : Type) := ℕ → Option (Sym K)

/-- Within `n` steps, from state `q` at position `p` on tape `f` to `q'`, `p'`, `f'`. -/
def Runs (n : ℕ) (q : Q K S) (p : ℕ) (f : Tp K) (q' : Q K S) (p' : ℕ) (f' : Tp K) : Prop :=
  ∀ c : (M).Cfg, c.state = q → Rep c.work p f →
    ∃ n' ≤ n, (((M).step ∅)^[n'] c).state = q' ∧ Rep (((M).step ∅)^[n'] c).work p' f'

variable {tr e kd kb ko}

lemma Runs.refl (q : Q K S) (p : ℕ) (f : Tp K) : Runs tr e kd kb ko 0 q p f q p f :=
  fun _ h1 h2 => ⟨0, le_rfl, h1, h2⟩

lemma Runs.trans {n m q p f q' p' f' q'' p'' f''}
    (h1 : Runs tr e kd kb ko n q p f q' p' f') (h2 : Runs tr e kd kb ko m q' p' f' q'' p'' f'') :
    Runs tr e kd kb ko (n + m) q p f q'' p'' f'' := by
  intro c hc hr
  obtain ⟨n1, l1, a1, b1⟩ := h1 c hc hr
  obtain ⟨n2, l2, a2, b2⟩ := h2 _ a1 b1
  refine ⟨n2 + n1, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  exact ⟨a2, b2⟩

lemma Runs.mono {n m q p f q' p' f'} (h : Runs tr e kd kb ko n q p f q' p' f') (hnm : n ≤ m) :
    Runs tr e kd kb ko m q p f q' p' f' := by
  intro c hc hr
  obtain ⟨n1, l1, a1, b1⟩ := h c hc hr
  exact ⟨n1, l1.trans hnm, a1, b1⟩

def Live (q : Q K S) : Prop := q ≠ .acc ∧ q ≠ .rej ∧ q ≠ .qq

lemma step_eq (c : (M).Cfg) (q : Q K S) (hc : c.state = q) (hl : Live q) :
    ((M).step ∅ c).state = (δ' q c.work.head).1 ∧
    ((M).step ∅ c).work = c.work.move (δ' q c.work.head).2.1 (δ' q c.work.head).2.2 := by
  have h1 : ¬ (c.state = (M).qaccept ∨ c.state = (M).qreject) := by
    rw [hc]
    exact fun h => h.elim hl.1 hl.2.1
  have h2 : c.state ≠ (M).qquery := by rw [hc]; exact hl.2.2
  have : (M).step ∅ c =
      { state := ((M).δ c.state c.work.head c.query.head).1
        work := c.work.move ((M).δ c.state c.work.head c.query.head).2.1.1
          ((M).δ c.state c.work.head c.query.head).2.1.2
        query := c.query.move ((M).δ c.state c.work.head c.query.head).2.2.1
          ((M).δ c.state c.work.head c.query.head).2.2.2 } := by
    unfold OracleTM.step
    rw [if_neg h1, if_neg h2]
  rw [this]
  subst hc
  exact ⟨rfl, rfl⟩

lemma run_right {q : Q K S} {p : ℕ} {f : Tp K} {q' : Q K S} {w : Option (Sym K)} (hl : Live q)
    (h : δ' q (f p) = (q', w, .right)) :
    Runs tr e kd kb ko 1 q p f q' (p + 1) (Function.update f p w) := by
  intro c hc hr
  refine ⟨1, le_rfl, ?_⟩
  obtain ⟨a, b⟩ := step_eq (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) c q hc hl
  rw [hr.2.1, h] at a b
  rw [Function.iterate_one]
  exact ⟨a, by rw [b]; exact rep_right hr w⟩

lemma run_left {q : Q K S} {p : ℕ} {f : Tp K} {q' : Q K S} {w : Option (Sym K)} (hl : Live q)
    (h : δ' q (f (p + 1)) = (q', w, .left)) :
    Runs tr e kd kb ko 1 q (p + 1) f q' p (Function.update f (p + 1) w) := by
  intro c hc hr
  refine ⟨1, le_rfl, ?_⟩
  obtain ⟨a, b⟩ := step_eq (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) c q hc hl
  rw [hr.2.1, h] at a b
  rw [Function.iterate_one]
  exact ⟨a, by rw [b]; exact rep_left hr w⟩

/-- right move that leaves the cell unchanged -/
lemma run_right' {q : Q K S} {p : ℕ} {f : Tp K} {q' : Q K S} (hl : Live q)
    (h : δ' q (f p) = (q', f p, .right)) : Runs tr e kd kb ko 1 q p f q' (p + 1) f := by
  have := run_right hl h
  rwa [Function.update_eq_self] at this

lemma run_left' {q : Q K S} {p : ℕ} {f : Tp K} {q' : Q K S} (hl : Live q)
    (h : δ' q (f (p + 1)) = (q', f (p + 1), .left)) : Runs tr e kd kb ko 1 q (p + 1) f q' p f := by
  have := run_left hl h
  rwa [Function.update_eq_self] at this

/-! ### Tapes representing stacks -/

def col (s : St K) (i : ℕ) : Tops K := fun k => (s k).reverse[i]?

def Enc (s : St K) (f : Tp K) : Prop :=
  f 0 = cell true (col s 0) ∧
    ∀ i, 0 < i → (f i = none ∧ col s i = fun _ => none) ∨ f i = cell false (col s i)

lemma enc_col {s : St K} {f : Tp K} (h : Enc s f) (i : ℕ) : colOf (f i) = col s i := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; rw [h.1]; rfl
  · rcases h.2 i hi with ⟨h1, h2⟩ | h1
    · rw [h1, h2]; rfl
    · rw [h1]; rfl

lemma enc_org {s : St K} {f : Tp K} (h : Enc s f) (i : ℕ) : orgOf (f i) = decide (i = 0) := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; rw [h.1]; rfl
  · rw [decide_eq_false (by omega)]
    rcases h.2 i hi with ⟨h1, _⟩ | h1
    · rw [h1]; rfl
    · rw [h1]; rfl

lemma col_isSome (s : St K) (i : ℕ) (k : K) : (col s i k).isSome = decide (i < (s k).length) := by
  unfold col
  by_cases h : i < (s k).length
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp [h]

/-! ### Sweeps -/

/-- go left, in a state that keeps going left away from the origin -/
lemma go_left {s : St K} {f : Tp K} (h : Enc s f) {q : Q K S} (hl : Live q)
    (hd : ∀ x : Option (Sym K), orgOf x = false → δ' q x = (q, x, .left)) :
    ∀ p, Runs tr e kd kb ko p q p f q 0 f := by
  intro p
  induction p with
  | zero => exact Runs.refl _ _ _
  | succ p ih =>
    have := run_left' (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) (p := p) (f := f) hl
      (hd _ (by rw [enc_org h]; simp))
    exact (this.trans ih).mono (by omega)

/-- go right while a condition on the cell holds -/
lemma go_right {f : Tp K} {q : Q K S} (hl : Live q) (n : ℕ)
    (hd : ∀ p < n, δ' q (f p) = (q, f p, .right)) :
    Runs tr e kd kb ko n q 0 f q n f := by
  have : ∀ m ≤ n, Runs tr e kd kb ko m q 0 f q m f := by
    intro m
    induction m with
    | zero => intro _; exact Runs.refl _ _ _
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (run_right' hl (hd m (by omega)))
  exact this n le_rfl

/-- height of the highest stack -/
def height (s : St K) : ℕ := Finset.univ.sup (fun k => (s k).length)

lemma len_le_height (s : St K) (k : K) : (s k).length ≤ height s :=
  Finset.le_sup (f := fun k => (s k).length) (Finset.mem_univ k)

lemma exists_height (s : St K) (i : ℕ) (h : i < height s) : ∃ k, i < (s k).length := by
  unfold height at h
  rw [Finset.lt_sup_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

lemma nonEmpty_enc {s : St K} {f : Tp K} (h : Enc s f) (i : ℕ) :
    nonEmpty (f i) = true ↔ i = 0 ∨ i < height s := by
  unfold nonEmpty
  rw [Bool.or_eq_true, enc_org h, decide_eq_true_iff, decide_eq_true_iff]
  refine or_congr Iff.rfl ?_
  rw [enc_col h]
  constructor
  · rintro ⟨k, hk⟩
    have : (col s i k).isSome = true := Option.isSome_iff_ne_none.2 hk
    rw [col_isSome, decide_eq_true_iff] at this
    exact lt_of_lt_of_le this (len_le_height s k)
  · intro hi
    obtain ⟨k, hk⟩ := exists_height s i hi
    refine ⟨k, Option.isSome_iff_ne_none.1 ?_⟩
    rw [col_isSome]
    simpa using hk

/-- what the read sweep has collected after the first `m` cells -/
def seen (s : St K) (m : ℕ) : Tops K := fun k =>
  if m = 0 then none else (s k).reverse[min m (s k).length - 1]?

lemma seen_succ (s : St K) (m : ℕ) : merge (seen s m) (col s m) = seen s (m + 1) := by
  funext k
  unfold merge seen col
  rw [if_neg (Nat.succ_ne_zero m)]
  by_cases h : m < (s k).length
  · rw [show min (m + 1) (s k).length - 1 = m by omega,
      List.getElem?_eq_getElem (by simpa using h)]
    rfl
  · rw [List.getElem?_eq_none (l := (s k).reverse) (i := m) (by simpa using not_lt.1 h)]
    by_cases hm : m = 0
    · rw [if_pos hm]
      have : (s k).length = 0 := by omega
      have hs : s k = [] := List.length_eq_zero_iff.1 this
      simp [hs]
    · rw [if_neg hm, show min (m + 1) (s k).length - 1 = min m (s k).length - 1 by omega]
      rfl

lemma seen_all (s : St K) (m : ℕ) (hm : 0 < m) (h : ∀ k, (s k).length ≤ m) : seen s m = tops s := by
  funext k
  unfold seen tops
  rw [if_neg (by omega), Nat.min_eq_right (h k)]
  cases hs : s k with
  | nil => simp
  | cons a l => simp

/-- From the origin, read all tops and come back; then bounce into the action. -/
lemma read_sweep {s : St K} {f : Tp K} (h : Enc s f) (q : S) :
    Runs tr e kd kb ko (2 * height s + 5) (.ret (some q)) 0 f (.act (tr q (tops s))) 0 f := by
  set H := max 1 (height s) with hH
  have hbig : ∀ k, (s k).length ≤ H := fun k => le_trans (len_le_height s k) (le_max_right _ _)
  have hne : ∀ i < H, nonEmpty (f i) = true := by
    intro i hi
    rw [nonEmpty_enc h]
    omega
  have hemp : nonEmpty (f H) = false := by
    rw [← Bool.not_eq_true, nonEmpty_enc h]
    omega
  have lrd : ∀ (q' : S) (v : Tops K), Live (Q.rd q' v : Q K S) := fun _ _ =>
    ⟨nofun, nofun, nofun⟩
  -- first cell
  have first : Runs tr e kd kb ko 1 (.ret (some q)) 0 f (.rd q (seen s 1)) 1 f := by
    refine run_right' ⟨nofun, nofun, nofun⟩ ?_
    have ho : orgOf (f 0) = true := by rw [enc_org h]; rfl
    have hn := hne 0 (by omega)
    simp only [δw, ho, if_true, hn]
    rw [enc_col h]
    have : merge (fun _ => none) (col s 0) = seen s 1 := by
      have := seen_succ s 0
      rwa [show seen s 0 = fun _ => none from funext fun k => by simp [seen]] at this
    rw [this]
  -- the other cells
  have mid : ∀ m, 1 ≤ m → m ≤ H →
      Runs tr e kd kb ko m (.ret (some q)) 0 f (.rd q (seen s m)) m f := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact first
    | succ m hm ih =>
      intro hmH
      have step : Runs tr e kd kb ko 1 (.rd q (seen s m)) m f (.rd q (seen s (m + 1))) (m + 1) f := by
        refine run_right' (lrd _ _) ?_
        simp only [δw, hne m (by omega), if_true]
        rw [enc_col h, seen_succ]
      exact (ih (by omega)).trans step
  have all := mid H (le_max_left _ _) le_rfl
  rw [seen_all s H (by omega) hbig] at all
  -- turn back
  have hH1 : H = (H - 1) + 1 := by omega
  have turn : Runs tr e kd kb ko 1 (.rd q (tops s)) H f (.back q (tops s)) (H - 1) f := by
    rw [hH1]
    refine run_left' (lrd _ _) ?_
    rw [← hH1]
    simp only [δw, hemp, Bool.false_eq_true, if_false]
  have lback : Live (Q.back q (tops s) : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  have back := go_left (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) h lback
    (fun x hx => by simp only [δw, hx, Bool.false_eq_true, if_false]) (H - 1)
  have bnc : Runs tr e kd kb ko 1 (.back q (tops s)) 0 f (.bnc (tr q (tops s))) 1 f := by
    refine run_right' lback ?_
    have ho : orgOf (f 0) = true := by rw [enc_org h]; rfl
    simp only [δw, ho, if_true]
  have bnc2 : Runs tr e kd kb ko 1 (.bnc (tr q (tops s))) 1 f (.act (tr q (tops s))) 0 f :=
    run_left' ⟨nofun, nofun, nofun⟩ (by simp only [δw])
  refine ((((all.trans turn).trans back).trans bnc).trans bnc2).mono ?_
  omega

/-- Perform one action from the origin and return to a state that is back at the origin. -/
lemma act_sweep {s : St K} {f : Tp K} (h : Enc s f) (a : Act K (Option S)) :
    ∃ (f' : Tp K) (p : ℕ), Enc (apply s a).2 f' ∧ p ≤ height s + 1 ∧
      Runs tr e kd kb ko (height s + 3) (.act a) 0 f (.ret (apply s a).1) p f' := by
  have lact : ∀ a : Act K (Option S), Live (Q.act a : Q K S) := fun _ =>
    ⟨nofun, nofun, nofun⟩
  cases a with
  | goto q =>
    refine ⟨f, 1, h, by omega, ?_⟩
    exact (run_right' (lact _) (by simp only [δw]; rfl)).mono (by omega)
  | push k b q =>
    set n := (s k).length with hn
    set s' := Function.update s k (b :: s k) with hs'
    set w : Option (Sym K) := cell (decide (n = 0)) (col s' n) with hw
    have hcol : ∀ i, col s' i = if i = n then Function.update (col s i) k (some b) else col s i := by
      intro i
      funext j
      by_cases hj : j = k
      · subst hj
        have e1 : col s' i j = ((s j).reverse ++ [b])[i]? := by
          simp only [col, hs', Function.update_self, List.reverse_cons]
        rw [e1]
        split
        · rename_i hi
          rw [Function.update_self, List.getElem?_append_right (by simp [hi, hn]), hi]
          simp [hn]
        · rename_i hi
          unfold col
          by_cases h' : i < n
          · rw [List.getElem?_append_left (by simpa [hn] using h')]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · have e1 : col s' i j = col s i j := by
          simp only [col, hs', Function.update_of_ne hj]
        rw [e1]
        split
        · rw [Function.update_of_ne hj]
        · rfl
    have scan := go_right (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) (f := f)
      (lact (.push k b q)) n (fun p hp => by
        have : (colOf (f p) k).isSome = true := by
          rw [enc_col h, col_isSome]; simpa [hn] using hp
        simp only [δw, this, if_true])
    have write : Runs tr e kd kb ko 1 (.act (.push k b q)) n f (.ret q) (n + 1)
        (Function.update f n w) := by
      refine run_right (lact _) ?_
      have : (colOf (f n) k).isSome = false := by
        rw [enc_col h, col_isSome]; simp [hn]
      simp only [δw, this, Bool.false_eq_true, if_false]
      rw [enc_org h, enc_col h, hw, hcol, if_pos rfl]
    refine ⟨_, n + 1, ?_, by have := len_le_height s k; omega, (scan.trans write).mono (by
      have := len_le_height s k; omega)⟩
    show Enc s' _
    constructor
    · by_cases h0 : n = 0
      · rw [← h0, Function.update_self, hw, decide_eq_true h0]
      · rw [Function.update_of_ne (Ne.symm h0), h.1, hcol, if_neg (Ne.symm h0)]
    · intro i hi
      by_cases hin : i = n
      · right
        rw [hin, Function.update_self, hw, decide_eq_false (by omega)]
      · rw [Function.update_of_ne hin, hcol, if_neg hin]
        exact h.2 i hi
  | pop k q =>
    set n := (s k).length with hn
    set s' := Function.update s k (s k).tail with hs'
    have scan := go_right (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) (f := f)
      (lact (.pop k q)) n (fun p hp => by
        have : (colOf (f p) k).isSome = true := by
          rw [enc_col h, col_isSome]; simpa [hn] using hp
        simp only [δw, this, if_true])
    have hnone : (colOf (f n) k).isSome = false := by
      rw [enc_col h, col_isSome]; simp [hn]
    have hH := len_le_height s k
    by_cases h0 : n = 0
    · have hs : s k = [] := List.length_eq_zero_iff.1 (hn ▸ h0)
      have es : s' = s := by
        rw [hs', hs]
        simp only [List.tail_nil]
        rw [← hs, Function.update_eq_self]
      have last : Runs tr e kd kb ko 1 (.act (.pop k q)) 0 f (.ret q) 1 f := by
        refine run_right' (lact _) ?_
        have ho : orgOf (f 0) = true := by rw [enc_org h]; rfl
        have hn' : (colOf (f 0) k).isSome = false := by rw [← h0]; exact hnone
        simp only [δw, hn', Bool.false_eq_true, if_false, ho, if_true]
      refine ⟨f, 1, ?_, by omega, last.mono (by omega)⟩
      show Enc s' f
      rw [es]
      exact h
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hcol : ∀ i, col s' i = if i = m then Function.update (col s i) k none else col s i := by
        intro i
        funext j
        by_cases hj : j = k
        · subst hj
          have e1 : col s' i j = (s j).tail.reverse[i]? := by
            simp only [col, hs', Function.update_self]
          have hlen : (s j).tail.length = m := by rw [List.length_tail]; omega
          obtain ⟨a, l, hal⟩ : ∃ a l, s j = a :: l := by
            cases hs : s j with
            | nil => rw [hs] at hn; simp at hn; omega
            | cons a l => exact ⟨a, l, rfl⟩
          have hl : l.length = m := by rw [hal] at hlen; simpa using hlen
          rw [e1, hal, List.tail_cons]
          split
          · rename_i hi
            rw [Function.update_self, List.getElem?_eq_none (by simp; omega)]
          · rename_i hi
            unfold col
            rw [hal, List.reverse_cons]
            by_cases h' : i < m
            · rw [List.getElem?_append_left (by simp; omega)]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        · have e1 : col s' i j = col s i j := by
            simp only [col, hs', Function.update_of_ne hj]
          rw [e1]
          split
          · rw [Function.update_of_ne hj]
          · rfl
      set w : Option (Sym K) := cell (decide (m = 0)) (col s' m) with hw
      have turn : Runs tr e kd kb ko 1 (.act (.pop k q)) n f (.era k q) m f := by
        rw [hm]
        refine run_left' (lact _) ?_
        rw [← hm]
        have ho : orgOf (f n) = false := by rw [enc_org h]; simp [h0]
        simp only [δw, hnone, Bool.false_eq_true, if_false, ho]
      have erase : Runs tr e kd kb ko 1 (.era k q) m f (.ret q) (m + 1) (Function.update f m w) := by
        refine run_right ⟨nofun, nofun, nofun⟩ ?_
        simp only [δw]
        rw [enc_org h, enc_col h, hw, hcol, if_pos rfl]
      refine ⟨_, m + 1, ?_, by omega, ((scan.trans turn).trans erase).mono (by omega)⟩
      show Enc s' _
      constructor
      · by_cases hm0 : m = 0
        · rw [← hm0, Function.update_self, hw, decide_eq_true hm0]
        · rw [Function.update_of_ne (Ne.symm hm0), h.1, hcol, if_neg (Ne.symm hm0)]
      · intro i hi
        by_cases hin : i = m
        · right
          rw [hin, Function.update_self, hw, decide_eq_false (by omega)]
        · rw [Function.update_of_ne hin, hcol, if_neg hin]
          exact h.2 i hi

lemma ret_walk {s : St K} {f : Tp K} (h : Enc s f) (o : Option S) (p : ℕ) :
    Runs tr e kd kb ko p (.ret o) p f (.ret o) 0 f :=
  go_left (q := .ret o) h ⟨nofun, nofun, nofun⟩
    (fun x hx => by simp only [δw, hx, Bool.false_eq_true, if_false]) p

lemma height_apply (s : St K) (a : Act K (Option S)) : height (apply s a).2 ≤ height s + 1 := by
  refine Finset.sup_le (fun k _ => ?_)
  have h := len_le_height s k
  cases a with
  | goto q => exact le_trans h (by omega)
  | push k' b q =>
    show (Function.update s k' (b :: s k') k).length ≤ _
    by_cases hk : k = k'
    · subst hk; simp; omega
    · rw [Function.update_of_ne hk]; omega
  | pop k' q =>
    show (Function.update s k' (s k').tail k).length ≤ _
    by_cases hk : k = k'
    · subst hk; simp; omega
    · rw [Function.update_of_ne hk]; omega

/-- All the flat steps. -/
lemma sim (B : ℕ) : ∀ (t : ℕ) (o : Option S) (s : St K) (f : Tp K), Enc s f →
    height s + t ≤ B → ∀ out : St K, (fstep tr)^[t] (o, s) = (none, out) →
    ∃ f', Enc out f' ∧ height out ≤ B ∧
      Runs tr e kd kb ko (t * (4 * B + 12)) (.ret o) 0 f (.ret none) 0 f' := by
  intro t
  induction t with
  | zero =>
    intro o s f h hB out hrun
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨f, h, by omega, (Runs.refl _ _ _).mono (by omega)⟩
  | succ t ih =>
    intro o s f h hB out hrun
    cases o with
    | none =>
      have : ∀ n, (fstep tr)^[n] (none, s) = (none, s) := fun n => Function.iterate_fixed rfl n
      rw [this] at hrun
      simp only [Prod.mk.injEq, true_and] at hrun
      subst hrun
      exact ⟨f, h, by omega, (Runs.refl _ _ _).mono (by omega)⟩
    | some q =>
      rw [Function.iterate_succ_apply] at hrun
      have hf : fstep tr (some q, s) = apply s (tr q (tops s)) := rfl
      rw [hf] at hrun
      have r1 := read_sweep (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) h q
      obtain ⟨f1, p, h1, hp, r2⟩ := act_sweep (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko)
        h (tr q (tops s))
      have hh := height_apply s (tr q (tops s))
      have r3 := ret_walk (tr := tr) (e := e) (kd := kd) (kb := kb) (ko := ko) h1
        (apply s (tr q (tops s))).1 p
      obtain ⟨f', e1, e2, r4⟩ := ih _ _ _ h1 (by omega) out hrun
      refine ⟨f', e1, e2, (((r1.trans r2).trans r3).trans r4).mono ?_⟩
      have : height s ≤ B := by omega
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ### Input and output -/

def inStacks (kd kb : K) (w : List (Option Bool)) : St K :=
  Function.update (Function.update (fun _ => []) kd (w.map Option.isSome).reverse)
    kb (w.map (fun x => x.getD false)).reverse

lemma col_in (hne : kd ≠ kb) (w : List (Option Bool)) (i : ℕ) :
    col (inStacks kd kb w) i = (match w[i]? with
      | some x => inCol kd kb x
      | none => fun _ => none) := by
  funext k
  unfold col inStacks
  by_cases hb : k = kb
  · subst hb
    rw [Function.update_self, List.reverse_reverse, List.getElem?_map]
    cases h : w[i]? with
    | none => rfl
    | some x => simp [inCol, Ne.symm hne]
  · rw [Function.update_of_ne hb]
    by_cases hd : k = kd
    · subst hd
      rw [Function.update_self, List.reverse_reverse, List.getElem?_map]
      cases h : w[i]? with
      | none => rfl
      | some x => simp [inCol]
    · rw [Function.update_of_ne hd]
      cases h : w[i]? with
      | none => rfl
      | some x => simp [inCol, hd, hb]

lemma init_run (hne : kd ≠ kb) (w : List (Option Bool)) (c : (M).Cfg)
    (hc : c = (M).init w) :
    ∃ (f : Tp K) (p : ℕ) (n : ℕ), Enc (inStacks kd kb w) f ∧ p ≤ w.length + 1 ∧
      n ≤ w.length + 2 ∧ (((M).step ∅)^[n] c).state = .ret (some e) ∧
      Rep (((M).step ∅)^[n] c).work p f := by
  set g : Tp K := fun i => (w[i]?).map (fun x => some (Sum.inl x)) |>.getD none with hg
  have h0s : c.state = .init0 := by rw [hc]; rfl
  have h0 : Rep c.work 0 g := by
    rw [hc]
    refine ⟨rfl, ?_, fun i => ?_⟩
    · show (w.map (fun s => some ((M).ι s))).headD none = g 0
      cases w <;> simp [hg, machine] <;> rfl
    · show ((w.map (fun s => some ((M).ι s))).tail).getD i none = g (0 + 1 + i)
      rw [Nat.zero_add, Nat.add_comm]
      cases w with
      | nil => simp [hg] <;> rfl
      | cons a w =>
        simp only [hg, List.map_cons, List.tail_cons, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_cons_succ]
        cases w[i]? <;> rfl
  have linit0 : Live (Q.init0 : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  have linit1 : Live (Q.init1 : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  set s0 := inStacks kd kb w with hs0
  -- the converted tape after `m` cells
  set F : ℕ → Tp K := fun m i => if i < m then cell (decide (i = 0)) (col s0 i) else g i with hF
  have finish : ∀ (f : Tp K) (p : ℕ), Enc s0 f → p ≤ w.length + 1 →
      Runs tr e kd kb ko (w.length + 2) .init0 0 g (.ret (some e)) p f →
      ∃ (f : Tp K) (p : ℕ) (n : ℕ), Enc s0 f ∧ p ≤ w.length + 1 ∧ n ≤ w.length + 2 ∧
        (((M).step ∅)^[n] c).state = .ret (some e) ∧ Rep (((M).step ∅)^[n] c).work p f := by
    intro f p h1 h2 h3
    obtain ⟨n, hn, a, b⟩ := h3 c h0s h0
    exact ⟨f, p, n, h1, h2, hn, a, b⟩
  have hcolw : ∀ i x, w[i]? = some x → col s0 i = inCol kd kb x := by
    intro i x hx
    rw [hs0, col_in hne, hx]
  have hcoln : ∀ i, w.length ≤ i → col s0 i = fun _ => none := by
    intro i hi
    rw [hs0, col_in hne, List.getElem?_eq_none hi]
  have hgn : ∀ i, w.length ≤ i → g i = none := by
    intro i hi
    simp [hg, List.getElem?_eq_none hi]
  have hgs : ∀ i (hi : i < w.length), g i = some (Sum.inl w[i]) := by
    intro i hi
    simp [hg, hi]
  by_cases hw0 : w.length = 0
  · -- empty input
    have step : Runs tr e kd kb ko 1 .init0 0 g (.ret (some e)) 1
        (Function.update g 0 (cell true (fun _ => none))) := by
      refine run_right linit0 ?_
      rw [hgn 0 (by omega)]
      simp only [δw]
    refine finish _ 1 ⟨?_, fun i hi => Or.inl ⟨?_, hcoln i (by omega)⟩⟩ (by omega) (step.mono (by omega))
    · rw [Function.update_self, hcoln 0 (by omega)]
    · rw [Function.update_of_ne (by omega), hgn i (by omega)]
  have F1 : Runs tr e kd kb ko 1 .init0 0 g .init1 1 (F 1) := by
    have hx : g 0 = some (Sum.inl w[0]) := hgs 0 (by omega)
    have step : Runs tr e kd kb ko 1 .init0 0 g .init1 1
        (Function.update g 0 (cell true (inCol kd kb w[0]))) := by
      refine run_right linit0 ?_
      rw [hx]
      simp only [δw]
    have : Function.update g 0 (cell true (inCol kd kb w[0])) = F 1 := by
      funext i
      by_cases hi : i = 0
      · subst hi
        rw [Function.update_self]
        simp only [hF, Nat.lt_one_iff, if_true, decide_true]
        rw [hcolw 0 w[0] (List.getElem?_eq_getElem (by omega))]
      · rw [Function.update_of_ne hi]
        simp only [hF, Nat.lt_one_iff, if_neg hi]
    rwa [this] at step
  have Fm : ∀ m, 1 ≤ m → m ≤ w.length → Runs tr e kd kb ko m .init0 0 g .init1 m (F m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact F1
    | succ m hm ih =>
      intro hmw
      have hlt : m < w.length := by omega
      have hx : F m m = some (Sum.inl w[m]) := by
        simp only [hF, if_neg (lt_irrefl m)]
        exact hgs m hlt
      have step : Runs tr e kd kb ko 1 .init1 m (F m) .init1 (m + 1)
          (Function.update (F m) m (cell false (inCol kd kb w[m]))) := by
        refine run_right linit1 ?_
        rw [hx]
        simp only [δw]
      have : Function.update (F m) m (cell false (inCol kd kb w[m])) = F (m + 1) := by
        funext i
        by_cases hi : i = m
        · subst hi
          rw [Function.update_self]
          simp only [hF, Nat.lt_succ_self, if_true]
          rw [hcolw i w[i] (List.getElem?_eq_getElem hlt), decide_eq_false (by omega)]
        · rw [Function.update_of_ne hi]
          have : (i < m + 1) ↔ i < m := by omega
          simp only [hF, this]
      rw [this] at step
      exact (ih (by omega)).trans step
  have all := Fm w.length (by omega) le_rfl
  have hend : F w.length w.length = none := by
    simp only [hF, if_neg (lt_irrefl _)]
    exact hgn _ le_rfl
  obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
  have turn : Runs tr e kd kb ko 1 .init1 w.length (F w.length) (.ret (some e)) m (F w.length) := by
    rw [hm]
    refine run_left' linit1 ?_
    rw [← hm, hend]
    simp only [δw]
  refine finish (F w.length) m ⟨?_, fun i hi => ?_⟩ (by omega) ((all.trans turn).mono (by omega))
  · simp only [hF, if_pos (by omega : 0 < w.length), decide_true]
  · by_cases hiw : i < w.length
    · right
      simp only [hF, if_pos hiw, decide_eq_false (by omega : i ≠ 0)]
    · left
      simp only [hF, if_neg hiw]
      exact ⟨hgn i (by omega), hcoln i (by omega)⟩

/-- Writing the output: the stack `ko`, bottom first, becomes the bit string under the head. -/
lemma output_run {s : St K} {f : Tp K} (h : Enc s f) :
    ∃ (f' : Tp K) (p : ℕ),
      Runs tr e kd kb ko (2 * (s ko).length + 3) (.ret none) 0 f .acc p f' ∧
      ∃ g : Tp K, (∀ i, i < (s ko).length → f' (p + i) = some (Sum.inl (s ko).reverse[i]?)) ∧
        (∀ b : Bool, f' (p + (s ko).length) ≠ some (Sum.inl (some b))) ∧ g = f' := by
  set n := (s ko).length with hn
  have lret : Live (Q.ret none : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  have lo1 : Live (Q.out1 : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  have lo2 : Live (Q.out2 : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  have lo3 : Live (Q.out3 : Q K S) :=
    ⟨nofun, nofun, nofun⟩
  have ho : orgOf (f 0) = true := by rw [enc_org h]; rfl
  have hsome : ∀ p < n, (colOf (f p) ko).isSome = true := by
    intro p hp
    rw [enc_col h, col_isSome]; simpa [hn] using hp
  have hnone : (colOf (f n) ko).isSome = false := by
    rw [enc_col h, col_isSome]; simp [hn]
  by_cases h0 : n = 0
  · have step : Runs tr e kd kb ko 1 (.ret none) 0 f .acc 1 (Function.update f 0 (some (Sum.inl none))) := by
      refine run_right lret ?_
      have : (colOf (f 0) ko).isSome = false := by rw [← h0]; exact hnone
      simp only [δw, ho, if_true, this, Bool.false_eq_true, if_false]
    refine ⟨_, 1, step.mono (by omega), _, fun i hi => by omega, fun b => ?_, rfl⟩
    rw [h0, Nat.add_zero, Function.update_of_ne one_ne_zero]
    rcases h.2 1 Nat.one_pos with ⟨h1, _⟩ | h1
    · rw [h1]; exact fun e => by cases e
    · rw [h1]; exact fun e => by cases e
  · have first : Runs tr e kd kb ko 1 (.ret none) 0 f .out1 1 f := by
      refine run_right' lret ?_
      simp only [δw, ho, if_true, hsome 0 (by omega)]
    have scan : ∀ m, 1 ≤ m → m ≤ n → Runs tr e kd kb ko m (.ret none) 0 f .out1 m f := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; exact first
      | succ m hm ih =>
        intro hmn
        have step : Runs tr e kd kb ko 1 .out1 m f .out1 (m + 1) f := by
          refine run_right' lo1 ?_
          simp only [δw, hsome m (by omega), if_true]
        exact (ih (by omega)).trans step
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set f1 := Function.update f n (some (Sum.inl none)) with hf1
    have turn : Runs tr e kd kb ko 1 .out1 n f .out2 m f1 := by
      rw [hf1, hm]
      refine run_left lo1 ?_
      rw [← hm]
      have : orgOf (f n) = false := by rw [enc_org h]; simp [h0]
      simp only [δw, hnone, Bool.false_eq_true, if_false, this]
    -- tape after writing the cells `≥ j`
    set G : ℕ → Tp K := fun j i => if j ≤ i ∧ i < n then some (Sum.inl (s ko).reverse[i]?) else f1 i
      with hG
    have hcell : ∀ j < n, colOf (f j) ko = (s ko).reverse[j]? ∧
        ∃ b, (s ko).reverse[j]? = some b := by
      intro j hj
      refine ⟨by rw [enc_col h]; rfl, ?_⟩
      exact ⟨_, List.getElem?_eq_getElem (by simpa [hn] using hj)⟩
    have hGj : ∀ j < n, G (j + 1) j = f j := by
      intro j hj
      simp only [hG, show ¬ j + 1 ≤ j by omega, false_and, if_false, hf1]
      rw [Function.update_of_ne (by omega)]
    have hGu : ∀ j < n, Function.update (G (j + 1)) j (some (Sum.inl (s ko).reverse[j]?)) = G j := by
      intro j hj
      funext i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self]
        simp only [hG, le_refl, true_and, if_pos hj]
      · rw [Function.update_of_ne hi]
        have : (j + 1 ≤ i ∧ i < n) ↔ (j ≤ i ∧ i < n) := by omega
        simp only [hG, this]
    have hGm : G (m + 1) = f1 := by
      funext i
      have : ¬ (m + 1 ≤ i ∧ i < n) := by omega
      simp only [hG, if_neg this]
    have write : ∀ j ≤ m, Runs tr e kd kb ko (m - j) .out2 m f1 .out2 j (G (j + 1)) := by
      intro j hj
      induction hk : m - j generalizing j with
      | zero =>
        have : j = m := by omega
        subst this
        rw [hGm]
        exact Runs.refl _ _ _
      | succ k ih =>
        have h1 := ih (j + 1) (by omega) (by omega)
        have hj1 : j + 1 < n := by omega
        obtain ⟨hc, b, hb⟩ := hcell (j + 1) hj1
        have step : Runs tr e kd kb ko 1 .out2 (j + 1) (G (j + 1 + 1)) .out2 j (G (j + 1)) := by
          rw [← hGu (j + 1) hj1]
          refine run_left lo2 ?_
          rw [hGj (j + 1) hj1]
          have : orgOf (f (j + 1)) = false := by rw [enc_org h]; simp
          simp only [δw, hc, hb, this, Bool.false_eq_true, if_false]
        exact h1.trans step
    have w0 := write 0 (Nat.zero_le _)
    obtain ⟨hc, b, hb⟩ := hcell 0 (by omega)
    have last : Runs tr e kd kb ko 1 .out2 0 (G (0 + 1)) .out3 1 (G 0) := by
      rw [← hGu 0 (by omega)]
      refine run_right lo2 ?_
      rw [hGj 0 (by omega)]
      simp only [δw, hc, hb, ho, if_true]
    have fin : Runs tr e kd kb ko 1 .out3 1 (G 0) .acc 0 (G 0) :=
      run_left' lo3 (by simp only [δw])
    refine ⟨G 0, 0, ((((((scan n (by omega) le_rfl).trans turn).trans w0).trans last).trans fin)).mono
      (by omega), _, fun i hi => ?_, fun b => ?_, rfl⟩
    · rw [Nat.zero_add]
      simp only [hG, Nat.zero_le, true_and, if_pos hi]
    · rw [Nat.zero_add]
      have : ¬ (0 ≤ n ∧ n < n) := by omega
      simp only [hG, if_neg this, hf1, Function.update_self]
      exact fun e => by cases e

end Run

/-! ## The compiled program -/

lemma bits_of_rep {Γ : Type} [DecidableEq Γ] (ι : Option Bool ↪ Γ) (t : Tape Γ) (p : ℕ)
    (f : ℕ → Option Γ) (h : Rep t p f) (out : List Bool)
    (h1 : ∀ i (hi : i < out.length), f (p + i) = some (ι (some out[i])))
    (h2 : ∀ b : Bool, f (p + out.length) ≠ some (ι (some b))) : t.bits ι = out := by
  obtain ⟨_, hh, hr⟩ := h
  set l := t.head :: t.right with hl
  have hget : ∀ i, l.getD i none = f (p + i) := by
    intro i
    cases i with
    | zero => simpa [hl] using hh
    | succ i =>
      rw [hl, List.getD_cons_succ, hr i]
      congr 1
      omega
  set P : Option Γ → Bool := fun s => decide (s = some (ι (some true)) ∨ s = some (ι (some false)))
    with hP
  have key : l.takeWhile P = out.map (fun b => some (ι (some b))) := by
    have hlen : ∀ (out : List Bool) (l : List (Option Γ)),
        (∀ i (hi : i < out.length), l.getD i none = some (ι (some out[i]))) →
        (∀ b : Bool, l.getD out.length none ≠ some (ι (some b))) →
        l.takeWhile P = out.map (fun b => some (ι (some b))) := by
      intro out
      induction out with
      | nil =>
        intro l _ h2
        cases l with
        | nil => rfl
        | cons a l =>
          have : P a = false := by
            simp only [hP, decide_eq_false_iff_not, not_or]
            exact ⟨by simpa using h2 true, by simpa using h2 false⟩
          simp [this]
      | cons b out ih =>
        intro l h1 h2
        cases l with
        | nil => have := h1 0 (by simp); simp at this
        | cons a l =>
          have ha : a = some (ι (some b)) := h1 0 (by simp)
          have : P a = true := by
            rw [ha]
            cases b <;> simp [hP]
          rw [List.takeWhile_cons, if_pos this, List.map_cons, ha]
          congr 1
          exact ih l (fun i hi => h1 (i + 1) (Nat.succ_lt_succ hi)) (fun b => h2 b)
    exact hlen out l (fun i hi => by rw [hget]; exact h1 i hi) (fun b => by rw [hget]; exact h2 b)
  unfold Tape.bits
  rw [← hl, ← hP, key, List.map_map]
  conv_rhs => rw [← List.map_id out]
  refine List.map_congr_left (fun b _ => ?_)
  cases b <;> simp

/-- **Compilation.** A structured program is run by one `OracleTM`, in quadratic time. -/
theorem compile (c : Code K) (kd kb ko : K) (hne : kd ≠ kb) :
    ∃ M : OracleTM, ∀ (w : List (Option Bool)) (t : ℕ) (s' : St K),
      Exec c (inStacks kd kb w) t s' → ∀ T, 20 * (w.length + t + 2) ^ 2 ≤ T →
      M.HaltsWithin ∅ T w ∧ (M.run ∅ T (M.init w)).work.bits M.ι = (s' ko).reverse := by
  letI := c.fin
  set M := machine c.tr c.entry kd kb ko with hM
  refine ⟨M, fun w t s' hex T hT => ?_⟩
  have hflat := flat_run hex c.State c.tr id none (fun q v => by
    rw [id]
    cases c.tr q v with
    | goto q' => cases q' <;> rfl
    | push k b q' => cases q' <;> rfl
    | pop k q' => cases q' <;> rfl)
  simp only [id_eq] at hflat
  obtain ⟨f0, p0, n0, h0, hp0, hn0, hs0, hr0⟩ :=
    init_run (tr := c.tr) (e := c.entry) (ko := ko) hne w (M.init w) rfl
  have hht : height (inStacks kd kb w) ≤ w.length := by
    refine Finset.sup_le (fun k _ => ?_)
    unfold inStacks
    by_cases hb : k = kb
    · subst hb; simp
    · rw [Function.update_of_ne hb]
      by_cases hd : k = kd
      · subst hd; simp
      · rw [Function.update_of_ne hd]; simp
  obtain ⟨B, hB⟩ : ∃ B, B = w.length + t := ⟨_, rfl⟩
  have r1 := ret_walk (tr := c.tr) (e := c.entry) (kd := kd) (kb := kb) (ko := ko) h0
    (some c.entry) p0
  obtain ⟨f1, h1, hh1, r2⟩ := sim (tr := c.tr) (e := c.entry) (kd := kd) (kb := kb) (ko := ko) B t
    (some c.entry) _ f0 h0 (by omega) s' hflat
  obtain ⟨f2, p2, r3, _, g1, g2, hg⟩ :=
    output_run (tr := c.tr) (e := c.entry) (kd := kd) (kb := kb) (ko := ko) h1
  subst hg
  obtain ⟨n1, hn1, a1, b1⟩ := ((r1.trans r2).trans r3) _ hs0 hr0
  rw [← Function.iterate_add_apply] at a1 b1
  have hlen : (s' ko).length ≤ B := le_trans (len_le_height s' ko) hh1
  have htot : n1 + n0 ≤ T := by
    refine le_trans ?_ hT
    have e1 : t * (4 * B + 12) ≤ B * (4 * B + 12) := Nat.mul_le_mul_right _ (by omega)
    have e2 : 20 * (w.length + t + 2) ^ 2 = 20 * B ^ 2 + 80 * B + 80 := by rw [hB]; ring
    rw [e2]
    have e3 : B * (4 * B + 12) = 4 * B ^ 2 + 12 * B := by ring
    omega
  have hfix : M.run ∅ T (M.init w) = (M.step ∅)^[n1 + n0] (M.init w) := by
    unfold OracleTM.run
    obtain ⟨d, hd⟩ : ∃ d, T = d + (n1 + n0) := ⟨T - (n1 + n0), by omega⟩
    rw [hd, Function.iterate_add_apply]
    refine Function.iterate_fixed ?_ d
    unfold OracleTM.step
    exact if_pos (Or.inl a1)
  refine ⟨?_, ?_⟩
  · unfold OracleTM.HaltsWithin
    rw [hfix]
    exact Or.inl a1
  · rw [hfix]
    refine bits_of_rep M.ι _ p2 _ b1 _ (fun i hi => ?_) (fun b => ?_)
    · have hi' : i < (s' ko).length := by simpa using hi
      rw [g1 i hi']
      rw [List.getElem?_eq_getElem hi]
      rfl
    · rw [List.length_reverse]
      exact g2 b

end Dev.TM
end NearOptOWF
end

section
/-!
# A closed class `PF` of total polynomial-time functions on bit strings
-/

namespace NearOptOWF
namespace Dev.TM

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-! ## Generalities -/

lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

/-- A stack grows by at most one per unit of time. -/
lemma exec_len {c : Code K} {s : St K} {t : ℕ} {s' : St K} (h : Exec c s t s') (k : K) :
    (s' k).length ≤ (s k).length + t := by
  induction h with
  | skip s => omega
  | push s j f =>
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk]; omega
  | pop s j =>
    by_cases hk : k = j
    · subst hk; simp; omega
    · rw [Function.update_of_ne hk]; omega
  | seq _ _ ih1 ih2 => omega
  | ite_true _ _ ih => omega
  | ite_false _ _ ih => omega
  | wh_false _ => omega
  | wh_true _ _ _ ih1 ih2 => omega

/-! ## Renaming registers -/

def Code.map (g : K → L) : Code K → Code L
  | .skip => .skip
  | .push k f => .push (g k) (fun v => f (v ∘ g))
  | .pop k => .pop (g k)
  | .seq a b => .seq (a.map g) (b.map g)
  | .ite p a b => .ite (fun v => p (v ∘ g)) (a.map g) (b.map g)
  | .wh p a => .wh (fun v => p (v ∘ g)) (a.map g)

lemma exec_map (g : K → L) (hg : Function.Injective g) {c : Code K} {s : St K} {t : ℕ} {s' : St K}
    (h : Exec c s t s') : ∀ S : St L, S ∘ g = s →
      Exec (c.map g) S t (Function.extend g s' S) := by
  have htop : ∀ (S : St L) (s : St K), S ∘ g = s → tops S ∘ g = tops s := by
    intro S s h
    subst h
    rfl
  have hext : ∀ (S : St L) (s : St K), S ∘ g = s → Function.extend g s S = S := by
    intro S s h
    funext l
    by_cases hl : ∃ k, g k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [hg.extend_apply, ← h]
      rfl
    · rw [Function.extend_apply' _ _ _ hl]
  have hupd : ∀ (S : St L) (s : St K) (k : K) (v : List Bool), S ∘ g = s →
      Function.update S (g k) v = Function.extend g (Function.update s k v) S := by
    intro S s k v h
    funext l
    by_cases hl : ∃ j, g j = l
    · obtain ⟨j, rfl⟩ := hl
      rw [hg.extend_apply]
      by_cases hj : j = k
      · subst hj; simp
      · rw [Function.update_of_ne (hg.ne hj), Function.update_of_ne hj, ← h]
        rfl
    · rw [Function.extend_apply' _ _ _ hl, Function.update_of_ne]
      exact fun e => hl ⟨k, e.symm⟩
  have hcomp : ∀ (S : St L) (s : St K), Function.extend g s S ∘ g = s := by
    intro S s
    funext k
    exact hg.extend_apply _ _ _
  have hext2 : ∀ (S : St L) (a b : St K),
      Function.extend g b (Function.extend g a S) = Function.extend g b S := by
    intro S a b
    funext l
    by_cases hl : ∃ k, g k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [hg.extend_apply, hg.extend_apply]
    · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ hl,
        Function.extend_apply' _ _ _ hl]
  induction h with
  | skip s =>
    intro S hS
    rw [hext S s hS]
    exact Exec.skip S
  | push s k f =>
    intro S hS
    have e : (f (tops S ∘ g) :: S (g k)) = f (tops s) :: s k := by
      rw [htop S s hS, ← hS]
      rfl
    have := Exec.push S (g k) (fun v => f (v ∘ g))
    rw [e, hupd S s k _ hS] at this
    exact this
  | pop s k =>
    intro S hS
    have e : (S (g k)).tail = (s k).tail := by rw [← hS]; rfl
    have := Exec.pop S (g k)
    rw [e, hupd S s k _ hS] at this
    exact this
  | seq _ _ ih1 ih2 =>
    intro S hS
    have h2 := ih2 _ (hcomp S _)
    rw [hext2] at h2
    exact Exec.seq (ih1 S hS) h2
  | ite_true hp _ ih =>
    intro S hS
    exact Exec.ite_true (by rw [htop S _ hS]; exact hp) (ih S hS)
  | ite_false hp _ ih =>
    intro S hS
    exact Exec.ite_false (by rw [htop S _ hS]; exact hp) (ih S hS)
  | @wh_false p a s hp =>
    intro S hS
    rw [hext S s hS]
    exact Exec.wh_false (by rw [htop S _ hS]; exact hp)
  | wh_true hp _ _ ih1 ih2 =>
    intro S hS
    have h2 := ih2 _ (hcomp S _)
    rw [hext2] at h2
    exact Exec.wh_true (by rw [htop S _ hS]; exact hp) (ih1 S hS) h2

/-! ## Library programs -/

lemma exec_eq {c : Code K} {s : St K} {t t' : ℕ} {a b : St K} (h : Exec c s t a) (ht : t = t')
    (hab : a = b) : Exec c s t' b := ht ▸ hab ▸ h

def clr (a : K) : Code K := .wh (fun v => (v a).isSome) (.pop a)

lemma clr_exec (a : K) (s : St K) :
    Exec (clr a) s (2 * (s a).length + 1) (Function.update s a []) := by
  induction h : s a generalizing s with
  | nil =>
    rw [← h, show Function.update s a (s a) = s from Function.update_eq_self _ _, h]
    exact Exec.wh_false (by simp [tops, h])
  | cons x l ih =>
    have e : Function.update s a (s a).tail a = l := by simp [h]
    have := ih _ e
    refine exec_eq (Exec.wh_true (p := fun v => (v a).isSome) (by simp [tops, h]) (Exec.pop s a)
      this) (by simp; omega) ?_
    rw [Function.update_idem]

/-- pour `a` onto `b`, reversing -/
def mv (a b : K) : Code K :=
  .wh (fun v => (v a).isSome) (.seq (.push b (fun v => (v a).getD false)) (.pop a))

lemma mv_exec (a b : K) (hab : a ≠ b) (s : St K) :
    Exec (mv a b) s (3 * (s a).length + 1)
      (Function.update (Function.update s a []) b ((s a).reverse ++ s b)) := by
  induction h : s a generalizing s with
  | nil =>
    have e : Function.update (Function.update s a []) b ([].reverse ++ s b) = s := by
      rw [← h, Function.update_eq_self, h, List.reverse_nil, List.nil_append,
        Function.update_eq_self]
    rw [e]
    exact Exec.wh_false (by simp [tops, h])
  | cons x l ih =>
    set s1 := Function.update s b (x :: s b) with hs1
    set s2 := Function.update s1 a l with hs2
    have body : Exec (.seq (.push b (fun v => (v a).getD false)) (.pop a)) s (1 + 1) s2 := by
      refine Exec.seq (mid := s1) ?_ ?_
      · have := Exec.push s b (fun v => (v a).getD false)
        simpa [tops, h, hs1] using this
      · have := Exec.pop s1 a
        have e : (s1 a).tail = l := by rw [hs1, Function.update_of_ne hab, h]; rfl
        rwa [e] at this
    have e : s2 a = l := by simp [hs2]
    have := ih s2 e
    refine exec_eq (Exec.wh_true (p := fun v => (v a).isSome) (by simp [tops, h]) body this)
      (by simp; omega) ?_
    have eb : s2 b = x :: s b := by
      rw [hs2, Function.update_of_ne hab.symm, hs1, Function.update_self]
    rw [eb]
    funext k
    by_cases hkb : k = b
    · subst hkb
      simp
    · by_cases hka : k = a
      · subst hka
        simp [Function.update_of_ne hkb]
      · simp [Function.update_of_ne hkb, Function.update_of_ne hka, hs2, hs1]

/-- move `a` to `b` (empty), keeping the order, using the empty scratch `c` -/
def mv2 (a c b : K) : Code K := .seq (mv a c) (mv c b)

lemma mv2_exec (a c b : K) (hac : a ≠ c) (hcb : c ≠ b) (s : St K) (hc : s c = [])
    (hb : s b = []) (hab : a ≠ b) :
    Exec (mv2 a c b) s (6 * (s a).length + 2)
      (Function.update (Function.update s a []) b (s a)) := by
  have h1 := mv_exec a c hac s
  rw [hc, List.append_nil] at h1
  set s1 := Function.update (Function.update s a []) c (s a).reverse with hs1
  have h2 := mv_exec c b hcb s1
  have ec : s1 c = (s a).reverse := by simp [hs1]
  have eb : s1 b = [] := by
    rw [hs1, Function.update_of_ne hcb.symm, Function.update_of_ne hab.symm, hb]
  rw [ec, eb, List.append_nil, List.reverse_reverse, List.length_reverse] at h2
  refine exec_eq (Exec.seq h1 h2) (by omega) ?_
  funext k
  by_cases hkb : k = b
  · subst hkb; simp
  · by_cases hkc : k = c
    · subst hkc
      simp [Function.update_of_ne hkb, Function.update_of_ne hac.symm, hc]
    · simp [Function.update_of_ne hkb, Function.update_of_ne hkc, hs1]

/-- duplicate: copy `a` onto the empty stack `b`, using the empty scratch `c` -/
def dup (a c b : K) : Code K :=
  .seq (mv a c) (.wh (fun v => (v c).isSome)
    (.seq (.push a (fun v => (v c).getD false))
      (.seq (.push b (fun v => (v c).getD false)) (.pop c))))

lemma dup_loop (a c b : K) (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b) (l : List Bool) :
    ∀ s : St K, s c = l →
    Exec (.wh (fun v => (v c).isSome)
      (.seq (.push a (fun v => (v c).getD false))
        (.seq (.push b (fun v => (v c).getD false)) (.pop c)))) s (4 * l.length + 1)
      (Function.update (Function.update (Function.update s c []) a (l.reverse ++ s a)) b
        (l.reverse ++ s b)) := by
  induction l with
  | nil =>
    intro s h
    refine exec_eq (Exec.wh_false (by simp [tops, h])) rfl ?_
    simp only [List.reverse_nil, List.nil_append]
    rw [← h, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
  | cons x l ih =>
    intro s h
    set s1 := Function.update s a (x :: s a) with hs1
    set s2 := Function.update s1 b (x :: s b) with hs2
    set s3 := Function.update s2 c l with hs3
    have c1 : s1 c = x :: l := by rw [hs1, Function.update_of_ne hac.symm, h]
    have c2 : s2 c = x :: l := by rw [hs2, Function.update_of_ne hcb, c1]
    have body : Exec (.seq (.push a (fun v => (v c).getD false))
        (.seq (.push b (fun v => (v c).getD false)) (.pop c))) s (1 + (1 + 1)) s3 := by
      refine Exec.seq (mid := s1) ?_ (Exec.seq (mid := s2) ?_ ?_)
      · have := Exec.push s a (fun v => (v c).getD false)
        simpa [tops, h, hs1] using this
      · have := Exec.push s1 b (fun v => (v c).getD false)
        have e : s1 b = s b := by rw [hs1, Function.update_of_ne hab.symm]
        simpa [tops, c1, e, hs2] using this
      · have := Exec.pop s2 c
        rw [c2] at this
        exact this
    have e3 : s3 c = l := by simp [hs3]
    have := ih s3 e3
    refine exec_eq (Exec.wh_true (p := fun v => (v c).isSome) (by simp [tops, h]) body this)
      (by simp; omega) ?_
    have ea : s3 a = x :: s a := by
      rw [hs3, Function.update_of_ne hac, hs2, Function.update_of_ne hab, hs1,
        Function.update_self]
    have eb : s3 b = x :: s b := by
      rw [hs3, Function.update_of_ne hcb.symm, hs2, Function.update_self]
    rw [ea, eb]
    funext k
    by_cases hkb : k = b
    · subst hkb; simp
    · by_cases hka : k = a
      · subst hka; simp [Function.update_of_ne hkb]
      · by_cases hkc : k = c
        · subst hkc
          simp [Function.update_of_ne hkb, Function.update_of_ne hka]
        · simp [Function.update_of_ne hkb, Function.update_of_ne hka, Function.update_of_ne hkc,
            hs3, hs2, hs1]

lemma dup_exec (a c b : K) (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b) (s : St K) (hc : s c = [])
    (hb : s b = []) :
    Exec (dup a c b) s (7 * (s a).length + 2) (Function.update s b (s a)) := by
  have h1 := mv_exec a c hac s
  rw [hc, List.append_nil] at h1
  set s1 := Function.update (Function.update s a []) c (s a).reverse with hs1
  have ec : s1 c = (s a).reverse := by simp [hs1]
  have h2 := dup_loop a c b hac hcb hab _ s1 ec
  have ea : s1 a = [] := by rw [hs1, Function.update_of_ne hac, Function.update_self]
  have eb : s1 b = [] := by
    rw [hs1, Function.update_of_ne hcb.symm, Function.update_of_ne hab.symm, hb]
  rw [ea, eb, List.append_nil, List.reverse_reverse, List.length_reverse] at h2
  refine exec_eq (Exec.seq h1 h2) (by omega) ?_
  funext k
  by_cases hkb : k = b
  · subst hkb; simp
  · by_cases hka : k = a
    · subst hka; simp [Function.update_of_ne hkb]
    · by_cases hkc : k = c
      · subst hkc
        simp [Function.update_of_ne hkb, Function.update_of_ne hka, hc]
      · simp [Function.update_of_ne hkb, Function.update_of_ne hka, Function.update_of_ne hkc, hs1]

/-! ### Decoding a self-delimiting prefix -/

def dec : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: l => ([], l.tail)
  | [true] => ([false], [])
  | true :: b :: l => (b :: (dec l).1, (dec l).2)

def decLoop (a t : K) : Code K :=
  .wh (fun v => v a == some true) (.seq (.pop a)
    (.seq (.push t (fun v => (v a).getD false)) (.pop a)))

def decode (a t : K) : Code K := .seq (decLoop a t) (.seq (.pop a) (.pop a))

lemma decode_exec (a t : K) (hat : a ≠ t) : ∀ (x : List Bool) (s : St K), s a = x →
    ∃ n ≤ 4 * x.length + 3, Exec (decode a t) s n
      (Function.update (Function.update s a (dec x).2) t ((dec x).1.reverse ++ s t)) := by
  have finish : ∀ (s : St K) (x : List Bool), s a = x →
      Exec (.seq (.pop a) (.pop a)) s (1 + 1) (Function.update s a x.tail.tail) := by
    intro s x h
    have h1 := Exec.pop s a
    rw [h] at h1
    have h2 := Exec.pop (Function.update s a x.tail) a
    rw [Function.update_self, Function.update_idem] at h2
    exact Exec.seq h1 h2
  have exit : ∀ (s : St K) (x : List Bool), s a = x → x.head? ≠ some true →
      Exec (decode a t) s (1 + (1 + 1)) (Function.update s a x.tail.tail) := by
    intro s x h hx
    refine Exec.seq (mid := s) (Exec.wh_false ?_) (finish s x h)
    simp only [tops, h]
    exact beq_eq_false_iff_ne.2 hx
  -- one round of the loop, then the rest
  have round : ∀ (s : St K) (b : Bool) (l : List Bool), s a = true :: b :: l →
      Exec (.seq (.pop a) (.seq (.push t (fun v => (v a).getD false)) (.pop a))) s (1 + (1 + 1))
        (Function.update (Function.update s t (b :: s t)) a l) := by
    intro s b l h
    set s1 := Function.update s a (b :: l) with hs1
    set s2 := Function.update s1 t (b :: s t) with hs2
    refine Exec.seq (mid := s1) ?_ (Exec.seq (mid := s2) ?_ ?_)
    · have := Exec.pop s a
      rw [h] at this
      exact this
    · have := Exec.push s1 t (fun v => (v a).getD false)
      have e : s1 t = s t := by rw [hs1, Function.update_of_ne hat.symm]
      have e' : s1 a = b :: l := by simp [hs1]
      simpa [tops, e, e', hs2] using this
    · have := Exec.pop s2 a
      have e : s2 a = b :: l := by rw [hs2, Function.update_of_ne hat, hs1, Function.update_self]
      rw [e] at this
      have e2 : Function.update (Function.update s t (b :: s t)) a l = Function.update s2 a l := by
        funext k
        by_cases hka : k = a
        · subst hka; simp
        · rw [Function.update_of_ne hka, Function.update_of_ne hka, hs2]
          by_cases hkt : k = t
          · subst hkt; simp
          · rw [Function.update_of_ne hkt, Function.update_of_ne hkt, hs1,
              Function.update_of_ne hka]
      rw [e2]
      exact this
  intro x
  induction x using dec.induct with
  | case1 =>
    intro s h
    refine ⟨3, by simp, exec_eq (exit s _ h (by simp)) rfl ?_⟩
    simp only [dec, List.reverse_nil, List.nil_append, List.tail_nil, List.tail_cons]
    conv_rhs => rw [show s t = Function.update s a _ t from (Function.update_of_ne hat.symm _ _).symm,
      Function.update_eq_self]
  | case2 l =>
    intro s h
    refine ⟨3, by simp, exec_eq (exit s _ h (by simp)) rfl ?_⟩
    simp only [dec, List.reverse_nil, List.nil_append, List.tail_nil, List.tail_cons]
    conv_rhs => rw [show s t = Function.update s a _ t from (Function.update_of_ne hat.symm _ _).symm,
      Function.update_eq_self]
  | case3 =>
    intro s h
    set s1 := Function.update s a [] with hs1
    set s2 := Function.update s1 t (false :: s t) with hs2
    have e1 : s1 a = [] := by simp [hs1]
    have e2 : s2 a = [] := by rw [hs2, Function.update_of_ne hat, e1]
    have body : Exec (.seq (.pop a) (.seq (.push t (fun v => (v a).getD false)) (.pop a))) s
        (1 + (1 + 1)) s2 := by
      refine Exec.seq (mid := s1) ?_ (Exec.seq (mid := s2) ?_ ?_)
      · have := Exec.pop s a
        rw [h] at this
        exact this
      · have := Exec.push s1 t (fun v => (v a).getD false)
        have e : s1 t = s t := by rw [hs1, Function.update_of_ne hat.symm]
        simpa [tops, e, e1, hs2] using this
      · have := Exec.pop s2 a
        rw [e2] at this
        simp only [List.tail_nil] at this
        rwa [← e2, Function.update_eq_self] at this
    have loop := Exec.wh_true (p := fun v => v a == some true) (s := s) (by simp [tops, h]) body
      (Exec.wh_false (a := .seq (.pop a) (.seq (.push t (fun v => (v a).getD false)) (.pop a)))
        (s := s2) (p := fun v => v a == some true) (by simp [tops, e2]))
    refine ⟨_, ?_, exec_eq (Exec.seq loop (finish s2 [] e2)) rfl ?_⟩
    · simp
    · simp only [dec, List.tail_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      have e4 : Function.update s2 a [] = s2 := by
        conv_lhs => rw [← e2]
        exact Function.update_eq_self _ _
      rw [e4]
  | case4 b l ih =>
    intro s h
    set s3 := Function.update (Function.update s t (b :: s t)) a l with hs3
    have e : s3 a = l := by simp [hs3]
    obtain ⟨n, hn, hex⟩ := ih s3 e
    cases hex with
    | seq hloop hrest =>
      rename_i mid n1 n2
      have loop := Exec.wh_true (p := fun v => v a == some true) (by simp [tops, h])
        (round s b l h) hloop
      refine ⟨_, ?_, exec_eq (Exec.seq loop hrest) rfl ?_⟩
      · simp only [List.length_cons]
        omega
      · have et : s3 t = b :: s t := by
          rw [hs3, Function.update_of_ne hat.symm, Function.update_self]
        rw [et]
        simp only [dec, List.reverse_cons, List.append_assoc, List.singleton_append]
        funext k
        by_cases hkt : k = t
        · subst hkt; simp
        · by_cases hka : k = a
          · subst hka; simp [Function.update_of_ne hkt]
          · simp [Function.update_of_ne hkt, Function.update_of_ne hka, hs3]

/-! ### Encoding -/

def enc (a : List Bool) : List Bool := a.flatMap (fun b => [true, b]) ++ [false, false]

def encLoop (t o : K) : Code K :=
  .wh (fun v => (v t).isSome) (.seq (.push o (fun v => (v t).getD false))
    (.seq (.push o (fun _ => true)) (.pop t)))

lemma encLoop_exec (t o : K) (hto : t ≠ o) (l : List Bool) : ∀ s : St K, s t = l →
    Exec (encLoop t o) s (4 * l.length + 1)
      (Function.update (Function.update s t []) o
        (l.reverse.flatMap (fun b => [true, b]) ++ s o)) := by
  induction l with
  | nil =>
    intro s h
    refine exec_eq (Exec.wh_false (by simp [tops, h])) rfl ?_
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append]
    rw [← h, Function.update_eq_self, Function.update_eq_self]
  | cons x l ih =>
    intro s h
    set s1 := Function.update s o (x :: s o) with hs1
    set s2 := Function.update s1 o (true :: x :: s o) with hs2
    set s3 := Function.update s2 t l with hs3
    have c1 : s1 t = x :: l := by rw [hs1, Function.update_of_ne hto, h]
    have c2 : s2 t = x :: l := by rw [hs2, Function.update_of_ne hto, c1]
    have body : Exec (.seq (.push o (fun v => (v t).getD false))
        (.seq (.push o (fun _ => true)) (.pop t))) s (1 + (1 + 1)) s3 := by
      refine Exec.seq (mid := s1) ?_ (Exec.seq (mid := s2) ?_ ?_)
      · have := Exec.push s o (fun v => (v t).getD false)
        simpa [tops, h, hs1] using this
      · have := Exec.push s1 o (fun _ => true)
        have e : s1 o = x :: s o := by simp [hs1]
        rwa [e] at this
      · have := Exec.pop s2 t
        rw [c2] at this
        exact this
    have e3 : s3 t = l := by simp [hs3]
    refine exec_eq (Exec.wh_true (p := fun v => (v t).isSome) (by simp [tops, h]) body (ih s3 e3))
      (by simp; omega) ?_
    have eo : s3 o = true :: x :: s o := by
      rw [hs3, Function.update_of_ne hto.symm, hs2, Function.update_self]
    rw [eo]
    funext k
    by_cases hko : k = o
    · subst hko; simp
    · by_cases hkt : k = t
      · subst hkt; simp [Function.update_of_ne hko]
      · simp [Function.update_of_ne hko, Function.update_of_ne hkt, hs3, hs2, hs1]

/-! ## The class `PF` -/

def single (i : K) (x : List Bool) : St K := Function.update (fun _ => []) i x

@[simp] lemma single_same (i : K) (x : List Bool) : single i x i = x := by simp [single]

lemma single_ne {i j : K} (h : j ≠ i) (x : List Bool) : single i x j = [] := by
  simp [single, h]

/-- `f` is computed by a clean stack program in polynomial time. -/
def PF (f : List Bool → List Bool) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (c : Code K) (i o : K) (p : Polynomial ℕ),
    i ≠ o ∧ ∀ x, ∃ t ≤ p.eval x.length, Exec c (single i x) t (single o (f x))

lemma PF.len {f : List Bool → List Bool} (hf : PF f) :
    ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval x.length := by
  obtain ⟨K, _, _, c, i, o, p, hio, h⟩ := hf
  refine ⟨p, fun x => ?_⟩
  obtain ⟨t, ht, hex⟩ := h x
  have := exec_len hex o
  rw [single_same, single_ne hio.symm] at this
  simpa using le_trans this (by simpa using ht)

lemma PF.congr {f g : List Bool → List Bool} (hf : PF f) (h : ∀ x, f x = g x) : PF g :=
  (funext h : f = g) ▸ hf

/-- running the program of a `PF` function on a sub-family of registers -/
lemma call {K L : Type} [DecidableEq K] [DecidableEq L] (g : K → L) (hg : Function.Injective g)
    {c : Code K} {i o : K} {t : ℕ} {x y : List Bool} (h : Exec c (single i x) t (single o y))
    (hio : i ≠ o) (S : St L) (hS : ∀ k, S (g k) = single i x k) :
    Exec (c.map g) S t (Function.update (Function.update S (g i) []) (g o) y) := by
  refine exec_eq (exec_map g hg h S (funext hS)) rfl ?_
  funext l
  by_cases hl : ∃ k, g k = l
  · obtain ⟨k, rfl⟩ := hl
    rw [hg.extend_apply]
    by_cases hko : k = o
    · subst hko; simp
    · rw [single_ne hko, Function.update_of_ne (hg.ne hko)]
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne (hg.ne hki), hS, single_ne hki]
  · rw [Function.extend_apply' _ _ _ hl, Function.update_of_ne, Function.update_of_ne]
    · exact fun e => hl ⟨i, e.symm⟩
    · exact fun e => hl ⟨o, e.symm⟩

/-! ### Simple programs on registers `Fin 3` -/

lemma pf3 {f : List Bool → List Bool} (c : Code (Fin 3)) (a b : ℕ)
    (h : ∀ x, ∃ t ≤ a * x.length + b, Exec c (single 0 x) t (single 1 (f x))) : PF f := by
  refine ⟨Fin 3, inferInstance, inferInstance, c, 0, 1,
    Polynomial.C a * Polynomial.X + Polynomial.C b, by decide, fun x => ?_⟩
  simpa using h x

/-- final move of register `0` into register `1` -/
lemma fin_move (s : St (Fin 3)) (y : List Bool) (h0 : s 0 = y) (h1 : s 1 = []) (h2 : s 2 = []) :
    Exec (mv2 0 2 1) s (6 * y.length + 2) (single 1 y) := by
  have := mv2_exec (K := Fin 3) 0 2 1 (by decide) (by decide) s h2 h1 (by decide)
  rw [h0] at this
  refine exec_eq this rfl ?_
  funext k
  fin_cases k <;> simp [single, Function.update, h2]

theorem pf_id : PF (fun x => x) := by
  refine pf3 (mv2 0 2 1) 6 2 (fun x => ⟨_, le_rfl, ?_⟩)
  exact fin_move _ x (by simp) (single_ne (by decide) _) (single_ne (by decide) _)

theorem pf_tail : PF (fun x => x.tail) := by
  refine pf3 (.seq (.pop 0) (mv2 0 2 1)) 6 3 (fun x => ⟨1 + (6 * x.tail.length + 2),
    by simp; omega, ?_⟩)
  refine Exec.seq (Exec.pop _ _) (fin_move _ _ (by simp) ?_ ?_)
  · simp [single, Function.update]
  · simp [single, Function.update]

theorem pf_cons (b : Bool) : PF (fun x => b :: x) := by
  refine pf3 (.seq (.push 0 (fun _ => b)) (mv2 0 2 1)) 6 9 (fun x => ⟨1 + (6 * (b :: x).length + 2),
    by simp; omega, ?_⟩)
  refine Exec.seq (Exec.push _ _ _) (fin_move _ _ (by simp) ?_ ?_)
  · simp [single, Function.update]
  · simp [single, Function.update]

theorem pf_headTrue : PF (fun x => if x.head? = some true then [true] else []) := by
  refine pf3 (.seq (.ite (fun v => v 0 == some true) (.push 1 (fun _ => true)) .skip) (clr 0))
    2 3 (fun x => ?_)
  by_cases h : x.head? = some true
  · have h1 : Exec (.ite (fun v : Tops (Fin 3) => v 0 == some true) (.push 1 (fun _ => true)) .skip)
        (single 0 x) (1 + 1) (Function.update (single 0 x) 1 [true]) := by
      refine Exec.ite_true (by simp [tops, h]) ?_
      have := Exec.push (single (K := Fin 3) 0 x) 1 (fun _ => true)
      rwa [single_ne (by decide)] at this
    refine ⟨(1 + 1) + (2 * x.length + 1), by omega, Exec.seq h1 (exec_eq (clr_exec _ _) ?_ ?_)⟩
    · simp [single, Function.update]
    · rw [if_pos h]
      funext k
      fin_cases k <;> simp [single, Function.update]
  · have h1 : Exec (.ite (fun v : Tops (Fin 3) => v 0 == some true) (.push 1 (fun _ => true)) .skip)
        (single 0 x) (1 + 1) (single 0 x) :=
      Exec.ite_false (by simpa [tops] using h) (Exec.skip _)
    refine ⟨(1 + 1) + (2 * x.length + 1), by omega, Exec.seq h1 (exec_eq (clr_exec _ _) ?_ ?_)⟩
    · simp
    · rw [if_neg h]
      funext k
      fin_cases k <;> simp [single, Function.update]

theorem pf_fst : PF (fun x => (dec x).1) := by
  refine pf3 (.seq (decode 0 2) (.seq (clr 0) (mv 2 1))) 20 10 (fun x => ?_)
  have hlen : ∀ x, (dec x).1.length + (dec x).2.length ≤ x.length + 1 := by
    intro x
    induction x using dec.induct <;> simp [dec] <;> omega
  obtain ⟨n, hn, h1⟩ := decode_exec (K := Fin 3) 0 2 (by decide) x (single 0 x) (by simp)
  rw [single_ne (by decide), List.append_nil] at h1
  set s1 := Function.update (Function.update (single (K := Fin 3) 0 x) 0 (dec x).2) 2
    (dec x).1.reverse with hs1
  have h2 := clr_exec 0 s1
  have h3 := mv_exec (K := Fin 3) 2 1 (by decide) (Function.update s1 0 [])
  have e0 : s1 0 = (dec x).2 := by simp [hs1, Function.update]
  have e2 : Function.update s1 0 [] 2 = (dec x).1.reverse := by simp [hs1, Function.update]
  have e1 : Function.update s1 0 [] 1 = [] := by simp [hs1, single, Function.update]
  rw [e0] at h2
  rw [e2, e1, List.append_nil, List.reverse_reverse, List.length_reverse] at h3
  have := hlen x
  refine ⟨n + ((2 * (dec x).2.length + 1) + (3 * (dec x).1.length + 1)), by omega,
    Exec.seq h1 (Exec.seq h2 (exec_eq h3 rfl ?_))⟩
  funext k
  fin_cases k <;> simp [hs1, single, Function.update]

theorem pf_snd : PF (fun x => (dec x).2) := by
  refine pf3 (.seq (decode 0 2) (.seq (clr 2) (mv2 0 2 1))) 20 12 (fun x => ?_)
  have hlen : ∀ x, (dec x).1.length + (dec x).2.length ≤ x.length + 1 := by
    intro x
    induction x using dec.induct <;> simp [dec] <;> omega
  obtain ⟨n, hn, h1⟩ := decode_exec (K := Fin 3) 0 2 (by decide) x (single 0 x) (by simp)
  rw [single_ne (by decide), List.append_nil] at h1
  set s1 := Function.update (Function.update (single (K := Fin 3) 0 x) 0 (dec x).2) 2
    (dec x).1.reverse with hs1
  have h2 := clr_exec 2 s1
  have e2 : s1 2 = (dec x).1.reverse := by simp [hs1]
  rw [e2, List.length_reverse] at h2
  have h3 := fin_move (Function.update s1 2 []) (dec x).2 (by simp [hs1, Function.update])
    (by simp [hs1, single, Function.update]) (by simp)
  have := hlen x
  exact ⟨n + ((2 * (dec x).1.length + 1) + (6 * (dec x).2.length + 2)), by omega,
    Exec.seq h1 (Exec.seq h2 h3)⟩

theorem pf_const (c : List Bool) : PF (fun _ => c) := by
  induction c with
  | nil =>
    refine pf3 (clr 0) 2 1 (fun x => ⟨2 * x.length + 1, le_rfl, exec_eq (clr_exec _ _) (by simp) ?_⟩)
    funext k
    fin_cases k <;> simp [single, Function.update]
  | cons b c ih =>
    obtain ⟨K, _, _, code, i, o, p, hio, h⟩ := ih
    refine ⟨K, inferInstance, inferInstance, .seq code (.push o (fun _ => b)), i, o,
      p + 1, hio, fun x => ?_⟩
    obtain ⟨t, ht, hex⟩ := h x
    refine ⟨t + 1, by simpa using ht, Exec.seq hex (exec_eq (Exec.push _ _ _) rfl ?_)⟩
    rw [single_same]
    unfold single
    rw [Function.update_idem]

/-! ### Composition -/

theorem pf_comp {f g : List Bool → List Bool} (hg : PF g) (hf : PF f) :
    PF (fun x => g (f x)) := by
  obtain ⟨pl, hpl⟩ := hf.len
  obtain ⟨K1, _, _, c1, i1, o1, p1, h1io, h1⟩ := hf
  obtain ⟨K2, _, _, c2, i2, o2, p2, h2io, h2⟩ := hg
  let a : K1 → K1 ⊕ K2 ⊕ Unit := Sum.inl
  let b : K2 → K1 ⊕ K2 ⊕ Unit := fun k => Sum.inr (Sum.inl k)
  let tmp : K1 ⊕ K2 ⊕ Unit := Sum.inr (Sum.inr ())
  have ha : Function.Injective a := Sum.inl_injective
  have hb : Function.Injective b := Sum.inr_injective.comp Sum.inl_injective
  refine ⟨K1 ⊕ K2 ⊕ Unit, inferInstance, inferInstance,
    .seq (c1.map a) (.seq (mv2 (a o1) tmp (b i2)) (c2.map b)), a i1, b o2,
    p1 + Polynomial.C 6 * pl + Polynomial.C 2 + p2.comp pl, by simp [a, b], fun x => ?_⟩
  obtain ⟨t1, ht1, e1⟩ := h1 x
  obtain ⟨t2, ht2, e2⟩ := h2 (f x)
  have s1 : Exec (c1.map a) (single (a i1) x) t1 (single (a o1) (f x)) := by
    refine exec_eq (call a ha e1 h1io _ (fun k => ?_)) rfl ?_
    · unfold single
      by_cases hk : k = i1
      · subst hk; simp
      · rw [Function.update_of_ne (ha.ne hk), Function.update_of_ne hk]
    · unfold single
      rw [Function.update_idem]
      congr 1
      funext l
      by_cases hl : l = a i1
      · subst hl; simp
      · rw [Function.update_of_ne hl]
  have s2 : Exec (mv2 (a o1) tmp (b i2)) (single (a o1) (f x)) (6 * (f x).length + 2)
      (single (b i2) (f x)) := by
    have := mv2_exec (a o1) tmp (b i2) (by simp [a, tmp]) (by simp [b, tmp])
      (single (a o1) (f x)) (single_ne (by simp [a, tmp]) _) (single_ne (by simp [a, b]) _)
      (by simp [a, b])
    rw [single_same] at this
    refine exec_eq this rfl ?_
    unfold single
    rw [Function.update_idem]
    congr 1
    funext l
    by_cases hl : l = a o1
    · subst hl; simp
    · rw [Function.update_of_ne hl]
  have s3 : Exec (c2.map b) (single (b i2) (f x)) t2 (single (b o2) (g (f x))) := by
    refine exec_eq (call b hb e2 h2io _ (fun k => ?_)) rfl ?_
    · unfold single
      by_cases hk : k = i2
      · subst hk; simp
      · rw [Function.update_of_ne (hb.ne hk), Function.update_of_ne hk]
    · unfold single
      rw [Function.update_idem]
      congr 1
      funext l
      by_cases hl : l = b i2
      · subst hl; simp
      · rw [Function.update_of_ne hl]
  refine ⟨_, ?_, Exec.seq s1 (Exec.seq s2 s3)⟩
  have := hpl x
  have := poly_mono p2 (hpl x)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  omega

end Dev.TM
end NearOptOWF
end

section
/-!
# Pairing, bounded loops, and the bridge from `PF` to `PolyTimeOn`
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.TM

lemma single_update {K : Type} [DecidableEq K] (i : K) (x y : List Bool) :
    Function.update (single i x) i y = single i y := by
  unfold single
  rw [Function.update_idem]

lemma call_single {K L : Type} [DecidableEq K] [DecidableEq L] (g : K → L)
    (hg : Function.Injective g) {c : Code K} {i o : K} {t : ℕ} {x y : List Bool}
    (h : Exec c (single i x) t (single o y)) (hio : i ≠ o) (S : St L) (hS : ∀ k, S (g k) = single i x k) :
    Exec (c.map g) S t (Function.update (Function.update S (g i) []) (g o) y) :=
  call g hg h hio S hS

theorem pf_pair {f g : List Bool → List Bool} (hf : PF f) (hg : PF g) :
    PF (fun x => enc (f x) ++ g x) := by
  obtain ⟨pl, hpl⟩ := hf.len
  obtain ⟨ql, hql⟩ := hg.len
  obtain ⟨K1, _, _, c1, i1, o1, p1, h1io, h1⟩ := hf
  obtain ⟨K2, _, _, c2, i2, o2, p2, h2io, h2⟩ := hg
  let a : K1 → K1 ⊕ K2 ⊕ Fin 3 := Sum.inl
  let b : K2 → K1 ⊕ K2 ⊕ Fin 3 := fun k => Sum.inr (Sum.inl k)
  let r : Fin 3 → K1 ⊕ K2 ⊕ Fin 3 := fun k => Sum.inr (Sum.inr k)
  have ha : Function.Injective a := Sum.inl_injective
  have hb : Function.Injective b := Sum.inr_injective.comp Sum.inl_injective
  refine ⟨K1 ⊕ K2 ⊕ Fin 3, inferInstance, inferInstance,
    .seq (dup (r 0) (r 1) (a i1)) (.seq (c1.map a) (.seq (mv2 (r 0) (r 1) (b i2))
      (.seq (c2.map b) (.seq (mv2 (b o2) (r 1) (r 2)) (.seq (mv (a o1) (r 1))
        (.seq (.push (r 2) (fun _ => false)) (.seq (.push (r 2) (fun _ => false))
          (encLoop (r 1) (r 2))))))))), r 0, r 2,
    Polynomial.C 13 * Polynomial.X + p1 + p2 + Polynomial.C 6 * ql + Polynomial.C 7 * pl
      + Polynomial.C 20, by simp [r], fun x => ?_⟩
  obtain ⟨t1, ht1, e1⟩ := h1 x
  obtain ⟨t2, ht2, e2⟩ := h2 x
  -- states, as updates of the empty store
  set S0 : St (K1 ⊕ K2 ⊕ Fin 3) := single (r 0) x with hS0
  set S1 := Function.update S0 (a i1) x with hS1
  have s1 : Exec (dup (r 0) (r 1) (a i1)) S0 (7 * x.length + 2) S1 := by
    have := dup_exec (r 0) (r 1) (a i1) (by simp [r]) (by simp [r, a]) (by simp [r, a]) S0
      (single_ne (by simp [r]) _) (single_ne (by simp [r, a]) _)
    rwa [show S0 (r 0) = x from single_same _ _] at this
  set S2 := Function.update (Function.update S1 (a i1) []) (a o1) (f x) with hS2
  have s2 : Exec (c1.map a) S1 t1 S2 := by
    refine call_single a ha e1 h1io S1 (fun k => ?_)
    by_cases hk : k = i1
    · subst hk; simp [hS1]
    · rw [single_ne hk, hS1, Function.update_of_ne (ha.ne hk), hS0]
      exact single_ne (by simp [a, r]) _
  set S3 := Function.update (Function.update S2 (r 0) []) (b i2) x with hS3
  have s3 : Exec (mv2 (r 0) (r 1) (b i2)) S2 (6 * x.length + 2) S3 := by
    have e0 : S2 (r 0) = x := by simp [hS2, hS1, hS0, single, Function.update, a, r]
    have := mv2_exec (r 0) (r 1) (b i2) (by simp [r]) (by simp [r, b]) S2
      (by simp [hS2, hS1, hS0, single, Function.update, a, r])
      (by simp [hS2, hS1, hS0, single, Function.update, a, r, b]) (by simp [r, b])
    rwa [e0] at this
  set S4 := Function.update (Function.update S3 (b i2) []) (b o2) (g x) with hS4
  have s4 : Exec (c2.map b) S3 t2 S4 := by
    refine call_single b hb e2 h2io S3 (fun k => ?_)
    by_cases hk : k = i2
    · subst hk; simp [hS3]
    · rw [single_ne hk, hS3, Function.update_of_ne (hb.ne hk)]
      simp [hS2, hS1, hS0, single, Function.update, a, r, b]
  set T : St (K1 ⊕ K2 ⊕ Fin 3) := Function.update (single (a o1) (f x)) (r 2) (g x) with hT
  have s5 : Exec (mv2 (b o2) (r 1) (r 2)) S4 (6 * (g x).length + 2) T := by
    have e0 : S4 (b o2) = g x := by simp [hS4]
    have := mv2_exec (b o2) (r 1) (r 2) (by simp [r, b]) (by simp [r]) S4
      (by simp [hS4, hS3, hS2, hS1, hS0, single, Function.update, a, r, b])
      (by simp [hS4, hS3, hS2, hS1, hS0, single, Function.update, a, r, b]) (by simp [r, b])
    rw [e0] at this
    refine exec_eq this rfl ?_
    funext k
    rcases k with k | k | k
    · have hik : single i1 x k = single i1 x k := rfl
      by_cases hko : k = o1
      · subst hko
        simp [hT, hS4, hS3, hS2, single, Function.update, a, r, b]
      · by_cases hki : k = i1
        · subst hki
          simp [hT, hS4, hS3, hS2, hS1, hS0, single, Function.update, a, r, b, hko]
        · simp [hT, hS4, hS3, hS2, hS1, hS0, single, Function.update, a, r, b, hko, hki]
    · by_cases hko : k = o2
      · subst hko
        simp [hT, single, Function.update, a, r, b]
      · by_cases hki : k = i2
        · subst hki
          simp [hT, hS4, single, Function.update, a, r, b, hko]
        · simp [hT, hS4, hS3, hS2, hS1, hS0, single, Function.update, a, r, b, hko, hki]
    · fin_cases k <;> simp [hT, hS4, hS3, hS2, hS1, hS0, single, Function.update, a, r, b]
  set U : St (K1 ⊕ K2 ⊕ Fin 3) := Function.update (single (r 1) (f x).reverse) (r 2) (g x)
    with hU
  have s6 : Exec (mv (a o1) (r 1)) T (3 * (f x).length + 1) U := by
    have e0 : T (a o1) = f x := by simp [hT, single, Function.update, a, r]
    have e1' : T (r 1) = [] := by simp [hT, single, Function.update, a, r]
    have := mv_exec (a o1) (r 1) (by simp [r, a]) T
    rw [e0, e1', List.append_nil] at this
    refine exec_eq this rfl ?_
    funext k
    rcases k with k | k | k
    · by_cases hko : k = o1
      · subst hko; simp [hU, hT, single, Function.update, a, r]
      · simp [hU, hT, single, Function.update, a, r, hko]
    · simp [hU, hT, single, Function.update, a, r]
    · fin_cases k <;> simp [hU, hT, single, Function.update, a, r]
  have eU2 : U (r 2) = g x := by simp [hU]
  have s7 : Exec (.push (r 2) (fun _ => false)) U 1 (Function.update U (r 2) (false :: g x)) := by
    have := Exec.push U (r 2) (fun _ => false)
    rwa [eU2] at this
  have s8 : Exec (.push (r 2) (fun _ => false)) (Function.update U (r 2) (false :: g x)) 1
      (Function.update U (r 2) (false :: false :: g x)) := by
    have := Exec.push (Function.update U (r 2) (false :: g x)) (r 2) (fun _ => false)
    refine exec_eq this rfl ?_
    simp
  have s9 : Exec (encLoop (r 1) (r 2)) (Function.update U (r 2) (false :: false :: g x))
      (4 * (f x).length + 1) (single (r 2) (enc (f x) ++ g x)) := by
    have e0 : Function.update U (r 2) (false :: false :: g x) (r 1) = (f x).reverse := by
      simp [hU, single, Function.update, r]
    have := encLoop_exec (r 1) (r 2) (by simp [r]) _ _ e0
    rw [Function.update_self, List.reverse_reverse, List.length_reverse] at this
    refine exec_eq this rfl ?_
    have e : (f x).flatMap (fun b => [true, b]) ++ false :: false :: g x = enc (f x) ++ g x := by
      simp [enc]
    rw [e]
    funext k
    rcases k with k | k | k
    · simp [hU, single, Function.update, r]
    · simp [hU, single, Function.update, r]
    · fin_cases k <;> simp [hU, single, Function.update, r]
  refine ⟨_, ?_, Exec.seq s1 (Exec.seq s2 (Exec.seq s3 (Exec.seq s4 (Exec.seq s5 (Exec.seq s6
    (Exec.seq s7 (Exec.seq s8 s9)))))))⟩
  have := hpl x
  have := hql x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- bounded iteration: the input is `enc n ++ s`, and `g` is applied `|n|` times to `s` -/
theorem loop_run {g : List Bool → List Bool} (hg : PF g) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (c : Code K) (i o : K) (Q : Polynomial ℕ),
      i ≠ o ∧ ∀ (x : List Bool) (B : ℕ),
        (∀ k, k ≤ (dec x).1.length → (g^[k] (dec x).2).length ≤ B) →
        ∃ t ≤ Q.eval (x.length + B),
          Exec c (single i x) t (single o (g^[(dec x).1.length] (dec x).2)) := by
  obtain ⟨gl, hgl⟩ := hg.len
  obtain ⟨Kg, _, _, c, ig, og, q, hio, h⟩ := hg
  let a : Kg → Kg ⊕ Fin 4 := Sum.inl
  let r : Fin 4 → Kg ⊕ Fin 4 := fun k => Sum.inr k
  have ha : Function.Injective a := Sum.inl_injective
  let body : Code (Kg ⊕ Fin 4) :=
    .seq (.pop (r 1)) (.seq (c.map a) (mv2 (a og) (r 2) (a ig)))
  let P : Kg ⊕ Fin 4 → Kg ⊕ Fin 4 := id
  refine ⟨Kg ⊕ Fin 4, inferInstance, inferInstance,
    .seq (decode (r 0) (r 1)) (.seq (mv2 (r 0) (r 2) (a ig))
      (.seq (.wh (fun v => (v (r 1)).isSome) body) (mv2 (a ig) (r 2) (r 3)))), r 0, r 3,
    Polynomial.C 20 * Polynomial.X + (Polynomial.X + Polynomial.C 2) *
      (q + Polynomial.C 6 * gl + Polynomial.C 6) + Polynomial.C 6 * Polynomial.X
      + Polynomial.C 30, by simp [r], fun x B hp => ?_⟩
  have hlen : ∀ x, (dec x).1.length + (dec x).2.length ≤ x.length + 1 := by
    intro x
    induction x using dec.induct <;> simp [dec] <;> omega
  have hx := hlen x
  set n := (dec x).1 with hn
  set s := (dec x).2 with hs
  set S0 : St (Kg ⊕ Fin 4) := single (r 0) x with hS0
  obtain ⟨t0, ht0, s0⟩ := decode_exec (r 0) (r 1) (by simp [r]) x S0 (by simp [hS0])
  rw [show S0 (r 1) = [] from single_ne (by simp [r]) _, List.append_nil, ← hn, ← hs] at s0
  set S1 := Function.update (Function.update S0 (r 0) s) (r 1) n.reverse with hS1
  -- the loop state: counter `l`, current value `y`
  let L : List Bool → List Bool → St (Kg ⊕ Fin 4) := fun l y =>
    Function.update (single (r 1) l) (a ig) y
  have s1 : Exec (mv2 (r 0) (r 2) (a ig)) S1 (6 * s.length + 2) (L n.reverse s) := by
    have e0 : S1 (r 0) = s := by simp [hS1, Function.update, r]
    have := mv2_exec (r 0) (r 2) (a ig) (by simp [r]) (by simp [r, a]) S1
      (by simp [hS1, hS0, single, Function.update, r])
      (by simp [hS1, hS0, single, Function.update, r, a]) (by simp [r, a])
    rw [e0] at this
    refine exec_eq this rfl ?_
    funext k
    rcases k with k | k
    · by_cases hk : k = ig
      · subst hk; simp [L, a]
      · simp [L, hS1, hS0, single, Function.update, r, a, hk]
    · fin_cases k <;> simp [L, hS1, hS0, single, Function.update, r, a]
  set W := q.eval B + 6 * gl.eval B + 3 with hW
  have step : ∀ (b : Bool) (l y : List Bool), y.length ≤ B →
      ∃ t ≤ W, Exec body (L (b :: l) y) t (L l (g y)) := by
    intro b l y hy
    obtain ⟨t, ht, e⟩ := h y
    have p1 : Exec (.pop (r 1)) (L (b :: l) y) 1 (L l y) := by
      have := Exec.pop (L (b :: l) y) (r 1)
      have e0 : L (b :: l) y (r 1) = b :: l := by simp [L, single, Function.update, r, a]
      rw [e0] at this
      refine exec_eq this rfl ?_
      funext k
      rcases k with k | k
      · by_cases hk : k = ig
        · subst hk; simp [L, a, r]
        · simp [L, single, Function.update, r, a, hk]
      · fin_cases k <;> simp [L, single, Function.update, r, a]
    have p2 : Exec (c.map a) (L l y) t
        (Function.update (Function.update (L l y) (a ig) []) (a og) (g y)) := by
      refine call_single a ha e hio (L l y) (fun k => ?_)
      by_cases hk : k = ig
      · subst hk; simp [L]
      · rw [single_ne hk]
        simp only [L, Function.update_of_ne (ha.ne hk)]
        exact single_ne (by simp [a, r]) _
    set V := Function.update (Function.update (L l y) (a ig) []) (a og) (g y) with hV
    have p3 : Exec (mv2 (a og) (r 2) (a ig)) V (6 * (g y).length + 2) (L l (g y)) := by
      have e0 : V (a og) = g y := by simp [hV]
      have := mv2_exec (a og) (r 2) (a ig) (by simp [a, r]) (by simp [a, r]) V
        (by simp [hV, L, single, Function.update, r, a])
        (by simp [hV, Function.update, a, hio]) (ha.ne hio.symm)
      rw [e0] at this
      refine exec_eq this rfl ?_
      funext k
      rcases k with k | k
      · by_cases hk : k = ig
        · subst hk; simp [L, a]
        · by_cases hko : k = og
          · subst hko
            simp [L, single, Function.update, r, a, hk]
          · simp [hV, L, single, Function.update, r, a, hk, hko]
      · fin_cases k <;> simp [hV, L, single, Function.update, r, a]
    refine ⟨1 + (t + (6 * (g y).length + 2)), ?_, Exec.seq p1 (Exec.seq p2 p3)⟩
    have h1 := le_trans ht (poly_mono q hy)
    have h2 := le_trans (hgl y) (poly_mono gl hy)
    omega
  have loop : ∀ (l y : List Bool), (∀ k ≤ l.length, (g^[k] y).length ≤ B) →
      ∃ t ≤ l.length * (W + 1) + 1,
        Exec (.wh (fun v => (v (r 1)).isSome) body) (L l y) t (L [] (g^[l.length] y)) := by
    intro l
    induction l with
    | nil =>
      intro y _
      exact ⟨1, by simp, Exec.wh_false (by simp [tops, L, single, Function.update, r, a])⟩
    | cons b l ih =>
      intro y hy
      obtain ⟨t, ht, e⟩ := step b l y (by simpa using hy 0 (Nat.zero_le _))
      obtain ⟨u, hu, e'⟩ := ih (g y) (fun k hk => by
        rw [← Function.iterate_succ_apply]
        exact hy (k + 1) (by simpa using hk))
      refine ⟨t + u + 1, ?_, Exec.wh_true (by simp [tops, L, single, Function.update, r, a]) e e'⟩
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨u, hu, s2⟩ := loop n.reverse s (fun k hk => hp k (by simpa using hk))
  rw [List.length_reverse] at hu s2
  set y := g^[n.length] s with hy
  have hyB : y.length ≤ B := hp _ le_rfl
  have s3 : Exec (mv2 (a ig) (r 2) (r 3)) (L [] y) (6 * y.length + 2) (single (r 3) y) := by
    have e0 : L [] y (a ig) = y := by simp [L]
    have := mv2_exec (a ig) (r 2) (r 3) (by simp [a, r]) (by simp [r]) (L [] y)
      (by simp [L, single, Function.update, r, a])
      (by simp [L, single, Function.update, r, a]) (by simp [a, r])
    rw [e0] at this
    refine exec_eq this rfl ?_
    funext k
    rcases k with k | k
    · by_cases hk : k = ig
      · subst hk; simp [single, Function.update, a, r]
      · simp [L, single, Function.update, r, a, hk]
    · fin_cases k <;> simp [L, single, Function.update, r, a]
  refine ⟨_, ?_, Exec.seq s0 (Exec.seq s1 (Exec.seq s2 s3))⟩
  have h1 : n.length * (W + 1) ≤ (x.length + B + 2) *
      (q.eval (x.length + B) + 6 * gl.eval (x.length + B) + 6) := by
    have e1 := poly_mono q (show B ≤ x.length + B by omega)
    have e2 := poly_mono gl (show B ≤ x.length + B by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem pf_loop {g h : List Bool → List Bool} (hg : PF g) (hh : PF h) (p : Polynomial ℕ)
    (hp : ∀ x k, k ≤ (dec (h x)).1.length → (g^[k] (dec (h x)).2).length ≤ p.eval x.length) :
    PF (fun x => g^[(dec (h x)).1.length] (dec (h x)).2) := by
  obtain ⟨hl, hhl⟩ := hh.len
  obtain ⟨K1, _, _, c1, i1, o1, p1, h1io, h1⟩ := hh
  obtain ⟨K2, _, _, c2, i2, o2, p2, h2io, h2⟩ := loop_run hg
  let a : K1 → K1 ⊕ K2 ⊕ Unit := Sum.inl
  let b : K2 → K1 ⊕ K2 ⊕ Unit := fun k => Sum.inr (Sum.inl k)
  let tmp : K1 ⊕ K2 ⊕ Unit := Sum.inr (Sum.inr ())
  have ha : Function.Injective a := Sum.inl_injective
  have hb : Function.Injective b := Sum.inr_injective.comp Sum.inl_injective
  refine ⟨K1 ⊕ K2 ⊕ Unit, inferInstance, inferInstance,
    .seq (c1.map a) (.seq (mv2 (a o1) tmp (b i2)) (c2.map b)), a i1, b o2,
    p1 + Polynomial.C 6 * hl + Polynomial.C 2 + p2.comp (hl + p), by simp [a, b], fun x => ?_⟩
  obtain ⟨t1, ht1, e1⟩ := h1 x
  obtain ⟨t2, ht2, e2⟩ := h2 (h x) (p.eval x.length) (fun k hk => hp x k hk)
  have s1 : Exec (c1.map a) (single (a i1) x) t1 (single (a o1) (h x)) := by
    refine exec_eq (call a ha e1 h1io _ (fun k => ?_)) rfl ?_
    · by_cases hk : k = i1
      · subst hk; simp
      · rw [single_ne hk, single_ne (ha.ne hk)]
    · rw [single_update]
      unfold single
      congr 1
      funext l
      by_cases hl : l = a i1
      · subst hl; simp
      · rw [Function.update_of_ne hl]
  have s2 : Exec (mv2 (a o1) tmp (b i2)) (single (a o1) (h x)) (6 * (h x).length + 2)
      (single (b i2) (h x)) := by
    have := mv2_exec (a o1) tmp (b i2) (by simp [a, tmp]) (by simp [b, tmp])
      (single (a o1) (h x)) (single_ne (by simp [a, tmp]) _) (single_ne (by simp [a, b]) _)
      (by simp [a, b])
    rw [single_same, single_update] at this
    refine exec_eq this rfl ?_
    unfold single
    congr 1
    funext l
    by_cases hl : l = a o1
    · subst hl; simp
    · rw [Function.update_of_ne hl]
  have s3 : Exec (c2.map b) (single (b i2) (h x)) t2
      (single (b o2) (g^[(dec (h x)).1.length] (dec (h x)).2)) := by
    refine exec_eq (call b hb e2 h2io _ (fun k => ?_)) rfl ?_
    · by_cases hk : k = i2
      · subst hk; simp
      · rw [single_ne hk, single_ne (hb.ne hk)]
    · rw [single_update]
      unfold single
      congr 1
      funext l
      by_cases hl : l = b i2
      · subst hl; simp
      · rw [Function.update_of_ne hl]
  refine ⟨_, ?_, Exec.seq s1 (Exec.seq s2 s3)⟩
  have := hhl x
  have := poly_mono p2 (show (h x).length + p.eval x.length ≤ hl.eval x.length + p.eval x.length
    by have := hhl x; omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  omega

/-! ## The bridge to `PolyTimeOn` -/

def tupl (l : List (List Bool)) : List Bool := l.flatMap enc

def sym2 (s : Option Bool) : List Bool := [s.isSome, s.getD false]

lemma tupl_eq (l : List (List Bool)) (hl : l ≠ []) :
    tupl l = (tupleEnc l ++ [none]).flatMap sym2 := by
  have hu : ∀ u : List Bool, (u.map some ++ [none]).flatMap sym2 = enc u := by
    intro u
    rw [List.flatMap_append, List.flatMap_map]
    rfl
  induction l with
  | nil => exact absurd rfl hl
  | cons u l ih =>
    cases l with
    | nil =>
      have : tupleEnc [u] = u.map some := by simp [tupleEnc, List.intercalate]
      rw [this, hu]
      simp [tupl]
    | cons v l =>
      have : tupleEnc (u :: v :: l) = (u.map some ++ [none]) ++ tupleEnc (v :: l) := by
        simp [tupleEnc, List.intercalate]
      rw [this, List.append_assoc, List.flatMap_append, hu, ← ih (by simp)]
      simp [tupl]

lemma poly_le_pow (q : Polynomial ℕ) (n : ℕ) : q.eval n ≤ (n + 2) ^ (q.natDegree + q.eval 1) := by
  have h1 : q.eval n ≤ q.eval 1 * (n + 2) ^ q.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [one_pow, mul_one]
    refine Nat.mul_le_mul_left _ ?_
    refine le_trans (Nat.pow_le_pow_left (by omega) i) (Nat.pow_le_pow_right (by omega) ?_)
    rw [Finset.mem_range] at hi
    omega
  have h2 : q.eval 1 ≤ (n + 2) ^ q.eval 1 :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.add_comm q.natDegree, pow_add]
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- A `PF` function of the tuple code of the arguments is polynomial-time computable. -/
theorem polyTime_of_pf {ι : Type*} (inp : ι → List (List Bool)) (out : ι → List Bool)
    {f : List Bool → List Bool} (hf : PF f) (hne : ∀ i, inp i ≠ [])
    (hval : ∀ i, f (tupl (inp i)) = out i) : PolyTimeOn inp out := by
  obtain ⟨K, _, _, c, i, o, p, hio, h⟩ := hf
  let a : K → K ⊕ Fin 5 := Sum.inl
  let r : Fin 5 → K ⊕ Fin 5 := fun k => Sum.inr k
  have ha : Function.Injective a := Sum.inl_injective
  let body : Code (K ⊕ Fin 5) :=
    .seq (.push (r 2) (fun v => (v (r 1)).getD false))
      (.seq (.push (r 2) (fun v => (v (r 0)).getD false)) (.seq (.pop (r 0)) (.pop (r 1))))
  let code : Code (K ⊕ Fin 5) :=
    .seq (.push (r 2) (fun _ => false)) (.seq (.push (r 2) (fun _ => false))
      (.seq (.wh (fun v => (v (r 0)).isSome) body) (.seq (mv2 (r 2) (r 4) (a i))
        (.seq (c.map a) (mv (a o) (r 3))))))
  obtain ⟨M, hM⟩ := compile code (r 0) (r 1) (r 3) (by simp [r])
  -- running time of the program
  have main : ∀ w : List (Option Bool), ∃ t s',
      t ≤ 20 * w.length + p.eval (2 * w.length + 2) + 20
        + 20 * (p.eval (2 * w.length + 2)) + 20 ∧
      Exec code (inStacks (r 0) (r 1) w) t s' ∧
      (s' (r 3)).reverse = f ((w ++ [none]).flatMap sym2) := by
    intro w
    let L : List Bool → List Bool → List Bool → St (K ⊕ Fin 5) := fun d b x =>
      Function.update (Function.update (single (r 2) x) (r 0) d) (r 1) b
    have e0 : inStacks (r 0) (r 1) w
        = L (w.map Option.isSome).reverse (w.map (fun x => x.getD false)).reverse [] := by
      unfold inStacks
      have : single (r 2) ([] : List Bool) = fun _ => [] := by
        unfold single
        exact Function.update_eq_self (r 2) (fun _ => ([] : List Bool))
      simp only [L, this]
    have push2 : ∀ (d b x : List Bool) (f : Tops (K ⊕ Fin 5) → Bool),
        Exec (.push (r 2) f) (L d b x) 1 (L d b (f (tops (L d b x)) :: x)) := by
      intro d b x f
      have := Exec.push (L d b x) (r 2) f
      have e : L d b x (r 2) = x := by simp [L, single, Function.update, r]
      rw [e] at this
      refine exec_eq this rfl ?_
      funext k
      rcases k with k | k
      · simp [L, single, Function.update, r]
      · fin_cases k <;> simp [L, single, Function.update, r]
    have pop0 : ∀ (d b x : List Bool), Exec (.pop (r 0)) (L d b x) 1 (L d.tail b x) := by
      intro d b x
      have := Exec.pop (L d b x) (r 0)
      have e : L d b x (r 0) = d := by simp [L, Function.update, r]
      rw [e] at this
      refine exec_eq this rfl ?_
      funext k
      rcases k with k | k
      · simp [L, single, Function.update, r]
      · fin_cases k <;> simp [L, single, Function.update, r]
    have pop1 : ∀ (d b x : List Bool), Exec (.pop (r 1)) (L d b x) 1 (L d b.tail x) := by
      intro d b x
      have := Exec.pop (L d b x) (r 1)
      have e : L d b x (r 1) = b := by simp [L, r]
      rw [e] at this
      refine exec_eq this rfl ?_
      funext k
      rcases k with k | k
      · simp [L, single, Function.update, r]
      · fin_cases k <;> simp [L, single, Function.update, r]
    have loop : ∀ (u : List (Option Bool)) (x : List Bool),
        Exec (.wh (fun v => (v (r 0)).isSome) body)
          (L (u.map Option.isSome) (u.map (fun x => x.getD false)) x) (5 * u.length + 1)
          (L [] [] (u.reverse.flatMap sym2 ++ x)) := by
      intro u
      induction u with
      | nil =>
        intro x
        exact Exec.wh_false (by simp [tops, L, Function.update, r])
      | cons s u ih =>
        intro x
        set d := (s :: u).map Option.isSome with hd
        set b := (s :: u).map (fun x => x.getD false) with hb
        have b1 := push2 d b x (fun v => (v (r 1)).getD false)
        have e1 : (tops (L d b x) (r 1)).getD false = s.getD false := by
          simp [tops, L, hb]
        rw [e1] at b1
        have b2 := push2 d b (s.getD false :: x) (fun v => (v (r 0)).getD false)
        have e2 : (tops (L d b (s.getD false :: x)) (r 0)).getD false = s.isSome := by
          simp [tops, L, hd, Function.update, r]
        rw [e2] at b2
        have b3 := pop0 d b (s.isSome :: s.getD false :: x)
        have b4 := pop1 d.tail b (s.isSome :: s.getD false :: x)
        have hbody := Exec.seq b1 (Exec.seq b2 (Exec.seq b3 b4))
        have := Exec.wh_true (p := fun v => (v (r 0)).isSome)
          (by simp [tops, L, Function.update, r, hd]) hbody (ih (s.isSome :: s.getD false :: x))
        refine exec_eq this (by simp; omega) ?_
        simp [sym2]
    set X := (w ++ [none]).flatMap sym2 with hX
    have hXlen : X.length = 2 * w.length + 2 := by
      have : ∀ u : List (Option Bool), (u.flatMap sym2).length = 2 * u.length := by
        intro u
        induction u with
        | nil => rfl
        | cons s u ih => rw [List.flatMap_cons, List.length_append, ih]; simp [sym2]; omega
      rw [hX, this]
      simp
      omega
    set d0 := (w.map Option.isSome).reverse with hd0
    set b0 := (w.map (fun x => x.getD false)).reverse with hb0
    have a1 := push2 d0 b0 [] (fun _ => false)
    have a2 := push2 d0 b0 [false] (fun _ => false)
    have a3 := loop w.reverse [false, false]
    rw [List.map_reverse, List.map_reverse, ← hd0, ← hb0, List.length_reverse,
      List.reverse_reverse] at a3
    have eX : w.flatMap sym2 ++ [false, false] = X := by
      rw [hX, List.flatMap_append]
      rfl
    rw [eX] at a3
    have a4 : Exec (mv2 (r 2) (r 4) (a i)) (L [] [] X) (6 * X.length + 2) (single (a i) X) := by
      have e : L [] [] X (r 2) = X := by simp [L, single, Function.update, r]
      have := mv2_exec (r 2) (r 4) (a i) (by simp [r]) (by simp [r, a]) (L [] [] X)
        (by simp [L, single, Function.update, r]) (by simp [L, single, Function.update, r, a])
        (by simp [r, a])
      rw [e] at this
      refine exec_eq this rfl ?_
      funext k
      rcases k with k | k
      · by_cases hk : k = i
        · subst hk; simp [a]
        · simp [L, single, Function.update, r, a, hk]
      · fin_cases k <;> simp [L, single, Function.update, r, a]
    obtain ⟨t, ht, e⟩ := h X
    have a5 : Exec (c.map a) (single (a i) X) t (single (a o) (f X)) := by
      refine exec_eq (call_single a ha e hio _ (fun k => ?_)) rfl ?_
      · by_cases hk : k = i
        · subst hk; simp
        · rw [single_ne hk, single_ne (ha.ne hk)]
      · rw [single_update]
        unfold single
        congr 1
        funext l
        by_cases hl : l = a i
        · subst hl; simp
        · rw [Function.update_of_ne hl]
    have a6 : Exec (mv (a o) (r 3)) (single (a o) (f X)) (3 * (f X).length + 1)
        (single (r 3) (f X).reverse) := by
      have := mv_exec (a o) (r 3) (by simp [a, r]) (single (a o) (f X))
      rw [single_same, single_ne (by simp [a, r]), List.append_nil, single_update] at this
      refine exec_eq this rfl ?_
      unfold single
      congr 1
      funext l
      by_cases hl : l = a o
      · subst hl; simp
      · rw [Function.update_of_ne hl]
    have hfl : (f X).length ≤ p.eval (2 * w.length + 2) := by
      have := exec_len e o
      rw [single_same, single_ne hio.symm] at this
      rw [hXlen] at ht
      simp only [List.length_nil, Nat.zero_add] at this
      omega
    rw [hXlen] at ht a4
    rw [e0]
    refine ⟨_, _, ?_, Exec.seq a1 (Exec.seq a2 (Exec.seq a3 (Exec.seq a4 (Exec.seq a5 a6)))), ?_⟩
    · omega
    · rw [single_same, List.reverse_reverse]
  -- a polynomial bound
  set P : Polynomial ℕ := p.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) with hP
  set R : Polynomial ℕ := Polynomial.C 20 *
    (Polynomial.C 21 * Polynomial.X + Polynomial.C 21 * P + Polynomial.C 42) ^ 2 with hR
  refine ⟨R.natDegree + R.eval 1, M, fun j => ?_⟩
  set w := tupleEnc (inp j) with hw
  obtain ⟨t, s', ht, hex, hout⟩ := main w
  have hT : 20 * (w.length + t + 2) ^ 2 ≤ (w.length + 2) ^ (R.natDegree + R.eval 1) := by
    refine le_trans ?_ (poly_le_pow R w.length)
    have eP : P.eval w.length = p.eval (2 * w.length + 2) := by
      simp [hP]
    have eR : R.eval w.length
        = 20 * (21 * w.length + 21 * p.eval (2 * w.length + 2) + 42) ^ 2 := by
      simp [hR, eP]
    rw [eR]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨h1, h2⟩ := hM w t s' hex _ hT
  refine ⟨h1, ?_⟩
  rw [h2, hout, ← hval j, tupl_eq _ (hne j)]

end Dev.TM
end NearOptOWF
end

section
/-!
# Typed polynomial-time functions: `Fp f` for `f` between encodable types
-/

namespace NearOptOWF
namespace Dev.TM

/-- raw bit strings, coded by themselves -/
def Raw := List Bool

/-- view a bit string as raw -/
def raw (x : List Bool) : Raw := x
def unraw (x : Raw) : List Bool := x

class Cd (α : Type) where
  cd : α → List Bool
  dc : List Bool → α
  dc_cd : ∀ a, dc (cd a) = a
  norm : PF (fun x => cd (dc x))

export Cd (cd dc dc_cd)

def sz {α : Type} [Cd α] (a : α) : ℕ := (cd a).length

def Fp {α β : Type} [Cd α] [Cd β] (f : α → β) : Prop := PF (fun x => cd (f (dc x)))

lemma dec_enc (a b : List Bool) : dec (enc a ++ b) = (a, b) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have e : enc (x :: a) ++ b = true :: x :: (enc a ++ b) := by simp [enc]
    rw [e, dec, ih]

lemma enc_length (a : List Bool) : (enc a).length = 2 * a.length + 2 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have e : enc (x :: a) = true :: x :: enc a := by simp [enc]
    rw [e]
    simp [ih]
    omega

lemma dec_length (x : List Bool) : (dec x).1.length + (dec x).2.length ≤ x.length + 1 := by
  induction x using dec.induct <;> simp [dec] <;> omega

lemma dec_snd_lt (x : List Bool) (hx : x ≠ []) : (dec x).2.length < x.length := by
  induction x using dec.induct with
  | case1 => exact absurd rfl hx
  | case2 l => simp [dec] <;> omega
  | case3 => simp [dec]
  | case4 b l ih =>
    simp only [dec, List.length_cons]
    by_cases h : l = []
    · subst h; simp [dec]
    · have := ih h
      omega

/-! ## Base instances -/

instance : Cd Raw where
  cd := fun x => x
  dc := fun x => x
  dc_cd := fun _ => rfl
  norm := pf_id

instance : Cd Bool where
  cd := fun b => if b then [true] else []
  dc := fun x => decide (x.head? = some true)
  dc_cd := fun b => by cases b <;> rfl
  norm := pf_headTrue.congr (fun x => by
    by_cases h : x.head? = some true <;> simp [h])

instance : Cd Unit where
  cd := fun _ => []
  dc := fun _ => ()
  dc_cd := fun _ => rfl
  norm := pf_const []

lemma pf_unary : PF (fun x => List.replicate x.length true) := by
  have hh : PF (fun x => enc x ++ ([] : List Bool)) := pf_pair pf_id (pf_const [])
  have step : ∀ (k : ℕ) (y : List Bool), (fun z => true :: z)^[k] y = List.replicate k true ++ y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply, ih, List.replicate_succ']
      simp
  have := pf_loop (pf_cons true) hh Polynomial.X (fun x k hk => by
    rw [dec_enc] at hk ⊢
    simp only [step, List.append_nil, List.length_replicate, Polynomial.eval_X]
    exact hk)
  refine this.congr (fun x => ?_)
  rw [dec_enc, step, List.append_nil]

instance : Cd ℕ where
  cd := fun n => List.replicate n true
  dc := fun x => x.length
  dc_cd := fun n => by simp
  norm := pf_unary

instance {α β : Type} [Cd α] [Cd β] : Cd (α × β) where
  cd := fun p => enc (cd p.1) ++ cd p.2
  dc := fun x => (dc (dec x).1, dc (dec x).2)
  dc_cd := fun p => by simp [dec_enc, dc_cd]
  norm := pf_pair (pf_comp (Cd.norm (α := α)) pf_fst) (pf_comp (Cd.norm (α := β)) pf_snd)

/-! ## Core closure properties -/

section Core
variable {α β γ δ : Type} [Cd α] [Cd β] [Cd γ] [Cd δ]

lemma sz_norm : ∃ q : Polynomial ℕ, ∀ x, sz (dc x : α) ≤ q.eval x.length :=
  (Cd.norm (α := α)).len

lemma Fp.len {f : α → β} (hf : Fp f) : ∃ p : Polynomial ℕ, ∀ a, sz (f a) ≤ p.eval (sz a) := by
  obtain ⟨p, hp⟩ := PF.len hf
  refine ⟨p, fun a => ?_⟩
  have := hp (cd a)
  rwa [dc_cd] at this

lemma Fp.congr {f g : α → β} (hf : Fp f) (h : ∀ a, f a = g a) : Fp g := (funext h : f = g) ▸ hf

lemma fp_id : Fp (fun a : α => a) := Cd.norm

lemma fp_comp {g : β → γ} {f : α → β} (hg : Fp g) (hf : Fp f) : Fp (fun a => g (f a)) :=
  (pf_comp hg hf).congr (fun x => by rw [dc_cd])

lemma fp_const (b : β) : Fp (fun _ : α => b) := pf_const (cd b)

lemma fp_pair {f : α → β} {g : α → γ} (hf : Fp f) (hg : Fp g) : Fp (fun a => (f a, g a)) :=
  pf_pair hf hg

lemma fp_fst : Fp (fun p : α × β => p.1) :=
  (pf_comp (Cd.norm (α := α)) pf_fst).congr (fun _ => rfl)

lemma fp_snd : Fp (fun p : α × β => p.2) :=
  (pf_comp (Cd.norm (α := β)) pf_snd).congr (fun _ => rfl)

lemma Fp.fst {f : α → β × γ} (hf : Fp f) : Fp (fun a => (f a).1) := fp_comp fp_fst hf
lemma Fp.snd {f : α → β × γ} (hf : Fp f) : Fp (fun a => (f a).2) := fp_comp fp_snd hf

/-- bounded iteration -/
lemma fp_iter {n : α → ℕ} {s : α → β} {g : β → β} (hn : Fp n) (hs : Fp s) (hg : Fp g)
    (p : Polynomial ℕ) (hp : ∀ a k, k ≤ n a → sz (g^[k] (s a)) ≤ p.eval (sz a)) :
    Fp (fun a => g^[n a] (s a)) := by
  obtain ⟨q, hq⟩ := sz_norm (α := α)
  have hh : PF (fun x => enc (cd (n (dc x))) ++ cd (s (dc x))) := pf_pair hn hs
  have iter : ∀ (k : ℕ) (b : β), (fun y => cd (g (dc y)))^[k] (cd b) = cd (g^[k] b) := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dc_cd]
      exact ih (g b)
  have len : ∀ m : ℕ, (cd m).length = m := fun m => by
    show (List.replicate m true).length = m
    simp
  have := pf_loop (g := fun y => cd (g (dc y))) hg hh (p.comp q) (fun x k hk => by
    rw [dec_enc] at hk ⊢
    simp only [iter, len] at hk ⊢
    rw [Polynomial.eval_comp]
    exact le_trans (hp _ k hk) (poly_mono p (hq x)))
  refine this.congr (fun x => ?_)
  rw [dec_enc]
  simp only [iter, len]

lemma fp_ite {c : α → Bool} {f g : α → β} (hc : Fp c) (hf : Fp f) (hg : Fp g) :
    Fp (fun a => if c a then f a else g a) := by
  obtain ⟨pf, hpf⟩ := hf.len
  obtain ⟨pg, hpg⟩ := hg.len
  have hn : Fp (fun a => (c a).toNat) := by
    refine PF.congr hc (fun x => ?_)
    show (if c (dc x) then [true] else []) = List.replicate (c (dc x)).toNat true
    cases c (dc x) <;> rfl
  have step : Fp (fun p : β × β => (p.1, p.1)) := fp_pair fp_fst fp_fst
  have := fp_iter hn (fp_pair hf hg) step (Polynomial.C 3 * pf + Polynomial.C 3 * pf + pg
    + Polynomial.C 6) (fun a k hk => by
      have e : ∀ x y : β, sz (x, y) = 2 * sz x + 2 + sz y := by
        intro x y
        show (enc (cd x) ++ cd y).length = _
        rw [List.length_append, enc_length]
        rfl
      have hk1 : k ≤ 1 := le_trans hk (Bool.toNat_le _)
      have h1 := hpf a
      have h2 := hpg a
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk1 with rfl | rfl
      · simp only [Function.iterate_zero, id_eq, e, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C]
        omega
      · simp only [Function.iterate_one, e, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C]
        omega)
  refine (Fp.snd this).congr (fun a => ?_)
  cases c a <;> rfl

end Core

lemma sz_pair {α β : Type} [Cd α] [Cd β] (x : α) (y : β) : sz (x, y) = 2 * sz x + 2 + sz y := by
  show (enc (cd x) ++ cd y).length = _
  rw [List.length_append, enc_length]
  rfl

@[simp] lemma sz_nat (n : ℕ) : sz n = n := by
  show (List.replicate n true).length = n
  simp

lemma sz_bool (b : Bool) : sz b ≤ 1 := by cases b <;> simp [sz, cd]

/-! ## Raw strings, booleans, numbers -/

section Basic
variable {α : Type} [Cd α]

/-- the length of the code of a value -/
lemma fp_sz : Fp (fun a : α => sz a) :=
  (pf_comp pf_unary (Cd.norm (α := α))).congr (fun _ => rfl)

lemma Raw.fp_tail {f : α → Raw} (hf : Fp f) : Fp (fun a => raw (unraw (f a)).tail) :=
  (pf_comp pf_tail hf).congr (fun _ => rfl)

lemma Raw.fp_consC (b : Bool) {f : α → Raw} (hf : Fp f) : Fp (fun a => raw (b :: unraw (f a))) :=
  (pf_comp (pf_cons b) hf).congr (fun _ => rfl)

lemma Raw.fp_head {f : α → Raw} (hf : Fp f) :
    Fp (fun a => decide ((unraw (f a)).head? = some true)) :=
  (pf_comp pf_headTrue hf).congr (fun x => by
    show _ = if decide _ then [true] else []
    simp only [decide_eq_true_iff]
    rfl)

lemma Raw.fp_isEmpty {f : α → Raw} (hf : Fp f) : Fp (fun a => (unraw (f a)).isEmpty) := by
  have key : Fp (fun x : Raw => (unraw x).isEmpty) := by
    have := fp_iter (α := Raw) (β := Bool) (n := fun x => sz x) (s := fun _ => true)
      (g := fun _ => false) fp_sz (fp_const _) (fp_const _) 1 (fun a k _ => by
        simpa using sz_bool _)
    refine this.congr (fun x => ?_)
    show (fun _ => false)^[(unraw x).length] true = (unraw x).isEmpty
    cases unraw x with
    | nil => rfl
    | cons b l => rw [List.length_cons, Function.iterate_succ_apply']; rfl
  exact (fp_comp key hf :)

lemma fp_not {c : α → Bool} (hc : Fp c) : Fp (fun a => !c a) :=
  (fp_ite hc (fp_const false) (fp_const true)).congr (fun a => by cases c a <;> rfl)

lemma fp_and {c d : α → Bool} (hc : Fp c) (hd : Fp d) : Fp (fun a => c a && d a) :=
  (fp_ite hc hd (fp_const false)).congr (fun a => by cases c a <;> rfl)

lemma fp_or {c d : α → Bool} (hc : Fp c) (hd : Fp d) : Fp (fun a => c a || d a) :=
  (fp_ite hc (fp_const true) hd).congr (fun a => by cases c a <;> rfl)

lemma fp_succ {f : α → ℕ} (hf : Fp f) : Fp (fun a => f a + 1) :=
  (pf_comp (pf_cons true) hf).congr (fun _ => rfl)

lemma fp_pred {f : α → ℕ} (hf : Fp f) : Fp (fun a => f a - 1) :=
  (pf_comp pf_tail hf).congr (fun x => by
    show (List.replicate _ true).tail = List.replicate _ true
    rw [List.tail_replicate])

lemma fp_add {f g : α → ℕ} (hf : Fp f) (hg : Fp g) : Fp (fun a => f a + g a) := by
  have key : Fp (fun p : ℕ × ℕ => p.1 + p.2) := by
    have succ_it : ∀ k b : ℕ, (fun n => n + 1)^[k] b = b + k := by
      intro k
      induction k with
      | zero => intro b; rfl
      | succ k ih => intro b; rw [Function.iterate_succ_apply, ih]; omega
    have := fp_iter (α := ℕ × ℕ) (n := fun p => p.2) (s := fun p => p.1) (g := fun n => n + 1)
      fp_snd fp_fst (fp_succ fp_id) Polynomial.X (fun a k hk => by
        rw [succ_it, sz_nat, Polynomial.eval_X, show a = (a.1, a.2) from rfl, sz_pair]
        simp only [sz_nat]
        omega)
    exact this.congr (fun p => succ_it _ _)
  exact fp_comp key (fp_pair hf hg)

lemma fp_sub {f g : α → ℕ} (hf : Fp f) (hg : Fp g) : Fp (fun a => f a - g a) := by
  have key : Fp (fun p : ℕ × ℕ => p.1 - p.2) := by
    have pred_it : ∀ k b : ℕ, (fun n => n - 1)^[k] b = b - k := by
      intro k
      induction k with
      | zero => intro b; rfl
      | succ k ih => intro b; rw [Function.iterate_succ_apply, ih]; omega
    have := fp_iter (α := ℕ × ℕ) (n := fun p => p.2) (s := fun p => p.1) (g := fun n => n - 1)
      fp_snd fp_fst (fp_pred fp_id) Polynomial.X (fun a k hk => by
        rw [pred_it, sz_nat, Polynomial.eval_X, show a = (a.1, a.2) from rfl, sz_pair]
        simp only [sz_nat]
        omega)
    exact this.congr (fun p => pred_it _ _)
  exact fp_comp key (fp_pair hf hg)

lemma fp_mul {f g : α → ℕ} (hf : Fp f) (hg : Fp g) : Fp (fun a => f a * g a) := by
  have key : Fp (fun p : ℕ × ℕ => p.1 * p.2) := by
    set G : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, q.2 + q.1) with hG
    have it : ∀ (k m c : ℕ), G^[k] (m, c) = (m, c + k * m) := by
      intro k
      induction k with
      | zero => intro m c; simp
      | succ k ih =>
        intro m c
        rw [Function.iterate_succ_apply]
        show G^[k] (m, c + m) = _
        rw [ih, Nat.add_mul, Nat.one_mul]
        congr 1
        omega
    have hGfp : Fp G := fp_pair fp_fst (fp_add fp_snd fp_fst)
    have := fp_iter (α := ℕ × ℕ) (n := fun p => p.2) (s := fun p => (p.1, 0)) (g := G)
      fp_snd (fp_pair fp_fst (fp_const 0)) hGfp
      (Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
      (fun a k hk => by
        have e : sz a = 2 * a.1 + 2 + a.2 := by
          rw [show a = (a.1, a.2) from rfl, sz_pair]
          simp only [sz_nat]
        rw [it, sz_pair]
        simp only [sz_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have : k * a.1 ≤ sz a * sz a := Nat.mul_le_mul (by omega) (by omega)
        omega)
    refine (Fp.snd this).congr (fun p => ?_)
    rw [it]
    simp [Nat.mul_comm]
  exact fp_comp key (fp_pair hf hg)

lemma fp_isZero {f : α → ℕ} (hf : Fp f) : Fp (fun a => decide (f a = 0)) := by
  have h : Fp (fun a => raw (cd (f a))) := PF.congr hf (fun _ => rfl)
  refine (Raw.fp_isEmpty h).congr (fun a => ?_)
  show (List.replicate (f a) true).isEmpty = _
  cases f a <;> simp [List.replicate_succ]

lemma fp_le {f g : α → ℕ} (hf : Fp f) (hg : Fp g) : Fp (fun a => decide (f a ≤ g a)) :=
  (fp_isZero (fp_sub hf hg)).congr (fun a => by
    exact decide_eq_decide.2 Nat.sub_eq_zero_iff_le)

lemma fp_lt {f g : α → ℕ} (hf : Fp f) (hg : Fp g) : Fp (fun a => decide (f a < g a)) :=
  (fp_le (fp_succ hf) hg).congr (fun a => decide_eq_decide.2 (by omega))

lemma fp_eqn {f g : α → ℕ} (hf : Fp f) (hg : Fp g) : Fp (fun a => decide (f a = g a)) :=
  (fp_and (fp_le hf hg) (fp_le hg hf)).congr (fun a => by
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 (by omega))

end Basic

/-! ## Lists -/

def lcd {α : Type} [Cd α] (l : List α) : List Bool := l.flatMap (fun a => enc (cd a))

def ldc {α : Type} [Cd α] (x : List Bool) : List α :=
  if h : x = [] then [] else
    have := dec_snd_lt x h
    dc (dec x).1 :: ldc (dec x).2
termination_by x.length

lemma ldc_nil {α : Type} [Cd α] : ldc (α := α) [] = [] := by
  rw [ldc, dif_pos rfl]

lemma ldc_ne {α : Type} [Cd α] (x : List Bool) (h : x ≠ []) :
    ldc (α := α) x = dc (dec x).1 :: ldc (dec x).2 := by
  rw [ldc, dif_neg h]

lemma lcd_cons {α : Type} [Cd α] (a : α) (l : List α) : lcd (a :: l) = enc (cd a) ++ lcd l := rfl

lemma enc_ne (a : List Bool) : enc a ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [enc_length] at this
  simp at this

lemma ldc_lcd {α : Type} [Cd α] (l : List α) : ldc (lcd l) = l := by
  induction l with
  | nil => exact ldc_nil
  | cons a l ih =>
    rw [lcd_cons, ldc_ne _ (by simp [enc_ne]), dec_enc]
    simp only [dc_cd, ih]

/-- reversing the list of (normalised) elements, as a raw-string program -/
lemma pf_lrev (α : Type) [Cd α] : PF (fun x => lcd (ldc (α := α) x).reverse) := by
  have key : Fp (fun x : Raw => raw (lcd (ldc (α := α) (unraw x)).reverse)) := by
    set N : Raw → Raw := fun e => raw (cd (dc (unraw e) : α)) with hN
    have hNf : Fp N := PF.congr (Cd.norm (α := α)) (fun _ => rfl)
    have hdf : Fp (fun r : Raw => raw (dec (unraw r)).1) := PF.congr pf_fst (fun _ => rfl)
    have hds : Fp (fun r : Raw => raw (dec (unraw r)).2) := PF.congr pf_snd (fun _ => rfl)
    -- one step: move the first element of `rest` onto `acc`
    set G : Raw × Raw → Raw × Raw := fun s =>
      if (unraw s.1).isEmpty then s
      else (raw (dec (unraw s.1)).2,
        raw (enc (unraw (N (raw (dec (unraw s.1)).1))) ++ unraw s.2)) with hG
    have hcat : Fp (fun p : Raw × Raw => raw (enc (unraw p.1) ++ unraw p.2)) :=
      PF.congr (pf_pair pf_fst pf_snd) (fun x => rfl)
    have hGf : Fp G := by
      have h1 : Fp (fun s : Raw × Raw => raw (dec (unraw s.1)).2) := (fp_comp hds (fp_fst (α := Raw) (β := Raw)) :)
      have h2 : Fp (fun s : Raw × Raw => raw (dec (unraw s.1)).1) := (fp_comp hdf (fp_fst (α := Raw) (β := Raw)) :)
      have h3 : Fp (fun s : Raw × Raw => N (raw (dec (unraw s.1)).1)) := (fp_comp hNf h2 :)
      have h4 : Fp (fun s : Raw × Raw => raw (enc (unraw (N (raw (dec (unraw s.1)).1)))
          ++ unraw s.2)) := (fp_comp hcat (fp_pair h3 (fp_snd (α := Raw) (β := Raw))) :)
      exact fp_ite (Raw.fp_isEmpty fp_fst) fp_id (fp_pair h1 h4)
    obtain ⟨q, hq⟩ := sz_norm (α := α)
    have inv : ∀ (a : List Bool) (k : ℕ), ∃ (done : List α) (rest : List Bool),
          G^[k] (raw a, raw []) = (raw rest, raw (lcd done)) ∧
          ldc (α := α) a = done.reverse ++ ldc rest ∧ rest.length ≤ a.length - k ∧
          (lcd done).length ≤ k * (2 * q.eval (a.length + 1) + 2) := by
      intro a k
      induction k with
      | zero => exact ⟨[], a, rfl, by simp, by simp, by simp [lcd]⟩
      | succ k ih =>
        obtain ⟨done, rest, e, h1, h2, h3⟩ := ih
        rw [Function.iterate_succ_apply', e]
        by_cases hr : rest.isEmpty
        · refine ⟨done, rest, if_pos hr, h1, ?_, le_trans h3 (Nat.mul_le_mul_right _ (by omega))⟩
          rw [List.isEmpty_iff] at hr
          rw [hr]
          simp
        · have hr' : rest ≠ [] := fun h => hr (by rw [List.isEmpty_iff]; exact h)
          refine ⟨dc (dec rest).1 :: done, (dec rest).2, if_neg hr, ?_, ?_, ?_⟩
          · rw [h1, ldc_ne _ hr']
            simp
          · have := dec_snd_lt _ hr'
            omega
          · rw [lcd_cons, List.length_append, enc_length, Nat.add_mul, Nat.one_mul]
            have h4 : sz (dc (dec rest).1 : α) ≤ q.eval (a.length + 1) := by
              refine le_trans (hq _) (poly_mono q ?_)
              have := dec_length rest
              omega
            unfold sz at h4
            omega
    have := fp_iter (α := Raw) (β := Raw × Raw) (n := fun a => sz a)
      (s := fun a => (a, raw [])) (g := G) fp_sz (fp_pair fp_id (fp_const _)) hGf
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Polynomial.X *
        (Polynomial.C 2 * q.comp (Polynomial.X + 1) + Polynomial.C 2)) (fun a k hk => by
        obtain ⟨done, rest, e, _, h2, h3⟩ := inv (unraw a) k
        change G^[k] (a, raw []) = _ at e
        have ea : sz a = (unraw a).length := rfl
        have er : sz (raw rest) = rest.length := rfl
        have el : sz (raw (lcd done)) = (lcd done).length := rfl
        rw [e, sz_pair, er, el, ea]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_one]
        rw [ea] at hk
        have := Nat.mul_le_mul_right (2 * q.eval ((unraw a).length + 1) + 2) hk
        omega)
    refine (Fp.snd this).congr (fun a => ?_)
    obtain ⟨done, rest, e, h1, h2, _⟩ := inv (unraw a) (sz a)
    change G^[sz a] (a, raw []) = _ at e
    rw [e]
    have : rest = [] := by
      rw [← List.length_eq_zero_iff]
      have : sz a = (unraw a).length := rfl
      omega
    show raw (lcd done) = raw (lcd (ldc (α := α) (unraw a)).reverse)
    rw [h1, this, ldc_nil, List.append_nil, List.reverse_reverse]
  exact PF.congr key (fun _ => rfl)

instance {α : Type} [Cd α] : Cd (List α) where
  cd := lcd
  dc := ldc
  dc_cd := ldc_lcd
  norm := (pf_comp (pf_lrev α) (pf_lrev α)).congr (fun x => by
    rw [ldc_lcd, List.reverse_reverse])

section ListOps
variable {α β γ : Type} [Cd α] [Cd β] [Cd γ]

lemma sz_nil : sz ([] : List β) = 0 := rfl

lemma sz_cons (b : β) (l : List β) : sz (b :: l) = 2 * sz b + 2 + sz l := by
  show (enc (cd b) ++ lcd l).length = _
  rw [List.length_append, enc_length]
  rfl

lemma sz_append (l r : List β) : sz (l ++ r) = sz l + sz r := by
  induction l with
  | nil => simp [sz_nil]
  | cons b l ih => rw [List.cons_append, sz_cons, sz_cons, ih]; omega

lemma sz_reverse (l : List β) : sz l.reverse = sz l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.reverse_cons, sz_append, sz_cons, sz_cons, sz_nil, ih]; omega

lemma length_le_sz (l : List β) : l.length ≤ sz l := by
  induction l with
  | nil => simp
  | cons b l ih => rw [sz_cons, List.length_cons]; omega

lemma sz_mem {l : List β} {b : β} (h : b ∈ l) : sz b ≤ sz l := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    rw [sz_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

lemma sz_take (l : List β) (n : ℕ) : sz (l.take n) ≤ sz l := by
  conv_rhs => rw [← List.take_append_drop n l]
  rw [sz_append]; omega

lemma sz_drop (l : List β) (n : ℕ) : sz (l.drop n) ≤ sz l := by
  conv_rhs => rw [← List.take_append_drop n l]
  rw [sz_append]; omega

lemma fp_cons {f : α → β} {g : α → List β} (hf : Fp f) (hg : Fp g) : Fp (fun a => f a :: g a) :=
  (pf_pair hf hg).congr (fun _ => rfl)

lemma fp_headD {f : α → List β} {d : α → β} (hf : Fp f) (hd : Fp d) :
    Fp (fun a => (f a).headD (d a)) := by
  have h1 : Fp (fun a => raw (cd (f a))) := PF.congr hf (fun _ => rfl)
  have h2 : Fp (fun x : Raw => (dc (dec (unraw x)).1 : β)) :=
    (pf_comp (Cd.norm (α := β)) pf_fst).congr (fun _ => rfl)
  refine (fp_ite (Raw.fp_isEmpty h1) hd (fp_comp h2 h1)).congr (fun a => ?_)
  cases f a with
  | nil => rfl
  | cons b l =>
    have : (unraw (raw (cd (b :: l)))).isEmpty = false := by
      show (enc (cd b) ++ lcd l).isEmpty = false
      simp [enc_ne]
    rw [if_neg (by rw [this]; simp)]
    show dc (dec (enc (cd b) ++ lcd l)).1 = b
    rw [dec_enc, dc_cd]

lemma fp_tail {f : α → List β} (hf : Fp f) : Fp (fun a => (f a).tail) := by
  have h1 : Fp (fun a => raw (cd (f a))) := PF.congr hf (fun _ => rfl)
  have h2 : Fp (fun x : Raw => (ldc (dec (unraw x)).2 : List β)) :=
    (pf_comp (Cd.norm (α := List β)) pf_snd).congr (fun _ => rfl)
  refine (fp_comp h2 h1).congr (fun a => ?_)
  cases f a with
  | nil => exact ldc_nil
  | cons b l =>
    show ldc (dec (enc (cd b) ++ lcd l)).2 = l
    rw [dec_enc, ldc_lcd]

lemma fp_nil_test {f : α → List β} (hf : Fp f) : Fp (fun a => (f a).isEmpty) := by
  have h1 : Fp (fun a => raw (cd (f a))) := PF.congr hf (fun _ => rfl)
  refine (Raw.fp_isEmpty h1).congr (fun a => ?_)
  cases f a with
  | nil => rfl
  | cons b l =>
    show (enc (cd b) ++ lcd l).isEmpty = false
    simp [enc_ne]

/-- left fold, with a polynomial bound on the accumulator -/
lemma fp_foldl {l : α → List γ} {s : α → β} {g : α → β → γ → β} (hl : Fp l) (hs : Fp s)
    (hg : Fp (fun q : α × β × γ => g q.1 q.2.1 q.2.2)) (d : γ) (p : Polynomial ℕ)
    (hp : ∀ a k, sz (((l a).take k).foldl (g a) (s a)) ≤ p.eval (sz a)) :
    Fp (fun a => (l a).foldl (g a) (s a)) := by
  set G : α × β × List γ → α × β × List γ := fun q =>
    if q.2.2.isEmpty then q else (q.1, g q.1 q.2.1 (q.2.2.headD d), q.2.2.tail) with hG
  have hGf : Fp G := by
    have l3 : Fp (fun q : α × β × List γ => q.2.2) := Fp.snd fp_snd
    refine fp_ite (fp_nil_test l3) fp_id (fp_pair fp_fst (fp_pair ?_ (fp_tail l3)))
    exact fp_comp hg (fp_pair fp_fst (fp_pair (Fp.fst fp_snd) (fp_headD l3 (fp_const d))))
  have it : ∀ (a : α) (k : ℕ) (b : β) (r : List γ),
      G^[k] (a, b, r) = (a, (r.take k).foldl (g a) b, r.drop k) := by
    intro a k
    induction k with
    | zero => intro b r; rfl
    | succ k ih =>
      intro b r
      rw [Function.iterate_succ_apply]
      cases r with
      | nil =>
        have : G (a, b, []) = (a, b, []) := rfl
        rw [this, ih]
        simp
      | cons c r =>
        have : G (a, b, c :: r) = (a, g a b c, r) := rfl
        rw [this, ih]
        rfl
  obtain ⟨pl, hpl⟩ := hl.len
  have := fp_iter (α := α) (n := fun a => sz (l a)) (s := fun a => (a, s a, l a)) (g := G)
    (fp_comp fp_sz hl) (fp_pair fp_id (fp_pair hs hl)) hGf
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + Polynomial.C 2 * p + pl) (fun a k _ => by
      rw [it, sz_pair, sz_pair]
      have := sz_drop (l a) k
      have := hpl a
      have := hp a k
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine (Fp.fst (Fp.snd this)).congr (fun a => ?_)
  rw [it]
  show ((l a).take (sz (l a))).foldl (g a) (s a) = _
  rw [List.take_of_length_le (length_le_sz _)]

lemma fp_reverse {f : α → List β} (hf : Fp f) : Fp (fun a => (f a).reverse) := by
  have : Fp (fun l : List β => l.reverse) := (pf_lrev β).congr (fun _ => rfl)
  exact fp_comp this hf

lemma fp_append {f g : α → List β} (hf : Fp f) (hg : Fp g) (d : β) : Fp (fun a => f a ++ g a) := by
  have key : Fp (fun q : List β × List β => q.1.reverse.foldl (fun acc b => b :: acc) q.2) := by
    refine fp_foldl (α := List β × List β) (fp_reverse fp_fst) fp_snd
      (g := fun _ acc b => b :: acc) (fp_cons (Fp.snd fp_snd) (Fp.fst fp_snd)) d
      Polynomial.X (fun a k => ?_)
    have h : ∀ (u acc : List β), u.foldl (fun acc b => b :: acc) acc = u.reverse ++ acc := by
      intro u
      induction u with
      | nil => intro acc; rfl
      | cons c u ih => intro acc; rw [List.foldl_cons, ih]; simp
    rw [h, sz_append, sz_reverse, Polynomial.eval_X,
      show a = (a.1, a.2) from rfl, sz_pair]
    have := sz_take a.1.reverse k
    rw [sz_reverse] at this
    dsimp only
    omega
  refine (fp_comp key (fp_pair hf hg)).congr (fun a => ?_)
  have h : ∀ (u acc : List β), u.foldl (fun acc b => b :: acc) acc = u.reverse ++ acc := by
    intro u
    induction u with
    | nil => intro acc; rfl
    | cons c u ih => intro acc; rw [List.foldl_cons, ih]; simp
  rw [h, List.reverse_reverse]

lemma fp_length {f : α → List β} (hf : Fp f) (d : β) : Fp (fun a => (f a).length) := by
  have h : ∀ (u : List β) (n : ℕ), u.foldl (fun n _ => n + 1) n = n + u.length := by
    intro u
    induction u with
    | nil => intro n; rfl
    | cons c u ih => intro n; rw [List.foldl_cons, ih, List.length_cons]; omega
  have key : Fp (fun l : List β => l.foldl (fun n _ => n + 1) 0) := by
    refine fp_foldl (α := List β) fp_id (fp_const 0) (g := fun _ n _ => n + 1)
      (fp_succ (Fp.fst fp_snd)) d Polynomial.X (fun a k => ?_)
    rw [h, sz_nat, Polynomial.eval_X]
    have := length_le_sz (a.take k)
    have := sz_take a k
    omega
  refine (fp_comp key hf).congr (fun a => ?_)
  rw [h, Nat.zero_add]

/-- `map` with access to the input -/
lemma fp_map {l : α → List γ} {g : α → γ → β} (hl : Fp l)
    (hg : Fp (fun q : α × γ => g q.1 q.2)) (d : γ) : Fp (fun a => (l a).map (g a)) := by
  obtain ⟨pg, hpg⟩ := hg.len
  obtain ⟨pl, hpl⟩ := hl.len
  have h : ∀ (a : α) (u : List γ) (acc : List β),
      u.foldl (fun acc c => g a c :: acc) acc = (u.map (g a)).reverse ++ acc := by
    intro a u
    induction u with
    | nil => intro acc; rfl
    | cons c u ih => intro acc; rw [List.foldl_cons, ih]; simp
  set B : Polynomial ℕ := pg.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + pl) with hB
  have bnd : ∀ (a : α) (u : List γ), (∀ c ∈ u, sz c ≤ pl.eval (sz a)) →
      sz (u.map (g a)) ≤ u.length * (2 * B.eval (sz a) + 2) := by
    intro a u
    induction u with
    | nil => intro _; simp [sz_nil]
    | cons c u ih =>
      intro hu
      rw [List.map_cons, sz_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := ih (fun c hc => hu c (List.mem_cons_of_mem _ hc))
      have h2 : sz (g a c) ≤ B.eval (sz a) := by
        refine le_trans (hpg (a, c)) ?_
        rw [hB, Polynomial.eval_comp]
        refine poly_mono pg ?_
        rw [sz_pair]
        have := hu c (List.mem_cons_self ..)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      omega
  have key : Fp (fun a => (l a).foldl (fun acc c => g a c :: acc) []) := by
    refine fp_foldl (α := α) hl (fp_const []) (g := fun a acc c => g a c :: acc)
      (fp_cons (fp_comp hg (fp_pair fp_fst (Fp.snd fp_snd))) (Fp.fst fp_snd)) d
      (pl * (Polynomial.C 2 * B + Polynomial.C 2)) (fun a k => ?_)
    rw [h, List.append_nil, sz_reverse]
    refine le_trans (bnd a _ (fun c hc => le_trans (sz_mem (List.mem_of_mem_take hc)) (hpl a))) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    refine Nat.mul_le_mul_right _ ?_
    have := length_le_sz ((l a).take k)
    have := sz_take (l a) k
    have := hpl a
    omega
  refine (fp_reverse key).congr (fun a => ?_)
  rw [h, List.append_nil, List.reverse_reverse]

lemma fp_flatten {f : α → List (List β)} (hf : Fp f) (d : β) : Fp (fun a => (f a).flatten) := by
  have h : ∀ (u : List (List β)) (acc : List β), u.foldl (fun acc b => acc ++ b) acc
      = acc ++ u.flatten := by
    intro u
    induction u with
    | nil => intro acc; simp
    | cons c u ih => intro acc; rw [List.foldl_cons, ih]; simp
  have hsz : ∀ u : List (List β), sz u.flatten ≤ sz u := by
    intro u
    induction u with
    | nil => exact Nat.zero_le _
    | cons c u ih => rw [List.flatten_cons, sz_append, sz_cons]; omega
  have key : Fp (fun u : List (List β) => u.foldl (fun acc b => acc ++ b) []) := by
    refine fp_foldl (α := List (List β)) fp_id (fp_const []) (g := fun _ acc b => acc ++ b)
      (fp_append (Fp.fst fp_snd) (Fp.snd fp_snd) d) [] Polynomial.X (fun a k => ?_)
    rw [h, List.nil_append, Polynomial.eval_X]
    exact le_trans (hsz _) (sz_take a k)
  refine (fp_comp key hf).congr (fun a => ?_)
  rw [h, List.nil_append]

lemma fp_drop {f : α → List β} {n : α → ℕ} (hn : Fp n) (hf : Fp f) :
    Fp (fun a => (f a).drop (n a)) := by
  have it : ∀ (k : ℕ) (l : List β), List.tail^[k] l = l.drop k := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih => intro l; rw [Function.iterate_succ_apply, ih, List.drop_tail]
  obtain ⟨pf, hpf⟩ := hf.len
  have := fp_iter hn hf (fp_tail (fp_id (α := List β))) pf (fun a k _ => by
    rw [it]; exact le_trans (sz_drop _ _) (hpf a))
  exact this.congr (fun a => it _ _)

lemma fp_take {f : α → List β} {n : α → ℕ} (hn : Fp n) (hf : Fp f) (d : β) :
    Fp (fun a => (f a).take (n a)) := by
  refine (fp_reverse (fp_drop (fp_sub (fp_length hf d) hn) (fp_reverse hf))).congr (fun a => ?_)
  rw [List.drop_reverse, List.reverse_reverse]
  by_cases h : n a ≤ (f a).length
  · rw [show (f a).length - ((f a).length - n a) = n a by omega]
  · rw [show (f a).length - ((f a).length - n a) = (f a).length by omega,
      List.take_length, List.take_of_length_le (by omega)]

lemma fp_getD {f : α → List β} {n : α → ℕ} (hf : Fp f) (hn : Fp n) (d : β) :
    Fp (fun a => (f a).getD (n a) d) :=
  (fp_headD (fp_drop hn hf) (fp_const d)).congr (fun a => by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD])

lemma fp_replicate {n : α → ℕ} {f : α → β} (hn : Fp n) (hf : Fp f) :
    Fp (fun a => List.replicate (n a) (f a)) := by
  have hr : Fp (fun m : ℕ => List.replicate m ()) := by
    have h : ∀ m : ℕ, sz (List.replicate m ()) = 2 * m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ, sz_cons, ih]; simp [sz, cd]; omega
    have it : ∀ k : ℕ, (fun l => () :: l)^[k] [] = List.replicate k () := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
    have := fp_iter (α := ℕ) (n := fun m => m) (s := fun _ => ([] : List Unit))
      (g := fun l => () :: l) fp_id (fp_const _) (fp_cons (fp_const ()) fp_id)
      (Polynomial.C 2 * Polynomial.X) (fun a k hk => by
        rw [it, h, sz_nat]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
    exact this.congr it
  have := fp_map (g := fun a (_ : Unit) => f a) (fp_comp hr hn) (fp_comp hf fp_fst) ()
  refine this.congr (fun a => ?_)
  simp

end ListOps

end Dev.TM
end NearOptOWF
end

section
/-!
# Running a given polynomial-time `OracleTM` inside the class `Fp`
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM
namespace Dev.TM

/-! ## Finite types -/

/-- code a finite type by the unary index -/
@[reducible] noncomputable def finCd (X : Type) {k : ℕ} (e : X ≃ Fin (k + 1)) : Cd X where
  cd := fun x => cd ((e x : ℕ))
  dc := fun y => e.symm ⟨min (dc y : ℕ) k, by omega⟩
  dc_cd := fun x => by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    show min (dc (cd ((e x : ℕ))) : ℕ) k = _
    rw [dc_cd]
    exact (Nat.min_eq_left (Nat.le_of_lt_succ (e x).2))
  norm := by
    have h : Fp (fun m : ℕ => if decide (m ≤ k) then m else k) :=
      fp_ite (fp_le fp_id (fp_const k)) fp_id (fp_const k)
    refine PF.congr h (fun x => ?_)
    show cd _ = cd ((e (e.symm _) : ℕ))
    rw [Equiv.apply_symm_apply]
    congr 1
    show (if decide ((dc x : ℕ) ≤ k) = true then (dc x : ℕ) else k) = min (dc x : ℕ) k
    simp only [decide_eq_true_eq]
    split <;> omega

section Finite
variable {X β : Type} {k : ℕ} (e : X ≃ Fin (k + 1)) [Cd β]

lemma fp_finIndex : @Fp X ℕ (finCd X e) _ (fun x => (e x : ℕ)) :=
  (finCd X e).norm

/-- every function on a finite type is computable -/
lemma fp_finite (f : X → β) : @Fp X β (finCd X e) _ f := by
  letI := finCd X e
  refine (fp_getD (fp_const (List.ofFn (fun i => f (e.symm i)))) (fp_finIndex e) (f (e.symm 0))).congr
    (fun x => ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using (e x).2),
    Option.getD_some, List.getElem_ofFn]
  simp

lemma sz_fin (x : X) : @sz X (finCd X e) x ≤ k := by
  show (cd ((e x : ℕ))).length ≤ k
  change sz (e x : ℕ) ≤ k
  rw [sz_nat]
  exact Nat.le_of_lt_succ (e x).2

end Finite

/-! ## Raw strings and lists of booleans -/

lemma fp_toList {α : Type} [Cd α] {f : α → Raw} (hf : Fp f) : Fp (fun a => unraw (f a)) := by
  have key : Fp (fun x : Raw => unraw x) := by
    set G : Raw × List Bool → Raw × List Bool := fun s =>
      if (unraw s.1).isEmpty then s
      else (raw (unraw s.1).tail, decide ((unraw s.1).head? = some true) :: s.2) with hG
    have h1 : Fp (fun s : Raw × List Bool => s.1) := fp_fst
    have hGf : Fp G := fp_ite (Raw.fp_isEmpty h1) fp_id
      (fp_pair (Raw.fp_tail h1) (fp_cons (Raw.fp_head h1) fp_snd))
    have inv : ∀ (a : List Bool) (k : ℕ),
        G^[k] (raw a, []) = (raw (a.drop k), (a.take k).reverse) := by
      intro a k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        cases h : a.drop k with
        | nil =>
          have h' : a.length ≤ k := List.drop_eq_nil_iff.1 h
          rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le h',
            List.take_of_length_le (by omega)]
          rfl
        | cons b l =>
          have hk : k < a.length := by
            by_contra hc
            rw [List.drop_eq_nil_of_le (by omega)] at h
            cases h
          have e1 : a.drop (k + 1) = l := by rw [← List.tail_drop, h]; rfl
          have e2 : a.take (k + 1) = a.take k ++ [b] := by
            rw [List.take_add_one]
            have : a[k]? = some b := by rw [← List.head?_drop, h]; rfl
            rw [this]
            rfl
          rw [e1, e2, List.reverse_append]
          show (if (unraw (raw (b :: l))).isEmpty then _ else _) = _
          rw [if_neg (by simp [unraw, raw])]
          cases b <;> rfl
    have := fp_iter (α := Raw) (β := Raw × List Bool) (n := fun a => sz a) (s := fun a => (a, []))
      (g := G) fp_sz (fp_pair fp_id (fp_const _)) hGf
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 2) (fun a k _ => by
        have e := inv (unraw a) k
        change G^[k] (a, []) = _ at e
        rw [e, sz_pair]
        have ea : sz a = (unraw a).length := rfl
        have e1 : sz (raw ((unraw a).drop k)) = ((unraw a).drop k).length := rfl
        have e2 : ∀ l : List Bool, sz l ≤ 4 * l.length := by
          intro l
          induction l with
          | nil => simp [sz_nil]
          | cons b l ih =>
            rw [sz_cons, List.length_cons]
            have := sz_bool b
            omega
        have := e2 ((unraw a).take k).reverse
        simp only [List.length_reverse, List.length_take] at this
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [e1, ea, List.length_drop]
        omega)
    refine (fp_reverse (Fp.snd this)).congr (fun a => ?_)
    have e := inv (unraw a) (sz a)
    change G^[sz a] (a, []) = _ at e
    rw [e, List.reverse_reverse]
    exact List.take_of_length_le le_rfl
  exact (fp_comp key hf :)

lemma fp_ofList {α : Type} [Cd α] {f : α → List Bool} (hf : Fp f) : Fp (fun a => raw (f a)) := by
  have key : Fp (fun l : List Bool => raw l) := by
    have h : ∀ (l : List Bool) (acc : Raw),
        l.foldl (fun acc b => raw (b :: unraw acc)) acc = raw (l.reverse ++ unraw acc) := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons b l ih =>
        intro acc
        rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc]
        rfl
    have step : Fp (fun q : List Bool × Raw × Bool => raw (q.2.2 :: unraw q.2.1)) := by
      have h1 : Fp (fun q : List Bool × Raw × Bool => q.2.1) := Fp.fst fp_snd
      have h2 : Fp (fun q : List Bool × Raw × Bool => q.2.2) := Fp.snd fp_snd
      refine (fp_ite h2 (Raw.fp_consC true h1) (Raw.fp_consC false h1)).congr (fun q => ?_)
      cases q.2.2 <;> rfl
    have := fp_foldl (α := List Bool) (β := Raw) (l := fun l => l.reverse) (s := fun _ => raw [])
      (g := fun _ acc b => raw (b :: unraw acc)) (fp_reverse fp_id) (fp_const _) step false
      Polynomial.X (fun a k => by
        rw [h, Polynomial.eval_X]
        show ((a.reverse.take k).reverse ++ []).length ≤ sz a
        rw [List.append_nil, List.length_reverse]
        have h1 := length_le_sz a
        have h2 := List.length_take_le k a.reverse
        have h3 := List.length_take_le' k a.reverse
        rw [List.length_reverse] at h3
        omega)
    refine this.congr (fun l => ?_)
    rw [h, List.reverse_reverse]
    show l ++ [] = l
    rw [List.append_nil]
  exact (fp_comp key hf :)

/-- split a tuple code into its components -/
lemma fp_untup {α : Type} [Cd α] {f : α → Raw} (hf : Fp f) :
    Fp (fun a => (ldc (unraw (f a)) : List Raw)) := by
  have key : Fp (fun x : Raw => (ldc (unraw x) : List Raw)) :=
    PF.congr (Cd.norm (α := List Raw)) (fun _ => rfl)
  exact (fp_comp key hf :)

lemma fp_tupR {α : Type} [Cd α] {f : α → List Raw} (hf : Fp f) :
    Fp (fun a => raw (lcd (f a))) := by
  have key : Fp (fun l : List Raw => raw (lcd l)) :=
    PF.congr (Cd.norm (α := List Raw)) (fun _ => rfl)
  exact (fp_comp key hf :)

/-! ## Powers -/

lemma fp_pow {α : Type} [Cd α] {f : α → ℕ} (hf : Fp f) (c : ℕ) : Fp (fun a => f a ^ c) := by
  induction c with
  | zero => exact (fp_const 1).congr (fun _ => (pow_zero _).symm)
  | succ c ih => exact (fp_mul ih hf).congr (fun _ => (pow_succ _ _).symm)

/-! ## The simulation -/

section Sim
variable (M : OracleTM)

abbrev G := Option M.Γ
abbrev TapeR := List (G M) × G M × List (G M)

noncomputable def eG : G M ≃ Fin (Fintype.card M.Γ + 1) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_option])

lemma cardQ : Fintype.card M.Q = (Fintype.card M.Q - 1) + 1 := by
  have : 0 < Fintype.card M.Q := Fintype.card_pos_iff.2 ⟨M.q₀⟩
  omega

noncomputable def eQ : M.Q ≃ Fin ((Fintype.card M.Q - 1) + 1) :=
  Fintype.equivFinOfCardEq (cardQ M)

noncomputable instance cdG : Cd (G M) := finCd _ (eG M)
noncomputable instance cdQ : Cd M.Q := finCd _ (eQ M)

def toR (t : Tape M.Γ) : TapeR M := (t.left, t.head, t.right)

def moveR (t : TapeR M) (w : G M) (m : Bool) : TapeR M :=
  if m then (t.1.tail, t.1.headD none, w :: t.2.2) else (w :: t.1, t.2.2.headD none, t.2.2.tail)

def isLeft : CookPvsNP.Move → Bool
  | .left => true
  | .right => false

lemma moveR_eq (t : Tape M.Γ) (w : G M) (m : CookPvsNP.Move) :
    toR M (t.move w m) = moveR M (toR M t) w (isLeft m) := by
  cases m with
  | right => rfl
  | left =>
    unfold Tape.move
    cases h : t.left with
    | nil => simp [toR, moveR, isLeft, h]
    | cons x a => simp [toR, moveR, isLeft, h]

abbrev Conf := M.Q × TapeR M × TapeR M

def confR (c : M.Cfg) : Conf M := (c.state, toR M c.work, toR M c.query)

noncomputable def stepR (c : Conf M) : Conf M :=
  if c.1 = M.qaccept ∨ c.1 = M.qreject then c
  else if c.1 = M.qquery then (M.qno, c.2.1, c.2.2)
  else
    let d := M.δ c.1 c.2.1.2.1 c.2.2.2.1
    (d.1, moveR M c.2.1 d.2.1.1 (isLeft d.2.1.2), moveR M c.2.2 d.2.2.1 (isLeft d.2.2.2))

lemma stepR_eq (c : M.Cfg) : confR M (M.step ∅ c) = stepR M (confR M c) := by
  unfold OracleTM.step stepR
  by_cases h1 : c.state = M.qaccept ∨ c.state = M.qreject
  · rw [if_pos h1, if_pos (show (confR M c).1 = M.qaccept ∨ (confR M c).1 = M.qreject from h1)]
  · rw [if_neg h1, if_neg (show ¬ ((confR M c).1 = M.qaccept ∨ (confR M c).1 = M.qreject) from h1)]
    by_cases h2 : c.state = M.qquery
    · rw [if_pos h2, if_pos (show (confR M c).1 = M.qquery from h2)]
      simp [confR]
    · rw [if_neg h2, if_neg (show ¬ (confR M c).1 = M.qquery from h2)]
      show (_, toR M _, toR M _) = _
      rw [moveR_eq, moveR_eq]
      rfl

lemma iter_eq (T : ℕ) (c : M.Cfg) : confR M (M.run ∅ T c) = (stepR M)^[T] (confR M c) := by
  unfold OracleTM.run
  induction T generalizing c with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, stepR_eq]

/-! ### The step is computable -/

/-- tables over pairs and triples of finite values -/
lemma fp_table3 {β : Type} [Cd β] (f : M.Q → G M → G M → β) (d : β) :
    Fp (fun p : M.Q × G M × G M => f p.1 p.2.1 p.2.2) := by
  have idxQ : Fp (fun q : M.Q => (eQ M q : ℕ)) := fp_finIndex (eQ M)
  have idxG : Fp (fun g : G M => (eG M g : ℕ)) := fp_finIndex (eG M)
  set table : List (List (List β)) := List.ofFn (fun i => List.ofFn (fun j => List.ofFn
    (fun l => f ((eQ M).symm i) ((eG M).symm j) ((eG M).symm l)))) with ht
  have h1 : Fp (fun p : M.Q × G M × G M => table.getD (eQ M p.1 : ℕ) []) :=
    fp_getD (fp_const _) (fp_comp idxQ (fp_fst (α := M.Q) (β := G M × G M)) :) _
  have h2 : Fp (fun p : M.Q × G M × G M =>
      (table.getD (eQ M p.1 : ℕ) []).getD (eG M p.2.1 : ℕ) []) :=
    fp_getD h1 (fp_comp idxG (Fp.fst (fp_snd (α := M.Q) (β := G M × G M))) :) _
  have h3 : Fp (fun p : M.Q × G M × G M =>
      ((table.getD (eQ M p.1 : ℕ) []).getD (eG M p.2.1 : ℕ) []).getD (eG M p.2.2 : ℕ) d) :=
    fp_getD h2 (fp_comp idxG (Fp.snd (fp_snd (α := M.Q) (β := G M × G M))) :) _
  refine h3.congr (fun p => ?_)
  have get : ∀ {γ : Type} {n : ℕ} (g : Fin n → γ) (i : Fin n) (d : γ),
      (List.ofFn g).getD (i : ℕ) d = g i := by
    intro γ n g i d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp
  rw [ht, get, get, get]
  simp

lemma fp_eqQ {α : Type} [Cd α] {f : α → M.Q} (hf : Fp f) (q : M.Q) :
    Fp (fun a => decide (f a = q)) := by
  have : Fp (fun x : M.Q => decide (x = q)) := fp_finite (eQ M) _
  exact (fp_comp this hf :)

lemma fp_moveR {α : Type} [Cd α] {t : α → TapeR M} {w : α → G M} {m : α → Bool} (ht : Fp t)
    (hw : Fp w) (hm : Fp m) : Fp (fun a => moveR M (t a) (w a) (m a)) := by
  have l : Fp (fun a => (t a).1) := Fp.fst ht
  have r : Fp (fun a => (t a).2.2) := Fp.snd (Fp.snd ht)
  exact fp_ite hm (fp_pair (fp_tail l) (fp_pair (fp_headD l (fp_const none)) (fp_cons hw r)))
    (fp_pair (fp_cons hw l) (fp_pair (fp_headD r (fp_const none)) (fp_tail r)))

lemma fp_stepR : Fp (stepR M) := by
  have hq : Fp (fun c : Conf M => c.1) := fp_fst
  have hw : Fp (fun c : Conf M => c.2.1) := Fp.fst fp_snd
  have hu : Fp (fun c : Conf M => c.2.2) := Fp.snd fp_snd
  have key : Fp (fun c : Conf M => (c.1, c.2.1.2.1, c.2.2.2.1)) :=
    fp_pair hq (fp_pair (Fp.fst (Fp.snd hw)) (Fp.fst (Fp.snd hu)))
  have tab : ∀ {β : Type} [Cd β] (f : M.Q → G M → G M → β) (d : β),
      Fp (fun c : Conf M => f c.1 c.2.1.2.1 c.2.2.2.1) := by
    intro β _ f d
    exact (fp_comp (fp_table3 M f d) key :)
  have d1 := tab (fun q a b => (M.δ q a b).1) M.q₀
  have d2 := tab (fun q a b => (M.δ q a b).2.1.1) none
  have d3 := tab (fun q a b => isLeft (M.δ q a b).2.1.2) false
  have d4 := tab (fun q a b => (M.δ q a b).2.2.1) none
  have d5 := tab (fun q a b => isLeft (M.δ q a b).2.2.2) false
  have main := fp_ite (fp_or (fp_eqQ M hq M.qaccept) (fp_eqQ M hq M.qreject)) (fp_id (α := Conf M))
    (fp_ite (fp_eqQ M hq M.qquery) (fp_pair (fp_const M.qno) (fp_pair hw hu))
      (fp_pair d1 (fp_pair (fp_moveR M hw d2 d3) (fp_moveR M hu d4 d5))))
  refine main.congr (fun c => ?_)
  unfold stepR
  simp only [Bool.or_eq_true, decide_eq_true_eq]

/-! ### Input and output -/

def sym (s : Option Bool) : G M := some (M.ι s)

/-- the input tape contents, from the list of argument strings -/
def cells (input : List (List Bool)) : List (G M) :=
  (input.map (fun u => u.map (fun b => sym M (some b)) ++ [sym M none])).flatten

lemma cells_eq (input : List (List Bool)) :
    (tupleEnc input).map (sym M) = (cells M input).take ((cells M input).length - 1) := by
  have h : ∀ input : List (List Bool), input ≠ [] →
      cells M input = (tupleEnc input).map (sym M) ++ [sym M none] := by
    intro input
    induction input with
    | nil => exact fun h => absurd rfl h
    | cons u l ih =>
      intro _
      cases l with
      | nil =>
        have : tupleEnc [u] = u.map some := by simp [tupleEnc, List.intercalate]
        rw [this]
        simp [cells, List.map_map, Function.comp_def]
      | cons v l =>
        have e : tupleEnc (u :: v :: l) = (u.map some ++ [none]) ++ tupleEnc (v :: l) := by
          simp [tupleEnc, List.intercalate]
        have e2 : cells M (u :: v :: l)
            = (u.map (fun b => sym M (some b)) ++ [sym M none]) ++ cells M (v :: l) := by
          simp [cells]
        rw [e, e2, ih (by simp)]
        simp [List.map_map, Function.comp_def]
  by_cases hi : input = []
  · subst hi
    rfl
  · rw [h input hi, List.length_append]
    simp

lemma fp_cells : Fp (cells M) := by
  have hb : Fp (fun b : Bool => sym M (some b)) := by
    have := fp_ite (α := Bool) (c := fun b => b) fp_id (fp_const (sym M (some true)))
      (fp_const (sym M (some false)))
    exact this.congr (fun b => by cases b <;> rfl)
  have inner : Fp (fun u : List Bool => u.map (fun b => sym M (some b)) ++ [sym M none]) := by
    have h1 := fp_map (α := List Bool) (g := fun _ b => sym M (some b)) (l := fun u => u) fp_id
      (fp_comp hb (fp_snd (α := List Bool) (β := Bool)) :) false
    exact fp_append h1 (fp_const _) none
  have := fp_map (α := List (List Bool)) (g := fun _ u => u.map (fun b => sym M (some b))
    ++ [sym M none]) (l := fun i => i) fp_id (fp_comp inner (fp_snd (α := List (List Bool)) (β := List Bool)) :) []
  exact fp_flatten this none

noncomputable def initR (input : List (List Bool)) : Conf M :=
  let w := (cells M input).take ((cells M input).length - 1)
  (M.q₀, ([], w.headD none, w.tail), ([], none, []))

lemma initR_eq (input : List (List Bool)) : confR M (M.init (tupleEnc input)) = initR M input := by
  have e : (tupleEnc input).map (fun s => some (M.ι s)) = (tupleEnc input).map (sym M) := rfl
  unfold initR confR toR OracleTM.init
  rw [← cells_eq]
  rfl

lemma fp_initR : Fp (initR M) := by
  have h0 := fp_cells M
  have w : Fp (fun i => (cells M i).take ((cells M i).length - 1)) :=
    fp_take (fp_sub (fp_length h0 none) (fp_const 1)) h0 none
  exact fp_pair (fp_const _) (fp_pair (fp_pair (fp_const _) (fp_pair
    (fp_headD w (fp_const none)) (fp_tail w))) (fp_const _))

/-- the bits at the head -/
def outBits (l : List (G M)) : List Bool :=
  (l.foldl (fun (s : Bool × List Bool) a =>
    if s.1 && (decide (a = sym M (some true)) || decide (a = sym M (some false)))
    then (true, decide (a = sym M (some true)) :: s.2) else (false, s.2)) (true, [])).2.reverse

lemma outBits_eq (t : Tape M.Γ) : outBits M (t.head :: t.right) = t.bits M.ι := by
  set P : G M → Bool := fun s => decide (s = some (M.ι (some true)) ∨ s = some (M.ι (some false)))
    with hP
  set F : G M → Bool := fun s => decide (s = some (M.ι (some true))) with hF
  set step : Bool × List Bool → G M → Bool × List Bool := fun s a =>
    if s.1 && (decide (a = sym M (some true)) || decide (a = sym M (some false)))
    then (true, decide (a = sym M (some true)) :: s.2) else (false, s.2) with hstep
  have done : ∀ (l : List (G M)) (acc : List Bool), l.foldl step (false, acc) = (false, acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a l ih =>
      intro acc
      have : step (false, acc) a = (false, acc) := by simp [hstep]
      rw [List.foldl_cons, this, ih]
  have run : ∀ (l : List (G M)) (acc : List Bool),
      (l.foldl step (true, acc)).2 = ((l.takeWhile P).map F).reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a l ih =>
      intro acc
      by_cases h : P a = true
      · have : step (true, acc) a = (true, F a :: acc) := by
          have h' : (decide (a = sym M (some true)) || decide (a = sym M (some false))) = true := by
            simp only [hP, decide_eq_true_eq] at h
            rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            exact h
          simp only [hstep, Bool.true_and, h', if_true]
          rfl
        rw [List.foldl_cons, this, ih, List.takeWhile_cons, if_pos h]
        simp
      · have : step (true, acc) a = (false, acc) := by
          have h' : (decide (a = sym M (some true)) || decide (a = sym M (some false))) = false := by
            rw [← Bool.not_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            simp only [hP, decide_eq_true_eq] at h
            exact h
          simp only [hstep, Bool.true_and, h', Bool.false_eq_true, if_false]
        rw [List.foldl_cons, this, done, List.takeWhile_cons, if_neg h]
        simp
  unfold outBits Tape.bits
  rw [← hstep, run, List.append_nil, List.reverse_reverse]

lemma fp_outBits : Fp (outBits M) := by
  have eqG : ∀ g : G M, Fp (fun a : G M => decide (a = g)) := fun g => fp_finite (eG M) _
  have a : Fp (fun q : List (G M) × (Bool × List Bool) × G M => q.2.2) := Fp.snd fp_snd
  have s : Fp (fun q : List (G M) × (Bool × List Bool) × G M => q.2.1) := Fp.fst fp_snd
  have t1 : Fp (fun q : List (G M) × (Bool × List Bool) × G M => decide (q.2.2 = sym M (some true))) :=
    (fp_comp (eqG _) a :)
  have t2 : Fp (fun q : List (G M) × (Bool × List Bool) × G M => decide (q.2.2 = sym M (some false))) :=
    (fp_comp (eqG _) a :)
  have step := fp_ite (fp_and (Fp.fst s) (fp_or t1 t2))
    (fp_pair (fp_const true) (fp_cons t1 (Fp.snd s))) (fp_pair (fp_const false) (Fp.snd s))
  have := fp_foldl (α := List (G M)) (β := Bool × List Bool) (l := fun l => l)
    (s := fun _ => (true, []))
    (g := fun _ s a => if s.1 && (decide (a = sym M (some true)) || decide (a = sym M (some false)))
      then (true, decide (a = sym M (some true)) :: s.2) else (false, s.2)) fp_id (fp_const _)
    step none (Polynomial.C 8 * Polynomial.X + Polynomial.C 8) (fun l k => by
      set F : Bool × List Bool → G M → Bool × List Bool := fun s a =>
        if s.1 && (decide (a = sym M (some true)) || decide (a = sym M (some false)))
        then (true, decide (a = sym M (some true)) :: s.2) else (false, s.2) with hF
      have grow : ∀ (u : List (G M)) (s : Bool × List Bool),
          sz (u.foldl F s).2 ≤ sz s.2 + 4 * u.length := by
        intro u
        induction u with
        | nil => intro s; simp
        | cons c u ih =>
          intro s
          rw [List.foldl_cons]
          refine le_trans (ih _) ?_
          have : sz (F s c).2 ≤ sz s.2 + 4 := by
            simp only [hF]
            split
            · rw [sz_cons]
              have := sz_bool (decide (c = sym M (some true)))
              omega
            · exact Nat.le_add_right _ _
          rw [List.length_cons]
          omega
      have h1 := grow (l.take k) (true, [])
      rw [sz_nil, Nat.zero_add] at h1
      have h2 : (l.take k).length ≤ sz l :=
        le_trans (length_le_sz _) (sz_take _ _)
      have e : ∀ s : Bool × List Bool, sz s = 2 * sz s.1 + 2 + sz s.2 := fun s => sz_pair _ _
      rw [e]
      have := sz_bool ((l.take k).foldl F (true, [])).1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  exact fp_reverse (Fp.snd this)

/-! ### The simulated run -/

lemma sz_G (g : G M) : sz g ≤ Fintype.card M.Γ := sz_fin (eG M) g
lemma sz_Q (q : M.Q) : sz q ≤ Fintype.card M.Q := le_trans (sz_fin (eQ M) q) (Nat.sub_le _ _)

lemma sz_listG (l : List (G M)) : sz l ≤ l.length * (2 * Fintype.card M.Γ + 2) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons g l ih =>
    rw [sz_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := sz_G M g
    omega

def sizeR (t : TapeR M) : ℕ := t.1.length + t.2.2.length

lemma sizeR_move (t : TapeR M) (w : G M) (m : Bool) : sizeR M (moveR M t w m) ≤ sizeR M t + 1 := by
  unfold sizeR moveR
  cases m <;> simp <;> omega

lemma size_step (c : Conf M) : sizeR M (stepR M c).2.1 ≤ sizeR M c.2.1 + 1 ∧
    sizeR M (stepR M c).2.2 ≤ sizeR M c.2.2 + 1 := by
  unfold stepR
  split
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  split
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  exact ⟨sizeR_move M _ _ _, sizeR_move M _ _ _⟩

lemma size_iter (c : Conf M) (k : ℕ) : sizeR M ((stepR M)^[k] c).2.1 ≤ sizeR M c.2.1 + k ∧
    sizeR M ((stepR M)^[k] c).2.2 ≤ sizeR M c.2.2 + k := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := size_step M ((stepR M)^[k] c)
    omega

lemma sz_tapeR (t : TapeR M) : sz t ≤ (sizeR M t + 1) * (8 * Fintype.card M.Γ + 8) := by
  have e : sz t = 2 * sz t.1 + 2 + (2 * sz t.2.1 + 2 + sz t.2.2) := by
    rw [show t = (t.1, t.2.1, t.2.2) from rfl, sz_pair, sz_pair]
  have h1 := sz_listG M t.1
  have h2 := sz_G M t.2.1
  have h3 := sz_listG M t.2.2
  have : (sizeR M t + 1) * (8 * Fintype.card M.Γ + 8)
      = 4 * (t.1.length * (2 * Fintype.card M.Γ + 2)) + 4 * (t.2.2.length * (2 * Fintype.card M.Γ + 2))
        + 8 * Fintype.card M.Γ + 8 := by
    unfold sizeR
    ring
  omega

lemma length_cells (input : List (List Bool)) : (cells M input).length ≤ sz input := by
  induction input with
  | nil => exact Nat.zero_le _
  | cons u l ih =>
    have e : cells M (u :: l)
        = (u.map (fun b => sym M (some b)) ++ [sym M none]) ++ cells M l := by
      simp [cells]
    rw [e, sz_cons, List.length_append, List.length_append, List.length_map, List.length_singleton]
    have := length_le_sz u
    omega

lemma length_tupleEnc (M : OracleTM) (input : List (List Bool)) : (tupleEnc input).length ≤ sz input := by
  have := congrArg List.length (cells_eq M input)
  rw [List.length_map, List.length_take] at this
  have := length_cells M input
  omega

/-- A machine with a polynomial clock is simulated by an `Fp` function. -/
theorem sim_machine (c : ℕ) : ∃ F : List (List Bool) → List Bool, Fp F ∧
    ∀ input out, RunsWithin M input out (((tupleEnc input).length + 2) ^ c) → F input = out := by
  set T : List (List Bool) → ℕ := fun input => (sz input + 2) ^ c with hT
  have hTf : Fp T := fp_pow (fp_add fp_sz (fp_const 2)) c
  set k0 : ℕ := 8 * Fintype.card M.Γ + 8 with hk0
  have run : Fp (fun input => (stepR M)^[T input] (initR M input)) := by
    refine fp_iter hTf (fp_initR M) (fp_stepR M)
      (Polynomial.C (2 * Fintype.card M.Q + 2) + Polynomial.C (3 * k0) *
        (Polynomial.X + (Polynomial.X + Polynomial.C 2) ^ c + Polynomial.C 1) + Polynomial.C 2)
      (fun input k hk => ?_)
    set cf := (stepR M)^[k] (initR M input) with hcf
    have hs := size_iter M (initR M input) k
    rw [← hcf] at hs
    have i1 : sizeR M (initR M input).2.1 ≤ sz input := by
      show 0 + _ ≤ _
      rw [Nat.zero_add]
      refine le_trans (le_of_eq (List.length_tail ..)) ?_
      have := length_cells M input
      rw [List.length_take]
      omega
    have i2 : sizeR M (initR M input).2.2 = 0 := rfl
    have e : sz cf = 2 * sz cf.1 + 2 + (2 * sz cf.2.1 + 2 + sz cf.2.2) := by
      rw [show cf = (cf.1, cf.2.1, cf.2.2) from rfl, sz_pair, sz_pair]
    have h1 := sz_Q M cf.1
    have h2 := sz_tapeR M cf.2.1
    have h3 := sz_tapeR M cf.2.2
    rw [← hk0] at h2 h3
    have hk' : k ≤ (sz input + 2) ^ c := hk
    set B := sz input + (sz input + 2) ^ c + 1 with hB
    have m1 : (sizeR M cf.2.1 + 1) * k0 ≤ B * k0 := Nat.mul_le_mul_right _ (by omega)
    have m2 : (sizeR M cf.2.2 + 1) * k0 ≤ B * k0 := Nat.mul_le_mul_right _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    rw [← hB, show 3 * k0 * B = 3 * (B * k0) by ring]
    omega
  have hw : Fp (fun input => ((stepR M)^[T input] (initR M input)).2.1) := Fp.fst (Fp.snd run)
  have tape : Fp (fun input => ((stepR M)^[T input] (initR M input)).2.1.2.1 ::
      ((stepR M)^[T input] (initR M input)).2.1.2.2) :=
    fp_cons (Fp.fst (Fp.snd hw)) (Fp.snd (Fp.snd hw))
  refine ⟨_, (fp_comp (fp_outBits M) tape :), fun input out h => ?_⟩
  obtain ⟨hhalt, hout⟩ := h
  set t0 := ((tupleEnc input).length + 2) ^ c with ht0
  have hle : t0 ≤ T input :=
    Nat.pow_le_pow_left (by have := length_tupleEnc M input; omega) c
  have hfix : M.run ∅ (T input) (M.init (tupleEnc input)) = M.run ∅ t0 (M.init (tupleEnc input)) := by
    unfold OracleTM.run
    obtain ⟨d, hd⟩ : ∃ d, T input = d + t0 := ⟨T input - t0, by omega⟩
    rw [hd, Function.iterate_add_apply]
    refine Function.iterate_fixed ?_ d
    unfold OracleTM.step
    exact if_pos hhalt
  have e := iter_eq M (T input) (M.init (tupleEnc input))
  rw [initR_eq, hfix] at e
  rw [← e, ← hout]
  exact outBits_eq M _

end Sim

/-- Every polynomial-time computable family is computed by an `Fp` function. -/
theorem fp_of_polyTime {ι : Type*} {inp : ι → List (List Bool)} {out : ι → List Bool}
    (h : PolyTimeOn inp out) : ∃ F : List (List Bool) → List Bool, Fp F ∧ ∀ i, F (inp i) = out i := by
  obtain ⟨c, M, hM⟩ := h
  obtain ⟨F, hF, hv⟩ := sim_machine M c
  exact ⟨F, hF, fun i => hv _ _ (hM i)⟩

end Dev.TM
end NearOptOWF
end

section
/-!
# Circuit codes in the class `Fp`, and the sampler of Claim 4.7 as an `Fp` function
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM
namespace Dev.TM

lemma Fp.onFst {α β γ : Type} [Cd α] [Cd β] [Cd γ] {f : α → γ} (h : Fp f) :
    Fp (fun q : α × β => f q.1) := (fp_comp h (fp_fst (α := α) (β := β)) :)

/-! ## More arithmetic and list operations -/

section More
variable {α β : Type} [Cd α] [Cd β]

lemma sz_listBool_le (l : List Bool) : sz l ≤ 4 * l.length := by
  induction l with
  | nil => simp [sz_nil]
  | cons b l ih =>
    rw [sz_cons, List.length_cons]
    have := sz_bool b
    omega

lemma sz_listNat (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : sz l ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp [sz_nil]
  | cons b l ih =>
    rw [sz_cons, List.length_cons, sz_nat, Nat.add_mul, Nat.one_mul]
    have := h b (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

lemma fp_range {n : α → ℕ} (hn : Fp n) : Fp (fun a => List.range (n a)) := by
  have key : Fp (fun m : ℕ => List.range m) := by
    set G : ℕ × List ℕ → ℕ × List ℕ := fun s => (s.1 + 1, s.2 ++ [s.1]) with hG
    have hGf : Fp G :=
      fp_pair (fp_succ fp_fst) (fp_append fp_snd (fp_cons fp_fst (fp_const [])) 0)
    have it : ∀ k, G^[k] (0, []) = (k, List.range k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, List.range_succ]
    have := fp_iter (α := ℕ) (n := fun m => m) (s := fun _ => (0, ([] : List ℕ))) (g := G) fp_id
      (fp_const _) hGf (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Polynomial.X *
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)) (fun a k hk => by
        rw [it, sz_pair, sz_nat, sz_nat]
        have h1 := sz_listNat (List.range k) a (fun x hx => by
          rw [List.mem_range] at hx; omega)
        rw [List.length_range] at h1
        have h2 : k * (2 * a + 2) ≤ a * (2 * a + 2) := Nat.mul_le_mul_right _ hk
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
    refine (Fp.snd this).congr (fun m => ?_)
    rw [it]
  exact (fp_comp key hn :)

def half (v : ℕ) : ℕ := v / 2
def odd2 (v : ℕ) : Bool := decide (v % 2 = 1)

lemma fp_halfodd : Fp (fun v : ℕ => (half v, odd2 v)) := by
  set G : ℕ × Bool → ℕ × Bool := fun s => (if s.2 then s.1 + 1 else s.1, !s.2) with hG
  have hGf : Fp G := fp_pair (fp_ite fp_snd (fp_succ fp_fst) fp_fst) (fp_not fp_snd)
  have it : ∀ k, G^[k] (0, false) = (k / 2, decide (k % 2 = 1)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hG]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h' : (k + 1) % 2 = 1 := by omega
        have h'' : (k + 1) / 2 = k / 2 := by omega
        simp [h, h', h'']
      · have h' : (k + 1) % 2 = 0 := by omega
        have h'' : (k + 1) / 2 = k / 2 + 1 := by omega
        simp [h, h', h'']
  have := fp_iter (α := ℕ) (n := fun m => m) (s := fun _ => (0, false)) (g := G) fp_id
    (fp_const _) hGf (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) (fun a k hk => by
      rw [it, sz_pair, sz_nat]
      have := sz_bool (decide (k % 2 = 1))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        sz_nat]
      omega)
  exact this.congr it

lemma fp_half {f : α → ℕ} (hf : Fp f) : Fp (fun a => half (f a)) :=
  (Fp.fst (fp_comp fp_halfodd hf) :)

lemma fp_odd {f : α → ℕ} (hf : Fp f) : Fp (fun a => odd2 (f a)) :=
  (Fp.snd (fp_comp fp_halfodd hf) :)

lemma size_half (v : ℕ) (hv : v ≠ 0) : Nat.size v = Nat.size (v / 2) + 1 := by
  conv_lhs => rw [← Nat.bit_bodd_div2 v]
  rw [Nat.size_bit (by rwa [Nat.bit_bodd_div2]), Nat.div2_val]

lemma fp_size {f : α → ℕ} (hf : Fp f) : Fp (fun a => Nat.size (f a)) := by
  have key : Fp (fun m : ℕ => Nat.size m) := by
    set G : ℕ × ℕ → ℕ × ℕ := fun s => if decide (s.1 = 0) then s else (half s.1, s.2 + 1) with hG
    have hGf : Fp G := fp_ite (fp_isZero fp_fst) fp_id (fp_pair (fp_half fp_fst) (fp_succ fp_snd))
    have inv : ∀ (m k : ℕ), (G^[k] (m, 0)).1 ≤ m ∧ (G^[k] (m, 0)).2 ≤ k ∧
        Nat.size (G^[k] (m, 0)).1 + (G^[k] (m, 0)).2 = Nat.size m ∧
        Nat.size (G^[k] (m, 0)).1 ≤ Nat.size m - k := by
      intro m k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set s := G^[k] (m, 0)
        obtain ⟨h1, h2, h3, h4⟩ := ih
        by_cases h : s.1 = 0
        · have e : G s = s := by simp [hG, h]
          rw [e]
          refine ⟨h1, by omega, h3, ?_⟩
          rw [h, Nat.size_zero]
          exact Nat.zero_le _
        · have e : G s = (s.1 / 2, s.2 + 1) := by simp [hG, h, half]
          rw [e]
          have := size_half _ h
          exact ⟨le_trans (Nat.div_le_self _ _) h1, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega⟩
    have := fp_iter (α := ℕ) (n := fun m => m) (s := fun m => (m, 0)) (g := G) fp_id
      (fp_pair fp_id (fp_const 0)) hGf (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
      (fun a k hk => by
        obtain ⟨h1, h2, _, _⟩ := inv a k
        rw [show G^[k] (a, 0) = ((G^[k] (a, 0)).1, (G^[k] (a, 0)).2) from rfl, sz_pair, sz_nat,
          sz_nat]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          sz_nat]
        omega)
    refine (Fp.snd this).congr (fun m => ?_)
    obtain ⟨_, _, h3, h4⟩ := inv m m
    have : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  exact (fp_comp key hf :)

/-! ### Binary codes -/

lemma binW_succ (w v : ℕ) : binW (w + 1) v = binW w (v / 2) ++ [odd2 v] := by
  unfold binW
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext j
    rw [Fin.val_castSucc, show w + 1 - 1 - (j : ℕ) = (w - 1 - j) + 1 by omega, Nat.testBit_succ]
  · rw [Fin.val_last, show w + 1 - 1 - w = 0 by omega, Nat.testBit_zero]
    rfl

lemma length_binW (w v : ℕ) : (binW w v).length = w := by simp [binW]

lemma fp_binW {w v : α → ℕ} (hw : Fp w) (hv : Fp v) : Fp (fun a => binW (w a) (v a)) := by
  have key : Fp (fun p : ℕ × ℕ => binW p.1 p.2) := by
    set G : ℕ × List Bool → ℕ × List Bool := fun s => (half s.1, odd2 s.1 :: s.2) with hG
    have hGf : Fp G := fp_pair (fp_half fp_fst) (fp_cons (fp_odd fp_fst) fp_snd)
    have it : ∀ (k v : ℕ) (acc : List Bool),
        G^[k] (v, acc) = (v / 2 ^ k, binW k v ++ acc) := by
      intro k
      induction k with
      | zero => intro v acc; simp [binW]
      | succ k ih =>
        intro v acc
        rw [Function.iterate_succ_apply]
        show G^[k] (v / 2, odd2 v :: acc) = _
        rw [ih, binW_succ, Nat.div_div_eq_div_mul, pow_succ']
        simp
    have := fp_iter (α := ℕ × ℕ) (n := fun p => p.1) (s := fun p => (p.2, ([] : List Bool)))
      (g := G) fp_fst (fp_pair fp_snd (fp_const _)) hGf
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 2) (fun a k hk => by
        have e : sz a = 2 * a.1 + 2 + a.2 := by
          rw [show a = (a.1, a.2) from rfl, sz_pair]
          simp only [sz_nat]
        rw [it, sz_pair, sz_nat, List.append_nil]
        have h1 := sz_listBool_le (binW k a.2)
        rw [length_binW] at h1
        have h2 := Nat.div_le_self a.2 (2 ^ k)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
    refine (Fp.snd this).congr (fun p => ?_)
    rw [it, List.append_nil]
  exact (fp_comp key (fp_pair hw hv) :)

/-- the value of a bit string, clamped at `M` -/
def valC (M : ℕ) (l : List Bool) : ℕ := l.foldl (fun acc b => min (2 * acc + b.toNat) M) 0

lemma valC_le (M : ℕ) (l : List Bool) : valC M l ≤ M := by
  unfold valC
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l b _ =>
    rw [List.foldl_append]
    exact Nat.min_le_right _ _

lemma valC_binW (M w v : ℕ) (hv : v < 2 ^ w) (hM : v ≤ M) : valC M (binW w v) = v := by
  induction w generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    simp [binW, valC, this]
  | succ w ih =>
    have h2 : v / 2 < 2 ^ w := by
      rw [pow_succ] at hv
      omega
    have e := ih (v / 2) h2 (le_trans (Nat.div_le_self _ _) hM)
    unfold valC at e ⊢
    rw [binW_succ, List.foldl_append, e]
    have : (odd2 v).toNat = v % 2 := by
      unfold odd2
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
    simp only [List.foldl_cons, List.foldl_nil, this]
    omega

lemma fp_valC {M : α → ℕ} {l : α → List Bool} (hM : Fp M) (hl : Fp l) :
    Fp (fun a => valC (M a) (l a)) := by
  have step : Fp (fun q : (ℕ × List Bool) × ℕ × Bool =>
      min (2 * q.2.1 + q.2.2.toNat) q.1.1) := by
    have hm : Fp (fun q : (ℕ × List Bool) × ℕ × Bool => q.1.1) := Fp.fst fp_fst
    have hacc : Fp (fun q : (ℕ × List Bool) × ℕ × Bool => q.2.1) := Fp.fst fp_snd
    have hb : Fp (fun q : (ℕ × List Bool) × ℕ × Bool => q.2.2) := Fp.snd fp_snd
    have hbn := fp_ite hb (fp_const 1) (fp_const 0)
    have hv := fp_add (fp_add hacc hacc) hbn
    refine (fp_ite (fp_le hv hm) hv hm).congr (fun q => ?_)
    simp only [decide_eq_true_eq]
    cases q.2.2 <;> simp <;> split <;> omega
  have key : Fp (fun p : ℕ × List Bool => valC p.1 p.2) := by
    refine fp_foldl (α := ℕ × List Bool) (β := ℕ) (l := fun p => p.2) (s := fun _ => 0)
      (g := fun p acc b => min (2 * acc + b.toNat) p.1) fp_snd (fp_const 0) step false
      Polynomial.X (fun p k => ?_)
    rw [sz_nat, Polynomial.eval_X]
    refine le_trans (valC_le p.1 (p.2.take k)) ?_
    rw [show p = (p.1, p.2) from rfl, sz_pair, sz_nat]
    dsimp only
    omega
  exact (fp_comp key (fp_pair hM hl) :)

lemma fp_listEq {f g : α → List Bool} (hf : Fp f) (hg : Fp g) :
    Fp (fun a => decide (f a = g a)) := by
  set step : List Bool × Bool → Bool → List Bool × Bool := fun s b =>
    (s.1.tail, s.2 && (!s.1.isEmpty && (s.1.headD false == b))) with hstep
  have beqB : ∀ {γ : Type} [Cd γ] {x y : γ → Bool}, Fp x → Fp y → Fp (fun c => x c == y c) := by
    intro γ _ x y hx hy
    exact (fp_ite hx hy (fp_not hy)).congr (fun c => by cases x c <;> cases y c <;> rfl)
  have hs : Fp (fun q : (List Bool × List Bool) × (List Bool × Bool) × Bool =>
      step q.2.1 q.2.2) := by
    have h1 : Fp (fun q : (List Bool × List Bool) × (List Bool × Bool) × Bool => q.2.1.1) :=
      Fp.fst (Fp.fst fp_snd)
    have h2 : Fp (fun q : (List Bool × List Bool) × (List Bool × Bool) × Bool => q.2.1.2) :=
      Fp.snd (Fp.fst fp_snd)
    have h3 : Fp (fun q : (List Bool × List Bool) × (List Bool × Bool) × Bool => q.2.2) :=
      Fp.snd fp_snd
    exact fp_pair (fp_tail h1) (fp_and h2 (fp_and (fp_not (fp_nil_test h1))
      (beqB (fp_headD h1 (fp_const false)) h3)))
  have inv : ∀ (v u : List Bool) (ok : Bool),
      (v.foldl step (u, ok)).1 = u.drop v.length ∧
      ((v.foldl step (u, ok)).2 = true ↔ ok = true ∧ u.take v.length = v) := by
    intro v
    induction v with
    | nil => intro u ok; simp
    | cons b v ih =>
      intro u ok
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (step (u, ok) b).1 (step (u, ok) b).2
      rw [show step (u, ok) b = ((step (u, ok) b).1, (step (u, ok) b).2) from rfl]
      refine ⟨?_, ?_⟩
      · rw [h1]
        show (u.tail).drop v.length = _
        rw [List.drop_tail, List.length_cons]
      · rw [h2]
        cases u with
        | nil => simp [hstep]
        | cons c u => simp [hstep, and_assoc]
  have key : Fp (fun p : List Bool × List Bool => p.2.foldl step (p.1, true)) := by
    refine fp_foldl (α := List Bool × List Bool) (β := List Bool × Bool) (l := fun p => p.2)
      (s := fun p => (p.1, true)) (g := fun _ s b => step s b) fp_snd
      (fp_pair fp_fst (fp_const true)) hs false
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) (fun p k => ?_)
    have h1 := (inv (p.2.take k) p.1 true).1
    set r := (p.2.take k).foldl step (p.1, true) with hr
    rw [show r = (r.1, r.2) from rfl, sz_pair, h1]
    have := sz_drop p.1 (p.2.take k).length
    have := sz_bool r.2
    rw [show p = (p.1, p.2) from rfl, sz_pair]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have fin : Fp (fun p : List Bool × List Bool =>
      (p.2.foldl step (p.1, true)).2 && (p.2.foldl step (p.1, true)).1.isEmpty) :=
    fp_and (Fp.snd key) (fp_nil_test (Fp.fst key))
  refine (fp_comp fin (fp_pair hf hg)).congr (fun a => ?_)
  dsimp only
  obtain ⟨h1, h2⟩ := inv (g a) (f a) true
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, h2, h1, List.isEmpty_iff,
    List.drop_eq_nil_iff]
  constructor
  · rintro ⟨⟨_, e⟩, hl⟩
    rwa [List.take_of_length_le hl] at e
  · intro e
    rw [e]
    simp

end More

/-! ## Circuit codes -/

/-- a gate as (kind, first argument, second argument) -/
abbrev GR := ℕ × ℕ × ℕ
/-- a circuit as (number of inputs, gates, outputs) -/
abbrev CR := ℕ × List GR × List ℕ

def toGR : Gate → GR
  | .const c => (0, c.toNat, 0)
  | .not i => (1, i, 0)
  | .and i j => (2, i, j)
  | .or i j => (3, i, j)

def toCR {n : ℕ} (C : MCircuit n) : CR := (n, C.base.gates.map toGR, C.outs)

def width (C : CR) : ℕ := Nat.size (C.1 + C.2.1.length)

def gcodeR (w : ℕ) (g : GR) : List Bool :=
  [true, decide (2 ≤ g.1), odd2 g.1] ++ binW w g.2.1 ++ binW w g.2.2

def encodeR (C : CR) : List Bool :=
  lcd ((([List.replicate C.1 true, List.replicate C.2.1.length true,
      (C.2.1.map (gcodeR (width C))).flatten] ++ C.2.2.map (binW (width C))) :
    List (List Bool)).map raw)

lemma gcodeR_toGR (w : ℕ) (g : Gate) : gcodeR w (toGR g) = gateCode w g := by
  cases g with
  | const c => cases c <;> rfl
  | not i => rfl
  | and i j => simp [gcodeR, toGR, gateCode, odd2]
  | or i j => simp [gcodeR, toGR, gateCode, odd2]

lemma tup_eq_lcd (l : List (List Bool)) :
    QAdvFew.PoQOracle.tup l = lcd (l.map raw : List Raw) := by
  unfold QAdvFew.PoQOracle.tup lcd
  rw [List.flatMap_map]
  rfl

lemma encodeR_eq {n : ℕ} (C : MCircuit n) : encodeR (toCR C) = C.code := by
  unfold encodeR MCircuit.code circuitCode width toCR unary
  rw [tup_eq_lcd]
  dsimp only
  rw [List.length_map, Nat.sub_self, Nat.zero_mul, List.replicate_zero, List.append_nil,
    List.map_map]
  have : (gcodeR (Nat.size (n + C.base.gates.length)) ∘ toGR)
      = gateCode (Nat.size (n + C.base.gates.length)) := funext (gcodeR_toGR _)
  rw [this]

def parseGate (w M : ℕ) (c : List Bool) : GR :=
  ((if c.getD 1 false then 2 else 0) + (if c.getD 2 false then 1 else 0),
    valC M ((c.drop 3).take w), valC M ((c.drop (3 + w)).take w))

def parseItems (l : List (List Bool)) : CR :=
  let n := (l.getD 0 []).length
  let s := (l.getD 1 []).length
  let w := Nat.size (n + s)
  (n, (List.range s).map (fun k => parseGate w (n + s)
      (((l.getD 2 []).drop (k * (3 + 2 * w))).take (3 + 2 * w))),
    (l.drop 3).map (valC (n + s)))

def parseC (code : List Bool) : CR := parseItems ((ldc code : List Raw).map unraw)

lemma length_gateCode (w : ℕ) (g : Gate) : (gateCode w g).length = 3 + 2 * w := by
  cases g <;> simp [gateCode, binW] <;> omega

lemma parseGate_code (w M : ℕ) (g : Gate) (h : ∀ v, v = (toGR g).2.1 ∨ v = (toGR g).2.2 →
    v < 2 ^ w ∧ v ≤ M) : parseGate w M (gateCode w g) = toGR g := by
  have h1 := h _ (Or.inl rfl)
  have h2 := h _ (Or.inr rfl)
  rw [← gcodeR_toGR]
  have key : ∀ (g : GR), g.1 < 4 → g.2.1 < 2 ^ w ∧ g.2.1 ≤ M → g.2.2 < 2 ^ w ∧ g.2.2 ≤ M →
      parseGate w M (gcodeR w g) = g := by
    intro g hk h1 h2
    obtain ⟨k, i, j⟩ := g
    unfold parseGate gcodeR
    have d1 : ([true, decide (2 ≤ k), odd2 k] ++ binW w i ++ binW w j).drop 3
        = binW w i ++ binW w j := by simp
    have d2 : ([true, decide (2 ≤ k), odd2 k] ++ binW w i ++ binW w j).drop (3 + w)
        = binW w j := by
      rw [← List.drop_drop, d1, List.drop_left' (length_binW _ _)]
    dsimp only
    rw [d1, d2, List.take_left' (length_binW _ _), List.take_of_length_le (le_of_eq (length_binW _ _)),
      valC_binW _ _ _ h1.1 h1.2, valC_binW _ _ _ h2.1 h2.2]
    congr 1
    dsimp only at hk
    interval_cases k <;> simp [odd2]
  refine key _ ?_ h1 h2
  cases g <;> simp [toGR]

lemma chunk_flatten {β : Type} (W : ℕ) (L : List (List β)) (hL : ∀ x ∈ L, x.length = W) (k : ℕ)
    (hk : k < L.length) : (L.flatten.drop (k * W)).take W = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    have ha := hL a (List.mem_cons_self ..)
    cases k with
    | zero => simp [List.take_left' ha]
    | succ k =>
      rw [List.flatten_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_left' ha]
      exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) k (by simpa using hk)

lemma parseC_code {n : ℕ} (C : MCircuit n) : parseC C.code = toCR C := by
  set s := C.base.gates.length with hs
  set w := Nat.size (n + s) with hw
  have hlt : ∀ v, v ≤ n + s → v < 2 ^ w := fun v hv => lt_of_le_of_lt hv (Nat.lt_size_self _)
  have items : (ldc C.code : List Raw).map unraw
      = [List.replicate n true, List.replicate s true, (C.base.gates.map (gateCode w)).flatten]
        ++ C.outs.map (binW w) := by
    unfold MCircuit.code circuitCode unary
    rw [tup_eq_lcd, ldc_lcd, List.map_map, ← hs, ← hw, Nat.sub_self, Nat.zero_mul,
      List.replicate_zero, List.append_nil]
    exact List.map_id _
  unfold parseC parseItems
  rw [items]
  simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    List.length_replicate, List.drop_succ_cons, List.drop_zero, ← hw]
  unfold toCR
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show (List.range s).map _ = C.base.gates.map toGR
    refine List.ext_getElem (by simp [hs]) (fun k h1 h2 => ?_)
    have hk : k < s := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range,
      chunk_flatten (3 + 2 * w) _ (fun x hx => by
        obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
        exact length_gateCode _ _) k (by simpa [← hs] using hk), List.getElem_map]
    have hwf := C.base.wf k (hs ▸ hk)
    refine parseGate_code _ _ _ (fun v hv => ?_)
    have : v ≤ n + s := by
      revert hv hwf
      generalize C.base.gates[k]'(hs ▸ hk) = g
      intro hwf hv
      cases g with
      | const c =>
        rcases hv with rfl | rfl
        · have := Bool.toNat_le c
          simp only [toGR]
          omega
        · simp [toGR]
      | not i =>
        have := hwf i (List.mem_cons_self ..)
        rcases hv with h | h <;> simp [toGR] at h <;> omega
      | and i j =>
        have := hwf i (List.mem_cons_self ..)
        have := hwf j (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases hv with h | h <;> simp [toGR] at h <;> omega
      | or i j =>
        have := hwf i (List.mem_cons_self ..)
        have := hwf j (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases hv with h | h <;> simp [toGR] at h <;> omega
    exact ⟨hlt v this, this⟩
  · show (C.outs.map (binW w)).map (valC (n + s)) = C.outs
    rw [List.map_map]
    conv_rhs => rw [← List.map_id C.outs]
    refine List.map_congr_left (fun i hi => ?_)
    have := C.outs_wf i hi
    rw [← hs] at this
    exact valC_binW _ _ _ (hlt i (by omega)) (by omega)

/-! ## Evaluation, composition, padding -/

def gval (vals : List Bool) (g : GR) : Bool :=
  if g.1 = 0 then decide (g.2.1 = 1)
  else if g.1 = 1 then !(vals.getD g.2.1 false)
  else if g.1 = 2 then vals.getD g.2.1 false && vals.getD g.2.2 false
  else vals.getD g.2.1 false || vals.getD g.2.2 false

def evalR (C : CR) (x : List Bool) : List Bool :=
  C.2.2.map (fun i => (C.2.1.foldl (fun vals g => vals ++ [gval vals g]) x).getD i false)

lemma evalR_toCR {n : ℕ} (C : MCircuit n) (x : List Bool) : evalR (toCR C) x = C.eval x := by
  unfold evalR MCircuit.eval MCircuit.wires toCR
  dsimp only
  rw [List.foldl_map]
  have : (fun (vals : List Bool) (g : Gate) => vals ++ [gval vals (toGR g)])
      = (fun vals g => vals ++ [match g with
        | .const b => b
        | .not i => !(vals.getD i false)
        | .and i j => vals.getD i false && vals.getD j false
        | .or i j => vals.getD i false || vals.getD j false]) := by
    funext vals g
    cases g with
    | const c => cases c <;> rfl
    | not i => rfl
    | and i j => rfl
    | or i j => rfl
  rw [this]
  rfl

def relR (N off L w : ℕ) : ℕ := if w < N then off + w else off + L + (w - N)

def shiftR (N off L : ℕ) (g : GR) : GR :=
  if g.1 = 0 then g
  else if g.1 = 1 then (1, relR N off L g.2.1, 0)
  else (g.1, relR N off L g.2.1, relR N off L g.2.2)

def okR (m : ℕ) (g : GR) : Bool :=
  if g.1 = 0 then true
  else if g.1 = 1 then decide (g.2.1 < m)
  else decide (g.2.1 < m) && decide (g.2.2 < m)

def mkR (n : ℕ) (gs : List GR) (outs : List ℕ) : CR :=
  (n, (List.range gs.length).map (fun k =>
      if okR (n + k) (gs.getD k (0, 0, 0)) then gs.getD k (0, 0, 0) else (0, 0, 0)),
    (outs.map (fun i => if decide (i < n + gs.length) then [i] else [])).flatten)

def compR (g h : CR) : CR :=
  let off := h.1 + h.2.1.length
  let L := h.2.2.length
  mkR h.1 (h.2.1 ++ h.2.2.map (fun o => (3, o, o)) ++ g.2.1.map (shiftR g.1 off L))
    (g.2.2.map (relR g.1 off L))

lemma okR_toGR (m : ℕ) (g : Gate) : okR m (toGR g) = decide (∀ i ∈ g.refs, i < m) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases g <;> simp [okR, toGR, Gate.refs]
  · exact ⟨of_decide_eq_true, decide_eq_true⟩
  · exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩,
      fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩
  · exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩,
      fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

lemma toCR_mk (n : ℕ) (gs : List Gate) (outs : List ℕ) :
    toCR (mkMCircuit n gs outs) = mkR n (gs.map toGR) outs := by
  unfold toCR mkR mkMCircuit
  dsimp only
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp) (fun k h1 h2 => ?_)
    have hk : k < gs.length := by simpa using h1
    have e : (gs.map toGR).getD k (0, 0, 0) = toGR gs[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
      rfl
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range, e, okR_toGR,
      decide_eq_true_eq]
    split <;> rfl
  · dsimp only
    rw [List.length_map]
    induction outs with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, List.filter_cons, ← ih]
      split <;> simp

lemma toCR_comp {n N : ℕ} (g : MCircuit N) (h : MCircuit n) :
    toCR (comp g h) = compR (toCR g) (toCR h) := by
  unfold comp compR
  dsimp only
  rw [toCR_mk]
  simp only [toCR, List.length_map, List.map_append, List.map_map]
  refine congrArg₂ (mkR n) (congrArg₂ (· ++ ·) rfl (List.map_congr_left (fun gt _ => ?_))) rfl
  cases gt <;> rfl

def sizeC (C : CR) : ℕ := C.2.1.length + C.2.2.length

def padR (S : ℕ) (C : CR) : CR :=
  (C.1, C.2.1 ++ List.replicate (S - sizeC C) (0, 0, 0), C.2.2)

lemma sizeC_toCR {n : ℕ} (C : MCircuit n) : sizeC (toCR C) = C.size := by
  simp [sizeC, toCR, MCircuit.size]

lemma toCR_pad {n : ℕ} (S : ℕ) (C : MCircuit n) : toCR (padTo S C) = padR S (toCR C) := by
  unfold padR
  rw [sizeC_toCR]
  unfold toCR padTo
  simp [toGR]

/-! ### These operations are computable -/

section Comp
variable {α : Type} [Cd α]

lemma fp_gcodeR {w : α → ℕ} {g : α → GR} (hw : Fp w) (hg : Fp g) :
    Fp (fun a => gcodeR (w a) (g a)) := by
  have k : Fp (fun a => (g a).1) := Fp.fst hg
  have i : Fp (fun a => (g a).2.1) := Fp.fst (Fp.snd hg)
  have j : Fp (fun a => (g a).2.2) := Fp.snd (Fp.snd hg)
  exact fp_append (fp_append (fp_cons (fp_const true) (fp_cons (fp_le (fp_const 2) k)
    (fp_cons (fp_odd k) (fp_const [])))) (fp_binW hw i) false) (fp_binW hw j) false

lemma fp_encodeR {C : α → CR} (hC : Fp C) : Fp (fun a => raw (encodeR (C a))) := by
  have n : Fp (fun a => (C a).1) := Fp.fst hC
  have gs : Fp (fun a => (C a).2.1) := Fp.fst (Fp.snd hC)
  have os : Fp (fun a => (C a).2.2) := Fp.snd (Fp.snd hC)
  have s : Fp (fun a => (C a).2.1.length) := fp_length gs (0, 0, 0)
  have w : Fp (fun a => width (C a)) := fp_size (fp_add n s)
  have codes : Fp (fun a => (C a).2.1.map (gcodeR (width (C a)))) :=
    fp_map (g := fun a g => gcodeR (width (C a)) g) gs
      (fp_gcodeR (Fp.onFst w) fp_snd) (0, 0, 0)
  have flat := fp_flatten codes false
  have bs : Fp (fun a => (C a).2.2.map (binW (width (C a)))) :=
    fp_map (g := fun a i => binW (width (C a)) i) os (fp_binW (Fp.onFst w) fp_snd) 0
  have items := fp_append (fp_cons (fp_replicate n (fp_const true))
    (fp_cons (fp_replicate s (fp_const true)) (fp_cons flat (fp_const [])))) bs []
  have raws : Fp (fun a => (([List.replicate (C a).1 true, List.replicate (C a).2.1.length true,
      ((C a).2.1.map (gcodeR (width (C a)))).flatten] ++ (C a).2.2.map (binW (width (C a)))) :
        List (List Bool)).map raw) :=
    fp_map (g := fun _ u => raw u) items (fp_ofList fp_snd) []
  exact fp_tupR raws

lemma fp_parseGate {w M : α → ℕ} {c : α → List Bool} (hw : Fp w) (hM : Fp M) (hc : Fp c) :
    Fp (fun a => parseGate (w a) (M a) (c a)) := by
  have b1 : Fp (fun a => (c a).getD 1 false) := fp_getD hc (fp_const 1) false
  have b2 : Fp (fun a => (c a).getD 2 false) := fp_getD hc (fp_const 2) false
  have kind := fp_add (fp_ite b1 (fp_const 2) (fp_const 0)) (fp_ite b2 (fp_const 1) (fp_const 0))
  have i := fp_valC hM (fp_take hw (fp_drop (fp_const 3) hc) false)
  have j := fp_valC hM (fp_take hw (fp_drop (fp_add (fp_const 3) hw) hc) false)
  exact fp_pair kind (fp_pair i j)

lemma fp_parseItems {l : α → List (List Bool)} (hl : Fp l) : Fp (fun a => parseItems (l a)) := by
  have n : Fp (fun a => ((l a).getD 0 []).length) :=
    fp_length (fp_getD hl (fp_const 0) []) false
  have s : Fp (fun a => ((l a).getD 1 []).length) :=
    fp_length (fp_getD hl (fp_const 1) []) false
  have ns := fp_add n s
  have w := fp_size ns
  have cc : Fp (fun a => (l a).getD 2 []) := fp_getD hl (fp_const 2) []
  have W := fp_add (fp_const 3) (fp_add w w)
  have W2 : Fp (fun a => 3 + 2 * Nat.size (((l a).getD 0 []).length + ((l a).getD 1 []).length)) :=
    W.congr (fun a => by omega)
  have chunk : Fp (fun q : α × ℕ => (((l q.1).getD 2 []).drop
      (q.2 * (3 + 2 * Nat.size (((l q.1).getD 0 []).length + ((l q.1).getD 1 []).length)))).take
      (3 + 2 * Nat.size (((l q.1).getD 0 []).length + ((l q.1).getD 1 []).length))) := by
    have W' : Fp (fun q : α × ℕ => 3 + 2 * Nat.size (((l q.1).getD 0 []).length
        + ((l q.1).getD 1 []).length)) := (Fp.onFst W2)
    exact fp_take W' (fp_drop (fp_mul fp_snd W') (Fp.onFst cc)) false
  have gates := fp_map (g := fun a k => parseGate
      (Nat.size (((l a).getD 0 []).length + ((l a).getD 1 []).length))
      (((l a).getD 0 []).length + ((l a).getD 1 []).length)
      ((((l a).getD 2 []).drop (k * (3 + 2 * Nat.size (((l a).getD 0 []).length
        + ((l a).getD 1 []).length)))).take (3 + 2 * Nat.size (((l a).getD 0 []).length
        + ((l a).getD 1 []).length))))
    (fp_range s) (fp_parseGate (Fp.onFst w) (Fp.onFst ns) chunk) 0
  have outs := fp_map (g := fun a u => valC (((l a).getD 0 []).length + ((l a).getD 1 []).length) u)
    (fp_drop (fp_const 3) hl) (fp_valC (Fp.onFst ns) fp_snd) []
  exact fp_pair n (fp_pair gates outs)

lemma fp_parseC {c : α → List Bool} (hc : Fp c) : Fp (fun a => parseC (c a)) := by
  have items := fp_untup (fp_ofList hc)
  have l : Fp (fun a => (ldc (c a) : List Raw).map unraw) :=
    fp_map (g := fun _ u => unraw u) items (fp_toList fp_snd) (raw [])
  exact fp_parseItems l

lemma fp_gval {v : α → List Bool} {g : α → GR} (hv : Fp v) (hg : Fp g) :
    Fp (fun a => gval (v a) (g a)) := by
  have k : Fp (fun a => (g a).1) := Fp.fst hg
  have i : Fp (fun a => (g a).2.1) := Fp.fst (Fp.snd hg)
  have j : Fp (fun a => (g a).2.2) := Fp.snd (Fp.snd hg)
  have vi := fp_getD hv i false
  have vj := fp_getD hv j false
  refine (fp_ite (fp_eqn k (fp_const 0)) (fp_eqn i (fp_const 1))
    (fp_ite (fp_eqn k (fp_const 1)) (fp_not vi)
      (fp_ite (fp_eqn k (fp_const 2)) (fp_and vi vj) (fp_or vi vj)))).congr (fun a => ?_)
  unfold gval
  simp only [decide_eq_true_eq]

lemma fp_evalR {C : α → CR} {x : α → List Bool} (hC : Fp C) (hx : Fp x) :
    Fp (fun a => evalR (C a) (x a)) := by
  have gs : Fp (fun a => (C a).2.1) := Fp.fst (Fp.snd hC)
  have os : Fp (fun a => (C a).2.2) := Fp.snd (Fp.snd hC)
  have len : ∀ (u : List GR) (v : List Bool),
      (u.foldl (fun vals g => vals ++ [gval vals g]) v).length = v.length + u.length := by
    intro u
    induction u with
    | nil => intro v; rfl
    | cons c u ih => intro v; rw [List.foldl_cons, ih]; simp; omega
  obtain ⟨px, hpx⟩ := hx.len
  obtain ⟨pg, hpg⟩ := gs.len
  have wires : Fp (fun a => (C a).2.1.foldl (fun vals g => vals ++ [gval vals g]) (x a)) := by
    have step : Fp (fun q : α × List Bool × GR => q.2.1 ++ [gval q.2.1 q.2.2]) := by
      have v : Fp (fun q : α × List Bool × GR => q.2.1) := Fp.fst fp_snd
      have g : Fp (fun q : α × List Bool × GR => q.2.2) := Fp.snd fp_snd
      exact fp_append v (fp_cons (fp_gval v g) (fp_const [])) false
    refine fp_foldl (g := fun _ vals g => vals ++ [gval vals g]) gs hx step (0, 0, 0)
      (Polynomial.C 4 * (px + pg)) (fun a k => ?_)
    refine le_trans (sz_listBool_le _) ?_
    rw [len]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)
    · exact le_trans (length_le_sz _) (hpx a)
    · have h1 := length_le_sz ((C a).2.1.take k)
      have h2 := sz_take (C a).2.1 k
      have := hpg a
      omega
  exact fp_map (g := fun a i => ((C a).2.1.foldl (fun vals g => vals ++ [gval vals g]) (x a)).getD i
    false) os (fp_getD (Fp.onFst wires) fp_snd false) 0

lemma fp_relR {N off L w : α → ℕ} (hN : Fp N) (ho : Fp off) (hL : Fp L) (hw : Fp w) :
    Fp (fun a => relR (N a) (off a) (L a) (w a)) :=
  (fp_ite (fp_lt hw hN) (fp_add ho hw) (fp_add (fp_add ho hL) (fp_sub hw hN))).congr (fun a => by
    unfold relR
    simp only [decide_eq_true_eq])

lemma fp_shiftR {N off L : α → ℕ} {g : α → GR} (hN : Fp N) (ho : Fp off) (hL : Fp L)
    (hg : Fp g) : Fp (fun a => shiftR (N a) (off a) (L a) (g a)) := by
  have k : Fp (fun a => (g a).1) := Fp.fst hg
  have i : Fp (fun a => (g a).2.1) := Fp.fst (Fp.snd hg)
  have j : Fp (fun a => (g a).2.2) := Fp.snd (Fp.snd hg)
  refine (fp_ite (fp_eqn k (fp_const 0)) hg
    (fp_ite (fp_eqn k (fp_const 1))
      (fp_pair (fp_const 1) (fp_pair (fp_relR hN ho hL i) (fp_const 0)))
      (fp_pair k (fp_pair (fp_relR hN ho hL i) (fp_relR hN ho hL j))))).congr (fun a => ?_)
  unfold shiftR
  simp only [decide_eq_true_eq]

lemma fp_okR {m : α → ℕ} {g : α → GR} (hm : Fp m) (hg : Fp g) :
    Fp (fun a => okR (m a) (g a)) := by
  have k : Fp (fun a => (g a).1) := Fp.fst hg
  have i : Fp (fun a => (g a).2.1) := Fp.fst (Fp.snd hg)
  have j : Fp (fun a => (g a).2.2) := Fp.snd (Fp.snd hg)
  refine (fp_ite (fp_eqn k (fp_const 0)) (fp_const true)
    (fp_ite (fp_eqn k (fp_const 1)) (fp_lt i hm) (fp_and (fp_lt i hm) (fp_lt j hm)))).congr
    (fun a => ?_)
  unfold okR
  simp only [decide_eq_true_eq]

lemma fp_mkR {n : α → ℕ} {gs : α → List GR} {outs : α → List ℕ} (hn : Fp n) (hg : Fp gs)
    (ho : Fp outs) : Fp (fun a => mkR (n a) (gs a) (outs a)) := by
  have len : Fp (fun a => (gs a).length) := fp_length hg (0, 0, 0)
  have get : Fp (fun q : α × ℕ => (gs q.1).getD q.2 (0, 0, 0)) :=
    fp_getD (Fp.onFst hg) fp_snd _
  have gates := fp_map (g := fun a k => if okR (n a + k) ((gs a).getD k (0, 0, 0))
      then (gs a).getD k (0, 0, 0) else (0, 0, 0)) (fp_range len)
    (fp_ite (fp_okR (fp_add (Fp.onFst hn) fp_snd) get) get (fp_const _)) 0
  have lim := fp_add hn len
  have os := fp_map (g := fun a i => if decide (i < n a + (gs a).length) then [i] else []) ho
    (fp_ite (fp_lt fp_snd (Fp.onFst lim)) (fp_cons fp_snd (fp_const [])) (fp_const [])) 0
  exact fp_pair hn (fp_pair gates (fp_flatten os 0))

lemma fp_compR {g h : α → CR} (hg : Fp g) (hh : Fp h) : Fp (fun a => compR (g a) (h a)) := by
  have hn : Fp (fun a => (h a).1) := Fp.fst hh
  have hgs : Fp (fun a => (h a).2.1) := Fp.fst (Fp.snd hh)
  have hos : Fp (fun a => (h a).2.2) := Fp.snd (Fp.snd hh)
  have gN : Fp (fun a => (g a).1) := Fp.fst hg
  have ggs : Fp (fun a => (g a).2.1) := Fp.fst (Fp.snd hg)
  have gos : Fp (fun a => (g a).2.2) := Fp.snd (Fp.snd hg)
  have off := fp_add hn (fp_length hgs (0, 0, 0))
  have L := fp_length hos 0
  have ors := fp_map (g := fun _ o => ((3, o, o) : GR)) hos
    (fp_pair (fp_const 3) (fp_pair fp_snd fp_snd)) 0
  have shifted := fp_map (g := fun a x => shiftR (g a).1 ((h a).1 + (h a).2.1.length)
      (h a).2.2.length x) ggs
    (fp_shiftR (Fp.onFst gN) (Fp.onFst off) (Fp.onFst L) fp_snd) (0, 0, 0)
  have outs := fp_map (g := fun a w => relR (g a).1 ((h a).1 + (h a).2.1.length)
      (h a).2.2.length w) gos
    (fp_relR (Fp.onFst gN) (Fp.onFst off) (Fp.onFst L) fp_snd) 0
  exact fp_mkR hn (fp_append (fp_append hgs ors (0, 0, 0)) shifted (0, 0, 0)) outs

lemma fp_sizeC {C : α → CR} (hC : Fp C) : Fp (fun a => sizeC (C a)) :=
  fp_add (fp_length (Fp.fst (Fp.snd hC)) (0, 0, 0)) (fp_length (Fp.snd (Fp.snd hC)) 0)

lemma fp_padR {S : α → ℕ} {C : α → CR} (hS : Fp S) (hC : Fp C) :
    Fp (fun a => padR (S a) (C a)) :=
  fp_pair (Fp.fst hC) (fp_pair (fp_append (Fp.fst (Fp.snd hC))
    (fp_replicate (fp_sub hS (fp_sizeC hC)) (fp_const (0, 0, 0))) (0, 0, 0)) (Fp.snd (Fp.snd hC)))

end Comp

end Dev.TM
end NearOptOWF
end

section
/-!
# Claim 4.7: the efficiency clause, the other three clauses, and the whole statement
-/

namespace NearOptOWF

open LaconicBarrier

namespace Dev.Claim47
open Dev.TM KarpLiptonOM

/-- the preparation stage of the sampler: from `[1ⁿ, g, y, k₂, ρ]` to the inverter's input -/
def codeOf (FO : List (List Bool) → List Bool) (lamn Sn : ℕ) (C : CR) (ρ : List Bool) :
    List Bool :=
  if sizeC C ≤ Sn then FO [List.replicate lamn true, encodeR (padR Sn C), ρ]
  else encodeR (padR Sn C)

def hcirc (FL FH : List (List Bool) → List Bool) (I : List (List Bool)) : List Bool :=
  FH [List.replicate (FL [I.getD 0 []]).length true, List.replicate (I.getD 0 []).length true,
    List.replicate (10 * (I.getD 0 []).length) true, I.getD 3 []]

def prep (FL FS FH FO : List (List Bool) → List Bool) (I : List (List Bool)) : List (List Bool) :=
  [List.replicate (I.getD 0 []).length true,
    codeOf FO (FL [I.getD 0 []]).length (FS [I.getD 0 []]).length
      (compR (parseC (I.getD 1 [])) (parseC (hcirc FL FH I))) (I.getD 4 []),
    I.getD 2 []]

def sampler (FL FS FH FO FA : List (List Bool) → List Bool) (I : List (List Bool)) : List Bool :=
  let x := FA (prep FL FS FH FO I ++ [I.getD 5 []])
  let z := evalR (parseC (hcirc FL FH I)) x
  if decide (x.length = (I.getD 0 []).length) &&
      decide (evalR (parseC (I.getD 1 [])) z = I.getD 2 []) then true :: z else [false]

section
variable {FL FS FH FO FA : List (List Bool) → List Bool}

lemma fp_hcirc (hL : Fp FL) (hH : Fp FH) : Fp (hcirc FL FH) := by
  have g : ∀ k, Fp (fun I : List (List Bool) => I.getD k []) :=
    fun k => fp_getD fp_id (fp_const k) []
  have n := fp_length (g 0) false
  have lamn : Fp (fun I : List (List Bool) => (FL [I.getD 0 []]).length) :=
    fp_length (fp_comp hL (fp_cons (g 0) (fp_const [])) :) false
  have args := fp_cons (fp_replicate lamn (fp_const true)) (fp_cons (fp_replicate n (fp_const true))
    (fp_cons (fp_replicate (fp_mul (fp_const 10) n) (fp_const true))
      (fp_cons (g 3) (fp_const []))))
  exact (fp_comp hH args :)

lemma fp_prep (hL : Fp FL) (hS : Fp FS) (hH : Fp FH) (hO : Fp FO) : Fp (prep FL FS FH FO) := by
  have g : ∀ k, Fp (fun I : List (List Bool) => I.getD k []) :=
    fun k => fp_getD fp_id (fp_const k) []
  have n := fp_length (g 0) false
  have lamn : Fp (fun I : List (List Bool) => (FL [I.getD 0 []]).length) :=
    fp_length (fp_comp hL (fp_cons (g 0) (fp_const [])) :) false
  have Sn : Fp (fun I : List (List Bool) => (FS [I.getD 0 []]).length) :=
    fp_length (fp_comp hS (fp_cons (g 0) (fp_const [])) :) false
  have C : Fp (fun I : List (List Bool) =>
      compR (parseC (I.getD 1 [])) (parseC (hcirc FL FH I))) :=
    fp_compR (fp_parseC (g 1)) (fp_parseC (fp_hcirc hL hH))
  have enc : Fp (fun I : List (List Bool) => encodeR (padR (FS [I.getD 0 []]).length
      (compR (parseC (I.getD 1 [])) (parseC (hcirc FL FH I))))) :=
    (fp_toList (fp_encodeR (fp_padR Sn C)) :)
  have args := fp_cons (fp_replicate lamn (fp_const true)) (fp_cons enc
    (fp_cons (g 4) (fp_const [])))
  have obf : Fp (fun I : List (List Bool) => FO [List.replicate (FL [I.getD 0 []]).length true,
      encodeR (padR (FS [I.getD 0 []]).length
        (compR (parseC (I.getD 1 [])) (parseC (hcirc FL FH I)))), I.getD 4 []]) :=
    (fp_comp hO args :)
  have code : Fp (fun I : List (List Bool) => codeOf FO (FL [I.getD 0 []]).length
      (FS [I.getD 0 []]).length (compR (parseC (I.getD 1 [])) (parseC (hcirc FL FH I)))
      (I.getD 4 [])) := by
    refine (fp_ite (fp_le (fp_sizeC C) Sn) obf enc).congr (fun I => ?_)
    unfold codeOf
    simp only [decide_eq_true_eq]
  exact fp_cons (fp_replicate n (fp_const true)) (fp_cons code (fp_cons (g 2) (fp_const [])))

lemma fp_sampler (hL : Fp FL) (hS : Fp FS) (hH : Fp FH) (hO : Fp FO) (hA : Fp FA) :
    Fp (sampler FL FS FH FO FA) := by
  have g : ∀ k, Fp (fun I : List (List Bool) => I.getD k []) :=
    fun k => fp_getD fp_id (fp_const k) []
  have n := fp_length (g 0) false
  have x : Fp (fun I : List (List Bool) => FA (prep FL FS FH FO I ++ [I.getD 5 []])) :=
    (fp_comp hA (fp_append (fp_prep hL hS hH hO) (fp_cons (g 5) (fp_const [])) []) :)
  have z : Fp (fun I : List (List Bool) =>
      evalR (parseC (hcirc FL FH I)) (FA (prep FL FS FH FO I ++ [I.getD 5 []]))) :=
    fp_evalR (fp_parseC (fp_hcirc hL hH)) x
  have c1 := fp_eqn (fp_length x false) n
  have c2 := fp_listEq (fp_evalR (fp_parseC (g 1)) z) (g 2)
  exact fp_ite (fp_and c1 c2) (fp_cons (fp_const true) z) (fp_const [false])

end

/-- what the five given machines compute -/
structure Machines (O : MIOScheme) (H : PPRF) (Astar : Inverter) (lam S : ℕ → ℕ) where
  FL : List (List Bool) → List Bool
  FS : List (List Bool) → List Bool
  FH : List (List Bool) → List Bool
  FO : List (List Bool) → List Bool
  FA : List (List Bool) → List Bool
  fpL : Fp FL
  fpS : Fp FS
  fpH : Fp FH
  fpO : Fp FO
  fpA : Fp FA
  eL : ∀ n, FL [unary n] = unary (lam n)
  eS : ∀ n, FS [unary n] = unary (S n)
  eH : ∀ (l n k : ℕ) (key : Fin (H.keyLen l n k) → Bool),
    FH [unary l, unary n, unary k, bits key] = (H.circ l n k key).code
  eO : ∀ (l n : ℕ) (C : MCircuit n) (ρ : Fin (O.coins l n C.size) → Bool),
    FO [unary l, C.code, bits ρ] = (O.obf l n C ρ).code
  eA : ∀ (inp : List (List Bool))
    (r : Fin (Astar.coins (tupleEnc inp).length) → Bool),
    FA (inp ++ [bits r]) = Astar.run inp (bits r)

lemma machines (O : MIOScheme) (hO : O.IsSubexpIO) (H : PPRF) (hH : H.IsSubexpPPRF)
    (Astar : Inverter) (hA : Astar.IsPPT) (lam S : ℕ → ℕ) (hlam : IsPolyLen lam)
    (hS : IsPolyLen S) : Nonempty (Machines O H Astar lam S) := by
  obtain ⟨FL, fpL, eL⟩ := fp_of_polyTime hlam.2
  obtain ⟨FS, fpS, eS⟩ := fp_of_polyTime hS.2
  obtain ⟨FH, fpH, eH⟩ := fp_of_polyTime hH.2.1
  obtain ⟨FO, fpO, eO⟩ := fp_of_polyTime hO.2.1
  obtain ⟨FA, fpA, eA⟩ := fp_of_polyTime hA.2
  exact ⟨⟨FL, FS, FH, FO, FA, fpL, fpS, fpH, fpO, fpA, eL, eS,
    fun l n k key => eH ⟨l, n, k, key⟩, fun l n C ρ => eO ⟨l, n, C, ρ⟩,
    fun inp r => eA ⟨inp, r⟩⟩⟩

section
variable {O : MIOScheme} {H : PPRF} {Astar : Inverter} {lam S : ℕ → ℕ}
  (W : Machines O H Astar lam S)
include W

lemma hcirc_eq (n : ℕ) (a b : List Bool) (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool)
    (t : List (List Bool)) :
    hcirc W.FL W.FH ([unary n, a, b, bits k₂] ++ t) = (H.circ (lam n) n (10 * n) k₂).code := by
  unfold hcirc
  simp only [List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  have l : (unary n).length = n := by simp [unary]
  rw [W.eL, l]
  have l2 : (unary (lam n)).length = lam n := by simp [unary]
  rw [l2]
  exact W.eH _ _ _ _

lemma prep_eq (n : ℕ) (g : MCircuit (10 * n)) (y : List Bool)
    (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool) (ρ : Fin (O.coins (lam n) n (S n)) → Bool)
    (t : List (List Bool)) :
    prep W.FL W.FS W.FH W.FO ([unary n, g.code, y, bits k₂, bits ρ] ++ t)
      = sampInput O H (lam n) (S n) n g y k₂ ρ := by
  have hc : hcirc W.FL W.FH ([unary n, g.code, y, bits k₂, bits ρ] ++ t)
      = (H.circ (lam n) n (10 * n) k₂).code := by
    exact hcirc_eq W n g.code y k₂ (bits ρ :: t)
  unfold prep sampInput
  rw [hc]
  simp only [List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  have l : (unary n).length = n := by simp [unary]
  rw [W.eL, W.eS, l]
  have l2 : (unary (lam n)).length = lam n := by simp [unary]
  have l3 : (unary (S n)).length = S n := by simp [unary]
  rw [l2, l3, parseC_code, parseC_code, ← toCR_comp]
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ rfl)
  set C := comp g (H.circ (lam n) n (10 * n) k₂) with hC
  unfold codeOf
  rw [sizeC_toCR, ← toCR_pad, encodeR_eq]
  split
  · rename_i h
    have hs := Dev.Hybrid.padTo_size (S n) C h
    rw [Dev.Hybrid.obfPad_eq O (lam n) n (S n) C ρ hs]
    have := W.eO (lam n) n (padTo (S n) C) (fun i => ρ (Fin.cast (congrArg (O.coins (lam n) n) hs) i))
    rw [Dev.Hybrid.bits_cast] at this
    exact this
  · rename_i h
    have hs : ¬ (padTo (S n) C).size = S n := by
      have e : (padTo (S n) C).size = C.size + (S n - C.size) := by
        unfold padTo MCircuit.size
        simp only [List.length_append, List.length_replicate]
        omega
      omega
    unfold obfPad
    rw [dif_neg hs]

lemma sampler_eq (n : ℕ) (g : MCircuit (10 * n)) (y : List Bool)
    (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool) (ρ : Fin (O.coins (lam n) n (S n)) → Bool)
    (r : Fin (Astar.coins (tupleEnc (sampInput O H (lam n) (S n) n g y k₂ ρ)).length) → Bool) :
    sampler W.FL W.FS W.FH W.FO W.FA [unary n, g.code, y, bits k₂, bits ρ, bits r]
      = match sampRun O H Astar (lam n) (S n) n g y k₂ ρ (bits r) with
        | none => [false]
        | some z => true :: z := by
  have hp : prep W.FL W.FS W.FH W.FO [unary n, g.code, y, bits k₂, bits ρ, bits r]
      = sampInput O H (lam n) (S n) n g y k₂ ρ := prep_eq W n g y k₂ ρ [bits r]
  have hc : hcirc W.FL W.FH [unary n, g.code, y, bits k₂, bits ρ, bits r]
      = (H.circ (lam n) n (10 * n) k₂).code := hcirc_eq W n g.code y k₂ [bits ρ, bits r]
  unfold sampler sampRun
  rw [hp, hc]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [W.eA, parseC_code, parseC_code, evalR_toCR, evalR_toCR]
  have l : (unary n).length = n := by simp [unary]
  rw [l]
  generalize Astar.run (sampInput O H (lam n) (S n) n g y k₂ ρ) (bits r) = x
  by_cases h : x.length = n ∧ g.eval ((H.circ (lam n) n (10 * n) k₂).eval x) = y
  · rw [if_pos h, if_pos (by rw [decide_eq_true h.1, decide_eq_true h.2]; rfl)]
  · rw [if_neg h, if_neg (by rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact h)]

end

lemma length_tupleEnc3 (a b c : List Bool) :
    (tupleEnc [a, b, c]).length = a.length + b.length + c.length + 2 := by
  have : tupleEnc [a, b, c] = a.map some ++ [none] ++ b.map some ++ [none] ++ c.map some := by
    simp [tupleEnc, List.intercalate]
  rw [this]
  simp only [List.length_append, List.length_map, List.length_singleton]
  omega

/-- **Claim 4.7, clause 1**: the sampler is a polynomial-time algorithm. -/
theorem claim47_efficiency (O : MIOScheme) (hO : O.IsSubexpIO) (G H : PPRF) (hG : G.IsSubexpPPRF)
    (hH : H.IsSubexpPPRF) (m : ℕ → ℕ) (hm : IsPolyLen m) (δ : ℝ) (hδ : 0 < δ) (Astar : Inverter)
    (hA : Astar.IsPPT) :
    (∀ lam S : ℕ → ℕ, IsPolyLen lam → IsPolyLen S →
      (∃ q : Polynomial ℕ, ∀ (n : ℕ) (g : MCircuit (10 * n)) (y : List Bool)
          (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool) (ρ : Fin (O.coins (lam n) n (S n)) → Bool),
          H.keyLen (lam n) n (10 * n) + O.coins (lam n) n (S n) +
              Astar.coins (KarpLiptonOM.tupleEnc (sampInput O H (lam n) (S n) n g y k₂ ρ)).length ≤
            q.eval (KarpLiptonOM.tupleEnc [unary n, g.code, y]).length) ∧
      PolyTimeOn (ι := (n : ℕ) × (g : MCircuit (10 * n)) × (y : List Bool) ×
          (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool) × (ρ : Fin (O.coins (lam n) n (S n)) → Bool) ×
          (Fin (Astar.coins (KarpLiptonOM.tupleEnc (sampInput O H (lam n) (S n) n g y k₂ ρ)).length) →
            Bool))
        (fun i => [unary i.1, i.2.1.code, i.2.2.1, bits i.2.2.2.1, bits i.2.2.2.2.1, bits i.2.2.2.2.2])
        (fun i => match sampRun O H Astar (lam i.1) (S i.1) i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1
            (bits i.2.2.2.2.2) with
          | none => [false]
          | some z => true :: z)) := by
  intro lam S hlam hS
  obtain ⟨W⟩ := machines O hO H hH Astar hA lam S hlam hS
  refine ⟨?_, ?_⟩
  · obtain ⟨qk, hqk⟩ := hH.1
    obtain ⟨qo, hqo⟩ := hO.1
    obtain ⟨qa, hqa⟩ := hA.1
    obtain ⟨ql, hql⟩ := hlam.1
    obtain ⟨qs, hqs⟩ := hS.1
    obtain ⟨pp, hpp⟩ := (fp_prep W.fpL W.fpS W.fpH W.fpO).len
    set Qk : Polynomial ℕ := qk.comp (ql + Polynomial.C 11 * Polynomial.X) with hQk
    set Qo : Polynomial ℕ := qo.comp (ql + Polynomial.X + qs) with hQo
    set P : Polynomial ℕ := Polynomial.C 8 * (Polynomial.C 2 * Polynomial.X + Qk + Qo)
      + Polynomial.C 10 with hP
    refine ⟨Qk + Qo + qa.comp (pp.comp P), fun n g y k₂ ρ => ?_⟩
    set N := (tupleEnc [unary n, g.code, y]).length with hN
    have eN : N = n + g.code.length + y.length + 2 := by
      rw [hN, length_tupleEnc3]
      simp [unary]
    have h1 : H.keyLen (lam n) n (10 * n) ≤ Qk.eval N := by
      refine le_trans (hqk _ _ _) ?_
      rw [hQk, Polynomial.eval_comp]
      refine poly_mono qk ?_
      have := le_trans (hql n) (poly_mono ql (show n ≤ N by omega))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have h2 : O.coins (lam n) n (S n) ≤ Qo.eval N := by
      refine le_trans (hqo _ _ _) ?_
      rw [hQo, Polynomial.eval_comp]
      refine poly_mono qo ?_
      have := le_trans (hql n) (poly_mono ql (show n ≤ N by omega))
      have := le_trans (hqs n) (poly_mono qs (show n ≤ N by omega))
      simp only [Polynomial.eval_add, Polynomial.eval_X]
      omega
    have h3 : (tupleEnc (sampInput O H (lam n) (S n) n g y k₂ ρ)).length ≤ pp.eval (P.eval N) := by
      have e := prep_eq W n g y k₂ ρ []
      rw [List.append_nil] at e
      have M : OracleTM := (hA.2.choose_spec).choose
      refine le_trans (Dev.TM.length_tupleEnc M _) ?_
      rw [← e]
      refine le_trans (hpp _) (poly_mono pp ?_)
      have s : ∀ u : List Bool, sz u ≤ 4 * u.length := sz_listBool_le
      have s1 := s (unary n)
      have s2 := s g.code
      have s3 := s y
      have s4 := s (bits k₂)
      have s5 := s (bits ρ)
      have l1 : (unary n).length = n := by simp [unary]
      have l4 : (bits k₂).length = H.keyLen (lam n) n (10 * n) := by simp [bits]
      have l5 : (bits ρ).length = O.coins (lam n) n (S n) := by simp [bits]
      simp only [sz_cons, sz_nil]
      rw [hP]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have h4 := le_trans (hqa _) (poly_mono qa h3)
    simp only [Polynomial.eval_add, Polynomial.eval_comp]
    omega
  · have key : Fp (fun u : List Raw => raw (sampler W.FL W.FS W.FH W.FO W.FA (u.map unraw))) := by
      have l : Fp (fun u : List Raw => u.map unraw) :=
        fp_map (g := fun _ v => unraw v) (l := fun u : List Raw => u) fp_id
          (fp_toList (fp_snd (α := List Raw) (β := Raw)) :) (raw [])
      exact fp_ofList (fp_comp (fp_sampler W.fpL W.fpS W.fpH W.fpO W.fpA) l :)
    refine polyTime_of_pf _ _ (f := fun x => unraw (raw (sampler W.FL W.FS W.FH W.FO W.FA
      ((ldc x : List Raw).map unraw)))) key (fun i => by simp) (fun i => ?_)
    obtain ⟨n, g, y, k₂, ρ, r⟩ := i
    dsimp only
    have e : ∀ l : List (List Bool), (ldc (tupl l) : List Raw).map unraw = l := by
      intro l
      have : tupl l = lcd (l.map raw : List Raw) := by
        unfold tupl lcd
        rw [List.flatMap_map]
        rfl
      rw [this, ldc_lcd, List.map_map]
      exact List.map_id _
    rw [e]
    exact sampler_eq W n g y k₂ ρ r

end Dev.Claim47

/-- Claim 4.7, with the type of the published statement. -/
theorem chk_claim_4_7 (O : MIOScheme) (hO : O.IsSubexpIO) (G H : PPRF) (hG : G.IsSubexpPPRF)
    (hH : H.IsSubexpPPRF) (m : ℕ → ℕ) (hm : IsPolyLen m) (δ : ℝ) (hδ : 0 < δ) (Astar : Inverter)
    (hA : Astar.IsPPT) :
    (∀ lam S : ℕ → ℕ, IsPolyLen lam → IsPolyLen S →
      (∃ q : Polynomial ℕ, ∀ (n : ℕ) (g : MCircuit (10 * n)) (y : List Bool)
          (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool) (ρ : Fin (O.coins (lam n) n (S n)) → Bool),
          H.keyLen (lam n) n (10 * n) + O.coins (lam n) n (S n) +
              Astar.coins (KarpLiptonOM.tupleEnc (sampInput O H (lam n) (S n) n g y k₂ ρ)).length ≤
            q.eval (KarpLiptonOM.tupleEnc [unary n, g.code, y]).length) ∧
      PolyTimeOn (ι := (n : ℕ) × (g : MCircuit (10 * n)) × (y : List Bool) ×
          (k₂ : Fin (H.keyLen (lam n) n (10 * n)) → Bool) × (ρ : Fin (O.coins (lam n) n (S n)) → Bool) ×
          (Fin (Astar.coins (KarpLiptonOM.tupleEnc (sampInput O H (lam n) (S n) n g y k₂ ρ)).length) →
            Bool))
        (fun i => [unary i.1, i.2.1.code, i.2.2.1, bits i.2.2.2.1, bits i.2.2.2.2.1, bits i.2.2.2.2.2])
        (fun i => match sampRun O H Astar (lam i.1) (S i.1) i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1
            (bits i.2.2.2.2.2) with
          | none => [false]
          | some z => true :: z)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (S₀ : Polynomial ℕ), ∀ lam S : ℕ → ℕ,
      (∃ r : Polynomial ℕ, ∀ n, lam n ≤ r.eval n ∧ S n ≤ r.eval n) →
      (∀ n, (n + m n) ^ k₀ ≤ lam n) → (∀ n, S₀.eval (lam n + n + m n) ≤ S n) →
      (∀ᶠ n : ℕ in Filter.atTop,
        (2 : ℝ) ^ ((n : ℝ) ^ (3 * δ) - ((min n (m n) : ℕ) : ℝ)) <
            invProb (famHprime O G H lam S m) Astar n →
          (2 : ℝ) ^ ((n : ℝ) ^ (2 * δ) - (m n : ℝ)) ≤
            coinAvg (G.keyLen (lam n) (10 * n) (m n)) (fun k₁ => coinAvg (m n) (fun y =>
              ∑ z : Fin (10 * n) → Bool,
                if (G.circ (lam n) (10 * n) (m n) k₁).eval (List.ofFn z) = bits y then
                  sampA O H Astar (lam n) (S n) n (G.circ (lam n) (10 * n) (m n) k₁) (bits y) (some z)
                else 0))) ∧
      (∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ g g' : MCircuit (10 * n), FunEquiv g g' →
        g.size ≤ p.eval n → g'.size ≤ p.eval n →
        g.size + S₀.eval (lam n + n + m n) ≤ S n → g'.size + S₀.eval (lam n + n + m n) ≤ S n →
        ∀ y : List Bool,
          HybridXorLift.tvDist (sampA O H Astar (lam n) (S n) n g y) (sampA O H Astar (lam n) (S n) n g' y) ≤
            2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c)) ∧
      (∀ p : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ g : MCircuit (10 * n),
        g.size ≤ p.eval n → g.size + S₀.eval (lam n + n + m n) ≤ S n →
        ∀ y : List Bool, (∃ z : Fin (10 * n) → Bool, g.eval (List.ofFn z) = y) →
          HybridXorLift.tvDist (sampA O H Astar (lam n) (S n) n g y)
              (idealDist g y (sampA O H Astar (lam n) (S n) n g y none)) ≤
            2 ^ (10 * n) * (2 : ℝ) ^ (-((lam n : ℕ) : ℝ) ^ c))  :=
  ⟨Dev.Claim47.claim47_efficiency O hO G H hG hH m hm δ hδ Astar hA,
    Dev.Claim47.claim47_security O hO G H hG hH m hm δ hδ Astar hA⟩

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_claim_4_7 := @NearOptOWF.chk_claim_4_7
