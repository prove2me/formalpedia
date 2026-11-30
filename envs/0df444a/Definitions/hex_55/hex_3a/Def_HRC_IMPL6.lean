-- Prove2me | Definitions.hex_55.hex_3a.Def_HRC_IMPL6
-- name    : HRC_IMPL6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:54:51.143488+00:00
-- url     : https://prove2.me/theorems/553a57d4-0c2b-562a-a4e3-52477557ffff
-- title:
--   Hypergraph recovery library, part IMPL6 (IMPL)
-- statement:
--   Part `HRC_IMPL6` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.ALG.Gen`: IMPL-ALG / Gen — generic `PL` combinators with the whole input as parameter
--
--   - `Solutions.IMPL.ALG.Graph`: IMPL-ALG / Graph — ranges, labels, closure reachability `reachL`, neighbourhoods `nbhdL`
--
--   - `Solutions.IMPL.ALG.Sep`: IMPL-ALG / Sep — the separator scan `sepScan` (simplification S1)
--
--   - `Solutions.IMPL.ALG.Query`: IMPL-ALG / Query — the component-query phase `scanQ`
--
--   - `Solutions.IMPL.ALG.Layer`: IMPL-ALG / Layer — `ProcessEdge`: layers, `meets2`, `firstLayer`, `mergeL`
--
--   - `Solutions.IMPL.ALG.LoopA`: IMPL-ALG / LoopA — first-order readers, one pass of Algorithm 1 (`passP`)
--
--   - `Solutions.IMPL.ALG.LoopB`: IMPL-ALG / LoopB — the main loop of Algorithm 1 and its certificate
--
--   - `Solutions.IMPL.ALG.LoopC`: IMPL-ALG / LoopC — the measure `ΦL` and the certificate of Algorithm 1 (`alg1P_pl`)
--
--   - `Solutions.IMPL.AGM.Hash`: IMPL-AGM / Hash — certificates for seeds, the GF hash, `keep` and the coefficient rows
--
--   - `Solutions.IMPL.AGM.Arith`: IMPL-AGM / Arith — binary division and residue-triple arithmetic (`LS`)
--
--   - `Solutions.IMPL.SYN.InLev`: IMPL/SYN/InLev — field levels `levA n`, `levB n r` of SYN's label data
--
--   - `Solutions.IMPL.SYN.GShape`: IMPL/SYN/GShape — arithmetic for the Φ-shape lemmas
--
--   It builds on the parts `HRC_IMPL4`, `HRC_IMPL5`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_32.hex_cb.Def_HRC_IMPL4
import Definitions.hex_53.hex_48.Def_HRC_IMPL5

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL
variable {Y A S B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem pl1 {α β : Type} {s : α × β → ℕ} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool} :
    PL s (fun x : α × β => x.1) (encPair e₁ e₂) e₁ := PL.fst' PL.id
theorem pl2 {α β : Type} {s : α × β → ℕ} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool} :
    PL s (fun x : α × β => x.2) (encPair e₁ e₂) e₂ := PL.snd' PL.id
theorem PL.and' {a b : Y → Bool} (ha : PL sz a encY encBool) (hb : PL sz b encY encBool) :
    PL sz (fun y => a y && b y) encY encBool := PL.ls₂ LS.and ha hb
theorem PL.or' {a b : Y → Bool} (ha : PL sz a encY encBool) (hb : PL sz b encY encBool) :
    PL sz (fun y => a y || b y) encY encBool := PL.ls₂ LS.or ha hb
theorem PL.not' {a : Y → Bool} (ha : PL sz a encY encBool) :
    PL sz (fun y => !a y) encY encBool := PL.ls LS.not ha
theorem PL.isSome' {encA : A ↪ List Bool} {o : Y → Option A} (h : PL sz o encY (encOption encA)) :
    PL sz (fun y => (o y).isSome) encY encBool := PL.ls FLOW.LS.optionIsSome h
theorem PL.getD' {encA : A ↪ List Bool} {o : Y → Option A} (d : A)
    (h : PL sz o encY (encOption encA)) : PL sz (fun y => (o y).getD d) encY encA :=
  PL.ls (FLOW.LS.optionGetD d) h
theorem PL.some' {encA : A ↪ List Bool} {f : Y → A} (h : PL sz f encY encA) :
    PL sz (fun y => some (f y)) encY (encOption encA) := PL.ls FLOW.LS.someP h
theorem PL.natEq' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => decide (a y = b y)) encY encBool := PL.ls₂ LS.natEq ha hb
theorem PL.natLt' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => decide (a y < b y)) encY encBool := PL.ls₂ LS.natLt ha hb
theorem PL.natLe' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => decide (a y ≤ b y)) encY encBool := PL.ls₂ LS.natLe ha hb
theorem PL.natAdd' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => a y + b y) encY Turing.MultiTapeTM.encNat := PL.ls₂ LS.natAdd ha hb
theorem PL.natMul' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => a y * b y) encY Turing.MultiTapeTM.encNat := PL.ls₂ LS.natMul ha hb
theorem PL.natSub' {a b : Y → ℕ} (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => a y - b y) encY Turing.MultiTapeTM.encNat := PL.ls₂ LS.natSub hb ha
theorem PL.contains' {l : Y → List ℕ} {a : Y → ℕ} (hl : PL sz l encY (encList Turing.MultiTapeTM.encNat))
    (ha : PL sz a encY Turing.MultiTapeTM.encNat) : PL sz (fun y => (l y).contains (a y)) encY encBool :=
  PL.ls₂ FLOW.LS.natContains ha hl
theorem PL.eqL {encA : A ↪ List Bool} [DecidableEq A] {a b : Y → A} (ha : PL sz a encY encA)
    (hb : PL sz b encY encA) : PL sz (fun y => decide (a y = b y)) encY encBool :=
  PL.ls₂ LS.eq ha hb
theorem PL.length' {encA : A ↪ List Bool} {l : Y → List A} (hl : PL sz l encY (encList encA)) :
    PL sz (fun y => (l y).length) encY Turing.MultiTapeTM.encNat := PL.ls FLOW.LS.length hl
theorem PL.headD' {encA : A ↪ List Bool} {l : Y → List A} (d : A)
    (hl : PL sz l encY (encList encA)) : PL sz (fun y => (l y).headD d) encY encA :=
  PL.ls (LS.headD d) hl
theorem PL.isEmpty' {encA : A ↪ List Bool} {l : Y → List A} (hl : PL sz l encY (encList encA)) :
    PL sz (fun y => (l y).isEmpty) encY encBool := PL.ls LS.isEmpty hl
theorem PL.append' {encA : A ↪ List Bool} {l₁ l₂ : Y → List A} (h₁ : PL sz l₁ encY (encList encA))
    (h₂ : PL sz l₂ encY (encList encA)) : PL sz (fun y => l₁ y ++ l₂ y) encY (encList encA) :=
  PL.ls₂ FLOW.LS.listAppend h₁ h₂
theorem PL.snoc' {encA : A ↪ List Bool} {l : Y → List A} {a : Y → A}
    (hl : PL sz l encY (encList encA)) (ha : PL sz a encY encA) :
    PL sz (fun y => l y ++ [a y]) encY (encList encA) := PL.ls₂ FLOW.LS.snoc hl ha
theorem PL.foldW {encA : A ↪ List Bool} {encS : S ↪ List Bool}
    {list : Y → List A} {init : Y → S} {step : Y → S → A → S}
    (hlist : PL sz list encY (encList encA)) (hinit : PL sz init encY encS)
    (hstep : PL (fun q : (Y × S) × A => sz q.1.1) (fun q => step q.1.1 q.1.2 q.2)
      (encPair (encPair encY encS) encA) encS)
    (hstate : ∃ c, ∀ y, ∀ i ≤ (list y).length,
      (encS (((list y).take i).foldl (step y) (init y))).length ≤ c * (sz y + (encY y).length + 1)) :
    PL sz (fun y => (list y).foldl (step y) (init y)) encY encS :=
  PL.foldlWith (par := fun y => y) PL.id hlist hinit hstep hstate
    ⟨1, fun y i _ => by dsimp only; omega⟩
theorem lift_t {encA : A ↪ List Bool} {encS : S ↪ List Bool} {encB : B ↪ List Bool}
    {t : Y → A → B}
    (ht : PL (fun q : Y × A => sz q.1) (fun q => t q.1 q.2) (encPair encY encA) encB) :
    PL (fun q : (Y × S) × A => sz q.1.1) (fun q => t q.1.1 q.2)
      (encPair (encPair encY encS) encA) encB :=
  ht.comp_le (g := fun q : (Y × S) × A => (q.1.1, q.2)) ((PL.fst' pl1).prod pl2) (fun _ => le_rfl)
theorem foldl_or_eq (t : A → Bool) : ∀ (l : List A) (b : Bool),
    l.foldl (fun b a => b || t a) b = (b || l.any t)
  | [], b => by simp
  | a :: l, b => by rw [List.foldl_cons, foldl_or_eq t l]; simp [Bool.or_assoc]
theorem foldl_and_eq (t : A → Bool) : ∀ (l : List A) (b : Bool),
    l.foldl (fun b a => b && t a) b = (b && l.all t)
  | [], b => by simp
  | a :: l, b => by rw [List.foldl_cons, foldl_and_eq t l]; simp [Bool.and_assoc]
theorem PL.anyW {encA : A ↪ List Bool} {list : Y → List A} {t : Y → A → Bool}
    (hlist : PL sz list encY (encList encA))
    (ht : PL (fun q : Y × A => sz q.1) (fun q => t q.1 q.2) (encPair encY encA) encBool) :
    PL sz (fun y => (list y).any (t y)) encY encBool := by
  have h := PL.foldW (encS := encBool) (step := fun y b a => b || t y a) (init := fun _ => false)
    hlist (PL.const false) (PL.or' (PL.snd' pl1) (lift_t ht))
    ⟨1, fun y i _ => by cases ((list y).take i).foldl (fun b a => b || t y a) false <;> simp⟩
  exact h.congr fun y => by rw [foldl_or_eq]; simp
theorem PL.allW {encA : A ↪ List Bool} {list : Y → List A} {t : Y → A → Bool}
    (hlist : PL sz list encY (encList encA))
    (ht : PL (fun q : Y × A => sz q.1) (fun q => t q.1 q.2) (encPair encY encA) encBool) :
    PL sz (fun y => (list y).all (t y)) encY encBool := by
  have h := PL.foldW (encS := encBool) (step := fun y b a => b && t y a) (init := fun _ => true)
    hlist (PL.const true) (PL.and' (PL.snd' pl1) (lift_t ht))
    ⟨1, fun y i _ => by cases ((list y).take i).foldl (fun b a => b && t y a) true <;> simp⟩
  exact h.congr fun y => by rw [foldl_and_eq]; simp
theorem foldl_filter_eq (t : A → Bool) : ∀ (l acc : List A),
    l.foldl (fun acc a => if t a then acc ++ [a] else acc) acc = acc ++ l.filter t
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_filter_eq t l]
    by_cases h : t a <;> simp [h, List.filter_cons]
theorem PL.filterW {encA : A ↪ List Bool} {list : Y → List A} {t : Y → A → Bool}
    (hlist : PL sz list encY (encList encA))
    (ht : PL (fun q : Y × A => sz q.1) (fun q => t q.1 q.2) (encPair encY encA) encBool) :
    PL sz (fun y => (list y).filter (t y)) encY (encList encA) := by
  obtain ⟨c, hc⟩ := hlist.length_le
  have h := PL.foldW (encS := encList encA)
    (step := fun y acc a => if t y a then acc ++ [a] else acc) (init := fun _ => [])
    hlist (PL.const []) (PL.ite (lift_t ht) (PL.snoc' (PL.snd' pl1) pl2) (PL.snd' pl1))
    ⟨c, fun y i _ => by
      rw [foldl_filter_eq, List.nil_append]
      have h1 := length_encList_sublist encA (List.filter_sublist (p := t y) (l := (list y).take i))
      have h2 := length_encList_take_le encA (list y) i
      have h3 := hc y
      dsimp only at h3
      omega⟩
  exact h.congr fun y => by rw [foldl_filter_eq, List.nil_append]
theorem foldl_findSome_eq (f : A → Option B) : ∀ (l : List A) (acc : Option B),
    l.foldl (fun acc a => if acc.isSome then acc else f a) acc =
      if acc.isSome then acc else l.findSome? f
  | [], acc => by cases acc <;> simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_findSome_eq f l]
    cases acc with
    | some b => simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.findSome?_cons]
      cases f a <;> simp
theorem foldl_findSome_mem (f : A → Option B) (P : Option B → Prop) : ∀ (l : List A)
    (_ : ∀ a ∈ l, P (f a)) (acc : Option B), P acc →
      P (l.foldl (fun acc a => if acc.isSome then acc else f a) acc)
  | [], _, _, h => h
  | a :: l, hf, acc, h => by
    rw [List.foldl_cons]
    refine foldl_findSome_mem f P l (fun b hb => hf b (List.mem_cons_of_mem _ hb)) _ ?_
    split_ifs
    · exact h
    · exact hf a (List.mem_cons_self ..)
theorem PL.findSomeW {encA : A ↪ List Bool} {encB : B ↪ List Bool} {list : Y → List A}
    {f : Y → A → Option B} (hlist : PL sz list encY (encList encA))
    (hf : PL (fun q : Y × A => sz q.1) (fun q => f q.1 q.2) (encPair encY encA) (encOption encB)) :
    PL sz (fun y => (list y).findSome? (f y)) encY (encOption encB) := by
  obtain ⟨c, hc⟩ := hlist.length_le
  obtain ⟨c', hc'⟩ := hf.length_le
  have h := PL.foldW (encS := encOption encB)
    (step := fun y acc a => if acc.isSome then acc else f y a) (init := fun _ => none)
    hlist (PL.const none) (PL.ite (PL.isSome' (PL.snd' pl1)) (PL.snd' pl1) (lift_t hf))
    ⟨c' * (c + 3), fun y i _ => by
      refine foldl_findSome_mem (f y)
        (fun o => (encOption encB o).length ≤ c' * (c + 3) * (sz y + (encY y).length + 1))
        _ (fun a ha => ?_) none (by simp [encOption_none])
      have h1 := hc' (y, a)
      have h2 := hc y
      have h3 := length_le_encList_of_mem encA (List.mem_of_mem_take ha)
      simp only [length_encPair] at h1
      dsimp only at h1 h2 ⊢
      nlinarith⟩
  exact h.congr fun y => by rw [foldl_findSome_eq]; simp
theorem foldl_count_eq (t : A → Bool) : ∀ (l : List A) (c : ℕ),
    l.foldl (fun c a => if t a then c + 1 else c) c = c + l.countP t
  | [], c => by simp
  | a :: l, c => by
    rw [List.foldl_cons, foldl_count_eq t l]
    by_cases h : t a <;> simp [h, List.countP_cons] <;> omega
theorem PL.countW {encA : A ↪ List Bool} {list : Y → List A} {t : Y → A → Bool}
    (hlist : PL sz list encY (encList encA))
    (ht : PL (fun q : Y × A => sz q.1) (fun q => t q.1 q.2) (encPair encY encA) encBool) :
    PL sz (fun y => (list y).countP (t y)) encY Turing.MultiTapeTM.encNat := by
  obtain ⟨c, hc⟩ := hlist.length_le
  have h := PL.foldW (encS := Turing.MultiTapeTM.encNat)
    (step := fun y n a => if t y a then n + 1 else n) (init := fun _ => 0)
    hlist (PL.const 0) (PL.ite (lift_t ht) (PL.natAdd' (PL.snd' pl1) (PL.const 1)) (PL.snd' pl1))
    ⟨c, fun y i _ => by
      rw [foldl_count_eq, zero_add, encNat_apply]
      have h1 := FLOW.length_bits_le_self (((list y).take i).countP (t y))
      have h2 := List.countP_le_length (p := t y) (l := (list y).take i)
      have h3 := length_le_length_encList encA ((list y).take i)
      have h4 := length_encList_take_le encA (list y) i
      have h5 := hc y
      dsimp only at h5
      omega⟩
  exact h.congr fun y => by rw [foldl_count_eq, zero_add]
theorem PL.mapW {encA : A ↪ List Bool} {encB : B ↪ List Bool} {list : Y → List A}
    {f : Y → A → B} (hlist : PL sz list encY (encList encA))
    (hf : PL (fun q : Y × A => sz q.1) (fun q => f q.1 q.2) (encPair encY encA) encB)
    (hout : ∃ c, ∀ y, (encList encB ((list y).map (f y))).length ≤ c * (sz y + (encY y).length + 1)) :
    PL sz (fun y => (list y).map (f y)) encY (encList encB) := by
  obtain ⟨c, hc⟩ := hout
  exact PL.mapWith (par := fun y => y) (f := fun q : Y × A => f q.1 q.2) hf PL.id hlist
    ⟨1, fun y _ _ => by dsimp only; omega⟩ ⟨c, fun y => by have := hc y; dsimp only at this ⊢; omega⟩
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y A B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem pull {Y' : Type} {encY' : Y' ↪ List Bool} {encB : B ↪ List Bool} {g : Y' → Y}
    (hg : PL (fun y' => sz (g y')) g encY' encY) {f : Y → B} (hf : PL sz f encY encB) :
    PL (fun y' => sz (g y')) (fun y' => f (g y')) encY' encB :=
  hf.comp_le hg (fun _ => le_rfl)
theorem PL.range' {m : Y → ℕ} (hm : PL sz m encY Turing.MultiTapeTM.encNat)
    (h : ∀ y, (m y + 1) * ((m y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => List.range (m y)) encY (encList Turing.MultiTapeTM.encNat) :=
  FLOW.CS.range hm ⟨1, fun y => by have := h y; omega⟩
theorem length_encNL_range_le (n : ℕ) : ((encList Turing.MultiTapeTM.encNat) (List.range n)).length ≤ 2 * ((n + 1) * (n.bits.length + 1)) := by
  have := FLOW.length_encList_range_le n
  nlinarith
theorem length_encNL_sublist_range {S : List ℕ} {n : ℕ} (h : S.Sublist (List.range n)) :
    ((encList Turing.MultiTapeTM.encNat) S).length ≤ 2 * ((n + 1) * (n.bits.length + 1)) :=
  (length_encList_sublist Turing.MultiTapeTM.encNat h).trans (length_encNL_range_le n)
def labStep (v : ℕ) (s : ℕ × ℕ) (a : ℕ) : ℕ × ℕ := (s.1 + 1, if s.1 = v then a else s.2)
theorem foldl_labStep (v : ℕ) : ∀ (P : List ℕ) (j acc : ℕ),
    P.foldl (labStep v) (j, acc) =
      (j + P.length, if v < j ∨ j + P.length ≤ v then acc else P.getD (v - j) 0)
  | [], j, acc => by simp
  | a :: P, j, acc => by
    rw [List.foldl_cons, labStep, foldl_labStep v P]
    simp only [List.length_cons, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    by_cases h1 : j = v
    · subst h1
      rw [if_pos rfl, if_pos (Or.inl (Nat.lt_succ_self _)), if_neg (by omega), Nat.sub_self]
      rfl
    · simp only [h1, if_false]
      by_cases h2 : v < j
      · simp [h2, show v < j + 1 by omega]
      · by_cases h3 : j + (P.length + 1) ≤ v
        · simp [h3, show j + 1 + P.length ≤ v by omega]
        · have e : v - j = (v - (j + 1)) + 1 := by omega
          rw [if_neg (show ¬ (v < j + 1 ∨ j + 1 + P.length ≤ v) by omega),
            if_neg (show ¬ (v < j ∨ j + (P.length + 1) ≤ v) by omega), e]
          simp
theorem lab_eq_foldl (P : List ℕ) (v : ℕ) : lab P v = (P.foldl (labStep v) (0, 0)).2 := by
  rw [foldl_labStep]
  simp only [lab, zero_add, Nat.not_lt_zero, false_or, Nat.sub_zero]
  split_ifs with h
  · rw [List.getD_eq_default _ _ h]
  · rfl
theorem labStep_inv (P : List ℕ) (v : ℕ) (i : ℕ) :
    ((P.take i).foldl (labStep v) (0, 0)).1 ≤ P.length ∧
      (((P.take i).foldl (labStep v) (0, 0)).2 = 0 ∨ ((P.take i).foldl (labStep v) (0, 0)).2 ∈ P) := by
  rw [foldl_labStep]
  have hl := List.length_take_le' i P
  simp only [zero_add, Nat.not_lt_zero, false_or, Nat.sub_zero]
  refine ⟨hl, ?_⟩
  split_ifs with h
  · left; rfl
  · right
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_of_mem_take (List.getElem_mem _)
theorem PL.lab' {P : Y → List ℕ} {v : Y → ℕ} (hP : PL sz P encY (encList Turing.MultiTapeTM.encNat)) (hv : PL sz v encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => lab (P y) (v y)) encY Turing.MultiTapeTM.encNat := by
  obtain ⟨c, hc⟩ := hP.length_le
  have hstep : PL (fun q : (Y × (ℕ × ℕ)) × ℕ => sz q.1.1)
      (fun q => labStep (v q.1.1) q.1.2 q.2) (encPair (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat)
      (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    (PL.prod (PL.natAdd' (PL.fst' (PL.snd' pl1)) (PL.const 1))
      (PL.ite (PL.natEq' (PL.fst' (PL.snd' pl1)) (pull (PL.fst' pl1) hv)) pl2
        (PL.snd' (PL.snd' pl1)))).congr fun q => by simp [labStep]
  have h := PL.foldW (encS := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (list := P) (init := fun _ => (0, 0))
    (step := fun y => labStep (v y)) hP (PL.const _) hstep ⟨3 * c + 1, fun y i _ => by
      obtain ⟨h1, h2⟩ := labStep_inv (P y) (v y) i
      have h3 := hc y
      have h4 := length_le_length_encList Turing.MultiTapeTM.encNat (P y)
      rw [length_encPair]
      simp only [encNat_apply]
      have h5 := FLOW.length_bits_le_of_le' h1
      have h6 := FLOW.length_bits_le_self (P y).length
      have h7 : (((P y).take i).foldl (labStep (v y)) (0, 0)).2.bits.length ≤ ((encList Turing.MultiTapeTM.encNat) (P y)).length := by
        rcases h2 with h2 | h2
        · rw [h2]; simp
        · have := length_le_encList_of_mem Turing.MultiTapeTM.encNat h2
          simpa using this
      dsimp only at h3
      nlinarith⟩
  exact (PL.snd' h).congr fun y => (lab_eq_foldl (P y) (v y)).symm
theorem reachL_eq_foldl (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (z : ℕ) :
    reachL n adj avoid z = (List.range n).foldl (fun S _ => clStep n adj avoid S)
      ((List.range n).filter (fun v => v == z)) := by
  rw [reachL, FLOW.foldl_const_iterate, List.length_range]
theorem clStep_sublist (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (S : List ℕ) :
    (clStep n adj avoid S).Sublist (List.range n) := List.filter_sublist
theorem reachL_sublist (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (z : ℕ) :
    (reachL n adj avoid z).Sublist (List.range n) := by
  rw [reachL_eq_foldl]
  exact foldl_inv (fun S : List ℕ => S.Sublist (List.range n)) _ _ _ List.filter_sublist
    (fun _ _ _ _ => clStep_sublist _ _ _ _)
theorem nbhdL_sublist (n : ℕ) (adj : ℕ → ℕ → Bool) (L : List ℕ) :
    (nbhdL n adj L).Sublist (List.range n) := List.filter_sublist
section Reach
variable {nF : Y → ℕ} {adj : Y → ℕ → ℕ → Bool} {av : Y → ℕ → Bool}
abbrev AdjC (sz : Y → ℕ) (encY : Y ↪ List Bool) (adj : Y → ℕ → ℕ → Bool) : Prop :=
  PL (fun q : Y × ℕ × ℕ => sz q.1) (fun q => adj q.1 q.2.1 q.2.2)
    (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool
abbrev VtxC (sz : Y → ℕ) (encY : Y ↪ List Bool) (av : Y → ℕ → Bool) : Prop :=
  PL (fun q : Y × ℕ => sz q.1) (fun q => av q.1 q.2) (encPair encY Turing.MultiTapeTM.encNat) encBool
theorem PL.clStepW {S : Y → List ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hS : PL sz S encY (encList Turing.MultiTapeTM.encNat))
    (hadj : AdjC sz encY adj) (hav : VtxC sz encY av)
    (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => clStep (nF y) (adj y) (av y) (S y)) encY (encList Turing.MultiTapeTM.encNat) := by
  have hin : PL (fun q : Y × ℕ => sz q.1) (fun q => !av q.1 q.2 &&
      (S q.1).any (fun u => !av q.1 u && adj q.1 u q.2)) (encPair encY Turing.MultiTapeTM.encNat) encBool := by
    refine PL.and' (PL.not' hav) ?_
    refine PL.anyW (pull pl1 hS) ?_
    refine PL.and' (PL.not' (pull (g := fun q : (Y × ℕ) × ℕ => (q.1.1, q.2))
      ((PL.fst' pl1).prod pl2) hav)) ?_
    exact pull (g := fun q : (Y × ℕ) × ℕ => (q.1.1, q.2, q.1.2))
      ((PL.fst' pl1).prod (pl2.prod (PL.snd' pl1))) hadj
  exact PL.filterW (PL.range' hn hΦ)
    (PL.or' (PL.contains' (pull pl1 hS) pl2) hin)
theorem PL.reachW {z : Y → ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hz : PL sz z encY Turing.MultiTapeTM.encNat)
    (hadj : AdjC sz encY adj) (hav : VtxC sz encY av)
    (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => reachL (nF y) (adj y) (av y) (z y)) encY (encList Turing.MultiTapeTM.encNat) := by
  have hinit : PL sz (fun y => (List.range (nF y)).filter (fun v => v == z y)) encY (encList Turing.MultiTapeTM.encNat) :=
    PL.filterW (PL.range' hn hΦ) ((PL.natEq' pl2 (pull pl1 hz)).congr fun q => (beq_eq_decide _ _).symm)
  have hstep : PL (fun q : (Y × List ℕ) × ℕ => sz q.1.1)
      (fun q => clStep (nF q.1.1) (adj q.1.1) (av q.1.1) q.1.2)
      (encPair (encPair encY (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) :=
    PL.clStepW (pull (PL.fst' pl1) hn) (PL.snd' pl1)
      (pull (g := fun q : ((Y × List ℕ) × ℕ) × ℕ × ℕ => (q.1.1.1, q.2))
        ((PL.fst' (PL.fst' pl1)).prod pl2) hadj)
      (pull (g := fun q : ((Y × List ℕ) × ℕ) × ℕ => (q.1.1.1, q.2))
        ((PL.fst' (PL.fst' pl1)).prod pl2) hav)
      (fun q => hΦ q.1.1)
  have h := PL.foldW (list := fun y => List.range (nF y)) (init := fun y =>
      (List.range (nF y)).filter (fun v => v == z y))
    (step := fun y S (_ : ℕ) => clStep (nF y) (adj y) (av y) S) (PL.range' hn hΦ) hinit hstep
    ⟨2, fun y i _ => by
      have := foldl_inv (fun S : List ℕ => S.Sublist (List.range (nF y))) (fun S (_ : ℕ) =>
        clStep (nF y) (adj y) (av y) S) ((List.range (nF y)).take i)
        ((List.range (nF y)).filter (fun v => v == z y)) List.filter_sublist
        (fun _ _ _ _ => clStep_sublist _ _ _ _)
      have h2 := length_encNL_sublist_range this
      have h3 := hΦ y
      omega⟩
  exact h.congr fun y => (reachL_eq_foldl _ _ _ _).symm
theorem PL.nbhdW {L : Y → List ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hL : PL sz L encY (encList Turing.MultiTapeTM.encNat))
    (hadj : AdjC sz encY adj) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => nbhdL (nF y) (adj y) (L y)) encY (encList Turing.MultiTapeTM.encNat) := by
  refine PL.filterW (PL.range' hn hΦ) (PL.and' (PL.not' (PL.contains' (pull pl1 hL) pl2)) ?_)
  refine PL.anyW (pull pl1 hL) ?_
  exact pull (g := fun q : (Y × ℕ) × ℕ => (q.1.1, q.2, q.1.2))
    ((PL.fst' pl1).prod (pl2.prod (PL.snd' pl1))) hadj
end Reach
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev eNL : List ℕ ↪ List Bool := encList Turing.MultiTapeTM.encNat
theorem bne_eq_not_decide (a b : ℕ) : (a != b) = !decide (a = b) := by
  rw [bne, beq_eq_decide]
theorem bneL (a b : List ℕ) : (a != b) = !decide (a = b) := by
  rw [bne, beq_eq_decide]
theorem beqL (a b : List ℕ) : (a == b) = decide (a = b) := beq_eq_decide a b
theorem PL.spansW {P X : Y → List ℕ} (hP : PL sz P encY eNL) (hX : PL sz X encY eNL) :
    PL sz (fun y => spansL (P y) (X y)) encY encBool := by
  refine PL.anyW hX (PL.anyW (pull pl1 hX) ?_)
  refine (PL.not' (PL.natEq' (PL.lab' (pull (PL.fst' pl1) hP) (PL.snd' pl1))
    (PL.lab' (pull (PL.fst' pl1) hP) pl2))).congr fun q => (bne_eq_not_decide _ _).symm
theorem PL.cliqueW {adj : Y → ℕ → ℕ → Bool} {R : Y → List ℕ} (hR : PL sz R encY eNL)
    (hadj : AdjC sz encY adj) : PL sz (fun y => cliqueL (adj y) (R y)) encY encBool := by
  refine PL.allW hR (PL.allW (pull pl1 hR) ?_)
  refine (PL.or' (PL.natEq' (PL.snd' pl1) pl2)
    (pull (g := fun q : (Y × ℕ) × ℕ => (q.1.1, q.1.2, q.2))
      ((PL.fst' pl1).prod ((PL.snd' pl1).prod pl2)) hadj)).congr fun q => by
    rw [beq_eq_decide]
section Full
variable {nF : Y → ℕ} {adj : Y → ℕ → ℕ → Bool}
theorem PL.fullTwoW {R : Y → List ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hR : PL sz R encY eNL)
    (hadj : AdjC sz encY adj) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => fullTwo (nF y) (adj y) (R y)) encY encBool := by
  have hreach : PL (fun q : Y × ℕ => sz q.1)
      (fun q => reachL (nF q.1) (adj q.1) (R q.1).contains q.2) (encPair encY Turing.MultiTapeTM.encNat) eNL :=
    PL.reachW (pull pl1 hn) pl2
      (pull (g := fun q : (Y × ℕ) × ℕ × ℕ => (q.1.1, q.2)) ((PL.fst' pl1).prod pl2) hadj)
      (PL.contains' (pull (PL.fst' pl1) hR) pl2) (fun q => hΦ q.1)
  have hfulls : PL sz (fun y => (List.range (nF y)).filter (fun s => !(R y).contains s &&
      nbhdL (nF y) (adj y) (reachL (nF y) (adj y) (R y).contains s) == R y)) encY eNL := by
    refine PL.filterW (PL.range' hn hΦ) (PL.and' (PL.not' (PL.contains' (pull pl1 hR) pl2)) ?_)
    refine (PL.eqL (PL.nbhdW (pull pl1 hn) hreach
      (pull (g := fun q : (Y × ℕ) × ℕ × ℕ => (q.1.1, q.2)) ((PL.fst' pl1).prod pl2) hadj)
      (fun q => hΦ q.1)) (pull pl1 hR)).congr fun q => (beqL _ _).symm
  have h1 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => reachL (nF q.1.1) (adj q.1.1) (R q.1.1).contains q.1.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) eNL :=
    pull (g := fun q : (Y × ℕ) × ℕ => (q.1.1, q.1.2)) ((PL.fst' pl1).prod (PL.snd' pl1)) hreach
  have h2 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => reachL (nF q.1.1) (adj q.1.1) (R q.1.1).contains q.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) eNL :=
    pull (g := fun q : (Y × ℕ) × ℕ => (q.1.1, q.2)) ((PL.fst' pl1).prod pl2) hreach
  have h3 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => decide (reachL (nF q.1.1) (adj q.1.1) (R q.1.1).contains q.1.2 =
        reachL (nF q.1.1) (adj q.1.1) (R q.1.1).contains q.2))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool := PL.eqL h1 h2
  have hin : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => reachL (nF q.1.1) (adj q.1.1) (R q.1.1).contains q.1.2 !=
        reachL (nF q.1.1) (adj q.1.1) (R q.1.1).contains q.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    (PL.not' h3).congr fun q => (bneL _ _).symm
  have hout : PL (fun q : Y × ℕ => sz q.1)
      (fun q => ((List.range (nF q.1)).filter (fun s => !(R q.1).contains s &&
        nbhdL (nF q.1) (adj q.1) (reachL (nF q.1) (adj q.1) (R q.1).contains s) == R q.1)).any
        (fun s2 => reachL (nF q.1) (adj q.1) (R q.1).contains q.2 !=
          reachL (nF q.1) (adj q.1) (R q.1).contains s2))
      (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    PL.anyW (t := fun (q : Y × ℕ) s2 => reachL (nF q.1) (adj q.1) (R q.1).contains q.2 !=
          reachL (nF q.1) (adj q.1) (R q.1).contains s2) (pull pl1 hfulls) hin
  exact PL.anyW (t := fun y s1 => ((List.range (nF y)).filter (fun s => !(R y).contains s &&
        nbhdL (nF y) (adj y) (reachL (nF y) (adj y) (R y).contains s) == R y)).any
        (fun s2 => reachL (nF y) (adj y) (R y).contains s1 !=
          reachL (nF y) (adj y) (R y).contains s2)) hfulls hout
theorem PL.sepOKW {rF : Y → ℕ} {P R : Y → List ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat)
    (hr : PL sz rF encY Turing.MultiTapeTM.encNat) (hP : PL sz P encY eNL) (hR : PL sz R encY eNL)
    (hadj : AdjC sz encY adj) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => sepOK (nF y) (rF y) (adj y) (P y) (R y)) encY encBool :=
  PL.and' (PL.and' (PL.and' (PL.and' (PL.natLt' (PL.const 0) (PL.length' hR))
    (PL.natLt' (PL.length' hR) hr)) (PL.cliqueW hR hadj)) (PL.fullTwoW hn hR hadj hΦ))
    (PL.spansW hP hR)
theorem PL.sepCandW {x s : Y → ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hx : PL sz x encY Turing.MultiTapeTM.encNat)
    (hs : PL sz s encY Turing.MultiTapeTM.encNat) (hadj : AdjC sz encY adj)
    (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => sepCand (nF y) (adj y) (x y) (s y)) encY (encOption eNL) := by
  have hadjY : ∀ (a b : Y → ℕ), PL sz a encY Turing.MultiTapeTM.encNat → PL sz b encY Turing.MultiTapeTM.encNat →
      PL sz (fun y => adj y (a y) (b y)) encY encBool := fun a b ha hb =>
    pull (g := fun y => (y, a y, b y)) (PL.id.prod (ha.prod hb)) hadj
  have hav : VtxC sz encY (fun y v => v == x y || adj y (x y) v) :=
    (PL.or' (PL.natEq' pl2 (pull pl1 hx))
      (pull (g := fun q : Y × ℕ => (q.1, x q.1, q.2)) (pl1.prod ((pull pl1 hx).prod pl2)) hadj)).congr
      fun q => by dsimp only; rw [beq_eq_decide]
  have hreach := PL.reachW hn hs hadj hav hΦ
  refine (PL.ite (PL.or' (PL.natEq' hs hx) (hadjY x s hx hs)) (PL.const none)
    (PL.some' (PL.nbhdW hn hreach hadj hΦ))).congr fun y => ?_
  simp only [sepCand, beq_eq_decide]
theorem bind_filter_eq {α : Type} (o : Option α) (p : α → Bool) (d : α) :
    o.bind (fun a => if p a then some a else none) =
      if o.isSome && p (o.getD d) then o else none := by
  cases o <;> simp
theorem PL.sepScanW {rF : Y → ℕ} {P : Y → List ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat)
    (hr : PL sz rF encY Turing.MultiTapeTM.encNat) (hP : PL sz P encY eNL)
    (hadj : AdjC sz encY adj) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => sepScan (nF y) (rF y) (adj y) (P y)) encY (encOption eNL) := by
  refine PL.findSomeW (PL.range' hn hΦ) (PL.findSomeW (PL.range' (pull pl1 hn) (fun q => hΦ q.1)) ?_)
  have g1 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1) (fun q => q.1.1)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY := PL.fst' pl1
  have hn' := pull g1 hn
  have hadj' : AdjC (fun q : (Y × ℕ) × ℕ => sz q.1.1) (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
      (fun q => adj q.1.1) :=
    pull (g := fun q : ((Y × ℕ) × ℕ) × ℕ × ℕ => (q.1.1.1, q.2)) ((PL.fst' (PL.fst' pl1)).prod pl2) hadj
  have hΦ' : ∀ q : (Y × ℕ) × ℕ, (nF q.1.1 + 1) * ((nF q.1.1).bits.length + 1) ≤ sz q.1.1 :=
    fun q => hΦ q.1.1
  have hc := PL.sepCandW hn' (PL.snd' pl1) pl2 hadj' hΦ'
  have hok := PL.sepOKW hn' (pull g1 hr) (pull g1 hP) (PL.getD' [] hc) hadj' hΦ'
  refine (PL.ite (PL.and' (PL.isSome' hc) hok) hc (PL.const none)).congr fun q => ?_
  exact (bind_filter_eq _ _ []).symm
end Full
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev eDL : List (List ℕ) ↪ List Bool := encList (encList Turing.MultiTapeTM.encNat)
def ansF (n r : ℕ) (P : List ℕ) (o : Option (List (List ℕ))) : Option (List ℕ) :=
  if (!(o.getD []).isEmpty && (decide (((o.getD []).headD []).length = r) &&
      isCanonL n ((o.getD []).headD []) && spansL P ((o.getD []).headD []))) then
    some ((o.getD []).headD [])
  else none
theorem ansOK_eq (n r : ℕ) (P : List ℕ) (o : Option (List (List ℕ))) :
    ansOK n r P o = ansF n r P o := by
  rcases o with _ | ⟨_ | ⟨e, l⟩⟩ <;> simp [ansOK, ansF, beq_eq_decide]
theorem bind_eq_ite {α β : Type} (o : Option α) (f : α → Option β) (d : α) :
    o.bind f = if o.isSome then f (o.getD d) else none := by
  cases o <;> simp
theorem PL.isCanonW {nF : Y → ℕ} {e : Y → List ℕ} (hn : PL sz nF encY Turing.MultiTapeTM.encNat)
    (he : PL sz e encY eNL) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => isCanonL (nF y) (e y)) encY encBool := by
  have h : PL sz (fun y => (List.range (nF y)).filter (fun i => (e y).contains i)) encY eNL :=
    PL.filterW (PL.range' hn hΦ) (PL.contains' (pull pl1 he) pl2)
  exact (PL.eqL he h).congr fun y => (beqL _ _).symm
theorem PL.ansW {nF rF : Y → ℕ} {P : Y → List ℕ} {o : Y → Option (List (List ℕ))}
    (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hr : PL sz rF encY Turing.MultiTapeTM.encNat) (hP : PL sz P encY eNL)
    (ho : PL sz o encY (encOption eDL)) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => ansOK (nF y) (rF y) (P y) (o y)) encY (encOption eNL) := by
  have hl : PL sz (fun y => (o y).getD []) encY eDL := PL.getD' [] ho
  have he : PL sz (fun y => ((o y).getD []).headD []) encY eNL := PL.headD' [] hl
  have h := PL.ite (PL.and' (PL.not' (PL.isEmpty' hl))
    (PL.and' (PL.and' (PL.natEq' (PL.length' he) hr) (PL.isCanonW hn he hΦ)) (PL.spansW hP he)))
    (PL.some' he) (PL.const none)
  exact h.congr fun y => by rw [ansOK_eq, ansF]
abbrev OrcC (sz : Y → ℕ) (encY : Y ↪ List Bool) (orc : Y → List ℕ → Option (List (List ℕ))) :
    Prop :=
  PL (fun q : Y × List ℕ => sz q.1) (fun q => orc q.1 q.2) (encPair encY eNL) (encOption eDL)
theorem qCand_eq (n : ℕ) (adj : ℕ → ℕ → Bool) (P : List ℕ) (u w : ℕ) :
    qCand n adj P u w = if !decide (lab P w = lab P u) then
      some (reachL n adj (fun v => lab P v == lab P u) w) else none := by
  rw [qCand, bne_eq_not_decide]
theorem PL.qCandW {nF : Y → ℕ} {adj : Y → ℕ → ℕ → Bool} {P : Y → List ℕ} {u w : Y → ℕ}
    (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hP : PL sz P encY eNL) (hu : PL sz u encY Turing.MultiTapeTM.encNat)
    (hw : PL sz w encY Turing.MultiTapeTM.encNat) (hadj : AdjC sz encY adj)
    (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => qCand (nF y) (adj y) (P y) (u y) (w y)) encY (encOption eNL) := by
  have hav : VtxC sz encY (fun y v => lab (P y) v == lab (P y) (u y)) :=
    (PL.natEq' (PL.lab' (pull pl1 hP) pl2) (PL.lab' (pull pl1 hP) (pull pl1 hu))).congr
      fun q => (beq_eq_decide _ _).symm
  have hr : PL sz (fun y => reachL (nF y) (adj y) (fun v => lab (P y) v == lab (P y) (u y)) (w y))
      encY eNL := PL.reachW hn hw hadj hav hΦ
  have h : PL sz (fun y => if !decide (lab (P y) (w y) = lab (P y) (u y)) then
      some (reachL (nF y) (adj y) (fun v => lab (P y) v == lab (P y) (u y)) (w y)) else none)
      encY (encOption eNL) :=
    PL.ite (PL.not' (PL.natEq' (PL.lab' hP hw) (PL.lab' hP hu))) (PL.some' hr) (PL.const none)
  exact h.congr fun y => (qCand_eq (nF y) (adj y) (P y) (u y) (w y)).symm
theorem PL.scanQW {nF rF : Y → ℕ} {adj : Y → ℕ → ℕ → Bool} {P : Y → List ℕ}
    {D : Y → List (List ℕ)} {orc : Y → List (List ℕ) → List ℕ → Option (List (List ℕ))}
    (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hr : PL sz rF encY Turing.MultiTapeTM.encNat) (hP : PL sz P encY eNL)
    (hadj : AdjC sz encY adj) (horc : OrcC sz encY (fun y => orc y (D y)))
    (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => scanQ (orc y) (D y) (nF y) (rF y) (adj y) (P y)) encY (encOption eNL) := by
  refine PL.findSomeW (PL.range' hn hΦ) (PL.findSomeW (PL.range' (pull pl1 hn) (fun q => hΦ q.1)) ?_)
  have g1 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1) (fun q => q.1.1)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY := PL.fst' pl1
  have hn' := pull g1 hn
  have hP' := pull g1 hP
  have hadj' : AdjC (fun q : (Y × ℕ) × ℕ => sz q.1.1) (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
      (fun q => adj q.1.1) :=
    pull (g := fun q : ((Y × ℕ) × ℕ) × ℕ × ℕ => (q.1.1.1, q.2)) ((PL.fst' (PL.fst' pl1)).prod pl2) hadj
  have hΦ' : ∀ q : (Y × ℕ) × ℕ, (nF q.1.1 + 1) * ((nF q.1.1).bits.length + 1) ≤ sz q.1.1 :=
    fun q => hΦ q.1.1
  have hc : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encOption eNL) :=
    PL.qCandW hn' hP' (PL.snd' pl1) pl2 hadj' hΦ'
  have hS : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => (q.1.1, (qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2).getD []))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encPair encY eNL) := g1.prod (PL.getD' [] hc)
  have ho : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => orc q.1.1 (D q.1.1) ((qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2).getD []))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encOption eDL) :=
    PL.comp_le (sz' := fun q : Y × List ℕ => sz q.1) (f := fun q : Y × List ℕ => orc q.1 (D q.1) q.2)
      horc hS (fun _ => le_rfl)
  have ha : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => ansOK (nF q.1.1) (rF q.1.1) (P q.1.1)
        (orc q.1.1 (D q.1.1) ((qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2).getD [])))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encOption eNL) :=
    PL.ansW hn' (pull g1 hr) hP' ho hΦ'
  have hfin : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => if (qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2).isSome then
        ansOK (nF q.1.1) (rF q.1.1) (P q.1.1)
          (orc q.1.1 (D q.1.1) ((qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2).getD []))
        else none)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encOption eNL) :=
    PL.ite (PL.isSome' hc) ha (PL.const none)
  refine hfin.congr fun q => ?_
  exact (bind_eq_ite (qCand (nF q.1.1) (adj q.1.1) (P q.1.1) q.1.2 q.2)
    (fun C => ansOK (nF q.1.1) (rF q.1.1) (P q.1.1) (orc q.1.1 (D q.1.1) C)) []).symm
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {Y A : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev eLp : List (ℕ × List ℕ) ↪ List Bool := encList (encPair Turing.MultiTapeTM.encNat eNL)
theorem lAdj_eq (L : List (List ℕ)) (u v : ℕ) :
    lAdj L u v = (!decide (u = v) && L.any (fun e => e.contains u && e.contains v)) := by
  rw [lAdj, bne_eq_not_decide]
theorem PL.lAdjW {L : Y → List (List ℕ)} (hL : PL sz L encY eDL) :
    AdjC sz encY (fun y => lAdj (L y)) := by
  have ht : PL (fun q : (Y × ℕ × ℕ) × List ℕ => sz q.1.1)
      (fun q => q.2.contains q.1.2.1 && q.2.contains q.1.2.2)
      (encPair (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) eNL) encBool :=
    PL.and' (PL.contains' pl2 (PL.fst' (PL.snd' pl1))) (PL.contains' pl2 (PL.snd' (PL.snd' pl1)))
  have h : PL (fun q : Y × ℕ × ℕ => sz q.1)
      (fun q => !decide (q.2.1 = q.2.2) && (L q.1).any (fun e => e.contains q.2.1 && e.contains q.2.2))
      (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool :=
    PL.and' (PL.not' (PL.natEq' (PL.fst' pl2) (PL.snd' pl2)))
      (PL.anyW (t := fun (q : Y × ℕ × ℕ) (e : List ℕ) => e.contains q.2.1 && e.contains q.2.2)
        (pull pl1 hL) ht)
  exact h.congr fun q => (lAdj_eq (L q.1) q.2.1 q.2.2).symm
theorem length_encList_map_snd {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (l : List (α × β)) : (encList eb (l.map Prod.snd)).length ≤ (encList (encPair ea eb) l).length :=
  length_encList_map_le _ _ fun x _ => by rw [length_encPair]; omega
theorem PL.layerOfW {Lp : Y → List (ℕ × List ℕ)} {i : Y → ℕ} (hLp : PL sz Lp encY eLp)
    (hi : PL sz i encY Turing.MultiTapeTM.encNat) : PL sz (fun y => layerOf (Lp y) (i y)) encY eDL := by
  have hf : PL sz (fun y => (Lp y).filter (fun p => decide (p.1 = i y))) encY eLp :=
    PL.filterW hLp (PL.natEq' (PL.fst' pl2) (pull pl1 hi))
  obtain ⟨c, hc⟩ := hLp.length_le
  have h := PL.mapW (f := fun (_ : Y) (p : ℕ × List ℕ) => p.2) hf (PL.snd' pl2)
    ⟨c, fun y => by
      have h1 := length_encList_map_snd Turing.MultiTapeTM.encNat eNL ((Lp y).filter (fun p => decide (p.1 = i y)))
      have h2 := length_encList_sublist (encPair Turing.MultiTapeTM.encNat eNL)
        (List.filter_sublist (p := fun p : ℕ × List ℕ => decide (p.1 = i y)) (l := Lp y))
      have h3 := hc y
      dsimp only at h3
      exact h1.trans (h2.trans h3)⟩
  exact h.congr fun y => by simp only [layerOf, beq_eq_decide]
theorem PL.meets2W {nF : Y → ℕ} {L : Y → List (List ℕ)} {e : Y → List ℕ}
    (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hL : PL sz L encY eDL) (he : PL sz e encY eNL)
    (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => meets2 (nF y) (L y) (e y)) encY encBool := by
  have g1 : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1) (fun q => q.1.1)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY := PL.fst' pl1
  have hr : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => reachL (nF q.1.1) (lAdj (L q.1.1)) (fun _ => false) q.1.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) eNL :=
    PL.reachW (pull g1 hn) (PL.snd' pl1) (PL.lAdjW (pull g1 hL)) (PL.const false)
      (fun q => hΦ q.1.1)
  have ht : PL (fun q : (Y × ℕ) × ℕ => sz q.1.1)
      (fun q => !(reachL (nF q.1.1) (lAdj (L q.1.1)) (fun _ => false) q.1.2).contains q.2)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool := PL.not' (PL.contains' hr pl2)
  have hin : PL (fun q : Y × ℕ => sz q.1)
      (fun q => (e q.1).any (fun v => !(reachL (nF q.1) (lAdj (L q.1)) (fun _ => false) q.2).contains v))
      (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    PL.anyW (t := fun (q : Y × ℕ) v => !(reachL (nF q.1) (lAdj (L q.1)) (fun _ => false) q.2).contains v)
      (pull pl1 he) ht
  exact PL.anyW (t := fun y u => (e y).any (fun v =>
    !(reachL (nF y) (lAdj (L y)) (fun _ => false) u).contains v)) he hin
theorem find?_eq_findSome? {α : Type} (p : α → Bool) : ∀ l : List α,
    l.find? p = l.findSome? (fun a => if p a then some a else none)
  | [] => rfl
  | a :: l => by
    rw [List.find?_cons, List.findSome?_cons, find?_eq_findSome? p l]
    cases p a <;> rfl
theorem PL.findW {encA : A ↪ List Bool} {list : Y → List A} {t : Y → A → Bool}
    (hlist : PL sz list encY (encList encA))
    (ht : PL (fun q : Y × A => sz q.1) (fun q => t q.1 q.2) (encPair encY encA) encBool) :
    PL sz (fun y => (list y).find? (t y)) encY (encOption encA) := by
  have h := PL.findSomeW (f := fun y a => if t y a then some a else none) hlist
    (PL.ite ht (PL.some' pl2) (PL.const none))
  exact h.congr fun y => (find?_eq_findSome? (t y) (list y)).symm
theorem PL.firstLayerW {nF kF : Y → ℕ} {Lp : Y → List (ℕ × List ℕ)} {e : Y → List ℕ}
    (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hk : PL sz kF encY Turing.MultiTapeTM.encNat) (hLp : PL sz Lp encY eLp)
    (he : PL sz e encY eNL) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y)
    (hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => firstLayer (nF y) (kF y) (Lp y) (e y)) encY (encOption Turing.MultiTapeTM.encNat) := by
  have g1 : PL (fun q : Y × ℕ => sz q.1) (fun q => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := pl1
  have ht : PL (fun q : Y × ℕ => sz q.1)
      (fun q => meets2 (nF q.1) (layerOf (Lp q.1) q.2) (e q.1)) (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    PL.meets2W (pull g1 hn) (PL.layerOfW (pull g1 hLp) pl2) (pull g1 he) (fun q => hΦ q.1)
  exact PL.findW (t := fun y i => meets2 (nF y) (layerOf (Lp y) i) (e y)) (PL.range' hk hΦk) ht
theorem length_encList_map_le_add {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → β) (b : ℕ) : ∀ (l : List α), (∀ a ∈ l, (eb (f a)).length ≤ (ea a).length + b) →
      (encList eb (l.map f)).length ≤ (encList ea l).length + 2 * l.length * b
  | [], _ => by simp [encList_nil]
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := length_encList_map_le_add ea eb f b l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith
theorem PL.mergeLW {P X : Y → List ℕ} (hP : PL sz P encY eNL) (hX : PL sz X encY eNL)
    (hsz : ∀ y, (P y).length * ((lab (P y) ((X y).headD 0)).bits.length + 1) ≤ sz y) :
    PL sz (fun y => mergeL (P y) (X y)) encY eNL := by
  have g1 : PL (fun q : Y × ℕ => sz q.1) (fun q => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := pl1
  have hc : PL (fun q : Y × ℕ => sz q.1) (fun q => (X q.1).any (fun a => lab (P q.1) a == q.2))
      (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    PL.anyW (t := fun (q : Y × ℕ) a => lab (P q.1) a == q.2) (pull g1 hX)
      ((PL.natEq' (PL.lab' (pull (PL.fst' pl1) hP) pl2) (PL.snd' pl1)).congr
        fun q => (beq_eq_decide (lab (P q.1.1) q.2) q.1.2).symm)
  have hf : PL (fun q : Y × ℕ => sz q.1)
      (fun q => if (X q.1).any (fun a => lab (P q.1) a == q.2) then lab (P q.1) ((X q.1).headD 0)
        else q.2) (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.ite hc (PL.lab' (pull g1 hP) (PL.headD' 0 (pull g1 hX))) pl2
  obtain ⟨c, hcP⟩ := hP.length_le
  refine PL.mapW (f := fun y l => if (X y).any (fun a => lab (P y) a == l) then
    lab (P y) ((X y).headD 0) else l) hP hf ⟨c + 2, fun y => ?_⟩
  have h1 := length_encList_map_le_add Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat (fun l => if (X y).any (fun a => lab (P y) a == l)
    then lab (P y) ((X y).headD 0) else l) ((lab (P y) ((X y).headD 0)).bits.length) (P y)
    (fun a _ => by split_ifs <;> simp [encNat_apply])
  have h2 := hcP y
  have h3 := hsz y
  dsimp only at h2 h1 ⊢
  nlinarith
abbrev StP := List ℕ × List (ℕ × List ℕ)
abbrev eSt : StP ↪ List Bool := encPair eNL eLp
def toP (s : St) : StP := (s.P, s.Lp)
def peP (n k : ℕ) (s : StP) (e : List ℕ) : StP :=
  if (firstLayer n k s.2 e).isSome then (s.1, s.2 ++ [((firstLayer n k s.2 e).getD 0, e)])
  else (mergeL s.1 e, s.2)
theorem toP_processEdge (n k : ℕ) (s : St) (e : List ℕ) :
    toP (processEdge n k s e) = peP n k (toP s) e := by
  unfold processEdge peP toP
  cases firstLayer n k s.Lp e <;> rfl
theorem PL.pePW {nF kF : Y → ℕ} {s : Y → StP} {e : Y → List ℕ}
    (hn : PL sz nF encY Turing.MultiTapeTM.encNat) (hk : PL sz kF encY Turing.MultiTapeTM.encNat) (hs : PL sz s encY eSt)
    (he : PL sz e encY eNL) (hΦ : ∀ y, (nF y + 1) * ((nF y).bits.length + 1) ≤ sz y)
    (hΦk : ∀ y, (kF y + 1) * ((kF y).bits.length + 1) ≤ sz y)
    (hsz : ∀ y, (s y).1.length * ((lab (s y).1 ((e y).headD 0)).bits.length + 1) ≤ sz y) :
    PL sz (fun y => peP (nF y) (kF y) (s y) (e y)) encY eSt := by
  have hP : PL sz (fun y => (s y).1) encY eNL := PL.fst' hs
  have hLp : PL sz (fun y => (s y).2) encY eLp := PL.snd' hs
  have hf : PL sz (fun y => firstLayer (nF y) (kF y) (s y).2 (e y)) encY (encOption Turing.MultiTapeTM.encNat) :=
    PL.firstLayerW hn hk hLp he hΦ hΦk
  exact PL.ite (PL.isSome' hf) (hP.prod (PL.snoc' hLp ((PL.getD' 0 hf).prod he)))
    ((PL.mergeLW hP he hsz).prod hLp)
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
abbrev XI (CD OD : Type) := CD × OD × ℕ × ℕ × ℕ
abbrev encXI {CD OD : Type} (encCD : CD ↪ List Bool) (encOD : OD ↪ List Bool) : XI CD OD ↪ List Bool :=
  encPair encCD (encPair encOD (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
structure LoopRd (CD OD : Type) where
  P0 : CD → List ℕ
  cnt : CD → List (List ℕ) → ℕ → ℕ → ℕ
  orc : OD → List (List ℕ) → List ℕ → Option (List (List ℕ))
  cs : XI CD OD → List ℕ → List (List ℕ) → Option (List ℕ)
structure LoopCert {CD OD : Type} (encCD : CD ↪ List Bool) (encOD : OD ↪ List Bool)
    (szC : CD → ℕ) (szO : OD → ℕ) (szS : XI CD OD → ℕ) (R : LoopRd CD OD) : Prop where
  P0 : PL szC R.P0 encCD eNL
  cnt : PL (fun q : CD × List (List ℕ) × ℕ × ℕ => szC q.1) (fun q => R.cnt q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encCD (encPair eDL (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Turing.MultiTapeTM.encNat
  orc : PL (fun q : OD × List (List ℕ) × List ℕ => szO q.1) (fun q => R.orc q.1 q.2.1 q.2.2)
    (encPair encOD (encPair eDL eNL)) (encOption eDL)
  cs : PL (fun q : XI CD OD × List ℕ × List (List ℕ) => szS q.1) (fun q => R.cs q.1 q.2.1 q.2.2)
    (encPair (encXI encCD encOD) (encPair eNL eDL)) (encOption eNL)
  cs_out : ∀ x P D e, R.cs x P D = some e → e.length = x.2.2.2.1 ∧ ∀ v ∈ e, v < x.2.2.1
def gAdjF (cnt : List (List ℕ) → ℕ → ℕ → ℕ) (P : List ℕ) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  u != v && (lab P u == lab P v || decide (1 ≤ cnt D u v))
theorem gAdj_eq {F : Type} (I : Iface F) (P : List ℕ) (D : List (List ℕ)) :
    gAdj I P D = gAdjF I.cnt P D := rfl
def passP {CD OD : Type} (R : LoopRd CD OD) (x : XI CD OD) (s : StP) : Option StP :=
  if (R.cs x s.1 (s.2.map Prod.snd)).isSome then
    some (peP x.2.2.1 x.2.2.2.2 s ((R.cs x s.1 (s.2.map Prod.snd)).getD []))
  else if (sepScan x.2.2.1 x.2.2.2.1 (gAdjF (R.cnt x.1) s.1 (s.2.map Prod.snd)) s.1).isSome then
    some (mergeL s.1 ((sepScan x.2.2.1 x.2.2.2.1 (gAdjF (R.cnt x.1) s.1 (s.2.map Prod.snd)) s.1).getD []),
      s.2)
  else if (scanQ (R.orc x.2.1) (s.2.map Prod.snd) x.2.2.1 x.2.2.2.1
      (gAdjF (R.cnt x.1) s.1 (s.2.map Prod.snd)) s.1).isSome then
    some (peP x.2.2.1 x.2.2.2.2 s ((scanQ (R.orc x.2.1) (s.2.map Prod.snd) x.2.2.1 x.2.2.2.1
      (gAdjF (R.cnt x.1) s.1 (s.2.map Prod.snd)) s.1).getD []))
  else none
theorem passP_eq {CD OD F : Type} (R : LoopRd CD OD) (x : XI CD OD) (I : Iface F)
    (hcnt : I.cnt = R.cnt x.1) (s : St) :
    (HypRecov.ALG.pass (R.cs x) (R.orc x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 I s).map toP = passP R x (toP s) := by
  have hD : s.D = (toP s).2.map Prod.snd := rfl
  have hP : s.P = (toP s).1 := rfl
  unfold HypRecov.ALG.pass passP
  rw [gAdj_eq, hcnt, ← hD, ← hP]
  rcases h1 : R.cs x s.P s.D with _ | e
  · rcases h2 : sepScan x.2.2.1 x.2.2.2.1 (gAdjF (R.cnt x.1) s.P s.D) s.P with _ | Rs
    · rcases h3 : scanQ (R.orc x.2.1) s.D x.2.2.1 x.2.2.2.1 (gAdjF (R.cnt x.1) s.P s.D) s.P with _ | e
      · simp
      · simp [toP_processEdge]
    · simp [toP]
  · simp [toP_processEdge]
def maxL (P : List ℕ) : ℕ := P.foldr max 0
theorem le_maxL {P : List ℕ} {a : ℕ} (h : a ∈ P) : a ≤ maxL P := by
  induction P with
  | nil => simp at h
  | cons b P ih =>
    simp only [maxL, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem lab_le_maxL (P : List ℕ) (a : ℕ) : lab P a ≤ maxL P := by
  unfold lab
  by_cases h : a < P.length
  · rw [List.getD_eq_getElem _ _ h]; exact le_maxL (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
def szP (s : StP) : ℕ := s.1.length * ((maxL s.1).bits.length + 1)
theorem merge_measure (P : List ℕ) (a : ℕ) :
    P.length * ((lab P a).bits.length + 1) ≤ P.length * ((maxL P).bits.length + 1) :=
  Nat.mul_le_mul_left _ (by have := FLOW.length_bits_le_of_le' (lab_le_maxL P a); omega)
theorem PL.mapSnd {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {Lp : Y → List (ℕ × List ℕ)}
    (h : PL sz Lp encY eLp) : PL sz (fun y => (Lp y).map Prod.snd) encY eDL := by
  obtain ⟨c, hc⟩ := h.length_le
  refine PL.mapW (f := fun (_ : Y) (p : ℕ × List ℕ) => p.2) h (PL.snd' pl2) ⟨c, fun y => ?_⟩
  exact (length_encList_map_snd Turing.MultiTapeTM.encNat eNL (Lp y)).trans (hc y)
section Pass
variable {CD OD : Type} {encCD : CD ↪ List Bool} {encOD : OD ↪ List Bool}
  {szC : CD → ℕ} {szO : OD → ℕ} {szS : XI CD OD → ℕ} {R : LoopRd CD OD}
  {Φ : XI CD OD → ℕ}
abbrev ePI (encCD : CD ↪ List Bool) (encOD : OD ↪ List Bool) : XI CD OD × StP ↪ List Bool :=
  encPair (encXI encCD encOD) eSt
theorem PL.passW (hR : LoopCert encCD encOD szC szO szS R)
    (hn : ∀ x, (x.2.2.1 + 1) * (x.2.2.1.bits.length + 1) ≤ Φ x)
    (hk : ∀ x, (x.2.2.2.2 + 1) * (x.2.2.2.2.bits.length + 1) ≤ Φ x)
    (hC : ∀ x, szC x.1 ≤ Φ x) (hO : ∀ x, szO x.2.1 ≤ Φ x) (hS : ∀ x, szS x ≤ Φ x) :
    PL (fun q : XI CD OD × StP => Φ q.1 + szP q.2) (fun q => passP R q.1 q.2)
      (ePI encCD encOD) (encOption eSt) := by
  let sz : XI CD OD × StP → ℕ := fun q => Φ q.1 + szP q.2
  have px : PL sz (fun q => q.1) (ePI encCD encOD) (encXI encCD encOD) := pl1
  have pn : PL sz (fun q => q.1.2.2.1) (ePI encCD encOD) Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' (PL.snd' px))
  have pr : PL sz (fun q => q.1.2.2.2.1) (ePI encCD encOD) Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' px)))
  have pk : PL sz (fun q => q.1.2.2.2.2) (ePI encCD encOD) Turing.MultiTapeTM.encNat :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' px)))
  have ps : PL sz (fun q => q.2) (ePI encCD encOD) eSt := pl2
  have pP : PL sz (fun q => q.2.1) (ePI encCD encOD) eNL := PL.fst' ps
  have pLp : PL sz (fun q => q.2.2) (ePI encCD encOD) eLp := PL.snd' ps
  have pD : PL sz (fun q => q.2.2.map Prod.snd) (ePI encCD encOD) eDL := PL.mapSnd pLp
  have hΦn : ∀ q : XI CD OD × StP, (q.1.2.2.1 + 1) * (q.1.2.2.1.bits.length + 1) ≤ sz q :=
    fun q => (hn q.1).trans (Nat.le_add_right _ _)
  have hΦk : ∀ q : XI CD OD × StP, (q.1.2.2.2.2 + 1) * (q.1.2.2.2.2.bits.length + 1) ≤ sz q :=
    fun q => (hk q.1).trans (Nat.le_add_right _ _)
  have hM : ∀ q : XI CD OD × StP, ∀ a, q.2.1.length * ((lab q.2.1 a).bits.length + 1) ≤ sz q :=
    fun q a => (merge_measure q.2.1 a).trans (Nat.le_add_left _ _)
  have hcnt : PL (fun q : (XI CD OD × StP) × ℕ × ℕ => sz q.1)
      (fun q => R.cnt q.1.1.1 (q.1.2.2.map Prod.snd) q.2.1 q.2.2)
      (encPair (ePI encCD encOD) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    PL.comp_le (sz' := fun q : CD × List (List ℕ) × ℕ × ℕ => szC q.1)
      (f := fun q : CD × List (List ℕ) × ℕ × ℕ => R.cnt q.1 q.2.1 q.2.2.1 q.2.2.2) hR.cnt
      (g := fun q : (XI CD OD × StP) × ℕ × ℕ => (q.1.1.1, q.1.2.2.map Prod.snd, q.2.1, q.2.2))
      ((PL.fst' (PL.fst' pl1)).prod ((pull pl1 pD).prod ((PL.fst' pl2).prod (PL.snd' pl2))))
      (fun q => (hC q.1.1).trans (Nat.le_add_right _ _))
  have hadj : AdjC sz (ePI encCD encOD) (fun q => gAdjF (R.cnt q.1.1) q.2.1 (q.2.2.map Prod.snd)) := by
    have h : PL (fun q : (XI CD OD × StP) × ℕ × ℕ => sz q.1)
        (fun q => !decide (q.2.1 = q.2.2) && (decide (lab q.1.2.1 q.2.1 = lab q.1.2.1 q.2.2) ||
          decide (1 ≤ R.cnt q.1.1.1 (q.1.2.2.map Prod.snd) q.2.1 q.2.2)))
        (encPair (ePI encCD encOD) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool :=
      PL.and' (PL.not' (PL.natEq' (PL.fst' pl2) (PL.snd' pl2)))
        (PL.or' (PL.natEq' (PL.lab' (pull pl1 pP) (PL.fst' pl2)) (PL.lab' (pull pl1 pP) (PL.snd' pl2)))
          (PL.natLe' (PL.const 1) hcnt))
    exact h.congr fun q => by
      simp only [gAdjF, bne_eq_not_decide, beq_eq_decide (lab q.1.2.1 q.2.1) (lab q.1.2.1 q.2.2)]
  have hcs : PL sz (fun q => R.cs q.1 q.2.1 (q.2.2.map Prod.snd)) (ePI encCD encOD) (encOption eNL) :=
    PL.comp_le (sz' := fun q : XI CD OD × List ℕ × List (List ℕ) => szS q.1)
      (f := fun q : XI CD OD × List ℕ × List (List ℕ) => R.cs q.1 q.2.1 q.2.2) hR.cs
      (g := fun q : XI CD OD × StP => (q.1, q.2.1, q.2.2.map Prod.snd)) (px.prod (pP.prod pD))
      (fun q => (hS q.1).trans (Nat.le_add_right _ _))
  have horc : OrcC sz (ePI encCD encOD) (fun q => R.orc q.1.2.1 (q.2.2.map Prod.snd)) :=
    PL.comp_le (sz' := fun q : OD × List (List ℕ) × List ℕ => szO q.1)
      (f := fun q : OD × List (List ℕ) × List ℕ => R.orc q.1 q.2.1 q.2.2) hR.orc
      (g := fun q : (XI CD OD × StP) × List ℕ => (q.1.1.2.1, q.1.2.2.map Prod.snd, q.2))
      ((PL.fst' (PL.snd' (PL.fst' pl1))).prod ((pull pl1 pD).prod pl2))
      (fun q => (hO q.1.1).trans (Nat.le_add_right _ _))
  have hsep : PL sz (fun q => sepScan q.1.2.2.1 q.1.2.2.2.1 (gAdjF (R.cnt q.1.1) q.2.1 (q.2.2.map Prod.snd))
      q.2.1) (ePI encCD encOD) (encOption eNL) := PL.sepScanW pn pr pP hadj hΦn
  have hq : PL sz (fun q => scanQ (R.orc q.1.2.1) (q.2.2.map Prod.snd) q.1.2.2.1 q.1.2.2.2.1
      (gAdjF (R.cnt q.1.1) q.2.1 (q.2.2.map Prod.snd)) q.2.1) (ePI encCD encOD) (encOption eNL) :=
    PL.scanQW (orc := fun q => R.orc q.1.2.1) (D := fun q => q.2.2.map Prod.snd) pn pr pP hadj horc hΦn
  have he1 : PL sz (fun q => peP q.1.2.2.1 q.1.2.2.2.2 q.2 ((R.cs q.1 q.2.1 (q.2.2.map Prod.snd)).getD []))
      (ePI encCD encOD) eSt :=
    PL.pePW pn pk ps (PL.getD' [] hcs) hΦn hΦk (fun q => hM q _)
  have he2 : PL sz (fun q => (mergeL q.2.1 ((sepScan q.1.2.2.1 q.1.2.2.2.1
      (gAdjF (R.cnt q.1.1) q.2.1 (q.2.2.map Prod.snd)) q.2.1).getD []), q.2.2))
      (ePI encCD encOD) eSt :=
    (PL.mergeLW pP (PL.getD' [] hsep) (fun q => hM q _)).prod pLp
  have he3 : PL sz (fun q => peP q.1.2.2.1 q.1.2.2.2.2 q.2 ((scanQ (R.orc q.1.2.1) (q.2.2.map Prod.snd)
      q.1.2.2.1 q.1.2.2.2.1 (gAdjF (R.cnt q.1.1) q.2.1 (q.2.2.map Prod.snd)) q.2.1).getD []))
      (ePI encCD encOD) eSt :=
    PL.pePW pn pk ps (PL.getD' [] hq) hΦn hΦk (fun q => hM q _)
  exact PL.ite (PL.isSome' hcs) (PL.some' he1) (PL.ite (PL.isSome' hsep) (PL.some' he2)
    (PL.ite (PL.isSome' hq) (PL.some' he3) (PL.const none)))
end Pass
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {CD OD : Type}
def stepL (R : LoopRd CD OD) (x : XI CD OD) (st : Bool × StP) : Bool × StP :=
  if st.1 && (passP R x st.2).isSome then (true, (passP R x st.2).getD ([], [])) else (false, st.2)
def loopP (R : LoopRd CD OD) (x : XI CD OD) (B : ℕ) (s0 : StP) : Option (List (List ℕ)) :=
  if ((List.range B).foldl (fun st _ => stepL R x st) (true, s0)).1 then none
  else some (((List.range B).foldl (fun st _ => stepL R x st) (true, s0)).2.2.map Prod.snd)
def alg1P (R : LoopRd CD OD) (x : XI CD OD) : Option (List (List ℕ)) :=
  loopP R x (Bpass x.2.2.1 x.2.2.2.2) (R.P0 x.1, [])
theorem stepL_false_iter (R : LoopRd CD OD) (x : XI CD OD) (s : StP) :
    ∀ b, (stepL R x)^[b] (false, s) = (false, s)
  | 0 => rfl
  | b + 1 => by
    rw [Function.iterate_succ_apply]
    have : stepL R x (false, s) = (false, s) := by simp [stepL]
    rw [this, stepL_false_iter R x s b]
theorem loopRes_eq {F : Type} (R : LoopRd CD OD) (x : XI CD OD) (I : Iface F)
    (hcnt : I.cnt = R.cnt x.1) : ∀ (b : ℕ) (s : St),
    loopRes (R.cs x) (R.orc x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 I b s = loopP R x b (toP s) := by
  intro b
  induction b with
  | zero => intro s; simp [loopRes, loopP]
  | succ b ih =>
    intro s
    unfold loopP
    rw [FLOW.foldl_const_iterate, List.length_range, Function.iterate_succ_apply]
    have hp := passP_eq R x I hcnt s
    rw [loopRes]
    rcases h : HypRecov.ALG.pass (R.cs x) (R.orc x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 I s with _ | s'
    · rw [h] at hp
      have hs : stepL R x (true, toP s) = (false, toP s) := by
        simp [stepL, ← hp]
      rw [hs, stepL_false_iter]
      simp [St.D, toP]
    · rw [h] at hp
      have hs : stepL R x (true, toP s) = (true, toP s') := by
        simp [stepL, ← hp]
      dsimp only
      rw [hs, ih s', loopP, FLOW.foldl_const_iterate, List.length_range]
theorem alg1Res_eq {F : Type} (R : LoopRd CD OD) (x : XI CD OD) (I : Iface F)
    (hcnt : I.cnt = R.cnt x.1) (hP0 : I.P0 = R.P0 x.1) :
    alg1Res (R.cs x) x.2.2.1 x.2.2.2.1 x.2.2.2.2 I (R.orc x.2.1) = alg1P R x := by
  rw [alg1Res, loopRes_eq R x I hcnt]
  simp [alg1P, toP, hP0]
def Inv (P0 : List ℕ) (n r k j : ℕ) (s : StP) : Prop :=
  s.1.length = P0.length ∧ (∀ a ∈ s.1, a = 0 ∨ a ∈ P0) ∧ s.2.length ≤ j ∧
    ∀ q ∈ s.2, q.1 < k ∧ q.2.length = r ∧ ∀ v ∈ q.2, v < n
theorem mergeL_length (P X : List ℕ) : (mergeL P X).length = P.length := by simp [mergeL]
theorem lab_mem (P : List ℕ) (a : ℕ) : lab P a = 0 ∨ lab P a ∈ P := by
  unfold lab
  by_cases h : a < P.length
  · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  · left; rw [List.getD_eq_default _ _ (by omega)]
theorem mergeL_mem (P0 P X : List ℕ) (hP : ∀ a ∈ P, a = 0 ∨ a ∈ P0) :
    ∀ a ∈ mergeL P X, a = 0 ∨ a ∈ P0 := by
  intro a ha
  simp only [mergeL, List.mem_map] at ha
  obtain ⟨l, hl, rfl⟩ := ha
  split_ifs
  · rcases lab_mem P (X.headD 0) with h | h
    · left; exact h
    · exact hP _ h
  · exact hP l hl
theorem firstLayer_lt {n k : ℕ} {Lp : List (ℕ × List ℕ)} {e : List ℕ} {i : ℕ}
    (h : firstLayer n k Lp e = some i) : i < k := by
  have := List.mem_of_find?_eq_some h
  simpa using this
theorem peP_inv {P0 : List ℕ} {n r k j : ℕ} {s : StP} {e : List ℕ} (hs : Inv P0 n r k j s)
    (he : e.length = r ∧ ∀ v ∈ e, v < n) : Inv P0 n r k (j + 1) (peP n k s e) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold peP
  rcases hf : firstLayer n k s.2 e with _ | i
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    exact ⟨by rw [mergeL_length, h1], mergeL_mem P0 s.1 e h2, by simp only; omega, h4⟩
  · simp only [Option.isSome_some, if_true, Option.getD_some]
    refine ⟨h1, h2, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h4 q hq
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨firstLayer_lt hf, he.1, he.2⟩
theorem isCanonL_mem {n : ℕ} {e : List ℕ} (h : isCanonL n e = true) : ∀ v ∈ e, v < n := by
  intro v hv
  unfold isCanonL at h
  rw [beq_iff_eq] at h
  rw [h] at hv
  simpa using (List.mem_filter.1 hv).1
theorem ansOK_out {n r : ℕ} {P : List ℕ} {o : Option (List (List ℕ))} {e : List ℕ}
    (h : ansOK n r P o = some e) : e.length = r ∧ ∀ v ∈ e, v < n := by
  rw [ansOK_eq, ansF] at h
  split_ifs at h with hc
  · simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    exact ⟨hc.2.1.1, isCanonL_mem hc.2.1.2⟩
theorem scanQ_out {orc : List (List ℕ) → List ℕ → Option (List (List ℕ))} {D : List (List ℕ)}
    {n r : ℕ} {adj : ℕ → ℕ → Bool} {P e : List ℕ} (h : scanQ orc D n r adj P = some e) :
    e.length = r ∧ ∀ v ∈ e, v < n := by
  obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hu
  obtain ⟨C, -, hC⟩ := Option.bind_eq_some_iff.1 hw
  exact ansOK_out hC
theorem passP_inv {R : LoopRd CD OD} {x : XI CD OD} {j : ℕ} {s s' : StP}
    (hcs : ∀ x P D e, R.cs x P D = some e → e.length = x.2.2.2.1 ∧ ∀ v ∈ e, v < x.2.2.1)
    (hs : Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 j s) (h : passP R x s = some s') :
    Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 (j + 1) s' := by
  unfold passP at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h; subst h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h1
    rw [he, Option.getD_some]
    exact peP_inv hs (hcs _ _ _ _ he)
  · simp only [Option.some.injEq] at h; subst h
    obtain ⟨a1, a2, a3, a4⟩ := hs
    exact ⟨by rw [mergeL_length, a1], mergeL_mem _ _ _ a2, by simp only; omega, a4⟩
  · simp only [Option.some.injEq] at h; subst h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h3
    rw [he, Option.getD_some]
    exact peP_inv hs (scanQ_out he)
theorem stepL_inv {R : LoopRd CD OD} {x : XI CD OD} {j : ℕ} {st : Bool × StP}
    (hcs : ∀ x P D e, R.cs x P D = some e → e.length = x.2.2.2.1 ∧ ∀ v ∈ e, v < x.2.2.1)
    (hs : Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 j st.2) :
    Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 (j + 1) (stepL R x st).2 := by
  unfold stepL
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 h.2
    rw [hs', Option.getD_some]
    exact passP_inv hcs hs hs'
  · show Inv _ _ _ _ (j + 1) st.2
    obtain ⟨a1, a2, a3, a4⟩ := hs
    exact ⟨a1, a2, by omega, a4⟩
theorem run_inv {R : LoopRd CD OD} {x : XI CD OD} (s0 : StP)
    (hcs : ∀ x P D e, R.cs x P D = some e → e.length = x.2.2.2.1 ∧ ∀ v ∈ e, v < x.2.2.1)
    (h0 : Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 0 s0) :
    ∀ (l : List ℕ), Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 l.length
      (l.foldl (fun st _ => stepL R x st) (true, s0)).2 := by
  intro l
  rw [FLOW.foldl_const_iterate]
  generalize l.length = m
  induction m with
  | zero => exact h0
  | succ m ih => rw [Function.iterate_succ_apply']; exact stepL_inv hcs ih
theorem bits_le_of_le {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length :=
  FLOW.length_bits_le_of_le' h
theorem len_eNL_le {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a.bits.length ≤ b) :
    (eNL l).length ≤ l.length * (2 * b + 1) :=
  length_encList_le Turing.MultiTapeTM.encNat l (fun a ha => by simpa [encNat_apply] using h a ha)
theorem inv_size {P0 : List ℕ} {n r k j : ℕ} {s : StP} (hs : Inv P0 n r k j s) :
    (eSt s).length ≤ 2 * (P0.length * (2 * (maxL P0).bits.length + 1)) + 1 +
      j * (2 * (2 * k.bits.length + 1 + r * (2 * n.bits.length + 1)) + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  rw [length_encPair]
  have hP : (eNL s.1).length ≤ s.1.length * (2 * (maxL P0).bits.length + 1) :=
    len_eNL_le fun a ha => by
      rcases h2 a ha with h | h
      · subst h; simp
      · exact bits_le_of_le (le_maxL h)
  have hL : (eLp s.2).length ≤ s.2.length *
      (2 * (2 * k.bits.length + 1 + r * (2 * n.bits.length + 1)) + 1) := by
    refine length_encList_le _ _ fun q hq => ?_
    obtain ⟨q1, q2, q3⟩ := h4 q hq
    rw [length_encPair]
    have e1 : (Turing.MultiTapeTM.encNat q.1).length ≤ k.bits.length := by
      rw [encNat_apply]; exact bits_le_of_le q1.le
    have e2 : (eNL q.2).length ≤ r * (2 * n.bits.length + 1) := by
      have := len_eNL_le (l := q.2) (b := n.bits.length) fun a ha => bits_le_of_le (q3 a ha).le
      rwa [q2] at this
    omega
  rw [h1] at hP
  have : s.2.length * (2 * (2 * k.bits.length + 1 + r * (2 * n.bits.length + 1)) + 1) ≤
      j * (2 * (2 * k.bits.length + 1 + r * (2 * n.bits.length + 1)) + 1) :=
    Nat.mul_le_mul_right _ h3
  omega
theorem maxL_le {P : List ℕ} {m : ℕ} (h : ∀ a ∈ P, a ≤ m) : maxL P ≤ m := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons b P ih =>
    simp only [maxL, List.foldr_cons] at ih ⊢
    exact max_le (h b (List.mem_cons_self ..)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
theorem inv_szP {P0 : List ℕ} {n r k j : ℕ} {s : StP} (hs : Inv P0 n r k j s) :
    szP s ≤ P0.length * ((maxL P0).bits.length + 1) := by
  obtain ⟨h1, h2, -, -⟩ := hs
  unfold szP
  rw [h1]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right (bits_le_of_le (maxL_le fun a ha => ?_)) 1)
  rcases h2 a ha with h | h
  · rw [h]; exact Nat.zero_le _
  · exact le_maxL h
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ALG
variable {CD OD : Type}
def ΦA (P0 : List ℕ) (n r k : ℕ) : ℕ :=
  16 * ((k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8)) +
    3 * (P0.length * ((maxL P0).bits.length + 1))
def ΦL (szC : CD → ℕ) (szO : OD → ℕ) (szS : XI CD OD → ℕ) (R : LoopRd CD OD) (x : XI CD OD) : ℕ :=
  szC x.1 + szO x.2.1 + szS x + ΦA (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2
section Ineq
variable (n r k : ℕ)
theorem M_ge_NL : (n + 2) * (n.bits.length + k.bits.length + 8) ≤
    (k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8) := by
  have e : (k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8) =
      ((k + 2) * (r + 2)) * ((n + 2) * (n.bits.length + k.bits.length + 8)) := by ring
  rw [e]
  exact Nat.le_mul_of_pos_left _ (by positivity)
theorem M_ge_KL : (k + 2) * (n.bits.length + k.bits.length + 8) ≤
    (k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8) := by
  have e : (k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8) =
      ((n + 2) * (r + 2)) * ((k + 2) * (n.bits.length + k.bits.length + 8)) := by ring
  rw [e]
  exact Nat.le_mul_of_pos_left _ (by positivity)
theorem M_ge_KNL : (k + 2) * (n + 2) * (n.bits.length + k.bits.length + 8) ≤
    (k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8) := by
  have e : (k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8) =
      (r + 2) * ((k + 2) * (n + 2) * (n.bits.length + k.bits.length + 8)) := by ring
  rw [e]
  exact Nat.le_mul_of_pos_left _ (by positivity)
theorem ΦA_n (P0 : List ℕ) : (n + 1) * (n.bits.length + 1) ≤ ΦA P0 n r k := by
  have h1 : (n + 1) * (n.bits.length + 1) ≤ (n + 2) * (n.bits.length + k.bits.length + 8) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := M_ge_NL n r k
  unfold ΦA; omega
theorem ΦA_k (P0 : List ℕ) : (k + 1) * (k.bits.length + 1) ≤ ΦA P0 n r k := by
  have h1 : (k + 1) * (k.bits.length + 1) ≤ (k + 2) * (n.bits.length + k.bits.length + 8) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := M_ge_KL n r k
  unfold ΦA; omega
theorem Bpass_le : Bpass n k + 1 ≤ (k + 2) * (n + 2) := by
  unfold Bpass
  have : (k + 1) * (n - 1) ≤ (k + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith
theorem bits_add2 (a : ℕ) : (a + 2).bits.length ≤ a.bits.length + 3 := by
  have := FLOW.length_bits_add_le' a 2
  have h2 : (2 : ℕ).bits.length = 2 := by decide
  omega
theorem bits_Bpass : (Bpass n k).bits.length + 1 ≤ n.bits.length + k.bits.length + 8 := by
  have h1 : (Bpass n k).bits.length ≤ ((k + 2) * (n + 2)).bits.length :=
    bits_le_of_le (by have := Bpass_le n k; omega)
  have h2 := FLOW.length_bits_mul_le (k + 2) (n + 2)
  have h3 := bits_add2 k
  have h4 := bits_add2 n
  omega
theorem ΦA_B (P0 : List ℕ) : (Bpass n k + 1) * ((Bpass n k).bits.length + 1) ≤ ΦA P0 n r k := by
  have h1 : (Bpass n k + 1) * ((Bpass n k).bits.length + 1) ≤
      (k + 2) * (n + 2) * (n.bits.length + k.bits.length + 8) :=
    Nat.mul_le_mul (Bpass_le n k) (bits_Bpass n k)
  have := M_ge_KNL n r k
  unfold ΦA; omega
theorem ΦA_P0 (P0 : List ℕ) : P0.length * ((maxL P0).bits.length + 1) ≤ ΦA P0 n r k := by
  unfold ΦA; omega
theorem ΦA_state (P0 : List ℕ) {j : ℕ} (hj : j ≤ Bpass n k) :
    2 * (P0.length * (2 * (maxL P0).bits.length + 1)) + 1 +
      j * (2 * (2 * k.bits.length + 1 + r * (2 * n.bits.length + 1)) + 1) ≤ 2 * ΦA P0 n r k + 1 := by
  have h1 : j * (2 * (2 * k.bits.length + 1 + r * (2 * n.bits.length + 1)) + 1) ≤
      ((k + 2) * (n + 2)) * (4 * ((r + 2) * (n.bits.length + k.bits.length + 8))) := by
    refine Nat.mul_le_mul (by have := Bpass_le n k; omega) ?_
    nlinarith
  have h2 : ((k + 2) * (n + 2)) * (4 * ((r + 2) * (n.bits.length + k.bits.length + 8))) =
      4 * ((k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8)) := by ring
  have h3 : P0.length * (2 * (maxL P0).bits.length + 1) ≤
      2 * (P0.length * ((maxL P0).bits.length + 1)) := by nlinarith
  unfold ΦA; omega
end Ineq
section Main
variable {encCD : CD ↪ List Bool} {encOD : OD ↪ List Bool}
  {szC : CD → ℕ} {szO : OD → ℕ} {szS : XI CD OD → ℕ} {R : LoopRd CD OD}
def foldL (R : LoopRd CD OD) (x : XI CD OD) : Bool × StP :=
  (List.range (Bpass x.2.2.1 x.2.2.2.2)).foldl (fun st _ => stepL R x st) (true, (R.P0 x.1, []))
theorem alg1P_eq_fold (x : XI CD OD) : alg1P R x =
    if (foldL R x).1 then none else some ((foldL R x).2.2.map Prod.snd) := rfl
theorem inv0 (x : XI CD OD) : Inv (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 0 (R.P0 x.1, []) :=
  ⟨rfl, fun a ha => Or.inr ha, le_rfl, fun q hq => by simp at hq⟩
theorem foldL_pl (hR : LoopCert encCD encOD szC szO szS R) :
    PL (ΦL szC szO szS R) (foldL R) (encXI encCD encOD) (encPair encBool eSt) := by
  let Φ := ΦL szC szO szS R
  have hn : ∀ x, (x.2.2.1 + 1) * (x.2.2.1.bits.length + 1) ≤ Φ x :=
    fun x => (ΦA_n _ _ _ _).trans (Nat.le_add_left _ _)
  have hk : ∀ x, (x.2.2.2.2 + 1) * (x.2.2.2.2.bits.length + 1) ≤ Φ x :=
    fun x => (ΦA_k _ _ _ _).trans (Nat.le_add_left _ _)
  have hC : ∀ x, szC x.1 ≤ Φ x := fun x => by simp only [Φ, ΦL]; omega
  have hO : ∀ x, szO x.2.1 ≤ Φ x := fun x => by simp only [Φ, ΦL]; omega
  have hS : ∀ x, szS x ≤ Φ x := fun x => by simp only [Φ, ΦL]; omega
  have hpass := PL.passW (Φ := Φ) hR hn hk hC hO hS
  have hp : PL (fun q : (XI CD OD × (Bool × StP)) × ℕ => Φ q.1.1 + szP q.1.2.2)
      (fun q => passP R q.1.1 q.1.2.2)
      (encPair (encPair (encXI encCD encOD) (encPair encBool eSt)) Turing.MultiTapeTM.encNat) (encOption eSt) :=
    PL.comp_le (sz' := fun q : XI CD OD × StP => Φ q.1 + szP q.2)
      (f := fun q : XI CD OD × StP => passP R q.1 q.2) hpass
      (g := fun q : (XI CD OD × (Bool × StP)) × ℕ => (q.1.1, q.1.2.2))
      ((PL.fst' pl1).prod (PL.snd' (PL.snd' pl1))) (fun _ => le_rfl)
  have hstep : PL (fun q : (XI CD OD × (Bool × StP)) × ℕ => Φ q.1.1 + szP q.1.2.2)
      (fun q => stepL R q.1.1 q.1.2)
      (encPair (encPair (encXI encCD encOD) (encPair encBool eSt)) Turing.MultiTapeTM.encNat) (encPair encBool eSt) :=
    PL.ite (PL.and' (PL.fst' (PL.snd' pl1)) (PL.isSome' hp))
      ((PL.const true).prod (PL.getD' ([], []) hp)) ((PL.const false).prod (PL.snd' (PL.snd' pl1)))
  have hB : PL Φ (fun x => Bpass x.2.2.1 x.2.2.2.2) (encXI encCD encOD) Turing.MultiTapeTM.encNat :=
    (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.const 1))
      (PL.natSub' (PL.fst' (PL.snd' (PL.snd' PL.id))) (PL.const 1))) (PL.const 1)).congr
      fun x => rfl
  have hlist : PL Φ (fun x => List.range (Bpass x.2.2.1 x.2.2.2.2)) (encXI encCD encOD) eNL :=
    PL.range' hB fun x => (ΦA_B _ _ _ _).trans (Nat.le_add_left _ _)
  have hP0 : PL Φ (fun x => R.P0 x.1) (encXI encCD encOD) eNL :=
    PL.comp_le (sz' := szC) (f := R.P0) hR.P0 (g := fun x : XI CD OD => x.1) pl1 hC
  have hinit : PL Φ (fun x => (true, (R.P0 x.1, ([] : List (ℕ × List ℕ)))))
      (encXI encCD encOD) (encPair encBool eSt) :=
    (PL.const true).prod (hP0.prod (PL.const []))
  have h := PL.foldlWith (par := fun x => x) (list := fun x => List.range (Bpass x.2.2.1 x.2.2.2.2))
    (init := fun x => (true, (R.P0 x.1, ([] : List (ℕ × List ℕ)))))
    (step := fun x st (_ : ℕ) => stepL R x st)
    (szs := fun q : (XI CD OD × (Bool × StP)) × ℕ => Φ q.1.1 + szP q.1.2.2)
    PL.id hlist hinit hstep
    ⟨4, fun x i hi => by
      have hinv := run_inv (R := R) (x := x) (R.P0 x.1, []) hR.cs_out (inv0 x)
        ((List.range (Bpass x.2.2.1 x.2.2.2.2)).take i)
      have hj : ((List.range (Bpass x.2.2.1 x.2.2.2.2)).take i).length ≤ Bpass x.2.2.1 x.2.2.2.2 := by
        simp
      have h1 := inv_size hinv
      have h2 := ΦA_state x.2.2.1 x.2.2.2.1 x.2.2.2.2 (R.P0 x.1) hj
      rw [length_encPair]
      have h3 : (encBool (((List.range (Bpass x.2.2.1 x.2.2.2.2)).take i).foldl
        (fun st _ => stepL R x st) (true, (R.P0 x.1, []))).1).length = 1 := by simp
      have h4 : ΦA (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 ≤ Φ x := Nat.le_add_left _ _
      omega⟩
    ⟨2, fun x i hi => by
      have hinv := run_inv (R := R) (x := x) (R.P0 x.1, []) hR.cs_out (inv0 x)
        ((List.range (Bpass x.2.2.1 x.2.2.2.2)).take i)
      have h1 := inv_szP hinv
      have h2 := ΦA_P0 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (R.P0 x.1)
      have h4 : ΦA (R.P0 x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 ≤ Φ x := Nat.le_add_left _ _
      dsimp only
      omega⟩
  exact h.congr fun x => rfl
theorem alg1P_pl (hR : LoopCert encCD encOD szC szO szS R) :
    PL (ΦL szC szO szS R) (alg1P R) (encXI encCD encOD) (encOption eDL) := by
  have h := foldL_pl hR
  exact (PL.ite (PL.fst' h) (PL.const none) (PL.some' (PL.mapSnd (PL.snd' (PL.snd' h))))).congr
    fun x => (alg1P_eq_fold x).symm
theorem alg1P_inO (hR : LoopCert encCD encOD szC szO szS R) :
    ∃ c d, ComputableInO (alg1P R) (encXI encCD encOD) (encOption eDL)
      (fun x => c * (ΦL szC szO szS R x + (encXI encCD encOD x).length + 1) ^ d)
      (fun x => c * (ΦL szC szO szS R x + (encXI encCD encOD x).length + 1)) :=
  FLOW.CS.contract (alg1P_pl hR)
theorem alg1Dec_eq_alg1P {F : Type} [Field F] [DecidableEq F] (x : XI CD OD) (I : Iface F)
    (hcnt : I.cnt = R.cnt x.1) (hP0 : I.P0 = R.P0 x.1)
    (hcs : R.cs x = complStep x.2.2.1 x.2.2.2.1 x.2.2.2.2 I) :
    alg1Dec x.2.2.1 x.2.2.2.1 x.2.2.2.2 I (R.orc x.2.1) = alg1P R x := by
  rw [alg1Dec, ← hcs]
  exact alg1Res_eq R x I hcnt hP0
end Main
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
abbrev encT3 : T3 ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem natOfBits_eq_gfToNat (bs : List Bool) : PR.natOfBits bs = gfToNat bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [PR.natOfBits, gfToNat, List.foldr_cons] at ih ⊢; rw [ih]
theorem dU_w {l : Y → ℕ} (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hw : ∀ y, wG (l y) ≤ sz y) :
    PL sz (fun y => d (l y)) encY encUnary := PL.dU.comp_le hl hw
theorem seedA_w {l : Y → ℕ} {s : Y → List Bool} (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hs : PL sz s encY eB)
    (hw : ∀ y, wG (l y) ≤ sz y) : PL sz (fun y => seedA (l y) (s y)) encY eB :=
  PL.ls₂ LS.take hs (dU_w hl hw)
theorem seedB_w {l : Y → ℕ} {s : Y → List Bool} (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hs : PL sz s encY eB)
    (hw : ∀ y, wG (l y) ≤ sz y) : PL sz (fun y => seedB (l y) (s y)) encY eB :=
  PL.ls₂ LS.take (PL.ls₂ LS.drop hs (dU_w hl hw)) (dU_w hl hw)
theorem seedZ_w {l : Y → ℕ} {s : Y → List Bool} (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hs : PL sz s encY eB)
    (hw : ∀ y, wG (l y) ≤ sz y) : PL sz (fun y => seedZ (l y) (s y)) encY Turing.MultiTapeTM.encNat := by
  have h := PL.ls LS.gfToNat (PL.ls₂ LS.drop (PL.ls₂ LS.drop hs (dU_w hl hw)) (dU_w hl hw))
  refine h.congr fun y => ?_
  simp only [seedZ, natOfBits_eq_gfToNat, List.drop_drop]
theorem hashVal_w {l i : Y → ℕ} {A B : Y → List Bool} (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY eB) (hB : PL sz B encY eB) (hi : PL sz i encY Turing.MultiTapeTM.encNat)
    (hw : ∀ y, wG (l y) ≤ sz y) : PL sz (fun y => hashVal (l y) (A y) (B y) (i y)) encY Turing.MultiTapeTM.encNat := by
  have hof : PL sz (fun y => gfOfNat (l y) (i y)) encY eB :=
    gfOfNat_pl.comp_le (hl.prod hi) hw
  have hmul : PL sz (fun y => gfMul (l y) (A y) (gfOfNat (l y) (i y))) encY eB :=
    gfMul_pl.comp_le (hl.prod (hA.prod hof)) hw
  exact PL.ls LS.gfToNat (PL.ls₂ LS.gfAdd hmul hB)
theorem keep_w {l i j : Y → ℕ} {A B : Y → List Bool} (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY eB) (hB : PL sz B encY eB) (hi : PL sz i encY Turing.MultiTapeTM.encNat)
    (hj : PL sz j encY Turing.MultiTapeTM.encNat) (hw : ∀ y, wG (l y) ≤ sz y) :
    PL sz (fun y => keep (l y) (A y) (B y) (i y) (j y)) encY encBool := by
  have hd : PL sz (fun y => d (l y)) encY Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun n : ℕ => n) LS.natOfUnary (dU_w hl hw)
  have he : PL sz (fun y => d (l y) - j y) encY Turing.MultiTapeTM.encNat := PL.ls₂ LS.natSub hj hd
  have heU : PL sz (fun y => d (l y) - j y) encY encUnary :=
    PL.natToUnary.comp_le (sz' := fun n => n) he fun y => by
      have := d_le_wG (l y); have := hw y; omega
  have hpow : PL sz (fun y => 2 ^ (d (l y) - j y)) encY Turing.MultiTapeTM.encNat := PL.ls (LS.powU 2) heU
  exact (PL.ls₂ LS.natLt (hashVal_w hl hA hB hi hw) hpow).congr fun y => rfl
theorem ls_pmMod : LS (fun q : ℕ × ℕ => q.2 % pm q.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  LS.mod' LS.snd (ls_pm.comp LS.fst)
theorem coefN_w {p l i j : Y → ℕ} {s : Y → List Bool} (hp : PL sz p encY Turing.MultiTapeTM.encNat)
    (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hs : PL sz s encY eB) (hi : PL sz i encY Turing.MultiTapeTM.encNat)
    (hj : PL sz j encY Turing.MultiTapeTM.encNat) (hw : ∀ y, wG (l y) ≤ sz y) :
    PL sz (fun y => coefN (p y) (l y) (s y) (i y) (j y)) encY encT3 := by
  have hk := keep_w hl (seedA_w hl hs hw) (seedB_w hl hs hw) hi hj hw
  have h1 : PL sz (fun y => 1 % pm (p y)) encY Turing.MultiTapeTM.encNat := PL.ls₂ ls_pmMod hp (PL.const 1)
  have h2 : PL sz (fun y => i y % pm (p y)) encY Turing.MultiTapeTM.encNat := PL.ls₂ ls_pmMod hp hi
  have h3 : PL sz (fun y => powMod (seedZ (l y) (s y)) (i y) (p y)) encY Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun q : ℕ × ℕ × ℕ => powMod q.1 q.2.1 q.2.2)
      (g := fun y => (seedZ (l y) (s y), i y, p y)) ls_powMod ((seedZ_w hl hs hw).prod (hi.prod hp))
  have h123 : PL sz (fun y => ((1 % pm (p y), i y % pm (p y), powMod (seedZ (l y) (s y)) (i y) (p y)) : T3))
      encY encT3 := h1.prod (h2.prod h3)
  have h0 : PL sz (fun _ => ((0, 0, 0) : T3)) encY encT3 := PL.const _
  have hite := PL.ite hk h123 h0
  exact hite.congr fun y => by simp only [coefN]
theorem hashVal_pl : PL (fun q : ℕ × List Bool × List Bool × ℕ => wG q.1)
    (fun q => hashVal q.1 q.2.1 q.2.2.1 q.2.2.2) (encPair Turing.MultiTapeTM.encNat (encPair eB (encPair eB Turing.MultiTapeTM.encNat)))
    Turing.MultiTapeTM.encNat :=
  hashVal_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.snd' (PL.snd' (PL.snd' PL.id))) fun _ => le_rfl
theorem keep_pl : PL (fun q : ℕ × List Bool × List Bool × ℕ × ℕ => wG q.1)
    (fun q => keep q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair eB (encPair eB (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))) encBool :=
  keep_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_rfl
theorem coefN_pl : PL (fun q : ℕ × ℕ × List Bool × ℕ × ℕ => wG q.2.1)
    (fun q => coefN q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair eB (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))) encT3 :=
  coefN_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_rfl
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL
def dmStep (b : ℕ) (st : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  if b = 0 then (0, 2 * st.2 + if bit then 1 else 0)
  else if b ≤ 2 * st.2 + (if bit then 1 else 0) then
    (2 * st.1 + 1, 2 * st.2 + (if bit then 1 else 0) - b)
  else (2 * st.1, 2 * st.2 + if bit then 1 else 0)
theorem dmStep_eq_aux (b v c : ℕ) (hc : c ≤ 1) :
    (if b = 0 then (0, 2 * (v % b) + c)
      else if b ≤ 2 * (v % b) + c then (2 * (v / b) + 1, 2 * (v % b) + c - b)
      else (2 * (v / b), 2 * (v % b) + c)) = ((2 * v + c) / b, (2 * v + c) % b) := by
  have hdm := Nat.div_add_mod v b
  by_cases hb : b = 0
  · subst hb; simp
  · have hb0 : 0 < b := Nat.pos_of_ne_zero hb
    have hmod := Nat.mod_lt v hb0
    rw [if_neg hb]
    by_cases hle' : b ≤ 2 * (v % b) + c
    · rw [if_pos hle']
      have hq : (2 * v + c) / b = 2 * (v / b) + 1 := by
        apply Nat.div_eq_of_lt_le
        · have : (2 * (v / b) + 1) * b = 2 * (b * (v / b)) + b := by ring
          omega
        · have : (2 * (v / b) + 1 + 1) * b = 2 * (b * (v / b)) + 2 * b := by ring
          omega
      have hr : (2 * v + c) % b = 2 * (v % b) + c - b := by
        have := Nat.div_add_mod (2 * v + c) b
        rw [hq] at this
        have : b * (2 * (v / b) + 1) = 2 * (b * (v / b)) + b := by ring
        omega
      rw [hq, hr]
    · rw [if_neg hle']
      have hq : (2 * v + c) / b = 2 * (v / b) := by
        apply Nat.div_eq_of_lt_le
        · have : 2 * (v / b) * b = 2 * (b * (v / b)) := by ring
          omega
        · have : (2 * (v / b) + 1) * b = 2 * (b * (v / b)) + b := by ring
          omega
      have hr : (2 * v + c) % b = 2 * (v % b) + c := by
        have := Nat.div_add_mod (2 * v + c) b
        rw [hq] at this
        have : b * (2 * (v / b)) = 2 * (b * (v / b)) := by ring
        omega
      rw [hq, hr]
theorem dmStep_eq (b v : ℕ) (bit : Bool) :
    dmStep b (v / b, v % b) bit = (Nat.bit bit v / b, Nat.bit bit v % b) := by
  have hbv : Nat.bit bit v = 2 * v + if bit then 1 else 0 := by
    rw [Nat.bit_val]; cases bit <;> rfl
  rw [hbv]
  unfold dmStep
  exact dmStep_eq_aux b v _ (by split_ifs <;> omega)
theorem foldl_dmStep (b : ℕ) (l : List Bool) (v : ℕ) :
    l.foldl (dmStep b) (v / b, v % b) =
      (l.foldl (fun acc bit => Nat.bit bit acc) v / b, l.foldl (fun acc bit => Nat.bit bit acc) v % b) := by
  induction l generalizing v with
  | nil => rfl
  | cons bit l ih => rw [List.foldl_cons, dmStep_eq, ih]; rfl
theorem foldl_bit_lt (l : List Bool) (x k : ℕ) (hx : x < 2 ^ k) :
    l.foldl (fun acc bit => Nat.bit bit acc) x < 2 ^ (k + l.length) := by
  induction l generalizing x k with
  | nil => simpa using hx
  | cons bit l ih =>
    rw [List.foldl_cons, List.length_cons, show k + (l.length + 1) = (k + 1) + l.length by omega]
    apply ih
    rw [Nat.bit_val, pow_succ]
    cases bit <;> simp <;> omega
theorem ls_dmStep :
    LS (fun s : (ℕ × ℕ × ℕ) × Bool => (s.1.1, dmStep s.1.1 s.1.2 s.2))
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := by
  have hb : LS (fun s : (ℕ × ℕ × ℕ) × Bool => s.1.1)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat := LS.fst.comp LS.fst
  have hq : LS (fun s : (ℕ × ℕ × ℕ) × Bool => s.1.2.1)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat :=
    LS.fst.comp (LS.snd.comp LS.fst)
  have hr : LS (fun s : (ℕ × ℕ × ℕ) × Bool => s.1.2.2)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat :=
    LS.snd.comp (LS.snd.comp LS.fst)
  have hbit : LS (fun s : (ℕ × ℕ × ℕ) × Bool => s.2)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) encBool := LS.snd
  have hr' : LS (fun s : (ℕ × ℕ × ℕ) × Bool => 2 * s.1.2.2 + if s.2 then 1 else 0)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat :=
    LS.add' (LS.mul' (LS.const 2) hr) (LS.ite hbit (LS.const 1) (LS.const 0))
  have hout : LS (fun s : (ℕ × ℕ × ℕ) × Bool =>
      if decide (s.1.1 = 0) then ((0 : ℕ), 2 * s.1.2.2 + if s.2 then 1 else 0)
      else if decide (s.1.1 ≤ 2 * s.1.2.2 + if s.2 then 1 else 0) then
        (2 * s.1.2.1 + 1, (2 * s.1.2.2 + if s.2 then 1 else 0) - s.1.1)
      else (2 * s.1.2.1, 2 * s.1.2.2 + if s.2 then 1 else 0))
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    LS.ite (LS.eq' hb (LS.const 0)) ((LS.const 0).prod hr')
      (LS.ite (LS.le' hb hr') ((LS.add' (LS.mul' (LS.const 2) hq) (LS.const 1)).prod (LS.sub' hr' hb))
        ((LS.mul' (LS.const 2) hq).prod hr'))
  refine (hb.prod hout).congr fun s => ?_
  simp only [dmStep, decide_eq_true_eq]
theorem foldl_pairStep2 (g : ℕ → ℕ × ℕ → Bool → ℕ × ℕ) (m : ℕ) (r : ℕ × ℕ) (l : List Bool) :
    l.foldl (fun q b => (q.1, g q.1 q.2 b)) (m, r) = (m, l.foldl (g m) r) := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => exact ih _
theorem dm_zero (b : ℕ) : ((0 : ℕ), (0 : ℕ)) = (0 / b, 0 % b) := by simp
theorem LS.natDivMod : LS (fun q : ℕ × ℕ => (q.1 / q.2, q.1 % q.2)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (list := fun q : ℕ × ℕ => q.1.bits.reverse) (init := fun q : ℕ × ℕ => (q.2, ((0 : ℕ), (0 : ℕ))))
    (step := fun s b => (s.1, dmStep s.1 s.2 b))
    (LS.bitsReverse.comp (LS.bits.comp LS.fst)) (LS.snd.prod (LS.const _)) ls_dmStep
    ⟨5, fun q i _ => by
      rw [foldl_pairStep2, dm_zero q.2, foldl_dmStep]
      set v := (q.1.bits.reverse.take i).foldl (fun acc bit => Nat.bit bit acc) 0 with hv
      have h1 : v < 2 ^ (0 + (q.1.bits.reverse.take i).length) := foldl_bit_lt _ 0 0 (by norm_num)
      have h2 : (q.1.bits.reverse.take i).length ≤ q.1.bits.length := by simp
      have h3 : (v / q.2).bits.length ≤ (q.1.bits.reverse.take i).length := by
        have e := Nat.size_eq_bits_len (v / q.2)
        have := Nat.size_le.2 (lt_of_le_of_lt (Nat.div_le_self v q.2) (by rw [zero_add] at h1; exact h1))
        omega
      have h4 : (v % q.2).bits.length ≤ (q.1.bits.reverse.take i).length := by
        have e := Nat.size_eq_bits_len (v % q.2)
        have := Nat.size_le.2 (lt_of_le_of_lt (Nat.mod_le v q.2) (by rw [zero_add] at h1; exact h1))
        omega
      simp only [length_encPair, encNat_apply] at h1 h2 h3 h4 ⊢
      omega⟩
  refine (LS.snd.comp h).congr fun q => ?_
  rw [foldl_pairStep2, dm_zero q.2, foldl_dmStep, foldl_bit_bits_reverse]
theorem LS.natDiv : LS (fun q : ℕ × ℕ => q.1 / q.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  LS.fst.comp LS.natDivMod
theorem LS.div' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ} (hf : LS f encIn Turing.MultiTapeTM.encNat)
    (hg : LS g encIn Turing.MultiTapeTM.encNat) : LS (fun x => f x / g x) encIn Turing.MultiTapeTM.encNat := LS.natDiv.comp (hf.prod hg)
theorem ls_t3Add : LS (fun q : ℕ × T3 × T3 => t3Add q.1 q.2.1 q.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair encT3 encT3)) encT3 := by
  have hp : LS (fun q : ℕ × T3 × T3 => pm q.1) (encPair Turing.MultiTapeTM.encNat (encPair encT3 encT3)) Turing.MultiTapeTM.encNat :=
    ls_pm.comp LS.fst
  have hx : LS (fun q : ℕ × T3 × T3 => q.2.1) (encPair Turing.MultiTapeTM.encNat (encPair encT3 encT3)) encT3 :=
    LS.fst.comp LS.snd
  have hy : LS (fun q : ℕ × T3 × T3 => q.2.2) (encPair Turing.MultiTapeTM.encNat (encPair encT3 encT3)) encT3 :=
    LS.snd.comp LS.snd
  exact (LS.mod' (LS.add' (LS.fst.comp hx) (LS.fst.comp hy)) hp).prod
    ((LS.mod' (LS.add' (LS.fst.comp (LS.snd.comp hx)) (LS.fst.comp (LS.snd.comp hy))) hp).prod
      (LS.mod' (LS.add' (LS.snd.comp (LS.snd.comp hx)) (LS.snd.comp (LS.snd.comp hy))) hp))
theorem ls_t3Scale : LS (fun q : ℕ × ℕ × T3 => t3Scale q.1 q.2.1 q.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encT3)) encT3 := by
  have hp : LS (fun q : ℕ × ℕ × T3 => pm q.1) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encT3)) Turing.MultiTapeTM.encNat :=
    ls_pm.comp LS.fst
  have hc : LS (fun q : ℕ × ℕ × T3 => q.2.1) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encT3)) Turing.MultiTapeTM.encNat :=
    LS.fst.comp LS.snd
  have hx : LS (fun q : ℕ × ℕ × T3 => q.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encT3)) encT3 :=
    LS.snd.comp LS.snd
  exact (LS.mod' (LS.mul' hc (LS.fst.comp hx)) hp).prod
    ((LS.mod' (LS.mul' hc (LS.fst.comp (LS.snd.comp hx))) hp).prod
      (LS.mod' (LS.mul' hc (LS.snd.comp (LS.snd.comp hx))) hp))
theorem t3Add_lt (p : ℕ) (x y : T3) :
    (t3Add p x y).1 < pm p ∧ (t3Add p x y).2.1 < pm p ∧ (t3Add p x y).2.2 < pm p :=
  ⟨Nat.mod_lt _ (pm_pos p), Nat.mod_lt _ (pm_pos p), Nat.mod_lt _ (pm_pos p)⟩
theorem le_of_lt_pm {a p : ℕ} (h : a < pm p) : a ≤ p := by unfold pm at h; omega
theorem length_encT3_le {p : ℕ} {x : T3} (h1 : x.1 ≤ p) (h2 : x.2.1 ≤ p) (h3 : x.2.2 ≤ p) :
    (encT3 x).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2 := by
  have a1 := FLOW.length_bits_le_of_le' h1
  have a2 := FLOW.length_bits_le_of_le' h2
  have a3 := FLOW.length_bits_le_of_le' h3
  simp only [length_encPair, encNat_apply] at *
  omega
theorem length_encT3_t3Add (p : ℕ) (x y : T3) :
    (encT3 (t3Add p x y)).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2 :=
  length_encT3_le (le_of_lt_pm (t3Add_lt p x y).1) (le_of_lt_pm (t3Add_lt p x y).2.1)
    (le_of_lt_pm (t3Add_lt p x y).2.2)
theorem length_encT3_zero (p : ℕ) : (encT3 (0, 0, 0)).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2 :=
  length_encT3_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
theorem foldl_t3Add_bound (p : ℕ) (xs : List T3) (f : T3 → T3 → T3) (hf : f = t3Add p) (acc : T3)
    (hacc : (encT3 acc).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2) :
    (encT3 (xs.foldl f acc)).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2 := by
  subst hf
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih => exact ih _ (length_encT3_t3Add p acc x)
theorem ls_t3Sum : LS (fun q : ℕ × List T3 => t3Sum q.1 q.2) (encPair Turing.MultiTapeTM.encNat (encList encT3)) encT3 := by
  have hstep : LS (fun s : (ℕ × T3) × T3 => (s.1.1, t3Add s.1.1 s.1.2 s.2))
      (encPair (encPair Turing.MultiTapeTM.encNat encT3) encT3) (encPair Turing.MultiTapeTM.encNat encT3) :=
    (LS.fst.comp LS.fst).prod (ls_t3Add.comp (g := fun s : (ℕ × T3) × T3 => (s.1.1, s.1.2, s.2))
      ((LS.fst.comp LS.fst).prod ((LS.snd.comp LS.fst).prod LS.snd)))
  have h := LS.foldl (encA := encT3) (encL := encList encT3) (encB := encPair Turing.MultiTapeTM.encNat encT3)
    (list := fun q : ℕ × List T3 => q.2) (init := fun q => (q.1, ((0, 0, 0) : T3)))
    (step := fun (s : ℕ × T3) (x : T3) => (s.1, t3Add s.1 s.2 x)) LS.snd (LS.fst.prod (LS.const _)) hstep
    ⟨8, fun q i _ => by
      rw [foldl_keep (fun (p : ℕ) acc x => t3Add p acc x)]
      have := foldl_t3Add_bound q.1 (q.2.take i) (fun acc x => t3Add q.1 acc x) rfl (0, 0, 0)
        (length_encT3_zero q.1)
      simp only [length_encPair] at this ⊢
      omega⟩
  refine (LS.snd.comp h).congr fun q => ?_
  rw [foldl_keep (fun (p : ℕ) acc x => t3Add p acc x)]
  rfl
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.SYN
def lvStep (t : ℕ) (s : ℕ × ℕ) (_ : Bool) : ℕ × ℕ := if s.2 < t then (s.1 + 1, 3 * s.2) else s
def gfLevelL (t : ℕ) : ℕ := ((List.replicate t true).foldl (lvStep t) (0, 2)).1
theorem lv_iter (t i : ℕ) :
    ((List.replicate i true).foldl (lvStep t) (0, 2)).2 =
        2 * 3 ^ ((List.replicate i true).foldl (lvStep t) (0, 2)).1 ∧
    ((List.replicate i true).foldl (lvStep t) (0, 2)).1 ≤ i ∧
    (∀ l < ((List.replicate i true).foldl (lvStep t) (0, 2)).1, 2 * 3 ^ l < t) ∧
    (t ≤ 2 * 3 ^ ((List.replicate i true).foldl (lvStep t) (0, 2)).1 ∨
      ((List.replicate i true).foldl (lvStep t) (0, 2)).1 = i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ((List.replicate i true).foldl (lvStep t) (0, 2)) = s at ih ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih
    unfold lvStep
    split_ifs with h
    · refine ⟨by rw [h1, pow_succ]; ring, by omega, fun l hl => ?_, Or.inr ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
        · exact h3 l hl
        · rw [hl, ← h1]; exact h
      · rcases h4 with h4 | h4
        · rw [← h1] at h4; omega
        · omega
    · exact ⟨h1, by omega, h3, Or.inl (by rw [← h1]; omega)⟩
theorem gfLevelL_eq (t : ℕ) : gfLevelL t = gfLevel t := by
  obtain ⟨-, -, h3, h4⟩ := lv_iter t t
  unfold gfLevelL
  generalize ((List.replicate t true).foldl (lvStep t) (0, 2)).1 = l at h3 h4 ⊢
  have hd : t ≤ d l := by
    unfold d
    rcases h4 with h | h
    · exact h
    · rw [h]; have := Nat.lt_pow_self (n := t) (a := 3) (by norm_num); omega
  rcases lt_trichotomy l (gfLevel t) with h | h | h
  · exact absurd hd (not_le.2 (d_lt_of_lt_gfLevel h))
  · exact h
  · exact absurd (le_d_gfLevel t) (not_le.2 (by have := h3 _ h; unfold d; omega))
theorem lv_state_le (t i : ℕ) (hi : i ≤ t) :
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat (((List.replicate t true).take i).foldl (lvStep t) (0, 2))).length ≤
      6 * (t + 1) := by
  rw [List.take_replicate, min_eq_left hi]
  obtain ⟨h1, h2, h3, -⟩ := lv_iter t i
  generalize ((List.replicate i true).foldl (lvStep t) (0, 2)) = s at h1 h2 h3 ⊢
  rw [length_encPair, encNat_apply, encNat_apply]
  have e1 := FLOW.length_bits_le_self s.1
  have e2 := FLOW.length_bits_le_self s.2
  have hs2 : s.2 ≤ 3 * t + 2 := by
    rcases Nat.eq_zero_or_pos s.1 with h0 | h0
    · rw [h1, h0]; omega
    · have := h3 (s.1 - 1) (by omega)
      have e : 2 * 3 ^ s.1 = 3 * (2 * 3 ^ (s.1 - 1)) := by
        rw [show s.1 = s.1 - 1 + 1 by omega, pow_succ]; simp; ring
      omega
  omega
theorem gfLevel_pl : PL (fun t : ℕ => t) gfLevel Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
  have hlist : PL (fun t : ℕ => t) (fun t => List.replicate t true) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits :=
    PL.ls LS.unaryBits PL.natToUnary
  let E := encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool
  have ht : PL (fun _ : (ℕ × ℕ × ℕ) × Bool => 0) (fun q => q.1.1) E Turing.MultiTapeTM.encNat := PL.fst' (PL.fst' PL.id)
  have hs : PL (fun _ : (ℕ × ℕ × ℕ) × Bool => 0) (fun q => q.1.2) E (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    PL.snd' (PL.fst' PL.id)
  have hstep : PL (fun _ : (ℕ × ℕ × ℕ) × Bool => 0) (fun q => lvStep q.1.1 q.1.2 q.2) E
      (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    (PL.ite (PL.natLt' (PL.snd' hs) ht) ((PL.natAdd' (PL.fst' hs) (PL.const 1)).prod
      (PL.natMul' (PL.const 3) (PL.snd' hs))) hs).congr fun q => by
        simp only [lvStep, decide_eq_true_eq]
  have h := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    (par := fun t : ℕ => t) (list := fun t => List.replicate t true) (init := fun _ => (0, 2))
    (step := lvStep) PL.id hlist (PL.const (0, 2)) hstep
    ⟨6, fun t i hi => by
      have := lv_state_le t i (by simpa using hi)
      nlinarith⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact (PL.fst' h).congr fun t => gfLevelL_eq t
theorem log2_le_bits (n : ℕ) : Nat.log2 n ≤ n.bits.length := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Nat.log2]
  · have e := Nat.size_eq_bits_len n
    have : Nat.log2 n < n.size := Nat.lt_size.2 (Nat.log2_self_le (by omega))
    omega
theorem log2_succ_eq (n : ℕ) : Nat.log2 n + 1 = n.bits.length - 1 + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Nat.log2]
  · have e := Nat.size_eq_bits_len n
    have h1 : Nat.log2 n < n.size := Nat.lt_size.2 (Nat.log2_self_le (by omega))
    have h2 : n.size ≤ Nat.log2 n + 1 := Nat.size_le.2 Nat.lt_log2_self
    omega
theorem log2s_pl : PL (fun _ : ℕ => 0) (fun n => Nat.log2 n + 1) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
  have h1 : PL (fun _ : ℕ => 0) (fun n : ℕ => n.bits) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits := PL.of_LS LS.bits
  have h2 : PL (fun _ : ℕ => 0) (fun n : ℕ => n.bits) Turing.MultiTapeTM.encNat eB := PL.ls (f := fun l : List Bool => l) LS.bitsToList h1
  have hb : PL (fun _ : ℕ => 0) (fun n : ℕ => n.bits.length) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
    PL.ls FLOW.LS.length h2
  exact (PL.natAdd' (PL.natSub' hb (PL.const 1)) (PL.const 1)).congr fun n => (log2_succ_eq n).symm
theorem levA_pl0 : PL (fun _ : ℕ => 0) levA Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  (gfLevel_pl.comp log2s_pl ⟨1, fun n => by
    have := log2_le_bits n; simp only [encNat_apply]; omega⟩).congr fun _ => rfl
theorem levB_pl : PL (fun q : ℕ × ℕ => q.2) (fun q => levB q.1 q.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hA : PL (fun q : ℕ × ℕ => q.2) (fun q => levA q.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    levA_pl0.comp (PL.fst' PL.id) (LinB.const 0)
  have h4 : PL (fun q : ℕ × ℕ => q.2) (fun q => 4 * q.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.natMul' (PL.const 4) (PL.snd' PL.id)
  have hG : PL (fun q : ℕ × ℕ => q.2) (fun q => gfLevel (4 * q.2)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    gfLevel_pl.comp h4 ⟨4, fun q => by dsimp only; omega⟩
  exact (PL.natAdd' hA hG).congr fun q => rfl
section Comp
variable {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool}
theorem levA_C {n : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => levA (n x)) encIn Turing.MultiTapeTM.encNat :=
  levA_pl0.comp hn (LinB.const 0)
theorem levB_C {n r : γ → ℕ} (hn : PL sz n encIn Turing.MultiTapeTM.encNat) (hr : PL sz r encIn Turing.MultiTapeTM.encNat)
    (hw : ∀ x, r x ≤ sz x) : PL sz (fun x => levB (n x) (r x)) encIn Turing.MultiTapeTM.encNat :=
  levB_pl.comp (hn.prod hr) (linB_sz.mono hw)
end Comp
theorem d_levA_le (n : ℕ) : d (levA n) ≤ 3 * Nat.log2 n + 6 := by
  have := d_gfLevel_le (Nat.log2 n + 1); unfold levA; omega
theorem d_levB_eq (n r : ℕ) : d (levB n r) = d (levA n) * 3 ^ gfLevel (4 * r) := by
  unfold levB d; rw [pow_add]; ring
theorem pow_gfLevel_le (r : ℕ) : 3 ^ gfLevel (4 * r) ≤ 6 * r + 1 := by
  have := d_gfLevel_le (4 * r); unfold d at this; omega
theorem d_levB_le (n r : ℕ) : d (levB n r) ≤ (3 * Nat.log2 n + 6) * (6 * r + 1) := by
  rw [d_levB_eq]; exact Nat.mul_le_mul (d_levA_le n) (pow_gfLevel_le r)
theorem two_le_d (l : ℕ) : 2 ≤ d l := by
  unfold d; have := Nat.one_le_pow l 3 (by norm_num); omega
theorem four_r_le_d_levB (n r : ℕ) : 4 * r ≤ d (levB n r) := by
  rw [d_levB_eq]
  have h1 := le_d_gfLevel (4 * r)
  have h2 := two_le_d (levA n)
  unfold d at h1 h2 ⊢
  nlinarith
theorem d_levA_le_d_levB (n r : ℕ) : d (levA n) ≤ d (levB n r) := by
  rw [d_levB_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)
theorem bits_n_le_d_levA (n : ℕ) : n.bits.length ≤ d (levA n) := by
  rw [Nat.size_eq_bits_len n]; exact Nat.size_le.2
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) (le_d_gfLevel _)))
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open HypRecov.GF HypRecov.SYN
def ψS (C c m : ℕ) : ℕ := C * m * (Nat.size m + 1) ^ c
theorem size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h
theorem log2_le_size {n m : ℕ} (h : n ≤ m) : Nat.log2 n ≤ m.size := by
  have := log2_le_bits n
  rw [Nat.size_eq_bits_len] at this
  exact this.trans (size_mono h)
theorem bits_two_mul_le {a m : ℕ} (h : a ≤ m) : (2 * a).bits.length ≤ m.size + 1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.2
  have := Nat.lt_size_self m
  rw [pow_succ]
  omega
theorem bits_le_size {a m : ℕ} (h : a ≤ m) : a.bits.length ≤ m.size := by
  rw [Nat.size_eq_bits_len]; exact size_mono h
theorem dA_le_size {n m : ℕ} (h : n ≤ m) : d (levA n) ≤ 6 * (m.size + 1) := by
  have := d_levA_le n
  have := log2_le_size h
  omega
theorem dB_le_size {n m : ℕ} (r : ℕ) (h : n ≤ m) : d (levB n r) ≤ 36 * (m.size + 1) * (r + 1) := by
  have h1 := d_levB_le n r
  have h2 := log2_le_size h
  have : (3 * Nat.log2 n + 6) * (6 * r + 1) ≤ (6 * (m.size + 1)) * (6 * (r + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith
theorem wB_le_size {n m : ℕ} (r : ℕ) (h : n ≤ m) : wG (levB n r) ≤ 109 * (m.size + 1) * (r + 1) := by
  have := dB_le_size r h
  have e : wG (levB n r) = 3 * d (levB n r) + 1 := rfl
  have : 1 ≤ (m.size + 1) * (r + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith
theorem wA_le_size {n m : ℕ} (h : n ≤ m) : wG (levA n) ≤ 19 * (m.size + 1) := by
  have := dA_le_size h
  have e : wG (levA n) = 3 * d (levA n) + 1 := rfl
  omega
theorem size_le_ψ (m : ℕ) : m.size + 1 ≤ (m.size + 1) ^ 1 := by simp
theorem pow_mono_exp {s a b : ℕ} (h : a ≤ b) : (s + 1) ^ a ≤ (s + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h
end HypRecov.IMPL.SYN

end


