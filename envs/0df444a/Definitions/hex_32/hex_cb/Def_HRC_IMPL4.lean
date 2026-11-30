-- Prove2me | Definitions.hex_32.hex_cb.Def_HRC_IMPL4
-- name    : HRC_IMPL4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:50:05.473668+00:00
-- url     : https://prove2.me/theorems/32cbcf4c-e920-5c8d-9b55-e6f53a3253b6
-- title:
--   Hypergraph recovery library, part IMPL4 (IMPL)
-- statement:
--   Part `HRC_IMPL4` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FLOW.Lists`: Reusable list certificates (LS and CS level), namespace `HypRecov.IMPL.FLOW`
--
--   - `Solutions.IMPL.FLOW.Int`: Integers as (sign, magnitude): `encZ` and LS certificates of the integer operations of FLOW
--
--   - `Solutions.IMPL.FLOW.Cert1`: IMPL-FLOW certificates, part 1 (all `LS`): `cap`, `flowV`, `posRes`, `reachStep`
--
--   - `Solutions.IMPL.FLOW.Size`: IMPL-FLOW: size measure `ΦF` and the size invariants (pure lemmas)
--
--   - `Solutions.IMPL.PR.TP`: IMPL-PR: the calculus `TP` — time polynomial in a *value* measure, space linear in the input
--
--   - `Solutions.IMPL.PR.Cert`: IMPL-PR: machine certificates for the prime-generation algorithms of `Solutions/PR/Defs.lean`
--
--   - `Solutions.IMPL.TOPC.Fix`: IMPL-TOPC / Fix — the TOP machine functions with the copy list truncated to `nCopies m`
--
--   - `Solutions.IMPL.FLOW.Cert2`: IMPL-FLOW certificates, part 2: gadget arcs, node range, reach (sized, `ΦF`)
--
--   - `Solutions.IMPL.FLOW.Cert3`: IMPL-FLOW certificates, part 3: `reachI` (reach with stored flow), `reverse`
--
--   It builds on the parts `HRC_IMPL1`, `HRC_IMPL3`, `HRC_TOP2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_4a.hex_64.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_OCountedIteration
import Definitions.hex_9f.hex_bf.Def_HRC_IMPL1
import Definitions.hex_e6.hex_0c.Def_HRC_IMPL3
import Definitions.hex_55.hex_72.Def_HRC_TOP2

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS
variable {α β γ π : Type}
theorem length_encList' (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, length_frame, ih]
theorem LS.cons {enc : α ↪ List Bool} :
    LS (fun p : α × List α => p.1 :: p.2) (encPair enc (encList enc)) (encList enc) :=
  LS.of_linear (ComputableInDegree.cons enc)
theorem LS.snoc {enc : α ↪ List Bool} :
    LS (fun p : List α × α => p.1 ++ [p.2]) (encPair (encList enc) enc) (encList enc) :=
  LS.of_linear (ComputableInDegree.snoc enc)
theorem LS.listAppend {enc : α ↪ List Bool} :
    LS (fun p : List α × List α => p.1 ++ p.2) (encPair (encList enc) (encList enc)) (encList enc) :=
  LS.of_linear (ComputableInDegree.listAppend enc)
theorem LS.optionIsSome {enc : α ↪ List Bool} :
    LS (fun o : Option α => o.isSome) (encOption enc) encBool :=
  LS.of_linear (ComputableInDegree.isSome enc)
theorem LS.optionGetD {enc : α ↪ List Bool} (d : α) :
    LS (fun o : Option α => o.getD d) (encOption enc) enc :=
  LS.of_linear (ComputableInDegree.optionGetD enc d)
theorem LS.someP {enc : α ↪ List Bool} : LS (fun a : α => some a) enc (encOption enc) :=
  LS.of_poly ComputableInO.some' LinB.self.poly LinB.self
theorem LS.bAnd : LS (fun q : Bool × Bool => q.1 && q.2) (encPair encBool encBool) encBool :=
  LS.of_finite _
theorem LS.bOr : LS (fun q : Bool × Bool => q.1 || q.2) (encPair encBool encBool) encBool :=
  LS.of_finite _
theorem LS.bNot : LS (fun q : Bool => !q) encBool encBool := LS.of_finite _
section Compose
variable {encIn : γ ↪ List Bool}
theorem LS.and' {a b : γ → Bool} (ha : LS a encIn encBool) (hb : LS b encIn encBool) :
    LS (fun x => a x && b x) encIn encBool := LS.bAnd.comp (ha.prod hb)
theorem LS.or' {a b : γ → Bool} (ha : LS a encIn encBool) (hb : LS b encIn encBool) :
    LS (fun x => a x || b x) encIn encBool := LS.bOr.comp (ha.prod hb)
theorem LS.not' {a : γ → Bool} (ha : LS a encIn encBool) :
    LS (fun x => !a x) encIn encBool := LS.bNot.comp ha
end Compose
theorem LS.eqProd [DecidableEq α] [DecidableEq β] {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}
    (h₁ : LS (fun p : α × α => decide (p.1 = p.2)) (encPair enc₁ enc₁) encBool)
    (h₂ : LS (fun p : β × β => decide (p.1 = p.2)) (encPair enc₂ enc₂) encBool) :
    LS (fun p : (α × β) × (α × β) => decide (p.1 = p.2))
      (encPair (encPair enc₁ enc₂) (encPair enc₁ enc₂)) encBool := by
  have a : LS (fun p : (α × β) × (α × β) => decide (p.1.1 = p.2.1))
      (encPair (encPair enc₁ enc₂) (encPair enc₁ enc₂)) encBool :=
    h₁.comp ((LS.fst.comp LS.fst).prod (LS.fst.comp LS.snd))
  have b : LS (fun p : (α × β) × (α × β) => decide (p.1.2 = p.2.2))
      (encPair (encPair enc₁ enc₂) (encPair enc₁ enc₂)) encBool :=
    h₂.comp ((LS.snd.comp LS.fst).prod (LS.snd.comp LS.snd))
  refine (LS.and' a b).congr (fun p => ?_)
  simp only [Prod.ext_iff, Bool.decide_and]
theorem LS.natPairEq :
    LS (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1 = p.2))
      (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool :=
  LS.eqProd LS.natEq LS.natEq
theorem pair_bound {encP : π ↪ List Bool} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {par : γ → π} {list : γ → List α}
    (hp : LinB (fun x => (encIn x).length) (fun x => (encP (par x)).length))
    (hl : LinB (fun x => (encIn x).length) (fun x => (encList enc (list x)).length)) :
    ∃ K, ∀ x, ∀ a ∈ list x, (encPair encP enc (par x, a)).length ≤ K * ((encIn x).length + 1) := by
  obtain ⟨cp, hcp⟩ := hp
  obtain ⟨cl, hcl⟩ := hl
  refine ⟨2 * cp + cl + 1, fun x a ha => ?_⟩
  rw [length_encPair]
  have := hcp x
  have := hcl x
  have := length_le_encList_of_mem enc ha
  nlinarith
theorem LS.filterWith {encP : π ↪ List Bool} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {t : π × α → Bool} {par : γ → π} {list : γ → List α}
    (ht : LS t (encPair encP enc) encBool) (hpar : LS par encIn encP)
    (hlist : LS list encIn (encList enc)) :
    LS (fun x => (list x).filter fun a => t (par x, a)) encIn (encList enc) := by
  have hpB := hpar.length_le
  have hlB := hlist.length_le
  obtain ⟨K, hK⟩ := pair_bound hpB hlB
  obtain ⟨dt, ht'⟩ := ht
  obtain ⟨dp, hp'⟩ := hpar
  obtain ⟨dl, hl'⟩ := hlist
  have h := ComputableInO.filterWith ht' hp' hl'
  have hlen : LinB (fun x => (encIn x).length) (fun x => (list x).length + 1) :=
    (hlB.add (LinB.const 1)).mono
      (fun x => by have := length_le_length_encList enc (list x); omega)
  have hR : LinB (fun x => (encIn x).length) (fun x => K * ((encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_succ).add (LinB.const 1)
  refine LS.of_poly h ?_ ?_
  · refine ((((LinB.self.poly.add (polyBounded_succ_pow dp)).add (polyBounded_succ_pow dl)).add
      (hlen.poly.mul ((hpB.poly.add hlB.poly).add (hR.poly.pow dt))))).mono ?_
    intro x
    have : listMax (fun a => ((encPair encP enc (par x, a)).length + 1) ^ dt) (list x) ≤
        (K * ((encIn x).length + 1) + 1) ^ dt :=
      listMax_le fun a ha => Nat.pow_le_pow_left (by have := hK x a ha; omega) dt
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)) _
  · refine ((((LinB.self.add linB_succ).add linB_succ).add hpB).add hlB).add hR |>.mono ?_
    intro x
    have : listMax (fun a => (encPair encP enc (par x, a)).length + 1) (list x) ≤
        K * ((encIn x).length + 1) + 1 :=
      listMax_le fun a ha => by have := hK x a ha; omega
    exact Nat.add_le_add_left this _
theorem LS.findWith {encP : π ↪ List Bool} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {t : π × α → Bool} {par : γ → π} {list : γ → List α}
    (ht : LS t (encPair encP enc) encBool) (hpar : LS par encIn encP)
    (hlist : LS list encIn (encList enc)) :
    LS (fun x => (list x).find? fun a => t (par x, a)) encIn (encOption enc) := by
  have hpB := hpar.length_le
  have hlB := hlist.length_le
  obtain ⟨K, hK⟩ := pair_bound hpB hlB
  obtain ⟨dt, ht'⟩ := ht
  obtain ⟨dp, hp'⟩ := hpar
  obtain ⟨dl, hl'⟩ := hlist
  have h := ComputableInO.findWith ht' hp' hl'
  have hlen : LinB (fun x => (encIn x).length) (fun x => (list x).length + 1) :=
    (hlB.add (LinB.const 1)).mono
      (fun x => by have := length_le_length_encList enc (list x); omega)
  have hR : LinB (fun x => (encIn x).length) (fun x => K * ((encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_succ).add (LinB.const 1)
  refine LS.of_poly h ?_ ?_
  · refine ((((LinB.self.poly.add (polyBounded_succ_pow dp)).add (polyBounded_succ_pow dl)).add
      (hlen.poly.mul ((hpB.poly.add hlB.poly).add (hR.poly.pow dt))))).mono ?_
    intro x
    have : listMax (fun a => ((encPair encP enc (par x, a)).length + 1) ^ dt) (list x) ≤
        (K * ((encIn x).length + 1) + 1) ^ dt :=
      listMax_le fun a ha => Nat.pow_le_pow_left (by have := hK x a ha; omega) dt
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)) _
  · refine ((((LinB.self.add linB_succ).add linB_succ).add hpB).add hlB).add hR |>.mono ?_
    intro x
    have : listMax (fun a => (encPair encP enc (par x, a)).length + 1) (list x) ≤
        K * ((encIn x).length + 1) + 1 :=
      listMax_le fun a ha => by have := hK x a ha; omega
    exact Nat.add_le_add_left this _
theorem LS.filterP {encP : π ↪ List Bool} {enc : α ↪ List Bool} {t : π × α → Bool}
    (ht : LS t (encPair encP enc) encBool) :
    LS (fun p : π × List α => p.2.filter fun a => t (p.1, a)) (encPair encP (encList enc))
      (encList enc) :=
  LS.filterWith ht LS.fst LS.snd
theorem LS.findP {encP : π ↪ List Bool} {enc : α ↪ List Bool} {t : π × α → Bool}
    (ht : LS t (encPair encP enc) encBool) :
    LS (fun p : π × List α => p.2.find? fun a => t (p.1, a)) (encPair encP (encList enc))
      (encOption enc) :=
  LS.findWith ht LS.fst LS.snd
theorem LS.anyP {encP : π ↪ List Bool} {enc : α ↪ List Bool} {t : π × α → Bool}
    (ht : LS t (encPair encP enc) encBool) :
    LS (fun p : π × List α => p.2.any fun a => t (p.1, a)) (encPair encP (encList enc)) encBool :=
  (LS.optionIsSome.comp (LS.findP ht)).congr fun p => by
    rw [Bool.eq_iff_iff]; simp [List.find?_isSome, List.any_eq_true]
theorem LS.natContains :
    LS (fun p : ℕ × List ℕ => p.2.contains p.1) (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat)) encBool :=
  (LS.anyP (t := fun q : ℕ × ℕ => decide (q.2 = q.1))
    (LS.natEq.comp (LS.snd.prod LS.fst))).congr fun p => by
    rw [Bool.eq_iff_iff]; simp [List.any_eq_true]
theorem length_bits_le_self (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self
theorem length_bits_add_le' (a b : ℕ) :
    (a + b).bits.length ≤ a.bits.length + b.bits.length + 1 := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega
theorem length_bits_mul_le (a b : ℕ) :
    (a * b).bits.length ≤ a.bits.length + b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha hb
theorem length_bits_le_of_le' {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h
theorem LS.length {enc : α ↪ List Bool} :
    LS (fun l : List α => l.length) (encList enc) Turing.MultiTapeTM.encNat := by
  have hstep : LS (fun p : ℕ × α => (fun n (_ : α) => n + 1) p.1 p.2) (encPair Turing.MultiTapeTM.encNat enc) Turing.MultiTapeTM.encNat :=
    LS.add' LS.fst (LS.const 1)
  refine (LS.foldl (list := fun l : List α => l) (init := fun _ => 0)
    (step := fun n (_ : α) => n + 1) LS.id (LS.const 0) hstep
    ⟨1, fun l i hi => ?_⟩).congr fun l => ?_
  · simp only [encNat_apply]
    have h1 : ((l.take i).foldl (fun n (_ : α) => n + 1) 0) = (l.take i).length := by
      generalize l.take i = m
      suffices ∀ c, m.foldl (fun n (_ : α) => n + 1) c = c + m.length by simpa using this 0
      induction m with
      | nil => simp
      | cons a m ih => intro c; simp [ih]; omega
    rw [h1]
    have := length_bits_le_self (l.take i).length
    have := length_le_length_encList enc l
    have := List.length_take_le i l
    omega
  · suffices ∀ c, l.foldl (fun n (_ : α) => n + 1) c = c + l.length by simpa using this 0
    induction l with
    | nil => simp
    | cons a m ih => intro c; simp [ih]; omega
theorem length_bits_sum_le (l : List ℕ) : l.sum.bits.length ≤ (encList Turing.MultiTapeTM.encNat l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, encList_cons, List.length_append, length_frame, encNat_apply]
    have := length_bits_add_le' a l.sum
    omega
theorem foldl_add_eq (l : List ℕ) (c : ℕ) : l.foldl (fun a b => a + b) c = c + l.sum := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => simp [ih]; omega
theorem LS.sumNat : LS (fun l : List ℕ => l.sum) (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hstep : LS (fun p : ℕ × ℕ => (fun a b : ℕ => a + b) p.1 p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    LS.natAdd
  refine (LS.foldl (list := fun l : List ℕ => l) (init := fun _ => 0)
    (step := fun a b : ℕ => a + b) LS.id (LS.const 0) hstep
    ⟨1, fun l i hi => ?_⟩).congr fun l => ?_
  · rw [foldl_add_eq]
    have := length_bits_sum_le (l.take i)
    have := length_encList_take_le Turing.MultiTapeTM.encNat l i
    simp only [encNat_apply, zero_add] at *
    omega
  · simp [foldl_add_eq]
theorem LS.countP {encP : π ↪ List Bool} {enc : α ↪ List Bool} {t : π × α → Bool}
    (ht : LS t (encPair encP enc) encBool) :
    LS (fun p : π × List α => p.2.countP fun a => t (p.1, a)) (encPair encP (encList enc)) Turing.MultiTapeTM.encNat :=
  (LS.length.comp (LS.filterP ht)).congr fun p => by simp [List.countP_eq_length_filter]
def zipTailStep [Inhabited α] (s : Option α × List (α × α)) (a : α) : Option α × List (α × α) :=
  (some a, if s.1.isSome then s.2 ++ [(s.1.getD default, a)] else s.2)
theorem foldl_zipTailStep_some [Inhabited α] (l : List α) (b : α) (acc : List (α × α)) :
    l.foldl zipTailStep (some b, acc) = ((b :: l).getLast?, acc ++ (b :: l).zip l) := by
  induction l generalizing b acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, zipTailStep, Option.isSome_some, if_true, Option.getD_some]
    rw [ih]
    simp
theorem foldl_zipTailStep [Inhabited α] (l : List α) :
    l.foldl zipTailStep (none, []) = (l.getLast?, l.zip l.tail) := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.foldl_cons, zipTailStep, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [foldl_zipTailStep_some]
    simp
theorem sum_zip_tail_le' (F G : α → ℕ) (l : List α) :
    ((l.zip l.tail).map fun p => F p.1 + G p.2).sum ≤ (l.map F).sum + (l.tail.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
      omega
theorem sum_zip_tail_le (F G : α → ℕ) (l : List α) :
    ((l.zip l.tail).map fun p => F p.1 + G p.2).sum ≤ (l.map F).sum + (l.map G).sum := by
  have := sum_zip_tail_le' F G l
  have : (l.tail.map G).sum ≤ (l.map G).sum := by
    cases l with
    | nil => simp
    | cons a l => simp
  omega
theorem length_encList_zip_tail_le (enc : α ↪ List Bool) (l : List α) :
    (encList (encPair enc enc) (l.zip l.tail)).length ≤ 3 * (encList enc l).length := by
  rw [length_encList', length_encList']
  have := sum_zip_tail_le (fun a => 4 * (enc a).length + 3) (fun a => 2 * (enc a).length) l
  have e1 : ((l.zip l.tail).map fun a => 2 * (encPair enc enc a).length + 1) =
      ((l.zip l.tail).map fun p => (4 * (enc p.1).length + 3) + 2 * (enc p.2).length) := by
    refine List.map_congr_left fun p _ => ?_
    rw [length_encPair]; ring
  rw [e1]
  refine this.trans ?_
  rw [← List.sum_map_add]
  rw [show (3 * (l.map fun a => 2 * (enc a).length + 1).sum) =
    (l.map fun a => 3 * (2 * (enc a).length + 1)).sum by rw [List.sum_map_mul_left]]
  exact List.sum_le_sum fun a _ => by omega
theorem length_encOption_getLast?_le (enc : α ↪ List Bool) (l : List α) :
    (encOption enc l.getLast?).length ≤ (encList enc l).length + 1 := by
  cases h : l.getLast? with
  | none => simp [encOption_none]
  | some a =>
    have := length_le_encList_of_mem enc (List.mem_of_getLast? h)
    simp only [encOption_some, List.length_cons]
    omega
theorem zipTail_state_le [Inhabited α] (enc : α ↪ List Bool) (l : List α) (i : ℕ) :
    (encPair (encOption enc) (encList (encPair enc enc))
      ((l.take i).foldl zipTailStep (none, []))).length ≤ 5 * ((encList enc l).length + 1) := by
  rw [foldl_zipTailStep, length_encPair]
  dsimp only
  have h1 := length_encOption_getLast?_le enc (l.take i)
  have h2 := length_encList_zip_tail_le enc (l.take i)
  have h3 := length_encList_take_le enc l i
  omega
theorem LS.zipTail [Inhabited α] {enc : α ↪ List Bool} :
    LS (fun l : List α => l.zip l.tail) (encList enc) (encList (encPair enc enc)) := by
  have hstep : LS (fun p : (Option α × List (α × α)) × α => zipTailStep p.1 p.2)
      (encPair (encPair (encOption enc) (encList (encPair enc enc))) enc)
      (encPair (encOption enc) (encList (encPair enc enc))) := by
    refine (LS.someP.comp LS.snd).prod ?_
    exact LS.ite (LS.optionIsSome.comp (LS.fst.comp LS.fst))
      (LS.snoc.comp ((LS.snd.comp LS.fst).prod
        (((LS.optionGetD default).comp (LS.fst.comp LS.fst)).prod LS.snd)))
      (LS.snd.comp LS.fst)
  have h := LS.foldl (list := fun l : List α => l)
    (init := fun _ => ((none : Option α), ([] : List (α × α)))) LS.id (LS.const _) hstep
    ⟨5, fun l i _ => zipTail_state_le enc l i⟩
  exact (LS.snd.comp h).congr fun l => by simp only [foldl_zipTailStep]
theorem sum_le_of_nodup_subset (f : α → ℕ) {l l' : List α} (hl : l.Nodup) (hs : l ⊆ l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨l₂, hp, hsub⟩ := hl.subperm hs
  rw [← (hp.map f).sum_eq]
  exact (hsub.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem length_encList_le_of_nodup_subset (enc : α ↪ List Bool) {l l' : List α} (hl : l.Nodup)
    (hs : l ⊆ l') : (encList enc l).length ≤ (encList enc l').length := by
  rw [length_encList', length_encList']
  exact sum_le_of_nodup_subset _ hl hs
theorem CS.iterate {β' : Type} [Inhabited β'] {Φ : γ → ℕ} {encIn : γ ↪ List Bool}
    {encB : β' ↪ List Bool} {n : γ → ℕ} {init : γ → β'} {step : β' → β'} {Φs : β' → ℕ}
    (hn : CS Φ n encIn Turing.MultiTapeTM.encNat) (hinit : CS Φ init encIn encB) (hstep : CS Φs step encB encB)
    (hcount : PolyBounded (fun x => Φ x + (encIn x).length) n)
    (hstate : ∃ k, ∀ x, ∀ j ≤ n x, (encB (step^[j] (init x))).length ≤
      k * (Φ x + (encIn x).length + 1))
    (hsize : ∃ k, ∀ x, ∀ j ≤ n x, Φs (step^[j] (init x)) ≤ k * (Φ x + (encIn x).length + 1)) :
    CS Φ (fun x => step^[n x] (init x)) encIn encB := by
  have hnB := hn.length_le
  obtain ⟨k, hk⟩ := hstate
  obtain ⟨k', hk'⟩ := hsize
  obtain ⟨dn, hn'⟩ := hn
  obtain ⟨di, hi'⟩ := hinit
  obtain ⟨ds, hs'⟩ := hstep
  set K := k + k' + 1 with hK
  have hb : ∀ x, ∀ j ≤ n x, Φs (step^[j] (init x)) + (encB (step^[j] (init x))).length ≤
      K * (Φ x + (encIn x).length + 1) := by
    intro x j hj
    have := hk x j hj
    have := hk' x j hj
    rw [hK]; nlinarith
  have h := ComputableInO.iterate hn' hi' hs'
    (R := fun x => (K * (Φ x + (encIn x).length + 1) + 1) ^ ds)
    (Q := fun x => K * (Φ x + (encIn x).length + 1) + 1)
    (B := fun x => k * (Φ x + (encIn x).length + 1))
    (fun x j hj => Nat.pow_le_pow_left (by have := hb x j hj; omega) ds)
    (fun x j hj => by have := hb x j hj; omega)
    (fun x j hj => hk x j hj)
  have hR : LinB (fun x => Φ x + (encIn x).length) (fun x => K * (Φ x + (encIn x).length + 1) + 1) :=
    (LinB.const_mul K linB_tot_succ).add (LinB.const 1)
  have hB : LinB (fun x => Φ x + (encIn x).length) (fun x => k * (Φ x + (encIn x).length + 1)) :=
    LinB.const_mul k linB_tot_succ
  refine CS.of_poly h ?_ ?_
  · exact ((polyB_tot_pow Φ encIn dn).add (polyB_tot_pow Φ encIn di)).add
      ((hcount.add (PolyBounded.const 1)).mul (((hR.poly.pow ds).add hB.poly).add
        ((hnB.add (LinB.const 1)).poly.pow 2)))
  · exact ((((linB_tot_succ.add linB_tot_succ).add hR).add hB).add hnB)
def rangeStep (s : ℕ × List ℕ) : ℕ × List ℕ := (s.1 + 1, s.2 ++ [s.1])
theorem rangeStep_iterate (j : ℕ) : rangeStep^[j] (0, []) = (j, List.range j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, List.range_succ]; rfl
theorem length_encList_range_le (m : ℕ) :
    (encList Turing.MultiTapeTM.encNat (List.range m)).length ≤ m * (2 * m.bits.length + 1) := by
  have := length_encList_le Turing.MultiTapeTM.encNat (List.range m) (b := m.bits.length) (fun a ha => by
    simp only [List.mem_range] at ha
    simpa using length_bits_le_of_le' ha.le)
  simpa using this
theorem LS.rangeStep : LS rangeStep (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))
    (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat)) :=
  (LS.add' LS.fst (LS.const 1)).prod (LS.snoc.comp (LS.snd.prod LS.fst))
theorem CS.range {Φ : γ → ℕ} {encIn : γ ↪ List Bool} {m : γ → ℕ} (hm : CS Φ m encIn Turing.MultiTapeTM.encNat)
    (hΦ : ∃ k, ∀ x, (m x + 1) * ((m x).bits.length + 1) ≤ k * (Φ x + (encIn x).length + 1)) :
    CS Φ (fun x => List.range (m x)) encIn (encList Turing.MultiTapeTM.encNat) := by
  obtain ⟨k, hk⟩ := hΦ
  have h := CS.iterate (step := rangeStep) (Φs := fun _ => 0) hm (CS.const (0, []))
    (CS.of_LS LS.rangeStep)
    (LinB.poly ⟨k, fun x => by have := hk x; nlinarith⟩)
    ⟨3 * k + 3, fun x j hj => by
      rw [rangeStep_iterate, length_encPair]
      have h1 := length_encList_range_le j
      have h2 := length_bits_le_of_le' hj
      have h3 : j * (2 * j.bits.length + 1) ≤ (m x + 1) * (2 * ((m x).bits.length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have := hk x
      simp only [encNat_apply]
      nlinarith⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact (LS.compCS LS.snd h).congr fun x => by simp only [rangeStep_iterate]
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS
def zrep (z : ℤ) : Bool × ℕ := (decide (z < 0), z.natAbs)
theorem zrep_injective : Function.Injective zrep := by
  intro a b h
  simp only [zrep, Prod.mk.injEq, decide_eq_decide] at h
  omega
def encZ : ℤ ↪ List Bool :=
  ⟨fun z => encPair encBool Turing.MultiTapeTM.encNat (zrep z),
    fun a b h => zrep_injective ((encPair encBool Turing.MultiTapeTM.encNat).injective h)⟩
theorem encZ_apply (z : ℤ) : encZ z = encPair encBool Turing.MultiTapeTM.encNat (zrep z) := rfl
theorem length_encZ (z : ℤ) : (encZ z).length = z.natAbs.bits.length + 3 := by
  simp [encZ_apply, length_encPair, zrep, encBool_apply]
theorem LS.ofZ {β : Type} {encOut : β ↪ List Bool} {f : ℤ → β} {g : Bool × ℕ → β}
    (hg : LS g (encPair encBool Turing.MultiTapeTM.encNat) encOut) (h : ∀ z, f z = g (zrep z)) : LS f encZ encOut :=
  (LS.of_encIn_eq hg zrep (fun _ => rfl)).congr fun z => (h z).symm
theorem LS.zNeg : LS (fun z : ℤ => -z) encZ encZ := by
  have hg : LS (fun p : Bool × ℕ => ((!p.1 && decide (0 < p.2)), p.2)) (encPair encBool Turing.MultiTapeTM.encNat)
      (encPair encBool Turing.MultiTapeTM.encNat) :=
    (LS.and' (LS.not' LS.fst) (LS.lt' (LS.const 0) LS.snd)).prod LS.snd
  refine LS.of_enc_eq (LS.of_encIn_eq hg zrep (fun _ => rfl)) (fun z => ?_)
  rw [encZ_apply]
  congr 1
  simp only [zrep, Prod.mk.injEq, Int.natAbs_neg, and_true]
  rcases lt_trichotomy z 0 with h | h | h
  · have : ¬ (-z < 0) := by omega
    simp [h, this] <;> omega
  · subst h; simp
  · have : ¬ (z < 0) := by omega
    simp [h, this] <;> omega
theorem zlt_rep (z : ℤ) (c : ℕ) :
    decide (z < (c : ℤ)) = (decide (z < 0) || decide (z.natAbs < c)) := by
  by_cases hz : z < 0
  · simp only [hz, decide_true, Bool.true_or, decide_eq_true_eq]; omega
  · have : z < c ↔ z.natAbs < c := ⟨fun h => by omega, fun h => by omega⟩
    simp only [hz, decide_false, Bool.false_or, this]
theorem LS.zLtNat : LS (fun p : ℤ × ℕ => decide (p.1 < (p.2 : ℤ))) (encPair encZ Turing.MultiTapeTM.encNat) encBool := by
  have hg : LS (fun p : (Bool × ℕ) × ℕ => p.1.1 || decide (p.1.2 < p.2))
      (encPair (encPair encBool Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    LS.or' (LS.fst.comp LS.fst) (LS.lt' (LS.snd.comp LS.fst) LS.snd)
  exact (LS.of_encIn_eq hg (fun p : ℤ × ℕ => (zrep p.1, p.2)) (fun _ => rfl)).congr
    fun p => (zlt_rep p.1 p.2).symm
def zAddSubRep (p : (Bool × ℕ) × ℕ × ℕ) : Bool × ℕ :=
  let P := (if p.1.1 then 0 else p.1.2) + p.2.1
  let Q := (if p.1.1 then p.1.2 else 0) + p.2.2
  (decide (P < Q), if P < Q then Q - P else P - Q)
theorem zAddSubRep_eq (z : ℤ) (a b : ℕ) : zrep (z + a - b) = zAddSubRep (zrep z, a, b) := by
  simp only [zrep, zAddSubRep]
  rcases lt_or_ge z 0 with h | h
  · simp only [h, decide_true, if_true, zero_add]
    ext
    · simp only [decide_eq_decide]; omega
    · simp only; split_ifs <;> omega
  · have : ¬ z < 0 := by omega
    simp only [this, decide_false, Bool.false_eq_true, if_false, add_zero]
    ext
    · simp only [decide_eq_decide]; omega
    · simp only; split_ifs <;> omega
theorem LS.zAddSubRep : LS zAddSubRep (encPair (encPair encBool Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (encPair encBool Turing.MultiTapeTM.encNat) := by
  have hP : LS (fun p : (Bool × ℕ) × ℕ × ℕ => (if p.1.1 then 0 else p.1.2) + p.2.1)
      (encPair (encPair encBool Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    LS.add' (LS.ite (LS.fst.comp LS.fst) (LS.const 0) (LS.snd.comp LS.fst)) (LS.fst.comp LS.snd)
  have hQ : LS (fun p : (Bool × ℕ) × ℕ × ℕ => (if p.1.1 then p.1.2 else 0) + p.2.2)
      (encPair (encPair encBool Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    LS.add' (LS.ite (LS.fst.comp LS.fst) (LS.snd.comp LS.fst) (LS.const 0)) (LS.snd.comp LS.snd)
  have hPQ := hP.prod hQ
  have h2 : LS (fun q : ℕ × ℕ => (decide (q.1 < q.2), if decide (q.1 < q.2) then q.2 - q.1 else q.1 - q.2))
      (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair encBool Turing.MultiTapeTM.encNat) :=
    LS.natLt.prod (LS.ite LS.natLt (LS.sub' LS.snd LS.fst) (LS.sub' LS.fst LS.snd))
  refine (h2.comp hPQ).congr fun p => ?_
  unfold HypRecov.IMPL.FLOW.zAddSubRep
  simp only [decide_eq_true_eq]
theorem LS.zAddSub : LS (fun p : ℤ × ℕ × ℕ => p.1 + p.2.1 - p.2.2)
    (encPair encZ (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encZ := by
  refine LS.of_enc_eq (LS.of_encIn_eq LS.zAddSubRep (fun p : ℤ × ℕ × ℕ => (zrep p.1, p.2))
    (fun _ => rfl)) (fun p => ?_)
  rw [encZ_apply, zAddSubRep_eq]
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
abbrev encArc : ℕ × ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
abbrev encKey : ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
abbrev encFE : (ℕ × ℕ) × ℤ ↪ List Bool := encPair encKey encZ
abbrev encArcs : List (ℕ × ℕ × ℕ) ↪ List Bool := encList encArc
abbrev encFl : List ((ℕ × ℕ) × ℤ) ↪ List Bool := encList encFE
abbrev encNL : List ℕ ↪ List Bool := encList Turing.MultiTapeTM.encNat
def capTerm (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ :=
  if (decide (q.2.1 = q.1.1) && decide (q.2.2.1 = q.1.2)) then q.2.2.2 else 0
theorem capTerm_ls : LS capTerm (encPair encKey encArc) Turing.MultiTapeTM.encNat :=
  LS.ite (LS.and' (LS.eq' (LS.fst.comp LS.snd) (LS.fst.comp LS.fst))
      (LS.eq' (LS.fst.comp (LS.snd.comp LS.snd)) (LS.snd.comp LS.fst)))
    (LS.snd.comp (LS.snd.comp LS.snd)) (LS.const 0)
theorem cap_ls : LS (fun p : List (ℕ × ℕ × ℕ) × ℕ × ℕ => cap p.1 p.2.1 p.2.2)
    (encPair encArcs encKey) Turing.MultiTapeTM.encNat := by
  have hm : LS (fun p : List (ℕ × ℕ × ℕ) × ℕ × ℕ => p.1.map fun a => capTerm (p.2, a))
      (encPair encArcs encKey) encNL := by
    refine LS.mapWith capTerm_ls LS.snd LS.fst ⟨3, fun p => ?_⟩
    have h := length_encList_map_le (encA := encArc) (encB := Turing.MultiTapeTM.encNat) (fun a => capTerm (p.2, a)) 1
      (fun a => by
        simp only [capTerm, length_encPair]
        split_ifs <;> simp <;> omega) p.1
    dsimp only
    rw [length_encPair]
    have : (encArcs p.1).length = (encList encArc p.1).length := rfl
    omega
  refine (LS.sumNat.comp hm).congr fun p => ?_
  simp only [cap, capTerm]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  by_cases h1 : a.1 = p.2.1 <;> by_cases h2 : a.2.1 = p.2.2 <;> simp [h1, h2]
def flowV' (fl : List ((ℕ × ℕ) × ℤ)) (x y : ℕ) : ℤ :=
  if (fl.find? fun q => decide (q.1 = (x, y))).isSome then
    ((fl.find? fun q => decide (q.1 = (x, y))).getD ((0, 0), 0)).2
  else if (fl.find? fun q => decide (q.1 = (y, x))).isSome then
    -((fl.find? fun q => decide (q.1 = (y, x))).getD ((0, 0), 0)).2
  else 0
theorem flowV_eq' (fl : List ((ℕ × ℕ) × ℤ)) (x y : ℕ) : flowV fl x y = flowV' fl x y := by
  unfold flowV flowV'
  cases h1 : fl.find? (fun q => decide (q.1 = (x, y))) with
  | some q => simp
  | none =>
    cases h2 : fl.find? (fun q => decide (q.1 = (y, x))) with
    | some q => simp
    | none => simp
theorem keyTest_ls :
    LS (fun r : (ℕ × ℕ) × ((ℕ × ℕ) × ℤ) => decide (r.2.1 = r.1)) (encPair encKey encFE) encBool :=
  LS.natPairEq.comp ((LS.fst.comp LS.snd).prod LS.fst)
theorem flowV_ls : LS (fun p : List ((ℕ × ℕ) × ℤ) × ℕ × ℕ => flowV p.1 p.2.1 p.2.2)
    (encPair encFl encKey) encZ := by
  have o1 : LS (fun p : List ((ℕ × ℕ) × ℤ) × ℕ × ℕ => p.1.find? fun q => decide (q.1 = (p.2.1, p.2.2)))
      (encPair encFl encKey) (encOption encFE) :=
    LS.findWith (par := fun p : List ((ℕ × ℕ) × ℤ) × ℕ × ℕ => (p.2.1, p.2.2)) keyTest_ls
      ((LS.fst.comp LS.snd).prod (LS.snd.comp LS.snd)) LS.fst
  have o2 : LS (fun p : List ((ℕ × ℕ) × ℤ) × ℕ × ℕ => p.1.find? fun q => decide (q.1 = (p.2.2, p.2.1)))
      (encPair encFl encKey) (encOption encFE) :=
    LS.findWith (par := fun p : List ((ℕ × ℕ) × ℤ) × ℕ × ℕ => (p.2.2, p.2.1)) keyTest_ls
      ((LS.snd.comp LS.snd).prod (LS.fst.comp LS.snd)) LS.fst
  have h := LS.ite (LS.optionIsSome.comp o1) (LS.snd.comp ((LS.optionGetD ((0, 0), 0)).comp o1))
    (LS.ite (LS.optionIsSome.comp o2) (LS.zNeg.comp (LS.snd.comp ((LS.optionGetD ((0, 0), 0)).comp o2)))
      (LS.const (0 : ℤ)))
  exact h.congr fun p => (flowV_eq' p.1 p.2.1 p.2.2).symm
theorem posRes_ls :
    LS (fun p : (List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × ℕ × ℕ => posRes p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encArcs encFl) encKey) encBool :=
  LS.zLtNat.comp ((flowV_ls.comp ((LS.snd.comp LS.fst).prod LS.snd)).prod
    (cap_ls.comp ((LS.fst.comp LS.fst).prod LS.snd)))
abbrev encAF : List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ) ↪ List Bool := encPair encArcs encFl
theorem anyPos_ls :
    LS (fun q : ((List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × ℕ) × List ℕ =>
        q.2.any fun x => posRes q.1.1.1 q.1.1.2 x q.1.2)
      (encPair (encPair encAF Turing.MultiTapeTM.encNat) encNL) encBool := by
  have ht : LS (fun r : ((List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × ℕ) × ℕ =>
      posRes r.1.1.1 r.1.1.2 r.2 r.1.2) (encPair (encPair encAF Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
    posRes_ls.comp ((LS.fst.comp LS.fst).prod (LS.snd.prod (LS.snd.comp LS.fst)))
  exact LS.anyP ht
theorem reachTest_ls :
    LS (fun r : ((List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × List ℕ) × ℕ =>
        !(r.1.2.contains r.2) && r.1.2.any (fun x => posRes r.1.1.1 r.1.1.2 x r.2))
      (encPair (encPair encAF encNL) Turing.MultiTapeTM.encNat) encBool :=
  LS.and' (LS.not' (LS.natContains.comp (LS.snd.prod (LS.snd.comp LS.fst))))
    (anyPos_ls.comp (((LS.fst.comp LS.fst).prod LS.snd).prod (LS.snd.comp LS.fst)))
theorem reachStep_ls :
    LS (fun p : (List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × List ℕ × List ℕ =>
        reachStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encAF (encPair encNL encNL)) encNL := by
  have hf : LS (fun p : (List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × List ℕ × List ℕ =>
      p.2.1.filter fun y => !(p.2.2.contains y) && p.2.2.any (fun x => posRes p.1.1 p.1.2 x y))
      (encPair encAF (encPair encNL encNL)) encNL :=
    LS.filterWith (par := fun p : (List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × List ℕ × List ℕ =>
      (p.1, p.2.2)) reachTest_ls (LS.fst.prod (LS.snd.comp LS.snd)) (LS.fst.comp LS.snd)
  exact LS.listAppend.comp ((LS.snd.comp LS.snd).prod hf)
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
abbrev encH : List (List ℕ × ℕ) ↪ List Bool := encList (encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
abbrev encFI : FI ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair encH (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
def NI (x : FI) : ℕ := x.1 + 2 * x.2.1.length
def BI (x : FI) : ℕ := NI x + x.2.2.2.2 + x.2.2.1 + x.2.2.2.1 + 1
def LI (x : FI) : ℕ := (BI x).bits.length
def AI (x : FI) : ℕ := x.2.1.length + (x.2.1.map fun p => p.1.length).sum
def ΦF (x : FI) : ℕ := (NI x + AI x + x.2.2.2.2 + 1) * (LI x + 1)
def arcsI (x : FI) : List (ℕ × ℕ × ℕ) := gadArcs x.1 x.2.2.2.2 0 x.2.1
theorem bits_le_LI {x : FI} {a : ℕ} (h : a ≤ BI x) : a.bits.length ≤ LI x := length_bits_le_of_le' h
theorem reach_nodup_mem (r : ℕ → ℕ → ℤ) (N s : ℕ) :
    ∀ j, (reach r N s j).Nodup ∧ ∀ z ∈ reach r N s j, z = s ∨ z < N
  | 0 => by simp [reach]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := reach_nodup_mem r N s j
    simp only [reach]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨h1, List.nodup_range.filter _, ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hb
      have : (reach r N s j).contains a = true := by rw [List.contains_iff_mem]; exact ha
      rw [this] at hb
      exact absurd hb.2.1 (by simp)
    · intro z hz
      rw [List.mem_append] at hz
      rcases hz with hz | hz
      · exact h2 z hz
      · right
        simp only [List.mem_filter, List.mem_range] at hz
        exact hz.1
theorem reach_length_le (r : ℕ → ℕ → ℤ) (N s j : ℕ) : (reach r N s j).length ≤ N + 1 := by
  obtain ⟨h1, h2⟩ := reach_nodup_mem r N s j
  have hsub : reach r N s j ⊆ s :: List.range N := by
    intro z hz
    rcases h2 z hz with h | h
    · simp [h]
    · simp [h]
  simpa using (h1.subperm hsub).length_le
theorem length_encList_reach_le (r : ℕ → ℕ → ℤ) (N s j b : ℕ) (hs : s ≤ b) (hN : N ≤ b) :
    (encList Turing.MultiTapeTM.encNat (reach r N s j)).length ≤ (N + 1) * (2 * b.bits.length + 1) := by
  have h := length_encList_le Turing.MultiTapeTM.encNat (reach r N s j) (b := b.bits.length) (fun z hz => by
    rcases (reach_nodup_mem r N s j).2 z hz with h | h
    · subst h; simpa using length_bits_le_of_le' hs
    · simpa using length_bits_le_of_le' (by omega : z ≤ b))
  exact h.trans (Nat.mul_le_mul_right _ (reach_length_le r N s j))
theorem backPath_len_mem (r : ℕ → ℕ → ℤ) (N s : ℕ) : ∀ j y,
    (backPath r N s j y).length ≤ j + 1 ∧
      ∀ z ∈ backPath r N s j y, z = y ∨ z ∈ reach r N s j
  | 0, y => by simp [backPath]
  | j + 1, y => by
    by_cases hc : (reach r N s j).contains y
    · have hb : backPath r N s (j + 1) y = backPath r N s j y := by
        simp only [backPath, hc, if_true]
      rw [hb]
      obtain ⟨h1, h2⟩ := backPath_len_mem r N s j y
      refine ⟨by omega, fun z hz => ?_⟩
      rcases h2 z hz with h | h
      · exact Or.inl h
      · exact Or.inr (reach_succ_sub r N s j z h)
    · cases hf : (reach r N s j).find? (fun x => decide (0 < r x y)) with
      | some x =>
        have hb : backPath r N s (j + 1) y = backPath r N s j x ++ [y] := by
          simp only [backPath, hc, hf, Bool.false_eq_true, if_false]
        rw [hb]
        obtain ⟨h1, h2⟩ := backPath_len_mem r N s j x
        have hx := List.mem_of_find?_eq_some hf
        refine ⟨by simp; omega, fun z hz => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | hz
        · rcases h2 z hz with h | h
          · subst h; exact Or.inr (reach_succ_sub r N s j z hx)
          · exact Or.inr (reach_succ_sub r N s j z h)
        · exact Or.inl hz
      | none =>
        have hb : backPath r N s (j + 1) y = [y] := by
          simp only [backPath, hc, hf, Bool.false_eq_true, if_false]
        rw [hb]
        simp
theorem length_gadArcs (n K : ℕ) : ∀ (H : List (List ℕ × ℕ)) (i : ℕ),
    (gadArcs n K i H).length = H.length + 2 * (H.map fun p => p.1.length).sum
  | [], _ => rfl
  | (e, w) :: H, i => by
    simp only [gadArcs, gad, List.length_append, List.length_cons, List.length_map,
      length_gadArcs n K H, List.map_cons, List.sum_cons]
    ring
theorem len_map1 (a K L : ℕ) (ha : a.bits.length ≤ L) (hK : K.bits.length ≤ L) :
    ∀ e : List ℕ, (encArcs (e.map fun x => (x, a, K))).length ≤
      2 * (encList Turing.MultiTapeTM.encNat e).length + e.length * (6 * L + 3)
  | [] => by simp
  | x :: e => by
    have ih := len_map1 a K L ha hK e
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, length_encPair,
      encNat_apply, List.length_cons] at ih ⊢
    nlinarith
theorem len_map2 (b K L : ℕ) (hb : b.bits.length ≤ L) (hK : K.bits.length ≤ L) :
    ∀ e : List ℕ, (encArcs (e.map fun x => (b, x, K))).length ≤
      2 * (encList Turing.MultiTapeTM.encNat e).length + e.length * (6 * L + 3)
  | [] => by simp
  | x :: e => by
    have ih := len_map2 b K L hb hK e
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, length_encPair,
      encNat_apply, List.length_cons] at ih ⊢
    nlinarith
theorem encArcs_append (l₁ l₂ : List (ℕ × ℕ × ℕ)) :
    (encArcs (l₁ ++ l₂)).length = (encArcs l₁).length + (encArcs l₂).length := by
  show (encList encArc (l₁ ++ l₂)).length = (encList encArc l₁).length + (encList encArc l₂).length
  rw [length_encList', length_encList', length_encList', List.map_append, List.sum_append]
theorem len_gad (n K i L : ℕ) (e : List ℕ) (w : ℕ) (hi : (n + 2 * i + 1).bits.length ≤ L)
    (hK : K.bits.length ≤ L) :
    (encArcs (gad n K i e w)).length ≤
      (2 * (encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat (e, w)).length + 1) + (e.length + 1) * (12 * L + 15) := by
  have hi' : (n + 2 * i).bits.length ≤ L := (length_bits_le_of_le' (by omega)).trans hi
  have h1 := len_map1 (n + 2 * i) K L hi' hK e
  have h2 := len_map2 (n + 2 * i + 1) K L hi hK e
  have e1 : (encArcs (gad n K i e w)).length = (2 * (encArc (n + 2 * i, n + 2 * i + 1, w)).length + 1)
      + (encArcs (e.map fun x => (x, n + 2 * i, K))).length +
      (encArcs (e.map fun x => (n + 2 * i + 1, x, K))).length := by
    unfold gad
    rw [show ((n + 2 * i, n + 2 * i + 1, w) :: (List.map (fun x => (x, n + 2 * i, K)) e ++
        List.map (fun x => (n + 2 * i + 1, x, K)) e)) = [(n + 2 * i, n + 2 * i + 1, w)] ++
        (List.map (fun x => (x, n + 2 * i, K)) e ++ List.map (fun x => (n + 2 * i + 1, x, K)) e)
        from rfl, encArcs_append, encArcs_append]
    simp only [encArcs, encList_cons, encList_nil, List.append_nil, length_frame]
    all_goals omega
  rw [e1]
  simp only [length_encPair, encNat_apply] at *
  nlinarith
theorem len_gadArcs (n K L : ℕ) (hK : K.bits.length ≤ L) : ∀ (H : List (List ℕ × ℕ)) (i : ℕ),
    (n + 2 * (i + H.length)).bits.length ≤ L →
    (encArcs (gadArcs n K i H)).length ≤
      (encH H).length + (H.length + (H.map fun p => p.1.length).sum) * (12 * L + 15)
  | [], _, _ => by simp [gadArcs]
  | (e, w) :: H, i, hL => by
    have hi : (n + 2 * i + 1).bits.length ≤ L :=
      (length_bits_le_of_le' (by simp only [List.length_cons]; omega)).trans hL
    have ih := len_gadArcs n K L hK H (i + 1)
      ((length_bits_le_of_le' (by simp only [List.length_cons]; omega)).trans hL)
    have hg := len_gad n K i L e w hi hK
    simp only [gadArcs, encArcs_append]
    have e2 : (encH ((e, w) :: H)).length =
        (2 * (encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat (e, w)).length + 1) + (encH H).length := by
      simp only [encH, encList_cons, List.length_append, length_frame]
    rw [e2]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    nlinarith
theorem len_arcsI (x : FI) :
    (encArcs (arcsI x)).length ≤ (encH x.2.1).length + AI x * (12 * LI x + 15) := by
  have := len_gadArcs x.1 x.2.2.2.2 (LI x) (bits_le_LI (by unfold BI; omega)) x.2.1 0
    (bits_le_LI (by unfold BI NI; omega))
  simpa [arcsI, AI] using this
theorem length_arcsI (x : FI) : (arcsI x).length ≤ 2 * AI x := by
  rw [arcsI, length_gadArcs, AI]; omega
theorem len_encFl (b : ℕ) : ∀ (fl : List ((ℕ × ℕ) × ℤ)), (∀ q ∈ fl, (encZ q.2).length ≤ b) →
    (encFl fl).length ≤ 2 * (encList encKey (fl.map Prod.fst)).length + fl.length * (2 * b + 1)
  | [], _ => by simp
  | q :: fl, h => by
    have ih := len_encFl b fl (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hq := h q (List.mem_cons_self ..)
    simp only [encFl, List.map_cons, encList_cons, List.length_append, length_frame, length_encPair,
      List.length_cons] at ih hq ⊢
    nlinarith
theorem len_keys_le : ∀ (arcs : List (ℕ × ℕ × ℕ)),
    (encList encKey (keysOf arcs)).length ≤ (encList encArc arcs).length
  | [] => by simp [keysOf]
  | a :: arcs => by
    have ih := len_keys_le arcs
    simp only [keysOf, List.map_cons, encList_cons, List.length_append, length_frame,
      length_encPair] at ih ⊢
    omega
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.PR
open Turing.MultiTapeTM HypRecov.LS
variable {α β γ δ α' β' : Type}
def TP (τ : α → ℕ) (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ d, ComputableInO f encIn encOut (fun a => (τ a + (encIn a).length + 1) ^ d)
    (fun a => (encIn a).length + 1)
section
variable {τ : α → ℕ} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
theorem pbT (τ : α → ℕ) (encIn : α ↪ List Bool) (d : ℕ) :
    PolyBounded (fun a => τ a + (encIn a).length) (fun a => (τ a + (encIn a).length + 1) ^ d) :=
  PolyBounded.of_forall_le 1 d (fun _ => by simp)
theorem pbT_len (τ : α → ℕ) (encIn : α ↪ List Bool) :
    PolyBounded (fun a => τ a + (encIn a).length) (fun a => (encIn a).length) :=
  PolyBounded.of_forall_le 1 1 (fun _ => by simp; omega)
theorem pbT_τ (τ : α → ℕ) (encIn : α ↪ List Bool) :
    PolyBounded (fun a => τ a + (encIn a).length) τ :=
  PolyBounded.of_forall_le 1 1 (fun _ => by simp; omega)
theorem linT {u : α → ℕ} (h : LinB (fun a => (encIn a).length) u) :
    PolyBounded (fun a => τ a + (encIn a).length) u := by
  obtain ⟨k, hk⟩ := h
  exact PolyBounded.of_forall_le k 1 fun a => by
    simp only [pow_one]; exact (hk a).trans (Nat.mul_le_mul_left _ (by dsimp only; omega))
theorem TP.of_poly {T S : α → ℕ} (h : ComputableInO f encIn encOut T S)
    (hT : PolyBounded (fun a => τ a + (encIn a).length) T)
    (hS : LinB (fun a => (encIn a).length) S) : TP τ f encIn encOut := by
  obtain ⟨c, d, hc⟩ := hT.exists_le
  obtain ⟨k, hk⟩ := hS
  exact ⟨d, h.mono (c + k)
    (fun a => (hc a).trans (Nat.mul_le_mul (by omega) (by omega)))
    (fun a => (hk a).trans (Nat.mul_le_mul (by omega) (by dsimp only; omega)))⟩
theorem TP.length_le (h : TP τ f encIn encOut) :
    LinB (fun a => (encIn a).length) (fun a => (encOut (f a)).length) := by
  obtain ⟨d, c, -, hl⟩ := h
  exact ⟨2 * c, fun a => by have := hl a; nlinarith⟩
theorem TP.of_LS (h : LS f encIn encOut) : TP τ f encIn encOut := by
  obtain ⟨d, h⟩ := h
  exact TP.of_poly h (((pbT_len τ encIn).add (PolyBounded.const 1)).pow d) linB_succ
theorem TP.mono_τ {τ' : α → ℕ} (h : TP τ f encIn encOut)
    (hτ : PolyBounded (fun a => τ' a + (encIn a).length) τ) : TP τ' f encIn encOut := by
  obtain ⟨d, h⟩ := h
  exact TP.of_poly h (((hτ.add (pbT_len τ' encIn)).add (PolyBounded.const 1)).pow d) linB_succ
theorem TP.comp {g : δ → α} {encD : δ ↪ List Bool} {τ' : δ → ℕ}
    (hf : TP τ f encIn encOut) (hg : TP τ' g encD encIn)
    (hτ : PolyBounded (fun a => τ' a + (encD a).length) (fun a => τ (g a))) :
    TP τ' (fun a => f (g a)) encD encOut := by
  have hl := hg.length_le
  obtain ⟨d₁, hg'⟩ := hg
  obtain ⟨d₂, hf'⟩ := hf
  have hm : PolyBounded (fun a => τ' a + (encD a).length)
      (fun a => τ (g a) + (encIn (g a)).length + 1) :=
    (hτ.add (linT (τ := τ') hl)).add (PolyBounded.const 1)
  have hS : LinB (fun a => (encD a).length) (fun a => (encIn (g a)).length + 1) :=
    hl.add (LinB.const 1)
  exact TP.of_poly (hf'.comp hg') ((pbT τ' encD d₁).add (hm.pow d₂)) (linB_succ.add hS)
theorem LS.compTP {g : δ → α} {encD : δ ↪ List Bool} {τ' : δ → ℕ}
    (hf : LS f encIn encOut) (hg : TP τ' g encD encIn) : TP τ' (fun a => f (g a)) encD encOut :=
  TP.comp (τ := fun _ => 0) (TP.of_LS hf) hg (PolyBounded.const 0)
theorem TP.prod {enc₂ : γ ↪ List Bool} {g : α → γ} (hf : TP τ f encIn encOut)
    (hg : TP τ g encIn enc₂) : TP τ (fun a => (f a, g a)) encIn (encPair encOut enc₂) := by
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  exact TP.of_poly (hf'.prod hg') ((pbT τ encIn d₁).add (pbT τ encIn d₂))
    (linB_succ.add linB_succ)
theorem TP.ite {c : α → Bool} {g : α → β} (hc : TP τ c encIn encBool) (hf : TP τ f encIn encOut)
    (hg : TP τ g encIn encOut) : TP τ (fun a => if c a then f a else g a) encIn encOut := by
  obtain ⟨d₀, hc'⟩ := hc
  obtain ⟨d₁, hf'⟩ := hf
  obtain ⟨d₂, hg'⟩ := hg
  refine TP.of_poly (hc'.ite hf' hg') ?_ ?_
  · refine ((pbT τ encIn d₀).add ((pbT τ encIn d₁).add (pbT τ encIn d₂))).mono (fun a => ?_)
    split_ifs <;> omega
  · refine (linB_succ.add (linB_succ.add linB_succ)).mono (fun a => ?_)
    split_ifs <;> omega
theorem TP.congr {g : α → β} (hf : TP τ f encIn encOut) (h : ∀ a, f a = g a) :
    TP τ g encIn encOut := by
  have : f = g := funext h
  exact this ▸ hf
theorem TP.of_enc_eq {encC : γ ↪ List Bool} {g : α → γ} (hf : TP τ f encIn encOut)
    (h : ∀ a, encC (g a) = encOut (f a)) : TP τ g encIn encC :=
  let ⟨d, hf'⟩ := hf
  ⟨d, hf'.of_enc_eq h⟩
theorem TP.of_encIn_eq {encD : δ ↪ List Bool} (hf : TP τ f encIn encOut) (g : δ → α)
    (hg : ∀ a, encIn (g a) = encD a) : TP (fun a => τ (g a)) (fun a => f (g a)) encD encOut := by
  obtain ⟨d, hf'⟩ := hf
  refine ⟨d, (hf'.of_encIn_eq g hg).mono_le (fun a => ?_) (fun a => ?_)⟩ <;>
    simp only [Function.comp_apply, hg a, le_refl]
theorem TP.fst' {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} {f : α → β × γ}
    (h : TP τ f encIn (encPair enc₁ enc₂)) : TP τ (fun a => (f a).1) encIn enc₁ :=
  LS.compTP LS.fst h
theorem TP.snd' {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} {f : α → β × γ}
    (h : TP τ f encIn (encPair enc₁ enc₂)) : TP τ (fun a => (f a).2) encIn enc₂ :=
  LS.compTP LS.snd h
theorem TP.iterate [Inhabited β'] {encB : β' ↪ List Bool} {n : α → ℕ} {init : α → β'}
    {step : β' → β'} {τs : β' → ℕ}
    (hn : TP τ n encIn Turing.MultiTapeTM.encNat) (hinit : TP τ init encIn encB) (hstep : TP τs step encB encB)
    (hcount : PolyBounded (fun x => τ x + (encIn x).length) n)
    (hstate : ∃ k, ∀ x, ∀ j ≤ n x, (encB (step^[j] (init x))).length ≤ k * ((encIn x).length + 1))
    (hsize : ∃ k, ∀ x, ∀ j ≤ n x, τs (step^[j] (init x)) ≤ k * (τ x + (encIn x).length + 1)) :
    TP τ (fun x => step^[n x] (init x)) encIn encB := by
  have hnB := hn.length_le
  obtain ⟨k, hk⟩ := hstate
  obtain ⟨k', hk'⟩ := hsize
  obtain ⟨dn, hn'⟩ := hn
  obtain ⟨di, hi'⟩ := hinit
  obtain ⟨ds, hs'⟩ := hstep
  set K := k + k' + 1 with hK
  have hb : ∀ x, ∀ j ≤ n x, τs (step^[j] (init x)) + (encB (step^[j] (init x))).length ≤
      K * (τ x + (encIn x).length + 1) := by
    intro x j hj
    have := hk x j hj
    have := hk' x j hj
    rw [hK]; nlinarith
  have h := ComputableInO.iterate hn' hi' hs'
    (R := fun x => (K * (τ x + (encIn x).length + 1) + 1) ^ ds)
    (Q := fun x => k * ((encIn x).length + 1) + 1)
    (B := fun x => k * ((encIn x).length + 1))
    (fun x j hj => Nat.pow_le_pow_left (by have := hb x j hj; omega) ds)
    (fun x j hj => by have := hk x j hj; omega)
    (fun x j hj => hk x j hj)
  have hR : PolyBounded (fun x => τ x + (encIn x).length)
      (fun x => K * (τ x + (encIn x).length + 1) + 1) :=
    ((PolyBounded.of_forall_le K 1 fun x => by simp)).add (PolyBounded.const 1)
  have hB : LinB (fun x => (encIn x).length) (fun x => k * ((encIn x).length + 1)) :=
    LinB.const_mul k linB_succ
  have hBp : PolyBounded (fun x => τ x + (encIn x).length) (fun x => k * ((encIn x).length + 1)) :=
    linT hB
  have hnBp : PolyBounded (fun x => τ x + (encIn x).length) (fun x => (Turing.MultiTapeTM.encNat (n x)).length) :=
    linT hnB
  refine TP.of_poly h ?_ ?_
  · exact ((pbT τ encIn dn).add (pbT τ encIn di)).add
      ((hcount.add (PolyBounded.const 1)).mul (((hR.pow ds).add hBp).add
        ((hnBp.add (PolyBounded.const 1)).pow 2)))
  · exact ((((linB_succ.add linB_succ).add (hB.add (LinB.const 1))).add hB).add hnB)
theorem TP.foldl {encA : α' ↪ List Bool} {encL : List α' ↪ List Bool} {encB : β' ↪ List Bool}
    [ListEncoding encA encL] [hSz : SizedListEncoding encA encL]
    {list : α → List α'} {init : α → β'} {step : β' → α' → β'} {τs : β' × α' → ℕ}
    (hlist : TP τ list encIn encL) (hinit : TP τ init encIn encB)
    (hstep : TP τs (fun p : β' × α' => step p.1 p.2) (encPair encB encA) encB)
    (hstate : ∃ k, ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl step (init x))).length ≤ k * ((encIn x).length + 1))
    (hsize : ∃ k, ∀ x i (hi : i < (list x).length),
      τs (((list x).take i).foldl step (init x), (list x)[i]) ≤ k * (τ x + (encIn x).length + 1)) :
    TP τ (fun x => (list x).foldl step (init x)) encIn encB := by
  have hclB := hlist.length_le
  obtain ⟨cl, hcl⟩ := _root_.id hclB
  obtain ⟨k, hk⟩ := hstate
  obtain ⟨k', hk'⟩ := hsize
  obtain ⟨dl, hl'⟩ := hlist
  obtain ⟨di, hi'⟩ := hinit
  obtain ⟨ds, hs'⟩ := hstep
  set K := 2 * k + cl + 1 with hK
  have hpair : ∀ x i (hi : i < (list x).length),
      (encPair encB encA (((list x).take i).foldl step (init x), (list x)[i])).length ≤
        K * ((encIn x).length + 1) := by
    intro x i hi
    rw [length_encPair]
    have h1 := hk x i hi.le
    have h2 := hSz.length_elem_le (list x) _ (List.getElem_mem hi)
    have h3 := hcl x
    rw [hK]
    nlinarith
  have h := ComputableInO.foldl hl' hi' hs'
    (R := fun x => ((K + k') * (τ x + (encIn x).length + 1) + 1) ^ ds)
    (Q := fun x => K * ((encIn x).length + 1) + 1)
    (B := fun x => k * ((encIn x).length + 1))
    (fun x i hi => Nat.pow_le_pow_left (by
      have := hpair x i hi
      have := hk' x i hi
      have : K * ((encIn x).length + 1) ≤ K * (τ x + (encIn x).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith) ds)
    (fun x i hi => by have := hpair x i hi; omega)
    (fun x i hi => hk x i hi)
  have hlen : LinB (fun x => (encIn x).length) (fun x => (list x).length + 1) :=
    (hclB.add (LinB.const 1)).mono
      (fun x => by have := hSz.length_le (list x); omega)
  have hR : PolyBounded (fun x => τ x + (encIn x).length)
      (fun x => (K + k') * (τ x + (encIn x).length + 1) + 1) :=
    ((PolyBounded.of_forall_le (K + k') 1 fun x => by simp)).add (PolyBounded.const 1)
  have hB : LinB (fun x => (encIn x).length) (fun x => k * ((encIn x).length + 1)) :=
    LinB.const_mul k linB_succ
  refine TP.of_poly h ?_ ?_
  · exact ((pbT τ encIn dl).add (pbT τ encIn di)).add
      ((linT hlen).mul (((hR.pow ds).add (linT hB)).add (linT hclB)))
  · exact (((linB_succ.add linB_succ).add ((LinB.const_mul K linB_succ).add (LinB.const 1))).add
      hB).add hclB
end
end HypRecov.IMPL.PR

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.PR
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL.FLOW HypRecov.PR
theorem bits_len_le_of_lt {v L : ℕ} (h : v < 2 ^ L) : v.bits.length ≤ L := by
  rw [Nat.size_eq_bits_len]; exact Nat.size_le.2 h
theorem bits_len_succ_le (n : ℕ) : (n + 1).bits.length ≤ n.bits.length + 1 := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  apply Nat.size_le.2
  have := Nat.lt_size_self n
  rw [pow_succ]; omega
def ipStep (s : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (s.1, s.2.1 + 1, s.2.2 && (decide (s.1 < s.2.1 * s.2.1) || decide (s.2.1 < 2) ||
    !decide (s.1 % s.2.1 = 0)))
theorem ipStep_iter (n : ℕ) : ∀ j, ipStep^[j] (n, 0, true) =
    (n, j, decide (∀ d < j, d * d ≤ n → d < 2 ∨ n % d ≠ 0))
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', ipStep_iter n j]
    simp only [ipStep, Prod.mk.injEq, true_and]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2⟩ d hd hdd
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
      · exact h1 d hd hdd
      · rcases h2 with (h | h) | h
        · omega
        · left; exact h
        · right; exact h
    · intro h
      refine ⟨fun d hd => h d (by omega), ?_⟩
      by_cases hjj : n < j * j
      · left; left; exact hjj
      · rcases h j (by omega) (by omega) with h' | h'
        · left; right; exact h'
        · right; exact h'
theorem isPrimeB_eq (n : ℕ) :
    isPrimeB n = (decide (2 ≤ n) && (ipStep^[n + 1] (n, 0, true)).2.2) := by
  unfold isPrimeB
  rw [ipStep_iter]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · intro h d _ hdd
    exact h d (Nat.lt_succ_of_le (Nat.le_sqrt.2 hdd))
  · intro h d hd
    have hdd : d * d ≤ n := Nat.le_sqrt.1 (Nat.lt_succ_iff.1 hd)
    have : d < n + 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · nlinarith
    exact h d this hdd
theorem ipStep_ls : LS ipStep (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool))
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) := by
  have hn : LS (fun s : ℕ × ℕ × Bool => s.1) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) Turing.MultiTapeTM.encNat :=
    LS.fst
  have hd : LS (fun s : ℕ × ℕ × Bool => s.2.1) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) Turing.MultiTapeTM.encNat :=
    LS.fst.comp LS.snd
  have hb : LS (fun s : ℕ × ℕ × Bool => s.2.2) (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) encBool :=
    LS.snd.comp LS.snd
  exact hn.prod ((LS.add' hd (LS.const 1)).prod (LS.and' hb (LS.or' (LS.or'
    (LS.lt' hn (LS.mul' hd hd)) (LS.lt' hd (LS.const 2)))
    (LS.not' (LS.eq' (LS.mod' hn hd) (LS.const 0))))))
theorem ipIter_tp : TP (fun n => n) (fun n : ℕ => ipStep^[n + 1] (n, 0, true)) Turing.MultiTapeTM.encNat
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) := by
  have hc : TP (fun n : ℕ => n) (fun n : ℕ => n + 1) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
    TP.of_LS (LS.add' LS.id (LS.const 1))
  have hi : TP (fun n : ℕ => n) (fun n : ℕ => ((n, 0, true) : ℕ × ℕ × Bool)) Turing.MultiTapeTM.encNat
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) :=
    TP.of_LS (LS.id.prod (LS.const ((0, true) : ℕ × Bool)))
  have hs : TP (fun _ => 0) ipStep (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encBool)) := TP.of_LS ipStep_ls
  refine TP.iterate hc hi hs ((pbT_τ _ _).add (PolyBounded.const 1)) ⟨6, fun n j hj => ?_⟩
    ⟨0, fun _ _ _ => by simp⟩
  rw [ipStep_iter]
  simp only [length_encPair, encNat_apply, encBool_apply, List.length_singleton]
  have h1 := length_bits_le_of_le' hj
  have h2 := bits_len_succ_le n
  omega
theorem isPrimeB_tp : TP (fun n => n) isPrimeB Turing.MultiTapeTM.encNat encBool := by
  have h := LS.compTP (LS.and' (LS.le' (LS.const 2) LS.fst) (LS.snd.comp (LS.snd.comp LS.snd)))
    ((TP.of_LS (τ := fun n : ℕ => n) (LS.id (enc := Turing.MultiTapeTM.encNat))).prod ipIter_tp)
  refine h.congr fun n => ?_
  rw [isPrimeB_eq n]
def nobStep (acc : ℕ) (b : Bool) : ℕ := Nat.bit b acc
theorem natOfBits_eq_foldr : ∀ l : List Bool, natOfBits l = l.foldr (fun b acc => Nat.bit b acc) 0
  | [] => rfl
  | b :: bs => by
    rw [natOfBits, List.foldr_cons, ← natOfBits_eq_foldr bs, Nat.bit_val]
    cases b <;> simp <;> ring
theorem natOfBits_eq_foldl (l : List Bool) : natOfBits l = l.reverse.foldl nobStep 0 := by
  rw [natOfBits_eq_foldr, List.foldl_reverse]; rfl
theorem foldl_nob_lt : ∀ (m : List Bool) (a : ℕ), m.foldl nobStep a < (a + 1) * 2 ^ m.length
  | [], a => by simp
  | b :: m, a => by
    rw [List.foldl_cons, List.length_cons]
    have := foldl_nob_lt m (nobStep a b)
    have hb : nobStep a b ≤ 2 * a + 1 := by
      unfold nobStep; rw [Nat.bit_val]; cases b <;> simp
    calc _ < (nobStep a b + 1) * 2 ^ m.length := this
      _ ≤ (2 * a + 2) * 2 ^ m.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * 2 ^ (m.length + 1) := by ring
theorem natOfBits_lt (l : List Bool) : natOfBits l < 2 ^ l.length := by
  have := foldl_nob_lt l.reverse 0
  rw [natOfBits_eq_foldl]; simpa using this
theorem natOfBits_ls : LS natOfBits Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := Turing.MultiTapeTM.encNat)
    (list := fun l : List Bool => l.reverse) (init := fun _ => 0) (step := nobStep)
    LS.bitsReverse (LS.const 0) (LS.natBit.congr fun p => rfl) ⟨1, fun l i hi => by
      have h1 := foldl_nob_lt (l.reverse.take i) 0
      have h2 := bits_len_le_of_lt (by simpa using h1)
      simp only [encNat_apply, encBits_apply, List.length_take, List.length_reverse] at h2 ⊢
      omega⟩
  exact h.congr fun l => (natOfBits_eq_foldl l).symm
theorem bitsOf_injective (B : ℕ) : Function.Injective (bitsOf (B := B)) := by
  intro ω ω' h
  have h' := List.ofFn_injective h
  funext i
  have := congrFun h' i
  simp only [decide_eq_decide] at this
  apply Fin.ext
  have h1 := (ω i).isLt
  have h2 := (ω' i).isLt
  omega
def encCoin (B : ℕ) : (Fin B → Fin 2) ↪ List Bool := ⟨bitsOf, bitsOf_injective B⟩
theorem bitsOf_ls (B : ℕ) : LS (bitsOf (B := B)) (encCoin B) Turing.MultiTapeTM.encBits := LS.of_eq fun _ => rfl
theorem cand_ls : LS (fun p : ℕ × List Bool => cand p.1 p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encNat :=
  LS.add' LS.fst (LS.mod' (natOfBits_ls.comp LS.snd) (LS.mul' (LS.const 3) LS.fst))
theorem cand_le (P : ℕ) (bs : List Bool) : cand P bs ≤ P + natOfBits bs :=
  Nat.add_le_add_left (Nat.mod_le _ _) _
theorem bits_cand_le (P : ℕ) (bs : List Bool) :
    (cand P bs).bits.length ≤ P.bits.length + bs.length + 1 :=
  (length_bits_le_of_le' (cand_le P bs)).trans ((length_bits_add_le' _ _).trans
    (by have := bits_len_le_of_lt (natOfBits_lt bs); omega))
theorem cand_lt (P : ℕ) (bs : List Bool) (hP : 0 < P) : cand P bs < 4 * P := by
  unfold cand; have := Nat.mod_lt (natOfBits bs) (show 0 < 3 * P by omega); omega
def npStep (s : ℕ × ℕ × Option ℕ) : ℕ × ℕ × Option ℕ :=
  (s.1, s.2.1 + 1,
    if s.2.2.isSome then s.2.2 else if isPrimeB (s.1 + s.2.1) then some (s.1 + s.2.1) else none)
theorem npStep_iter (P : ℕ) : ∀ j, npStep^[j] (P, 0, none) =
    (P, j, ((List.range j).map (P + ·)).find? isPrimeB)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', npStep_iter P j]
    simp only [npStep, List.range_succ, List.map_append, List.find?_append, Prod.mk.injEq,
      true_and, List.map_cons, List.map_nil]
    rcases h : ((List.range j).map (P + ·)).find? isPrimeB with _ | a
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.none_or]
      cases hp : isPrimeB (P + j) <;> simp [List.find?_cons, hp]
    · simp
theorem nextPrime_eq (P : ℕ) : nextPrime P = (npStep^[P + 1] (P, 0, none)).2.2.getD 2 := by
  rw [npStep_iter]; rfl
abbrev encNP : ℕ × ℕ × Option ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encOption Turing.MultiTapeTM.encNat))
theorem npStep_tp : TP (fun s : ℕ × ℕ × Option ℕ => s.1 + s.2.1) npStep encNP encNP := by
  have hP : LS (fun s : ℕ × ℕ × Option ℕ => s.1) encNP Turing.MultiTapeTM.encNat := LS.fst
  have hi : LS (fun s : ℕ × ℕ × Option ℕ => s.2.1) encNP Turing.MultiTapeTM.encNat := LS.fst.comp LS.snd
  have ho : LS (fun s : ℕ × ℕ × Option ℕ => s.2.2) encNP (encOption Turing.MultiTapeTM.encNat) := LS.snd.comp LS.snd
  have hsum : LS (fun s : ℕ × ℕ × Option ℕ => s.1 + s.2.1) encNP Turing.MultiTapeTM.encNat := LS.add' hP hi
  have hpr : TP (fun s : ℕ × ℕ × Option ℕ => s.1 + s.2.1)
      (fun s : ℕ × ℕ × Option ℕ => isPrimeB (s.1 + s.2.1)) encNP encBool :=
    TP.comp isPrimeB_tp (TP.of_LS hsum) (pbT_τ _ _)
  exact (TP.of_LS hP).prod ((TP.of_LS (LS.add' hi (LS.const 1))).prod
    (TP.ite (TP.of_LS (LS.optionIsSome.comp ho)) (TP.of_LS ho)
      (TP.ite hpr (TP.of_LS (LS.someP.comp hsum)) (TP.of_LS (LS.const none)))))
theorem npIter_tp : TP (fun P => P) (fun P : ℕ => npStep^[P + 1] (P, 0, none)) Turing.MultiTapeTM.encNat encNP := by
  have hc : TP (fun P : ℕ => P) (fun P : ℕ => P + 1) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
    TP.of_LS (LS.add' LS.id (LS.const 1))
  have hi : TP (fun P : ℕ => P) (fun P : ℕ => ((P, 0, none) : ℕ × ℕ × Option ℕ)) Turing.MultiTapeTM.encNat encNP :=
    TP.of_LS (LS.id.prod (LS.const ((0, none) : ℕ × Option ℕ)))
  refine TP.iterate hc hi npStep_tp ((pbT_τ _ _).add (PolyBounded.const 1))
    ⟨10, fun P j hj => ?_⟩ ⟨2, fun P j hj => ?_⟩
  · rw [npStep_iter]
    have h1 : j.bits.length ≤ P.bits.length + 1 :=
      (length_bits_le_of_le' hj).trans (bits_len_succ_le P)
    have h2 : (encOption Turing.MultiTapeTM.encNat (((List.range j).map (P + ·)).find? isPrimeB)).length ≤
        2 * P.bits.length + 3 := by
      rcases h : ((List.range j).map (P + ·)).find? isPrimeB with _ | a
      · simp [encOption_none]
      · have hm := List.mem_of_find?_eq_some h
        simp only [List.mem_map, List.mem_range] at hm
        obtain ⟨i, hi, rfl⟩ := hm
        simp only [encOption_some, List.length_cons, encNat_apply]
        have := length_bits_add_le' P i
        have := length_bits_le_of_le' (show i ≤ P by omega)
        omega
    simp only [length_encPair, encNat_apply] at h2 ⊢
    omega
  · rw [npStep_iter]
    simp only [encNat_apply]
    omega
theorem nextPrime_tp : TP (fun P => P) nextPrime Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  (LS.compTP ((LS.optionGetD 2).comp (LS.snd.comp LS.snd)) npIter_tp).congr
    fun P => (nextPrime_eq P).symm
def ppStep (s : ℕ × Option ℕ) (bs : List Bool) : ℕ × Option ℕ :=
  (s.1, if s.2.isSome then s.2 else if isPrimeB (cand s.1 bs) then some (cand s.1 bs) else none)
theorem foldl_ppStep (P : ℕ) : ∀ (bss : List (List Bool)) (o : Option ℕ),
    bss.foldl ppStep (P, o) = (P, o.or ((bss.map (cand P)).find? isPrimeB))
  | [], o => by simp
  | bs :: bss, o => by
    rw [List.foldl_cons]
    simp only [ppStep]
    rw [foldl_ppStep P bss]
    rcases o with _ | a
    · cases hp : isPrimeB (cand P bs) <;> simp [hp, List.find?_cons]
    · simp
def pickPrimeL (P : ℕ) (bss : List (List Bool)) : ℕ :=
  ((bss.map (cand P)).find? isPrimeB).getD (nextPrime P)
theorem pickPrime_eq (P B t : ℕ) (ω : Fin t → Fin B → Fin 2) :
    pickPrime P B t ω = pickPrimeL P (List.ofFn fun i => bitsOf (ω i)) := by
  unfold pickPrime pickPrimeL; rw [List.map_ofFn]; rfl
def τPick (x : ℕ × List (List Bool)) : ℕ := x.1 + (x.2.map (cand x.1)).sum
theorem τPick_le (P : ℕ) (bss : List (List Bool)) (hP : 0 < P) :
    τPick (P, bss) ≤ P + bss.length * (4 * P) := by
  unfold τPick
  dsimp only
  have := List.sum_le_card_nsmul (bss.map (cand P)) (4 * P) (fun c hc => by
    obtain ⟨bs, -, rfl⟩ := List.mem_map.1 hc
    exact (cand_lt P bs hP).le)
  simp only [List.length_map, smul_eq_mul] at this
  omega
abbrev encPS : ℕ × Option ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encOption Turing.MultiTapeTM.encNat)
theorem ppStep_tp : TP (fun q : (ℕ × Option ℕ) × List Bool => cand q.1.1 q.2)
    (fun q : (ℕ × Option ℕ) × List Bool => ppStep q.1 q.2) (encPair encPS Turing.MultiTapeTM.encBits) encPS := by
  have hP : LS (fun q : (ℕ × Option ℕ) × List Bool => q.1.1) (encPair encPS Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encNat :=
    LS.fst.comp LS.fst
  have ho : LS (fun q : (ℕ × Option ℕ) × List Bool => q.1.2) (encPair encPS Turing.MultiTapeTM.encBits)
      (encOption Turing.MultiTapeTM.encNat) := LS.snd.comp LS.fst
  have hcand : LS (fun q : (ℕ × Option ℕ) × List Bool => cand q.1.1 q.2) (encPair encPS Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encNat := cand_ls.comp (hP.prod LS.snd)
  have hpr : TP (fun q : (ℕ × Option ℕ) × List Bool => cand q.1.1 q.2)
      (fun q : (ℕ × Option ℕ) × List Bool => isPrimeB (cand q.1.1 q.2)) (encPair encPS Turing.MultiTapeTM.encBits)
      encBool := TP.comp isPrimeB_tp (TP.of_LS hcand) (pbT_τ _ _)
  exact (TP.of_LS hP).prod (TP.ite (TP.of_LS (LS.optionIsSome.comp ho)) (TP.of_LS ho)
    (TP.ite hpr (TP.of_LS (LS.someP.comp hcand)) (TP.of_LS (LS.const none))))
abbrev encPI : ℕ × List (List Bool) ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encBits)
theorem ppFold_tp : TP τPick (fun x : ℕ × List (List Bool) => x.2.foldl ppStep (x.1, none))
    encPI encPS := by
  have hl : TP τPick (fun x : ℕ × List (List Bool) => x.2) encPI (encList Turing.MultiTapeTM.encBits) :=
    TP.of_LS LS.snd
  have hi : TP τPick (fun x : ℕ × List (List Bool) => ((x.1, none) : ℕ × Option ℕ)) encPI encPS :=
    TP.of_LS (LS.fst.prod (LS.const (none : Option ℕ)))
  refine TP.foldl (encA := Turing.MultiTapeTM.encBits) (encL := encList Turing.MultiTapeTM.encBits) hl hi ppStep_tp ⟨4, fun x i hi => ?_⟩
    ⟨1, fun x i hi => ?_⟩
  · rw [foldl_ppStep, Option.none_or]
    have h2 : (encOption Turing.MultiTapeTM.encNat (((x.2.take i).map (cand x.1)).find? isPrimeB)).length ≤
        x.1.bits.length + (encList Turing.MultiTapeTM.encBits x.2).length + 2 := by
      rcases h : ((x.2.take i).map (cand x.1)).find? isPrimeB with _ | a
      · simp [encOption_none]
      · have hm := List.mem_of_find?_eq_some h
        obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hm
        simp only [encOption_some, List.length_cons, encNat_apply]
        have := bits_cand_le x.1 bs
        have := length_le_encList_of_mem Turing.MultiTapeTM.encBits (List.mem_of_mem_take hbs)
        simp only [encBits_apply] at this
        omega
    simp only [length_encPair, encNat_apply] at h2 ⊢
    omega
  · rw [foldl_ppStep]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := cand x.1) (List.getElem_mem hi))
    unfold τPick
    dsimp only
    omega
theorem getDN_ls : LS (fun q : Option ℕ × ℕ => q.1.getD q.2) (encPair (encOption Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    Turing.MultiTapeTM.encNat :=
  (LS.ite (LS.optionIsSome.comp LS.fst) ((LS.optionGetD 0).comp LS.fst) LS.snd).congr
    fun q => by rcases q with ⟨_ | a, b⟩ <;> rfl
theorem pickPrimeL_tp : TP τPick (fun x : ℕ × List (List Bool) => pickPrimeL x.1 x.2) encPI
    Turing.MultiTapeTM.encNat := by
  have hnp : TP τPick (fun x : ℕ × List (List Bool) => nextPrime x.1) encPI Turing.MultiTapeTM.encNat :=
    TP.comp nextPrime_tp (TP.of_LS LS.fst)
      (PolyBounded.of_forall_le 1 1 fun x => by unfold τPick; simp only [pow_one]; omega)
  refine (LS.compTP getDN_ls ((TP.snd' ppFold_tp).prod hnp)).congr fun x => ?_
  simp only [foldl_ppStep, Option.none_or]
  rfl
def encCoins (t B : ℕ) : (Fin t → Fin B → Fin 2) ↪ List Bool :=
  ⟨fun ω => encList Turing.MultiTapeTM.encBits (List.ofFn fun i => bitsOf (ω i)), fun ω ω' h => by
    have h1 := List.ofFn_injective ((encList Turing.MultiTapeTM.encBits).injective h)
    funext i
    exact bitsOf_injective B (congrFun h1 i)⟩
theorem pickPrime_tp (B t : ℕ) :
    TP (fun x : ℕ × (Fin t → Fin B → Fin 2) => τPick (x.1, List.ofFn fun i => bitsOf (x.2 i)))
      (fun x : ℕ × (Fin t → Fin B → Fin 2) => pickPrime x.1 B t x.2)
      (encPair Turing.MultiTapeTM.encNat (encCoins t B)) Turing.MultiTapeTM.encNat :=
  (pickPrimeL_tp.of_encIn_eq (fun x : ℕ × (Fin t → Fin B → Fin 2) =>
    (x.1, List.ofFn fun i => bitsOf (x.2 i))) (fun _ => rfl)).congr
    fun x => (pickPrime_eq x.1 B t x.2).symm
theorem bitLen_ls : LS (fun m : ℕ => m.bits.length) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := Turing.MultiTapeTM.encNat)
    (list := Nat.bits) (init := fun _ => 0) (step := fun c _ => c + 1) LS.bits (LS.const 0)
    (LS.add' LS.fst (LS.const 1)) ⟨1, fun m i hi => by
      have : ((m.bits.take i).foldl (fun c (_ : Bool) => c + 1) 0) = (m.bits.take i).length := by
        simp [List.foldl_const]
      rw [this]
      have := length_bits_le_self (m.bits.take i).length
      have := List.length_take_le i m.bits
      simp only [encNat_apply] at *
      omega⟩
  exact h.congr fun m => by simp [List.foldl_const]
theorem log_add_one_eq {m : ℕ} (hm : m ≠ 0) : Nat.log 2 m + 1 = m.bits.length := by
  rw [Nat.size_eq_bits_len]
  have hs : 0 < m.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hm)
  have h1 : m < 2 ^ m.size := Nat.lt_size_self m
  have h2 : 2 ^ (m.size - 1) ≤ m := by
    by_contra h
    have := Nat.size_le.2 (Nat.lt_of_not_le h)
    omega
  have := Nat.log_eq_of_pow_le_of_lt_pow h2 (by rw [Nat.sub_add_cancel hs]; exact h1)
  omega
theorem logc_ls (c : ℕ) : LS (fun P : ℕ => Nat.log 2 (c * P) + 1) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  (LS.ite (LS.eq' (LS.mul' (LS.const c) LS.id) (LS.const 0)) (LS.const 1)
    (bitLen_ls.comp (LS.mul' (LS.const c) LS.id))).congr fun P => by
    by_cases h : c * P = 0
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (log_add_one_eq h).symm
theorem lenP_ls : LS lenP Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := logc_ls 4
theorem primeBits_ls : LS primeBits Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := logc_ls 3
theorem primeTrials_ls : LS (fun p : ℕ × ℕ => primeTrials p.1 p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  LS.mul' (LS.mul' (LS.const 6) (lenP_ls.comp LS.fst)) LS.snd
end HypRecov.IMPL.PR

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed ComputableInO)
open HypRecov.TOP
def subTF (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) × (List Copy × List Bool)) :
    List Copy × List Bool :=
  (List.zipWith (subCopy Co a.1 a.2.1 a.2.2.1) (a.2.2.2.2.1.1.take (nCopies a.2.2.2.1))
    a.2.2.2.2.2.1, a.2.2.2.2.1.2)
def decTF (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool)) : List Bool :=
  maj ((a.2.2.2.2.1.take (nCopies a.2.2.2.1)).map fun x =>
    Co.dec a.1 a.2.1 a.2.2.1 x.1 (x.2.map ofBits))
def updModsF (Co : CoreSk) (pre : List Bool) : List ℕ :=
  ((parseSt (LS.field 4 pre)).1.take (nCopies (LS.natField 3 pre))).flatMap fun x =>
    (Co.md (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre) x.1).take x.2.length
def updHRawF (Co : CoreSk) (p : List Bool × List ℕ) : List Bool :=
  encSt (updCopies Co (LS.natField 0 p.1) (LS.natField 1 p.1) (LS.natField 2 p.1)
      (setElemsF p.1.length (dropFrame^[5] p.1))
      ((parseSt (LS.field 4 p.1)).1.take (nCopies (LS.natField 3 p.1))) p.2,
    (parseSt (LS.field 4 p.1)).2)
theorem subTF_eq (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) × (List Copy × List Bool))
    (h : a.2.2.2.2.1.1.length ≤ nCopies a.2.2.2.1) : subTF Co a = subT Co a := by
  simp only [subTF, subT, List.take_of_length_le h]
theorem decTF_eq (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool))
    (h : a.2.2.2.2.1.length ≤ nCopies a.2.2.2.1) : decTF Co a = decT Co a := by
  simp only [decTF, decT, List.take_of_length_le h]
theorem updModsF_eq (Co : CoreSk) (pre : List Bool)
    (h : (parseSt (LS.field 4 pre)).1.length ≤ nCopies (LS.natField 3 pre)) :
    updModsF Co pre = updMods Co pre := by
  simp only [updModsF, updMods, List.take_of_length_le h]
theorem updHRawF_eq (Co : CoreSk) (p : List Bool × List ℕ)
    (h : (parseSt (LS.field 4 p.1)).1.length ≤ nCopies (LS.natField 3 p.1)) :
    updHRawF Co p = updHRaw Co p := by
  simp only [updHRawF, updHRaw, List.take_of_length_le h]
theorem length_skT (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) :
    (skT Co C c n r k m bits y).1.length = nCopies m := by
  simp [skT, mkCopies]
theorem subTF_skT (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y y' : Finset (Fin n) → ℤ) :
    subTF Co (n, r, k, m, skT Co C c n r k m bits y, skT Co C c n r k m bits y') =
      subT Co (n, r, k, m, skT Co C c n r k m bits y, skT Co C c n r k m bits y') :=
  subTF_eq Co _ (length_skT Co C c n r k m bits y).le
theorem decTF_skT (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) :
    decTF Co (n, r, k, m, skT Co C c n r k m bits y) = decT Co (n, r, k, m, skT Co C c n r k m bits y) :=
  decTF_eq Co _ (length_skT Co C c n r k m bits y).le
theorem parse_len_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    (parseSt (LS.field 4 (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ))).1.length ≤
      nCopies (LS.natField 3 (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ)) := by
  rw [parse_updPrefix, length_skT, (LS.updPrefix_fields r k m (skB Co C c n r k m bits y) B Δ).2.2.2.1]
theorem updModsF_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    updModsF Co (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ) =
      updMods Co (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ) :=
  updModsF_eq Co _ (parse_len_updPrefix Co C c n r k m bits y B Δ)
theorem updHRawF_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) (rs : List ℕ) :
    updHRawF Co (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ, rs) =
      updHRaw Co (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ, rs) :=
  updHRawF_eq Co _ (parse_len_updPrefix Co C c n r k m bits y B Δ)
def CertSubF (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (subTF Co) encSubT encSt
    (fun a => (phiT C c a + (encSubT a).length + 1) ^ d)
    (fun a => phiT C c a + (encSubT a).length + 1)
def CertDecF (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (decTF Co) encDecT Turing.MultiTapeTM.encBits
    (fun a => (phiT C c a + (encDecT a).length + 1) ^ d)
    (fun a => phiT C c a + (encDecT a).length + 1)
def CertModsF (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (updModsF Co) Turing.MultiTapeTM.encBits
    (encList Turing.MultiTapeTM.encNat)
    (fun x => (phiRaw C c x + x.length + 1) ^ d) (fun x => phiRaw C c x + x.length + 1)
def CertHF (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (updHRawF Co)
    (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat))
    Turing.MultiTapeTM.encBits
    (fun p => (phiRaw C c p.1 +
      (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) p).length + 1) ^ d)
    (fun p => phiRaw C c p.1 +
      (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) p).length + 1)
def CertsF (Co : CoreSk) (C c : ℕ) : Prop :=
  CertInit Co C c ∧ CertSubF Co C c ∧ CertDecF Co C c ∧ CertModsF Co C c ∧ CertHF Co C c
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
abbrev encGS : (ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat encArcs)
abbrev encEdge : List ℕ × ℕ ↪ List Bool := encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat
def gadStep (s : (ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) (ew : List ℕ × ℕ) :
    (ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ) :=
  (s.1, s.2.1 + 1, s.2.2 ++ gad s.1.1 s.1.2 s.2.1 ew.1 ew.2)
theorem foldl_gadStep (n K : ℕ) : ∀ (H : List (List ℕ × ℕ)) (i : ℕ) (acc : List (ℕ × ℕ × ℕ)),
    H.foldl gadStep ((n, K), i, acc) = ((n, K), i + H.length, acc ++ gadArcs n K i H)
  | [], i, acc => by simp [gadArcs]
  | (e, w) :: H, i, acc => by
    rw [List.foldl_cons]
    simp only [gadStep]
    rw [foldl_gadStep n K H (i + 1)]
    simp only [gadArcs, List.length_cons, List.append_assoc]
    have : i + 1 + H.length = i + (H.length + 1) := by omega
    rw [this]
def gadΦ (p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ)) : ℕ :=
  (p.2.1.length + 1) * ((p.1.1.1 + 2 * p.1.2.1 + 1 + p.1.1.2).bits.length + 1)
theorem gadStep_cs : CS gadΦ (fun p => gadStep p.1 p.2) (encPair encGS encEdge) encGS := by
  have hin : LS (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) => p.1.1.1 + 2 * p.1.2.1)
      (encPair encGS encEdge) Turing.MultiTapeTM.encNat :=
    LS.add' (LS.fst.comp (LS.fst.comp LS.fst))
      (LS.mul' (LS.const 2) (LS.fst.comp (LS.snd.comp LS.fst)))
  have hK : LS (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) => p.1.1.2)
      (encPair encGS encEdge) Turing.MultiTapeTM.encNat := LS.snd.comp (LS.fst.comp LS.fst)
  have he : LS (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) => p.2.1)
      (encPair encGS encEdge) (encList Turing.MultiTapeTM.encNat) := LS.fst.comp LS.snd
  have hL : ∀ p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ),
      (p.1.1.1 + 2 * p.1.2.1).bits.length ≤ (p.1.1.1 + 2 * p.1.2.1 + 1 + p.1.1.2).bits.length ∧
      (p.1.1.1 + 2 * p.1.2.1 + 1).bits.length ≤ (p.1.1.1 + 2 * p.1.2.1 + 1 + p.1.1.2).bits.length ∧
      p.1.1.2.bits.length ≤ (p.1.1.1 + 2 * p.1.2.1 + 1 + p.1.1.2).bits.length :=
    fun p => ⟨length_bits_le_of_le' (by omega), length_bits_le_of_le' (by omega),
      length_bits_le_of_le' (by omega)⟩
  have hm1 : CS gadΦ (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) =>
      p.2.1.map fun x => (fun q : (ℕ × ℕ) × ℕ => (q.2, q.1.1, q.1.2)) ((p.1.1.1 + 2 * p.1.2.1, p.1.1.2), x))
      (encPair encGS encEdge) encArcs := by
    refine CS.mapWith (Φg := fun _ => 0) (CS.of_LS (LS.snd.prod (LS.fst.comp LS.fst |>.prod
      (LS.snd.comp LS.fst)))) (CS.of_LS (hin.prod hK)) (CS.of_LS he) ⟨0, fun _ _ _ => by simp⟩
      ⟨6, fun p => ?_⟩
    have h := len_map1 (p.1.1.1 + 2 * p.1.2.1) p.1.1.2 _ (hL p).1 (hL p).2.2 p.2.1
    simp only [gadΦ, length_encPair] at h ⊢
    nlinarith
  have hm2 : CS gadΦ (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) =>
      p.2.1.map fun x => (fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) ((p.1.1.1 + 2 * p.1.2.1 + 1, p.1.1.2), x))
      (encPair encGS encEdge) encArcs := by
    refine CS.mapWith (Φg := fun _ => 0) (CS.of_LS ((LS.fst.comp LS.fst).prod (LS.snd.prod
      (LS.snd.comp LS.fst)))) (CS.of_LS ((LS.add' hin (LS.const 1)).prod hK)) (CS.of_LS he)
      ⟨0, fun _ _ _ => by simp⟩ ⟨6, fun p => ?_⟩
    have h := len_map2 (p.1.1.1 + 2 * p.1.2.1 + 1) p.1.1.2 _ (hL p).2.1 (hL p).2.2 p.2.1
    simp only [gadΦ, length_encPair] at h ⊢
    nlinarith
  have harc0 : LS (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) =>
      (p.1.1.1 + 2 * p.1.2.1, p.1.1.1 + 2 * p.1.2.1 + 1, p.2.2)) (encPair encGS encEdge) encArc :=
    hin.prod ((LS.add' hin (LS.const 1)).prod (LS.snd.comp LS.snd))
  have hgad : CS gadΦ (fun p : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × ℕ) =>
      gad p.1.1.1 p.1.1.2 p.1.2.1 p.2.1 p.2.2) (encPair encGS encEdge) encArcs :=
    (LS.compCS LS.cons ((CS.of_LS harc0).prod (LS.compCS LS.listAppend (hm1.prod hm2)))).congr
      fun p => by simp [gad]
  have hacc := LS.compCS LS.listAppend ((CS.of_LS (LS.snd.comp (LS.snd.comp LS.fst))).prod hgad)
  exact ((CS.of_LS (LS.fst.comp LS.fst)).prod
    ((CS.of_LS (LS.add' (LS.fst.comp (LS.snd.comp LS.fst)) (LS.const 1))).prod hacc)).congr
    fun p => rfl
theorem sum_take_le {α : Type} (f : α → ℕ) (l : List α) (m : ℕ) : ((l.take m).map f).sum ≤ (l.map f).sum :=
  ((List.take_sublist m l).map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem arcsI_cs : CS ΦF arcsI encFI encArcs := by
  have hinit : CS ΦF (fun x : FI => ((x.1, x.2.2.2.2), 0, ([] : List (ℕ × ℕ × ℕ)))) encFI encGS :=
    CS.of_LS ((LS.fst.prod (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))).prod (LS.const _))
  have h := CS.foldl (list := fun x : FI => x.2.1) (CS.of_LS (LS.fst.comp LS.snd)) hinit gadStep_cs
    ⟨2 * (12 + 15) + 8, fun x m hm => ?_⟩ ⟨2, fun x m hm => ?_⟩
  · refine (LS.compCS (LS.snd.comp LS.snd) h).congr fun x => ?_
    simp [foldl_gadStep, arcsI]
  ·
    rw [foldl_gadStep]
    simp only [length_encPair, zero_add, List.nil_append]
    have hm' : (x.2.1.take m).length ≤ x.2.1.length := List.length_take_le' _ _
    have h1 := len_gadArcs x.1 x.2.2.2.2 (LI x) (bits_le_LI (by unfold BI; omega)) (x.2.1.take m) 0
      (bits_le_LI (by unfold BI NI; omega))
    have h2 : (encH (x.2.1.take m)).length ≤ (encH x.2.1).length := length_encList_take_le _ _ _
    have h3 := sum_take_le (fun p : List ℕ × ℕ => p.1.length) x.2.1 m
    have h4 : (x.2.1.take m).length.bits.length ≤ LI x := bits_le_LI (by unfold BI NI; omega)
    have h5 : (encFI x).length = 2 * (Turing.MultiTapeTM.encNat x.1).length + 1 + (2 * (encH x.2.1).length + 1 +
        (2 * (Turing.MultiTapeTM.encNat x.2.2.1).length + 1 + (2 * (Turing.MultiTapeTM.encNat x.2.2.2.1).length + 1 +
          (Turing.MultiTapeTM.encNat x.2.2.2.2).length))) := by simp [length_encPair]
    simp only [encNat_apply] at h5 ⊢
    have h6 : ΦF x = (NI x + AI x + x.2.2.2.2 + 1) * (LI x + 1) := rfl
    have h7 : (x.2.1.take m).length + ((x.2.1.take m).map fun p => p.1.length).sum ≤ AI x := by
      unfold AI; omega
    nlinarith
  ·
    rw [foldl_gadStep]
    simp only [gadΦ, zero_add]
    have he : (x.2.1[m]).1.length ≤ AI x := by
      unfold AI
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : List ℕ × ℕ => p.1.length)
        (List.getElem_mem hm))
      omega
    have hb : (x.1 + 2 * (x.2.1.take m).length + 1 + x.2.2.2.2).bits.length ≤ LI x :=
      bits_le_LI (by have := List.length_take_le' m x.2.1; unfold BI NI; omega)
    have h6 : ΦF x = (NI x + AI x + x.2.2.2.2 + 1) * (LI x + 1) := rfl
    nlinarith
theorem NI_ls : LS NI encFI Turing.MultiTapeTM.encNat :=
  LS.add' LS.fst (LS.mul' (LS.const 2) (LS.length.comp (LS.fst.comp LS.snd)))
theorem rangeI_cs : CS ΦF (fun x => List.range (NI x)) encFI encNL :=
  CS.range (CS.of_LS NI_ls) ⟨1, fun x => by
    have h1 : (NI x).bits.length ≤ LI x := bits_le_LI (by unfold BI; omega)
    have h6 : ΦF x = (NI x + AI x + x.2.2.2.2 + 1) * (LI x + 1) := rfl
    nlinarith⟩
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
theorem CS.pull {α γ β : Type} {Φ : α → ℕ} {encA : α ↪ List Bool} {encG : γ ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : CS Φ f encA encB) {π : γ → α} (hπ : LS π encG encA)
    {Ψ : γ → ℕ} (hΨ : ∀ g, Φ (π g) ≤ Ψ g) : CS Ψ (fun g => f (π g)) encG encB :=
  CS.comp hf (CS.of_LS hπ) ⟨1, fun g => by have := hΨ g; dsimp only; omega⟩
theorem foldl_ctx {C σ α : Type} (c : C) (g : C → σ → α → σ) : ∀ (l : List α) (s : σ),
    l.foldl (fun (p : C × σ) a => (p.1, g p.1 p.2 a)) (c, s) = (c, l.foldl (g c) s)
  | [], _ => rfl
  | a :: l, s => by rw [List.foldl_cons, List.foldl_cons, foldl_ctx c g l]
theorem foldl_cons_rev {α : Type} : ∀ (l acc : List α),
    l.foldl (fun acc a => a :: acc) acc = l.reverse ++ acc
  | [], _ => rfl
  | a :: l, acc => by rw [List.foldl_cons, foldl_cons_rev l]; simp
theorem length_encList_reverse' {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  rw [length_encList', length_encList', List.map_reverse, List.sum_reverse]
theorem LS.reverse' {α : Type} {enc : α ↪ List Bool} :
    LS (fun l : List α => l.reverse) (encList enc) (encList enc) := by
  have h := LS.foldl (encA := enc) (encL := encList enc) (encB := encList enc)
    (encIn := encList enc) (list := fun l : List α => l) (init := fun _ => ([] : List α))
    (step := fun acc a => a :: acc) LS.id (LS.const []) (LS.cons.comp (LS.snd.prod LS.fst))
    ⟨1, fun l i _ => by
      rw [foldl_cons_rev, List.append_nil, length_encList_reverse']
      have := length_encList_take_le enc l i
      omega⟩
  exact h.congr fun l => by rw [foldl_cons_rev, List.append_nil]
abbrev RI := FI × List ((ℕ × ℕ) × ℤ) × ℕ
abbrev encRI : RI ↪ List Bool := encPair encFI (encPair encFl Turing.MultiTapeTM.encNat)
def reachI (p : RI) : List ℕ := reachF (arcsI p.1) p.2.1 (List.range (NI p.1)) p.1.2.2.1 p.2.2
abbrev AFT := List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)
abbrev RCT := AFT × List ℕ
abbrev encRC : (List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℤ)) × List ℕ ↪ List Bool := encPair encAF encNL
theorem reachStep_iterate (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (N s j : ℕ) :
    (reachStep arcs fl (List.range N))^[j] [s] = reach (resV arcs fl) N s j := by
  rw [reach_iterate]
  congr 1
  funext R
  simp only [reachStep, posRes_eq]
theorem ΦF_eq (x : FI) : ΦF x = (NI x + AI x + x.2.2.2.2 + 1) * (LI x + 1) := rfl
theorem encFI_len (x : FI) : (encFI x).length = 2 * x.1.bits.length + 1 +
    (2 * (encH x.2.1).length + 1 + (2 * x.2.2.1.bits.length + 1 +
      (2 * x.2.2.2.1.bits.length + 1 + x.2.2.2.2.bits.length))) := by
  simp [length_encPair]
theorem len_arcsI' (x : FI) : (encArcs (arcsI x)).length ≤ 15 * (ΦF x + (encFI x).length + 1) := by
  have h1 := len_arcsI x
  have h2 := encFI_len x
  have h3 := ΦF_eq x
  have h4 : AI x * (12 * LI x + 15) ≤ 15 * ΦF x := by rw [h3]; nlinarith
  omega
theorem len_range' (x : FI) :
    (encNL (List.range (NI x))).length ≤ 2 * (ΦF x + (encFI x).length + 1) := by
  have h1 := length_encList_range_le (NI x)
  have h2 : (NI x).bits.length ≤ LI x := bits_le_LI (by unfold BI; omega)
  have h3 := ΦF_eq x
  have : NI x * (2 * (NI x).bits.length + 1) ≤ 2 * ΦF x := by rw [h3]; nlinarith
  show (encList Turing.MultiTapeTM.encNat (List.range (NI x))).length ≤ _
  omega
theorem len_reach' (x : FI) (fl : List ((ℕ × ℕ) × ℤ)) (j : ℕ) :
    (encNL (reach (resV (arcsI x) fl) (NI x) x.2.2.1 j)).length ≤ 3 * (ΦF x + 1) := by
  have h1 := length_encList_reach_le (resV (arcsI x) fl) (NI x) x.2.2.1 j (BI x)
    (by unfold BI; omega) (by unfold BI; omega)
  have h3 := ΦF_eq x
  have : (NI x + 1) * (2 * LI x + 1) ≤ 2 * ΦF x + 1 := by rw [h3]; nlinarith
  show (encList Turing.MultiTapeTM.encNat _).length ≤ _
  unfold LI at this
  omega
def reachInit (p : RI) : RCT × List ℕ := (((arcsI p.1, p.2.1), List.range (NI p.1)), [p.1.2.2.1])
def reachList (p : RI) : List ℕ := (List.range (NI p.1)).filter fun j => decide (j < p.2.2)
def reachStepC (s : RCT × List ℕ) (_ : ℕ) : RCT × List ℕ := (s.1, reachStep s.1.1.1 s.1.1.2 s.1.2 s.2)
theorem reachStepC_ls : LS (fun q : (RCT × List ℕ) × ℕ => reachStepC q.1 q.2)
    (encPair (encPair encRC encNL) Turing.MultiTapeTM.encNat) (encPair encRC encNL) :=
  (LS.fst.comp LS.fst).prod (reachStep_ls.comp ((LS.fst.comp (LS.fst.comp LS.fst)).prod
    ((LS.snd.comp (LS.fst.comp LS.fst)).prod (LS.snd.comp LS.fst))))
theorem foldl_reachStepC_gen (c : RCT) : ∀ (l : List ℕ) (R : List ℕ),
    l.foldl reachStepC (c, R) = (c, (reachStep c.1.1 c.1.2 c.2)^[l.length] R)
  | [], _ => rfl
  | a :: l, R => by
    rw [List.foldl_cons]
    simp only [reachStepC]
    rw [foldl_reachStepC_gen c l, List.length_cons, Function.iterate_succ_apply]
theorem foldl_reachStepC (p : RI) (l : List ℕ) :
    l.foldl reachStepC (reachInit p) = ((((arcsI p.1, p.2.1), List.range (NI p.1))),
      reach (resV (arcsI p.1) p.2.1) (NI p.1) p.1.2.2.1 l.length) := by
  unfold reachInit
  rw [foldl_reachStepC_gen, reachStep_iterate]
theorem reachI_fold (p : RI) : ((reachList p).foldl reachStepC (reachInit p)).2 = reachI p := by
  unfold reachI reachF reachInit reachList
  rw [foldl_reachStepC_gen, foldl_const_iterate]
theorem reachState_le (p : RI) (m : ℕ) :
    (encPair encRC encNL (((reachList p).take m).foldl reachStepC (reachInit p))).length ≤
      200 * (ΦF p.1 + (encRI p).length + 1) := by
  rw [foldl_reachStepC]
  have h1 := len_arcsI' p.1
  have h2 := len_range' p.1
  have h3 := len_reach' p.1 p.2.1 ((reachList p).take m).length
  have h4 : (encRI p).length = 2 * (encFI p.1).length + 1 + (2 * (encFl p.2.1).length + 1 +
      (Turing.MultiTapeTM.encNat p.2.2).length) := by simp only [encRI, length_encPair]
  have h5 : (encPair encRC encNL ((((arcsI p.1, p.2.1), List.range (NI p.1))),
      reach (resV (arcsI p.1) p.2.1) (NI p.1) p.1.2.2.1 ((reachList p).take m).length)).length =
      2 * (2 * (2 * (encArcs (arcsI p.1)).length + 1 + (encFl p.2.1).length) + 1 +
        (encNL (List.range (NI p.1))).length) + 1 +
      (encNL (reach (resV (arcsI p.1) p.2.1) (NI p.1) p.1.2.2.1 ((reachList p).take m).length)).length := by
    simp only [encRC, encAF, length_encPair]
  rw [h5]
  omega
theorem reachI_cs : CS (fun p : RI => ΦF p.1) reachI encRI encNL := by
  have harcs : CS (fun p : RI => ΦF p.1) (fun p => arcsI p.1) encRI encArcs :=
    CS.pull arcsI_cs LS.fst (fun _ => le_refl _)
  have hrg : CS (fun p : RI => ΦF p.1) (fun p => List.range (NI p.1)) encRI encNL :=
    CS.pull rangeI_cs LS.fst (fun _ => le_refl _)
  have hlist : CS (fun p : RI => ΦF p.1) reachList encRI encNL :=
    (LS.compCS (LS.filterP (t := fun q : ℕ × ℕ => decide (q.2 < q.1)) (LS.lt' LS.snd LS.fst))
      ((CS.of_LS (LS.snd.comp LS.snd)).prod hrg)).congr fun p => rfl
  have hinit : CS (fun p : RI => ΦF p.1) reachInit encRI (encPair encRC encNL) :=
    ((harcs.prod (CS.of_LS (LS.fst.comp LS.snd))).prod hrg).prod
      (CS.of_LS (LS.cons.comp ((LS.fst.comp (LS.snd.comp (LS.snd.comp LS.fst))).prod (LS.const []))))
  have h := CS.foldl (encA := Turing.MultiTapeTM.encNat) (encL := encNL) (encB := encPair encRC encNL)
    (list := reachList) (init := reachInit) (step := reachStepC) (Φs := fun _ => 0)
    hlist hinit (CS.of_LS reachStepC_ls) ⟨200, fun p m _ => reachState_le p m⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact (LS.compCS LS.snd h).congr reachI_fold
end HypRecov.IMPL.FLOW

end


