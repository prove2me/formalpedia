-- Prove2me | Definitions.hex_20.hex_87.Def_ZF209Chunk03_g2
-- name    : ZF209Chunk03_g2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:38:58.367068+00:00
-- url     : https://prove2.me/theorems/2087c329-a282-520d-9fe6-88fb4c6deed0
-- title:
--   ZF209Chunk03_g2
-- statement:
--   ZF209Chunk03_g2 is the next chunk in the ZF209 development, following the published chunk 02_g2. It continues the first-order logic development (Hauptsatz, forcing and related units) importing only the published 02_g2 predecessor.

module

public import Definitions.hex_63.hex_d8.Def_ZF209Chunk02_g2
public import Mathlib.Logic.IsEmpty.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.List

set_option autoImplicit false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.LK.Hauptsatz (from Vendor/Foundation/FirstOrder/LK/Hauptsatz.lean) -/


/-!
# Hauptsatz of classical first-order logic

Main reference: Jeremy Avigad, Algebraic proofs of cut elimination [Avi01]
 -/

section
set_option autoImplicit true

namespace FFL.FirstOrder.LK.Derivation

universe u

variable {L : Language}

inductive Positive (Ξ : LK.Sequent L) : LK.Sequent L → Type _
| refl : Positive Ξ Ξ
| weakening : Positive Ξ Γ → Positive Ξ (Γ + (Multiset.atom (φ)))
| contraction : Positive Ξ (Γ + (Multiset.atom (φ) + Multiset.atom (φ))) → Positive Ξ (Γ + (Multiset.atom (φ)))
| or : Positive Ξ (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))) → Positive Ξ (Γ + (Multiset.atom (φ ⋎ ψ)))
| exs : Positive Ξ (Γ + (Multiset.atom ((φ ⇜ ![t])))) → Positive Ξ (Γ + (Multiset.atom (∃¹ φ)))

infix:45 " ⟶⁺ " => Positive

namespace Positive

variable {Ξ Γ Δ : LK.Sequent L}

def traversal [L.DecidableEq] {Γ} : Ξ ⟶⁺ Γ → Ξ.Traversal → Γ.Traversal
  | refl, tΞ => tΞ
  | weakening (φ := φ) d, tΞ => (d.traversal tΞ).succ φ
  | contraction (φ := φ) d, tΞ => ((d.traversal tΞ).cast (by abel)).remove (a := φ)
  | or (φ := φ) (ψ := ψ) d, tΞ =>
      (((d.traversal tΞ).cast (by abel)).remove (a := ψ)).remove (a := φ) |>.succ (φ ⋎ ψ)
  | exs (φ := φ) d, tΞ => (d.traversal tΞ).remove.succ (∃¹ φ)

instance : Structural (Positive Ξ) where
  weakening d := d.weakening
  contraction d := d.contraction

def ofSubset [L.DecidableEq] (tΞ : Ξ.Traversal) (tΓ : Γ.Traversal)
    (ss : Ξ ⊆ Γ) : Ξ ⟶⁺ Γ :=
  Structural.ofSubset (F := Proposition L) (𝔇 := Positive Ξ)
    (Γ := Ξ) (Δ := Γ) tΞ tΓ .refl ss

def trans {Ξ Γ Δ : LK.Sequent L} : Ξ ⟶⁺ Γ → Γ ⟶⁺ Δ → Ξ ⟶⁺ Δ
  | b, or d => or (b.trans d)
  | b, exs d => exs (b.trans d)
  | b, weakening d => weakening (b.trans d)
  | b, contraction d => contraction (b.trans d)
  | b, refl => b

def cast {Ξ Γ Ξ' Γ' : LK.Sequent L} (d : Ξ ⟶⁺ Γ)
    (hΞ : Ξ = Ξ' := by abel) (hΓ : Γ = Γ' := by abel) : Ξ' ⟶⁺ Γ' :=
  hΞ ▸ hΓ ▸ d

def addLeft (Δ : LK.Sequent L) {Γ} : Ξ ⟶⁺ Γ → Δ + Ξ ⟶⁺ Δ + Γ
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      cast (.or (Ξ := Δ + Ξ) (Γ := Δ + Γ) (φ := φ) (ψ := ψ)
        (cast (addLeft Δ d)))
  | exs (Γ := Γ) (φ := φ) (t := t) d =>
      cast (.exs (Ξ := Δ + Ξ) (Γ := Δ + Γ) (φ := φ) (t := t)
        (cast (addLeft Δ d)))
  | weakening (φ := φ) d => cast (.weakening (φ := φ) (addLeft Δ d))
  | contraction (Γ := Γ) (φ := φ) d =>
      cast (.contraction (Γ := Δ + Γ) (φ := φ)
        (cast (addLeft Δ d) (hΞ := rfl) (hΓ := by abel)))
  | .refl => .refl

def cons (φ) (d : Ξ ⟶⁺ Γ) : Ξ + (Multiset.atom (φ)) ⟶⁺ Γ + (Multiset.atom (φ)) :=
  cast (addLeft (Multiset.atom (φ)) d)

def add {Γ Δ Ξ Θ : LK.Sequent L} (d : Γ ⟶⁺ Δ) (b : Ξ ⟶⁺ Θ) :
    Γ + Ξ ⟶⁺ Δ + Θ :=
  (addLeft Γ b).trans (cast (addLeft Θ d))

def graft {Ξ Γ : LK.Sequent L} (b : (LK.Derivation (Ξ))) : Ξ ⟶⁺ Γ → (LK.Derivation (Γ))
  | or d => .or (d.graft b)
  | exs d => .exs (d.graft b)
  | weakening d => .weakening (d.graft b)
  | contraction d => .contraction (d.graft b)
  | refl => b

lemma graft_isCutFree_of_isCutFree {b : (LK.Derivation (Ξ))} {d : Ξ ⟶⁺ Γ} (hb : LK.Derivation.IsCutFree b) :
    LK.Derivation.IsCutFree (d.graft b) := by
  induction d <;> simp [graft, *]

end Positive

namespace Canonical

open Semiformulaᵢ

variable [L.DecidableEq]

structure StrongerThan (q p : LK.Sequent L) where
  val : ∼p ⟶⁺ ∼q

scoped[FFL.FirstOrder.Derivation.Canonical] infix:60 " ≼ " =>
  FFL.FirstOrder.LK.Derivation.Canonical.StrongerThan

open scoped FFL.FirstOrder.Derivation.Canonical

@[instance_reducible] def instMinSequent : Min (LK.Sequent L) := ⟨fun p q ↦ p + q⟩

scoped[FFL.FirstOrder.Derivation.Canonical] attribute [instance]
  FFL.FirstOrder.LK.Derivation.Canonical.instMinSequent

omit [L.DecidableEq] in
lemma inf_def (p q : LK.Sequent L) : p ⊓ q = p + q := rfl

omit [L.DecidableEq] in
@[simp] lemma neg_inf_p_eq (p q : LK.Sequent L) : ∼(p ⊓ q) = ∼p ⊓ ∼q := Multiset.map_add _ _ _

namespace StrongerThan

protected def refl (p : LK.Sequent L) : p ≼ p := ⟨.refl⟩

def trans {r q p : LK.Sequent L} (srq : r ≼ q) (sqp : q ≼ p) : r ≼ p := ⟨sqp.val.trans srq.val⟩

def ofSubset {q p : LK.Sequent L} (tp : (∼p).Traversal) (tq : (∼q).Traversal)
    (h : q ⊇ p) : q ≼ p :=
  ⟨.ofSubset tp tq <| Multiset.map_subset_map h⟩

def K_left {p : LK.Sequent L} (φ ψ : Proposition L) :
    p + (Multiset.atom (φ ⋏ ψ)) ≼ p + (Multiset.atom (φ)) := by
  let d : ∼p + (Multiset.atom (∼φ)) ⟶⁺ ∼p + (Multiset.atom (∼φ ⋎ ∼ψ)) :=
    .or (.cast (.weakening (φ := ∼ψ) (.refl : ∼p + (Multiset.atom (∼φ)) ⟶⁺ ∼p + (Multiset.atom (∼φ)))) rfl);
  exact ⟨d.cast (by simp) (by simp)⟩;

def K_right {p : LK.Sequent L} (φ ψ : Proposition L) :
    p + (Multiset.atom (φ ⋏ ψ)) ≼ p + (Multiset.atom (ψ)) := by
  let d : ∼p + (Multiset.atom (∼ψ)) ⟶⁺ ∼p + (Multiset.atom (∼φ ⋎ ∼ψ)) :=
    .or (.cast (.weakening (φ := ∼φ) (.refl : ∼p + (Multiset.atom (∼ψ)) ⟶⁺ ∼p + (Multiset.atom (∼ψ)))) rfl);
  exact ⟨d.cast (by simp) (by simp)⟩;

def all {p : LK.Sequent L} (φ : Semiproposition L 1) (t) :
    p + (Multiset.atom (∀¹ φ)) ≼ p + (Multiset.atom ((φ ⇜ ![t]))) := by
  let d : ∼p + (Multiset.atom (((∼φ) ⇜ ![t]))) ⟶⁺ ∼p + (Multiset.atom (∃¹ ∼φ)) := .exs .refl;
  exact ⟨d.cast (by simp) (by simp)⟩;

def minLeLeft (p q : LK.Sequent L) (tq : (∼q).Traversal) : p ⊓ q ≼ p :=
  ⟨Positive.cast (Structural.weakenMany tq (.refl : ∼p ⟶⁺ ∼p)) rfl (by simp [inf_def])⟩

def minLeRight (p q : LK.Sequent L) (tp : (∼p).Traversal) : p ⊓ q ≼ q :=
  ⟨Positive.cast (Structural.weakenMany tp (.refl : ∼q ⟶⁺ ∼q)) rfl
    (by simp [inf_def, add_comm])⟩

def leMinRightOfLe {p q : LK.Sequent L} (s : q ≼ p) (tq : (∼q).Traversal) : q ≼ p ⊓ q := by
  let d : ∼p + ∼q ⟶⁺ ∼q + ∼q := (s.val.addLeft (∼q)).cast;
  let d' : ∼p + ∼q ⟶⁺ ∼q :=
    Positive.cast (Structural.contractMany (Δ := 0) tq (Positive.cast d rfl)) rfl;
  exact ⟨d'.cast (by simp [inf_def]) rfl⟩;

end StrongerThan

def Forces (p : LK.Sequent L) : Propositionᵢ L → Type u
  |        ⊥ => { b : (LK.Derivation (∼p)) // LK.Derivation.IsCutFree b }
  | .rel R v => { b : (LK.Derivation (∼p + (Multiset.atom (.rel R v)))) // LK.Derivation.IsCutFree b }
  |    φ ⋏ ψ => Forces p φ × Forces p ψ
  |    φ ⋎ ψ => Forces p φ ⊕ Forces p ψ
  |    φ 🡒 ψ => (q : LK.Sequent L) → q ≼ p → Forces q φ → Forces q ψ
  |     ∀¹ φ => (t : SyntacticTerm L) → Forces p ((φ ⇜ ![t]))
  |     ∃¹ φ => (t : SyntacticTerm L) × Forces p ((φ ⇜ ![t]))
  termination_by φ => φ.complexity


abbrev allForces (φ : Propositionᵢ L) :=
  (p : LK.Sequent L) → (∼p).Traversal → Forces p φ

namespace Forces

variable {p q : LK.Sequent L}

scoped[FFL.FirstOrder.Derivation.Canonical.Forces] infix:45 " ⊩ " =>
  FFL.FirstOrder.LK.Derivation.Canonical.Forces

scoped[FFL.FirstOrder.Derivation.Canonical.Forces] prefix:45 "⊩ " =>
  FFL.FirstOrder.LK.Derivation.Canonical.allForces

open scoped FFL.FirstOrder.Derivation.Canonical.Forces


def falsumEquiv : p ⊩ ⊥ ≃ { b : (LK.Derivation (∼p)) // LK.Derivation.IsCutFree b } := by
  unfold Forces; exact .refl _

def relEquiv {k} {R : L.Rel k} {v} :
    p ⊩ .rel R v ≃ { b : (LK.Derivation (∼p + (Multiset.atom (.rel R v)))) // LK.Derivation.IsCutFree b } := by
  unfold Forces; exact .refl _

def andEquiv {φ ψ : Propositionᵢ L} : p ⊩ φ ⋏ ψ ≃ (p ⊩ φ) × (p ⊩ ψ) := by
  conv =>
    lhs
    unfold Forces
    exact .refl _

def orEquiv {φ ψ : Propositionᵢ L} : p ⊩ φ ⋎ ψ ≃ (p ⊩ φ) ⊕ (p ⊩ ψ) := by
  conv =>
    lhs
    unfold Forces
    exact .refl _

def implyEquiv {φ ψ : Propositionᵢ L} :
    p ⊩ φ 🡒 ψ ≃ ((q : LK.Sequent L) → q ≼ p → q ⊩ φ → q ⊩ ψ) := by
  conv =>
    lhs
    unfold Forces
    exact .refl _

def allEquiv {φ} : p ⊩ ∀¹ φ ≃ ((t : SyntacticTerm L) → Forces p ((φ ⇜ ![t]))) := by
  conv =>
    lhs
    unfold Forces
    exact .refl _

def exsEquiv {φ} : p ⊩ ∃¹ φ ≃ ((t : SyntacticTerm L) × Forces p ((φ ⇜ ![t]))) := by
  conv =>
    lhs
    unfold Forces
    exact .refl _

def cast {p : LK.Sequent L} (f : p ⊩ φ) (s : φ = ψ) : p ⊩ ψ := s ▸ f

def monotone {q p : LK.Sequent L} (s : q ≼ p) : {φ : Propositionᵢ L} → p ⊩ φ → q ⊩ φ
  | ⊥, b =>
    let ⟨d, hd⟩ := b.falsumEquiv
    falsumEquiv.symm ⟨s.val.graft d, Positive.graft_isCutFree_of_isCutFree hd⟩
  | .rel R v, b =>
    let ⟨d, hd⟩ := b.relEquiv
    relEquiv.symm ⟨s.val.cons (.rel R v) |>.graft d, Positive.graft_isCutFree_of_isCutFree hd⟩
  | φ ⋏ ψ, b => andEquiv.symm ⟨monotone s b.andEquiv.1, monotone s b.andEquiv.2⟩
  | φ ⋎ ψ, b =>
    orEquiv.symm <| b.orEquiv.rec (fun b ↦ .inl <| b.monotone s) (fun b ↦ .inr <| b.monotone s)
  | φ 🡒 ψ, b => implyEquiv.symm fun r srq bφ ↦ b.implyEquiv r (srq.trans s) bφ
  | ∀¹ φ, b => allEquiv.symm fun t ↦ (b.allEquiv t).monotone s
  | ∃¹ φ, b =>
    let ⟨t, d⟩ : (t : SyntacticTerm L) × p ⊩ (φ ⇜ ![t]) := b.exsEquiv
    exsEquiv.symm ⟨t, d.monotone s⟩
  termination_by φ => φ.complexity

def explosion {p : LK.Sequent L} (b : p ⊩ ⊥) : (φ : Propositionᵢ L) → p ⊩ φ
  | ⊥ => b
  | .rel R v =>
    let ⟨d, hd⟩ := b.falsumEquiv
    relEquiv.symm ⟨d.weakening, hd.weakening⟩
  | φ ⋏ ψ => andEquiv.symm ⟨b.explosion φ, b.explosion ψ⟩
  | φ ⋎ ψ => orEquiv.symm <| .inl <| b.explosion φ
  | φ 🡒 ψ => implyEquiv.symm fun q sqp _ ↦ (b.monotone sqp).explosion ψ
  | ∀¹ φ => allEquiv.symm fun t ↦ b.explosion ((φ ⇜ ![t]))
  | ∃¹ φ => exsEquiv.symm ⟨default, b.explosion ((φ ⇜ ![default]))⟩
  termination_by φ => φ.complexity

def implyOf {φ ψ : Propositionᵢ L} (tp : (∼p).Traversal)
    (b : (q : LK.Sequent L) → (∼q).Traversal → q ⊩ φ → p ⊓ q ⊩ ψ) :
    p ⊩ φ 🡒 ψ := implyEquiv.symm fun q sqp fφ ↦
  let tq := sqp.val.traversal tp
  let fψ : p ⊓ q ⊩ ψ := b q tq fφ
  fψ.monotone (StrongerThan.leMinRightOfLe sqp tq)

open LawfulSyntacticRewriting

def modusPonens {φ ψ : Propositionᵢ L}
    (f : p ⊩ φ 🡒 ψ) (g : p ⊩ φ) : p ⊩ ψ :=
  f.implyEquiv p (StrongerThan.refl p) g

abbrev ContextForces (p : LK.Sequent L) (Γ : LJ.Sequent L) :=
  (φ : Propositionᵢ L) → φ ∈ Γ → p ⊩ φ

namespace ContextForces

variable {p q : LK.Sequent L} {Γ Δ : LJ.Sequent L}

def ofSubset (b : ContextForces p Δ) (h : Γ ⊆ Δ) : ContextForces p Γ :=
  fun φ hφ ↦ b φ (h hφ)

def monotone (b : ContextForces p Γ) (s : q ≼ p) : ContextForces q Γ :=
  fun φ hφ ↦ (b φ hφ).monotone s

/-- Extend a forcing assignment by one formula (a routine semantic operation). -/
def cons (b : ContextForces p Γ) (hφ : p ⊩ φ) :
    ContextForces p (Γ + (Multiset.atom (φ))) := fun ψ hψ ↦
  if h : φ = ψ then hφ.cast h else b ψ (by simp_all [eq_comm])

end ContextForces

def HeadForces (p : LK.Sequent L) : LJ.Head L → Type u
  | none => p ⊩ ⊥
  | some φ => p ⊩ φ

omit [L.DecidableEq] in
private lemma rewrite_shift_eq (t : SyntacticTerm L) (φ : Propositionᵢ L) :
    Rew.rewrite (t :>ₙ fun x ↦ &x) ▹ Rewriting.shift φ = φ := by
  rw [← TransitiveRewriting.comp_app, Rew.rewrite_comp_shift_eq_id,
    ReflectiveRewriting.id_app]

/-- Soundness of LJ for the canonical Type-valued forcing interpretation.
- [Avi01, Section 3]
-/
def sound {Γ : LJ.Sequent L} {Ξ : LJ.Head L}
    (d : LJ.Derivation (Γ) (Ξ)) (p : LK.Sequent L) (tp : (∼p).Traversal)
    (b : ContextForces p Γ) : HeadForces p Ξ :=
  match d with
  | .identity R v => b (.rel R v) (by simp)
  | .cut (φ := φ) (Γ := Γ) (Δ := Δ) dφ d =>
      let bΓ := b.ofSubset (by intro ψ hψ; simp_all)
      let bΔ := b.ofSubset (by intro ψ hψ; simp_all)
      sound d p tp <| bΔ.cons (sound dφ p tp bΓ)
  | .contraction d => sound d p tp fun ψ hψ ↦ b ψ (by simp_all)
  | .weakening d => sound d p tp (b.ofSubset Multiset.subset_add_left)
  | .weakeningRight d => (sound d p tp b).explosion _
  | .verum => implyEquiv.symm fun _ _ h ↦ h
  | .falsum => b ⊥ (by simp)
  | .positiveImply d => implyEquiv.symm fun q sqp bφ ↦
      sound d q (sqp.val.traversal tp) <| (b.monotone sqp).cons bφ
  | .negativeImply (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) dφ d =>
      let bΓ := b.ofSubset (by intro θ hθ; simp_all)
      let bΔ := b.ofSubset (by intro θ hθ; simp_all)
      let bi : p ⊩ φ 🡒 ψ := b _ (by simp)
      sound d p tp <| bΔ.cons (bi.modusPonens <| sound dφ p tp bΓ)
  | .positiveAnd dφ dψ =>
      andEquiv.symm ⟨sound dφ p tp b, sound dψ p tp b⟩
  | .negativeAnd (φ := φ) (ψ := ψ) (Γ := Γ) d =>
      let bΓ : ContextForces p Γ := b.ofSubset Multiset.subset_add_left
      let ⟨bφ, bψ⟩ := (b (φ ⋏ ψ) (by simp)).andEquiv
      sound d p tp <| ((bΓ.cons bφ).cons bψ).ofSubset
        (by intro θ hθ; simpa [add_assoc] using hθ)
  | .positiveOrLeft d => orEquiv.symm <| .inl <| sound d p tp b
  | .positiveOrRight d => orEquiv.symm <| .inr <| sound d p tp b
  | .negativeOr (φ := φ) (ψ := ψ) (Γ := Γ) dφ dψ =>
      let bΓ := b.ofSubset (by intro θ hθ; simp_all)
      (b (φ ⋎ ψ) (by simp)).orEquiv.rec
        (fun bφ ↦ sound dφ p tp <| bΓ.cons bφ)
        (fun bψ ↦ sound dψ p tp <| bΓ.cons bψ)
  | .positiveForall (Γ := Γ) (φ := φ) d => allEquiv.symm fun t ↦
      let f : ℕ → SyntacticTerm L := t :>ₙ fun x ↦ &x
      let dt : LJ.Derivation (Γ) (some ((φ ⇜ ![t]))):= (d.rewrite f).cast
        (by simp [f, Rewriting.shifts, Multiset.map_map, rewrite_shift_eq])
        (by simp [f, LJ.Head.rewrite, rewrite_free_eq_subst])
      sound dt p tp b
  | .negativeForall (φ := φ) (Γ := Γ) d =>
      let bΓ := b.ofSubset (by intro θ hθ; simp_all)
      let bAll := (b (∀¹ φ) (by simp)).allEquiv _
      sound d p tp <| bΓ.cons bAll
  | .positiveExists (t := t) d => exsEquiv.symm ⟨t, sound d p tp b⟩
  | .negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d =>
      let ⟨t, bt⟩ := (b (∃¹ φ) (by simp)).exsEquiv
      let f : ℕ → SyntacticTerm L := t :>ₙ fun x ↦ &x
      let dt : LJ.Derivation (Γ + (Multiset.atom ((φ ⇜ ![t])))) (Ξ):= (d.rewrite f).cast
        (by simp [f, Rewriting.shifts, Multiset.map_map, rewrite_shift_eq,
          rewrite_free_eq_subst])
        (by cases Ξ <;> simp [f, LJ.Head.shift, LJ.Head.rewrite, rewrite_shift_eq])
      let bΓ := b.ofSubset (by intro θ hθ; simp_all)
      sound dt p tp <| bΓ.cons bt
  termination_by d.height
  decreasing_by
    all_goals simp [LJ.Derivation.height]
    all_goals try omega
    all_goals
      exact Nat.lt_succ_iff.mpr <| Nat.le_of_eq <|
        (LJ.Derivation.height_cast _ _ _).trans (LJ.Derivation.height_rewrite (t :>ₙ fun x ↦ &x) d)

def ljSound {φ : Propositionᵢ L} (d : LJ.Proof φ) : ⊩ φ :=
  fun p tp ↦ sound d p tp fun _ h ↦ by simp at h

def relRefl {k} (R : L.Rel k) (v : Fin k → SyntacticTerm L) : (Multiset.atom (.rel R v)) ⊩ rel R v :=
  relEquiv.symm ⟨LK.Derivation.cast <| LK.Derivation.identity _ _, by simp⟩

protected def refl.or {φ ψ : Proposition L}
    (ihφ : (Multiset.atom (φ)) ⊩ φᴺ) (ihψ : (Multiset.atom (ψ)) ⊩ ψᴺ) : (Multiset.atom (φ ⋎ ψ)) ⊩ (φ ⋎ ψ)ᴺ :=
  implyOf (.atom _) fun q tq dq ↦
    let ⟨dφ, dψ⟩ : q ⊩ ∼φᴺ × q ⊩ ∼ψᴺ := dq.andEquiv
    let tφ : (∼((Multiset.atom (φ)) : LK.Sequent L)).Traversal := .atom _
    let tψ : (∼((Multiset.atom (ψ)) : LK.Sequent L)).Traversal := .atom _
    let bφ : (Multiset.atom (φ)) ⊓ q ⊩ ⊥ := dφ.implyEquiv ((Multiset.atom (φ)) ⊓ q)
      (.minLeRight _ _ tφ) (ihφ.monotone (.minLeLeft _ _ tq))
    let bψ : (Multiset.atom (ψ)) ⊓ q ⊩ ⊥ := dψ.implyEquiv ((Multiset.atom (ψ)) ⊓ q)
      (.minLeRight _ _ tψ) (ihψ.monotone (.minLeLeft _ _ tq))
    let ⟨bbφ, hbbφ⟩ := bφ.falsumEquiv
    let ⟨bbψ, hbbψ⟩ := bψ.falsumEquiv
    let bbφ' : (LK.Derivation (∼q + (Multiset.atom (∼φ)))):= LK.Derivation.cast bbφ (by simp [inf_def]; abel)
    let bbψ' : (LK.Derivation (∼q + (Multiset.atom (∼ψ)))):= LK.Derivation.cast bbψ (by simp [inf_def]; abel)
    let band : (LK.Derivation (∼q + (Multiset.atom (∼φ ⋏ ∼ψ)))):= LK.Derivation.and bbφ' bbψ'
    falsumEquiv.symm ⟨LK.Derivation.cast band (by simp [inf_def]; abel), by
      simpa [band, bbφ', bbψ'] using And.intro hbbφ hbbψ⟩

-- Transparency is lowered so that rewriting under the recursive forcing definition remains stable.
set_option backward.isDefEq.respectTransparency false in
protected def refl.exs {φ : Semiproposition L 1}
    (d : ∀ x, (Multiset.atom ((φ ⇜ ![&x]))) ⊩ ((φ ⇜ ![&x]))ᴺ) : (Multiset.atom (∃¹ φ)) ⊩ (∃¹ φ)ᴺ :=
  implyOf (.atom _) fun q tq f ↦
    let x := LK.Sequent.newVar (∼q + (Multiset.atom (∀¹ ∼φ)))
    let ih : (Multiset.atom ((φ ⇜ ![&x]))) ⊩ (φᴺ ⇜ ![&x]) := cast (d x) (by simp [Semiformula.subst_doubleNegation])
    let b : (Multiset.atom ((φ ⇜ ![&x]))) ⊓ q ⊩ ⊥ :=
      let tφ : (∼((Multiset.atom ((φ ⇜ ![&x]))) : LK.Sequent L)).Traversal := .atom _
      (f.allEquiv &x).implyEquiv ((Multiset.atom ((φ ⇜ ![&x]))) ⊓ q)
        (StrongerThan.minLeRight _ _ tφ)
        (ih.monotone (StrongerThan.minLeLeft _ _ tq))
    let ⟨b, hb⟩ := b.falsumEquiv
    let hp : ¬(∼φ).FVar? x := by
      have : ¬(∀¹ ∼φ).FVar? x := LK.Sequent.not_fvar?_newVar (by simp)
      simpa using this
    let hq : ∀ ψ ∈ ∼q, ¬ψ.FVar? x :=
      fun ψ hψ ↦ LK.Sequent.not_fvar?_newVar (by simp [hψ])
    let b' : (LK.Derivation (∼q + (Multiset.atom (((∼φ) ⇜ ![&x]))))):=
      LK.Derivation.cast b (by simp [inf_def]; abel)
    let ba : (LK.Derivation (∼q + (Multiset.atom (∀¹ ∼φ)))):=
      LK.Derivation.generalizeByNewVar hp hq b'
    falsumEquiv.symm ⟨LK.Derivation.cast ba (by simp [inf_def]; abel), by
      simpa [ba, b'] using hb⟩

-- Transparency is lowered for the structural recursion through translated formulas.
set_option backward.isDefEq.respectTransparency false in
protected def refl : (φ : Proposition L) → (Multiset.atom (φ)) ⊩ φᴺ
  |         ⊤ => implyEquiv.symm fun q sqp dφ ↦ dφ
  |         ⊥ => falsumEquiv.symm ⟨LK.Derivation.verum, by simp⟩
  |  .rel R v => implyOf (.atom _) fun q tq dq ↦
    let tr : (∼((Multiset.atom (.rel R v)) : LK.Sequent L)).Traversal := .atom _
    let b : (Multiset.atom (.rel R v)) ⊓ q ⊩ rel R v :=
      (relRefl R v).monotone (StrongerThan.minLeLeft _ _ tq)
    dq.implyEquiv ((Multiset.atom (.rel R v)) ⊓ q) (StrongerThan.minLeRight _ _ tr) b
  | .nrel R v => implyOf (.atom _) fun q _ dq ↦
    let ⟨d, hd⟩ := dq.relEquiv
    falsumEquiv.symm ⟨LK.Derivation.cast d (by simp [inf_def]; abel), by simpa using hd⟩
  |     φ ⋏ ψ =>
    let ihφ : (Multiset.atom (φ)) ⊩ φᴺ := Forces.refl φ
    let ihψ : (Multiset.atom (ψ)) ⊩ ψᴺ := Forces.refl ψ
    andEquiv.symm ⟨by simpa using ihφ.monotone (.K_left (p := 0) φ ψ),
      by simpa using ihψ.monotone (.K_right (p := 0) φ ψ)⟩
  |     φ ⋎ ψ => refl.or (Forces.refl φ) (Forces.refl ψ)
  |      ∀¹ φ => allEquiv.symm fun t ↦
    let b : (Multiset.atom ((φ ⇜ ![t]))) ⊩ (φᴺ ⇜ ![t]) := by simpa [Semiformula.rew_doubleNegation] using Forces.refl ((φ ⇜ ![t]))
    by simpa using b.monotone (StrongerThan.all (p := 0) φ t)
  |      ∃¹ φ => refl.exs fun x ↦ Forces.refl ((φ ⇜ ![&x]))
  termination_by φ => φ.complexity

end Forces

def hauptsatz {Γ : LK.Sequent L} :
    (LK.Derivation (Γ)) → {d : (LK.Derivation (Γ)) // LK.Derivation.IsCutFree d} := fun d ↦
  let t := d.traversal
  let tNegΓ : (∼Γ).Traversal := t.map (∼·)
  have f : ((ψ : Propositionᵢ L) → ψ ∈ (∼Γ)ᴺ → Forces (∼Γ) ψ) → Forces (∼Γ) ⊥ :=
    Forces.sound d.gödelGentzen (∼Γ) (t.cast (by simp))
  have g : (ψ : Propositionᵢ L) → ψ ∈ (∼Γ)ᴺ → Forces (∼Γ) ψ := fun φ hφ ↦
    have φ₀ := tNegΓ.getPreimage (f := fun θ : Proposition L ↦ θᴺ)
      (by simpa [LK.Sequent.doubleNegation] using hφ)
    have h : Forces (∼Γ) (φ₀.val)ᴺ := (Forces.refl φ₀.val).monotone <|
      StrongerThan.ofSubset (.atom _) (t.cast (by simp)) (by simpa using φ₀.property.1)
    h.cast φ₀.property.2
  have ⟨b, hb⟩ := (f g).falsumEquiv
  ⟨LK.Derivation.cast b (by simp), by simpa using hb⟩

end Canonical

end FFL.FirstOrder.LK.Derivation
end

section
/-! unit: Foundation.Vorspiel.IsEmpty (from Vendor/Foundation/Vorspiel/IsEmpty.lean) -/


section

namespace IsEmpty
variable {o : Sort*} (h : IsEmpty o)

lemma eq_elim' {α : Sort*} (f : o → α) : f = h.elim' := funext h.elim

lemma eq_elim {α : Sort*} (f : o → α) : f = h.elim := funext h.elim

end IsEmpty

end
end

section
/-! unit: Foundation.Vorspiel.Empty (from Vendor/Foundation/Vorspiel/Empty.lean) -/


section

namespace Empty

lemma eq_elim {α : Sort*} (f : Empty → α) : f = elim := funext (by rintro ⟨⟩)

end Empty

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Basic (from Vendor/Foundation/FirstOrder/Tarski/Basic.lean) -/


section
set_option autoImplicit true

/-!
# Model-theoretic semantics of first-order classical logic

This file defines the structure and the evaluation of terms and formulas by Tarski's truth
definition.
-/

namespace FFL

namespace FirstOrder

universe u v w

variable {L : Language.{u}}

/-- A first-order `L`-structure associates domain `M` with interpretations of function and
relation symbols. -/
@[ext] class Tarski.Structure (L : Language.{u}) (M : Type w) where
  func : ⦃k : ℕ⦄ → L.Func k → (Fin k → M) → M
  rel : ⦃k : ℕ⦄ → L.Rel k → (Fin k → M) → Prop

/-- An auxiliary structure that corresponds to a first-order `L`-structure with a nonempty
domain. -/
structure Tarski.Struc (L : Language) where
  Dom : Type*
  nonempty : Nonempty Dom
  struc : Tarski.Structure L Dom

abbrev Tarski.SmallStruc (L : Language.{u}) := Tarski.Struc.{u, u} L

instance : CoeSort (Tarski.Struc L) (Type _) := ⟨Tarski.Struc.Dom⟩

namespace Tarski.Structure

instance {M : Type w} [n : Nonempty M] : Nonempty (Tarski.Structure L M) := by
  rcases n with ⟨x⟩
  exact ⟨{ func := fun _ _ _ ↦ x, rel := fun _ _ _ ↦ True }⟩

instance unit : Tarski.Structure L Unit where
  func := fun _ _ _ ↦ ()
  rel := fun _ _ _ ↦ True

protected abbrev lMap {L₁ L₂ : Language} (φ : L₁ →ᵥ L₂) {M : Type w} (S : Tarski.Structure L₂ M) :
    Tarski.Structure L₁ M where
  func  _ f := S.func (φ.func f)
  rel _ r := S.rel (φ.rel r)

variable (φ : L₁ →ᵥ L₂) {M : Type w} (s₂ : Tarski.Structure L₂ M)

@[simp] lemma lMap_func {k} {f : L₁.Func k} {v : Fin k → M} :
    (s₂.lMap φ).func f v = s₂.func (φ.func f) v := rfl

@[simp] lemma lMap_rel {k} {r : L₁.Rel k} {v : Fin k → M} :
    (s₂.lMap φ).rel r v ↔ s₂.rel (φ.rel r) v := of_eq rfl

abbrev ofEquiv {M : Type w} [Tarski.Structure L M] {N : Type*} (Θ : M ≃ N) :
    Tarski.Structure L N where
  func := fun _ f v ↦ Θ (func f (Θ.symm ∘ v))
  rel  := fun _ r v ↦ rel r (Θ.symm ∘ v)

protected abbrev Decidable (L : Language.{u}) (M : Type w) [s : Tarski.Structure L M] :=
  {k : ℕ} → (r : L.Rel k) → (v : Fin k → M) → Decidable (s.rel r v)

noncomputable instance [Tarski.Structure L M] : Tarski.Structure.Decidable L M :=
  fun r v => Classical.dec (rel r v)

@[reducible] def toStruc [i : Nonempty M] (s : Tarski.Structure L M) : Tarski.Struc L := ⟨M, i, s⟩

end Tarski.Structure

namespace Tarski.Struc

instance (s : Tarski.Struc L) : Nonempty s.Dom := s.nonempty

instance (s : Tarski.Struc L) : Tarski.Structure L s.Dom := s.struc

end Tarski.Struc

namespace Semiterm

variable
  {M : Type w} {s : Tarski.Structure L M}
  {b : Fin n → M} {b₁ : Fin n₁ → M} {b₂ : Fin n₂ → M}
  {f : ξ → M} {f₁ : ξ₁ → M} {f₂ : ξ₂ → M}

def val [s : Tarski.Structure L M] (b : Fin n → M) (f : ξ → M) : Semiterm L ξ n → M
  |       #x => b x
  |       &x => f x
  | func F v => s.func F fun i ↦ (v i).val b f

abbrev valb [s : Tarski.Structure L M] (b : Fin n → M) (t : ClosedSemiterm L n) : M :=
  t.val b Empty.elim

abbrev valf [s : Tarski.Structure L M] {n} (b : Fin n → M) : Semiterm L Empty n → M :=
  val b Empty.elim

@[simp] lemma val_bvar (x) : val b f (#x : Semiterm L ξ n) = b x := rfl

@[simp] lemma val_fvar (x) : val b f (&x : Semiterm L ξ n) = f x := rfl

@[simp] lemma val_func {k} (F : L.Func k) (v) :
    (func F v).val b f = s.func F (Semiterm.val b f ∘ v) := rfl

lemma val_func' {k} (F : L.Func k) (v) :
    (func F v).val b f = s.func F fun i ↦ Semiterm.val b f (v i) := rfl

lemma val_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (t : Semiterm L ξ₁ n₁) :
    (ω t).val b₂ f₂ = t.val (val b₂ f₂ ∘ ω ∘ bvar) (val b₂ f₂ ∘ ω ∘ fvar) := by
  induction t <;> simp [*, -val_func, val_func']

lemma val_rewrite (f : ξ₁ → Semiterm L ξ₂ n) (t : Semiterm L ξ₁ n) :
    (Rew.rewrite f t).val b f₂ = t.val b (val b f₂ ∘ f) := by
  simp [val_rew]; congr

lemma val_rewriteMap (f : ξ₁ → ξ₂) (t : Semiterm L ξ₁ n) :
    (Rew.rewriteMap f t).val b f₂ = t.val b (f₂ ∘ f) := by
  simp [val_rew]; congr

lemma val_substs (w : Fin n₁ → Semiterm L ξ n₂) (t : Semiterm L ξ n₁) :
    (Rew.subst w t).val b₂ f = t.val (val b₂ f ∘ w) f := by
  simp [val_rew]; congr

@[simp] lemma val_bShift (a : M) (t : Semiterm L ξ n) :
    (Rew.bShift t).val (a :> b) f = t.val b f := by simp [val_rew, Function.comp_def]

lemma val_bShift' (b : Fin (n + 1) → M) (t : Semiterm L ξ n) :
    (Rew.bShift t).val b f = t.val (b ·.succ) f := by simp [val_rew, Function.comp_def]

@[simp] lemma val_emb {o : Type*} [i : IsEmpty o] (t : Semiterm L o n) :
    (Rew.emb t : Semiterm L ξ n).val b f = t.val b i.elim := by
  simp only [val_rew]; congr; funext x; exact i.elim' x

@[simp] lemma val_castLE (h : n₁ ≤ n₂) (t : Semiterm L ξ n₁) :
    (Rew.castLE h t).val b₂ f = t.val (fun x ↦ b₂ (x.castLE h)) f  := by
  simp [val_rew]; congr

lemma val_embSubsts (w : Fin k → Semiterm L ξ n) (t : Semiterm L Empty k) :
    (Rew.embSubsts w t).val b f = t.valb (val b f ∘ w) := by
  simp [val_rew, Empty.eq_elim]; congr

section Language

variable (φ : L₁ →ᵥ L₂) (b : Fin n → M) (f : ξ → M)

lemma val_lMap (φ : L₁ →ᵥ L₂) (s₂ : Tarski.Structure L₂ M) (b : Fin n → M) (f : ξ → M)
    {t : Semiterm L₁ ξ n} :
    (t.lMap φ).val (s := s₂) b f = t.val (s := s₂.lMap φ) b f := by
  induction t <;> simp [*, val_func, Semiterm.lMap_func, Function.comp_def]

end Language

section Syntactic

variable (f : ℕ → M)

lemma val_shift (t : SyntacticSemiterm L n) :
    (Rew.shift t).val b f = t.val b (f ∘ Nat.succ) := by simp [val_rew]; congr

lemma val_free (a : M) (t : SyntacticSemiterm L (n + 1)) :
    (Rew.free t).val b (a :>ₙ f) = t.val (b <: a) f := by
  simp only [val_rew]
  congr; exact funext <| Fin.lastCases (by simp) (by simp)

lemma val_fix (a : M) (t : SyntacticSemiterm L n) :
    (Rew.fix t).val (b <: a) f = t.val b (a :>ₙ f) := by
  simp only [val_rew]; congr
  · simp [Function.comp_def]
  · simpa [Function.comp_def] using funext (Nat.cases (by simp) (by simp))

end Syntactic

lemma val_eq_of_funEqOn [DecidableEq ξ] (t : Semiterm L ξ n) (h : Function.funEqOn t.FVar? f f') :
    t.val b f = t.val b f' := by
  induction t
  case bvar => simp
  case fvar x =>
    exact h x (by simp [FVar?])
  case func k f v ih =>
    simp only [val_func, Function.comp_def]
    congr; funext i; exact ih i (by intro x hx; exact h x (by simpa using ⟨i, hx⟩))

lemma val_toEmpty [DecidableEq ξ] (t : Semiterm L ξ n) (h : t.freeVariables = ∅) :
    t.val b f = (t.toEmpty h).valb b := by
  induction t
  case bvar => simp [Semiterm.toEmpty]
  case fvar => simp at h
  case func k f v ih =>
    simp only [val_func]
    have : ∀ i, (v i).freeVariables = ∅ := by
      simpa [Semiterm.freeVariables_func, Finset.biUnion_eq_empty] using h
    congr 1; funext i
    exact ih i (this i)

end Semiterm

namespace Tarski.Structure

section

variable [s : Tarski.Structure L M] (Θ : M ≃ N)

lemma ofEquiv_func (f : L.Func k) (v : Fin k → N) :
    (ofEquiv Θ).func f v = Θ (func f (Θ.symm ∘ v)) := rfl

lemma ofEquiv_val (b : Fin n → N) (f : ξ → N) (t : Semiterm L ξ n) :
    t.val (s := ofEquiv Θ) b f = Θ (t.val (Θ.symm ∘ b) (Θ.symm ∘ f)) := by
  induction t <;> simp [*, Semiterm.val_func, ofEquiv_func Θ, Function.comp_def]

end

end Tarski.Structure

namespace Semiformula

variable {M : Type w} {s : Tarski.Structure L M}
variable {n : ℕ} {b : Fin n → M} {b₂ : Fin n₂ → M} {f : ξ → M} {f₂ : ξ₂ → M}

def EvalAux (s : Tarski.Structure L M) (f : ξ → M) {n} (b : Fin n → M) : Semiformula L ξ n → Prop
  |  rel φ v => s.rel φ (fun i ↦ Semiterm.val b f (v i))
  | nrel φ v => ¬s.rel φ (fun i ↦ Semiterm.val b f (v i))
  |        ⊤ => True
  |        ⊥ => False
  |    φ ⋏ ψ => φ.EvalAux s f b ∧ ψ.EvalAux s f b
  |    φ ⋎ ψ => φ.EvalAux s f b ∨ ψ.EvalAux s f b
  |     ∀¹ φ => ∀ x : M, (φ.EvalAux s f (x :> b))
  |     ∃¹ φ => ∃ x : M, (φ.EvalAux s f (x :> b))

@[simp] lemma EvalAux_neg (φ : Semiformula L ξ n) :
    EvalAux s f b (∼φ) = ¬EvalAux s f b φ :=
  by induction φ using rec' <;> simp [*, EvalAux, or_iff_not_imp_left]

/-- Evaluation of semiformula with variation of free-variables `f` and bounded-variables `b` -/
def Eval [s : Tarski.Structure L M] (b : Fin n → M) (f : ξ → M) : Semiformula L ξ n →ˡᶜ Prop where
  toTr := EvalAux s f b
  map_top' := rfl
  map_bot' := rfl
  map_and' := by simp [EvalAux]
  map_or' := by simp [EvalAux]
  map_neg' := by simp [EvalAux_neg]
  map_imply' := by simp [EvalAux_neg, ←neg_eq, EvalAux, imp_iff_not_or]

abbrev Evalf [s : Tarski.Structure L M] (f : ξ → M) : Formula L ξ →ˡᶜ Prop := Eval (s := s) ![] f

abbrev Evalb [s : Tarski.Structure L M] (b : Fin n → M) :
    Semiformula L Empty n →ˡᶜ Prop := Eval b Empty.elim

notation:max M:90 " ⊧/" e:max => @Evalb _ M _ _ e

abbrev Realize (M : Type*) [s : Tarski.Structure L M] :
    Sentence L →ˡᶜ Prop := Eval (s := s) ![] Empty.elim

abbrev Models (s : Tarski.Structure L M) : Formula L M →ˡᶜ Prop := Eval ![] id

lemma Eval.of_eq {b e' : Fin n → M} {f f' : ξ → M}
    {φ : Semiformula L ξ n} (h : Eval b f φ) (he : b = e') (hf : f = f') :
    Eval e' f' φ := he ▸ hf ▸ h

@[simp] lemma eval_rel {r : L.Rel k} {v} :
    Eval b f (rel r v) ↔ s.rel r (Semiterm.val b f ∘ v) := of_eq rfl

lemma eval_rel' {r : L.Rel k} {v} :
    Eval b f (rel r v) ↔ s.rel r fun i ↦ (v i).val b f := of_eq rfl

@[simp] lemma eval_nrel {r : L.Rel k} {v} :
    Eval b f (nrel r v) ↔ ¬s.rel r (Semiterm.val b f ∘ v) := of_eq rfl

lemma eval_nrel' {r : L.Rel k} {v} :
    Eval b f (nrel r v) ↔ ¬s.rel r fun i ↦ (v i).val b f := of_eq rfl

@[simp] lemma eval_all {φ : Semiformula L ξ (n + 1)} :
    Eval b f (∀¹ φ) ↔ ∀ x : M, Eval (x :> b) f φ := of_eq rfl

@[simp] lemma eval_ex {φ : Semiformula L ξ (n + 1)} :
    Eval b f (∃¹ φ) ↔ ∃ x : M, Eval (x :> b) f φ := of_eq rfl

@[simp] lemma eval_ball {φ ψ : Semiformula L ξ (n + 1)} :
    Eval b f (∀¹[φ] ψ) ↔ ∀ x : M, Eval (x :> b) f φ → Eval (x :> b) f ψ := by
  simp [ball]

@[simp] lemma eval_bexs {φ ψ : Semiformula L ξ (n + 1)} :
    Eval b f (∃¹[φ] ψ) ↔ ∃ x : M, Eval (x :> b) f φ ⋏ Eval (x :> b) f ψ := by
  simp [bexs]

@[simp] lemma eval_allClosure {b} {φ : Semiformula L ξ k} :
    Eval b f (∀¹* φ) ↔ ∀ e', Eval e' f φ :=
  match k with
  |     0 => by simp [eq_finZeroElim]
  | k + 1 => by
    simpa [allClosure_succ, eval_allClosure (k := k), Matrix.vecForall_iff] using forall_comm

@[simp] lemma eval_exsClosure {b} {φ : Semiformula L ξ k} :
    Eval b f (∃¹* φ) ↔ ∃ e', Eval e' f φ :=
  match k with
  |     0 => by simp [eq_finZeroElim]
  | k + 1 => by
    simpa [exsClosure_succ, eval_exsClosure (k := k), Matrix.vecExists_iff] using exists_comm

@[simp] lemma eval_allItr {b} {φ : Semiformula L ξ (n + k)} :
    Eval b f (∀¹^[k] φ) ↔ ∀ e', Eval (Matrix.appendr e' b) f φ :=
  match k with
  |     0 => by simp [Matrix.empty_eq]
  | k + 1 => by simpa [allItr_succ, eval_allItr (k := k), Matrix.vecForall_iff] using forall_comm

@[simp] lemma eval_exsItr {b} {φ : Semiformula L ξ (n + k)} :
    Eval b f (∃¹^[k] φ) ↔ ∃ e', Eval (Matrix.appendr e' b) f φ :=
  match k with
  |     0 => by simp [Matrix.empty_eq]
  | k + 1 => by simpa [exsItr_succ, eval_exsItr (k := k), Matrix.vecExists_iff] using exists_comm

section rew

variable {f : ξ → M} {f₂ : ξ₂ → M}

lemma eval_rew {n₁ n₂ b₂ f₂} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    Eval b₂ f₂ (ω ▹ φ) ↔
      Eval (Semiterm.val (s := s) b₂ f₂ ∘ ω ∘ Semiterm.bvar)
        (Semiterm.val (s := s) b₂ f₂ ∘ ω ∘ Semiterm.fvar) φ := by
  match φ with
  | .rel r v | .nrel r v =>
    simp only [rew_rel_eq_comp, eval_rel, eval_nrel]; apply iff_of_eq
    congr; funext i
    simp [Semiterm.val_rew]
  | ⊤ | ⊥ => simp
  | φ ⋏ ψ | φ ⋎ ψ => simp [eval_rew ω φ, eval_rew ω ψ]
  | ∀¹ φ =>
    simpa [Function.comp_def, eval_rew ω.q φ] using
      iff_of_eq <| forall_congr fun x ↦ by congr; funext i; cases i using Fin.cases <;> simp
  | ∃¹ φ =>
    simpa [Function.comp_def, eval_rew ω.q φ] using
      exists_congr fun x ↦ iff_of_eq <| by congr; funext i; cases i using Fin.cases <;> simp

lemma eval_rew_q {f₂ : ξ₂ → M} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ (n₁ + 1)) :
    Eval (x :> b₂) f₂ (ω.q ▹ φ) ↔
    Eval
      (x :> Semiterm.val b₂ f₂ ∘ ω ∘ Semiterm.bvar)
      (Semiterm.val b₂ f₂ ∘ ω ∘ Semiterm.fvar) φ := by
  simp only [Nat.succ_eq_add_one, eval_rew, Function.comp_def, Rew.q_fvar, Semiterm.val_bShift]
  apply iff_of_eq; congr 2
  · funext x
    cases x using Fin.cases <;> simp

lemma eval_map (θ : Fin n₁ → Fin n₂) (η : ξ₁ → ξ₂) (b : Fin n₂ → M) (f : ξ₂ → M)
    (φ : Semiformula L ξ₁ n₁) :
    Eval b f ((Rew.map (L := L) θ η) ▹ φ) ↔ Eval (b ∘ θ) (f ∘ η) φ := by
  simp [eval_rew, Function.comp_def]

lemma eval_rewrite (f : ξ₁ → Semiterm L ξ₂ n) (φ : Semiformula L ξ₁ n) :
    Eval b f₂ (Rew.rewrite f ▹ φ) ↔ Eval b (fun x ↦ (f x).val b f₂) φ := by
  simp [eval_rew, Function.comp_def]

lemma eval_rewriteMap (f : ξ₁ → ξ₂) (φ : Semiformula L ξ₁ n) :
    Eval b f₂ (Rew.rewriteMap (L := L) (n := n) f ▹ φ) ↔ Eval b (fun x ↦ f₂ (f x)) φ := by
  simp [eval_rew, Function.comp_def]

@[simp] lemma eval_castLE (h : n₁ ≤ n₂) (φ : Semiformula L ξ n₁) :
    Eval b₂ f (@Rew.castLE L ξ _ _ h ▹ φ) ↔ Eval (fun x ↦ b₂ (x.castLE h)) f φ := by
  simp [eval_rew, Function.comp_def]

@[simp] lemma eval_bShift (φ : Semiformula L ξ n) :
    Eval (x :> b) f (@Rew.bShift L ξ n ▹ φ) ↔ Eval b f φ := by
  simp [eval_rew, Function.comp_def]

lemma eval_bShift' (φ : Semiformula L ξ n) :
    Eval e' f (@Rew.bShift L ξ n ▹ φ) ↔ Eval (e' ·.succ) f φ := by
  simp [eval_rew, Function.comp_def]

@[simp] lemma eval_substs {k} (w : Fin k → Semiterm L ξ n) (φ : Semiformula L ξ k) :
    Eval b f (φ ⇜ w) ↔ φ.Eval (Semiterm.val b f ∘ w) f := by
  simp [eval_rew, Function.comp_def]

lemma eval_insert1 {n} (φ : Semiformula L ξ (n + 1)) (u w : M) (e : Fin n → M) :
    Eval (u :> w :> e) f (φ ⇜ (#0 :> (#·.succ.succ))) ↔ Eval (u :> e) f φ := by
  simp only [eval_substs]
  exact Iff.of_eq (congrArg (fun c => Eval c f φ)
    (funext fun i => by induction i using Fin.cases <;> simp))

lemma eval_insert2 {n} (φ : Semiformula L ξ (n + 2)) (u x w : M) (e : Fin n → M) :
    Eval (u :> x :> w :> e) f (φ ⇜ (#0 :> #1 :> (#·.succ.succ.succ))) ↔ Eval (u :> x :> e) f φ := by
  simp only [eval_substs, Function.comp_def]
  exact Iff.of_eq (congrArg (fun c => Eval c f φ)
    (Fin.funext_two (by simp) (by simp) fun i => by simp))

@[simp] lemma eval_emb {f : ξ → M} (φ : Semiformula L Empty n) :
    Eval b f (Rewriting.emb (ξ := ξ) φ : Semiformula L ξ n) ↔ Eval b Empty.elim φ := by
  simp [eval_rew, Function.comp_def, Empty.eq_elim]

@[simp] lemma eval_empty [h : IsEmpty o] (φ : Formula L o) :
    Eval b f (@Rew.empty L o _ ξ n ▹ φ) ↔ Eval (s := s) ![] h.elim φ := by
  simp [eval_rew, Function.comp_def, Matrix.empty_eq]
  simp [IsEmpty.eq_elim]

@[simp] lemma eval_embSubsts {ξ} {f : ξ → M} {k} (w : Fin k → Semiterm L ξ n)
    (σ : Semisentence L k) :
    Eval b f ((@Rew.embSubsts L ξ n k w) ▹ σ) ↔ M ⊧/(Semiterm.val b f ∘ w) σ := by
  simp [eval_rew, Function.comp_def, Empty.eq_elim]

section Syntactic

variable (f : ℕ → M)

@[simp] lemma eval_free (φ : Semiproposition L (n + 1)) :
    Eval b (a :>ₙ f) (@Rew.free L n ▹ φ) ↔ Eval (b <: a) f φ := by
  simp only [eval_rew, Function.comp_def, Rew.free_fvar, Semiterm.val_fvar, Nat.cases_succ,
    Nat.succ_eq_add_one]
  apply iff_of_eq; congr; funext x; cases x using Fin.lastCases <;> simp

@[simp] lemma eval_shift (φ : Semiproposition L n) :
    Eval b (a :>ₙ f) (@Rew.shift L n ▹ φ) ↔ Eval b f φ := by
  simp [eval_rew, Function.comp_def]

end Syntactic

lemma eval_iff_of_funEqOn [DecidableEq ξ] {n b} (φ : Semiformula L ξ n)
    (h : Function.funEqOn φ.FVar? f f') :
    Eval b f φ ↔ Eval b f' φ := by
  match φ with
  |  .rel r v =>
    simp only [eval_rel]; apply iff_of_eq; congr 1
    funext i
    exact Semiterm.val_eq_of_funEqOn (v i) (fun x hx ↦ h x (fvar?_rel.mpr ⟨i, hx⟩))
  | .nrel r v =>
    simp only [eval_nrel]; apply iff_of_eq; congr 2
    funext i
    exact Semiterm.val_eq_of_funEqOn (v i) (fun x hx ↦ h x (fvar?_nrel.mpr ⟨i, hx⟩))
  | ⊤ | ⊥ => simp
  |     φ ⋏ ψ =>
    suffices Eval b f φ ∧ Eval b f ψ ↔ Eval b f' φ ∧ Eval b f' ψ by simpa
    apply and_congr
    · exact eval_iff_of_funEqOn φ fun x hx ↦ h x (by simp [hx])
    · exact eval_iff_of_funEqOn ψ fun x hx ↦ h x (by simp [hx])
  |     φ ⋎ ψ =>
    suffices Eval b f φ ∨ Eval b f ψ ↔ Eval b f' φ ∨ Eval b f' ψ by simpa
    apply or_congr
    · exact eval_iff_of_funEqOn φ fun x hx ↦ h x (by simp [hx])
    · exact eval_iff_of_funEqOn ψ fun x hx ↦ h x (by simp [hx])
  |      ∀¹ φ =>
    suffices (∀ x, Eval (x :> b) f φ) ↔ (∀ x, Eval (x :> b) f' φ) by simpa
    apply forall_congr'; intro x
    exact eval_iff_of_funEqOn φ fun x hx ↦ h _ (by simpa [FVar?])
  |      ∃¹ φ =>
    suffices (∃ x, Eval (x :> b) f φ) ↔ (∃ x, Eval (x :> b) f' φ) by simpa
    apply exists_congr; intro x
    exact eval_iff_of_funEqOn φ fun x hx ↦ h _ (by simpa [FVar?])

lemma eval_toEmpty [DecidableEq ξ] {n} {φ : Semiformula L ξ n} (hp : φ.freeVariables = ∅) {b} :
    Eval b f φ ↔ Evalb b (φ.toEmpty hp) := by
  match φ with
  |  .rel r v =>
    simp only [eval_rel]
    apply iff_of_eq; congr 2; funext i
    simpa [Semiterm.val_toEmpty] using Semiterm.val_toEmpty _ ?_
  | .nrel r v =>
    apply iff_of_eq; congr; funext i
    rw [Semiterm.val_toEmpty]
  | ⊤ | ⊥ => simp
  | φ ⋏ ψ | φ ⋎ ψ =>
    simp [eval_toEmpty (φ := φ) (by simp [by simpa [Finset.union_eq_empty] using hp]),
      eval_toEmpty (φ := ψ) (by simp [by simpa [Finset.union_eq_empty] using hp])]
  | ∀¹ φ =>
    have : ∀ x, Eval (x :> b) f φ ↔ Evalb (x :> b) (φ.toEmpty hp) :=
      fun x ↦ eval_toEmpty (φ := φ) (b := (x :> b)) (by simpa using hp)
    simp [this]
  | ∃¹ φ =>
    have : ∀ x, Eval (x :> b) f φ ↔ Evalb (x :> b) (φ.toEmpty hp) :=
      fun x ↦ eval_toEmpty (φ := φ) (b := (x :> b)) (by simpa using hp)
    simp [this]

@[simp] lemma eval_univCl' {f : ℕ → M} (φ : Proposition L) :
    Evalf f φ.univCl' ↔ ∀ g : ℕ → M, Evalf g φ := by
  simp only [univCl', eval_allClosure, eval_rew, Matrix.empty_eq, Function.comp_def]
  constructor
  · intro h g
    refine (eval_iff_of_funEqOn φ ?_).mp (h (fun x ↦ g x))
    intro x hx; simp [Rew.fixitr_fvar, lt_fvSup_of_fvar? hx]
  · intro h g
    refine (eval_iff_of_funEqOn φ ?_).mp
      (h (fun x ↦ if hx : x < φ.fvSup then g ⟨x, by simp [hx]⟩ else f 0))
    intro x hx; simp [Rew.fixitr_fvar, lt_fvSup_of_fvar? hx]

@[simp] lemma eval_univCl [Nonempty M] (φ : Proposition L) :
    Realize M φ.univCl ↔ ∀ f : ℕ → M, Evalf f φ := by
  have : Inhabited M := Classical.inhabited_of_nonempty inferInstance
  simp [Semiformula.univCl, ←eval_toEmpty (f := default)]

@[simp] lemma eval_enumerateFVar_idxOfFVar_eq_id [DecidableEq M] [Inhabited M]
    (φ : Semiformula L M n) (v) :
    φ.Eval v (fun x ↦ φ.enumerateFVar (φ.idxOfFVar x)) ↔ φ.Eval v id :=
  Semiformula.eval_iff_of_funEqOn _ <| by
    intro x hx; simp [Semiformula.enumerateFVar_idxOfFVar
      (Semiformula.mem_fvarList_iff_fvar?.mpr hx)]

end rew

end Semiformula

namespace Tarski.Structure

section

open Semiformula
variable [s : Tarski.Structure L M] (Θ : M ≃ N)

lemma ofEquiv_rel (r : L.Rel k) (v : Fin k → N) :
    (Tarski.Structure.ofEquiv Θ).rel r v ↔ Tarski.Structure.rel r (Θ.symm ∘ v) := iff_of_eq rfl

lemma eval_ofEquiv_iff {b : Fin n → N} {f : ξ → N} {φ : Semiformula L ξ n} :
    Eval (s := ofEquiv Θ) b f φ ↔ Eval (Θ.symm ∘ b) (Θ.symm ∘ f) φ :=
  match φ with
  | .rel r v | .nrel r v =>
    by simp [Function.comp_def, ofEquiv_rel Θ, Tarski.Structure.ofEquiv_val Θ]
  | ⊤ | ⊥ => by simp
  | φ ⋏ ψ | φ ⋎ ψ => by simp [eval_ofEquiv_iff (φ := φ), eval_ofEquiv_iff (φ := ψ)]
  | ∀¹ φ =>
    ⟨fun h x ↦ by
       have h' := eval_ofEquiv_iff.mp (h (Θ x))
       simp only [Matrix.comp_vecCons'', Equiv.symm_apply_apply] at h'; exact h',
     fun h x ↦ eval_ofEquiv_iff.mpr (by simp only [Matrix.comp_vecCons'']; exact h (Θ.symm x))⟩
  | ∃¹ φ =>
    ⟨by
       rintro ⟨x, h⟩; exists Θ.symm x
       have h' := eval_ofEquiv_iff.mp h
       simp only [Matrix.comp_vecCons''] at h'; exact h',
     by
       rintro ⟨x, h⟩; exists Θ x; apply eval_ofEquiv_iff.mpr
       simp only [Matrix.comp_vecCons'', Equiv.symm_apply_apply]; exact h⟩

lemma evalf_ofEquiv_iff {f : ξ → N} {φ : Formula L ξ} :
    Evalf (s := ofEquiv Θ) f φ ↔ Evalf (s := s) (Θ.symm ∘ f) φ := by
  simpa using eval_ofEquiv_iff (Θ := Θ) (f := f) (φ := φ) (b := ![])

end

end Tarski.Structure

instance : Semantics (Tarski.Struc L) (Sentence L) where
  Models := fun str ↦ Semiformula.Realize str.Dom

instance : Semantics.Tarski (Tarski.Struc L) where
  models_verum := by simp [Semantics.Models]
  models_falsum := by simp [Semantics.Models]
  models_and := by simp [Semantics.Models]
  models_or := by simp [Semantics.Models]
  models_imply := by simp [Semantics.Models]
  models_not := by simp [Semantics.Models]

section

variable (M : Type*) [Nonempty M] [s : Tarski.Structure L M] {T U : Theory L}

/-- Standard structure inferred from a given domain -/
abbrev Language.str (M : Type*) [Nonempty M] (L : Language) [s : Tarski.Structure L M] :
    Tarski.Struc L := s.toStruc

notation: max M "↓[" L "]" => Language.str M L

abbrev Consequence (T : Theory L) (σ : Sentence L) : Prop := T ⊨[Tarski.SmallStruc L] σ

/-- Semantic entailment, also known as logical consequence. -/
scoped infix:45 " ⊨ " => Consequence

abbrev Satisfiable (T : Theory L) : Prop := Semantics.Satisfiable (Tarski.SmallStruc L) T

variable {M}

lemma struc_models_iff_models {s : Tarski.Struc L} : s ⊧ σ ↔ s.Dom↓[L] ⊧ σ := by rfl

lemma models_iff : M↓[L] ⊧ σ ↔ σ.Realize M := by rfl

lemma notModels_iff : M↓[L] ⊭ σ ↔ ¬σ.Realize M := by rfl

lemma models_iff_proposition {φ : Proposition L} : M↓[L] ⊧ φ.univCl ↔ ∀ f : ℕ → M, φ.Evalf f := by
  simp [models_iff]

lemma models_theory_iff : M↓[L] ⊧* T ↔ ∀ φ ∈ T, M↓[L] ⊧ φ := Semantics.modelsSet_iff

lemma models_of_mem {T : Theory L} [M↓[L] ⊧* T] {φ} (h : φ ∈ T) : M↓[L] ⊧ φ :=
  Semantics.ModelsSet.models _ h

variable (M T)

lemma Theory.models [M↓[L] ⊧* T] {σ} (hσ : σ ∈ T) : M↓[L] ⊧ σ :=
  Semantics.modelsSet_iff.mp inferInstance hσ

variable {M T}

lemma models_iff_models {φ} :
    M↓[L] ⊧ φ ↔ s.toStruc ⊧ φ := of_eq rfl

lemma consequence_iff {φ} :
    T ⊨[Tarski.Struc.{v, u} L] φ ↔
      (∀ (M : Type v) [Nonempty M] [Tarski.Structure L M], M↓[L] ⊧* T → M↓[L] ⊧ φ) :=
  ⟨fun h _ _ _ hT ↦ h hT, fun h s hT ↦ h s.Dom hT⟩

lemma consequence_iff' {φ} :
    T ⊨[Tarski.Struc.{v, u} L] φ ↔
      (∀ (M : Type v) [Nonempty M] [Tarski.Structure L M] [M↓[L] ⊧* T], M↓[L] ⊧ φ) :=
  ⟨fun h _ _ s _ ↦ Semantics.consequence_iff'.mp h s.toStruc,
   fun h s hs ↦ @h s.Dom s.nonempty s.struc hs⟩

lemma valid_iff {φ} :
    Semantics.Valid (Tarski.Struc.{v, u} L) φ ↔
      ∀ (M : Type v) [Nonempty M] [Tarski.Structure L M], M↓[L] ⊧ φ :=
  ⟨fun hσ _ _ s ↦ @hσ s.toStruc, fun h s ↦ h s.Dom⟩

lemma satisfiable_iff :
    Semantics.Satisfiable (Tarski.Struc.{v, u} L) T ↔
      ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M), M↓[L] ⊧* T :=
  ⟨by rintro ⟨s, hs⟩; exact ⟨s.Dom, s.nonempty, s.struc, hs⟩,
    by rintro ⟨M, i, s, hT⟩; exact ⟨s.toStruc, hT⟩⟩

lemma unsatisfiable_iff :
    ¬Semantics.Satisfiable (Tarski.Struc.{v, u} L) T ↔
      ∀ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M), ¬M↓[L] ⊧* T := by
  simpa using satisfiable_iff.not

lemma satisfiable_intro (M : Type v) [Nonempty M] [s : Tarski.Structure L M] (h : M↓[L] ⊧* T) :
    Semantics.Satisfiable (Tarski.Struc.{v, u} L) T := ⟨s.toStruc, h⟩

noncomputable def ModelOfSat (h : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) : Type v :=
  Classical.choose (satisfiable_iff.mp h)

noncomputable instance nonemptyModelOfSat (h : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) :
    Nonempty (ModelOfSat h) := by
  choose i _ _ using Classical.choose_spec (satisfiable_iff.mp h); exact i

noncomputable def StructureModelOfSatAux (h : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) :
    { _s : Tarski.Structure L (ModelOfSat h) // (ModelOfSat h)↓[L] ⊧* T } := by
  choose _ s h using Classical.choose_spec (satisfiable_iff.mp h)
  exact ⟨s, h⟩

noncomputable instance StructureModelOfSat (h : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) :
    Tarski.Structure L (ModelOfSat h) := StructureModelOfSatAux h

lemma ModelOfSat.models (h : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) :
    (ModelOfSat h)↓[L] ⊧* T := (StructureModelOfSatAux h).prop

lemma consequence_iff_unsatisfiable {σ : Sentence L} :
    T ⊨[Tarski.Struc.{v, u} L] σ ↔
      ¬Semantics.Satisfiable (Tarski.Struc.{v, u} L) (insert (∼σ) T) := by
  constructor
  · intro h
    apply unsatisfiable_iff.mpr
    intro M _ s; simp only [Semantics.ModelsSet.insert_iff, models_iff, not_and']
    intro hT; simpa using models_iff.mp (h hT)
  · intro h; apply consequence_iff.mpr
    intro M _ s hT
    have : σ.Realize M := by
      have := by
        simpa only [Semantics.ModelsSet.insert_iff, not_and', models_iff] using
          unsatisfiable_iff.mp h M inferInstance s
      simpa using this hT
    apply models_iff.mpr (by simpa using this)

end

namespace Semiformula

variable {L₁ L₂ : Language} {Φ : L₁ →ᵥ L₂}

section lMap
variable {M : Type u} {s₂ : Tarski.Structure L₂ M} {n} {b : Fin n → M} {f : ξ → M}

lemma eval_lMap {φ : Semiformula L₁ ξ n} :
    Eval (s := s₂) b f (lMap Φ φ) ↔ Eval (s := s₂.lMap Φ) b f φ := by
  induction φ using rec' <;>
    simp [*, Semiterm.val_lMap, lMap_rel, lMap_nrel, eval_rel, eval_nrel, Function.comp_def]

lemma models_lMap [Nonempty M] {σ : Sentence L₁} :
    s₂.toStruc ⊧ lMap Φ σ ↔ (s₂.lMap Φ).toStruc ⊧ σ := by
  simp [Semantics.Models, eval_lMap]

end lMap

end Semiformula

lemma lMap_models_lMap {L₁ L₂ : Language.{u}} {Φ : L₁ →ᵥ L₂} {T : Theory L₁} {σ : Sentence L₁}
    (h : T ⊨[Tarski.Struc.{v, u} L₁] σ) :
    T.lMap Φ ⊨[Tarski.Struc.{v, u} L₂] Semiformula.lMap Φ σ := by
  intro s hM
  have : (s.struc.lMap Φ).toStruc ⊧ σ :=
    h ⟨fun _ hq ↦ Semiformula.models_lMap.mp <| hM.models _ (Set.mem_image_of_mem _ hq)⟩
  exact Semiformula.models_lMap.mpr this

section theory

variable (M) [Nonempty M] [Tarski.Structure L M]

variable {M}

lemma models_of_ss {T U : Theory L} (h : M↓[L] ⊧* U) (ss : T ⊆ U) : M↓[L] ⊧* T :=
  Semantics.ModelsSet.of_subset h ss

lemma models_of_le {T₁ T₂ : Theory L} (h : M↓[L] ⊧* T₂) (le : T₁ ⊆ T₂) : M↓[L] ⊧* T₁ :=
  Semantics.ModelsSet.of_subset h le

instance models_theory_sup (T₁ T₂ : Theory L) [M↓[L] ⊧* T₁] [M↓[L] ⊧* T₂] : M↓[L] ⊧* T₁ ∪ T₂ := by
  simp only [Semantics.ModelsSet.union_iff]
  constructor
  · infer_instance
  · infer_instance

lemma models_of_mem_theory {T : Theory L} [h : M↓[L] ⊧* T] (hf : φ ∈ T) : M↓[L] ⊧ φ :=
  h.models _ hf

end theory

namespace Tarski.Structure

variable (L)

abbrev theory (M : Type*) [Nonempty M] [s : Tarski.Structure L M] : Theory L :=
  Semantics.theory s.toStruc

variable {L} {M : Type v} [Nonempty M] [s : Tarski.Structure L M]

@[simp] lemma mem_theory_iff {σ} : σ ∈ theory L M ↔ M↓[L] ⊧ σ := by rfl

lemma subset_of_models : T ⊆ theory L M ↔ M↓[L] ⊧* T :=
  ⟨fun h ↦ ⟨fun _ hσ ↦ h hσ⟩, fun h _ hσ ↦ h.models_set hσ⟩

lemma theory_satisfiable : Semantics.Satisfiable (Tarski.Struc.{v} L) (theory L M) :=
  ⟨s.toStruc, by simp⟩

end Tarski.Structure

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.LK.Soundness (from Vendor/Foundation/FirstOrder/LK/Soundness.lean) -/
section

/-! # Soundness theorem for first-order classical logic -/

namespace FFL.FirstOrder

universe u v

open Semiformula

variable {L : Language}

namespace LK.Derivation

lemma sound {M : Type*} [s : Tarski.Structure L M] [Nonempty M] (f : ℕ → M) {Γ : LK.Sequent L} :
    (LK.Derivation (Γ)) → ∃ φ ∈ Γ, φ.Evalf f
  | identity r v => by
    by_cases h : s.rel r (Semiterm.val ![] f ∘ v)
    · exact ⟨rel r v, by simp, h⟩
    · exact ⟨nrel r v, by simp, h⟩
  | verum => ⟨⊤, by simp⟩
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d => by
    rcases sound f d with ⟨r, hr, hhr⟩
    rcases Multiset.mem_add.mp hr with hr | hr
    · exact ⟨r, by simp [hr], hhr⟩
    · rcases Multiset.mem_add.mp hr with hr | hr
      · have : r = φ := by simpa using hr
        subst r
        exact ⟨φ ⋎ ψ, by simp, by simp [hhr]⟩
      · have : r = ψ := by simpa using hr
        subst r
        exact ⟨φ ⋎ ψ, by simp, by simp [hhr]⟩
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => by
    have : (∃ r ∈ Γ, Evalf f r) ∨ Evalf f φ := by simpa using sound f dp
    rcases this with (⟨r, hr, hhr⟩ | hp)
    · exact ⟨r, by simp [hr], hhr⟩
    · have : (∃ r ∈ Γ, Evalf f r) ∨ Evalf f ψ := by simpa using sound f dq
      rcases this with (⟨r, hr, hhr⟩ | hq)
      · exact ⟨r, by simp [hr], hhr⟩
      · exact ⟨φ ⋏ ψ, by simp, by simp [hp, hq]⟩
  | all (Γ := Γ) (φ := φ) d => by
    have : (∃ ψ ∈ Γ, Evalf f ψ) ∨ ∀ a : M, Eval ![a] f φ := by
      simpa [Rewriting.shifts, Matrix.vecConsLast_vecEmpty, forall_or_left]
        using fun a : M ↦ sound (a :>ₙ f) d
    rcases this with (⟨ψ, hq, hhq⟩ | hp)
    · exact ⟨ψ, by simp [hq], hhq⟩
    · exact ⟨∀¹ φ, by simp, hp⟩
  | exs (Γ := Γ) (φ := φ) (t := t) d => by
    have : (∃ φ ∈ Γ, Evalf f φ) ∨ Eval ![t.val ![] f] f φ := by
      simpa [eval_substs, Matrix.constant_eq_singleton] using sound f d
    rcases this with (⟨ψ, hq, hhq⟩ | hp)
    · exact ⟨ψ, by simp [hq], hhq⟩
    · exact ⟨∃¹ φ, by simp, t.val ![] f, hp⟩
  | contraction d => by simpa using sound f d
  | weakening d => by
    obtain ⟨φ, hp, h⟩ := sound f d;
    exact ⟨φ, Multiset.mem_add.mpr (.inl hp), h⟩;
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) d dn => by
    have h : (∃ ψ ∈ Γ, Evalf f ψ) ∨ Evalf f φ := by simpa using sound f d
    have hn : (∃ ψ ∈ Δ, Evalf f ψ) ∨ ¬Evalf f φ := by simpa using sound f dn
    rcases h with (⟨ψ, h, hq⟩ | h)
    · exact ⟨ψ, by simp [h], hq⟩
    · rcases hn with (⟨ψ, hn, hq⟩ | hn)
      · exact ⟨ψ, by simp [hn], hq⟩
      · contradiction

@[simp] lemma nil_empty : IsEmpty ((LK.Derivation ((0 : LK.Sequent L)))) := by
  refine ⟨fun b ↦ ?_⟩
  simpa using sound (fun _ ↦ ()) b

end LK.Derivation

theorem LK.Proof.sound {M : Type*} [s : Tarski.Structure L M] [Nonempty M] {φ : Proposition L}
    (f : ℕ → M) :
    𝐋𝐊¹ ⊢ φ → φ.Evalf f := fun ⟨b⟩ ↦ by simpa using LK.Derivation.sound f b

variable {T U : Theory L}

namespace Theory

theorem Proof.sound_proposition {M : Type*} [s : Tarski.Structure L M] [Nonempty M]
    {φ : Sentence L} :
    T ⊢ φ → M↓[L] ⊧* T → φ.Realize M := fun b H ↦ by
  rcases Proof.provable_iff.mp b with ⟨Γ, hΓ, ⟨b⟩⟩
  let f : ℕ → M := fun _ ↦ Nonempty.some inferInstance
  have : φ.Realize M ∨ ∃ ψ, ∼ψ ∈ LK.Sequent.embed Γ ∧ ψ.Evalf f := by simpa using b.sound f
  rcases this with (h | ⟨ψ, hψ, h⟩)
  · assumption
  · have : ∃ χ : Sentence L, ∼χ ∈ Γ ∧ ↑χ = ψ := by
      have : ∃ χ ∈ Γ, χ = ∼ψ := by simpa [LK.Sequent.embed] using hψ
      rcases this with ⟨χ, hχ, e⟩
      refine ⟨∼χ, by simpa using hχ, by simp [e]⟩
    rcases this with ⟨χ, hχ, rfl⟩
    have : χ.Realize M := by simpa using h
    have : ¬χ.Realize M := by
      simpa [models_iff] using H.models _ (hΓ _ hχ)
    contradiction

/-- Soundness theorem for first-order logic. -/
theorem Proof.sound {φ : Sentence L} :
    T ⊢ φ → T ⊨[Tarski.Struc.{v, u} L] φ := fun b s hS ↦ by
  simpa [struc_models_iff_models (s := s), models_iff]
    using Proof.sound_proposition b hS

theorem Proof.sound_small {φ : Sentence L} : T ⊢ φ → T ⊨ φ := Proof.sound

instance (T : Theory L) : Sound T (Semantics.models (Tarski.Struc.{v, u} L) T) :=
  ⟨Theory.Proof.sound⟩

lemma consistent_of_satisfiable (h : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) :
    Entailment.Consistent T :=
  Sound.consistent_of_satisfiable h

end Theory

section model

variable (T) (M : Type*) [Nonempty M] [Tarski.Structure L M]

lemma consistent_of_model [hM : M↓[L] ⊧* T] :
    Entailment.Consistent T := Theory.consistent_of_satisfiable ⟨M↓[L], hM⟩

variable {M}

lemma unprovable_of_countermodel [hM : M↓[L] ⊧* T] {φ} : M↓[L] ⊭ φ → T ⊬ φ := by
  contrapose!; intro h
  exact Theory.Proof.sound h hM

variable {T}

lemma models_of_provable (hT : M↓[L] ⊧* T) {φ : Sentence L} (h : T ⊢ φ) :
    M↓[L] ⊧ φ := consequence_iff.mp (Theory.Proof.sound h) M inferInstance

lemma models_of_subtheory [T ⪯ U] : M↓[L] ⊧* U → M↓[L] ⊧* T :=
  fun hM ↦ ⟨fun _ hφ ↦ Theory.Proof.sound (Entailment.WeakerThan.pbl (Entailment.by_axm hφ)) hM⟩

end model

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.Logic.ForcingRelation (from Vendor/Foundation/Logic/ForcingRelation.lean) -/


/-! # Forcing relation -/

section

namespace FFL

class ForcingRelation (W : Type*) (F : outParam Type*) where
  Forces : W → F → Prop

infix:45 " ⊩ " => ForcingRelation.Forces

class ForcingExists (W : Type*) (α : outParam Type*) where
  Forces : W → α → Prop

infix:45 " ⊩↓ " => ForcingExists.Forces

namespace ForcingRelation

variable {W : Type*} {F : Type*} [ForcingRelation W F] [LogicalConnective F] [LogicalNeutral F]

abbrev NotForces (w : W) (φ : F) : Prop := ¬w ⊩ φ

infix:45 " ⊮ " => NotForces

variable (W)

class BasicSemantics where
  verum (w : W) : w ⊩ ⊤
  and {φ ψ : F} (w : W) : w ⊩ φ ⋏ ψ ↔ w ⊩ φ ∧ w ⊩ ψ
  or {φ ψ : F} (w : W) : w ⊩ φ ⋎ ψ ↔ w ⊩ φ ∨ w ⊩ ψ

class Monotone (R : outParam (W → W → Prop)) where
  monotone {φ : F} {w : W} : w ⊩ φ → ∀ v, R w v → v ⊩ φ

class IntKripke (R : outParam (W → W → Prop)) extends BasicSemantics W, Monotone W R where
  imply {φ ψ : F} (w : W) : w ⊩ φ 🡒 ψ ↔ (∀ v, R w v → v ⊩ φ → v ⊩ ψ)
  falsum (w : W) : ¬w ⊩ ⊥
  not {φ : F} (w : W) : w ⊩ ∼φ ↔ (∀ v, R w v → ¬v ⊩ φ)

variable {W} {φ ψ : F}

attribute [simp, grind .]
  BasicSemantics.verum BasicSemantics.and
  BasicSemantics.or
  IntKripke.falsum

attribute [grind .]
  IntKripke.imply
  IntKripke.not

@[simp, grind =]
lemma iff (w : W) (R : W → W → Prop) [IntKripke W R] :
    w ⊩ (φ 🡘 ψ) ↔ (∀ v, R w v → (v ⊩ φ ↔ v ⊩ ψ)) := by
  simp [LogicalConnective.iff, IntKripke.imply]; grind

variable (W)

abbrev AllForces (φ : F) : Prop := ∀ w : W, w ⊩ φ

infix:45 " ∀⊩ " => AllForces

abbrev AllForcesSet {S : Type*} (s : S) [AdjunctiveSet F S] : Prop := ∀ φ ∈ s, W ∀⊩ φ

infix:45 " ∀⊩* " => AllForcesSet

variable {W}

namespace AllForces

@[simp] lemma verum [BasicSemantics W] : W ∀⊩ ⊤ := fun _ ↦ by simp

@[simp] lemma and [BasicSemantics W] : W ∀⊩ φ ⋏ ψ ↔ W ∀⊩ φ ∧ W ∀⊩ ψ := by
  simp [AllForces]; grind

end AllForces

end ForcingRelation

/-! ### Forcing relation for classical logic -/

class WeakForcingRelation (ℙ : Type*) (F : outParam Type*) where
  WeaklyForces : ℙ → F → Prop

infix:45 " ⊩ᶜ " => WeakForcingRelation.WeaklyForces

namespace WeakForcingRelation

variable {ℙ : Type*} {F : Type*} [WeakForcingRelation ℙ F] [LogicalConnective F] [LogicalNeutral F]

abbrev NotForces (p : ℙ) (φ : F) : Prop := ¬p ⊩ᶜ φ

infix:45 " ⊮ᶜ " => NotForces

variable (ℙ)

class BasicSemantics where
  verum (p : ℙ) : p ⊩ᶜ ⊤
  falsum (p : ℙ) : ¬p ⊩ᶜ ⊥
  and {φ ψ : F} (p : ℙ) : p ⊩ᶜ φ ⋏ ψ ↔ p ⊩ᶜ φ ∧ p ⊩ᶜ ψ

class ClassicalKripke (R : outParam (ℙ → ℙ → Prop)) extends BasicSemantics ℙ where
  or {φ ψ : F} (p : ℙ) : p ⊩ᶜ φ ⋎ ψ ↔ ∀ q, R p q → ∃ x, R q x ∧ (x ⊩ᶜ φ ∨ x ⊩ᶜ ψ)
  not {φ : F} (p : ℙ) : p ⊩ᶜ ∼φ ↔ (∀ q, R p q → ¬q ⊩ᶜ φ)
  imply {φ ψ : F} (p : ℙ) : p ⊩ᶜ φ 🡒 ψ ↔ (∀ q, R p q → q ⊩ᶜ φ → q ⊩ᶜ ψ)
  monotone {φ : F} {p : ℙ} : p ⊩ᶜ φ → ∀ q, R p q → q ⊩ᶜ φ
  generic {φ : F} {p : ℙ} : (∀ q, R p q → ∃ r, R q r ∧ r ⊩ᶜ φ) → p ⊩ᶜ φ

variable {ℙ} {φ ψ : F}

attribute [simp, grind .]
  BasicSemantics.verum BasicSemantics.falsum BasicSemantics.and
  ClassicalKripke.or ClassicalKripke.imply ClassicalKripke.not

variable (ℙ)

abbrev AllForces (φ : F) : Prop := ∀ p : ℙ, p ⊩ᶜ φ

infix:45 " ∀⊩ᶜ " => AllForces

abbrev AllForcesSet {S : Type*} (s : S) [AdjunctiveSet F S] : Prop := ∀ φ ∈ s, ℙ ∀⊩ᶜ φ

infix:45 " ∀⊩ᶜ* " => AllForcesSet

variable {ℙ} {φ ψ : F}

namespace AllForces

@[simp] lemma verum [BasicSemantics ℙ] : ℙ ∀⊩ᶜ ⊤ := fun _ ↦ by simp

@[simp] lemma falsum [BasicSemantics ℙ] [Nonempty ℙ] : ¬ℙ ∀⊩ᶜ ⊥ :=
  fun h ↦ by simpa using h (Classical.choice inferInstance)

@[simp] lemma and [BasicSemantics ℙ] : ℙ ∀⊩ᶜ φ ⋏ ψ ↔ ℙ ∀⊩ᶜ φ ∧ ℙ ∀⊩ᶜ ψ := by
  simp [AllForces]; grind

/-
@[simp] lemma or [ClassicalKripke ℙ R] : ℙ ∀⊩ᶜ φ ⋎ ψ ↔ ℙ ∀⊩ᶜ φ ∨ ℙ ∀⊩ᶜ ψ := by
  simp [AllForces]
  constructor
  · intro h
    by_contra! C
    rcases C with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
-/

end AllForces


end WeakForcingRelation

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.LK.Completeness.CanonicalModel (from Vendor/Foundation/FirstOrder/LK/Completeness/CanonicalModel.lean) -/


/-!
# Canonical model for classical first-order logic

Main reference: Jeremy Avigad, Algebraic proofs of cut elimination [Avi01]
 -/

section

namespace FFL.FirstOrder.LK.Derivation.Canonical

open scoped FFL.FirstOrder.Derivation.Canonical

variable {L : Language}

variable (L)

def ConsistentSequent := {Γ : LK.Sequent L // IsEmpty ((LK.Derivation (∼Γ)))}

variable {L}

local notation "ℙ" => ConsistentSequent L

namespace ConsistentSequent

instance : Preorder ℙ where
  le q p := Nonempty (q.val ≼ p.val)
  le_refl p := ⟨StrongerThan.refl p.val⟩
  le_trans _ _ _ hqp hrq := ⟨hqp.some.trans hrq.some⟩

def nil : ℙ := ⟨0, by simp⟩

instance : OrderTop ℙ where
  top := nil
  le_top := by
    classical
    rintro ⟨Γ, hΓ⟩
    exact ⟨StrongerThan.ofSubset default default <| by simp [nil]⟩

def ofUnprovable (φ : Proposition L) (h : 𝐋𝐊¹ ⊬ ∼φ) : ℙ := by
  classical
  exact ⟨(Multiset.atom (φ)), by simpa [LK.Proof.unprovable_def] using h⟩

end ConsistentSequent

abbrev IsForced (p : ℙ) (φ : Propositionᵢ L) := Nonempty (Forces p.val φ)

instance : ForcingRelation ℙ (Propositionᵢ L) := ⟨IsForced⟩

instance : WeakForcingRelation ℙ (Proposition L) := ⟨fun p φ ↦ p ⊩ φᴺ⟩

namespace IsForced

variable {φ : Semipropositionᵢ L 1} {t : SyntacticTerm L}

@[simp] lemma rel {p : ℙ} {k} {R : L.Rel k} {v} :
    p ⊩ .rel R v ↔ Nonempty ((LK.Derivation (∼p.val + (Multiset.atom (.rel R v))))) := by
  classical
  constructor
  · rintro ⟨b⟩
    have ⟨d, hd⟩ := b.relEquiv
    exact ⟨d⟩
  · rintro ⟨d⟩
    let ⟨b, hb⟩ := hauptsatz d
    exact ⟨Forces.relEquiv.symm ⟨b, hb⟩⟩

@[simp] lemma fal {p : ℙ} : p ⊩ ∀¹ φ ↔ ∀ t, p ⊩ (φ ⇜ ![t]) := by
  constructor
  · rintro ⟨b⟩ t
    exact ⟨b.allEquiv t⟩
  · rintro h
    exact ⟨Forces.allEquiv.symm fun t ↦ (h t).some⟩

@[simp] lemma and {p : ℙ} {φ ψ : Propositionᵢ L} : p ⊩ φ ⋏ ψ ↔ p ⊩ φ ∧ p ⊩ ψ := by
  constructor
  · rintro ⟨b⟩
    have ⟨bφ, bψ⟩ := b.andEquiv
    exact ⟨⟨bφ⟩, ⟨bψ⟩⟩
  · rintro ⟨⟨bφ⟩, ⟨bψ⟩⟩
    exact ⟨Forces.andEquiv.symm ⟨bφ, bψ⟩⟩

@[simp] lemma or {p : ℙ} {φ ψ : Propositionᵢ L} : p ⊩ φ ⋎ ψ ↔ p ⊩ φ ∨ p ⊩ ψ := by
  constructor
  · rintro ⟨b⟩
    have b' := b.orEquiv
    exact b'.rec (fun bφ ↦ .inl ⟨bφ⟩) (fun bψ ↦ .inr ⟨bψ⟩)
  · rintro (⟨⟨hφ⟩⟩ | ⟨⟨hψ⟩⟩)
    · exact ⟨Forces.orEquiv.symm <| .inl hφ⟩
    · exact ⟨Forces.orEquiv.symm <| .inr hψ⟩

@[simp] lemma not_falsum (p : ℙ) : ¬p ⊩ ⊥ := by
  rintro ⟨b⟩
  have ⟨d, hd⟩ := b.falsumEquiv
  exact p.prop.false d

lemma imply {p : ℙ} {φ ψ : Propositionᵢ L} : p ⊩ φ 🡒 ψ ↔ (∀ q ≤ p, q ⊩ φ → q ⊩ ψ) := by
  classical
  constructor
  · rintro ⟨b⟩ q ⟨sqp⟩ ⟨bφ⟩
    exact ⟨b.implyEquiv _ sqp bφ⟩
  · rintro h
    refine ⟨Forces.implyEquiv.symm fun q sqp hφ ↦ ?_⟩
    by_cases hq : IsEmpty ((LK.Derivation (∼q)))
    · exact (h ⟨q, hq⟩ ⟨sqp⟩ ⟨hφ⟩).some
    · have : Nonempty ((LK.Derivation (∼q))) := by simpa using hq
      have d : (LK.Derivation (∼q)):= this.some
      let ⟨b, hb⟩ := hauptsatz d
      exact (Forces.falsumEquiv.symm ⟨b, hb⟩).explosion ψ

lemma not {p : ℙ} {φ : Propositionᵢ L} : p ⊩ ∼φ ↔ (∀ q ≤ p, ¬q ⊩ φ) := by
  simp [Semiformulaᵢ.neg_def, imply]

@[simp] lemma exs {p : ℙ} : p ⊩ ∃¹ φ ↔ ∃ t, p ⊩ (φ ⇜ ![t]) := by
  constructor
  · rintro ⟨b⟩
    have ⟨t, f⟩ := b.exsEquiv
    exact ⟨t, ⟨f⟩⟩
  · rintro ⟨t, h⟩
    exact ⟨Forces.exsEquiv.symm ⟨t, h.some⟩⟩

lemma monotone {p q : ℙ} (hqp : q ≤ p) {φ : Propositionᵢ L} (hφ : p ⊩ φ) : q ⊩ φ :=
  ⟨Forces.monotone hqp.some hφ.some⟩

instance : ForcingRelation.IntKripke ℙ (· ≥ ·) where
  verum _ := ⟨Forces.implyEquiv.symm fun _ _ d ↦ d⟩
  falsum _ := by simp
  and _ := and
  or _ := or
  imply _ := imply
  not _ := not
  monotone hφ _ hpq := hφ.monotone hpq

lemma sound [L.DecidableEq] {φ : Propositionᵢ L} : 𝐋𝐉¹ ⊢ φ → ℙ ∀⊩ φ := by
  rintro ⟨d⟩ p; exact ⟨Forces.ljSound d p.val default⟩

end IsForced

namespace IsWeaklyForced

open IsForced

variable {φ : Semiproposition L 1} {t : SyntacticTerm L}

lemma iff_isForced {φ : Proposition L} {p : ℙ} : p ⊩ᶜ φ ↔ p ⊩ φᴺ := by rfl

lemma dn_neg_iff {φ : Proposition L} {p : ℙ} : p ⊩ᶜ ∼φ ↔ p ⊩ ∼φᴺ := by
  let : L.DecidableEq := ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
  have e := LJ.Derivation.negDoubleNegation φ
  constructor
  · rintro ⟨h⟩
    exact ⟨Forces.sound e.2 p.val default fun ψ hψ ↦ h.cast (Multiset.mem_atom_iff.mp hψ).symm⟩
  · rintro ⟨h⟩
    exact ⟨Forces.sound e.1 p.val default fun ψ hψ ↦ h.cast (Multiset.mem_atom_iff.mp hψ).symm⟩

@[simp] lemma verum (p : ℙ) : p ⊩ᶜ ⊤ := by simp [iff_isForced, IsForced.not]

@[simp] lemma falsum (p : ℙ) : ¬p ⊩ᶜ ⊥ := by simp [iff_isForced]

@[simp] lemma not {φ : Proposition L} {p : ℙ} : p ⊩ᶜ ∼φ ↔ ∀ q ≤ p, ¬q ⊩ᶜ φ := by
  simp [IsForced.not, dn_neg_iff,]; rfl

@[simp] lemma and {φ ψ : Proposition L} {p : ℙ} : p ⊩ᶜ φ ⋏ ψ ↔ p ⊩ᶜ φ ∧ p ⊩ᶜ ψ := by
  simp [iff_isForced, ]

@[simp] lemma or {φ ψ : Proposition L} {p : ℙ} :
    p ⊩ᶜ φ ⋎ ψ ↔ ∀ q ≤ p, ∃ r ≤ q, r ⊩ᶜ φ ∨ r ⊩ᶜ ψ := by
  simp [iff_isForced, IsForced.not, ]; grind

@[simp] lemma all {p : ℙ} : p ⊩ᶜ ∀¹ φ ↔ ∀ t, p ⊩ᶜ (φ ⇜ ![t]) := by
  simp [iff_isForced, Semiformula.subst_doubleNegation]

@[simp] lemma exs {p : ℙ} :
    p ⊩ᶜ ∃¹ φ ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ t, r ⊩ᶜ (φ ⇜ ![t]) := by
  simp [iff_isForced, IsForced.not, Semiformula.subst_doubleNegation]; grind

lemma monotone {φ : Proposition L} {p q : ℙ} (h : q ≤ p) : p ⊩ᶜ φ → q ⊩ᶜ φ := IsForced.monotone h

lemma gnericity {φ : Proposition L} {p : ℙ} : p ⊩ᶜ φ ↔ ∀ q ≤ p, ∃ r ≤ q, r ⊩ᶜ φ := calc
  p ⊩ᶜ φ ↔ p ⊩ᶜ ∼∼φ := by simp
  _      ↔ ∀ q ≤ p, ∃ r ≤ q, r ⊩ᶜ φ := by rw [not]; simp [not]

lemma complete {φ : Proposition L} : ℙ ∀⊩ᶜ φ ↔ 𝐋𝐊¹ ⊢ φ := by
  classical
  constructor
  · intro h
    by_contra b
    let p : ℙ := ⟨(Multiset.atom (∼φ)), ⟨fun bφ ↦ b ⟨by simpa using! bφ⟩⟩⟩
    have hp : p ⊩ φᴺ := h p
    have hn : p ⊩ᶜ ∼φ := ⟨Forces.refl (∼φ)⟩
    have : ∀ q ≤ p, ¬q ⊩ φᴺ := by simpa [not] using! hn
    have : ¬p ⊩ φᴺ := this p (by simp)
    contradiction
  · intro b
    let : L.DecidableEq := ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
    exact IsForced.sound <| Provable.gödel_gentzen b

protected lemma refl (φ : Proposition L) (h : 𝐋𝐊¹ ⊬ ∼φ) :
    ConsistentSequent.ofUnprovable φ h ⊩ᶜ φ := by classical exact ⟨Forces.refl φ⟩

end IsWeaklyForced

end Canonical

end FFL.FirstOrder.LK.Derivation
end

section
/-! unit: Foundation.FirstOrder.LK.Completeness.CountableSublanguage (from Vendor/Foundation/FirstOrder/LK/Completeness/CountableSublanguage.lean) -/


section
set_option autoImplicit true
namespace FFL

namespace FirstOrder

universe u

variable {L : Language.{u}}

/-! ### Finite sublanguage -/

namespace Language

def sublanguage (L : Language) (pFunc : ∀ k, L.Func k → Prop) (pRel : ∀ k, L.Rel k → Prop) :
    Language where
  Func k := Subtype (pFunc k)
  Rel k := Subtype (pRel k)

section sublanguage

variable (L)

variable {pf : (k : ℕ) → L.Func k → Prop} {pr : (k : ℕ) → L.Rel k → Prop}

def unsub : sublanguage L pf pr →ᵥ L where
  func := Subtype.val
  rel  := Subtype.val

@[simp] lemma unsub_onFunc :
    L.unsub.func φ = φ.val := rfl

@[simp] lemma unsub_onRel :
    L.unsub.rel φ = φ.val := rfl

end sublanguage

end Language

namespace Semiterm

open Language
variable [∀ k, DecidableEq (L.Func k)]

def symbols : Semiterm L ξ n → Finset (Σ k, L.Func k)
  |       #_ => ∅
  |       &_ => ∅
  | func f v => insert ⟨_, f⟩ (Finset.biUnion Finset.univ (fun i ↦ symbols (v i)))

@[simp] lemma lang_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    ⟨k, f⟩ ∈ (func f v).symbols := by simp [symbols]

lemma lang_func_ss {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).symbols ⊆ (func f v).symbols := by
  intros x; simp [symbols]; grind

def toSublanguage (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) : ∀ t : Semiterm L ξ n,
    (∀ k f, ⟨k, f⟩ ∈ t.symbols → pf k f) → Semiterm (sublanguage L pf pr) ξ n
  |                    #x, _ => #x
  |                    &x, _ => &x
  | func (arity := k) f v, h => func ⟨f, h k f (by simp)⟩
      (fun i ↦ toSublanguage pf pr (v i) (fun k' f' h' => h k' f' (lang_func_ss f v i h')))

@[simp] lemma lMap_toSublanguage (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop)
  (t : Semiterm L ξ n) (h : ∀ k f, ⟨k, f⟩ ∈ t.symbols → pf k f) :
    (t.toSublanguage pf pr h).lMap L.unsub = t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f v ih => exact congrArg (Semiterm.func f) (funext fun i ↦ ih i _)

end Semiterm

namespace Semiformula

variable [L.DecidableEq]

noncomputable def functionSymbols {n} : Semiformula L ξ n → Finset (Σ k, L.Func k)
  | rel  _ v => Finset.biUnion Finset.univ fun i ↦ (v i).symbols
  | nrel _ v => Finset.biUnion Finset.univ fun i ↦ (v i).symbols
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => functionSymbols φ ∪ functionSymbols ψ
  |    φ ⋎ ψ => functionSymbols φ ∪ functionSymbols ψ
  |     ∀¹ φ => functionSymbols φ
  |     ∃¹ φ => functionSymbols φ

noncomputable def relationSymbols {n} : Semiformula L ξ n → Finset (Σ k, L.Rel k)
  | rel  r _ => {⟨_, r⟩}
  | nrel r _ => {⟨_, r⟩}
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => relationSymbols φ ∪ relationSymbols ψ
  |    φ ⋎ ψ => relationSymbols φ ∪ relationSymbols ψ
  |     ∀¹ φ => relationSymbols φ
  |     ∃¹ φ => relationSymbols φ

lemma functionSymbols_rel_ss {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).symbols ⊆ (rel r v).functionSymbols := by
  intros x
  simp only [functionSymbols, Finset.mem_biUnion, Finset.mem_univ, true_and]
  intros h; exact ⟨i, h⟩

def toSublanguage (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) {n} :
    (φ : Semiformula L ξ n) →
    (∀ k f, ⟨k, f⟩ ∈ φ.functionSymbols → pf k f) →
    (∀ k r, ⟨k, r⟩ ∈ φ.relationSymbols → pr k r) →
    Semiformula (L.sublanguage pf pr) ξ n
  |  rel r v, hf, hr =>
      rel ⟨r, hr _ r (by simp [relationSymbols])⟩
        fun i ↦ (v i).toSublanguage pf pr fun k f h ↦ hf k f (functionSymbols_rel_ss r v i h)
  | nrel r v, hf, hr =>
      nrel ⟨r, hr _ r (by simp [relationSymbols])⟩
        fun i ↦ (v i).toSublanguage pf pr fun k f h ↦ hf k f (functionSymbols_rel_ss r v i h)
  |        ⊤,  _,  _ => ⊤
  |        ⊥,  _,  _ => ⊥
  |    φ ⋏ ψ,  hf, hr =>
      toSublanguage pf pr φ (fun k f h ↦ hf k f (Finset.mem_union_left _ h))
          (fun k r h ↦ hr k r (Finset.mem_union_left _ h)) ⋏
      toSublanguage pf pr ψ (fun k f h ↦ hf k f (Finset.mem_union_right _ h))
          (fun k r h ↦ hr k r (Finset.mem_union_right _ h))
  |    φ ⋎ ψ, hf, hr =>
      toSublanguage pf pr φ (fun k f h ↦ hf k f (Finset.mem_union_left _ h))
          (fun k r h ↦ hr k r (Finset.mem_union_left _ h)) ⋎
      toSublanguage pf pr ψ (fun k f h ↦ hf k f (Finset.mem_union_right _ h))
          (fun k r h ↦ hr k r (Finset.mem_union_right _ h))
  |     ∀¹ φ, hf, hr => ∀¹ toSublanguage pf pr φ hf hr
  |     ∃¹ φ, hf, hr => ∃¹ toSublanguage pf pr φ hf hr

@[simp] lemma lMap_toSublanguage
  (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) {n} (φ : Semiformula L ξ n)
  (hf : ∀ k f, ⟨k, f⟩ ∈ φ.functionSymbols → pf k f)
  (hr : ∀ k r, ⟨k, r⟩ ∈ φ.relationSymbols → pr k r) :
    lMap L.unsub (φ.toSublanguage pf pr hf hr) = φ := by
  induction φ using rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r v =>
    exact congrArg (Semiformula.rel r) (funext fun i ↦ Semiterm.lMap_toSublanguage _ _ _ _)
  | hnrel r v =>
    exact congrArg (Semiformula.nrel r) (funext fun i ↦ Semiterm.lMap_toSublanguage _ _ _ _)
  | hand φ ψ ihφ ihψ => simp [*, toSublanguage]
  | hor φ ψ ihφ ihψ => simp [*, toSublanguage]
  | hall φ ih => exact congrArg Semiformula.all (ih hf hr)
  | hexs φ ih => exact congrArg Semiformula.exs (ih hf hr)

variable (φ : Semiformula L ξ n)

/-- A language consists of the function and relation symbols appearing in a given finite set of
formulas. -/
abbrev sublanguage : Language :=
  Language.sublanguage L (fun k f ↦ ⟨k, f⟩ ∈ φ.functionSymbols)
    (fun k r ↦ ⟨k, r⟩ ∈ φ.relationSymbols)

noncomputable instance (k) : Fintype (φ.sublanguage.Func k) :=
  Fintype.subtype
    (φ.functionSymbols.preimage (⟨k, ·⟩) (Set.injOn_of_injective sigma_mk_injective)) (by simp)

noncomputable instance (k) : Fintype (φ.sublanguage.Rel k) :=
  Fintype.subtype
    (φ.relationSymbols.preimage (⟨k, ·⟩) (Set.injOn_of_injective sigma_mk_injective)) (by simp)

noncomputable instance : φ.sublanguage.Encodable where
  func _ := Fintype.toEncodable _
  rel  _ := Fintype.toEncodable _

def toSubLanguageSelf (φ : Semiformula L ξ n) : Semiformula φ.sublanguage ξ n :=
  φ.toSublanguage _ _ (fun _ _ ↦ id) (fun _ _ ↦ id)

@[simp] lemma lMap_toSubLanguage {φ : Semiformula L ξ n} :
    φ.toSubLanguageSelf.lMap L.unsub = φ :=
  lMap_toSublanguage _ _ _ _ _

end Semiformula

/-! ### Tarski.Structure induced by an injective language homomorphism -/

namespace Language

class Hom.Injective (Φ : L₁ →ᵥ L₂) : Prop where
  func : ∀ k, Function.Injective (Φ.func : L₁.Func k → L₂.Func k)
  rel  : ∀ k, Function.Injective (Φ.rel  : L₁.Rel k → L₂.Rel k)

instance unsub_injective (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) :
    (L.unsub : L.sublanguage pf pr →ᵥ L).Injective :=
  ⟨fun _ ↦ Subtype.val_injective, fun _ ↦ Subtype.val_injective⟩

end Language

namespace Tarski.Structure

noncomputable abbrev extendStructure (Φ : L₁ →ᵥ L₂) {M : Type*} [Nonempty M]
    (s : Tarski.Structure L₁ M) : Tarski.Structure L₂ M where
  func {k} f₂ v := Classical.epsilon (∃ f₁ : L₁.Func k, Φ.func f₁ = f₂ ∧ · = s.func f₁ v)
  rel {k} r₂ v := ∃ r₁ : L₁.Rel k, Φ.rel r₁ = r₂ ∧ s.rel r₁ v

namespace extendStructure

variable {M : Type*} [Nonempty M] (s₁ : Tarski.Structure L₁ M)

protected lemma func
    (Φ : L₁ →ᵥ L₂) [hΦ : Φ.Injective]
    (f₁ : L₁.Func k) (v : Fin k → M) :
    (s₁.extendStructure Φ).func (Φ.func f₁) v = s₁.func f₁ v := by
  have : ∃ y, ∃ f₁' : L₁.Func k, Φ.func f₁' = Φ.func f₁ ∧ y = s₁.func f₁' v :=
    ⟨s₁.func f₁ v, f₁, rfl, rfl⟩
  rcases Classical.epsilon_spec this with ⟨f', f'eq, h⟩
  rcases hΦ.func k f'eq with rfl; exact h

protected lemma rel
    (Φ : L₁ →ᵥ L₂) [hΦ : Φ.Injective]
    (r₁ : L₁.Rel k) (v : Fin k → M) :
    (s₁.extendStructure Φ).rel (Φ.rel r₁) v ↔ s₁.rel r₁ v := by
  refine ⟨by intros h; rcases h with ⟨r₁', bv, h⟩; rcases hΦ.rel k bv with rfl; exact h,
    by intros h; refine ⟨r₁, rfl, h⟩⟩

lemma val_lMap
    (Φ : L₁ →ᵥ L₂) [Φ.Injective]
    (bv : Fin n → M) (fv : ξ → M)
    (t : Semiterm L₁ ξ n) :
    (t.lMap Φ).val (s := s₁.extendStructure Φ) bv fv = t.val bv fv := by
  induction t
  case func k f v ih =>
    simpa [ih, Function.comp_def] using extendStructure.func s₁ Φ f fun i ↦ (v i).val bv fv
  case _ => simp [*]
  case _ => simp [*]

open Semiformula

lemma eval_lMap (Φ : L₁ →ᵥ L₂) [Φ.Injective]
    (bv : Fin n → M) (fv : ξ → M)
    {φ : Semiformula L₁ ξ n} :
    (lMap Φ φ).Eval (s := s₁.extendStructure Φ) bv fv ↔ φ.Eval bv fv := by
  induction φ using Semiformula.rec'
  case hrel k r v =>
    simp only [Semiformula.lMap_rel, eval_rel, val_lMap s₁ Φ bv fv, Function.comp_def]
    exact extendStructure.rel s₁ Φ r (fun i ↦ (v i).val bv fv)
  case hnrel k r v =>
    simp only [lMap_nrel, eval_nrel, val_lMap s₁ Φ bv fv, Function.comp_def]
    simpa [not_iff_not] using
      extendStructure.rel s₁ Φ r (fun i ↦ (v i).val bv fv)
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]

lemma models_lMap (Φ : L₁ →ᵥ L₂) [Φ.Injective] (φ : Sentence L₁) :
    (s₁.extendStructure Φ).toStruc ⊧ φ.lMap Φ ↔ s₁.toStruc ⊧ φ := by
  simp [Semantics.Models, eval_lMap s₁ Φ]

end extendStructure

end Tarski.Structure

section lMap

variable {L₁ : Language.{u}} {L₂ : Language.{u}}

lemma lMap_models_lMap_iff (Φ : L₁ →ᵥ L₂) [Φ.Injective] {T : Theory L₁} {φ : Sentence L₁} :
    T.lMap Φ ⊨ φ.lMap Φ ↔ T ⊨ φ := by
  constructor
  · intro h s₁ hs₁
    refine (Tarski.Structure.extendStructure.models_lMap s₁.struc Φ φ).mp <| h ?_
    suffices ∀ σ ∈ T, (Tarski.Structure.extendStructure Φ s₁.struc).toStruc ⊧ σ.lMap Φ by
      simpa [Semantics.modelsSet_iff, Theory.lMap, Semantics.models]
    intro σ hσ
    exact (Tarski.Structure.extendStructure.models_lMap s₁.struc Φ σ).mpr (hs₁.models _ hσ)
  · exact lMap_models_lMap

lemma satisfiable_lMap (Φ : L₁ →ᵥ L₂) [Φ.Injective] {T : Theory L₁} (s : Satisfiable T) :
    Satisfiable (T.lMap Φ) := by
  rcases s with ⟨⟨M, i, s⟩, hM⟩
  exact ⟨⟨M, i, s.extendStructure Φ⟩, by
    have : ∀ φ ∈ T, (Tarski.Structure.extendStructure Φ s).toStruc ⊧ φ.lMap Φ :=
      fun φ hφ ↦ (Tarski.Structure.extendStructure.models_lMap s Φ φ).mpr (hM.models _ hφ)
    simpa [Theory.lMap] using this⟩

end lMap

end FirstOrder

end FFL
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Operator (from Vendor/Foundation/FirstOrder/Syntax/Classical/Operator.lean) -/


section
set_option autoImplicit true

namespace FFL

namespace FirstOrder

variable {L : Language}

namespace Semiterm

structure Operator (L : Language) (n : ℕ) where
  term : ClosedSemiterm L n

abbrev Const (L : Language.{u}) := Operator L 0

def fn {k} (f : L.Func k) : Operator L k := ⟨Semiterm.func f (#·)⟩

namespace Operator

def equiv : Operator L n ≃ ClosedSemiterm L n where
  toFun := Operator.term
  invFun := Operator.mk
  left_inv := by intro _; simp
  right_inv := by intro _; simp

def operator {arity : ℕ} (o : Operator L arity) (v : Fin arity → Semiterm L ξ n) : Semiterm L ξ n :=
  Rew.subst v (Rew.emb o.term)

@[coe] abbrev const (c : Const L) : Semiterm L ξ n := c.operator ![]

instance : Coe (Const L) (Semiterm L ξ n) := ⟨Operator.const⟩

def comp (o : Operator L k) (w : Fin k → Operator L l) : Operator L l :=
  ⟨o.operator (fun x => (w x).term)⟩

@[simp] lemma operator_comp (o : Operator L k) (w : Fin k → Operator L l)
  (v : Fin l → Semiterm L ξ n) :
  (o.comp w).operator v = o.operator (fun x ↦ (w x).operator v) := by
    simp only [operator, comp, Rew.emb_eq_id, Rew.id_app, ← Rew.comp_app]; congr 1
    ext
    · simp [Rew.comp_app]
    · contradiction

def bvar (x : Fin n) : Operator L n := ⟨#x⟩

lemma operator_bvar (x : Fin k) (v : Fin k → Semiterm L ξ n) : (bvar x).operator v = v x := by
  simp [operator, bvar]

lemma bv_operator {k} (o : Operator L k) (v : Fin k → Semiterm L ξ (n + 1)) :
    (o.operator v).bv = .biUnion o.term.bv fun i ↦ (v i).bv  := by
  simp only [operator]
  generalize o.term = s
  induction s
  case bvar => simp
  case fvar => contradiction
  case func => simp [Rew.func, bv_func, Finset.biUnion_biUnion, *]

lemma positive_operator_iff {k} {o : Operator L k} {v : Fin k → Semiterm L ξ (n + 1)} :
    (o.operator v).Positive ↔ ∀ i ∈ o.term.bv, (v i).Positive := by
  simpa [Positive, bv_operator] using ⟨fun h i hi x hx ↦ h x i hi hx, fun h x i hi hx ↦ h i hi x hx⟩

@[simp] lemma positive_const (c : Const L) : (c : Semiterm L ξ (n + 1)).Positive := by
  simp [const, positive_operator_iff]

-- f.operator ![ ... f.operator ![f.operator ![z, t 0], t 1], ... ,t (n-1)]
def foldr (f : Operator L 2) (z : Operator L k) : List (Operator L k) → Operator L k
  | []      => z
  | o :: os => f.comp ![foldr f z os, o]

@[simp] lemma foldr_nil (f : Operator L 2) (z : Operator L k) : f.foldr z [] = z := rfl

@[simp] lemma operator_foldr_cons (f : Operator L 2) (z : Operator L k) (o : Operator L k)
  (os : List (Operator L k))
  (v : Fin k → Semiterm L ξ n) :
    (f.foldr z (o :: os)).operator v = f.operator ![(f.foldr z os).operator v, o.operator v] := by
  simp [foldr, operator_comp, Matrix.fun_eq_vec_two]

def iterr (f : Operator L 2) (z : Const L) : (n : ℕ) → Operator L n
  | 0     => z
  | _ + 1 => f.foldr (bvar 0) (List.ofFn fun x => bvar x.succ)

@[simp] lemma iterr_zero (f : Operator L 2) (z : Const L) : f.iterr z 0 = z := rfl

section numeral

protected class Zero (L : Language) where
  zero : Semiterm.Const L

protected class One (L : Language) where
  one : Semiterm.Const L

protected class Add (L : Language) where
  add : Semiterm.Operator L 2

protected class Mul (L : Language) where
  mul : Semiterm.Operator L 2

protected class Exp (L : Language) where
  exp : Semiterm.Operator L 1

protected class Sub (L : Language) where
  sub : Semiterm.Operator L 2

protected class Div (L : Language) where
  div : Semiterm.Operator L 2

protected class Star (L : Language) where
  star : Semiterm.Const L

class GödelNumber (L : Language) (α : Type*) where
  gödelNumber : α → Semiterm.Const L

notation "op(0)" => Zero.zero

notation "op(0)[" L "]" => Zero.zero (L := L)

notation "op(1)" => One.one

notation "op(1)[" L "]" => One.one (L := L)

notation "op(+)" => Add.add

notation "op(+)[" L "]" => Add.add (L := L)

notation "op(*)" => Mul.mul

notation "op(*)[" L "]" => Mul.mul (L := L)

instance [L.Zero] : Operator.Zero L := ⟨⟨Semiterm.func Language.Zero.zero ![]⟩⟩

instance [L.One] : Operator.One L := ⟨⟨Semiterm.func Language.One.one ![]⟩⟩

instance [L.Add] : Operator.Add L := ⟨⟨Semiterm.func Language.Add.add Semiterm.bvar⟩⟩

instance [L.Mul] : Operator.Mul L := ⟨⟨Semiterm.func Language.Mul.mul Semiterm.bvar⟩⟩

instance [L.Exp] : Operator.Exp L := ⟨⟨Semiterm.func Language.Exp.exp Semiterm.bvar⟩⟩

instance [L.Star] : Operator.Star L := ⟨⟨Semiterm.func Language.Star.star ![]⟩⟩

lemma Zero.term_eq [L.Zero] : (@Zero.zero L _).term = Semiterm.func Language.Zero.zero ![] := rfl

lemma One.term_eq [L.One] : (@One.one L _).term = Semiterm.func Language.One.one ![] := rfl

lemma Add.term_eq [L.Add] : (@Add.add L _).term = Semiterm.func Language.Add.add Semiterm.bvar :=
  rfl

lemma Mul.term_eq [L.Mul] : (@Mul.mul L _).term = Semiterm.func Language.Mul.mul Semiterm.bvar :=
  rfl

lemma Exp.term_eq [L.Exp] : (@Exp.exp L _).term = Semiterm.func Language.Exp.exp Semiterm.bvar :=
  rfl

lemma Star.term_eq [L.Star] : (@Star.star L _).term = Semiterm.func Language.Star.star ![] := rfl

open Language Semiterm

def numeral (L : Language) [Operator.Zero L] [Operator.One L] [Operator.Add L] : ℕ → Const L
  | 0     => Zero.zero
  | n + 1 => Add.add.foldr One.one (List.replicate n One.one)

variable [hz : Operator.Zero L] [ho : Operator.One L] [ha : Operator.Add L]

lemma numeral_zero : numeral L 0 = Zero.zero := by rfl

lemma numeral_one : numeral L 1 = One.one := by rfl

lemma numeral_succ (hz : z ≠ 0) :
    numeral L (z + 1) = Operator.Add.add.comp ![numeral L z, One.one] := by
  simp only [numeral]
  cases z with
  | zero => simp at hz
  | succ z => rfl

lemma numeral_add_two : numeral L (z + 2) = Operator.Add.add.comp ![numeral L (z + 1), One.one] :=
  numeral_succ (by simp)

protected abbrev encode (L : Language) [Operator.Zero L] [Operator.One L] [Operator.Add L]
    {α : Type*} [Encodable α] (a : α) : Semiterm.Const L :=
  Semiterm.Operator.numeral L (Encodable.encode a)

end numeral

@[simp] lemma Add.positive_iff [L.Add] (t u : Semiterm L ξ (n + 1)) :
    (add.operator ![t, u]).Positive ↔ t.Positive ∧ u.Positive := by
  simp [positive_operator_iff, Add.term_eq, bv_func]

@[simp] lemma Mul.positive_iff [L.Mul] (t u : Semiterm L ξ (n + 1)) :
    (mul.operator ![t, u]).Positive ↔ t.Positive ∧ u.Positive := by
  simp [positive_operator_iff, Mul.term_eq, bv_func]

@[simp] lemma Exp.positive_iff [L.Exp] (t : Semiterm L ξ (n + 1)) :
    (exp.operator ![t]).Positive ↔ t.Positive := by
  simp [positive_operator_iff, Exp.term_eq, bv_func]

section npow

def npow (L : Language) [Operator.One L] [Operator.Mul L] (n : ℕ) : Operator L 1 :=
  Operator.Mul.mul.foldr (One.one.comp ![]) (List.replicate n (bvar 0))

variable [Operator.One L] [Operator.Mul L]


lemma npow_zero : npow L 0 = One.one.comp ![] := rfl

lemma npow_succ : npow L (n + 1) = Operator.Mul.mul.comp ![npow L n, bvar 0] := rfl

end npow

@[simp] lemma npow_positive_iff [Operator.One L] [L.Mul] (t : Semiterm L ξ (n + 1)) (k : ℕ) :
    ((Operator.npow L k).operator ![t]).Positive ↔ k = 0 ∨ t.Positive := by
  cases k
  case zero =>
    simp [positive_operator_iff, operator_comp, npow_zero]
  case succ k n =>
    simp [positive_operator_iff, operator_comp, npow_succ, Mul.term_eq,
      bv_func, Fin.forall_fin_iff_zero_and_forall_succ, bvar]
    tauto

namespace GödelNumber

variable {α} [GödelNumber L α]

abbrev gödelNumber' (a : α) : Semiterm L ξ n := const (gödelNumber a)

instance : GödelQuote α (Semiterm L ξ n) := ⟨gödelNumber'⟩

abbrev ofEncodable [Operator.Zero L] [Operator.One L] [Operator.Add L] {α : Type*} [Encodable α] :
    GödelNumber L α := ⟨Operator.encode L⟩

end GödelNumber

end Operator

section complexity

variable {L : Language}

@[simp] lemma complexity_zero [L.Zero] :
    ((Operator.Zero.zero : Const L) : Semiterm L ξ n).complexity = 1 := by
  simp [Operator.const, Operator.operator, Operator.Zero.term_eq, complexity_func]

@[simp] lemma complexity_one [L.One] :
    ((Operator.One.one : Const L) : Semiterm L ξ n).complexity = 1 := by
  simp [Operator.const, Operator.operator, Operator.One.term_eq, complexity_func]

@[simp] lemma complexity_add [L.Add] (t u : Semiterm L ξ n) :
    (Operator.Add.add.operator ![t, u]).complexity = max t.complexity u.complexity + 1 := by
  simp [Operator.operator, Operator.Add.term_eq, complexity_func, Rew.func]
  simp [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by
    ext i; cases i using Fin.cases <;> simp]

@[simp] lemma complexity_mul [L.Mul] (t u : Semiterm L ξ n) :
    (Operator.Mul.mul.operator ![t, u]).complexity = max t.complexity u.complexity + 1 := by
  simp [Operator.operator, Operator.Mul.term_eq, complexity_func, Rew.func]
  simp [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by
    ext i; cases i using Fin.cases <;> simp]

end complexity


end Semiterm

namespace Semiformula

structure Operator (L : Language.{u}) (n : ℕ) where
  sentence : Semisentence L n

abbrev Const (L : Language.{u}) := Operator L 0

namespace Operator

def operator {arity : ℕ} (o : Operator L arity) (v : Fin arity → Semiterm L ξ n) :
    Semiformula L ξ n :=
  Rewriting.emb o.sentence ⇜ v

/-- Auxiliary condition for this formalization: rewriting to an application of `o` recovers an
application of `o` whose arguments rewrite to the given ones. -/
class SymbolLike (o : Operator L k) (ξ₁ ξ₂ : Type*) : Prop where
  symbolLike {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂)
    {φ : Semiformula L ξ₁ n₁} {v : Fin k → Semiterm L ξ₂ n₂} :
    ω ▹ φ = o.operator v →
      ∃ w : Fin k → Semiterm L ξ₁ n₁,
        φ = o.operator w ∧ ∀ i, ω (w i) = v i

@[coe] def const (c : Const L) : Semiformula L ξ n := c.operator ![]

instance : Coe (Const L) (Semiformula L ξ n) := ⟨Operator.const⟩

def comp (o : Operator L k) (w : Fin k → Semiterm.Operator L l) : Operator L l :=
  ⟨o.operator (fun x => (w x).term)⟩

lemma operator_comp (o : Operator L k) (w : Fin k → Semiterm.Operator L l)
  (v : Fin l → Semiterm L ξ n) :
  (o.comp w).operator v = o.operator (fun x => (w x).operator v) := by
    unfold operator Rewriting.emb Rewriting.subst comp
    simp only [operator, ← TransitiveRewriting.comp_app, Rew.emb_eq_id, Rew.comp_id];
    congr 2
    ext
    · simp [Rew.comp_app]; congr
    · contradiction

def and {k} (o₁ o₂ : Operator L k) : Operator L k := ⟨o₁.sentence ⋏ o₂.sentence⟩

def or {k} (o₁ o₂ : Operator L k) : Operator L k := ⟨o₁.sentence ⋎ o₂.sentence⟩

@[simp] lemma operator_and (o₁ o₂ : Operator L k) (v : Fin k → Semiterm L ξ n) :
  (o₁.and o₂).operator v = o₁.operator v ⋏ o₂.operator v := by simp [operator, and]

@[simp] lemma operator_or (o₁ o₂ : Operator L k) (v : Fin k → Semiterm L ξ n) :
  (o₁.or o₂).operator v = o₁.operator v ⋎ o₂.operator v := by simp [operator, or]

protected class Eq (L : Language) where
  eq : Semiformula.Operator L 2

protected class LT (L : Language) where
  lt : Semiformula.Operator L 2

protected class LE (L : Language) where
  le : Semiformula.Operator L 2

protected class Mem (L : Language) where
  mem : Semiformula.Operator L 2

notation "op(=)" => Operator.Eq.eq

notation "op(=)[" L "]" => Operator.Eq.eq (L := L)

notation "op(<)" => Operator.LT.lt

notation "op(<)[" L "]" => Operator.LT.lt (L := L)

notation "op(≤)" => Operator.LE.le

notation "op(≤)[" L "]" => Operator.LE.le (L := L)

notation "op(∈)" => Operator.Mem.mem

notation "op(∈)[" L "]" => Operator.Mem.mem (L := L)

instance [Language.Eq L] : Operator.Eq L := ⟨⟨Semiformula.rel Language.Eq.eq Semiterm.bvar⟩⟩

instance [Language.LT L] : Operator.LT L := ⟨⟨Semiformula.rel Language.LT.lt Semiterm.bvar⟩⟩

instance [L.Mem] : Operator.Mem L := ⟨⟨Semiformula.rel Language.Mem.mem Semiterm.bvar⟩⟩

instance [Operator.Eq L] [Operator.LT L] : Operator.LE L := ⟨Eq.eq.or LT.lt⟩

lemma Eq.sentence_eq [L.Eq] :
    (@Eq.eq L _).sentence = Semiformula.rel Language.Eq.eq Semiterm.bvar := rfl

lemma LT.sentence_eq [L.LT] :
    (@LT.lt L _).sentence = Semiformula.rel Language.LT.lt Semiterm.bvar := rfl

lemma Mem.sentence_eq [L.Mem] :
    (@Mem.mem L _).sentence = Semiformula.rel Language.Mem.mem Semiterm.bvar := rfl

lemma LE.sentence_eq [L.Eq] [L.LT] : (@LE.le L _).sentence = Eq.eq.sentence ⋎ LT.lt.sentence := rfl

lemma LE.def_of_Eq_of_LT [Operator.Eq L] [Operator.LT L] :
    (@Operator.LE.le L _) = Eq.eq.or LT.lt := rfl

@[simp] lemma Eq.equal_inj [L.Eq] {t₁ t₂ u₁ u₂ : Semiterm L ξ₂ n₂} :
    Eq.eq.operator ![t₁, u₁] = Eq.eq.operator ![t₂, u₂] ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [operator, Eq.sentence_eq, Matrix.fun_eq_vec_two]

@[simp] lemma LT.lt_inj [L.LT] {t₁ t₂ u₁ u₂ : Semiterm L ξ₂ n₂} :
    LT.lt.operator ![t₁, u₁] = LT.lt.operator ![t₂, u₂] ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [operator, LT.sentence_eq, Matrix.fun_eq_vec_two]

@[simp] lemma Mem.mem_inj [L.Mem] {t₁ t₂ u₁ u₂ : Semiterm L ξ₂ n₂} :
    Mem.mem.operator ![t₁, u₁] = Mem.mem.operator ![t₂, u₂] ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [operator, Mem.sentence_eq, Matrix.fun_eq_vec_two]

@[simp] lemma LE.le_inj [L.Eq] [L.LT] {t₁ t₂ u₁ u₂ : Semiterm L ξ₂ n₂} :
    LE.le.operator ![t₁, u₁] = LE.le.operator ![t₂, u₂] ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [operator, LE.sentence_eq, Eq.sentence_eq, LT.sentence_eq, Matrix.fun_eq_vec_two];


lemma lt_def [L.LT] (t u : Semiterm L ξ n) :
    LT.lt.operator ![t, u] = Semiformula.rel Language.LT.lt ![t, u] := by
  simp [operator, LT.sentence_eq, Matrix.fun_eq_vec_two]

lemma eq_def [L.Eq] (t u : Semiterm L ξ n) :
    Eq.eq.operator ![t, u] = Semiformula.rel Language.Eq.eq ![t, u] := by
  simp [operator, Eq.sentence_eq, Matrix.fun_eq_vec_two]

lemma mem_def [L.Mem] (t u : Semiterm L ξ n) :
    Mem.mem.operator ![t, u] = Semiformula.rel Language.Mem.mem ![t, u] := by
  simp [operator, Mem.sentence_eq, Matrix.fun_eq_vec_two]

lemma le_def [L.Eq] [L.LT] (t u : Semiterm L ξ n) :
    LE.le.operator ![t, u] = Semiformula.rel Language.Eq.eq ![t, u] ⋎
        Semiformula.rel Language.LT.lt ![t, u] := by
  simp [operator, Eq.sentence_eq, LT.sentence_eq, LE.sentence_eq, Matrix.fun_eq_vec_two]

variable {L : Language}

@[simp] lemma Eq.open [L.Eq] (t u : Semiterm L ξ n) : (Eq.eq.operator ![t, u]).Open := by
  simp [Operator.operator, Operator.Eq.sentence_eq]

@[simp] lemma LT.open [L.LT] (t u : Semiterm L ξ n) : (LT.lt.operator ![t, u]).Open := by
  simp [Operator.operator, Operator.LT.sentence_eq]

@[simp] lemma Mem.open [L.Mem] (t u : Semiterm L ξ n) : (Mem.mem.operator ![t, u]).Open := by
  simp [Operator.operator, Operator.Mem.sentence_eq]

@[simp] lemma LE.open [L.Eq] [L.LT] (t u : Semiterm L ξ n) : (LE.le.operator ![t, u]).Open := by
  simp [Operator.operator, Operator.LE.sentence_eq, Operator.Eq.sentence_eq,
      Operator.LT.sentence_eq]

end Operator


def ballLT [Operator.LT L] (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  ∀¹[Operator.LT.lt.operator ![#0, Rew.bShift t]] φ

def bexsLT [Operator.LT L] (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  ∃¹[Operator.LT.lt.operator ![#0, Rew.bShift t]] φ

def ballLE [Operator.LE L] (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  ∀¹[Operator.LE.le.operator ![#0, Rew.bShift t]] φ

def bexsLE [Operator.LE L] (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  ∃¹[Operator.LE.le.operator ![#0, Rew.bShift t]] φ

def ballMem [Operator.Mem L] (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) :
    Semiformula L ξ n := ∀¹[Operator.Mem.mem.operator ![#0, Rew.bShift t]] φ

def bexsMem [Operator.Mem L] (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) :
    Semiformula L ξ n := ∃¹[Operator.Mem.mem.operator ![#0, Rew.bShift t]] φ

end Semiformula

namespace Rew

variable
  {L L' : Language.{u}} {L₁ : Language.{u₁}} {L₂ : Language.{u₂}} {L₃ : Language.{u₃}}

variable (ω : Rew L ξ₁ n₁ ξ₂ n₂)

protected lemma operator (o : Semiterm.Operator L k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (o.operator v) = o.operator (fun i ↦ ω (v i)) := by
  simp only [Semiterm.Operator.operator, ← comp_app]; congr 1
  ext
  · simp [comp_app]
  · contradiction

protected lemma operator' (o : Semiterm.Operator L k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (o.operator v) = o.operator (ω ∘ v) := ω.operator o v

@[simp] lemma finitary0 (o : Semiterm.Operator L 0) (v : Fin 0 → Semiterm L ξ₁ n₁) :
    ω (o.operator v) = o.operator ![] := by simp [ω.operator', Matrix.empty_eq]

@[simp] lemma finitary1 (o : Semiterm.Operator L 1) (t : Semiterm L ξ₁ n₁) :
    ω (o.operator ![t]) = o.operator ![ω t] := by simp [ω.operator']

@[simp] lemma finitary2 (o : Semiterm.Operator L 2) (t₁ t₂ : Semiterm L ξ₁ n₁) :
    ω (o.operator ![t₁, t₂]) = o.operator ![ω t₁, ω t₂] := by simp [ω.operator']

@[simp] lemma finitary3 (o : Semiterm.Operator L 3) (t₁ t₂ t₃ : Semiterm L ξ₁ n₁) :
    ω (o.operator ![t₁, t₂, t₃]) = o.operator ![ω t₁, ω t₂, ω t₃] := by simp [ω.operator']

@[simp] protected lemma const (c : Semiterm.Const L) : ω c = c := by simp [Semiterm.Operator.const]

lemma hom_operator (o : Semiformula.Operator L k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω ▹ o.operator v = o.operator fun i ↦ ω (v i) := by
  unfold Semiformula.Operator.operator Rewriting.subst Rewriting.emb
  simp only [← TransitiveRewriting.comp_app]; congr 2
  ext
  · simp [Rew.comp_app]
  · contradiction

lemma hom_operator' (o : Semiformula.Operator L k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω ▹ o.operator v = o.operator (ω ∘ v) := ω.hom_operator o v

@[simp] lemma hom_finitary0 (o : Semiformula.Operator L 0) (v : Fin 0 → Semiterm L ξ₁ n₁) :
    ω ▹ (o.operator v) = o.operator ![] := by simp [ω.hom_operator', Matrix.empty_eq]

@[simp] lemma hom_finitary1 (o : Semiformula.Operator L 1) (t : Semiterm L ξ₁ n₁) :
    ω ▹ (o.operator ![t]) = o.operator ![ω t] := by simp [ω.hom_operator']

@[simp] lemma hom_finitary2 (o : Semiformula.Operator L 2) (t₁ t₂ : Semiterm L ξ₁ n₁) :
    ω ▹ (o.operator ![t₁, t₂]) = o.operator ![ω t₁, ω t₂] := by simp [ω.hom_operator']

@[simp] lemma hom_finitary3 (o : Semiformula.Operator L 3) (t₁ t₂ t₃ : Semiterm L ξ₁ n₁) :
    ω ▹ (o.operator ![t₁, t₂, t₃]) = o.operator ![ω t₁, ω t₂, ω t₃] := by simp [ω.hom_operator']

@[simp] lemma hom_const : ω ▹ (Semiformula.Operator.const c : Semiformula L ξ₁ n₁) =
    Semiformula.Operator.const c := by
  simp [Semiformula.Operator.const, ω.hom_operator']

open Semiformula

lemma eq_equal_iff [L.Eq] {φ : Semiformula L ξ₁ n₁} {t u : Semiterm L ξ₂ n₂} :
    ω ▹ φ = Operator.Eq.eq.operator ![t, u]
    ↔ ∃ t' u', ω t' = t ∧ ω u' = u ∧ φ = Operator.Eq.eq.operator ![t', u'] := by
  match φ with
  | .rel (arity := k') r' v =>
    by_cases hk : k' = 2
    case neg => simp [Operator.operator, Operator.Eq.sentence_eq, hk]
    rcases hk
    by_cases hr : r' = Language.Eq.eq
    case neg => simp [Operator.operator, Operator.Eq.sentence_eq, hr]
    rcases hr
    simp [Operator.operator, Operator.Eq.sentence_eq,
      funext_iff, Fin.forall_fin_iff_zero_and_forall_succ]
  | .nrel _ _ => simp [Operator.operator, Operator.Eq.sentence_eq]
  |         ⊤ => simp [Operator.operator, Operator.Eq.sentence_eq]
  |         ⊥ => simp [Operator.operator, Operator.Eq.sentence_eq]
  |     _ ⋏ _ => simp [Operator.operator, Operator.Eq.sentence_eq]
  |     _ ⋎ _ => simp [Operator.operator, Operator.Eq.sentence_eq]
  |      ∀¹ _ => simp [Operator.operator, Operator.Eq.sentence_eq]
  |      ∃¹ _ => simp [Operator.operator, Operator.Eq.sentence_eq]

lemma eq_lt_iff [L.LT] {φ : Semiformula L ξ₁ n₁} {t u : Semiterm L ξ₂ n₂} :
    ω ▹ φ = Operator.LT.lt.operator ![t, u]
    ↔ ∃ t' u', ω t' = t ∧ ω u' = u ∧ φ = Operator.LT.lt.operator ![t', u'] := by
  match φ with
  | .rel (arity := k') r' v =>
    by_cases hk : k' = 2
    case neg => simp [Operator.operator, Operator.LT.sentence_eq, hk]
    rcases hk
    by_cases hr : r' = Language.LT.lt
    case neg => simp [Operator.operator, Operator.LT.sentence_eq, hr]
    rcases hr
    simp [Operator.operator, Operator.LT.sentence_eq,
      funext_iff, Fin.forall_fin_iff_zero_and_forall_succ]
  | .nrel _ _ => simp [Operator.operator, Operator.LT.sentence_eq]
  |         ⊤ => simp [Operator.operator, Operator.LT.sentence_eq]
  |         ⊥ => simp [Operator.operator, Operator.LT.sentence_eq]
  |     _ ⋏ _ => simp [Operator.operator, Operator.LT.sentence_eq]
  |     _ ⋎ _ => simp [Operator.operator, Operator.LT.sentence_eq]
  |      ∀¹ _ => simp [Operator.operator, Operator.LT.sentence_eq]
  |      ∃¹ _ => simp [Operator.operator, Operator.LT.sentence_eq]

lemma eq_mem_iff [L.Mem] {φ : Semiformula L ξ₁ n₁} {t u : Semiterm L ξ₂ n₂} :
    ω ▹ φ = Operator.Mem.mem.operator ![t, u]
    ↔ ∃ t' u', ω t' = t ∧ ω u' = u ∧ φ = Operator.Mem.mem.operator ![t', u'] := by
  match φ with
  | .rel (arity := k') r' v =>
    by_cases hk : k' = 2
    case neg => simp [Operator.operator, Operator.Mem.sentence_eq, hk]
    rcases hk
    by_cases hr : r' = Language.Mem.mem
    case neg => simp [Operator.operator, Operator.Mem.sentence_eq, hr]
    rcases hr
    simp [Operator.operator, Operator.Mem.sentence_eq,
      funext_iff, Fin.forall_fin_iff_zero_and_forall_succ]
  | .nrel _ _ => simp [Operator.operator, Operator.Mem.sentence_eq]
  |         ⊤ => simp [Operator.operator, Operator.Mem.sentence_eq]
  |         ⊥ => simp [Operator.operator, Operator.Mem.sentence_eq]
  |     _ ⋏ _ => simp [Operator.operator, Operator.Mem.sentence_eq]
  |     _ ⋎ _ => simp [Operator.operator, Operator.Mem.sentence_eq]
  |      ∀¹ _ => simp [Operator.operator, Operator.Mem.sentence_eq]
  |      ∃¹ _ => simp [Operator.operator, Operator.Mem.sentence_eq]

end Rew

namespace Semiformula.Operator

instance symbolLikeEq [L.Eq] (ξ₁ ξ₂ : Type*) :
    (Eq.eq : Operator L 2).SymbolLike ξ₁ ξ₂ where
  symbolLike := by
    intro n₁ n₂ ω φ v h;
    rw [Matrix.fun_eq_vec_two v] at h;
    obtain ⟨t, u, ht, hu, hφ⟩ := (Rew.eq_equal_iff (ω := ω)).mp h;
    exact ⟨![t, u], hφ, by rw [Matrix.fun_eq_vec_two v]; simp [ht, hu]⟩;

instance symbolLikeLT [L.LT] (ξ₁ ξ₂ : Type*) :
    (LT.lt : Operator L 2).SymbolLike ξ₁ ξ₂ where
  symbolLike := by
    intro n₁ n₂ ω φ v h;
    rw [Matrix.fun_eq_vec_two v] at h;
    obtain ⟨t, u, ht, hu, hφ⟩ := (Rew.eq_lt_iff (ω := ω)).mp h;
    exact ⟨![t, u], hφ, by rw [Matrix.fun_eq_vec_two v]; simp [ht, hu]⟩;

instance symbolLikeMem [L.Mem] (ξ₁ ξ₂ : Type*) :
    (Mem.mem : Operator L 2).SymbolLike ξ₁ ξ₂ where
  symbolLike := by
    intro n₁ n₂ ω φ v h;
    rw [Matrix.fun_eq_vec_two v] at h;
    obtain ⟨t, u, ht, hu, hφ⟩ := (Rew.eq_mem_iff (ω := ω)).mp h;
    exact ⟨![t, u], hφ, by rw [Matrix.fun_eq_vec_two v]; simp [ht, hu]⟩;

end Semiformula.Operator

namespace Semiterm

variable [L.Zero] [L.One] [L.Add]

@[coe] abbrev numeral (k : ℕ) : Semiterm L ξ n := Operator.numeral L k

instance : Coe ℕ (Semiterm L ξ n) := ⟨numeral⟩

end Semiterm

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Operator (from Vendor/Foundation/FirstOrder/Tarski/Operator.lean) -/


section

set_option autoImplicit true

namespace FFL

namespace FirstOrder

universe w

variable {L : Language}

namespace Semiterm

def Operator.val {M : Type w} [s : Tarski.Structure L M] (v : Fin k → M) (o : Operator L k) : M :=
  Semiterm.val v Empty.elim o.term

variable {M : Type w} {s : Tarski.Structure L M}

@[simp] lemma val_operator {k} (b : Fin n → M) (f : ξ → M)
    (o : Operator L k) (v : Fin k → Semiterm L ξ n) :
    val b f (o.operator v) = o.val (Semiterm.val b f ∘ v) := by
  simp [Operator.operator, val_substs, Empty.eq_elim]; congr

lemma val_operator' {k} (b : Fin k → M) (f : ξ → M) (o : Operator L k) (v) :
    val b f (o.operator v) = o.val fun i ↦ (v i).val b f := val_operator b f o v

lemma Operator.val_comp (o₁ : Operator L k) (o₂ : Fin k → Operator L m) (v : Fin m → M) :
  (o₁.comp o₂).val v = o₁.val (val v ∘ o₂) := by
  simp [comp, val, Function.comp_def]

@[simp] lemma Operator.val_bvar {n} (x : Fin n) (v : Fin n → M) :
    (Operator.bvar (L := L) x).val v = v x := by simp [Operator.bvar, Operator.val]

end Semiterm

namespace Semiformula

def Operator.val {M : Type w} [s : Tarski.Structure L M] {k}
    (v : Fin k → M) (o : Operator L k) : Prop :=
  o.sentence.Eval v Empty.elim

section

variable {M : Type w} {s : Tarski.Structure L M}

@[simp] lemma val_operator_and {k} {o₁ o₂ : Operator L k} {v : Fin k → M} :
    (o₁.and o₂).val v ↔ o₁.val v ∧ o₂.val v := by simp [Operator.and, Operator.val]

@[simp] lemma val_operator_or {k} {o₁ o₂ : Operator L k} {v : Fin k → M} :
    (o₁.or o₂).val v ↔ o₁.val v ∨ o₂.val v := by simp [Operator.or, Operator.val]

@[simp] lemma eval_operator {k} {o : Operator L k}
    {e : Fin n → M} {f : ξ → M} {v : Fin k → Semiterm L ξ n} :
    Eval e f (o.operator v) ↔ o.val (Semiterm.val e f ∘ v) := by
  simp [Operator.operator, eval_substs, Operator.val]

end

end Semiformula

namespace Tarski.Structure

open Semiterm Semiformula

variable (L) (M : Type*) [Tarski.Structure L M]

protected class Zero [Operator.Zero L] [Zero M] : Prop where
  zero : (@Operator.Zero.zero L _).val ![] = (0 : M)

protected class One [Operator.One L] [One M] : Prop where
  one : (@Operator.One.one L _).val ![] = (1 : M)

protected class Add [Operator.Add L] [Add M] : Prop where
  add : ∀ a b : M, (@Operator.Add.add L _).val ![a, b] = a + b

protected class Mul [Operator.Mul L] [Mul M] : Prop where
  mul : ∀ a b : M, (@Operator.Mul.mul L _).val ![a, b] = a * b

protected class Exp [Operator.Exp L] [Exp M] : Prop where
  exp : ∀ a : M, (@Operator.Exp.exp L _).val ![a] = Exp.exp a

protected class Eq [Operator.Eq L] : Prop where
  eq : ∀ a b : M, (@Operator.Eq.eq L _).val ![a, b] ↔ a = b

protected class LT [Operator.LT L] [LT M] : Prop where
  lt : ∀ a b : M, (@Operator.LT.lt L _).val ![a, b] ↔ a < b

protected class LE [Operator.LE L] [LE M] : Prop where
  le : ∀ a b : M, (@Operator.LE.le L _).val ![a, b] ↔ a ≤ b

protected class Mem [Operator.Mem L] [Membership M M] : Prop where
  mem : ∀ a b : M, (@Operator.Mem.mem L _).val ![a, b] ↔ a ∈ b

attribute [simp] Zero.zero One.one Add.add Mul.mul Exp.exp Eq.eq LT.lt LE.le Mem.mem

instance [L.Eq] [L.LT] [Tarski.Structure.Eq L M] [PartialOrder M] [Tarski.Structure.LT L M] :
  Tarski.Structure.LE L M :=
    ⟨by intro a b; simpa [Operator.LE.def_of_Eq_of_LT] using le_iff_eq_or_lt.symm⟩

variable {L M}

@[simp] lemma zero_eq_of_lang [L.Zero] [Zero M] [Tarski.Structure.Zero L M] (v : Fin 0 → M) :
    Tarski.Structure.func (L := L) Language.Zero.zero v = (0 : M) := by
  simpa [Matrix.empty_eq, Semiterm.Operator.val, Semiterm.Operator.Zero.zero,
      ←Matrix.fun_eq_vec_two] using
    Tarski.Structure.Zero.zero (L := L) (M := M)

@[simp] lemma one_eq_of_lang [L.One] [One M] [Tarski.Structure.One L M] (v : Fin 0 → M) :
    Tarski.Structure.func (L := L) Language.One.one v = (1 : M) := by
  simpa [Matrix.empty_eq, Semiterm.Operator.val, Semiterm.Operator.One.one,
      ←Matrix.fun_eq_vec_two] using
    Tarski.Structure.One.one (L := L) (M := M)

@[simp] lemma add_eq_of_lang [L.Add] [Add M] [Tarski.Structure.Add L M] {v : Fin 2 → M} :
    Tarski.Structure.func (L := L) Language.Add.add v = v 0 + v 1 := by
  have h := Tarski.Structure.Add.add (L := L) (v 0) (v 1)
  simp only [←Matrix.fun_eq_vec_two] at h
  exact h

@[simp] lemma mul_eq_of_lang [L.Mul] [Mul M] [Tarski.Structure.Mul L M] {v : Fin 2 → M} :
    Tarski.Structure.func (L := L) Language.Mul.mul v = v 0 * v 1 := by
  have h := Tarski.Structure.Mul.mul (L := L) (v 0) (v 1)
  simp only [←Matrix.fun_eq_vec_two] at h
  exact h

@[simp] lemma exp_eq_of_lang [L.Exp] [Exp M] [Tarski.Structure.Exp L M] {v : Fin 1 → M} :
    Tarski.Structure.func (L := L) Language.Exp.exp v = FFL.Exp.exp (v 0) := by
  have h := Tarski.Structure.Exp.exp (L := L) (v 0)
  simp only [←Matrix.fun_eq_vec_one] at h
  exact h

@[simp] lemma eq_iff_eq [Operator.Eq L] [Tarski.Structure.Eq L M] {v : Fin 2 → M} :
    (@Operator.Eq.eq L _).val v ↔ v 0 = v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp

@[simp] lemma lt_iff_lt [Operator.LT L] [LT M] [Tarski.Structure.LT L M] {v : Fin 2 → M} :
    (@Operator.LT.lt L _).val v ↔ v 0 < v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp

@[simp] lemma mem_iff_mem [Operator.Mem L] [Membership M M] [Tarski.Structure.Mem L M]
    {v : Fin 2 → M} :
    (@Operator.Mem.mem L _).val v ↔ v 0 ∈ v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp

lemma le_iff_of_eq_of_lt [Operator.Eq L] [Operator.LT L] [LT M]
    [Tarski.Structure.Eq L M] [Tarski.Structure.LT L M] {a b : M} :
    (@Operator.LE.le L _).val ![a, b] ↔ a = b ∨ a < b := by
  simp [Operator.LE.def_of_Eq_of_LT]

@[simp] lemma eq_lang [L.Eq] [Tarski.Structure.Eq L M] {v : Fin 2 → M} :
    Tarski.Structure.rel (L := L) Language.Eq.eq v ↔ v 0 = v 1 := by
  simpa [-eq_iff_eq] using! eq_iff_eq (L := L) (v := v)

@[simp] lemma lt_lang [L.LT] [LT M] [Tarski.Structure.LT L M] {v : Fin 2 → M} :
    Tarski.Structure.rel (L := L) Language.LT.lt v ↔ v 0 < v 1 := by
  simpa [-lt_iff_lt] using! lt_iff_lt (L := L) (v := v)

@[simp] lemma mem_lang [L.Mem] [Membership M M] [Tarski.Structure.Mem L M] {v : Fin 2 → M} :
    Tarski.Structure.rel (L := L) Language.Mem.mem v ↔ v 0 ∈ v 1 := by
  simpa [-mem_iff_mem] using! mem_iff_mem (L := L) (v := v)

lemma operator_val_ofEquiv_iff (φ : M ≃ N) {k : ℕ} {o : Semiformula.Operator L k} {v : Fin k → N} :
    letI : Tarski.Structure L N := ofEquiv φ
    o.val v ↔ o.val (φ.symm ∘ v) := by
  simp [Semiformula.Operator.val, eval_ofEquiv_iff, Empty.eq_elim]

end Tarski.Structure

namespace Semiformula

variable {M : Type*} {s : Tarski.Structure L M}

variable {e : Fin n → M} {f : ξ → M} {t : Semiterm L ξ n} {φ : Semiformula L ξ (n + 1)}

@[simp] lemma eval_ballLT [Operator.LT L] [LT M] [Tarski.Structure.LT L M] :
    (φ.ballLT t).Eval e f ↔ ∀ x < t.val e f, φ.Eval (x :> e) f := by simp [ballLT]

@[simp] lemma eval_bexsLT [Operator.LT L] [LT M] [Tarski.Structure.LT L M] :
    (φ.bexsLT t).Eval e f ↔ ∃ x < t.val e f, φ.Eval (x :> e) f := by simp [bexsLT]

@[simp] lemma eval_ballLE [Operator.LE L] [LE M] [Tarski.Structure.LE L M] :
    (φ.ballLE t).Eval e f ↔ ∀ x ≤ t.val e f, φ.Eval (x :> e) f := by simp [ballLE]

@[simp] lemma eval_bexsLE [Operator.LE L] [LE M] [Tarski.Structure.LE L M] :
    (φ.bexsLE t).Eval e f ↔ ∃ x ≤ t.val e f, φ.Eval (x :> e) f := by simp [bexsLE]

@[simp] lemma eval_ballMem [Operator.Mem L] [Membership M M] [Tarski.Structure.Mem L M] :
    (φ.ballMem t).Eval e f ↔ ∀ x ∈ t.val e f, φ.Eval (x :> e) f := by simp [ballMem]

@[simp] lemma eval_bexsMem [Operator.Mem L] [Membership M M] [Tarski.Structure.Mem L M] :
    (φ.bexsMem t).Eval e f ↔ ∃ x ∈ t.val e f, φ.Eval (x :> e) f := by simp [bexsMem]

end Semiformula

end FirstOrder

end FFL

end
end


