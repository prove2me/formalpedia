-- Prove2me | Definitions.hex_5d.hex_3c.Def_SQChunk056b
-- name    : SQChunk056b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:31:25.257738+00:00
-- url     : https://prove2.me/theorems/5d3c306c-396a-5648-9a95-9ec5b1432452
-- title:
--   SQChunk056b
-- statement:
--   SQChunk056b is a continuation chunk in the square-exponent matrix development, following the published chunk 055c2. It continues the assembly constructions with the same proofs as the staged chunk 56 development, narrowed to import only the published predecessor 055c2 and the Mathlib modules its predecessor chain does not already provide.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/056b/chunk_56b.lean (gate run184).

import Definitions.hex_70.hex_81.Def_SQChunk055c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Prepare.Parcel -/

/-!
# Real and padding bits of a directed bundle

Additional bits are fixed to zero at both ends. They form at most
one extra span for each ordered pair of stations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset Sphere.Layout
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (R : ℕ)

abbrev padSize (p : G.V × G.V) := padWidth R (G.width p.1 p.2) - G.width p.1 p.2
abbrev PadExtra := Σ p : G.V × G.V, Fin (G.padSize R p)

private abbrev wires (p : G.V × G.V) := {e // G.source e = p.1 ∧ G.target e = p.2}

private def splitPairs : G.E ≃ Σ p : G.V × G.V, G.wires p where
  toFun e := ⟨(G.source e, G.target e), e, rfl, rfl⟩
  invFun q := q.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨v, w⟩, e, hv, hw⟩; cases hv; cases hw; rfl

private def ranges (p : G.V × G.V) : G.wires p ⊕ Fin (G.padSize R p) ≃ Fin (padWidth R (G.width p.1 p.2)) :=
  ((Fintype.equivFin _).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_padWidth R _))))

variable [Field F]

def padBits : G.E ⊕ G.PadExtra R ≃ (G.pad R).E :=
  (G.splitPairs.sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight (G.ranges R)))

theorem padBits_old (e : G.E) : (G.padBits R (.inl e)).1 = (G.source e, G.target e) := rfl
theorem padBits_extra (i : G.PadExtra R) : (G.padBits R (.inr i)).1 = i.1 := rfl

variable (v : G.V) (t : (G.pad R).End → Bool)

def insertEnds : G.End → (G.pad R).End :=
  Sum.map (Sum.map id (fun e => G.padBits R (.inl e))) (Sum.map id (fun e => G.padBits R (.inl e)))

def legal : Prop :=
  (∀ i : G.PadExtra R, i.1.1 = v → t (.inl (.inr (G.padBits R (.inr i)))) = false) ∧
  (∀ i : G.PadExtra R, i.1.2 = v → t (.inr (.inr (G.padBits R (.inr i)))) = false)

private abbrev State := ∀ p, G.wires p → Bool

private def pack (s : G.State) (i : (G.pad R).E) :=
  if h : i.2.val < G.width i.1.1 i.1.2 then
    s i.1 ((Fintype.equivFin (G.wires i.1)).symm ⟨i.2.val, h⟩) else false

private theorem pack_old (s : G.State) (e : G.E) :
    G.pack R s (G.padBits R (.inl e)) = s (G.source e, G.target e) ⟨e, rfl, rfl⟩ := by
  let p := (G.source e, G.target e)
  let q : G.wires p := ⟨e, rfl, rfl⟩
  let i := Fintype.equivFin (G.wires p) q
  change (if h : i.val < G.width p.1 p.2 then
    s p ((Fintype.equivFin _).symm ⟨i.val, h⟩) else false) = s p q
  rw [dif_pos (show i.val < G.width p.1 p.2 from i.isLt)]
  exact congrArg _ ((Fintype.equivFin (G.wires p)).symm_apply_apply q)

private theorem pack_new (s : G.State) (i : G.PadExtra R) :
    G.pack R s (G.padBits R (.inr i)) = false := by
  unfold pack
  apply dif_neg
  exact Nat.not_lt_of_ge (Nat.le_add_right _ _)

private def valid (s : G.State) :=
  (∀ i : (G.pad R).E, i.1.1 = v → G.pack R s i = t (.inl (.inr i))) ∧
  (∀ i : (G.pad R).E, i.1.2 = v → G.pack R s i = t (.inr (.inr i)))

private theorem admissible (hn : ∀ e, G.source e ≠ G.target e) :
    (∃ s, G.valid R v t s) ↔ G.legal R v t := by
  constructor
  · rintro ⟨s, h₁, h₂⟩
    exact ⟨fun i h => (h₁ _ h).symm.trans (G.pack_new R s i),
      fun i h => (h₂ _ h).symm.trans (G.pack_new R s i)⟩
  intro h
  let s : G.State := fun p e => if p.1 = v then t (.inl (.inr (G.padBits R (.inl e.val))))
    else t (.inr (.inr (G.padBits R (.inl e.val))))
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    obtain ⟨e|j, rfl⟩ := (G.padBits R).surjective i
    · rw [pack_old]
      exact if_pos hi
    · exact (G.pack_new R s j).trans (h.1 j hi).symm
  · intro i hi
    obtain ⟨e|j, rfl⟩ := (G.padBits R).surjective i
    · rw [pack_old]
      exact if_neg (fun h => hn e (h.trans hi.symm))
    · exact (G.pack_new R s j).trans (h.2 j hi).symm

private theorem weight_bundled (B : Bundled F x y) (v : B.V) (x y) :
    B.diagram.weight v x y = B.weight v x y :=
  weight_ofLocal _ _ _ B.local_weight _ _ _

private theorem pad_value :
    (G.pad R).weight v (t ∘ .inl) (t ∘ .inr) =
      if h : ∃ s, G.valid R v t s then
        G.vertex ((bits x).symm (t ∘ .inl ∘ .inl)) ((bits y).symm (t ∘ .inr ∘ .inl))
          (fun e => h.choose (G.source e, G.target e) ⟨e, rfl, rfl⟩) v
      else 0 := by
  unfold pad
  rw [weight_bundled]
  unfold Bundled.weight
  split
  · rename_i hs
    have h : ∃ s, G.valid R v t s := hs
    rw [dif_pos h]
    rfl
  · rename_i hs
    have h : ¬∃ s, G.valid R v t s := hs
    rw [dif_neg h]

theorem pad_weight (hn : ∀ e, G.source e ≠ G.target e) :
    (G.pad R).weight v (t ∘ .inl) (t ∘ .inr) =
      if G.legal R v t then G.weight v (t ∘ G.insertEnds R ∘ .inl) (t ∘ G.insertEnds R ∘ .inr) else 0 := by
  rw [pad_value]
  by_cases h : G.legal R v t
  · have hs := (G.admissible R v t hn).mpr h
    rw [dif_pos hs, if_pos h]
    apply G.local_weight
    · rintro (i|e) he
      · simp only [Sum.elim_inl, Equiv.apply_symm_apply]; rfl
      · exact (G.pack_old R hs.choose e).symm.trans (hs.choose_spec.1 _ he)
    · rintro (i|e) he
      · simp only [Sum.elim_inl, Equiv.apply_symm_apply]; rfl
      · exact (G.pack_old R hs.choose e).symm.trans (hs.choose_spec.2 _ he)
  · rw [dif_neg ((G.admissible R v t hn).not.mpr h), if_neg h]

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-!
# Recognizing a parallel bundle at either endpoint

Both local patterns see the same set of ordered pairs of span
indices, counted once per wire. They can agree on one pair to carry
an extra padding span without inspecting any long host names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Finset Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ}

namespace Pattern
variable (A : Pattern F d k e) (j : B k) (s : B e)

def target := (A.peer j s).map fun u => (u.1, u.2.1)
def opposite := ((A.peer j s).map fun u => u.2.2).getD 0
def mark := if A.direction j s then (A.opposite j s, s) else (s, A.opposite j s)

abbrev Slice := {t : A.Pin j // A.target j t.1 = A.target j s ∧ A.direction j t.1 = A.direction j s}
def marks := univ.image (fun t : A.Slice j s => A.mark j t.val.1)

def pick (q : Finset (B e × B e)) := if h : q.Nonempty then h.choose else (0, 0)

def extra (R : ℕ) : ℕ :=
  if 0 < A.width j s ∧ (A.target j s).isSome ∧ A.mark j s = pick (A.marks j s)
  then let n := Fintype.card (A.Slice j s); Diagram.padWidth R n - n else 0

end Pattern

namespace Scheme
variable {S : Scheme F} {r : S.format.obj}
abbrev arc (S : Scheme F) (r : S.format.obj) (a : S.Span) := (S.pattern r a.1).target a.1.2.2 a.2
abbrev mark (S : Scheme F) (r : S.format.obj) (a : S.Span) := (S.pattern r a.1).mark a.1.2.2 a.2
abbrev extra (S : Scheme F) (r : S.format.obj) (R : ℕ) (a : S.Span) :=
  (S.pattern r a.1).extra a.1.2.2 a.2 R

def Resolved (S : Scheme F) (r : S.format.obj) : Prop :=
  ∀ u s t, 0 < S.width r (u, s) → 0 < S.width r (u, t) →
    (S.peer r (u, s)).map Prod.fst = (S.peer r (u, t)).map Prod.fst → S.arc r (u, s) = S.arc r (u, t)

theorem destination (a : S.Span) : (S.peer r a).map Prod.fst =
    (S.arc r a).map (fun v => ((r a.1.1).1 v.1, a.1.2.1, v.2)) := by
  unfold peer arc Pattern.target
  cases (S.pattern r a.1).peer a.1.2.2 a.2 <;> rfl

theorem mark_eq {a b : S.Span} (h : S.peer r a = some b) :
    S.mark r a = if S.direction r a then (b.2, a.2) else (a.2, b.2) := by
  have ht : (S.pattern r a.1).opposite a.1.2.2 a.2 = b.2 := by
    unfold peer at h
    unfold Pattern.opposite
    cases he : (S.pattern r a.1).peer a.1.2.2 a.2 <;> simp [he] at h ⊢
    exact congrArg Prod.snd h
  simp only [mark, Pattern.mark, ht, direction]
  congr! 2

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r)

theorem end_station (i : G.End) : (p.toSeating.ends i).1.1 = p.vertex (G.station i) := by
  obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
  rw [G.station_port, p.toSeating.ends_at]
  rfl

def endOf (G : Diagram F x y) (z : G.E) : Bool → G.End
  | false => .inl (.inr z)
  | true => .inr (.inr z)

def node (a : G.V × G.V) (t : Bool) := cond t a.2 a.1
abbrev pair (G : Diagram F x y) (z : G.E) := (G.source z, G.target z)
def tip (z : G.E) (t : Bool) := p.toSeating.ends (endOf G z t)

theorem at_tip (z : G.E) (t : Bool) : (p.tip z t).1.1 = p.vertex (node (pair G z) t) := by
  unfold tip
  rw [p.end_station]
  cases t <;> rfl

theorem link_tip (z : G.E) (t : Bool) : S.Joins r (p.tip z t) (p.tip z (!t)) := by
  cases t
  · exact p.internal z
  · exact (p.internal z).symm p.proper

include hd in
theorem dir_tip (z : G.E) (t : Bool) : S.direction r (p.tip z t).1 = t := by
  unfold tip
  rw [hd]
  cases t <;> rfl

abbrev stamp (z : G.E) := ((p.tip z false).1.2, (p.tip z true).1.2)
abbrev PairEdges (G : Diagram F x y) (a : G.V × G.V) := {z // G.source z = a.1 ∧ G.target z = a.2}
def marks (a : G.V × G.V) := univ.image (fun z : PairEdges G a => p.stamp z.val)

include hd in
theorem stamp_tip (z : G.E) (t : Bool) : S.mark r (p.tip z t).1 = p.stamp z := by
  rw [mark_eq (p.link_tip z t).1, p.dir_tip hd]
  cases t <;> rfl

theorem linked {q : S.Pin r} (h : (S.peer r q.1).isSome) : ∃ z t, p.tip z t = q := by
  obtain ⟨(i|z)|(i|z), rfl⟩ := p.toSeating.ends.surjective q
  · simp [p.input] at h
  · exact ⟨z, false, rfl⟩
  · simp [p.output] at h
  · exact ⟨z, true, rfl⟩

include hd hr in
theorem same_pair (z : G.E) (t : Bool) (q : S.Pin r) :
    (q.1.1 = (p.tip z t).1.1 ∧ S.arc r q.1 = S.arc r (p.tip z t).1 ∧ S.direction r q.1 = t) ↔
    ∃ w, pair G w = pair G z ∧ p.tip w t = q := by
  constructor
  · rintro ⟨hv, ha, hd'⟩
    have he : (S.peer r q.1).map Prod.fst = some (p.tip z (!t)).1.1 := by
      rw [destination, ha, hv, ← destination, (p.link_tip z t).1]
      rfl
    have hq : (S.peer r q.1).isSome := by
      cases h : S.peer r q.1 <;> simp [h] at he ⊢
    obtain ⟨w, s, rfl⟩ := p.linked hq
    rw [p.dir_tip hd] at hd'
    subst s
    rw [(p.link_tip w t).1, Option.map_some, Option.some.injEq, p.at_tip, p.at_tip] at he
    rw [p.at_tip, p.at_tip] at hv
    have h₁ := p.vertex.injective hv
    have h₂ := p.vertex.injective he
    refine ⟨w, ?_, rfl⟩
    cases t
    · exact Prod.ext h₁ h₂
    · exact Prod.ext h₂ h₁
  · rintro ⟨w, hw, rfl⟩
    have he (s : Bool) : (p.tip w s).1.1 = (p.tip z s).1.1 := by rw [p.at_tip, p.at_tip, hw]
    refine ⟨he t, ?_, p.dir_tip hd w t⟩
    have hh : (S.peer r (p.tip w t).1).map Prod.fst = (S.peer r (p.tip z t).1).map Prod.fst := by
      rw [(p.link_tip w t).1, (p.link_tip z t).1, Option.map_some, Option.map_some, he]
    generalize hx : p.tip w t = i at *
    generalize hy : p.tip z t = j at *
    obtain ⟨⟨v, x⟩, l⟩ := i
    obtain ⟨⟨u, y⟩, k⟩ := j
    have hv : v = u := by simpa [hx, hy] using he t
    subst v
    exact hr _ _ _ l.pos k.pos hh

private abbrev Slice (s : S.Span) := (S.pattern r s.1).Slice s.1.2.2 s.2

omit [Field F] in
private theorem local_bit (q : S.Pin r) (v : S.Vtx) (h : q.1.1 = v) :
    ∃ i, S.port r v i = q := by
  rcases q with ⟨⟨u, s⟩, i⟩
  subst v
  exact ⟨⟨s, i⟩, rfl⟩

include hd hr in
private theorem slice (z : G.E) (t : Bool) :
    let s := (p.tip z t).1
    ∃ e : Slice (r := r) s ≃ PairEdges G (pair G z), ∀ i,
      p.tip (e i).val t = S.port r s.1 i.val := by
  intro s
  have exists' (i : Slice (r := r) s) :
      ∃ w : PairEdges G (pair G z), p.tip w.val t = S.port r s.1 i.val := by
    obtain ⟨w, hw, he⟩ := (p.same_pair hd hr z t (S.port r s.1 i.val)).mp
      ⟨rfl, i.property.1, i.property.2.trans (p.dir_tip hd z t)⟩
    exact ⟨⟨w, Prod.mk.inj hw⟩, he⟩
  choose f hf using exists'
  have inj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    have h := (hf i).symm.trans (he ▸ hf j)
    have h₁ : i.val.1 = j.val.1 := congrArg (fun t : S.Pin r => t.1.2) h
    exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (fun z => S.width r (s.1, z)) h₁)).mpr
      (congrArg (fun t : S.Pin r => t.2.val) h))
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨h₁, h₂, h₃⟩ := (p.same_pair hd hr z t _).mpr ⟨w.val, Prod.ext w.2.1 w.2.2, rfl⟩
    obtain ⟨i, hi⟩ := local_bit (p.tip w.val t) s.1 h₁
    rw [← hi] at h₂ h₃
    let k : Slice (r := r) s := ⟨i, h₂, h₃.trans (p.dir_tip hd z t).symm⟩
    have he := p.toSeating.ends.injective ((hf k).trans hi)
    refine ⟨k, Subtype.ext ?_⟩
    cases t
    · exact Sum.inr.inj (Sum.inl.inj he)
    · exact Sum.inr.inj (Sum.inr.inj he)
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf⟩

include hd hr in
theorem extra_tip (R : ℕ) (z : G.E) (t : Bool) :
    S.extra r R (p.tip z t).1 =
      if p.stamp z = Pattern.pick (p.marks (pair G z)) then G.padSize R (pair G z) else 0 := by
  let s := (p.tip z t).1
  let A := S.pattern r s.1
  let j := s.1.2.2
  obtain ⟨e, he⟩ := p.slice hd hr z t
  have hc : Fintype.card (A.Slice j s.2) = G.width (G.source z) (G.target z) :=
    Fintype.card_congr e
  have hv (i : A.Slice j s.2) : A.mark j i.val.1 = p.stamp (e i).val :=
    (congrArg (fun b : S.Pin r => S.mark r b.1) (he i).symm).trans (p.stamp_tip hd _ t)
  have hm : A.marks j s.2 = p.marks (pair G z) := by
    ext q
    simp only [Pattern.marks, marks, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (hv i).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective w
      exact ⟨i, hv i⟩
  have ha : (A.target j s.2).isSome := by
    have he := destination (r := r) s
    rw [(p.link_tip z t).1] at he
    cases hh : A.target j s.2
    · change S.arc r s = none at hh
      simp [hh] at he
    · rfl
  have hp : 0 < A.width j s.2 := (p.tip z t).2.pos
  have hs : A.mark j s.2 = p.stamp z := p.stamp_tip hd z t
  change A.extra j s.2 R = _
  simp only [Pattern.extra, hp, ha, hs, hm, hc, true_and]

end Presentation
end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # A bijection between padding ends and their local span addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {R : ℕ}

abbrev Extra (S : Scheme F) (r : S.format.obj) (R : ℕ) := Σ a : S.Span, Fin (S.extra r R a)

theorem extra_pos {a : S.Span} (h : 0 < S.extra r R a) :
    0 < S.width r a ∧ (S.peer r a).isSome := by
  unfold extra Pattern.extra at h
  split at h
  · rename_i hh
    refine ⟨hh.1, ?_⟩
    have he := congrArg Option.isSome (destination (r := r) a)
    simpa only [Option.isSome_map] using he.trans (by simpa only [Option.isSome_map] using hh.2.1)
  · exact (lt_irrefl _ h).elim

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r)

private theorem pick_exists (a : G.V × G.V) (ha : 0 < G.padSize R a) :
    ∃ z, pair G z = a ∧ p.stamp z = Pattern.pick (p.marks a) := by
  have h : 0 < G.width a.1 a.2 := by
    by_contra! hn
    simp [Diagram.padSize, Nat.eq_zero_of_le_zero hn] at ha
  have : Nonempty (PairEdges G a) := Fintype.card_pos_iff.mp h
  have hn : (p.marks a).Nonempty := univ_nonempty.image _
  have hp : Pattern.pick (p.marks a) ∈ p.marks a := by
    rw [Pattern.pick, dif_pos hn]; exact hn.choose_spec
  obtain ⟨z, _, hz⟩ := mem_image.mp hp
  exact ⟨z.val, Prod.ext z.property.1 z.property.2, hz⟩

def chosen (i : G.PadExtra R) := (p.pick_exists i.1 i.2.pos).choose

theorem chosen_spec (i : G.PadExtra R) : pair G (p.chosen i) = i.1 ∧
    p.stamp (p.chosen i) = Pattern.pick (p.marks i.1) := (p.pick_exists i.1 i.2.pos).choose_spec

abbrev dock (i : G.PadExtra R) (t : Bool) := (p.tip (p.chosen i) t).1

include hd hr in
theorem dock_size (i : G.PadExtra R) (t : Bool) : S.extra r R (p.dock i t) = G.padSize R i.1 := by
  rw [dock, p.extra_tip hd hr, (p.chosen_spec i).1, if_pos (p.chosen_spec i).2]

theorem dock_at (i : G.PadExtra R) (t : Bool) : (p.dock i t).1 = p.vertex (node i.1 t) := by
  rw [dock, p.at_tip, (p.chosen_spec i).1]

def inserted (q : G.PadExtra R × Bool) : S.Extra r R :=
  ⟨p.dock q.1 q.2, q.1.2.cast (p.dock_size hd hr _ _).symm⟩

theorem inserted_inj : Function.Injective (p.inserted (R := R) hd hr) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have e : p.dock i t = p.dock j u := congrArg (fun q : S.Extra r R => q.1) h
  have et : t = u := (p.dir_tip hd _ _).symm.trans ((congrArg (S.direction r) e).trans (p.dir_tip hd _ _))
  subst u
  have ho : p.dock i (!t) = p.dock j (!t) := Option.some.inj
    ((p.link_tip _ t).1.symm.trans ((congrArg (S.peer r) e).trans (p.link_tip _ t).1))
  have eq s (he : p.dock i s = p.dock j s) : node i.1 s = node j.1 s :=
    p.vertex.injective ((p.dock_at _ s).symm.trans ((congrArg Prod.fst he).trans (p.dock_at _ s)))
  have ha : i.1 = j.1 := by
    cases t
    · exact Prod.ext (eq _ e) (eq _ ho)
    · exact Prod.ext (eq _ ho) (eq _ e)
  have hb : i.2.val = j.2.val := congrArg (fun k => k.2.val) h
  exact Prod.ext (Sigma.ext ha ((Fin.heq_ext_iff (congrArg (G.padSize R) ha)).mpr hb)) rfl

theorem inserted_surj : Function.Surjective (p.inserted (R := R) hd hr) := by
  rintro ⟨a, j⟩
  obtain ⟨hw, hp⟩ := extra_pos j.pos
  obtain ⟨z, t, ht⟩ := p.linked (q := ⟨a, ⟨0, hw⟩⟩) hp
  have ha : (p.tip z t).1 = a := congrArg Sigma.fst ht
  have h := p.extra_tip hd hr R z t
  rw [ha] at h
  have hs : p.stamp z = Pattern.pick (p.marks (pair G z)) := by
    by_contra hn
    rw [if_neg hn] at h
    exact Nat.ne_of_gt j.pos h
  rw [if_pos hs] at h
  let i : G.PadExtra R := ⟨pair G z, j.cast h⟩
  have he : p.stamp (p.chosen i) = p.stamp z := (p.chosen_spec i).2.trans hs.symm
  have hc : p.dock i t = a := by
    refine (Prod.ext ((p.dock_at i t).trans (p.at_tip z t).symm) ?_).trans ha
    cases t
    · exact congrArg Prod.fst he
    · exact (Prod.mk.inj he).2
  refine ⟨(i, t), Sigma.ext hc ?_⟩
  exact (Fin.heq_ext_iff (congrArg (S.extra r R) hc)).mpr rfl

def adds (R : ℕ) : G.PadExtra R × Bool ≃ S.Extra r R :=
  Equiv.ofBijective (p.inserted hd hr) ⟨p.inserted_inj hd hr, p.inserted_surj hd hr⟩

include hd hr in
theorem extra_peer {a b : S.Span} (h : S.peer r a = some b) : S.extra r R a = S.extra r R b := by
  by_cases ha : 0 < S.width r a
  · obtain ⟨z, t, ht⟩ := p.linked (q := ⟨a, ⟨0, ha⟩⟩) (by simp [h])
    have he : (p.tip z t).1 = a := congrArg Sigma.fst ht
    have hb : (p.tip z (!t)).1 = b := Option.some.inj ((p.link_tip z t).1.symm.trans (he ▸ h))
    rw [← he, ← hb, p.extra_tip hd hr, p.extra_tip hd hr]
  have hb : ¬0 < S.width r b := by rwa [← (p.proper _ _ h).2.1]
  exact (Nat.eq_zero_of_not_pos (fun e => ha (extra_pos e).1)).trans
    (Nat.eq_zero_of_not_pos (fun e => hb (extra_pos e).1)).symm

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Padding a local pattern

A second copy of the span indices holds the extra bits. The label
and navigation records do not change, only the decoder.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ}

namespace Pattern
def tag (e : ℕ) : Bool × B e ≃ B (e + 1) := Fintype.equivOfCardEq (by simp [pow_succ'])

variable (A : Pattern F d k e) (R : ℕ)

def length (j : B k) (s : B (e + 1)) :=
  let u := (tag e).symm s
  cond u.1 (A.extra j u.2 R) (A.width j u.2)

theorem length_at (j : B k) (b : Bool) (s : B e) :
    A.length R j (tag e (b, s)) = cond b (A.extra j s R) (A.width j s) := by
  simp only [length, Equiv.symm_apply_apply]

def padded [Zero F] : Pattern F d k (e + 1) where
  width := A.length R
  direction j t := A.direction j ((tag e).symm t).2
  peer j t := (A.peer j ((tag e).symm t).2).map (fun u => (u.1, u.2.1, tag e (((tag e).symm t).1, u.2.2)))
  value j f :=
    if ∀ s (i : Fin (A.extra j s R)), f (tag e (true, s)) (i.cast (A.length_at R j true s).symm) = false
    then A.value j (fun s i => f (tag e (false, s)) (i.cast (A.length_at R j false s).symm))
    else 0

end Pattern
namespace Scheme
variable [Field F] (S : Scheme F) (r : S.format.obj) (R : ℕ)

abbrev padded : Scheme F := { S with e := S.e + 1, decode := fun i => (S.decode i).padded R }

def seatPad (b : Bool) (a : S.Span) : (S.padded R).Span := (a.1, Pattern.tag _ (b, a.2))

theorem width_pad (b : Bool) (a : S.Span) :
    (S.padded R).width r (S.seatPad R b a) = cond b (S.extra r R a) (S.width r a) :=
  (S.pattern r a.1).length_at R _ _ _

theorem direction_pad (b : Bool) (a : S.Span) :
    (S.padded R).direction r (S.seatPad R b a) = S.direction r a := by
  simp only [direction, pattern, padded, Pattern.padded, seatPad, Equiv.symm_apply_apply]

theorem peer_pad (b : Bool) (a : S.Span) :
    (S.padded R).peer r (S.seatPad R b a) = (S.peer r a).map (S.seatPad R b) := by
  simp only [peer, pattern, padded, Pattern.padded, seatPad, Equiv.symm_apply_apply, Option.map_map]
  rfl

theorem seatPad_surj (s : (S.padded R).Span) : ∃ b a, S.seatPad R b a = s := by
  obtain ⟨v, t⟩ := s
  obtain ⟨⟨b, u⟩, rfl⟩ := (Pattern.tag S.e).surjective t
  exact ⟨b, (v, u), rfl⟩

theorem seatPad_inj {b c : Bool} {a t : S.Span} (h : S.seatPad R b a = S.seatPad R c t) :
    b = c ∧ a = t := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨he, hs⟩ := Prod.mk.inj ((Pattern.tag S.e).injective h₂)
  exact ⟨he, Prod.ext h₁ hs⟩

theorem proper_pad {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r) : (S.padded R).Proper r := by
  intro s t h
  obtain ⟨b, a, rfl⟩ := S.seatPad_surj R s
  rw [peer_pad] at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h₁, h₂, h₃⟩ := p.proper _ _ hu
  rw [peer_pad, h₁, Option.map_some, width_pad, width_pad, h₂, p.extra_peer hd hr hu, direction_pad, direction_pad]
  exact ⟨rfl, rfl, h₃⟩

abbrev padPin (b : Bool) := Σ a : S.Span, Fin (cond b (S.extra r R a) (S.width r a))

def liftPad (b : Bool) (i : S.padPin r R b) : (S.padded R).Pin r :=
  ⟨S.seatPad R b i.1, i.2.cast (S.width_pad r R b i.1).symm⟩

private theorem liftPad_inj (b : Bool) : Function.Injective (S.liftPad r R b) := by
  rintro ⟨a, i⟩ ⟨t, j⟩ h
  have ht : a = t := (S.seatPad_inj R (congrArg Sigma.fst h)).2
  subst t
  have he : i = j := Fin.ext (congrArg (fun t => t.2.val) h)
  rw [he]

def padPins : S.Pin r ⊕ S.Extra r R ≃ (S.padded R).Pin r :=
  Equiv.ofBijective (Sum.elim (S.liftPad r R false) (S.liftPad r R true)) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (S.liftPad_inj r R false h)
      · exact Bool.false_ne_true (S.seatPad_inj R (congrArg Sigma.fst h)).1 |>.elim
      · exact Bool.false_ne_true (S.seatPad_inj R (congrArg Sigma.fst h.symm)).1 |>.elim
      · exact congrArg Sum.inr (S.liftPad_inj r R true h)
    · rintro ⟨s, i⟩
      obtain ⟨b, a, rfl⟩ := S.seatPad_surj R s
      let q : S.padPin r R b := ⟨a, i.cast (S.width_pad r R b a)⟩
      cases b
      · exact ⟨.inl q, rfl⟩
      · exact ⟨.inr q, rfl⟩)

def clear (v : S.Vtx) (t : (S.padded R).Pin r → Bool) :=
  ∀ j : S.Extra r R, j.1.1 = v → t (S.liftPad r R true j) = false

theorem table_pad (v : S.Vtx) (t : (S.padded R).Pin r → Bool) :
    (S.padded R).table r v (t ∘ (S.padded R).port r v) =
      if S.clear r R v t then S.table r v (t ∘ S.liftPad r R false ∘ S.port r v) else 0 := by
  have h : S.clear r R v t ↔ ∀ s (i : Fin (S.extra r R (v, s))),
      t (S.liftPad r R true ⟨(v, s), i⟩) = false := by
    refine ⟨fun h s i => h ⟨(v, s), i⟩ rfl, ?_⟩
    rintro h ⟨⟨w, s⟩, i⟩ rfl
    exact h s i
  simp only [h]
  rfl

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Presenting the padded diagram on the original navigation network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj} {G : Diagram F x y}
  (p : S.Presentation r G) (hd : p.Directed) (hr : S.Resolved r) (R : ℕ)

theorem weight_at (t : S.Pin r → Bool) (v : G.V) :
    S.table r (p.vertex v) (t ∘ S.port r (p.vertex v)) =
      G.weight v (t ∘ p.toSeating.ends ∘ .inl) (t ∘ p.toSeating.ends ∘ .inr) := by
  rw [p.sample]
  change Transcript.sample _ _ = Transcript.sample _ (fun j => t (p.toSeating.ends (G.portEquiv ⟨v, j⟩)))
  apply congrArg (Transcript.sample _)
  funext i
  exact congrArg t (p.toSeating.ends_at v i).symm

private def reorder (X Y E U : Type) :
    ((X ⊕ E) ⊕ (Y ⊕ E)) ⊕ (U × Bool) ≃ (X ⊕ E ⊕ U) ⊕ (Y ⊕ E ⊕ U) where
  toFun
    | .inl (.inl i) => .inl (i.map id .inl)
    | .inl (.inr i) => .inr (i.map id .inl)
    | .inr (i, false) => .inl (.inr (.inr i))
    | .inr (i, true) => .inr (.inr (.inr i))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inl (.inr (.inl i)) => .inl (.inl (.inr i))
    | .inl (.inr (.inr i)) => .inr (i, false)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr i)) => .inr (i, true)
  left_inv := by rintro (((_|_)|(_|_))|⟨_, _|_⟩) <;> rfl
  right_inv := by rintro ((_|_|_)|(_|_|_)) <;> rfl

private def combine : G.End ⊕ (G.PadExtra R × Bool) ≃ (G.pad R).End :=
  (reorder _ _ _ _).trans (((Equiv.refl _).sumCongr (G.padBits R)).sumCongr
    ((Equiv.refl _).sumCongr (G.padBits R)))

def padEnds : (G.pad R).End ≃ (S.padded R).Pin r :=
  (combine R).symm.trans ((p.toSeating.ends.sumCongr (p.adds hd hr R)).trans (S.padPins r R))

theorem pad_old (i : G.End) :
    p.padEnds hd hr R (G.insertEnds R i) = S.liftPad r R false (p.toSeating.ends i) := by
  have h : G.insertEnds R i = combine R (.inl i) := by rcases i with (_|_)|(_|_) <;> rfl
  simp only [padEnds, h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem pad_extra (i : G.PadExtra R) (t : Bool) :
    p.padEnds hd hr R (endOf (G.pad R) (G.padBits R (.inr i)) t) =
      S.liftPad r R true (p.adds hd hr R (i, t)) := by
  have h : endOf (G.pad R) (G.padBits R (.inr i)) t = combine R (.inr (i, t)) := by cases t <;> rfl
  simp only [padEnds, h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem pad_cases (q : (G.pad R).End) :
    (∃ i, G.insertEnds R i = q) ∨ (∃ i t, endOf (G.pad R) (G.padBits R (.inr i)) t = q) := by
  obtain ⟨i|⟨i, t⟩, rfl⟩ := (combine R).surjective q
  · exact .inl ⟨i, by rcases i with (_|_)|(_|_) <;> rfl⟩
  · exact .inr ⟨i, t, by cases t <;> rfl⟩

theorem pad_station (i : (G.pad R).End) : (p.padEnds hd hr R i).1.1 = p.vertex ((G.pad R).station i) := by
  rcases pad_cases R i with ⟨q, rfl⟩|⟨q, t, rfl⟩
  · rw [pad_old]
    have he : (G.pad R).station (G.insertEnds R q) = G.station q := by
      rcases q with (_|_)|(_|_) <;> rfl
    rw [he]; exact p.end_station q
  · rw [pad_extra]
    have he : (G.pad R).station (endOf (G.pad R) (G.padBits R (.inr q)) t) = node q.1 t := by
      cases t <;> rfl
    rw [he]; exact p.dock_at q t

theorem pad_direction (i : (G.pad R).End) : (S.padded R).direction r (p.padEnds hd hr R i).1 = i.isRight := by
  rcases pad_cases R i with ⟨q, rfl⟩|⟨q, t, rfl⟩
  · rw [pad_old, liftPad, direction_pad, hd]
    cases q <;> rfl
  · rw [pad_extra, liftPad, direction_pad]
    change S.direction r (p.dock q t) = _
    rw [dock, p.dir_tip hd]
    cases t <;> rfl

private theorem clear_iff (v : G.V) (t : (S.padded R).Pin r → Bool) :
    S.clear r R (p.vertex v) t ↔ G.legal R v (t ∘ p.padEnds hd hr R) := by
  have eq (i : G.PadExtra R) (b : Bool) :
      (t ∘ p.padEnds hd hr R) (endOf (G.pad R) (G.padBits R (.inr i)) b) =
        t (S.liftPad r R true (p.adds hd hr R (i, b))) := congrArg t (p.pad_extra hd hr R i b)
  constructor
  · intro h
    have hu (i : G.PadExtra R) (b : Bool) (hi : node i.1 b = v) :=
      (eq i b).trans (h _ ((p.dock_at i b).trans (congrArg p.vertex hi)))
    exact ⟨fun i => hu i false, fun i => hu i true⟩
  · intro h j hj
    obtain ⟨⟨i, b⟩, rfl⟩ := (p.adds hd hr R).surjective j
    have he := p.vertex.injective ((p.dock_at i b).symm.trans hj)
    rw [← eq]
    cases b
    · exact h.1 i he
    · exact h.2 i he

variable (hn : ∀ i, G.source i ≠ G.target i)

def padSeat : Sphere.Print.Seating (S.padded R) r (G.pad R) where
  vertex := p.vertex
  ends := p.padEnds hd hr R
  station := p.pad_station hd hr R
  value t v := by
    rw [S.table_pad]
    change _ = (G.pad R).weight v ((t ∘ p.padEnds hd hr R) ∘ .inl) ((t ∘ p.padEnds hd hr R) ∘ .inr)
    rw [G.pad_weight R v _ hn, ← p.clear_iff hd hr R]
    split
    · have he : p.padEnds hd hr R ∘ G.insertEnds R = S.liftPad r R false ∘ p.toSeating.ends :=
        funext (p.pad_old hd hr R)
      simpa only [Function.comp_assoc, ← Function.comp_assoc (p.padEnds hd hr R), he] using
        p.weight_at (t ∘ S.liftPad r R false) v
    · rfl
  empty v hv t := by
    have hz (s : B S.e) : ¬0 < S.width r (v, s) := fun h => hv (p.cover ⟨(v, s), ⟨0, h⟩⟩)
    unfold table pattern padded Pattern.padded
    dsimp only
    split
    · exact p.vacant v hv (fun i => t ⟨Pattern.tag S.e (false, i.1), i.2.cast (S.width_pad r R false (v, i.1)).symm⟩)
    · rename_i h
      exact (h (fun s i => (hz s (extra_pos (S := S) (r := r) (R := R) (a := (v, s)) i.pos).1).elim)).elim

private theorem padded_outside (q : slots x ⊕ slots y) :
    (S.padded R).peer r (p.padEnds hd hr R (boundaryEnd (G.pad R) q)).1 = none := by
  have he : boundaryEnd (G.pad R) q = G.insertEnds R (boundaryEnd G q) := by cases q <;> rfl
  rw [he, pad_old, liftPad, peer_pad, (p.no_peer _).mpr ⟨q, rfl⟩]
  rfl

def pad : (S.padded R).Presentation r (G.pad R) where
  toSeating := (p.padSeat hd hr R hn).seat
  proper := S.proper_pad r R p hd hr
  input i := by rw [Sphere.Print.Seating.ends_eq]; exact p.padded_outside hd hr R (.inl i)
  output i := by rw [Sphere.Print.Seating.ends_eq]; exact p.padded_outside hd hr R (.inr i)
  internal i := by
    rw [Sphere.Print.Seating.ends_eq]
    obtain ⟨z|j, rfl⟩ := (G.padBits R).surjective i
    · change (S.padded R).Joins r (p.padEnds hd hr R (G.insertEnds R (.inl (.inr z))))
        (p.padEnds hd hr R (G.insertEnds R (.inr (.inr z))))
      rw [pad_old, pad_old]
      refine ⟨?_, (p.internal z).2⟩
      rw [liftPad, peer_pad, (p.internal z).1]
      rfl
    · change (S.padded R).Joins r (p.padEnds hd hr R (endOf _ (G.padBits R (.inr j)) false))
        (p.padEnds hd hr R (endOf _ (G.padBits R (.inr j)) true))
      rw [pad_extra, pad_extra]
      refine ⟨?_, rfl⟩
      change (S.padded R).peer r (S.seatPad R true (p.dock j false)) = some (S.seatPad R true (p.dock j true))
      rw [peer_pad, dock, (p.link_tip _ false).1]
      rfl

theorem pad_ends : (p.pad hd hr R hn).toSeating.ends = p.padEnds hd hr R :=
  (p.padSeat hd hr R hn).ends_eq

theorem pad_directed : (p.pad hd hr R hn).Directed := by
  intro t
  rw [p.pad_ends]
  exact p.pad_direction hd hr R t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Short records for a group of stations

A record contains the old labels, the bin numbers, and remote
addresses expressed relative to the child host. Bin zero holds the
exterior identities. A row with bin number zero is inactive.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Coloring
open scoped Classical

variable {F : Type} {m d h k e u : ℕ}

abbrev destination (d k u : ℕ) := Format.pair (.addr d) (.pair (.addr k) (.addr u))

abbrev entry (S : Scheme F) (d k u : ℕ) :=
  Format.pair (.addr k) (.pair (.addr S.ℓ) (.vec S.e (destination d k u)))

abbrev record (S : Scheme F) (d k u : ℕ) := Format.vec u (entry S d k u)

theorem width (S : Scheme F) (d k u : ℕ) :
    (record S d k u).width = 2 ^ u * (k + (S.ℓ + 2 ^ S.e * (d + (k + u)))) := by
  simp [record, entry, destination]

abbrev Index (u e : ℕ) := Bool × B u × B e

def index (u e : ℕ) : Index u e ≃ B (u + e + 1) := Fintype.equivOfCardEq (by simp [Index, pow_succ', pow_add])

variable (S : Scheme F) (w : (record S d k u).obj)

abbrev slot (i : B u) := (w i).1
abbrev label (i : B u) := S.decode (w i).2.1
abbrev external (i : B u) (s : B S.e) := (label S w i).peer 0 s = none

def accepts (j : B k) (b : Bool) (i : B u) (s : B S.e) : Prop :=
  slot S w i ≠ 0 ∧ ((j = 0 ∧ external S w i s) ∨ (j = slot S w i ∧ b = false))

def length (j : B k) (p : Index u S.e) :=
  if accepts S w j p.1 p.2.1 p.2.2 then (label S w p.2.1).width 0 p.2.2 else 0

def link (j : B k) (p : Index u S.e) : Option (B d × B k × B (u + S.e + 1)) :=
  if 0 < length S w j p then
    let i := p.2.1
    let s := p.2.2
    if j = 0 then
      if p.1 then some (0, slot S w i, index _ _ (false, i, s)) else none
    else match (label S w i).peer 0 s with
      | none => some (0, 0, index _ _ (true, i, s))
      | some t =>
        let v := (w i).2.2 s
        some (v.1, v.2.1, index _ _ (false, v.2.2, t.2.2))
  else none

def side (p : Index u S.e) :=
  let b := (label S w p.2.1).direction 0 p.2.2
  cond p.1 (!b) b

abbrev size (j : B k) (s : B (u + S.e + 1)) := length S w j ((index _ _).symm s)

def read (j : B k) (t : ∀ s, Fin (size S w j s) → Bool) (b : Bool) (i : B u) (s : B S.e) (l : ℕ) :=
  let a := index _ _ (b, i, s)
  if h : l < size S w j a then t a ⟨l, h⟩ else false

variable [Field F]

def factor (j : B k) (t : Bool → B u → B S.e → ℕ → Bool) (i : B u) : F :=
  if slot S w i = 0 then 1 else
  if j = 0 then
    if ∀ s, external S w i s → ∀ l : Fin ((label S w i).width 0 s), t false i s l = t true i s l
      then 1 else 0
  else if j = slot S w i then (label S w i).value 0 (fun s l => t false i s l) else 1

def pattern : Pattern F d k (u + S.e + 1) where
  width := size S w
  direction _ s := side S w ((index _ _).symm s)
  peer j s := link S w j ((index _ _).symm s)
  value j t := ∏ i, factor S w j (read S w j t) i

abbrev scheme (m d h k u : ℕ) : Scheme F where
  m := m
  d := d
  h := h
  k := k
  e := u + S.e + 1
  ℓ := (record S d k u).width
  decode i := pattern S ((record S d k u).serial.symm i)

abbrev Frame (S : Scheme F) (m d h k u : ℕ) := Fmt.rows m d h (record S d k u)

def encode (r : (Frame S m d h k u).obj) : (scheme S m d h k u).format.obj :=
  fun i => ((r i).1, fun j => (record S d k u).serial ((r i).2 j))

theorem pattern_encode (r : (Frame S m d h k u).obj) (v : (scheme S m d h k u).Vtx) :
    (scheme S m d h k u).pattern (encode S r) v = pattern S ((r v.1).2 v.2.1) := by
  simp only [Scheme.pattern, scheme, encode, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Prepare.Sheet -/

/-! # Grouping a board using only the transmitted loads -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)
  {g H T a : ℕ} {L θ : ℝ} (ha : a < D.scheme.h)

local notation "n" => D.scheme.h - a
local notation "cost" => ((H : ℝ) * T / 2)

theorem group_load (v : P.V) (i : Cell a) (j : Cell n) :
    D.load (D.counter r (p.host v) (D.position a ha.le (cellIndex a i) (cellIndex n j))) =
      P.groupLoad a ha.le (v, i) j := by
  let q := (splitCell a ha.le).symm (i, j)
  have he : splitAddr P.V a ha.le (v, q) = ((v, i), j) := by simp [splitAddr, q]
  rw [show D.position a ha.le _ _ = cellIndex _ q by simp [position, q], p.load]
  unfold Rounds.Board.groupLoad push
  simp only [Function.comp_apply, ← he, (splitAddr P.V a ha.le).injective.eq_iff]
  congr! 3

structure Plan (g H T : ℕ) where
  group : P.Plan a ha.le g H T
  tag : ∀ v i, D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r (Group.embed p.host a v) (cellIndex n i) =
    intervalCode n (group.here v i).2

theorem plan (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ) :
    Nonempty (p.Plan ha g H T) := by
  have h : Group.Presents (D.groups a ha.le r) p.host P.adj P.adj
      (Packing.relative 1 cost (P.groupLoad a ha.le)) (D.relative 1 cost) :=
    ⟨p.live, p.closed, p.edge, p.core, fun v i j =>
      congrArg (· / ((2 : ℝ) ^ 1 * cost)) (p.group_load ha v i j)⟩
  obtain ⟨G, hG⟩ := h.grouping hg hg le_rfl (by omega) (by positivity)
    P.sym P.sym (fun _ => Finset.Subset.rfl) ok.1 ok.1 (P.groupBound ha.le ok)
  exact ⟨⟨G, hG⟩⟩

namespace Plan
variable {p ha} (G : p.Plan ha g H T)

def occurrence (i : P.diagram.V) := splitAddr P.V a ha.le (P.place i)
def col (i : P.diagram.V) := G.group.loc (occurrence (ha := ha) i).1 (occurrence (ha := ha) i).2
def row (i : P.diagram.V) := cellIndex n (occurrence (ha := ha) i).2

local notation "suffixOf" => (row (P := P) (ha := ha))

theorem one : Function.Injective (fun i => (G.col i, suffixOf i)) := by
  intro i j he
  apply P.one
  apply (splitAddr P.V a ha.le).injective
  exact Prod.ext (congrArg (fun x => x.1.1) he) ((cellIndex n).injective (congrArg Prod.snd he))

variable (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

abbrev cells := P.withCells hg hH hT ha ok hs G.group
abbrev bin := (G.cells hg hH hT ok hs).bin suffixOf hH

variable {R : ℕ} (hd : (4 * g) ^ 300 < H) (hR : 0 < R) (hRT : R * H ^ 2 ≤ T)
  (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

abbrev input := (G.cells hg hH hT ok hs).input hd hR hRT
  ((Finset.sum_nonneg fun v _ => P.charge_nonneg v).trans ok.2.1) hx (G.bin hg hH hT ok hs)
  ((G.cells hg hH hT ok hs).bin_sq suffixOf hH G.one ok.2.1 ok.2.2.1)

end Plan
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
end

/-! # Suffix rows as read from the grouping controller -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "Col" => G.group.Colony

abbrev weight (c : Col) (j : B n) := push (fun v => (G.col v, suffixOf v)) P.charge (c, j)

theorem weight_at (v : P.diagram.V) : G.weight (G.col v) (suffixOf v) = P.charge v := by
  simp only [weight, push, G.one.eq_iff, sum_ite_eq', mem_univ, ite_true]

theorem weight_pos {c : Col} {j : B n} (h : 0 < G.weight c j) :
    ∃ i : P.diagram.V, G.col i = c ∧ suffixOf i = j ∧ 0 < P.charge i := by
  by_contra! hn
  refine h.not_ge (sum_nonpos fun i _ => ?_)
  split_ifs with hi
  · exact hn i (Prod.mk.inj hi).1 (Prod.mk.inj hi).2
  · rfl

theorem weight_eq (c : Col) (j : Cell n) :
    G.weight c (cellIndex n j) = if G.group.loc c.1 j = c then P.groupLoad a ha.le c.1 j else 0 := by
  have test (i : P.diagram.V) : (G.col i, suffixOf i) = (c, cellIndex n j) ↔
      G.group.loc c.1 j = c ∧ occurrence (ha := ha) i = (c.1, j) := by
    constructor
    · intro h
      have he := Prod.mk.inj h
      have eq : occurrence (ha := ha) i = (c.1, j) :=
        Prod.ext (congrArg Sigma.fst he.1) ((cellIndex n).injective he.2)
      exact ⟨by simpa only [col, eq] using he.1, eq⟩
    · rintro ⟨h, he⟩
      simp only [col, row, he, h]
  unfold weight push
  simp only [test, ite_and, sum_ite_irrel, sum_const_zero]
  split_ifs
  · apply sum_congr rfl
    intro i _
    unfold occurrence
    by_cases h : splitAddr P.V a ha.le (P.place i) = (c.1, j)
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  · rfl

def interval (c : Col) := intervalCode n (G.group.site c).2
def labels (v : B D.scheme.m) (i : B a) :=
  D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r ((Match.rowIndex _ _).symm (v, i))

def profile (v : B D.scheme.m) (i : B a) (k : B (n + 1)) (j : B n) :=
  if labels (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g) v i j = k
  then D.load (D.counter r v (D.position a ha.le i j)) else 0

theorem profile_eq (c : Col) :
    profile (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g)
      (p.host c.1.1) (cellIndex _ c.1.2) (G.interval c) = G.weight c := by
  funext j
  obtain ⟨j, rfl⟩ := (cellIndex n).surjective j
  rw [weight_eq, profile, p.group_load ha]
  have ht := G.tag c.1 j
  change labels (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g)
    (p.host c.1.1) (cellIndex _ c.1.2) (cellIndex n j) = _ at ht
  rw [ht]
  have eq : intervalCode n (G.group.here c.1 j).2 = G.interval c ↔ G.group.loc c.1 j = c :=
    ⟨fun h => G.group.site_injective (Prod.ext rfl ((intervalCode n).injective h)),
      fun h => congrArg G.interval h⟩
  simp only [eq]

def active {q : ℕ} (f : B q → ℝ) := univ.filter (fun j => 0 < f j)

theorem active_card (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
    (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ n) (hθ : 0 < θ) (c : Col) :
    (active (G.weight c)).card ≤ ⌈(H : ℝ) / θ⌉₊ := by
  let s := active (G.weight c)
  have low j (hj : j ∈ s) : θ * T ≤ G.weight c j := by
    obtain ⟨v, rfl, rfl, hv⟩ := G.weight_pos (mem_filter.mp hj).2
    rw [G.weight_at]
    exact (ok.2.2.2 v).2.resolve_left hv.ne'
  have h : (s.card : ℝ) * θ * T ≤ (H : ℝ) * T := calc
    _ = ∑ _ ∈ s, θ * T := by simp [mul_assoc]
    _ ≤ ∑ j ∈ s, G.weight c j := sum_le_sum low
    _ ≤ ∑ j, G.weight c j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      push_nonneg _ _ P.charge_nonneg _
    _ ≤ _ := by
      unfold weight
      rw [← push_fst, push_comp]
      exact (G.cells hg hH hT ok hs).mass c
  exact Nat.cast_le.mp (((le_div_iff₀ hθ).mpr
    (le_of_mul_le_mul_right h (Nat.cast_pos.mpr hT))).trans (Nat.le_ceil _))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-! # Merging on a loopless board preserves the full kernel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a R : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)
  (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
  (hn : ∀ i, P.diagram.source i ≠ P.diagram.target i)

local notation "C" => G.cells hg hH hT ok hs
local notation "f" => G.bin hg hH hT ok hs
local notation "A" => Cells.before P

include hn in
theorem separated : (A).Separated ((C).seat f) := by
  rintro (i|j|k) e
  · have hc : G.col (P.diagram.source i) = G.col (P.diagram.target i) := congrArg Prod.fst e
    have hr : row (ha := ha) (P.diagram.source i) = row (ha := ha) (P.diagram.target i) :=
      congrArg (fun t => cellIndex _ (suffix a t)) (P.edge i).1.symm
    exact hn i (G.one (Prod.ext hc hr))
  · exact Option.some_ne_none _ (congrArg Prod.snd e)
  · exact Option.some_ne_none _ (congrArg Prod.snd e.symm)

variable (hd : (4 * g) ^ 300 < H) (hR : 0 < R) (hRT : R * H ^ 2 ≤ T) (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

include hn in
theorem input_eval (neutral : ∀ v, P.diagram.arity v = 0 → ∀ t, Transcript.sample (P.diagram.table v) t = 1) :
    (G.input hg hH hT ok hs hd hR hRT hx).diagram.eval = P.diagram.eval := by
  have ne (v : (A).V) (h : (A).arity v = 0) (t : Transcript.Ports ((A).table v) → Bool) :
      Transcript.sample ((A).table v) t = 1 := by
    rcases v with i|j
    · exact neutral i h t
    · exact ((by decide : 2 ≠ 0) h).elim
  exact (Diagram.eval_pad ((C).stations f) R).trans
    (((G.separated hg hH hT ok hs hn).prune_eval ne).trans (eval_ident P.diagram))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-!
# Tracking an exterior bit through its equality station

Each old bit keeps its original station. For a boundary bit there
are two more ends, on opposite sides of the attached identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (G : Diagram F x y)
local notation "E" => (Border.attach (ident F x y) G)

def axis : (E).End → Option Bool × G.End
  | .inl (.inl i) => (some false, .inl (.inl i))
  | .inl (.inr (.inl e)) => (none, .inl (.inr e))
  | .inl (.inr (.inr (.inl i))) => (none, .inl (.inl i))
  | .inl (.inr (.inr (.inr j))) => (some true, .inr (.inl j))
  | .inr (.inl j) => (some false, .inr (.inl j))
  | .inr (.inr (.inl e)) => (none, .inr (.inr e))
  | .inr (.inr (.inr (.inl i))) => (some true, .inl (.inl i))
  | .inr (.inr (.inr (.inr j))) => (none, .inr (.inl j))

def real : G.End → (E).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inr (.inr e) => .inr (.inr (.inl e))

def copy : Bool → slots x ⊕ slots y → (E).End
  | false, i => boundaryEnd E i
  | true, .inl i => .inr (.inr (.inr (.inl i)))
  | true, .inr j => .inl (.inr (.inr (.inr j)))

theorem axis_real (q : G.End) : axis G (real G q) = (none, q) := by rcases q with (_|_)|(_|_) <;> rfl
theorem axis_copy (b : Bool) (i : slots x ⊕ slots y) :
    axis G (copy G b i) = (some b, boundaryEnd G i) := by cases b <;> cases i <;> rfl

theorem covered (t : (E).End) : (∃ q, t = real G q) ∨ (∃ b i, t = copy G b i) := by
  rcases t with (i|e|i|j)|(j|e|i|j)
  · exact .inr ⟨false, .inl i, rfl⟩
  · exact .inl ⟨.inl (.inr e), rfl⟩
  · exact .inl ⟨.inl (.inl i), rfl⟩
  · exact .inr ⟨true, .inr j, rfl⟩
  · exact .inr ⟨false, .inr j, rfl⟩
  · exact .inl ⟨.inr (.inr e), rfl⟩
  · exact .inr ⟨true, .inl i, rfl⟩
  · exact .inl ⟨.inr (.inl j), rfl⟩

theorem axis_inj : Function.Injective (axis G) := by
  intro i j h
  rcases covered G i with ⟨_, rfl⟩|⟨_, _, rfl⟩ <;> rcases covered G j with ⟨_, rfl⟩|⟨_, _, rfl⟩ <;>
    simp only [axis_real, axis_copy, Prod.mk.injEq, reduceCtorEq, Option.some.injEq,
      (boundaryEnd G).injective.eq_iff, true_and, false_and] at h
  · rw [h]
  · rw [h.1, h.2]

theorem station_real (q : G.End) : (E).station (real G q) = Sum.inl (G.station q) := by
  rcases q with (_|_)|(_|_) <;> rfl

theorem station_copy (b : Bool) (i : slots x ⊕ slots y) : (E).station (copy G b i) = Sum.inr i := by
  cases b <;> cases i <;> rfl

theorem factor_real (v : G.V) (w : (E).End → Bool) :
    (E).weight (.inl v) (w ∘ .inl) (w ∘ .inr) =
      G.weight v (w ∘ real G ∘ .inl) (w ∘ real G ∘ .inr) := by
  unfold Diagram.weight
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · change w (.inl (Border.merge _ _ _ _ (.inl (G.src ⟨v, i⟩)))) = w (real G (.inl (G.src ⟨v, i⟩)))
    cases G.src ⟨v, i⟩ <;> rfl
  · change w (.inr (((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))
      (Border.merge _ _ _ _ (.inl (G.dst ⟨v, i⟩))))) = w (real G (.inr (G.dst ⟨v, i⟩)))
    cases G.dst ⟨v, i⟩ <;> rfl

theorem factor_copy (i : slots x ⊕ slots y) (w : (E).End → Bool) :
    (E).weight (.inr i) (w ∘ .inl) (w ∘ .inr) =
      if w (copy G false i) = w (copy G true i) then 1 else 0 := by
  cases i
  · rfl
  · simp only [eq_comm (a := w (copy G false _))]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

/-! # Local labels and peer addresses of active rows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} (C : Cells P a g H T L)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r P.diagram)
  {m d k u : ℕ} (bin : P.diagram.V → Fin H) (w : (Frame S m d a k u).obj)

local notation "N" => scheme S m d a k u
local notation "out" => encode S w

abbrev rowAt (w : (Frame S m d a k u).obj) (t : B m × B a) := (w t.1).2 t.2

/-- Agreement of the transmitted rows with the original incidence
data, expressed entirely in short addresses. -/
structure Manifest where
  cell : C.A ↪ B m × B a
  number : Option (Fin H) ↪ B k
  zero : number none = 0
  rank : P.diagram.V → B u
  one : ∀ i j, 0 < P.diagram.arity i → 0 < P.diagram.arity j → C.cell i = C.cell j → rank i = rank j → i = j
  first : ∀ i, (p.vertex i).2.2 = 0
  slot_eq : ∀ i, 0 < P.diagram.arity i → slot S (rowAt w (cell (C.cell i))) (rank i) = number (some (bin i))
  pattern_eq : ∀ i, 0 < P.diagram.arity i →
    label S (rowAt w (cell (C.cell i))) (rank i) = S.pattern r (p.vertex i)
  appears : ∀ t j, slot S (rowAt w t) j ≠ 0 → ∃ i, 0 < P.diagram.arity i ∧ cell (C.cell i) = t ∧ rank i = j
  index : B m → B m → B d
  stay : ∀ v, index v v = 0
  self : ∀ v, (w v).1 0 = v
  peer : ∀ i s j t, 0 < S.width r (p.vertex i, s) → S.peer r (p.vertex i, s) = some (p.vertex j, t) →
    let v := cell (C.cell i)
    let v' := cell (C.cell j)
    ((rowAt w v (rank i)).2.2 s = (index v.1 v'.1, number (some (bin j)), rank j)) ∧
      (w v.1).1 (index v.1 v'.1) = v'.1 ∧ v.2 = v'.2

namespace Manifest
variable {C p bin w} (A : Manifest C p bin w)

abbrev address (v : P.diagram.V) := A.cell (C.cell v)
abbrev row (v : P.diagram.V) := rowAt w (A.address v)
abbrev mobile (v : P.diagram.V) := A.number (some (bin v))

theorem mobile_ne (v : P.diagram.V) : A.mobile v ≠ 0 :=
  fun h => Option.some_ne_none _ (A.number.injective (h.trans A.zero.symm))

def seat : C.Slot ↪ (N).Vtx :=
  (A.cell.prodMap A.number).trans (Equiv.prodAssoc _ _ _).toEmbedding

abbrev vertex : (C.stations bin).V ↪ (N).Vtx := (Function.Embedding.subtype _).trans A.seat
abbrev idSlot (f : Option Bool) (v : P.diagram.V) := f.elim (A.mobile v) (fun _ => 0)
def place (f : Option Bool) (v : P.diagram.V) : (N).Vtx := ((A.address v).1, (A.address v).2, A.idSlot f v)
def span (f : Option Bool) (v : P.diagram.V) (s : B S.e) : (N).Span :=
  (A.place f v, Parcel.index _ _ (f.getD false, A.rank v, s))

theorem positive {v : P.diagram.V} {s : B S.e} (hw : 0 < S.width r (p.vertex v, s)) :
    0 < P.diagram.arity v := by
  have ht : Nonempty (P.diagram.Port v) := ⟨(p.pin v).symm ⟨s, ⟨0, hw⟩⟩⟩
  simpa [Diagram.Port, Diagram.arity] using Fintype.card_pos_iff.mpr ht

theorem raw_length {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) :
    (label S (A.row v) (A.rank v)).width 0 s = S.width r (p.vertex v, s) := by
  rw [A.pattern_eq v hv, Scheme.width, A.first]

theorem raw_external {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) :
    external S (A.row v) (A.rank v) s ↔ S.peer r (p.vertex v, s) = none := by
  unfold external Scheme.peer
  rw [A.pattern_eq v hv, A.first]
  exact Option.map_eq_none_iff.symm

theorem accept {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    accepts S (A.row v) (A.idSlot f v) (f.getD false) (A.rank v) s := by
  unfold accepts
  rw [A.slot_eq v hv]
  refine ⟨A.mobile_ne v, ?_⟩
  cases f with
  | none => exact .inr ⟨rfl, rfl⟩
  | some b => exact .inl ⟨rfl, (A.raw_external hv s).mpr (hf (Option.some_ne_none _))⟩

theorem length_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    length S (A.row v) (A.idSlot f v) (f.getD false, A.rank v, s) = S.width r (p.vertex v, s) := by
  rw [length, if_pos (A.accept hv s f hf), A.raw_length hv s]

theorem width_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    (N).width out (A.span f v s) = S.width r (p.vertex v, s) := by
  rw [Scheme.width, pattern_encode]
  simpa only [span, place, pattern, size, Equiv.symm_apply_apply] using A.length_eq hv s f hf

theorem dir_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool) :
    (N).direction out (A.span f v s) =
      cond (f.getD false) (!(S.direction r (p.vertex v, s))) (S.direction r (p.vertex v, s)) := by
  rw [Scheme.direction, pattern_encode]
  simp only [span, place, pattern, Equiv.symm_apply_apply, side]
  rw [Scheme.direction, A.first]
  exact congrArg (fun l : Pattern F _ _ _ => cond (f.getD false) (!(l.direction 0 s)) (l.direction 0 s))
    (A.pattern_eq v hv)

theorem span_inj {v v' : P.diagram.V} {s s' : B S.e} {f f' : Option Bool}
    (hv : 0 < P.diagram.arity v) (hv' : 0 < P.diagram.arity v')
    (he : A.span f v s = A.span f' v' s') : f = f' ∧ v = v' ∧ s = s' := by
  have hl : A.address v = A.address v' := congrArg (fun t : (N).Span => (t.1.1, t.1.2.1)) he
  have ht : A.idSlot f v = A.idSlot f' v' := congrArg (fun t : (N).Span => t.1.2.2) he
  obtain ⟨hb, hr⟩ := Prod.mk.inj ((Parcel.index u S.e).injective (congrArg Prod.snd he))
  have hvv := A.one _ _ hv hv' (A.cell.injective hl) (Prod.mk.inj hr).1
  refine ⟨?_, hvv, (Prod.mk.inj hr).2⟩
  cases f <;> cases f'
  · rfl
  · exact ((A.mobile_ne v) ht).elim
  · exact ((A.mobile_ne v') ht.symm).elim
  · exact congrArg some hb

private theorem split_span (i : B m) (l : B a) (j : B k) (b : Bool) (x : B u) (s : B S.e)
    (ht : 0 < (N).width out ((i, l, j), Parcel.index _ _ (b, x, s))) :
    accepts S (rowAt w (i, l)) j b x s ∧ 0 < (label S (rowAt w (i, l)) x).width 0 s := by
  have e : (N).width out ((i, l, j), Parcel.index _ _ (b, x, s)) = length S (rowAt w (i, l)) j (b, x, s) := by
    rw [Scheme.width, pattern_encode]
    simp only [pattern, size, Equiv.symm_apply_apply, rowAt]
  have h := ht.trans_eq e
  unfold length at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact (lt_irrefl _ h).elim

theorem used (t : (N).Span) (ht : 0 < (N).width out t) :
    ∃ f v s, A.span f v s = t ∧ 0 < S.width r (p.vertex v, s) ∧
      (f ≠ none → S.peer r (p.vertex v, s) = none) := by
  obtain ⟨⟨i, l, j⟩, q⟩ := t
  obtain ⟨⟨b, x, s⟩, rfl⟩ := (Parcel.index u S.e).surjective q
  obtain ⟨ha, ht'⟩ := split_span i l j b x s ht
  clear ht
  obtain ⟨v, hv, he, hr⟩ := A.appears (i, l) x ha.1
  have hw : 0 < S.width r (p.vertex v, s) := by
    rw [← A.raw_length hv, hr]
    unfold row address
    rw [he]; exact ht'
  have e : A.row v = rowAt w (i, l) := congrArg (rowAt w) he
  obtain ⟨rfl, hp⟩|⟨hj, rfl⟩ := ha.2
  · refine ⟨some b, v, s, ?_, hw, fun _ => (A.raw_external hv s).mp ?_⟩
    · simp only [span, place, address, he, hr]; rfl
    · rw [e, hr]; exact hp
  · have hm : A.mobile v = j := by
      rw [show A.mobile v = slot S (A.row v) (A.rank v) from (A.slot_eq v hv).symm, e, hr]
      exact hj.symm
    refine ⟨none, v, s, ?_, hw, by simp⟩
    simp only [span, place, address, he, hr, idSlot, Option.elim_none, hm]; rfl

end Manifest
end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

/-! # The address of each physical wire end after merging -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

abbrev stub (p : S.Presentation r P.diagram) (q : (G).End) := (p.toSeating.ends q).1.2

theorem old (p : S.Presentation r P.diagram) (q : (G).End) :
    (p.toSeating.ends q).1 = (p.vertex ((G).station q), stub p q) := Prod.ext (p.end_station q) rfl

theorem live (p : S.Presentation r P.diagram) (q : (G).End) : 0 < (G).arity ((G).station q) :=
  positive ((old p q) ▸ (p.toSeating.ends q).2.pos)

def destination (t : (E).End) : (N).Span :=
  let z := axis G t
  A.span z.1 ((G).station z.2) (stub p z.2)

theorem is_exposed (p : S.Presentation r P.diagram) (t : (E).End) :
    (axis G t).1 ≠ none → S.peer r (p.toSeating.ends (axis G t).2).1 = none := by
  rcases covered G t with ⟨q, rfl⟩|⟨b, i, rfl⟩
  · simp only [axis_real]; exact fun he => (he rfl).elim
  · rw [axis_copy]; exact fun _ => (p.no_peer _).mpr ⟨i, rfl⟩

theorem destination_size (t : (E).End) :
    (N).width out (A.destination t) = S.width r (p.toSeating.ends (axis G t).2).1 := by
  have h := is_exposed p t
  rw [old p] at h ⊢
  exact A.width_eq (live p _) _ _ h

def route (t : (E).End) : (N).Pin out :=
  ⟨A.destination t, (p.toSeating.ends (axis G t).2).2.cast (A.destination_size t).symm⟩

theorem route_inj : Function.Injective A.route := by
  intro i j h
  have he : A.destination i = A.destination j := congrArg Sigma.fst h
  have hi := live p (axis G i).2
  have hj := live p (axis G j).2
  obtain ⟨hd, hv, hs⟩ := A.span_inj hi hj he
  apply axis_inj G
  refine Prod.ext hd (p.toSeating.ends.injective ?_)
  have ht : (p.toSeating.ends (axis G i).2).1 = (p.toSeating.ends (axis G j).2).1 :=
    by rw [old p (axis G i).2, old p (axis G j).2, hv, hs]
  exact Sigma.ext ht ((Fin.heq_ext_iff (congrArg (S.width r) ht)).mpr
    (congrArg (fun t : (N).Pin out => t.2.val) h))

theorem route_surj : Function.Surjective A.route := by
  rintro ⟨s, j⟩
  obtain ⟨f, v, b, rfl, hw, hb⟩ := A.used s j.pos
  let q : S.Pin r := ⟨(p.vertex v, b), j.cast (A.width_eq (positive hw) b f hb)⟩
  let i := p.toSeating.ends.symm q
  have hi : p.toSeating.ends i = q := p.toSeating.ends.apply_symm_apply q
  have hv : (G).station i = v :=
    p.vertex.injective ((p.end_station i).symm.trans (congrArg (fun z : S.Pin r => z.1.1) hi))
  have hq : ∃ t, axis G t = (f, i) := by
    cases f with
    | none => exact ⟨real G i, axis_real G _⟩
    | some c =>
      obtain ⟨l, hl⟩ := (p.no_peer i).mp (by rw [hi]; exact hb (Option.some_ne_none _))
      exact ⟨copy G c l, (axis_copy G _ _).trans (Prod.ext rfl hl)⟩
  obtain ⟨t, ht⟩ := hq
  have hd : A.destination t = A.span f v b := by
    unfold destination
    rw [ht]
    dsimp only
    rw [hv, show stub p i = b from congrArg (fun z : S.Pin r => z.1.2) hi]
  refine ⟨t, Sigma.ext hd ((Fin.heq_ext_iff (congrArg ((N).width out) hd)).mpr ?_)⟩
  change (p.toSeating.ends (axis G t).2).2.val = j.val
  rw [ht, hi]; rfl

theorem location (t : (E).End) : (A.route t).1.1 = A.seat (C.seat bin ((E).station t)) := by
  change A.place _ _ = _
  rcases covered G t with ⟨i, rfl⟩|⟨b, j, rfl⟩
  · rw [axis_real, station_real]
    rfl
  · rw [axis_copy, station_copy, station_boundary]
    exact congrArg (fun k => ((A.address (portEnd G j)).1, (A.address (portEnd G j)).2, k)) A.zero.symm

theorem direction (hd : p.Directed) (t : (E).End) : (N).direction out (A.route t).1 = t.isRight := by
  rw [show (A.route t).1 = A.destination t from rfl, destination, A.dir_eq (live p _), ← old, hd]
  rcases t with (_|_|_|_)|(_|_|_|_) <;> rfl

variable (sep : (Cells.before P).Separated (C.seat bin))

def ends : (C.stations bin).End ≃ (N).Pin out :=
  sep.ends.symm.trans (Equiv.ofBijective A.route ⟨A.route_inj, A.route_surj⟩)

theorem ends_at (t : (E).End) : A.ends sep (sep.ends t) = A.route t :=
  congrArg A.route (sep.ends.symm_apply_apply t)

theorem station (t : (C.stations bin).End) :
    (A.ends sep t).1.1 = A.vertex ((C.stations bin).station t) := by
  obtain ⟨q, rfl⟩ := sep.ends.surjective t
  rw [ends_at, location, ← sep.station]
  rcases q with (_|_)|(_|_) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Linking spans at a merged station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

def Leads (q t : (N).Span) : Prop :=
  (N).peer out q = some t ∧ (N).arc out q = some (A.index q.1.1 t.1.1, t.1.2.2)

abbrev localLink (q : (N).Span) := ((N).pattern out q.1).peer q.1.2.2 q.2

private theorem leads_of {q t : (N).Span}
    (h : localLink (w := w) q = some (A.index q.1.1 t.1.1, t.1.2.2, t.2))
    (hn : (w q.1.1).1 (A.index q.1.1 t.1.1) = t.1.1) (hb : q.1.2.1 = t.1.2.1) :
    A.Leads q t := by
  unfold localLink at h
  unfold Leads Scheme.peer Scheme.arc Pattern.target
  rw [h]
  simp only [Option.map_some, Parcel.encode, hn, hb, and_self]

theorem local_link (f : Option Bool) (v : (G).V) (s : B S.e) :
    localLink (w := w) (A.span f v s) =
      Parcel.link S (A.row v) (A.idSlot f v) (f.getD false, A.rank v, s) := by
  unfold localLink
  rw [pattern_encode]
  simp only [span, place, pattern, Equiv.symm_apply_apply, row, rowAt]

variable {i j : P.diagram.V} {s t : B S.e}

theorem joined (hw : 0 < S.width r (p.vertex i, s)) (he : S.peer r (p.vertex i, s) = some (p.vertex j, t)) :
    A.Leads (A.span none i s) (A.span none j t) := by
  obtain ⟨hp, hn, hb⟩ := A.peer i s j t hw he
  apply A.leads_of _ hn hb
  have hi := positive hw
  have ht : ∃ d k, (label S (A.row i) (A.rank i)).peer 0 s = some (d, k, t) := by
    rw [A.pattern_eq _ hi, ← A.first i]
    obtain ⟨⟨d, k, e⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp he
    have : e = t := congrArg Prod.snd h₂
    subst e
    exact ⟨_, _, h₁⟩
  obtain ⟨l, k, hk⟩ := ht
  rw [A.local_link, Parcel.link, A.length_eq hi s none (by simp), if_pos hw]
  change (if A.mobile i = 0 then _ else _) = _
  rw [if_neg (A.mobile_ne i), hk]
  dsimp only
  rw [show (A.row i (A.rank i)).2.2 s = _ from hp]
  rfl

theorem exposed (hw : 0 < S.width r (p.vertex i, s)) (he : S.peer r (p.vertex i, s) = none) :
    (N).peer out (A.span (some false) i s) = none ∧
      A.Leads (A.span none i s) (A.span (some true) i s) ∧
      A.Leads (A.span (some true) i s) (A.span none i s) := by
  have hi := positive hw
  have hg := (A.raw_external hi s).mpr he
  have hn : (w (A.address i).1).1 (A.index (A.address i).1 (A.address i).1) = (A.address i).1 := by
    rw [A.stay, A.self]
  have hl (b : Option Bool) := A.length_eq hi s b (fun _ => he)
  constructor
  · change (localLink (w := w) _).map _ = _
    rw [A.local_link, Parcel.link, hl, if_pos hw]
    simp [idSlot]
  constructor
  · refine A.leads_of ?_ hn rfl
    rw [A.local_link, Parcel.link, hl, if_pos hw]
    change (if A.mobile i = 0 then _ else _) = _
    rw [if_neg (A.mobile_ne i), hg]
    simp only [span, place, A.stay]
    rfl
  · refine A.leads_of ?_ hn rfl
    rw [A.local_link, Parcel.link, hl, if_pos hw]
    simp only [idSlot, Option.elim_some, ite_true, Option.getD_some, span, place, A.stay]
    rw [show slot S (A.row i) (A.rank i) = A.mobile i from A.slot_eq i hi]
    rfl

theorem unused {q : (N).Span} (h : ¬0 < (N).width out q) : (N).peer out q = none := by
  rw [Scheme.width, pattern_encode] at h
  simp only [pattern, size] at h
  rw [Scheme.peer, pattern_encode]
  change (Parcel.link _ _ _ _).map _ = none
  unfold Parcel.link
  rw [if_neg h]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Peer alignment in the merged network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

def Bond (i j : (E).End) : Prop :=
  A.Leads (A.route i).1 (A.route j).1 ∧ A.Leads (A.route j).1 (A.route i).1 ∧
    (N).width out (A.route i).1 = (N).width out (A.route j).1 ∧
    (A.route i).2.val = (A.route j).2.val

theorem Bond.swap {i j : (E).End} (e : A.Bond i j) : A.Bond j i :=
  ⟨e.2.1, e.1, e.2.2.1.symm, e.2.2.2.symm⟩

theorem real_span (i : (G).End) :
    (A.route (real G i)).1 = A.span none ((G).station i) (stub p i) := by
  simp only [route, destination, axis_real]

theorem copy_span (b : Bool) (i : slots x ⊕ slots y) :
    (A.route (copy G b i)).1 = A.span (some b) (portEnd G i) (stub p (boundaryEnd G i)) := by
  simp only [route, destination, axis_copy, station_boundary]

theorem routed_width (i : (E).End) :
    (N).width out (A.route i).1 = S.width r (p.toSeating.ends (axis G i).2).1 :=
  A.destination_size i

theorem offset (i : (E).End) : (A.route i).2.val = (p.toSeating.ends (axis G i).2).2.val := rfl

private theorem bond_old (z : (G).E) :
    A.Bond (real G (.inl (.inr z))) (real G (.inr (.inr z))) := by
  have h := p.internal z
  have b := p.proper _ _ h.1
  have go {i j : (G).End} (he : S.peer r (p.toSeating.ends i).1 = some (p.toSeating.ends j).1) :
      A.Leads (A.route (real G i)).1 (A.route (real G j)).1 := by
    rw [old p i, old p j] at he
    rw [real_span, real_span]
    exact A.joined ((old p i) ▸ (p.toSeating.ends i).2.pos) he
  refine ⟨go h.1, go b.1, ?_, ?_⟩
  · rw [routed_width, routed_width, axis_real, axis_real]; exact b.2.1
  · rw [offset, offset, axis_real, axis_real]; exact h.2

private theorem bond_copy (i : slots x ⊕ slots y) :
    (N).peer out (A.route (copy G false i)).1 = none ∧
      A.Bond (real G (boundaryEnd G i)) (copy G true i) := by
  let q := boundaryEnd G i
  have he := (p.no_peer q).mpr ⟨i, rfl⟩
  have hw := (p.toSeating.ends q).2.pos
  rw [old p q] at he hw
  obtain ⟨h₁, h₂, h₃⟩ := A.exposed hw he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [copy_span, ← station_boundary]; exact h₁
  · rw [real_span, copy_span, ← station_boundary]; exact h₂
  · rw [real_span, copy_span, ← station_boundary]; exact h₃
  · rw [routed_width, routed_width, axis_real, axis_copy]
  · rw [offset, offset, axis_real, axis_copy]

theorem internal (i : (E).E) : A.Bond (.inl (.inr i)) (.inr (.inr i)) := by
  rcases i with z|i|j
  · exact A.bond_old z
  · exact (A.bond_copy (.inl i)).2
  · exact ((A.bond_copy (.inr j)).2.swap A)

theorem outside (i : slots x ⊕ slots y) :
    (N).peer out (A.route (boundaryEnd E i)).1 = none := (A.bond_copy i).1

private theorem reciprocal {q t : (N).Span} (he : (N).peer out q = some t) :
    ∃ i j : (E).End, (A.route i).1 = q ∧ (A.route j).1 = t ∧ A.Bond i j ∧ i.isRight ≠ j.isRight := by
  have hq : 0 < (N).width out q := by
    by_contra hn
    rw [unused hn] at he
    contradiction
  obtain ⟨i, hi⟩ := A.route_surj ⟨q, ⟨0, hq⟩⟩
  have hw : (A.route i).1 = q := congrArg Sigma.fst hi
  rw [← hw] at he
  rcases i with (i|i)|(i|i)
  · exact (Option.some_ne_none t (he.symm.trans (A.outside (.inl i)))).elim
  · have e := A.internal i
    exact ⟨_, _, hw, Option.some.inj (e.1.1.symm.trans he), e, Bool.false_ne_true⟩
  · exact (Option.some_ne_none t (he.symm.trans (A.outside (.inr i)))).elim
  · have e := (A.internal i).swap A
    exact ⟨_, _, hw, Option.some.inj (e.1.1.symm.trans he), e, Ne.symm Bool.false_ne_true⟩

include A in
theorem proper (hd : p.Directed) : (N).Proper out := by
  intro i j he
  obtain ⟨s, t, rfl, rfl, b, hn⟩ := A.reciprocal he
  exact ⟨b.2.1.1, b.2.2.1, by rwa [A.direction hd, A.direction hd]⟩

theorem arc_eq (i : (N).Span) :
    (N).arc out i = ((N).peer out i).map (fun q => (A.index i.1.1 q.1.1, q.1.2.2)) := by
  cases h : (N).peer out i with
  | none =>
    have he := Scheme.destination (r := out) i
    rw [h, Option.map_none] at he
    exact Option.map_eq_none_iff.mp he.symm
  | some t =>
    obtain ⟨s, u, rfl, rfl, b, _⟩ := A.reciprocal h
    exact b.1.2

include A in
theorem resolved : (N).Resolved out := by
  intro v i j _ _ h
  rw [A.arc_eq, A.arc_eq]
  simpa only [Option.map_map, Function.comp_def] using
    congrArg (Option.map (fun y : (N).Vtx => (A.index v.1 y.1, y.2.2))) h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-!
# Enumerating active rows in one colony

The temporary sheet contains the label, counter and elected interval
of every suffix. The record sent to the next stage keeps only active
rows and replaces remote host names by indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} (D : Template F) (n : ℕ)

abbrev Sheet := Format.vec n (.pair (.addr D.scheme.ℓ) (.pair (.addr D.count) (.addr (n + 1))))

theorem sheet_width : (D.Sheet n).width = 2 ^ n * (D.scheme.ℓ + (D.count + (n + 1))) := by
  simp only [Sheet, Format.width_vec, Format.width_pair, Format.width_addr]
  exact congrArg (fun x => 2 ^ n * (D.scheme.ℓ + (D.count + x))) (Format.width_addr (n + 1))

namespace Sheet

variable {n} (c : (D.Sheet n).obj)

def weights (j : B n) (i : B n) := if (c i).2.2 = (c j).2.2 then D.load (c i).2.1 else 0

def list (u : ℕ) (l : B n → ℝ) (i : B n) : B u :=
  let s := Presents.Plan.active l
  if h : i ∈ s ∧ s.card ≤ 2 ^ u then Fin.castLE h.2 (s.equivFin ⟨i, h.1⟩) else 0

theorem list_inj (u : ℕ) (l : B n → ℝ) (hl : (Presents.Plan.active l).card ≤ 2 ^ u) :
    Set.InjOn (list u l) (Presents.Plan.active l) := by
  intro i hi j hj h
  let s := Presents.Plan.active l
  have he (x : B n) (hx : x ∈ s) : list u l x = Fin.castLE hl (s.equivFin ⟨x, hx⟩) :=
    dif_pos (show x ∈ s ∧ s.card ≤ 2 ^ u from ⟨hx, hl⟩)
  rw [he i hi, he j hj] at h
  exact congrArg Subtype.val (s.equivFin.injective ((Fin.castLE_injective hl) h))

abbrev rank (u : ℕ) (j : B n) := list u (weights D c j) j
abbrev bins (H T : ℕ) (hH : 0 < H) (j : B n) := Cells.chooseBin H T hH (weights D c j) j
abbrev slots (H : ℕ) := Nat.clog 2 (H + 1)

def number (H : ℕ) : Option (Fin H) ↪ B (slots H) :=
  ((finSuccEquiv H).symm.toEmbedding).trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

theorem number_none (H : ℕ) : number H none = 0 := by apply Fin.ext; rfl

def live (j : B n) := Nonempty ((D.scheme.decode (c j).1).Pin 0)

def eligible (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) : Prop :=
  live D c j ∧ (c j).2.2 = z ∧ rank D c u j = b

def find (u : ℕ) (z : B (n + 1)) (b : B u) : Option (B n) :=
  if h : ∃ j, eligible D c u z b j then some h.choose else none

theorem find_spec (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) (he : find D c u z b = some j) :
    eligible D c u z b j := by
  unfold find at he
  split at he
  · rename_i h
    rw [← Option.some.inj he]
    exact h.choose_spec
  · contradiction

variable (H T : ℕ) (hH : 0 < H) (u d : ℕ)
  (neigh : B D.scheme.d → (D.Sheet n).obj)
  (nav : B (n + 1) → B D.scheme.d → B (n + 1) → B d)

def target (j : B n) (s : B D.scheme.e) : (Parcel.destination d (slots H) u).obj :=
  match (D.scheme.decode (c j).1).peer 0 s with
  | none => (0, 0, 0)
  | some t =>
    let w := neigh t.1
    (nav (c j).2.2 t.1 (w j).2.2, number H (some (bins D w H T hH j)), rank D w u j)

def record (z : B (n + 1)) : (Parcel.record D.scheme d (slots H) u).obj := fun i =>
  match find D c u z i with
  | none => (0, 0, fun _ => (0, 0, 0))
  | some j => (number H (some (bins D c H T hH j)), (c j).1, target D c H T hH u d neigh nav j)

end Sheet

variable [Field F] (a : ℕ) (ha : a < D.scheme.h) (g H T : ℕ) (r : D.format.obj)
local notation "q" => D.scheme.h - a

def sheet (v : B D.scheme.m) (x : B a) : (D.Sheet q).obj := fun j =>
  let i := D.position a ha.le x j
  ((r.1 v).2 i, D.counter r v i, Presents.Plan.labels (D := D) (r := r) (ha := ha)
    (g := g) (H := H) (T := T) v x j)

abbrev childInput := Child.fromGroup (D.groups a ha.le r) false
abbrev binNav := Child.neighbors q g (D.childInput a ha r)
abbrev childM := D.scheme.m + ((D.scheme.h - a) + 1)
abbrev childD := Child.nextWidth (D.scheme.h - a) g D.scheme.d

def childFrame (hH : 0 < H) (u : ℕ) : (Parcel.Frame D.scheme (D.childM a) (D.childD a g) a (Sheet.slots H) u).obj :=
  let Z := D.binNav a ha g r
  let y := Match.rowIndex D.scheme.m (q + 1)
  let f := D.sheet a ha g H T r
  fun i => (Z i, fun j => Sheet.record D (f (y i).1 j) H T hH u _
    (fun s => f (D.nav r (y i).1 s) j)
    (fun l s l' => Child.index Z (y.symm ((y i).1, l)) (y.symm (D.nav r (y i).1 s, l')))
    (y i).2)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Prepare.Contacts -/

/-! # Recovering occupied rows and their ranks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a u : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "old" => P.diagram
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "colony" => G.group.Colony
local notation "page" => D.sheet a ha g H T r

abbrev parent (i : (old).V) := p.host (P.place i).1
abbrev prefixOf (i : (old).V) := cellIndex _ (ancestor ha.le (P.place i).2)
abbrev sheetAt (i : (old).V) := page (parent (p := p) i) (prefixOf (ha := ha) i)
abbrev rank (u : ℕ) (i : (old).V) := Sheet.list u (G.weight (G.col i)) (suffixOf i)

def cellAddr : colony ↪ B (D.childM a) × B a :=
  ((⟨G.group.site, G.group.site_injective⟩ : colony ↪ _).trans splitSite.toEmbedding).trans
    ((Child.host p.host n).prodMap (cellIndex _).toEmbedding)

local notation "base" => (parent (p := p))
local notation "top" => (prefixOf (P := P) (ha := ha))
local notation "atSheet" => (sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))

theorem cell_parts (i : (old).V) :
    G.cellAddr (G.col i) = ((Match.rowIndex D.scheme.m (n + 1)).symm (base i, G.interval (G.col i)), top i) := rfl

omit [Field F] in
private theorem position_inj : Function.Injective
    (fun t : B a × B n => D.position a ha.le t.1 t.2) :=
  ((cellIndex _).injective.comp (splitCell a ha.le).symm.injective).comp
    (((cellIndex a).symm.prodCongr (cellIndex n).symm).injective)

theorem given (i : (old).V) : p.pres.vertex i = (base i, D.position a ha.le (top i) (suffixOf i), 0) := by
  rw [p.vertex]
  have ht : D.position a ha.le (top i) (suffixOf i) = cellIndex _ (P.place i).2 := by
    unfold position prefixOf row
    simp only [Equiv.symm_apply_apply]
    exact congrArg (cellIndex _) ((splitCell a ha.le).symm_apply_apply (P.place i).2)
  rw [ht]

theorem row_label (i : (old).V) : D.scheme.decode (atSheet i (suffixOf i)).1 =
    D.scheme.pattern r.1 (p.pres.vertex i) := by rw [given (ha := ha)]; rfl

theorem row_interval (i : (old).V) :
    (atSheet i (suffixOf i)).2.2 = G.interval (G.col i) :=
  G.tag (occurrence (ha := ha) i).1 (occurrence (ha := ha) i).2

theorem row_weights (i : (old).V) :
    Sheet.weights D (atSheet i) (suffixOf i) = G.weight (G.col i) := by
  rw [← G.profile_eq]
  funext j
  unfold Sheet.weights
  rw [G.row_interval]
  rfl

theorem row_rank (i : (old).V) :
    Sheet.rank D (atSheet i) u (suffixOf i) = G.rank u i := congrArg (fun l => Sheet.list _ l _) (G.row_weights i)

theorem row_live (i : (old).V) (hi : 0 < (old).arity i) : Sheet.live D (atSheet i) (suffixOf i) := by
  have h : Nonempty ((old).Port i) := Fintype.card_pos_iff.mp (by simpa [Diagram.Port, Diagram.arity] using hi)
  have h' : Nonempty (D.scheme.LocalPin r.1 (p.pres.vertex i)) := h.map (p.pres.pin i)
  rw [given (ha := ha)] at h'
  exact h'

theorem live_row (v : B D.scheme.m) (l : B a) (j : B n) (hw : Sheet.live D (page v l) j) :
    ∃ i, 0 < (old).arity i ∧ base i = v ∧ top i = l ∧ suffixOf i = j := by
  let v' : D.scheme.Vtx := (v, D.position a ha.le l j, 0)
  have hv : Nonempty (D.scheme.LocalPin r.1 v') := hw
  obtain ⟨z⟩ := hv
  obtain ⟨i, hi⟩ := p.pres.cover (D.scheme.port r.1 v' z)
  change p.pres.vertex i = v' at hi
  have h₁ : 0 < (old).arity i := Parcel.Manifest.positive (s := z.1) (by rw [hi]; exact z.2.pos)
  rw [given (ha := ha)] at hi
  have he := Prod.mk.inj hi
  have h₂ : (top i, suffixOf i) = (l, j) := position_inj (ha := ha) (Prod.mk.inj he.2).1
  exact ⟨i, h₁, he.1, Prod.mk.inj h₂⟩

variable (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

theorem row_bin (i : (old).V) :
    Sheet.bins D (atSheet i) H T hH (suffixOf i) = G.bin hg hH hT ok hs i :=
  congrArg (fun l => Cells.chooseBin H T hH l (suffixOf i)) (G.row_weights i)

abbrev depth (H : ℕ) (θ : ℝ) := Nat.clog 2 ⌈(H : ℝ) / θ⌉₊

def Room (u : ℕ) : Prop := ∀ c, (active (G.weight c)).card ≤ 2 ^ u

include hg hH hT ok hs in
theorem room (hθ : 0 < θ) : G.Room (depth H θ) := fun c =>
  (G.active_card hg hH hT ok hs hθ c).trans (Nat.le_pow_clog (by decide) _)

theorem unique_rank (hw : G.Room u) (i j : (old).V) (hi : 0 < (old).arity i) (hj : 0 < (old).arity j)
    (he : G.col i = G.col j) (hr : G.rank u i = G.rank u j) : i = j := by
  have mem i (h : 0 < (old).arity i) : suffixOf i ∈ active (G.weight (G.col i)) :=
    mem_filter.mpr ⟨mem_univ _, (G.weight_at i).symm ▸ (Nat.cast_pos.mpr h).trans_le (P.cover i)⟩
  unfold rank at hr
  rw [he] at hr
  exact G.one (Prod.ext he (Sheet.list_inj u _ (hw _) (he ▸ mem i hi) (mem j hj) hr))

theorem eligible (v : B D.scheme.m) (l : B a) (z : B (n + 1)) (b : B u) (j : B n) :
    Sheet.eligible D (page v l) u z b j ↔
      ∃ i, 0 < (old).arity i ∧ G.cellAddr (G.col i) = ((Match.rowIndex _ _).symm (v, z), l) ∧
        G.rank u i = b ∧ suffixOf i = j := by
  constructor
  · rintro ⟨hl, hz, hr⟩
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := live_row (p := p) _ _ _ hl
    refine ⟨i, hi, ?_, (G.row_rank i).symm.trans hr, rfl⟩
    rw [G.cell_parts, ← G.row_interval]
    exact congrArg (fun z => ((Match.rowIndex _ _).symm (base i, z), top i)) hz
  · rintro ⟨i, hi, he, rfl, rfl⟩
    rw [G.cell_parts] at he
    obtain ⟨hp, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Match.rowIndex _ _).symm.injective hp)
    exact ⟨row_live i hi, G.row_interval i, G.row_rank i⟩

theorem found (hw : G.Room u) (i : (old).V) (hi : 0 < (old).arity i) :
    Sheet.find D (atSheet i) u (G.interval (G.col i)) (G.rank u i) = some (suffixOf i) := by
  have ht := G.eligible (base i) (top i) (G.interval (G.col i)) (G.rank u i)
  have ex : ∃ j, Sheet.eligible D (atSheet i) u (G.interval (G.col i)) (G.rank u i) j :=
    ⟨suffixOf i, (ht _).mpr ⟨i, hi, rfl, rfl, rfl⟩⟩
  rw [Sheet.find, dif_pos ex]
  obtain ⟨v, hv, he, hr, hl⟩ := (ht _).mp ex.choose_spec
  have hh := G.unique_rank hw v i hv hi (G.cellAddr.injective he) hr
  subst v
  exact congrArg some hl.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-! # Reading old and copied bits from the merged tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

def bit {F : Type} (S : Scheme F) (s : S.format.obj) (t : S.Pin s → Bool) (p : S.Span) (i : ℕ) :=
  if h : i < S.width s p then t ⟨p, ⟨i, h⟩⟩ else false

theorem bit_at {F : Type} (S : Scheme F) (s : S.format.obj) (t : S.Pin s → Bool) (p : S.Pin s) :
    bit S s t p.1 p.2.val = t p := by rw [bit, dif_pos p.2.isLt]

private def value {d k e : ℕ} (A : Pattern F d k e) (j : B k) (w : B e → ℕ → Bool) :=
  A.value j (fun s l => w s l.val)

omit [Field F] in
private theorem table_bit {S : Scheme F} (r : S.format.obj) (t : S.Pin r → Bool) (v : S.Vtx) :
    S.table r v (t ∘ S.port r v) = value (S.pattern r v) v.2.2 (fun s => bit S r t (v, s)) := by
  apply congrArg ((S.pattern r v).value v.2.2)
  funext j i
  exact (bit_at S r t ⟨(v, j), i⟩).symm

abbrev atRow (v : (N).Vtx) := rowAt w (v.1, v.2.1)
def bitsAt (v : (N).Vtx) (t : (N).Pin out → Bool) (b : Bool) (i : B u) (s : B S.e) :=
  bit (N) out t (v, Parcel.index _ _ (b, i, s))

theorem table_factor (v : (N).Vtx) (t : (N).Pin out → Bool) :
    (N).table out v (t ∘ (N).port out v) =
      ∏ i, factor S (atRow (w := w) v) v.2.2 (bitsAt v t) i := by
  rw [table_bit, pattern_encode]
  let R := atRow (w := w) v
  let f := fun s (i : Fin (size S R v.2.2 s)) => bit (N) out t (v, s) i.val
  change (∏ i, factor S R v.2.2 (read S R v.2.2 f) i) = _
  have h : read S R v.2.2 f = bitsAt v t := by
    funext b i s j
    let q := Parcel.index _ _ (b, i, s)
    have he : (N).width out (v, q) = size S R v.2.2 q := by rw [Scheme.width, pattern_encode]; rfl
    change (if h : j < size S R v.2.2 q then f q ⟨j, h⟩ else false) = bit (N) out t (v, q) j
    split
    · rfl
    · rename_i hh
      unfold bit
      rw [dif_neg (fun hj => hh (hj.trans_eq he))]
  rw [h]

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)

theorem real_at (q : (G).End) :
    bitsAt (A.place none ((G).station q)) t false (A.rank ((G).station q)) (stub p q) (p.toSeating.ends q).2.val =
      t (A.route (real G q)) := by
  have h := bit_at (N) out t (A.route (real G q))
  rw [offset, axis_real, real_span] at h
  exact h

theorem copy_at (q : slots x ⊕ slots y) (b : Bool) :
    bitsAt (A.place (some false) (portEnd G q)) t b (A.rank (portEnd G q))
       (stub p (boundaryEnd G q)) (p.toSeating.ends (boundaryEnd G q)).2.val =
      t (A.route (copy G b q)) := by
  have h := bit_at (N) out t (A.route (copy G b q))
  rw [offset, axis_copy, copy_span] at h
  exact h

def contribution (i : (E).V) := (E).weight i (t ∘ A.route ∘ .inl) (t ∘ A.route ∘ .inr)

theorem row_value (i : (G).V) (hi : 0 < (G).arity i) :
    factor S (A.row i) (A.mobile i) (bitsAt (A.place none i) t) (A.rank i) =
      A.contribution t (.inl i) := by
  have hn : slot S (A.row i) (A.rank i) = A.mobile i := A.slot_eq i hi
  rw [factor, hn, if_neg (A.mobile_ne i), if_neg (A.mobile_ne i), if_pos rfl]
  change value (label S (A.row i) (A.rank i)) 0 (bitsAt (A.place none i) t false (A.rank i)) =
    (E).weight (.inl i) ((t ∘ A.route) ∘ .inl) ((t ∘ A.route) ∘ .inr)
  rw [A.pattern_eq _ hi, ← A.first i, factor_real]
  let w' := t ∘ A.route ∘ real G ∘ p.toSeating.ends.symm
  have eq : w' ∘ p.toSeating.ends = t ∘ A.route ∘ real G :=
    funext fun j => congrArg (t ∘ A.route ∘ real G) (p.toSeating.ends.symm_apply_apply j)
  have he := p.weight_at w' i
  rw [← Function.comp_assoc w', ← Function.comp_assoc w', eq] at he
  refine Eq.trans ?_ he
  apply congrArg ((S.pattern r (p.vertex i)).value (p.vertex i).2.2)
  funext s l
  let q := p.toSeating.ends.symm ⟨(p.vertex i, s), l⟩
  have hp : p.toSeating.ends q = ⟨(p.vertex i, s), l⟩ := p.toSeating.ends.apply_symm_apply _
  have hs : (G).station q = i := p.vertex.injective ((p.end_station q).symm.trans
    (congrArg (fun z : S.Pin r => z.1.1) hp))
  have h := A.real_at t q
  rw [hs, stub, hp] at h
  exact h

def equal (i : slots x ⊕ slots y) : Prop := t (A.route (copy G false i)) = t (A.route (copy G true i))

theorem copy_value (q : slots x ⊕ slots y) :
    A.contribution t (.inr q) = if A.equal t q then 1 else 0 := by
  have he := factor_copy G q (t ∘ A.route)
  change A.contribution t (.inr q) = _ at he
  rw [he]
  by_cases h : A.equal t q
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

theorem check_value (i : (G).V) (hi : 0 < (G).arity i) :
    factor S (A.row i) 0 (bitsAt (A.place (some false) i) t) (A.rank i) =
      if ∀ q, portEnd G q = i → A.equal t q then 1 else 0 := by
  let w' := bitsAt (A.place (some false) i) t
  have h : (∀ s, external S (A.row i) (A.rank i) s →
      ∀ l : Fin ((label S (A.row i) (A.rank i)).width 0 s), w' false (A.rank i) s l = w' true (A.rank i) s l) ↔
      ∀ q, portEnd G q = i → A.equal t q := by
    have read' (q : slots x ⊕ slots y) (hq : portEnd G q = i) (b : Bool) :
        w' b (A.rank i) (stub p (boundaryEnd G q)) (p.toSeating.ends (boundaryEnd G q)).2.val =
          t (A.route (copy G b q)) := by
      unfold w'
      rw [← hq]
      exact A.copy_at t q b
    constructor
    · intro hc q hq
      let s := stub p (boundaryEnd G q)
      have hs : (p.toSeating.ends (boundaryEnd G q)).1 = (p.vertex i, s) := by
        rw [old, station_boundary, hq]
      have hn : external S (A.row i) (A.rank i) s := (A.raw_external hi s).mpr (by
        rw [← hs]; exact (p.no_peer _).mpr ⟨q, rfl⟩)
      let j := (p.toSeating.ends (boundaryEnd G q)).2.cast
        ((congrArg (S.width r) hs).trans (A.raw_length hi s).symm)
      exact (read' q hq false).symm.trans ((hc s hn j).trans (read' q hq true))
    · intro hc s hs j
      let z : S.Pin r := ⟨(p.vertex i, s), j.cast (A.raw_length hi s)⟩
      obtain ⟨q, hq⟩ := (p.no_peer (p.toSeating.ends.symm z)).mp (by
        rw [Equiv.apply_symm_apply]; exact (A.raw_external hi s).mp hs)
      have he := p.toSeating.ends.eq_symm_apply.mp hq
      have hiq : portEnd G q = i := by
        apply p.vertex.injective
        rw [← station_boundary, ← p.end_station, he]
      have eq := (read' q hiq false).trans ((hc q hiq).trans (read' q hiq true).symm)
      rw [stub, he] at eq
      exact eq
  have hn : slot S (A.row i) (A.rank i) ≠ 0 := (A.slot_eq i hi).trans_ne (A.mobile_ne i)
  unfold factor
  simp only [if_neg hn, ite_true]
  exact if_congr h rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Evaluating all the rows of a group -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w
open Finset

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)
  (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

private theorem copy_prod (i : (G).V) :
    (∏ q : {q // portEnd G q = i}, A.contribution t (.inr q.val)) =
      if ∀ q, portEnd G q = i → A.equal t q then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun q _ => (A.copy_value t _).trans (if_pos (h _ q.2))
  · rename_i h
    push Not at h
    obtain ⟨q, hq, he⟩ := h
    refine prod_eq_zero (mem_univ (⟨q, hq⟩ : {q // portEnd G q = i})) ?_
    exact (A.copy_value t q).trans (if_neg he)

abbrev position (q : (E).V) := A.seat (C.seat bin q)

theorem pos_real (i : (G).V) : A.position (.inl i) = A.place none i := rfl
theorem pos_copy (q : slots x ⊕ slots y) : A.position (.inr q) = A.place (some false) (portEnd G q) :=
  congrArg (fun k => ((A.address (portEnd G q)).1, (A.address (portEnd G q)).2, k)) A.zero

def piece (v : (N).Vtx) (q : (E).V) : F := if A.position q = v then A.contribution t q else 1
def block (v : (N).Vtx) (i : (G).V) : F :=
  A.piece t v (.inl i) * ∏ q : {q // portEnd G q = i}, A.piece t v (.inr q.val)

private theorem pieces (v : (N).Vtx) :
    (∏ i, A.block t v i) = ∏ q, A.piece t v q := by
  unfold block
  rw [prod_mul_distrib, Fintype.prod_fiberwise (portEnd G) (fun q => A.piece t v (.inr q))]
  exact (Fintype.prod_sum_type (A.piece t v)).symm

private theorem block_eq (v : (N).Vtx) (i : (G).V) : A.block t v i =
    (if A.place none i = v then A.contribution t (.inl i) else 1) *
    (if A.place (some false) i = v then if ∀ q, portEnd G q = i → A.equal t q then 1 else 0 else 1) := by
  unfold block piece
  rw [pos_real]
  congr 1
  have he (q : {q // portEnd G q = i}) : A.position (.inr q.val) = A.place (some false) i := by
    rw [pos_copy, q.property]
  simp only [he, prod_ite_irrel, prod_const_one, A.copy_prod]

include hn in
theorem neutral {q : (E).V} (h : (E).arity q = 0) : A.contribution t q = 1 := by
  rcases q with i|q
  · unfold contribution
    rw [← Function.comp_assoc t, ← Function.comp_assoc t, factor_real]
    exact hn i h (fun u => t (A.route (real G ((G).portEquiv ⟨i, u⟩))))
  · exact ((by decide : 2 ≠ 0) h).elim

private theorem eq_place {v : (N).Vtx} {i : (G).V} {b : Option Bool}
    (ha : A.address i = (v.1, v.2.1)) : A.place b i = v ↔ A.idSlot b i = v.2.2 :=
  ⟨fun h => congrArg (fun q : (N).Vtx => q.2.2) h, fun h =>
    Prod.ext (Prod.mk.inj ha).1 (Prod.ext (Prod.mk.inj ha).2 h)⟩

include hn in
private theorem active {v : (N).Vtx} {i : (G).V} (hi : A.block t v i ≠ 1) :
    0 < (G).arity i ∧ A.address i = (v.1, v.2.1) := by
  constructor
  · by_contra! h
    have hz : (G).arity i = 0 := Nat.eq_zero_of_le_zero h
    have he : ∀ q, portEnd G q = i → A.equal t q := by
      intro q hq
      have hpos := live p (boundaryEnd G q)
      rw [station_boundary, hq, hz] at hpos
      exact (lt_irrefl _ hpos).elim
    rw [A.block_eq, A.neutral t hn (q := .inl i) hz, if_pos he, ite_self, ite_self, one_mul] at hi
    exact hi rfl
  · by_contra h
    have hv b : A.place b i ≠ v := fun e => h (congrArg (fun q : (N).Vtx => (q.1, q.2.1)) e)
    exact hi (by rw [A.block_eq, if_neg (hv _), if_neg (hv _), one_mul])

private theorem block_factor {v : (N).Vtx} {i : (G).V} (hi : 0 < (G).arity i)
    (ha : A.address i = (v.1, v.2.1)) :
    A.block t v i = factor S (atRow (w := w) v) v.2.2 (bitsAt v t) (A.rank i) := by
  rw [block_eq]
  have h : A.place none i ≠ A.place (some false) i := fun h =>
    A.mobile_ne i (congrArg (fun v : (N).Vtx => v.2.2) h)
  by_cases hf : A.place (some false) i = v
  · subst v
    rw [if_neg h, if_pos rfl, one_mul]
    exact (A.check_value t i hi).symm
  rw [if_neg hf, mul_one]
  by_cases he : A.place none i = v
  · subst v
    rw [if_pos rfl]
    exact (A.row_value t i hi).symm
  rw [if_neg he]
  have h₁ : v.2.2 ≠ 0 := fun e => hf ((A.eq_place ha).mpr e.symm)
  have h₂ : v.2.2 ≠ A.mobile i := fun e => he ((A.eq_place ha).mpr e.symm)
  have h₃ : slot S (atRow (w := w) v) (A.rank i) = A.mobile i := by
    unfold atRow
    rw [← ha]
    exact A.slot_eq i hi
  simp only [factor, h₃, if_neg (A.mobile_ne i), if_neg h₁, if_neg h₂]

include hn in
theorem product (v : (N).Vtx) : (N).table out v (t ∘ (N).port out v) = ∏ q, A.piece t v q := by
  rw [table_factor, ← pieces]
  symm
  refine prod_bij_ne_one (fun i _ _ => A.rank i) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro i _ hi j _ hj he
    obtain ⟨h₁, h₂⟩ := A.active t hn hi
    obtain ⟨k₁, k₂⟩ := A.active t hn hj
    exact A.one i j h₁ k₁ (A.cell.injective (h₂.trans k₂.symm)) he
  · intro j _ hj
    have h : slot S (atRow (w := w) v) j ≠ 0 := fun h => hj (if_pos h)
    obtain ⟨i, hi, hv, rfl⟩ := A.appears _ _ h
    exact ⟨i, mem_univ _, (A.block_factor t hi hv).trans_ne hj, rfl⟩
  · intro i _ hi
    obtain ⟨h₁, h₂⟩ := A.active t hn hi
    exact A.block_factor t h₁ h₂

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Presenting the merged diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

open Finset

variable (sep : (Cells.before P).Separated (C.seat bin))
  (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

include hn in
private theorem occupied (v : (C.stations bin).V) (t : (N).Pin out → Bool) :
    (N).table out (A.vertex v) (t ∘ (N).port out (A.vertex v)) =
      (C.stations bin).weight v (t ∘ A.ends sep ∘ .inl) (t ∘ A.ends sep ∘ .inr) := by
  rw [A.product t hn]
  let l : (C.grouped bin).End → Bool := t ∘ A.ends sep
  have he : l ∘ sep.ends = t ∘ A.route := funext fun q => congrArg t (A.ends_at sep q)
  have h := sep.weight v.val l
  simp only [← Function.comp_assoc l, he] at h
  refine Eq.trans ?_ h.symm
  unfold piece
  rw [← prod_filter]
  refine prod_subtype _ (fun q => ?_) (A.contribution t)
  simp only [mem_filter, mem_univ, true_and]
  exact A.seat.injective.eq_iff

include hn sep in
private theorem vacant (v : (N).Vtx) (hv : v ∉ Set.range A.vertex) (t : (N).LocalPin out v → Bool) :
    (N).table out v t = 1 := by
  let z : (N).Pin out → Bool := fun _ => false
  have ht : t = z ∘ (N).port out v := by
    funext i
    obtain ⟨j, hj⟩ := (A.ends sep).surjective ((N).port out v i)
    exact (hv ⟨_, (A.station sep j).symm.trans (congrArg (fun q : (N).Pin out => q.1.1) hj)⟩).elim
  rw [ht, A.product z hn]
  refine prod_eq_one fun q _ => ?_
  unfold piece
  split
  · rename_i he
    apply A.neutral z hn
    apply sep.zero
    by_contra! hc
    exact hv ⟨⟨_, Nat.pos_of_ne_zero hc⟩, he⟩
  · rfl

def seating : Sphere.Print.Seating (N) out (C.stations bin) where
  vertex := A.vertex
  ends := A.ends sep
  station := A.station sep
  value t v := A.occupied sep hn v t
  empty v hv t := A.vacant sep hn v hv t

variable (hd : p.Directed)

private theorem at_ends (q : (E).End) :
    (A.seating sep hn).seat.ends (sep.ends q) = A.route q := by
  rw [Sphere.Print.Seating.ends_eq]
  exact A.ends_at sep q

def present : (N).Presentation out (C.stations bin) where
  toSeating := (A.seating sep hn).seat
  proper := A.proper hd
  input i := by
    change (N).peer out ((A.seating sep hn).seat.ends (sep.ends (boundaryEnd E (.inl i)))).1 = none
    rw [at_ends]
    exact A.outside (.inl i)
  output i := by
    change (N).peer out ((A.seating sep hn).seat.ends (sep.ends (boundaryEnd E (.inr i)))).1 = none
    rw [at_ends]
    exact A.outside (.inr i)
  internal i := by
    obtain ⟨e, rfl⟩ := sep.edges.surjective i
    change (N).Joins out ((A.seating sep hn).seat.ends (sep.ends (.inl (.inr e))))
      ((A.seating sep hn).seat.ends (sep.ends (.inr (.inr e))))
    rw [at_ends, at_ends]
    exact ⟨(A.internal e).1.1, (A.internal e).2.2.2⟩

theorem directed : (A.present sep hn hd).Directed := by
  intro i
  obtain ⟨q, rfl⟩ := sep.ends.surjective i
  rw [show (A.present sep hn hd).toSeating.ends (sep.ends q) = A.route q from A.at_ends sep hn q, A.direction hd]
  cases q <;> rfl

variable (R : ℕ)
def padded := (A.present sep hn hd).pad (A.directed sep hn hd) A.resolved R (C.loopless bin)

theorem padded_directed : (A.padded sep hn hd R).Directed :=
  (A.present sep hn hd).pad_directed (A.directed sep hn hd) A.resolved R (C.loopless bin)

theorem padded_end (i : slots x ⊕ slots y) :
    (A.padded sep hn hd R).toSeating.ends (boundaryEnd _ i) = (N).liftPad out R false (A.route (copy G false i)) := by
  have he : boundaryEnd ((C.stations bin).pad R) i = (C.stations bin).insertEnds R (sep.ends (copy G false i)) := by
    cases i <;> rfl
  rw [he, padded, Scheme.Presentation.pad_ends, Scheme.Presentation.pad_old]
  exact congrArg _ (A.at_ends sep hn (copy G false i))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Resolving original contacts on the child host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a u : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "old" => P.diagram
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "colony" => G.group.Colony
local notation "page" => D.sheet a ha g H T r
local notation "base" => (parent (p := p))
local notation "top" => (prefixOf (P := P) (ha := ha))
local notation "atSheet" => (sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))

theorem childPresent (p : D.Presents r P) (ha : a < D.scheme.h) :
    Child.Presents P.adj p.host (D.childInput a ha r) := by
  have h : Group.Presents (D.groups a ha.le r) p.host P.adj P.adj (P.groupLoad a ha.le) D.load :=
    ⟨p.live, p.closed, p.edge, p.core, p.group_load ha⟩
  exact Child.presents h false

local notation "nav" => D.binNav a ha g r
local notation "host" => Child.host p.host n

theorem reach (hg : 0 < g) {v w : Site P.V n} (hw : w ∈ near P.adj g v) :
    nav (host v) (Child.index nav (host v) (host w)) = host w :=
  (childPresent p ha).nav hg v w ((mem_cube ..).mpr ⟨v, near_self .., v, near_self .., hw⟩)

variable (hH : 0 < H)
local notation "frame" => D.childFrame a ha g H T r hH u
local notation "back" => Equiv.symm (Match.rowIndex D.scheme.m (n + 1))

abbrev addr (v : (old).V) := G.cellAddr (G.col v)

abbrev rewriteTarget (v : (old).V) : B D.scheme.e → (Parcel.destination (D.childD a g) (Sheet.slots H) u).obj :=
  Sheet.target D (atSheet v) H T hH u _ (fun s => page (D.nav r (base v) s) (top v))
    (fun l s l' => Child.index nav (back (base v, l)) (back (D.nav r (base v) s, l'))) (suffixOf v)

theorem entry (hroom : G.Room u) (i : (old).V) (hi : 0 < (old).arity i) :
    Parcel.rowAt frame (G.addr i) (G.rank u i) =
      (Sheet.number H (some (Sheet.bins D (atSheet i) H T hH (suffixOf i))),
        (atSheet i (suffixOf i)).1, rewriteTarget (p := p) (ha := ha) (g := g) (T := T) hH i) := by
  simp only [addr, cell_parts, Parcel.rowAt, childFrame, Equiv.apply_symm_apply, Sheet.record]
  rw [G.found hroom i hi]

theorem appears (v : B (D.childM a) × B a) (b : B u)
    (hb : Parcel.slot D.scheme (Parcel.rowAt frame v) b ≠ 0) :
    ∃ i, 0 < (old).arity i ∧ G.addr i = v ∧ G.rank u i = b := by
  obtain ⟨v, l⟩ := v
  obtain ⟨⟨v, z⟩, rfl⟩ := (back).surjective v
  simp only [Parcel.slot, Parcel.rowAt, childFrame, Equiv.apply_symm_apply, Sheet.record] at hb
  cases h : Sheet.find D (page v l) u z b with
  | none => rw [h] at hb; exact (hb rfl).elim
  | some j =>
    obtain ⟨i, hi, he, hr, _⟩ := (G.eligible v l z b j).mp (Sheet.find_spec _ _ _ _ _ _ h)
    exact ⟨i, hi, he, hr⟩

variable {i j : P.diagram.V} {s t : B D.scheme.e}

theorem adjacency (hp : 0 < D.scheme.width r.1 (p.pres.vertex i, s))
    (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    (∃ e, (old).source e = i ∧ (old).target e = j) ∨ (∃ e, (old).source e = j ∧ (old).target e = i) := by
  obtain ⟨e, b, hb⟩ := p.pres.linked (q := ⟨(p.pres.vertex i, s), ⟨0, hp⟩⟩) (by simp [he])
  have h : (p.pres.tip e b).1 = (p.pres.vertex i, s) := congrArg Sigma.fst hb
  have h' : (p.pres.tip e (!b)).1 = (p.pres.vertex j, t) :=
    Option.some.inj ((p.pres.link_tip e b).1.symm.trans (h ▸ he))
  have h₁ := p.pres.vertex.injective ((p.pres.at_tip e b).symm.trans (congrArg Prod.fst h))
  have h₂ := p.pres.vertex.injective ((p.pres.at_tip e (!b)).symm.trans (congrArg Prod.fst h'))
  cases b
  · exact .inl ⟨e, h₁, h₂⟩
  · exact .inr ⟨e, h₂, h₁⟩

private theorem old_target (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    ∃ b, (D.scheme.decode (atSheet i (suffixOf i)).1).peer 0 s = some (b, 0, t) ∧
      D.nav r (base i) b = base j ∧ top i = top j ∧ suffixOf i = suffixOf j := by
  rw [p.vertex i, p.vertex j] at he
  obtain ⟨⟨b, c, l⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hv, hl⟩ := Prod.mk.inj h₂
  have hc := (Prod.mk.inj (Prod.mk.inj hv).2).2
  have hp := (cellIndex D.scheme.h).injective ((Prod.mk.inj (Prod.mk.inj hv).2).1)
  change c = 0 at hc
  change l = t at hl
  subst c; subst l
  refine ⟨b, ?_, (Prod.mk.inj hv).1, congrArg (fun j => cellIndex _ (ancestor ha.le j)) hp,
    congrArg (fun j => cellIndex _ (suffix a j)) hp⟩
  rw [row_label, p.vertex i]
  exact h₁

variable (hg : 0 < g) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
local notation "C" => G.cells hg hH hT ok hs
local notation "bin" => G.bin hg hH hT ok hs

theorem target_eq (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    rewriteTarget (p := p) (ha := ha) (g := g) (T := T) hH i s =
      (Child.index nav (G.addr i).1 (G.addr j).1, Sheet.number H (some (bin j)), G.rank u j) := by
  obtain ⟨b, h₁, h₂, h₃, h₄⟩ := old_target (ha := ha) (g := g) (H := H) (T := T) he
  unfold rewriteTarget Sheet.target
  rw [h₁]
  dsimp only
  rw [G.row_interval i, h₂, h₃, h₄]
  change (Child.index nav (G.addr i).1 (back (base j, (atSheet j (suffixOf j)).2.2)),
    Sheet.number H (some (Sheet.bins D (atSheet j) H T hH (suffixOf j))), Sheet.rank D (atSheet j) u (suffixOf j)) = _
  rw [G.row_interval j, G.row_rank j, G.row_bin hg hH hT ok hs j]
  rfl

def manifest (hroom : G.Room u) : Parcel.Manifest (C) p.pres bin frame where
  cell := G.cellAddr
  number := Sheet.number H
  zero := Sheet.number_none H
  rank := G.rank u
  one := G.unique_rank hroom
  first i := by rw [p.vertex]
  slot_eq i hi := by
    change (Parcel.rowAt frame (G.addr i) (G.rank u i)).1 = _
    rw [G.entry hH hroom i hi, G.row_bin hg hH hT ok hs]
  pattern_eq i hi := by
    change D.scheme.decode (Parcel.rowAt frame (G.addr i) (G.rank u i)).2.1 = _
    rw [G.entry hH hroom i hi]
    exact row_label (g := g) (H := H) (T := T) i
  appears := G.appears hH
  index := Child.index nav
  stay i := by
    have h : nav i 0 = i := Neighborhood.origin
    simp only [Child.index, Child.select, h, decide_true, ite_true]
  self _ := Neighborhood.origin
  peer i s j t hp he := by
    change (Parcel.rowAt frame (G.addr i) (G.rank u i)).2.2 s = _ ∧ _
    rw [G.entry hH hroom i (Parcel.Manifest.positive hp)]
    refine ⟨G.target_eq hH hg hT ok hs he, ?_⟩
    have hloc : ((C).site ((C).cell j)).1 ∈ near P.adj g ((C).site ((C).cell i)).1 ∧
        ((C).site ((C).cell i)).2 = ((C).site ((C).cell j)).2 := by
      rcases adjacency hp he with ⟨e, rfl, rfl⟩|⟨e, rfl, rfl⟩
      · exact ⟨((C).edge e).2, ((C).edge e).1.symm⟩
      · exact ⟨(C).sym _ _ ((C).edge e).2, ((C).edge e).1⟩
    exact ⟨reach (p := p) (ha := ha) hg hloc.1, congrArg (cellIndex a) hloc.2⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Valued.Extension -/

/-! # The integral restriction semiring -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

section
variable {K S : Type} [Field K] [Fintype S] {O : Subring K} (A B C : Raw K S)

private theorem comm_add : (equiv O).r (A + B) (B + A) := by
  refine relabel (Equiv.sumComm _ _) (fun _ => Equiv.sumComm _ _) ?_
  rintro (i | i) s (x | x) <;> rfl

private theorem assoc_add : (equiv O).r ((A + B) + C) (A + (B + C)) := by
  refine relabel (Equiv.sumAssoc _ _ _) (fun _ => Equiv.sumAssoc _ _ _) ?_
  rintro ((i | i) | i) s ((x | x) | x) <;> rfl

private theorem nil_add : (equiv O).r (0 + A) (A) := by
  refine relabel (Equiv.emptySum Empty _) (fun _ => Equiv.emptySum Empty _) ?_
  rintro (i | i)
  · exact i.elim
  rintro s (x | x)
  · exact x.elim
  rfl

private theorem comm_mul : (equiv O).r (A * B) (B * A) := by
  refine relabel (Equiv.prodComm _ _) (fun _ => Equiv.prodComm _ _) ?_
  intro i s x
  exact mul_comm _ _

private theorem assoc_mul : (equiv O).r ((A * B) * C) (A * (B * C)) := by
  refine relabel (Equiv.prodAssoc _ _ _) (fun _ => Equiv.prodAssoc _ _ _) ?_
  intro i s x
  exact mul_assoc _ _ _

private theorem unit_mul : (equiv O).r (1 * A) (A) := by
  refine relabel (Equiv.punitProd _) (fun _ => Equiv.punitProd _) ?_
  intro i s x
  exact one_mul _

private theorem nil_mul : (equiv O).r (0 * A) (0) := by
  refine relabel (Equiv.emptyProd _) (fun _ => Equiv.emptyProd _) ?_
  intro i
  exact i.1.elim

private theorem distrib_left : (equiv O).r (A * (B + C)) (A * B + A * C) := by
  refine relabel (Equiv.prodSumDistrib _ _ _) (fun _ => Equiv.prodSumDistrib _ _ _) ?_
  rintro ⟨i, j | j⟩ s ⟨x, y | y⟩
  · rfl
  · exact mul_zero _
  · exact mul_zero _
  · rfl

end

/-- Coefficient tensors modulo mutual local linear restriction. -/
def ITensor {K : Type} [Field K] (O : Subring K) (S : Type) [Fintype S] :=
  Quotient (equiv O (S := S))

namespace ITensor

variable {K S : Type} [Field K] [Fintype S] {O : Subring K}

def ofRaw (A : Raw K S) : ITensor O S := Quotient.mk _ A

theorem ofRaw_eq {A B : Raw K S} (h : (equiv O).r A B) : ofRaw (O := O) A = ofRaw B :=
  Quotient.sound h

instance : LE (ITensor O S) :=
  ⟨Quotient.lift₂ (fun a b => Restricts O b a) fun _ _ _ _ h g => propext
    ⟨fun t => g.2.trans (t.trans h.1), fun t => g.1.trans (t.trans h.2)⟩⟩

theorem ofRaw_le (A B : Raw K S) : ofRaw (O := O) A ≤ ofRaw B ↔ Restricts O B A := Iff.rfl

instance : PartialOrder (ITensor O S) where
  le := (· ≤ ·)
  le_refl A := Quotient.inductionOn A (fun a => Restricts.refl a)
  le_trans A B C := Quotient.inductionOn₃ A B C fun _ _ _ h g => Restricts.trans g h
  le_antisymm A B := Quotient.inductionOn₂ A B fun _ _ h g => Quotient.sound ⟨g, h⟩

instance : Zero (ITensor O S) := ⟨ofRaw 0⟩
instance : One (ITensor O S) := ⟨ofRaw 1⟩

instance : Add (ITensor O S) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h _ _ g => ⟨h.1.add g.1, h.2.add g.2⟩⟩

instance : Mul (ITensor O S) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ g => ⟨h.1.mul g.1, h.2.mul g.2⟩⟩

theorem ofRaw_add (A B : Raw K S) : ofRaw (O := O) (A + B) = ofRaw A + ofRaw B := rfl
theorem ofRaw_mul (A B : Raw K S) : ofRaw (O := O) (A * B) = ofRaw A * ofRaw B := rfl

private theorem comm_add (A B : ITensor O S) : A + B = B + A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Valued.comm_add a b)

private theorem comm_mul (A B : ITensor O S) : A * B = B * A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Valued.comm_mul a b)

private theorem distrib_left (A B C : ITensor O S) : A * (B + C) = A * B + A * C :=
  Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Valued.distrib_left a b c)

instance : CommSemiring (ITensor O S) where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec
  add_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Valued.assoc_add a b c)
  add_comm := comm_add
  zero_add A := Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_add a)
  add_zero A := (comm_add A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_add a))
  mul_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Valued.assoc_mul a b c)
  mul_comm := comm_mul
  one_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Valued.unit_mul a)
  mul_one A := (comm_mul A 1).trans (Quotient.inductionOn A fun a => ofRaw_eq (Valued.unit_mul a))
  zero_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_mul a)
  mul_zero A := (comm_mul A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_mul a))
  left_distrib := distrib_left
  right_distrib A B C := by rw [comm_mul, distrib_left, comm_mul C A, comm_mul C B]

theorem add_le_add_right (A B C : ITensor O S) : A ≤ B → A + C ≤ B + C :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Restricts.add h (.refl c)

theorem mul_le_mul_left (A B C : ITensor O S) : A ≤ B → C * A ≤ C * B :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Restricts.mul (.refl c) h

end ITensor
end OAI.LinearAlgebra.MatrixExponent.Valued
end

/-! # Integral restrictions to a padded tensor -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Raw

variable {K S U : Type} [Field K] [Fintype S] [Fintype U] [Nonempty S] {O : Subring K}

def Integral {A : Raw K (S ⊕ U)} (O : Subring K) (v : A.Covectors) : Prop :=
  ∀ u y, v u y ∈ O

theorem restricts_pad (A : Raw K (S ⊕ U)) (B : Raw K S) :
    Restricts O A (pad U B) ↔ ∃ v : A.Covectors, Integral O v ∧ Restricts O (A.close v) B := by
  constructor
  · rintro ⟨L, hl, h⟩
    let v : A.Covectors := fun u => L (.inr u) ()
    refine ⟨v, fun u y => hl _ _ _, fun s => L (.inl s), fun s => hl (.inl s), fun x => ?_⟩
    let x' : ∀ s, (pad U B).leg s := Sum.rec x (fun _ => ())
    refine Eq.trans ?_ (close_action A v (fun s => L (.inl s) (x s))).symm
    have hx := h x'
    rw [pad_coeff] at hx
    simp only [Fintype.prod_sum_type] at hx
    exact hx
  · rintro ⟨v, hv, L, hl, h⟩
    refine ⟨Sum.rec L (fun u _ => v u), ?_, fun x => ?_⟩
    · rintro (s | u) x y
      · exact hl s x y
      · exact hv u y
    · refine (pad_coeff B x).trans ((h _).trans ((close_action A v
        (fun s => L s (x (.inl s)))).trans ?_))
      simp only [Fintype.prod_sum_type]
      rfl

theorem pad_restricts (A B : Raw K S) :
    Restricts O (pad U A) (pad U B) ↔ Restricts O A B := by
  classical
  rw [restricts_pad]
  constructor
  · rintro ⟨v, hv, h⟩
    suffices Restricts O A ((pad U A).close v) from this.trans h
    refine ⟨fun s x y => if y = x then weight (∏ u, v u ()) s else 0, ?_, fun x => ?_⟩
    · intro s x y
      have H : (∏ u, v u ()) ∈ O := O.prod_mem fun u _ => hv u ()
      dsimp only [weight]
      split_ifs <;> simp [H]
    · change (∀ s, A.leg s) at x
      change (∑ i : A.term, ∏ s, A.factor i s (x s) * weight ((pad U A).scalar v i) s) = _
      simp [pad_scalar, mul_comm]
  · intro h
    let v : (pad U A).Covectors := fun _ _ => 1
    have he : (equiv O).r ((pad U A).close v) A := by
      refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
      change A.term at i
      change A.factor i s x * weight ((pad U A).scalar v i) s = A.factor i s x
      simp [pad_scalar, weight, v]
    exact ⟨v, fun _ _ => O.one_mem, he.1.trans h⟩

theorem close_add (A B : Raw K (S ⊕ U)) (v : (A + B).Covectors) :
    (equiv O).r ((A + B).close v)
      (A.close (fun u x => v u (.inl x)) + B.close (fun u x => v u (.inr x))) := by
  have hl (i : A.term) :
      (A + B).scalar v (.inl i) = A.scalar (fun u x => v u (.inl x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (A.factor i (.inr u)) (fun _ => 0) y) = _
    simp [Fintype.sum_sum_type]
  have hr (i : B.term) :
      (A + B).scalar v (.inr i) = B.scalar (fun u x => v u (.inr x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (fun _ => 0) (B.factor i (.inr u)) y) = _
    simp [Fintype.sum_sum_type]
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro (i | i) s (x | x)
  · exact congrArg (fun a => A.factor i (.inl s) x * weight a s) (hl i)
  · exact zero_mul _
  · exact zero_mul _
  · exact congrArg (fun a => B.factor i (.inl s) x * weight a s) (hr i)

theorem close_mul (A : Raw K S) (B : Raw K (S ⊕ U)) (v : (pad U A * B).Covectors) :
    (equiv O).r ((pad U A * B).close v) (A * B.close (fun u x => v u ((), x))) := by
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro ⟨i, j⟩ s ⟨x, y⟩
  have h : (pad U A * B).scalar v (i, j) = B.scalar (fun u z => v u ((), z)) j := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ z : Unit × B.leg (.inr u), v u z * (1 * B.factor j (.inr u) z.2)) = _
    simp [Fintype.sum_prod_type]
    rfl
  change A.factor i s x * B.factor j (.inl s) y * weight ((pad U A * B).scalar v (i, j)) s = _
  rw [h, mul_assoc]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Valued
end

/-! # Adding sites using integral restrictions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Raw

variable {K S : Type} [Field K] [Fintype S] (U : Type) [Fintype U] {O : Subring K}

theorem pad_zero : (equiv O).r (pad U (0 : Raw K S)) 0 := by
  constructor <;>
    exact ⟨fun _ _ _ => 0, fun _ _ _ => O.zero_mem, fun _ => Finset.sum_congr rfl fun i _ => Empty.elim i⟩

theorem pad_one : (equiv O).r (pad U (1 : Raw K S)) 1 := by
  let e (s : S ⊕ U) : (pad U (1 : Raw K S)).leg s ≃ Unit :=
    match s with
    | .inl _ => Equiv.refl Unit
    | .inr _ => Equiv.refl Unit
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x <;> rfl

theorem pad_mul (A B : Raw K S) : (equiv O).r (pad U (A * B)) (pad U A * pad U B) := by
  let e (s : S ⊕ U) : (pad U (A * B)).leg s ≃ (pad U A * pad U B).leg s :=
    match s with
    | .inl s => Equiv.refl (A.leg s × B.leg s)
    | .inr _ => (Equiv.punitProd Unit).symm
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x
  · rfl
  · exact (one_mul (1 : K)).symm

theorem pad_add (A B : Raw K S) : Restricts O (pad U A + pad U B) (pad U (A + B)) := by
  classical
  let L (s : S ⊕ U) : (pad U (A + B)).leg s → (pad U A + pad U B).leg s → K :=
    match s with
    | .inl s => fun (x y : A.leg s ⊕ B.leg s) => if y = x then 1 else 0
    | .inr _ => fun _ _ => 1
  refine ⟨L, ?_, fun x => Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_⟩
  · rintro (s | u) x y
    · change A.leg s ⊕ B.leg s at x y
      change (if y = x then (1 : K) else 0) ∈ O
      split_ifs <;> simp
    · exact O.one_mem
  change A.term ⊕ B.term at i
  cases s with
  | inl s =>
    have key (z : A.leg s ⊕ B.leg s) (f : A.leg s ⊕ B.leg s → K) :
        f z = ∑ y, (if y = z then (1 : K) else 0) * f y := by simp [ite_mul]
    exact key (x (.inl s)) ((A + B).factor i s)
  | inr u =>
    change 1 = ∑ y : Unit ⊕ Unit, 1 * (pad U A + pad U B).factor i (.inr u) y
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, one_mul]
    cases i
    · exact (add_zero (1 : K)).symm
    · exact (zero_add (1 : K)).symm

namespace ITensor

variable [Nonempty S]

def pad : ITensor O S → ITensor O (S ⊕ U) :=
  Quotient.map (Raw.pad U) fun _ _ h =>
    ⟨(pad_restricts _ _).mpr h.1, (pad_restricts _ _).mpr h.2⟩

theorem pad_ofRaw (A : Raw K S) : pad U (ofRaw (O := O) A) = ofRaw (Raw.pad U A) := rfl

theorem pad_le_ofRaw_iff (s : ITensor O S) (A : Raw K (S ⊕ U)) :
    pad U s ≤ ofRaw A ↔ ∃ v : A.Covectors, Integral O v ∧ s ≤ ofRaw (A.close v) :=
  Quotient.inductionOn s fun a => restricts_pad A a

theorem pad_close_le (A : Raw K (S ⊕ U)) (v : A.Covectors) (h : Integral O v) :
    pad U (ofRaw (O := O) (A.close v)) ≤ ofRaw A :=
  (pad_le_ofRaw_iff U _ A).mpr ⟨v, h, le_rfl⟩

theorem padding : Prices.Padding (pad (O := O) (S := S) U) where
  zero := ofRaw_eq (pad_zero U)
  one := ofRaw_eq (pad_one U)
  le_iff s t := Quotient.inductionOn₂ s t fun a b => pad_restricts b a
  mul s t := Quotient.inductionOn₂ s t fun a b => ofRaw_eq (pad_mul U a b)
  add_le s t := Quotient.inductionOn₂ s t fun a b => pad_add U a b
  split {s x y} := by
    refine Quotient.inductionOn₂ x y fun A B h => ?_
    obtain ⟨v, hi, hv⟩ := (pad_le_ofRaw_iff U s (A + B)).mp h
    rw [ofRaw_eq (close_add _ _ v), ofRaw_add] at hv
    exact ⟨_, _, pad_close_le U A _ (fun t z => hi t (.inl z)),
      pad_close_le U B _ (fun t z => hi t (.inr z)), hv⟩
  factor {s a x} := by
    refine Quotient.inductionOn₂ a x fun A B h => ?_
    obtain ⟨v, hi, hv⟩ := (pad_le_ofRaw_iff U s (Raw.pad U A * B)).mp h
    rw [ofRaw_eq (close_mul _ _ v), ofRaw_mul] at hv
    exact ⟨_, pad_close_le U B _ (fun t z => hi t ((), z)), hv⟩

end ITensor
end OAI.LinearAlgebra.MatrixExponent.Valued
end

/-! # Integral selection of coefficients and the price of a scalar -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U] {O : Subring K}

theorem zero_le (A : ITensor O S) : 0 ≤ A := by
  refine Quotient.inductionOn A fun a => ?_
  exact ⟨fun _ x => x.elim, fun _ x => x.elim, fun x => (x (Classical.arbitrary S)).elim⟩

theorem ofRaw_eq_zero (A : Raw K S) : ofRaw (O := O) A = 0 ↔ ∀ x, A.coeff x = 0 := by
  constructor
  · intro h
    have h' : Restricts O 0 A := h.le
    exact (Raw.zero_restricts_iff A).mp h'.forget
  · intro h
    apply le_antisymm _ (zero_le _)
    refine ⟨fun _ _ _ => 0, fun _ _ _ => O.zero_mem, fun x => ?_⟩
    exact (h x).trans (Finset.sum_eq_zero fun i _ => Empty.elim i).symm

def scalar (O : Subring K) (S : Type) [Fintype S] [Nonempty S] (c : K) : ITensor O S :=
  ofRaw (Raw.ofTable (fun _ => Unit) (fun _ => c))

theorem scalar_one : scalar O S 1 = 1 := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => Equiv.refl Unit) fun x => ?_
  erw [Raw.coeff_ofTable]
  change 1 = ∑ _ : Unit, ∏ _ : S, (1 : K)
  simp

theorem scalar_mul (c d : K) : scalar O S (c * d) = scalar O S c * scalar O S d := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => (Equiv.punitProd Unit).symm) fun x => ?_
  erw [Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]

theorem pad_scalar (c : K) : pad U (scalar O S c) = scalar O (S ⊕ U) c := by
  apply ofRaw_eq
  let e (s : S ⊕ U) : (Raw.pad U (Raw.ofTable (fun _ : S => Unit) (fun _ => c))).leg s ≃ Unit :=
    match s with
    | .inl _ => Equiv.refl Unit
    | .inr _ => Equiv.refl Unit
  refine equiv_coeff e fun x => ?_
  erw [Raw.pad_coeff, Raw.coeff_ofTable, Raw.coeff_ofTable]

theorem scalar_coeff (A : Raw K S) (x : ∀ s, A.leg s) :
    scalar O S (A.coeff x) ≤ ofRaw A :=
  Restricts.pullback (fun s _ => x s) (fun y => Raw.coeff_ofTable _ _ y)

theorem positive_scalar (f : ITensor O S →+* ℝ) (hf : Monotone f) (c : K) (h : c ≠ 0) :
    0 < f (scalar O S c) := by
  apply lt_of_le_of_ne
  · simpa using hf (zero_le (scalar O S c))
  intro hz
  have he := congrArg f (scalar_mul (S := S) (O := O) c c⁻¹)
  rw [mul_inv_cancel₀ h, scalar_one, map_one, map_mul, ← hz, zero_mul] at he
  exact one_ne_zero he

theorem lower_bound (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (A : ITensor O (S ⊕ U)) (hA : A ≠ 0) : ∃ B, pad U B ≤ A ∧ 0 < f B := by
  revert hA
  refine Quotient.inductionOn A fun a ha => ?_
  obtain ⟨x, hx⟩ := not_forall.mp fun he => ha ((ofRaw_eq_zero a).mpr he)
  exact ⟨scalar O S (a.coeff x), by rw [pad_scalar]; exact scalar_coeff a x,
    positive_scalar f hf _ hx⟩

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

/-! # Coordinate expansion with integral substitutions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]
  (O : Subring K) (X : S → Type) [∀ s, Fintype (X s)]

def table (f : (∀ s, X s) → K) : ITensor O S := ofRaw (Raw.ofTable X f)

theorem table_coeff (A : Raw K S) : table O A.leg A.coeff = ofRaw A :=
  ofRaw_eq (equiv_coeff (fun _ => Equiv.refl _) (Raw.coeff_ofTable _ _))

theorem table_zero : table O X 0 = 0 :=
  (ofRaw_eq_zero _).mpr (fun x => Raw.coeff_ofTable _ _ x)

theorem table_add (f g : (∀ s, X s) → K) : table O X (f + g) ≤ table O X f + table O X g := by
  classical
  let P := Raw.ofTable X f
  let Q := Raw.ofTable X g
  let R := Raw.ofTable X (f + g)
  let L (s : S) (x : X s) (y : X s ⊕ X s) := if Sum.elim id id y = x then (1 : K) else 0
  refine ⟨L, ?_, fun x => ?_⟩
  · intro s x y
    change X s at x
    change X s ⊕ X s at y
    unfold L
    split_ifs <;> simp
  · change ∀ s, X s at x
    change R.coeff x = (P + Q).applyLocal (B := R) L x
    erw [Raw.applyLocal_add, Raw.coeff_ofTable]
    have hs (t : (∀ s, X s) → K) :
        (Raw.ofTable X t).applyLocal (B := R)
          (fun s (a b : X s) => if b = a then 1 else 0) x = t x := by
      let T := Raw.ofTable X t
      change (∑ i : T.term, ∏ s, ∑ y : X s, (if y = x s then (1 : K) else 0) * T.factor i s y) = _
      have step (s : S) (q : X s → K) : (∑ y, (if y = x s then (1 : K) else 0) * q y) = q (x s) := by
        simp [ite_mul]
      refine (Finset.sum_congr rfl (fun i _ => Finset.prod_congr rfl (fun s _ => step s _))).trans ?_
      exact Raw.coeff_ofTable _ t x
    exact congrArg₂ (· + ·) (hs f).symm (hs g).symm

open Classical in
theorem table_single (c : K) (a : ∀ s, X s) :
    table O X (fun x => if x = a then c else 0) ≤ scalar O S c := by
  classical
  let C := Raw.ofTable (fun _ : S => Unit) (fun _ => c)
  let L (s : S) (x : X s) (_ : Unit) : K := if x = a s then 1 else 0
  refine ⟨L, ?_, fun x => ?_⟩
  · intro s x y
    change X s at x
    unfold L
    split_ifs <;> simp
  · change ∀ s, X s at x
    rw [Raw.coeff_ofTable]
    change _ = ∑ i : C.term, ∏ s, ∑ y : Unit, L s (x s) y * C.factor i s y
    by_cases h : x = a
    · subst x
      simp only [↓reduceIte, L, one_mul]
      have e := (Raw.coeff_ofTable (fun _ : S => Unit) (fun _ => c) (fun _ => ())).symm
      refine e.trans (Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_)
      exact (Fintype.sum_unique (fun x : Unit => C.factor i s x)).symm
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simp [L, hs]

theorem table_bound (f : (∀ s, X s) → K) (B : ITensor O S) (h : ∀ i, scalar O S (f i) ≤ B) :
    ∃ n : ℕ, table O X f ≤ B * (n : ITensor O S) := by
  classical
  let part (t : Finset (∀ s, X s)) (x : ∀ s, X s) := if x ∈ t then f x else 0
  have g (t : Finset (∀ s, X s)) : table O X (part t) ≤ B * (t.card : ITensor O S) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [show part ∅ = 0 by ext; simp [part], table_zero]
      exact zero_le _
    | @insert i t hi ih =>
      let v (x : ∀ s, X s) := if x = i then f i else 0
      have he : part (insert i t) = part t + v := by
        ext x
        by_cases h : x = i <;> simp [part, v, h, hi]
      have succ (T : Type 1) [CommSemiring T] (X : T) (n : ℕ) :
          X * ((n + 1 : ℕ) : T) = X * n + X := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [he, Finset.card_insert_of_notMem hi, succ]
      refine (table_add _ _ _ _).trans ((add_le_add_right _ _ _ ih).trans ?_)
      have hv : table O X v ≤ B := (table_single O X _ _).trans (h i)
      rw [add_comm _ (table O X v), add_comm _ B]
      exact add_le_add_right _ _ _ hv
  have hv := g Finset.univ
  rw [show part Finset.univ = f by ext; simp [part]] at hv
  exact ⟨_, hv⟩

theorem upper_bound {U : Type} [Fintype U] (A : ITensor O (S ⊕ U)) :
    ∃ (s : ITensor O S) (n : ℕ), A ≤ pad U s * n := by
  classical
  refine Quotient.inductionOn A fun a => ?_
  let L (i : ∀ s, a.leg s) := scalar O S (a.coeff i)
  let B := ∑ i, L i
  have hb (i : ∀ s, a.leg s) : L i ≤ B := by
    unfold B
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa only [zero_add] using add_le_add_right _ _ (L i)
      (zero_le (∑ j ∈ Finset.univ.erase i, L j))
  have hu i : scalar O (S ⊕ U) (a.coeff i) ≤ pad U B := by
    rw [← pad_scalar]
    exact ((padding U).le_iff _ _).mpr (hb i)
  obtain ⟨n, hn⟩ := table_bound O a.leg a.coeff (pad U B) hu
  rw [table_coeff] at hn
  exact ⟨B, n, hn⟩

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

section
/-!
# Extension under integral restrictions

The linear test uses only covectors with entries in O. No rank bound
by unscaled units is needed. Selecting an entry yields a scalar lower
bound, and the coordinate expansion gives an upper bound by a sum of
scalars. These facts apply also to an arbitrary subring.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U] {O : Subring K}

theorem extensionData (f : ITensor O S →+* ℝ) (hf : Monotone f) :
    Prices.ExtensionData (pad U) f :=
  ⟨padding U, hf, add_le_add_right, mul_le_mul_left, zero_le, lower_bound f hf, upper_bound O⟩

theorem extension_iff {I : Type*} (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (X : I → ITensor O (S ⊕ U)) (p : I → ℝ) :
    (∃ g : ITensor O (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  (extensionData f hf).extension_iff X p

theorem assisted_minimum (f : ITensor O S →+* ℝ) (hf : Monotone f) (A : ITensor O (S ⊕ U)) :
    IsLeast {r | ∃ g : ITensor O (S ⊕ U) →+* ℝ,
      Monotone g ∧ (∀ B, g (pad U B) = f B) ∧ g A = r} (Prices.assisted (pad U) f A) :=
  (extensionData f hf).assisted_minimum A

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

/-! unit 4: OAI.LinearAlgebra.TensorSpectrum.SeparationWeights -/

/-!
# Integer phases and weights for auxiliary separation

The phase modulus `5M` has no nonzero multiple on the label interval. After
projection, the Laurent weight is a square and vanishes exactly when the
sector guess and the auxiliary labels agree. These are local identities;
they do not assert the tensor separation or its tag inequality.
-/

namespace OAI.LinearAlgebra.TensorSpectrum.Separation

theorem dvd_iff_eq_zero_of_bounds (N x : ℤ) (hN : 0 < N)
    (hlo : -N < x) (hhi : x < N) : (N ∣ x ↔ x = 0) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hzero : k = 0
    · simp [hzero] at hk
      exact hk
    · rcases lt_or_gt_of_ne hzero with hneg | hpos
      · have hmul := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hN.le
        nlinarith
      · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hN.le
        nlinarith
  · rintro rfl
    exact dvd_zero N

/-- The paper's one-based label convention. -/
theorem projection_does_not_wrap
    (M h g u v : ℤ)
    (hM : 1 ≤ M) (hh0 : 1 ≤ h) (hhM : h ≤ M)
    (hg0 : 1 ≤ g) (hgM : g ≤ M)
    (hu0 : 1 ≤ u) (huM : u ≤ M)
    (hv0 : 1 ≤ v) (hvM : v ≤ M) :
    ((5 * M ∣ u - v + 2 * (g - h)) ↔ u - v + 2 * (g - h) = 0) := by
  exact dvd_iff_eq_zero_of_bounds (5 * M) (u - v + 2 * (g - h))
    (by omega) (by omega) (by omega)

/-- The same no-wrap property for finite labels numbered from zero. -/
theorem projection_does_not_wrap_fin {M : ℕ} (h g u v : Fin M) :
    ((5 * (M : ℤ) ∣ (u.val : ℤ) - v.val + 2 * ((g.val : ℤ) - h.val)) ↔
      (u.val : ℤ) - v.val + 2 * ((g.val : ℤ) - h.val) = 0) := by
  have hh := h.isLt
  have hg := g.isLt
  have hu := u.isLt
  have hv := v.isLt
  exact dvd_iff_eq_zero_of_bounds (5 * (M : ℤ))
    ((u.val : ℤ) - v.val + 2 * ((g.val : ℤ) - h.val))
    (by omega) (by omega) (by omega)

/-- The weight identity is independent of the choice of zero- or one-based
labels. -/
theorem projected_square_weight
    (h g u v : ℤ) (hphase : u - v + 2 * (g - h) = 0) :
    g ^ 2 + h * u - h ^ 2 - h * v = (g - h) ^ 2 ∧
    0 ≤ g ^ 2 + h * u - h ^ 2 - h * v ∧
    (g ^ 2 + h * u - h ^ 2 - h * v = 0 ↔ g = h ∧ u = v) := by
  have hweight : g ^ 2 + h * u - h ^ 2 - h * v = (g - h) ^ 2 := by
    calc
      g ^ 2 + h * u - h ^ 2 - h * v =
          (g - h) ^ 2 + h * (u - v + 2 * (g - h)) := by ring
      _ = (g - h) ^ 2 := by rw [hphase]; ring
  refine ⟨hweight, ?_, ?_⟩
  · rw [hweight]
    exact sq_nonneg _
  · rw [hweight]
    constructor
    · intro hz
      have hdiff : g - h = 0 := sq_eq_zero_iff.mp hz
      constructor <;> omega
    · rintro ⟨rfl, rfl⟩
      simp

/-- The nonnegative exponent used after the Fourier projection. -/
def squareExponent {M : ℕ} (g h : Fin M) : ℕ :=
  Int.toNat (((g.val : ℤ) - h.val) ^ 2)

theorem squareExponent_eq_zero_iff {M : ℕ} (g h : Fin M) :
    squareExponent g h = 0 ↔ g = h := by
  constructor
  · intro he
    have hnonneg : 0 ≤ ((g.val : ℤ) - h.val) ^ 2 := sq_nonneg _
    have hz : ((g.val : ℤ) - h.val) ^ 2 = 0 := by
      unfold squareExponent at he
      omega
    have hdiff : (g.val : ℤ) - h.val = 0 := sq_eq_zero_iff.mp hz
    apply Fin.ext
    omega
  · rintro rfl
    simp [squareExponent]

theorem squareExponent_le {M : ℕ} (g h : Fin M) :
    squareExponent g h ≤ (M - 1) ^ 2 := by
  have hg := g.isLt
  have hh := h.isLt
  have hlow : -((M - 1 : ℕ) : ℤ) ≤ (g.val : ℤ) - h.val := by omega
  have hhigh : (g.val : ℤ) - h.val ≤ ((M - 1 : ℕ) : ℤ) := by omega
  have hprod :
      0 ≤ (((M - 1 : ℕ) : ℤ) - ((g.val : ℤ) - h.val)) *
        (((M - 1 : ℕ) : ℤ) + ((g.val : ℤ) - h.val)) :=
    mul_nonneg (by omega) (by omega)
  have hsq : ((g.val : ℤ) - h.val) ^ 2 ≤ (((M - 1 : ℕ) : ℤ)) ^ 2 := by
    nlinarith
  have hcast : ((g.val : ℤ) - h.val) ^ 2 ≤ (((M - 1) ^ 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow] using hsq
  unfold squareExponent
  omega

end OAI.LinearAlgebra.TensorSpectrum.Separation

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Separation -/

open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum.Separation

/-!
# Charged finite separation by local Fourier maps

The source is exactly `6 * M` full copies of the shared-first-leg tensor.
The target is the full direct sum of the sector tensors, each multiplied by
a length-`M` pairing on the second and third legs.  Local variables may have
negative weights; after Fourier projection every surviving total weight is
a nonnegative square, so the resulting coefficient array is polynomial.
-/

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Separation

variable {X Y Z : Type*}

/-- The branch labels occur only on the last two legs of the input. -/
def shared {M : ℕ} (A : Fin M → Tensor O X Y Z) :
    Tensor O X (Fin M × Y) (Fin M × Z) :=
  fun x y z => if y.1 = z.1 then A y.1 x y.2 z.2 else 0

/-- The auxiliary pairing has one coordinate on the first leg. -/
def dotPairingX (U : Type*) [DecidableEq U] : Tensor O Unit U U :=
  fun _ u v => if u = v then 1 else 0

/-- Every branch in this output has its own first-leg space. -/
def separated {M : ℕ} (A : Fin M → Tensor O X Y Z) :
    Tensor O (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  Tensor.directSum (fun h => Tensor.product (A h) (dotPairingX (Fin M)))

/-- The integer projected by the finite Fourier average. Labels are numbered
from zero here; translating all four labels by one leaves this phase unchanged. -/
def phase {M : ℕ} (h g u v : Fin M) : ℤ :=
  (u : ℤ) - (v : ℤ) + 2 * ((g : ℤ) - (h : ℤ))

/-- Copy a specified source coordinate with a scalar depending only on the
target coordinate and the source's direct-sum copy number. -/
def copyLocal {L : ℕ} {S T : Type*} [DecidableEq S]
    (f : T → S) (a : T → Fin L → O) : T → (Fin L × S) → O :=
  fun t s => if s.2 = f t then a t s.1 else 0

section CopyCalculation

variable {L : ℕ} {X' Y' Z' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Summing the full source copies, rather than target coordinate labels, is
what produces the Fourier average. All three source copy indices must agree. -/
theorem restrict_copies (T : Tensor O X Y Z)
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z)
    (a : X' → Fin L → O) (b : Y' → Fin L → O) (c : Z' → Fin L → O) :
    Tensor.restrict (copyLocal fx a) (copyLocal fy b) (copyLocal fz c)
      (Tensor.directSum (fun _ : Fin L => T)) =
      fun x y z => (∑ r, a x r * b y r * c z r) * T (fx x) (fy y) (fz z) := by
  funext x y z
  simp [Tensor.restrict, Tensor.directSum, copyLocal, Fintype.sum_prod_type,
    ite_and, ite_mul, mul_ite, ← Finset.sum_mul]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
/-- Scaling each target coordinate is itself a local linear operation. -/
theorem restrict_scaled (T : Tensor O X Y Z)
    (a : X' → X → O) (b : Y' → Y → O) (c : Z' → Z → O)
    (u : X' → O) (v : Y' → O) (w : Z' → O) :
    Tensor.restrict (fun x i => u x * a x i)
      (fun y j => v y * b y j) (fun z k => w z * c z k) T =
      fun x y z => u x * v y * w z * Tensor.restrict a b c T x y z := by
  funext x y z
  simp only [Tensor.restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

end CopyCalculation

section Projection

variable {M : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def fourierX (ζ : O) :
    (Fin M × (X × Unit)) → (Fin (6 * M) × X) → O :=
  copyLocal (fun x => x.2.1)
    (fun x r => ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))))

def fourierY (ζ : O) :
    (Fin M × (Y × Fin M)) → (Fin (6 * M) × (Fin M × Y)) → O :=
  copyLocal (fun y => (y.1, y.2.1))
    (fun y r => ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ))))

def fourierZ (ζ : O) (w : Fin (6 * M) → O) :
    (Fin M × (Z × Fin M)) → (Fin (6 * M) × (Fin M × Z)) → O :=
  copyLocal (fun z => (z.1, z.2.1))
    (fun z r => w r *
      ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (z.1 : ℤ))))

def projected (A : Fin M → Tensor O X Y Z) :
    Tensor O (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  fun x y z => if y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    then A y.1 x.2.1 y.2.1 z.2.1 else 0

/-- The actual independent local maps give exactly the projected tensor. -/
theorem fourier_restrict (A : Fin M → Tensor O X Y Z)
    (ζ : O) (w : Fin (6 * M) → O) (hζ : IsUnit ζ)
    (haverage : ∀ e : ℤ, -(3 * (M : ℤ)) < e → e < 3 * (M : ℤ) →
      (∑ r : Fin (6 * M), w r * ζ ^ ((r : ℤ) * e)) = if e = 0 then 1 else 0) :
    Tensor.restrict (fourierX ζ) (fourierY ζ) (fourierZ ζ w)
      (Tensor.directSum (fun _ : Fin (6 * M) => shared A)) = projected A := by
  classical
  rw [fourierX, fourierY, fourierZ, restrict_copies]
  funext x y z
  by_cases hyz : y.1 = z.1
  · have hphase : (∑ r : Fin (6 * M),
        ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))) *
          ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ))) *
          (w r *
            ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (z.1 : ℤ))))) =
        if phase y.1 x.1 y.2.2 z.2.2 = 0 then 1 else 0 := by
      calc
        _ = ∑ r : Fin (6 * M), w r * ζ ^ ((r : ℤ) * phase y.1 x.1 y.2.2 z.2.2) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [← hyz]
          calc
            _ = w r *
                ((ζ ^ ((r : ℤ) * (2 * (x.1 : ℤ))) *
                  ζ ^ ((r : ℤ) * ((y.2.2 : ℤ) - (y.1 : ℤ)))) *
                  ζ ^ ((r : ℤ) * (-(z.2.2 : ℤ) - (y.1 : ℤ)))) := by ring
            _ = _ := by
              rw [← upow_add hζ, ← upow_add hζ]
              congr 2
              dsimp [phase]
              ring
        _ = _ := by
          apply haverage <;> unfold phase <;> omega
    rw [hphase]
    simp [shared, projected, hyz, ite_mul]
  · simp [shared, projected, hyz]

end Projection

section Polynomial

variable {M : ℕ}

/-- The degree of a projected monomial, already known to be nonnegative. -/
def squareDegree (h g : Fin M) : ℕ :=
  squareExponent g h

/-- This is a polynomial array even though the individual local weights used
to realize its nonzero evaluations can be negative. -/
def separationPolynomial (A : Fin M → Tensor O X Y Z) :
    Tensor (Polynomial O) (Fin M × (X × Unit)) (Fin M × (Y × Fin M))
      (Fin M × (Z × Fin M)) :=
  fun x y z => if y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    then Polynomial.monomial (squareDegree y.1 x.1) (A y.1 x.2.1 y.2.1 z.2.1)
    else 0

theorem squareDegree_eq_zero_iff (h g : Fin M) : squareDegree h g = 0 ↔ g = h := by
  exact squareExponent_eq_zero_iff g h

/-- The zero coefficient is the full direct sum with an auxiliary dot product. -/
theorem separationPolynomial_constant (A : Fin M → Tensor O X Y Z) :
    (fun x y z => (separationPolynomial A x y z).coeff 0) = separated A := by
  funext x y z
  by_cases hxy : x.1 = y.1
  · by_cases hyz : y.1 = z.1
    · by_cases huv : y.2.2 = z.2.2
      · simp [separationPolynomial, separated, Tensor.directSum, Tensor.product,
          dotPairingX, phase, squareDegree, squareExponent, hxy, hyz, huv]
      · have hp : phase y.1 x.1 y.2.2 z.2.2 ≠ 0 := by
          intro hp
          have heq : (y.2.2 : ℤ) = (z.2.2 : ℤ) := by
            simpa [phase, hxy, sub_eq_zero] using hp
          exact huv (Fin.ext (by exact_mod_cast heq))
        have hsupport : ¬(y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0) :=
          fun h => hp h.2
        simp only [separationPolynomial, if_neg hsupport]
        simp [separated, Tensor.directSum, Tensor.product, dotPairingX, hxy, hyz, huv]
    · have hxz : x.1 ≠ z.1 := by simpa [hxy] using hyz
      simp [separationPolynomial, separated, Tensor.directSum, hyz, hxz]
  · have hdegree : squareDegree y.1 x.1 ≠ 0 := by
      exact fun h => hxy ((squareDegree_eq_zero_iff y.1 x.1).mp h)
    by_cases hs : y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
    · simp only [separationPolynomial, if_pos hs]
      simp [separated, Tensor.directSum, hxy,
        Polynomial.coeff_monomial, hdegree]
    · simp [separationPolynomial, hs, separated, Tensor.directSum, hxy]

theorem separationPolynomial_degree (A : Fin M → Tensor O X Y Z)
    (x : Fin M × (X × Unit)) (y : Fin M × (Y × Fin M))
    (z : Fin M × (Z × Fin M)) :
    (separationPolynomial A x y z).degree ≤ ((M - 1) ^ 2 : ℕ) := by
  apply Polynomial.degree_le_of_natDegree_le
  unfold separationPolynomial
  split_ifs
  · exact le_trans (Polynomial.natDegree_monomial_le _)
      (squareExponent_le x.1 y.1)
  · simp

def weightX (x : Fin M × (X × Unit)) : ℤ := (x.1 : ℤ) ^ 2

def weightY (y : Fin M × (Y × Fin M)) : ℤ :=
  (y.1 : ℤ) * (y.2.2 : ℤ) - (y.1 : ℤ) ^ 2

def weightZ (z : Fin M × (Z × Fin M)) : ℤ :=
  -(z.1 : ℤ) * (z.2.2 : ℤ)

/-- On the complete projected support, the local weights add to the actual
polynomial degree, including all zero and mismatched coefficients. -/
theorem separationPolynomial_eval (A : Fin M → Tensor O X Y Z)
    (t : O) (ht : IsUnit t) :
    (fun x y z => (separationPolynomial A x y z).eval t) =
      fun x y z => t ^ weightX x * t ^ weightY y * t ^ weightZ z * projected A x y z := by
  funext x y z
  by_cases hs : y.1 = z.1 ∧ phase y.1 x.1 y.2.2 z.2.2 = 0
  · have hsum : weightX x + weightY y + weightZ z =
        ((x.1 : ℤ) - (y.1 : ℤ)) ^ 2 := by
      dsimp [weightX, weightY, weightZ]
      rw [← hs.1]
      have hp := hs.2
      dsimp [phase] at hp
      nlinarith
    have hcast : (squareDegree y.1 x.1 : ℤ) = ((x.1 : ℤ) - (y.1 : ℤ)) ^ 2 :=
      Int.toNat_of_nonneg (sq_nonneg _)
    simp only [separationPolynomial, projected, if_pos hs, Polynomial.eval_monomial]
    rw [← upow_add ht, ← upow_add ht, hsum, ← hcast, upow_nat]
    ring
  · simp [separationPolynomial, projected, hs]

end Polynomial

section Realization

variable {M : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Every nonzero specialization comes from exactly the charged number of
source copies by three actual local linear maps. -/
theorem separationPolynomial_specializes (hM : 0 < M)
    (A : Fin M → Tensor O X Y Z) (t : O) (ht : IsUnit t) :
    (fun x y z => (separationPolynomial A x y z).eval t) ∈
      LocalTensor.orbit (Tensor.directSum (fun _ : Fin (6 * M) => shared A)) := by
  classical
  obtain ⟨ζ, w, hζ, haverage⟩ := phases hM
  refine ⟨(fun x i => t ^ weightX x * fourierX ζ x i),
    (fun y j => t ^ weightY y * fourierY ζ y j),
    (fun z k => t ^ weightZ z * fourierZ ζ w z k), ?_⟩
  rw [restrict_scaled, fourier_restrict A ζ w hζ haverage]
  exact separationPolynomial_eval A t ht

/-- The complete finite construction, without a rank or character premise.
The nonzero-evaluation witnesses are restrictions of the full source direct
sum; the constant tensor is itself a full direct sum of products. -/
theorem finite_charged_separation (hM : 0 < M)
    (A : Fin M → Tensor O X Y Z) :
    ∃ P : Tensor (Polynomial O) (Fin M × (X × Unit))
        (Fin M × (Y × Fin M)) (Fin M × (Z × Fin M)),
      (∀ x y z, (P x y z).coeff 0 = separated A x y z) ∧
      (∀ x y z, (P x y z).degree ≤ ((M - 1) ^ 2 : ℕ)) ∧
      (∀ t : O, IsUnit t → (fun x y z => (P x y z).eval t) ∈
        LocalTensor.orbit (Tensor.directSum (fun _ : Fin (6 * M) => shared A))) := by
  refine ⟨separationPolynomial A, ?_, separationPolynomial_degree A,
    separationPolynomial_specializes hM A⟩
  intro x y z
  exact congrFun (congrFun (congrFun (separationPolynomial_constant A) x) y) z

end Realization

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Separation


