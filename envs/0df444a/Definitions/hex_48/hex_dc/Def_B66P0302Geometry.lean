-- Prove2me | Definitions.hex_48.hex_dc.Def_B66P0302Geometry
-- name    : B66P0302Geometry
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T07:22:52.147524+00:00
-- url     : https://prove2.me/theorems/48dc2c6c-c2df-5f46-b268-a965262b56e4
-- title:
--   Coordinate geometry and affine frames for cross-layer supports
-- statement:
--   The coordinate set, pairings, affine maps, and orbit tools for the six-point base.
-- source:
--   Formalized research result, inventory entry P03-02.

import Definitions.hex_a4.hex_c8.Def_B66P0302
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace P0302

def baseMember (a : Fin 16) : Bool :=
  decide (∃ i : Fin 6, basePoints i=a)

/-- A canonical representative of an unordered offset pair `{a, a XOR d}`. -/
def offsetRepresentatives (d : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun a => a.val < (xor16 a d).val

/-- A point in the third layer contributes a useful diagonal exactly when
one of the opposite pairs of the resulting four corners lies in the base. -/
def admissibleCorners (d e : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun w =>
    (baseMember w && baseMember (xor16 (xor16 w d) e)) ||
    (baseMember (xor16 w d) && baseMember (xor16 w e))

/-- The third offset is `a XOR b XOR w`, represented by its translated
corner coordinate `w`; the two double layers use canonical pair offsets. -/
def fixedLayerWitnesses : Finset (Sigma fun _ : Fin 16 × Fin 16 => Fin 16 × Fin 16 × Fin 16) :=
  matchingDifferencePairs.sigma fun d =>
    (offsetRepresentatives d.1) ×ˢ ((offsetRepresentatives d.2) ×ˢ admissibleCorners d.1 d.2)

def singletonOffset (a b w : Fin 16) : Fin 16 := xor16 (xor16 a b) w

theorem singletonOffset_inj (a b : Fin 16) : Function.Injective (singletonOffset a b) := by
  intro w w' h
  apply Fin.ext
  have E := congrArg Fin.val h
  change (a.val ^^^ b.val) ^^^ w.val = (a.val ^^^ b.val) ^^^ w'.val at E
  have H := congrArg (fun n : ℕ => (a.val ^^^ b.val) ^^^ n) E
  simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using H

theorem offsets_card (d : Fin 16) : d ≠ 0 → (offsetRepresentatives d).card=8 := by
  fin_cases d <;> decide +kernel

theorem matching_fiber (d e : Fin 16) :
    matchingDifferences d e = true → d ≠ 0 ∧ e ≠ 0 ∧ (admissibleCorners d e).card=4 := by
  revert e
  fin_cases d <;> decide +kernel

/-- The actual fixed-layer coordinate count. There are no unconstrained
placeholder diagonal indices: the singleton coordinate is filtered by the
four-corner predicate. -/
theorem fixed_layer_coordinate_witness_count
    (matching_difference_count : matchingDifferencePairs.card = 90) :
    fixedLayerWitnesses.card = 23040 := by
  classical
  unfold fixedLayerWitnesses
  rw [Finset.card_sigma]
  calc
    _ = ∑ _d ∈ matchingDifferencePairs, (8*8*4 : ℕ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have H : matchingDifferences d.1 d.2 = true := (Finset.mem_filter.1 hd).2
      obtain ⟨a,b,c⟩ := matching_fiber d.1 d.2 H
      simp only [Finset.card_product,offsets_card _ a,offsets_card _ b,c]
    _ = 23040 := by simp [matching_difference_count]

end P0302

namespace P0302

/-- A q-bit quotient label, with xor as vector addition over F₂. -/

def nonzeroLabels (q : ℕ) : Finset (LayerLabel q) := Finset.univ.erase (zeroLayer q)

/-- Order the two double layers by label, so swapping the double layers
cannot create a second parameterization. The single layer is their xor. -/
def increasingDoubleLayers (q : ℕ) : Finset (LayerLabel q × LayerLabel q) :=
  ((nonzeroLabels q) ×ˢ (nonzeroLabels q)).filter fun t => t.1<t.2

abbrev Shape := Sigma fun _ : Fin 16 × Fin 16 => Fin 16 × Fin 16 × Fin 16
abbrev QuotientCoordinates (q : ℕ) := (LayerLabel q × LayerLabel q) × Shape

def quotientCoordinates (q : ℕ) : Finset (QuotientCoordinates q) :=
  increasingDoubleLayers q ×ˢ fixedLayerWitnesses

theorem two_choose (n : ℕ) : 2*n.choose 2=n*(n-1) := by
  have H := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [show 2=1+1 by decide,Nat.descFactorial_succ,Nat.descFactorial_one] at H
  have F : Nat.factorial (1+1)=2 := by decide
  rw [F] at H
  exact H.symm.trans (Nat.mul_comm _ _)

/-- Count of the actual canonical `(double, double, singleton)` coordinate
shape described by the base matching and corner conditions. This count is
not a classification of unrestricted repairs by four-point relations. -/
theorem quotient_coordinate_count (q : ℕ) (pairCount : matchingDifferencePairs.card=90) :
    (quotientCoordinates q).card=11520*(2^q-1)*(2^q-2) := by
  unfold quotientCoordinates increasingDoubleLayers
  rw [Finset.card_product,Finset.card_product_filter_lt,fixed_layer_coordinate_witness_count pairCount]
  have E : (nonzeroLabels q).card=2^q-1 := by simp [nonzeroLabels,Finset.card_erase_of_mem]
  rw [E]
  calc
    _ = 11520*(2*((2^q-1).choose 2)) := by ring
    _ = _ := by rw [two_choose,Nat.sub_sub]; ring

theorem three_layers {q : ℕ} {u v : LayerLabel q} (p : (u,v)∈increasingDoubleLayers q) :
    u≠v ∧ u≠sumLayer u v ∧ v≠sumLayer u v := by
  have D := (Finset.mem_filter.1 p)
  obtain ⟨u0,v0⟩ := Finset.mem_product.1 D.1
  have uN : u≠zeroLayer q := (Finset.mem_erase.1 u0).1
  have vN : v≠zeroLayer q := (Finset.mem_erase.1 v0).1
  refine ⟨ne_of_lt D.2,?_,?_⟩
  · intro eq
    have X : u.val=u.val^^^v.val := congrArg Fin.val eq
    have E := congrArg (fun x => u.val^^^x) X
    apply vN
    apply Fin.ext
    change v.val=0
    exact (by simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using E.symm)
  · intro eq
    have X : v.val=u.val^^^v.val := congrArg Fin.val eq
    rw [Nat.xor_comm] at X
    have E := congrArg (fun x => v.val^^^x) X
    apply uN
    apply Fin.ext
    change u.val=0
    exact (by simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using E.symm)

/-- Assemble the five distinct external points encoded by a coordinate witness. -/
def externalSupport {q : ℕ} (w : QuotientCoordinates q) : Finset (Fin 16 × LayerLabel q) :=
  let u := w.1.1
  let v := w.1.2
  let d := w.2.1.1
  let e := w.2.1.2
  let a := w.2.2.1
  let b := w.2.2.2.1
  let k := w.2.2.2.2
  ({(a,u),(xor16 a d,u)} ∪ {(b,v),(xor16 b e,v)}) ∪ {(singletonOffset a b k,sumLayer u v)}

theorem external_support_has_five {q : ℕ} (w : QuotientCoordinates q)
    (H : w∈quotientCoordinates q) : (externalSupport w).card=5 := by
  classical
  rcases w with ⟨⟨u,v⟩,⟨⟨d,e⟩,⟨a,b,k⟩⟩⟩
  have ⟨L,S⟩ := Finset.mem_product.1 H
  have ⟨uv,uz,vz⟩ := three_layers L
  have D := (Finset.mem_sigma.1 S).2
  have A := (Finset.mem_product.1 D).1
  have B := (Finset.mem_product.1 (Finset.mem_product.1 D).2).1
  have ha : a≠xor16 a d := fun eq => (not_lt_of_ge (le_of_eq (congrArg Fin.val eq).symm)) (Finset.mem_filter.1 A).2
  have hb : b≠xor16 b e := fun eq => (not_lt_of_ge (le_of_eq (congrArg Fin.val eq).symm)) (Finset.mem_filter.1 B).2
  let P : Finset (Fin 16×LayerLabel q) := {(a,u),(xor16 a d,u)}
  let Q : Finset (Fin 16×LayerLabel q) := {(b,v),(xor16 b e,v)}
  let R : Finset (Fin 16×LayerLabel q) := {(singletonOffset a b k,sumLayer u v)}
  have p (x : Fin 16×LayerLabel q) (hx : x∈P) : x.2=u := by
    rcases Finset.mem_insert.1 hx with E|E
    · exact congrArg Prod.snd E
    · exact congrArg Prod.snd (Finset.mem_singleton.1 E)
  have r (x : Fin 16×LayerLabel q) (hx : x∈Q) : x.2=v := by
    rcases Finset.mem_insert.1 hx with E|E
    · exact congrArg Prod.snd E
    · exact congrArg Prod.snd (Finset.mem_singleton.1 E)
  have PQ : Disjoint P Q := Finset.disjoint_left.2 fun x h1 h2 => uv ((p x h1).symm.trans (r x h2))
  have PQR : Disjoint (P∪Q) R := Finset.disjoint_left.2 fun x h1 h2 => by
    have J : x.2=sumLayer u v := congrArg Prod.snd (Finset.mem_singleton.1 h2)
    rcases Finset.mem_union.1 h1 with hp|hq
    · exact uz ((p x hp).symm.trans J)
    · exact vz ((r x hq).symm.trans J)
  change ((P∪Q)∪R).card=5
  rw [Finset.card_union_of_disjoint PQR,Finset.card_union_of_disjoint PQ]
  have P2 : P.card=2 := Finset.card_pair (fun eq=>ha (congrArg Prod.fst eq))
  have Q2 : Q.card=2 := Finset.card_pair (fun eq=>hb (congrArg Prod.fst eq))
  rw [P2,Q2,show R.card=1 by simp [R]]

end P0302

namespace P0302

def layerOffsets {q : ℕ} (s : Finset (Fin 16×LayerLabel q)) (l : LayerLabel q) : Finset (Fin 16) :=
  ((s.filter fun p => p.2=l).image Prod.fst)

theorem offsets_of_support {q : ℕ} (w : QuotientCoordinates q) (hw : w∈quotientCoordinates q)
    (l : LayerLabel q) : layerOffsets (externalSupport w) l =
      if l=w.1.1 then {w.2.2.1,xor16 w.2.2.1 w.2.1.1}
      else if l=w.1.2 then {w.2.2.2.1,xor16 w.2.2.2.1 w.2.1.2}
      else if l=sumLayer w.1.1 w.1.2 then {singletonOffset w.2.2.1 w.2.2.2.1 w.2.2.2.2}
      else ∅ := by
  obtain ⟨⟨u,v⟩,⟨⟨d,e⟩,⟨a,b,k⟩⟩⟩ := w
  obtain ⟨uv,uz,vz⟩ := three_layers (Finset.mem_product.1 hw).1
  ext x
  by_cases hu : l=u
  · subst l
    simp [layerOffsets,externalSupport,uv,uz]
  by_cases hv : l=v
  · subst l
    simp [layerOffsets,externalSupport,vz,Ne.symm uv]
  by_cases hz : l=sumLayer u v
  · subst l
    simpa [layerOffsets,externalSupport,Ne.symm uz,Ne.symm vz] using
      (eq_comm : singletonOffset a b k=x ↔ x=singletonOffset a b k)
  · simp [layerOffsets,externalSupport,hu,hv,hz]

theorem offset_lt {q : ℕ} {u v : LayerLabel q} {d e a b k : Fin 16}
    (H : ((u,v),⟨(d,e),(a,b,k)⟩)∈quotientCoordinates q) :
    a < xor16 a d ∧ b < xor16 b e := by
  have T := (Finset.mem_sigma.1 (Finset.mem_product.1 H).2).2
  exact ⟨(Finset.mem_filter.1 (Finset.mem_product.1 T).1).2,
    (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_product.1 T).2).1).2⟩

theorem double_layers {q : ℕ} (w : QuotientCoordinates q) (hw : w∈quotientCoordinates q)
    (l : LayerLabel q) : (layerOffsets (externalSupport w) l).card=2 ↔ l∈({w.1.1,w.1.2}:Finset _) := by
  obtain ⟨⟨u,v⟩,⟨⟨d,e⟩,⟨a,b,k⟩⟩⟩ := w
  have ⟨al,bl⟩ := offset_lt hw
  obtain ⟨uv,uz,vz⟩ := three_layers (Finset.mem_product.1 hw).1
  rw [offsets_of_support _ hw]
  by_cases hu : l=u
  · simp [hu,Finset.card_pair (ne_of_lt al)]
  by_cases hv : l=v
  · simp [hv,Ne.symm uv,Finset.card_pair (ne_of_lt bl)]
  by_cases hz : l=sumLayer u v
  · simp [hz,Ne.symm uz,Ne.symm vz]
  · simp [hu,hv,hz]

theorem ordered_pair_unique {A : Type} [LinearOrder A] {a b c d : A}
    (ab : a<b) (cd : c<d) (E : ({a,b}:Finset A)={c,d}) : a=c ∧ b=d := by
  have aM : a∈({c,d}:Finset A) := by rw [←E]; simp
  have cM : c∈({a,b}:Finset A) := by rw [E]; simp
  obtain ha|ha := Finset.mem_insert.1 aM
  · have bM : b∈({c,d}:Finset A) := by rw [←E]; simp
    rcases Finset.mem_insert.1 bM with h|h
    · exact False.elim ((ne_of_gt ab) (h.trans ha.symm))
    · exact ⟨ha,Finset.mem_singleton.1 h⟩
  · have eq := Finset.mem_singleton.1 ha
    rcases Finset.mem_insert.1 cM with h|h
    · exact False.elim ((ne_of_lt cd) (h.trans eq))
    · have hc := Finset.mem_singleton.1 h
      exact False.elim ((not_lt_of_ge (le_of_lt cd)) (eq.symm ▸ hc.symm ▸ ab))

theorem xor_inj_right (a : Fin 16) : Function.Injective (xor16 a) := by
  intro d e H
  apply Fin.ext
  have E := congrArg (fun x : Fin 16 => a.val^^^(x.val)) H
  change a.val^^^(a.val^^^d.val)=a.val^^^(a.val^^^e.val) at E
  simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using E

theorem external_support_injOn (q : ℕ) :
    Set.InjOn (@externalSupport q) ↑(quotientCoordinates q) := by
  rintro ⟨⟨u,v⟩,⟨⟨d,e⟩,⟨a,b,k⟩⟩⟩ H ⟨⟨u',v'⟩,⟨⟨d',e'⟩,⟨a',b',k'⟩⟩⟩ J E
  have UL := (Finset.mem_filter.1 (Finset.mem_product.1 H).1).2
  have UL' := (Finset.mem_filter.1 (Finset.mem_product.1 J).1).2
  have UD : ({u,v}:Finset _)={u',v'} := by
    ext l
    rw [←double_layers _ H, ←double_layers _ J,E]
  obtain ⟨rfl,rfl⟩ := ordered_pair_unique UL UL' UD
  have ⟨uv,uz,vz⟩ := three_layers (Finset.mem_product.1 H).1
  have ⟨al,bl⟩ := offset_lt H
  have ⟨al',bl'⟩ := offset_lt J
  have K (l : LayerLabel q) := congrArg (fun s => layerOffsets s l) E
  have Ea : ({a,xor16 a d}:Finset _)={a',xor16 a' d'} := by
    simpa [offsets_of_support _ H u,offsets_of_support _ J u] using K u
  have Eb : ({b,xor16 b e}:Finset _)={b',xor16 b' e'} := by
    simpa [offsets_of_support _ H v,offsets_of_support _ J v,Ne.symm uv] using K v
  obtain ⟨rfl,Ed⟩ := ordered_pair_unique al al' Ea
  obtain ⟨rfl,Ee⟩ := ordered_pair_unique bl bl' Eb
  have Ed' := xor_inj_right _ Ed
  have Ee' := xor_inj_right _ Ee
  subst d'
  subst e'
  have Ek : singletonOffset a b k=singletonOffset a b k' := by
    simpa [offsets_of_support _ H (sumLayer u v),offsets_of_support _ J (sumLayer u v),Ne.symm uz,Ne.symm vz] using K (sumLayer u v)
  have Ek' := singletonOffset_inj a b Ek
  subst k'
  rfl

/-- The canonical coordinates count actual unordered five-point sets, not
ordered tuples or coordinate choices with multiplicity. -/
theorem external_support_count (q : ℕ) (pairCount : matchingDifferencePairs.card=90) :
    ((quotientCoordinates q).image externalSupport).card = 11520*(2^q-1)*(2^q-2) := by
  rw [Finset.card_image_of_injOn (external_support_injOn q),quotient_coordinate_count q pairCount]

end P0302

namespace P0302

local infixl:65 " ⊕₄ " => xor16

theorem nibble_zero (x : Fin 16) : x ⊕₄ 0=x := Fin.ext (Nat.xor_zero x.val)
theorem zero_nibble (x : Fin 16) : 0 ⊕₄ x=x := Fin.ext (Nat.zero_xor x.val)
theorem nibble_self (x : Fin 16) : x ⊕₄ x=0 := Fin.ext (Nat.xor_self x.val)
theorem nibble_assoc (x y z : Fin 16) : x ⊕₄ y ⊕₄ z=x ⊕₄ (y ⊕₄ z) := Fin.ext (Nat.xor_assoc x.val y.val z.val)
theorem nibble_comm (x y : Fin 16) : x ⊕₄ y=y ⊕₄ x := Fin.ext (Nat.xor_comm x.val y.val)
theorem nibble_cancel (x y : Fin 16) : x ⊕₄ y ⊕₄ y=x := by rw [nibble_assoc,nibble_self,nibble_zero]
theorem nibble_central_cancel (x y z : Fin 16) : x ⊕₄ y ⊕₄ z ⊕₄ y=x ⊕₄ z := by
  rw [nibble_assoc x y z,nibble_comm y z,←nibble_assoc,nibble_cancel]

def IsNibbleAffine (f : Fin 16→Fin 16) : Prop := ∀ x y, f (x ⊕₄ y)=f x ⊕₄ f y ⊕₄ f 0

theorem IsNibbleAffine.three {f : Fin 16→Fin 16} (A : IsNibbleAffine f) (x y z : Fin 16) :
    f (x ⊕₄ y ⊕₄ z)=f x ⊕₄ f y ⊕₄ f z := by
  rw [A (x ⊕₄ y) z,A x y,nibble_central_cancel]

def pairIndicator (i j k : Fin 6) : Bool := (k==i)||(k==j)

def affineColor (i j : Fin 6) (x : Fin 16) : Bool :=
  let c := pairIndicator i j
  let b := c 0
  let d (k : Nat) (l : Fin 6) := x.val.testBit k && Bool.xor (c l) b
  Bool.xor (Bool.xor (Bool.xor (Bool.xor b (d 0 1)) (d 1 2)) (d 2 3)) (d 3 4)

def transpositionLift (i j : Fin 6) (x : Fin 16) :=
  if affineColor i j x then x ⊕₄ (basePoints i ⊕₄ basePoints j) else x

theorem swap_involutive (i j : Fin 6) : Function.Involutive (transpositionLift i j) := by
  show ∀ x : Fin 16,transpositionLift i j (transpositionLift i j x)=x
  revert j
  fin_cases i <;> decide +kernel

theorem swap_affine (i j : Fin 6) : IsNibbleAffine (transpositionLift i j) := by
  unfold IsNibbleAffine
  revert j
  fin_cases i <;> decide +kernel

theorem swap_base (i j k : Fin 6) : transpositionLift i j (basePoints k)=basePoints (Equiv.swap i j k) := by
  revert j k
  fin_cases i <;> decide +kernel

/-- Every permutation of the six base points extends to an affine
permutation of the sixteen points of the additive four-bit space. -/
theorem base_permutation_affine (p : Equiv.Perm (Fin 6)) :
    ∃ f : Equiv.Perm (Fin 16), IsNibbleAffine f ∧ ∀ i,f (basePoints i)=basePoints (p i) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,fun x y=> (nibble_zero (x ⊕₄ y)).symm,fun i=>rfl⟩
  | swap_mul p i j _ ih =>
    obtain ⟨f,aff,base⟩ := ih
    let g := (swap_involutive i j).toPerm (transpositionLift i j)
    refine ⟨g*f,?_,?_⟩
    · intro x y
      change g (f (x ⊕₄ y))=g (f x) ⊕₄ g (f y) ⊕₄ g (f 0)
      rw [aff]
      exact IsNibbleAffine.three (swap_affine i j) (f x) (f y) (f 0)
    · intro k
      change transpositionLift i j (f (basePoints k))=basePoints (Equiv.swap i j (p k))
      rw [base,swap_base]

end P0302

namespace P0302

theorem xor_shuffle (a b c d : ℕ) : (a^^^b)^^^(c^^^d)=(a^^^c)^^^(b^^^d) := by
  rw [Nat.xor_assoc a b (c^^^d),←Nat.xor_assoc b c d,Nat.xor_comm b c,
    Nat.xor_assoc c b d,←Nat.xor_assoc a c (b^^^d)]

theorem xor_cancel_right (a b : ℕ) : (a^^^b)^^^b=a := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem xor_cancel_rhs {a b z : ℕ} (e : a^^^z=b^^^z) : a=b := by
  have c := congrArg (fun t : ℕ=>t^^^z) e
  rwa [xor_cancel_right,xor_cancel_right] at c

structure XorMap where
  act : ℕ→ℕ
  atZero : act 0=0
  onXor : ∀ x y,act (x^^^y)=act x^^^act y

namespace XorMap

def zero : XorMap := ⟨fun _=>0,rfl,by intro; simp⟩

def toggle (v n : ℕ) := if n%2=1 then v else 0

theorem toggle_xor (v x y : ℕ) : toggle v (x^^^y)=toggle v x^^^toggle v y := by
  by_cases X : x%2=1 <;> by_cases Y : y%2=1 <;>
    simp [toggle,Nat.xor_mod_two_eq_one,X,Y]

def extend (f : XorMap) (v : ℕ) : XorMap where
  act n := f.act (n/2)^^^toggle v n
  atZero := by simp [toggle,f.atZero]
  onXor x y := by
    simp only [Nat.xor_div_two,toggle_xor,f.onXor,xor_shuffle]

theorem extend_even (f : XorMap) (v n : ℕ) : (f.extend v).act (2*n)=f.act n := by
  unfold extend toggle
  have M : (2*n)%2=0 := by omega
  have D : (2*n)/2=n := by omega
  simp [M,D]

theorem extend_one (f : XorMap) (v : ℕ) : (f.extend v).act 1=v := by
  simp [extend,toggle,f.atZero]

theorem division_bound {n r : ℕ} (h : n<2^(r+1)) : n/2<2^r := by
  rw [pow_succ] at h
  omega

theorem extend_injective (f : XorMap) (v r : ℕ)
    (hf : ∀ ⦃x y⦄,x<2^r → y<2^r → f.act x=f.act y → x=y)
    (nov : ∀ i<2^r, f.act i≠v) :
    ∀ ⦃x y⦄,x<2^(r+1) → y<2^(r+1) → (f.extend v).act x=(f.extend v).act y → x=y := by
  intro x y X Y E
  have xQ := division_bound X
  have yQ := division_bound Y
  have xyQ := Nat.xor_lt_two_pow xQ yQ
  change f.act (x/2)^^^toggle v x=f.act (y/2)^^^toggle v y at E
  by_cases oddX : x%2=1 <;> by_cases oddY : y%2=1
  · simp only [toggle,if_pos oddX,if_pos oddY] at E
    have q := hf xQ yQ (xor_cancel_rhs E)
    omega
  · simp only [toggle,if_pos oddX,if_neg oddY,Nat.xor_zero] at E
    have U : f.act (x/2^^^y/2)=v := by
      rw [f.onXor,←E,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    exact False.elim (nov _ xyQ U)
  · simp only [toggle,if_neg oddX,if_pos oddY,Nat.xor_zero] at E
    have U : f.act (x/2^^^y/2)=v := by
      rw [f.onXor,E,Nat.xor_comm (f.act (y/2)) v,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    exact False.elim (nov _ xyQ U)
  · simp only [toggle,if_neg oddX,if_neg oddY,Nat.xor_zero] at E
    have q := hf xQ yQ E
    omega

end XorMap

structure RankFrame (r : ℕ) where
  layers : XorMap
  shift : XorMap
  injectiveOn : ∀ ⦃x y⦄,x<2^r → y<2^r → layers.act x=layers.act y → x=y
  shiftBound : ∀ x, shift.act x<16

def zeroFrame : RankFrame 0 := ⟨XorMap.zero,XorMap.zero,by intro x y X Y _; simp at X Y; omega,by simp [XorMap.zero]⟩

def newFrame {r : ℕ} (F : RankFrame r) (a l : ℕ) (A : a<16)
    (fresh : ∀ i<2^r, F.layers.act i≠l) : RankFrame (r+1) where
  layers := F.layers.extend l
  shift := F.shift.extend a
  injectiveOn := XorMap.extend_injective _ _ _ F.injectiveOn fresh
  shiftBound x := by
    change F.shift.act (x/2)^^^XorMap.toggle a x<16
    have S : XorMap.toggle a x<16 := by unfold XorMap.toggle; split <;> omega
    exact Nat.xor_lt_two_pow (n:=4) (F.shiftBound _) S

def RankFrame.decode {r : ℕ} (F : RankFrame r) (p : RawPoint) : RawPoint :=
  (p.1^^^F.shift.act p.2,F.layers.act p.2)

theorem RankFrame.decode_xor {r : ℕ} (F : RankFrame r) (p q : RawPoint) :
    F.decode (pointXor p q)=pointXor (F.decode p) (F.decode q) := by
  simp only [pointXor,RankFrame.decode,F.layers.onXor,F.shift.onXor,xor_shuffle]

theorem RankFrame.decode_base {r : ℕ} (F : RankFrame r) (a : ℕ) : F.decode (a,0)=(a,0) := by
  simp [RankFrame.decode,F.layers.atZero,F.shift.atZero]

theorem RankFrame.decode_inj {r : ℕ} (F : RankFrame r) {p q : RawPoint}
    (P : p.2<2^r) (Q : q.2<2^r) (E : F.decode p=F.decode q) : p=q := by
  have l := F.injectiveOn P Q (congrArg Prod.snd E)
  have b : p.1^^^F.shift.act p.2=q.1^^^F.shift.act q.2 := congrArg Prod.fst E
  rw [←l] at b
  exact Prod.ext (xor_cancel_rhs b) l

def bumpLabel (p : RawPoint) : RawPoint := (p.1,2*p.2)

/-- Normalized lists use one new coordinate and zero offset for each
innovation; dependent positions alone carry arbitrary four-bit offsets.
The newest basis coordinate occupies the low bit. -/
inductive Normalized : ℕ→List RawPoint→Prop
  | nil : Normalized 0 []
  | dependent {r : ℕ} {xs : List RawPoint} {a l : ℕ} : Normalized r xs → a<16 → 0<l → l<2^r →
      Normalized r ((a,l)::xs)
  | independent {r : ℕ} {xs : List RawPoint} : Normalized r xs → Normalized (r+1) ((0,1)::xs.map bumpLabel)

theorem normalized_bounded {r : ℕ} {xs : List RawPoint} (Z : Normalized r xs) :
    r≤xs.length ∧ ∀ p∈xs,p.1<16 ∧ 0<p.2 ∧ p.2<2^r := by
  induction Z with
  | nil => simp
  | @dependent r xs a l _ A L U ih =>
    refine ⟨by simp only [List.length_cons]; omega,?_⟩
    intro p P
    rcases List.mem_cons.1 P with E|E
    · subst p; exact ⟨A,L,U⟩
    · exact ih.2 p E
  | @independent r xs _ ih =>
    refine ⟨by simpa using Nat.succ_le_succ ih.1,?_⟩
    intro p P
    rcases List.mem_cons.1 P with E|E
    · subst p
      have H := Nat.two_pow_pos r
      rw [pow_succ]
      simp
      omega
    · obtain ⟨q,Q,rfl⟩ := List.mem_map.1 E
      have H := ih.2 q Q
      unfold bumpLabel
      rw [pow_succ]
      exact ⟨H.1,by omega,by omega⟩

/-- Every finite exterior list can be put into the normalized form through
an injective additive map of its layer span and a layer-linear base shift.
Both transformations preserve XOR-zero four-point relations. -/
theorem normalize_list (xs : List RawPoint) (exterior : ∀ p∈xs,p.1<16 ∧ 0<p.2) :
    ∃ (r : ℕ) (F : RankFrame r) (ys : List RawPoint), Normalized r ys ∧ ys.map F.decode=xs := by
  classical
  induction xs with
  | nil => exact ⟨0,zeroFrame,[],.nil,rfl⟩
  | cons p xs ih =>
    obtain ⟨a,l⟩ := p
    obtain ⟨A,L⟩ := exterior (a,l) (List.mem_cons_self ..)
    obtain ⟨r,F,ys,N,E⟩ := ih (fun p h=>exterior p (List.mem_cons_of_mem _ h))
    by_cases inSpan : ∃ i<2^r,F.layers.act i=l
    · obtain ⟨i,H,I⟩ := inSpan
      have nz : 0<i := by
        by_contra neg
        have J : i=0 := by omega
        rw [J,F.layers.atZero] at I
        omega
      refine ⟨r,F,(a^^^F.shift.act i,i)::ys,
        .dependent N (Nat.xor_lt_two_pow (n:=4) A (F.shiftBound i)) nz H,?_⟩
      simp [RankFrame.decode,xor_cancel_right,I,E]
    · have fresh : ∀ i<2^r,F.layers.act i≠l := fun i hi h=>inSpan ⟨i,hi,h⟩
      refine ⟨r+1,newFrame F a l A fresh,(0,1)::ys.map bumpLabel,.independent N,?_⟩
      have M : (ys.map bumpLabel).map (newFrame F a l A fresh).decode=ys.map F.decode := by
        rw [List.map_map]
        apply List.map_congr_left
        intro p _
        simp [RankFrame.decode,bumpLabel,newFrame,XorMap.extend_even]
      rw [List.map_cons,M,E]
      congr 1
      simp [RankFrame.decode,newFrame,XorMap.extend_one]

end P0302

namespace P0302

theorem extend_bound (L : XorMap) (v i r q : ℕ) (iB : i<2^(r+1))
    (vB : v<2^q) (B : ∀ j<2^r,L.act j<2^q) : (L.extend v).act i<2^q := by
  apply Nat.xor_lt_two_pow (B _ (XorMap.division_bound iB))
  unfold XorMap.toggle
  split <;> simp_all [Nat.two_pow_pos]

theorem complete_marking (r k : ℕ) (L : XorMap)
    (B : ∀ i<2^r,L.act i<2^(r+k))
    (I : ∀ ⦃x y⦄,x<2^r → y<2^r → L.act x=L.act y → x=y) :
    ∃ F : XorMap, (∀ i<2^(r+k),F.act i<2^(r+k)) ∧
      (∀ ⦃x y⦄,x<2^(r+k) → y<2^(r+k) → F.act x=F.act y → x=y) ∧
      ∀ i<2^r,F.act (i*2^k)=L.act i := by
  classical
  induction k generalizing r L with
  | zero => exact ⟨L,by simpa using B,by simpa using I,by simp⟩
  | succ k ih =>
    let f (i : Fin (2^r)) : Fin (2^(r+(k+1))) := ⟨L.act i.val,B i.val i.isLt⟩
    have notSurj : ¬Function.Surjective f := by
      intro h
      have le := Fintype.card_le_of_surjective f h
      simp only [Fintype.card_fin] at le
      have lt := Nat.pow_lt_pow_right (by decide : 1<2) (show r<r+(k+1) by omega)
      omega
    unfold Function.Surjective at notSurj
    push Not at notSurj
    obtain ⟨v,nov⟩ := notSurj
    have N : ∀ i<2^r,L.act i≠v.val := by
      intro i h e
      exact nov ⟨i,h⟩ (Fin.ext e)
    let G := L.extend v.val
    have E : r+1+k=r+(k+1) := by omega
    have GB : ∀ i<2^(r+1),G.act i<2^(r+1+k) := by
      rw [E]
      exact fun i hi=>extend_bound L _ i r _ hi v.isLt B
    obtain ⟨F,FB,FI,H⟩ := ih (r+1) G GB (XorMap.extend_injective L v.val r I N)
    refine ⟨F,by rwa [E] at FB,by rwa [E] at FI,?_⟩
    intro i hi
    have b : 2*i<2^(r+1) := by rw [pow_succ]; omega
    have mul : i*2^(k+1)=2*i*2^k := by rw [pow_succ]; ring
    rw [mul,H (2*i) b,XorMap.extend_even]

def pairMarking (u v : ℕ) := (XorMap.zero.extend u).extend v

theorem pairMarking_bound {q u v : ℕ} (U : u<2^q) (V : v<2^q) (x : ℕ) :
    (pairMarking u v).act x<2^q := by
  have p := Nat.two_pow_pos q
  unfold pairMarking XorMap.extend XorMap.zero
  simp only [Nat.zero_xor]
  apply Nat.xor_lt_two_pow <;> unfold XorMap.toggle <;> split <;> assumption

theorem pairMarking_inj {u v : ℕ} (U : u≠0) (V : v≠0) (D : u≠v) :
    ∀ ⦃x y⦄,x<2^2 → y<2^2 → (pairMarking u v).act x=(pairMarking u v).act y → x=y := by
  have I : ∀ ⦃x y : ℕ⦄,x<2^0 → y<2^0 → XorMap.zero.act x=XorMap.zero.act y → x=y := by
    intro x y X Y _
    simp at X Y
    omega
  apply XorMap.extend_injective _ _ 1 (XorMap.extend_injective _ _ 0 I _) _
  · intro i h
    exact U.symm
  · intro i h
    have p : i=0 ∨ i=1 := by omega
    rcases p with rfl|rfl
    · rw [(XorMap.zero.extend u).atZero]
      exact V.symm
    · rw [XorMap.extend_one]
      exact D

theorem layer_action_base {q : ℕ} {u v : LayerLabel q} (U : u≠zeroLayer q) (V : v≠zeroLayer q)
    (D : u≠v) : ∃ e : Equiv.Perm (LayerLabel q),
    (∀ x y,e (sumLayer x y)=sumLayer (e x) (e y)) ∧
    (e.symm u).val=2*2^(q-2) ∧ (e.symm v).val=2^(q-2) := by
  classical
  have un : u.val≠0 := fun e=>U (Fin.ext e)
  have vn : v.val≠0 := fun e=>V (Fin.ext e)
  have dn : u.val≠v.val := fun e=>D (Fin.ext e)
  have q2 : 2≤q := by
    by_contra h
    have s : q=0 ∨ q=1 := by omega
    obtain eq|eq := s
    · subst q
      have ub := u.isLt
      simp at ub
      omega
    · subst q
      have ub := u.isLt
      have vb := v.isLt
      simp at ub vb
      omega
  have E : 2+(q-2)=q := by omega
  let L := pairMarking u.val v.val
  have B : ∀ i<2^2,L.act i<2^(2+(q-2)) := by
    rw [E]
    exact fun i _=>pairMarking_bound u.isLt v.isLt i
  obtain ⟨F,FB,FI,H⟩ := complete_marking 2 (q-2) L B (pairMarking_inj un vn dn)
  rw [E] at FB FI
  let f (x : LayerLabel q) : LayerLabel q := ⟨F.act x.val,FB _ x.isLt⟩
  have fI : Function.Injective f := fun x y h=>Fin.ext (FI x.isLt y.isLt (congrArg Fin.val h))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨fI,rfl⟩)
  have eq_u := H 2 (by decide)
  have eq_v := H 1 (by decide)
  have S (x : LayerLabel q) : F.act (e.symm x).val=x.val := congrArg Fin.val (e.apply_symm_apply x)
  have uv : L.act 2=u.val :=
    (XorMap.extend_even (XorMap.zero.extend u.val) v.val 1).trans (XorMap.extend_one _ _)
  have vv : L.act 1=v.val := by simp [L,pairMarking,XorMap.extend_one]
  have T (i : ℕ) (iB : i<2^2) : i*2^(q-2)<2^q := by
    have lt := Nat.mul_lt_mul_of_pos_right iB (Nat.two_pow_pos (q-2))
    rwa [←pow_add,E] at lt
  refine ⟨e,(fun x y=>Fin.ext (F.onXor x.val y.val)),?_,?_⟩
  · exact FI (e.symm u).isLt (T 2 (by decide)) ((S u).trans ((eq_u.trans uv).symm))
  · have eq := FI (e.symm v).isLt (T 1 (by decide)) ((S v).trans ((eq_v.trans vv).symm))
    simpa only [one_mul] using eq

theorem linear_inverse {q : ℕ} (f : Equiv.Perm (LayerLabel q))
    (L : ∀ x y,f (sumLayer x y)=sumLayer (f x) (f y)) (x y : LayerLabel q) :
    f.symm (sumLayer x y)=sumLayer (f.symm x) (f.symm y) := by
  apply f.injective
  rw [f.apply_symm_apply,L,f.apply_symm_apply,f.apply_symm_apply]

/-- Any ordered independent pair of binary labels can be moved to any
other ordered independent pair by a quotient linear automorphism. -/
theorem quotient_pair_action {q : ℕ} {u v u' v' : LayerLabel q} (U : u≠zeroLayer q) (V : v≠zeroLayer q)
    (D : u≠v) (U' : u'≠zeroLayer q) (V' : v'≠zeroLayer q) (D' : u'≠v') :
    ∃ e : Equiv.Perm (LayerLabel q), (∀ x y,e (sumLayer x y)=sumLayer (e x) (e y)) ∧ e u=u' ∧ e v=v' := by
  obtain ⟨f,L,a,b⟩ := layer_action_base U V D
  obtain ⟨g,M,c,d⟩ := layer_action_base U' V' D'
  refine ⟨f.symm.trans g,?_,?_,?_⟩
  · intro x y
    change g (f.symm (sumLayer x y))=sumLayer (g (f.symm x)) (g (f.symm y))
    rw [linear_inverse f L,M]
  · change g (f.symm u)=u'
    rw [show f.symm u=g.symm u' from Fin.ext (a.trans c.symm),g.apply_symm_apply]
  · change g (f.symm v)=v'
    rw [show f.symm v=g.symm v' from Fin.ext (b.trans d.symm),g.apply_symm_apply]

/-- A shear may prescribe arbitrary base offsets on two independent
quotient directions and extends linearly to the whole quotient. -/
theorem quotient_shear {q : ℕ} {u v : LayerLabel q} (U : u≠zeroLayer q) (V : v≠zeroLayer q) (D : u≠v)
    (a b : Fin 16) : ∃ f : LayerLabel q→Fin 16,
      (∀ x y,f (sumLayer x y)=xor16 (f x) (f y)) ∧ f u=a ∧ f v=b := by
  obtain ⟨e,L,I,J⟩ := layer_action_base U V D
  let G := pairMarking a.val b.val
  let f (x : LayerLabel q) : Fin 16 := ⟨G.act ((e.symm x).val/2^(q-2)),pairMarking_bound (q:=4) a.isLt b.isLt _⟩
  have pos := Nat.two_pow_pos (q-2)
  refine ⟨f,?_,?_,?_⟩
  · intro x y
    apply Fin.ext
    change G.act ((e.symm (sumLayer x y)).val/2^(q-2))=
      G.act ((e.symm x).val/2^(q-2))^^^G.act ((e.symm y).val/2^(q-2))
    rw [linear_inverse e L]
    change G.act (((e.symm x).val^^^(e.symm y).val)/2^(q-2))=_
    rw [Nat.xor_div_two_pow,G.onXor]
  · apply Fin.ext
    change G.act ((e.symm u).val/2^(q-2))=a.val
    rw [I,Nat.mul_div_cancel _ pos]
    exact (XorMap.extend_even (XorMap.zero.extend a.val) b.val 1).trans (XorMap.extend_one _ _)
  · apply Fin.ext
    change G.act ((e.symm v).val/2^(q-2))=b.val
    rw [J,Nat.div_self pos]
    simp [G,pairMarking,XorMap.extend_one]

end P0302


