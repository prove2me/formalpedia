-- Prove2me | solution 1 for OpenProblems.QEDE018.witProb_tendsto_poisson
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:26:14.188694+00:00
-- url     : https://prove2.me/submissions/01c4d0ef-81b8-447b-996f-4af32a3d69eb

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

/-!
# Probability of a small periodic witness

Each witness is represented by a pair of permutations on the increasing enumeration
of its tile indices. Distinct structures on intersecting supports force two different
incoming slots to have the same colour. This extra equality gives an inverse-colour
bound for the total contribution of dependent pairs at fixed area cutoff.

Inserting the events one at a time compares their avoidance probability to the
product of their individual avoidance factors. The sum of the individual occurrence
probabilities tends to the prescribed witness mean, and their squared probabilities
sum to zero in the limit.
-/

/-! ## Structures on an ordered support -/

namespace OpenProblems.QEDE018.WitnessPoisson
noncomputable section

/-- The two successor maps in the canonical ordering of a support. -/
abbrev GoodPair (a : ℕ) :=
  {p : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) // Commute p.1 p.2 ∧ IsTransitivePair p.1 p.2}

/-- Finite enumeration of the admissible pairs. -/
instance (a : ℕ) : Fintype (GoodPair a) := Fintype.ofFinite _

/-- A labelled transitive structure, with the ordering of the support fixed. -/
abbrev Shape (n K : ℕ) :=
  (A : {A : Finset (Fin n) // 1 ≤ A.card ∧ A.card ≤ K}) × GoodPair A.val.card

/-- The tile indices on which a structure imposes equalities. -/
def support {n K : ℕ} (w : Shape n K) : Finset (Fin n) := w.1.val

end
end OpenProblems.QEDE018.WitnessPoisson

/-! ## Transitivity and conflicting successors -/

namespace OpenProblems.QEDE018.WitnessPoisson
noncomputable section

/-- Increasing identification of a shape's numbered and actual indices. -/
def enumeration {n K : ℕ} (w : Shape n K) : Fin (support w).card ≃ support w :=
  ((support w).orderIsoOfFin rfl).toEquiv

/-- Horizontal (false) or vertical (true) successor, acting on actual tile indices. -/
def successor {n K : ℕ} (w : Shape n K) (d : Bool) : Equiv.Perm (support w) :=
  (enumeration w).permCongrHom (if d then w.2.val.2 else w.2.val.1)

/-- The colour constraints imposed by a labelled structure. -/
def occurs {c n K : ℕ} (w : Shape n K) (T : Fin n → Fin 4 → Fin c) : Prop :=
  ∀ x : support w, T x 1 = T (successor w false x) 3 ∧ T x 0 = T (successor w true x) 2

/-- Conjugation transports a successor along an equivalence. -/
private theorem conjugate_apply {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (x : β) :
    (e.permCongrHom p) x = e (p (e.symm x)) := rfl

/-- A change of labels carries every two-generator orbit onto its image. -/
private theorem conjugate_orbit {α β : Type*} (e : α ≃ β) (r u : Equiv.Perm α)
    (ht : ∀ s t : α, ∃ x y : ℤ, (r ^ x * u ^ y) s = t) (s t : β) :
    ∃ x y : ℤ, (e.permCongrHom r ^ x * e.permCongrHom u ^ y) s = t := by
  obtain ⟨x, y, h⟩ := ht (e.symm s) (e.symm t)
  refine ⟨x, y, ?_⟩
  rw [← map_zpow, ← map_zpow, ← map_mul, conjugate_apply, h, e.apply_symm_apply]

/-- A structure holds for a tuple exactly when the tuple has the corresponding witness,
up to the increasing reordering of its support. -/
theorem hasSmallWitness_iff_occurs {c n K : ℕ} (T : Fin n → Fin 4 → Fin c) :
    HasSmallWitness T K ↔ ∃ w : Shape n K, occurs w T := by
  classical
  constructor
  · rintro ⟨a, ha, hK, φ, r, u, hcomm, htrans, hm⟩
    let A := Finset.univ.map φ
    have hA : A.card = a := by simp [A]
    let f : Fin a ≃ A := Equiv.ofBijective
      (fun x => (⟨φ x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩ : A))
      ⟨fun _ _ h => φ.injective (congrArg Subtype.val h), by
        rintro ⟨x,hx⟩
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
        exact ⟨y, Subtype.ext hy⟩⟩
    let g := (A.orderIsoOfFin rfl).toEquiv
    let e := f.trans g.symm
    let w : Shape n K := ⟨⟨A, hA ▸ ha, hA ▸ hK⟩,
      ⟨(e.permCongrHom r, e.permCongrHom u), hcomm.map _, conjugate_orbit e r u htrans⟩⟩
    refine ⟨w, fun x => ?_⟩
    change T x 1 = T (g (e.permCongrHom r (g.symm x))) 3 ∧
      T x 0 = T (g (e.permCongrHom u (g.symm x))) 2
    simp only [conjugate_apply, e, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    obtain ⟨i, hi⟩ := f.surjective x
    subst x
    rw [show g (g.symm (f i)) = f i from g.apply_symm_apply _, f.symm_apply_apply]
    exact hm i
  · rintro ⟨w, h⟩
    refine ⟨(support w).card, w.1.property.1, w.1.property.2,
      ((support w).orderEmbOfFin rfl).toEmbedding, w.2.val.1, w.2.val.2,
      w.2.property.1, w.2.property.2, fun t => ?_⟩
    have hw := h (enumeration w t)
    simp only [successor, Bool.false_eq_true, conjugate_apply,
      Equiv.symm_apply_apply] at hw
    exact hw

/-- Forward invariance of a finite set under a permutation persists under all integer powers. -/
private theorem closed_zpow {α : Type*} [Finite α] (p : Equiv.Perm α) (S : Set α)
    (h : Set.MapsTo p S S) (i : ℤ) : Set.MapsTo (p ^ i) S S := by
  classical
  have hp : 0 < (orderOf p : ℤ) := by exact_mod_cast orderOf_pos p
  have hz := Int.toNat_of_nonneg (Int.emod_nonneg i hp.ne')
  rw [← zpow_mod_orderOf p i, ← hz, zpow_natCast, Equiv.Perm.coe_pow]
  exact h.iterate _

/-- Agreement of the two actions on their nonempty intersection forces support inclusion. -/
private theorem subset_of_agreement {n K : ℕ} (v w : Shape n K)
    (hmeet : ¬ Disjoint (support v) (support w))
    (h : ∀ (x : support v) (y : support w), x.val = y.val → ∀ d,
      (successor v d x).val = (successor w d y).val) : support v ⊆ support w := by
  obtain ⟨z, hzv, hzw⟩ := Finset.not_disjoint_iff.mp hmeet
  let S : Set (support v) := {x | x.val ∈ support w}
  have hcl (d : Bool) : Set.MapsTo (successor v d) S S := by
    intro x hx
    change (successor v d x).val ∈ support w
    rw [h x ⟨x.val, hx⟩ rfl d]
    exact (successor w d ⟨x.val,hx⟩).property
  intro t ht
  obtain ⟨a,b,hab⟩ := conjugate_orbit (enumeration v) _ _ v.2.property.2
    ⟨z,hzv⟩ ⟨t,ht⟩
  change ((successor v false ^ a) * (successor v true ^ b)) _ = _ at hab
  have hs := (closed_zpow _ S (hcl false) a) ((closed_zpow _ S (hcl true) b)
    (show (⟨z,hzv⟩ : support v) ∈ S from hzw))
  exact (show (⟨t,ht⟩ : support v) ∈ S from hab ▸ hs)

/-- Distinct structures which meet must prescribe two different incoming targets for a
common outgoing slot. -/
theorem conflict_of_overlap {n K : ℕ} {v w : Shape n K} (hne : v ≠ w)
    (hmeet : ¬ Disjoint (support v) (support w)) :
    ∃ (x : support v) (y : support w), x.val = y.val ∧
      ∃ d : Bool, (successor v d x).val ≠ (successor w d y).val := by
  classical
  by_contra! h
  have hs := Finset.Subset.antisymm (subset_of_agreement v w hmeet h)
    (subset_of_agreement w v (fun hd => hmeet hd.symm)
      (fun x y hxy d => (h y x hxy.symm d).symm))
  obtain ⟨⟨A,hA⟩,p⟩ := v
  obtain ⟨⟨B,hB⟩,q⟩ := w
  change A = B at hs
  subst B
  apply hne
  suffices p = q by cases this; rfl
  apply Subtype.ext
  apply Prod.ext
  · apply (A.orderIsoOfFin rfl).toEquiv.permCongrHom.injective
    exact Equiv.Perm.ext fun x => Subtype.ext (h x x rfl false)
  · apply (A.orderIsoOfFin rfl).toEquiv.permCongrHom.injective
    exact Equiv.Perm.ext fun x => Subtype.ext (h x x rfl true)

/-- The constraints read only the tile indices of their support. -/
theorem occurs_congr {c n K : ℕ} {w : Shape n K} {T T' : Fin n → Fin 4 → Fin c}
    (h : ∀ i ∈ support w, T i = T' i) : occurs w T ↔ occurs w T' := by
  unfold occurs
  apply forall_congr'
  intro i
  rw [h i i.property, h _ (successor w false i).property, h _ (successor w true i).property]

/-- Choose one of the prescribed successors at each position of a two-structure union. -/
private def unionSuccessor {n K : ℕ} (v w : Shape n K) (d : Bool)
    (i : ↥(support v ∪ support w)) : Fin n :=
  if hv : i.val ∈ support v then (successor v d ⟨i.val,hv⟩).val
  else (successor w d ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hv⟩).val

/-- Both witnesses together enforce each chosen outgoing constraint on their union. -/
private theorem occurs_union_constraints {c n K : ℕ} {v w : Shape n K}
    {T : Fin n → Fin 4 → Fin c} (hv : occurs v T) (hw : occurs w T)
    (i : ↥(support v ∪ support w)) :
    T i 1 = T (unionSuccessor v w false i) 3 ∧ T i 0 = T (unionSuccessor v w true i) 2 := by
  by_cases h : i.val ∈ support v
  · simpa only [unionSuccessor, dif_pos h] using hv ⟨i.val,h⟩
  · simpa only [unionSuccessor, dif_neg h] using
      hw ⟨i.val, (Finset.mem_union.mp i.property).resolve_left h⟩

/-- A common outgoing slot forces equality between two distinct incoming slots. -/
private theorem forced_incoming_equality {n K : ℕ} {v w : Shape n K} (hne : v ≠ w)
    (hmeet : ¬ Disjoint (support v) (support w)) :
    ∃ (i j : Fin n) (e : Fin 4), i ≠ j ∧ (e = 2 ∨ e = 3) ∧
      ∀ {c : ℕ} {T : Fin n → Fin 4 → Fin c}, occurs v T → occurs w T → T i e = T j e := by
  obtain ⟨x,y,hxy,d,hd⟩ := conflict_of_overlap hne hmeet
  cases d
  · refine ⟨_,_,3,hd,Or.inr rfl,?_⟩
    intro c T hv hw
    exact ((hv x).1.symm.trans (congrArg (fun i => T i 1) hxy)).trans (hw y).1
  · refine ⟨_,_,2,hd,Or.inl rfl,?_⟩
    intro c T hv hw
    exact ((hv x).2.symm.trans (congrArg (fun i => T i 0) hxy)).trans (hw y).2

end
end OpenProblems.QEDE018.WitnessPoisson

/-! ## Counting constrained colour assignments -/

namespace OpenProblems.QEDE018.WitnessPoisson
noncomputable section
open Finset
open scoped BigOperators

/-- Uniform mass of an event on a finite sample space. -/
def mass {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Fintype.card Ω

/-- The normalized count equals the expectation of the indicator. -/
theorem mass_eq_sum {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    mass P = (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card Ω := by
  classical
  simp [mass, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]

/-- The probability of any event is nonnegative. -/
theorem mass_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ mass P := by
  unfold mass
  positivity

/-- Event inclusion preserves the order of probabilities. -/
theorem mass_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    mass P ≤ mass Q := by
  classical
  rw [mass_eq_sum, mass_eq_sum]
  gcongr with x
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq]

/-- The impossible event has probability zero. -/
theorem mass_false {Ω : Type*} [Fintype Ω] : mass (fun _ : Ω => False) = 0 := by
  classical
  rw [mass_eq_sum]
  simp

/-- The sure event has probability one on a nonempty sample space. -/
theorem mass_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : mass (fun _ : Ω => True) = 1 := by
  classical
  rw [mass_eq_sum]
  simp [Fintype.card_ne_zero]

/-- No event has probability greater than one. -/
theorem mass_le_one {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : mass P ≤ 1 := by
  classical
  calc
    _ ≤ mass (fun _ : Ω => True) := mass_mono (fun _ _ => trivial)
    _ ≤ 1 := by simp [mass_eq_sum, div_self_le_one]

/-- Partition an event according to whether another predicate holds. -/
theorem mass_partition {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    mass P = mass (fun x => P x ∧ Q x) + mass (fun x => P x ∧ ¬ Q x) := by
  classical
  simp only [mass_eq_sum, ← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

/-- Transport mass along a bijection of sample spaces. -/
theorem mass_equiv {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] (e : Ω ≃ Ξ)
    (P : Ω → Prop) (Q : Ξ → Prop) (h : ∀ x, P x ↔ Q (e x)) : mass P = mass Q := by
  unfold mass
  rw [Nat.card_congr (e.subtypeEquiv h), Fintype.card_congr e]

/-- Uniform product spaces give independent coordinate predicates. -/
theorem mass_prod {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] (P : Ω → Prop) (Q : Ξ → Prop) :
    mass (fun x : Ω × Ξ => P x.1 ∧ Q x.2) = mass P * mass Q := by
  unfold mass
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := P) (q := Q)), Nat.card_prod,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Events depending on complementary sets of tile indices are independent. -/
theorem mass_independent_of_disjoint {c n : ℕ} (hc : 0 < c) (U : Finset (Fin n))
    (P Q : (Fin n → Fin 4 → Fin c) → Prop)
    (hP : ∀ T S, (∀ i ∈ U, T i = S i) → (P T ↔ P S))
    (hQ : ∀ T S, (∀ i ∉ U, T i = S i) → (Q T ↔ Q S)) :
    mass (fun T => P T ∧ Q T) = mass P * mass Q := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ U) (fun _ => Fin 4 → Fin c)
  let a := fun (_ : U) (_ : Fin 4) => (⟨0, hc⟩ : Fin c)
  let b := fun (_ : {i : Fin n // i ∉ U}) (_ : Fin 4) => (⟨0, hc⟩ : Fin c)
  let p := fun x : U → Fin 4 → Fin c => P (e.symm (x, b))
  let q := fun y : {i : Fin n // i ∉ U} → Fin 4 → Fin c => Q (e.symm (a, y))
  have hp (T : Fin n → Fin 4 → Fin c) : P T ↔ p (e T).1 := by
    apply hP
    intro i hi
    simp [e, hi]
  have hq (T : Fin n → Fin 4 → Fin c) : Q T ↔ q (e T).2 := by
    apply hQ
    intro i hi
    simp [e, hi]
  have : Nonempty (U → Fin 4 → Fin c) := ⟨a⟩
  have : Nonempty ({i : Fin n // i ∉ U} → Fin 4 → Fin c) := ⟨b⟩
  rw [mass_equiv e _ (fun x => p x.1 ∧ q x.2) (fun T => and_congr (hp T) (hq T)),
    mass_prod, mass_equiv e P (fun x => p x.1 ∧ True) (fun T => (hp T).trans (by simp)),
    mass_prod p (fun _ : {i : Fin n // i ∉ U} → Fin 4 → Fin c => True), mass_true, mul_one,
    mass_equiv e Q (fun x => True ∧ q x.2) (fun T => (hq T).trans (by simp)),
    mass_prod (fun _ : U → Fin 4 → Fin c => True) q, mass_true, one_mul]

/-- A slot is a tile index and a direction. -/
abbrev Slot (n : ℕ) := Fin n × Fin 4

/-- The erased slots copy their colours from specified, unerased slots. -/
def Forced {c n : ℕ} (D : Finset (Slot n)) (f : D → {s : Slot n // s ∉ D})
    (T : Fin n → Fin 4 → Fin c) : Prop :=
  ∀ s : D, T s.val.1 s.val.2 = T (f s).val.1 (f s).val.2

/-- A colouring satisfying copy constraints is determined by the unerased slots. -/
def forcedEquiv {c n : ℕ} (D : Finset (Slot n)) (f : D → {s : Slot n // s ∉ D}) :
    {T : Fin n → Fin 4 → Fin c // Forced D f T} ≃ ({s : Slot n // s ∉ D} → Fin c) where
  toFun T s := T.val s.val.1 s.val.2
  invFun a := ⟨fun i e => if h : (i, e) ∈ D then a (f ⟨(i, e), h⟩) else a ⟨(i, e), h⟩, by
    intro s
    simp only [dif_pos s.property, dif_neg (f s).property]⟩
  left_inv T := by
    apply Subtype.ext
    funext i e
    by_cases hi : (i, e) ∈ D
    · simpa only [dif_pos hi] using (T.property ⟨(i, e), hi⟩).symm
    · simp only [dif_neg hi]
  right_inv a := by
    funext s
    simp only [dif_neg s.property]

/-- Each erased slot costs one factor of the inverse number of colours. -/
theorem forcedMass_eq {c n : ℕ} (hc : 0 < c) (D : Finset (Slot n))
    (f : D → {s : Slot n // s ∉ D}) : mass (@Forced c n D f) = ((c : ℝ)⁻¹) ^ D.card := by
  classical
  have hD : D.card ≤ 4 * n := by
    simpa [Fintype.card_prod, Nat.mul_comm] using D.card_le_univ
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
  unfold mass
  rw [Nat.card_congr (forcedEquiv D f), Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_fin, ← pow_mul, Nat.cast_pow, inv_pow]
  rw [Nat.mul_comm n 4, pow_sub₀ _ hc' hD]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hc')

/-- An additional equality of unerased slots allows one more slot to be erased. -/
theorem forcedMass_extra_le {c n : ℕ} (hc : 0 < c) (D : Finset (Slot n))
    (f : D → {s : Slot n // s ∉ D}) (s t : Slot n) (hs : s ∉ D) (ht : t ∉ D) (hst : s ≠ t) :
    mass (fun T : Fin n → Fin 4 → Fin c => Forced D f T ∧ T s.1 s.2 = T t.1 t.2) ≤
      ((c : ℝ)⁻¹) ^ (D.card + 1) := by
  classical
  let D' := insert s D
  have ht' : t ∉ D' := by simp [D', hst.symm, ht]
  let redirect (p : {x : Slot n // x ∉ D}) : {x : Slot n // x ∉ D'} :=
    if h : p.val = s then ⟨t, ht'⟩ else ⟨p.val, by simp [D', h, p.property]⟩
  let g (p : D') : {x : Slot n // x ∉ D'} :=
    if h : p.val ∈ D then redirect (f ⟨p.val, h⟩) else ⟨t, ht'⟩
  have hg : ∀ T : Fin n → Fin 4 → Fin c,
      (Forced D f T ∧ T s.1 s.2 = T t.1 t.2) → Forced D' g T := by
    intro T h p
    by_cases hp : p.val ∈ D
    · have hp' := h.1 ⟨p.val, hp⟩
      change T p.val.1 p.val.2 = T (g p).val.1 (g p).val.2
      simp only [g, dif_pos hp, redirect]
      by_cases htarget : (f ⟨p.val, hp⟩).val = s
      · rw [dif_pos htarget]
        change T p.val.1 p.val.2 = T t.1 t.2
        rw [hp', htarget]
        exact h.2
      · rw [dif_neg htarget]
        exact hp'
    · have hp' : p.val = s := (mem_insert.mp p.property).resolve_right hp
      change T p.val.1 p.val.2 = T (g p).val.1 (g p).val.2
      have hsd : s ∉ D := hs
      simpa [g, hp', hsd] using h.2
  calc
    _ ≤ mass (@Forced c n D' g) := mass_mono hg
    _ = _ := by rw [forcedMass_eq hc, show D'.card = D.card + 1 from card_insert_of_notMem hs]

/-- Outgoing slots at selected tile indices. -/
def outgoingSlots {n : ℕ} (U : Finset (Fin n)) : Finset (Slot n) :=
  U ×ˢ ({0, 1} : Finset (Fin 4))

/-- The two outgoing directions contribute two slots per selected tile. -/
theorem outgoingSlots_card {n : ℕ} (U : Finset (Fin n)) : (outgoingSlots U).card = 2 * U.card := by
  simp [outgoingSlots, card_product, Nat.mul_comm]

/-- Chosen east and north successors impose one constraint per outgoing slot. -/
def Chosen {c n : ℕ} (U : Finset (Fin n)) (r u : U → Fin n) (T : Fin n → Fin 4 → Fin c) : Prop :=
  ∀ i : U, T i 1 = T (r i) 3 ∧ T i 0 = T (u i) 2

/-- The chosen target for each outgoing slot is an incoming slot. -/
def chosenTarget {n : ℕ} (U : Finset (Fin n)) (r u : U → Fin n)
    (p : outgoingSlots U) : {s : Slot n // s ∉ outgoingSlots U} := by
  have hi : p.val.1 ∈ U := (mem_product.mp p.property).1
  exact if p.val.2 = 1 then ⟨(r ⟨p.val.1, hi⟩, 3), by simp [outgoingSlots]⟩
    else ⟨(u ⟨p.val.1, hi⟩, 2), by simp [outgoingSlots]⟩

/-- The chosen successor constraints agree with the slot-copy equations. -/
theorem chosen_iff_forced {c n : ℕ} (U : Finset (Fin n)) (r u : U → Fin n)
    (T : Fin n → Fin 4 → Fin c) : Chosen U r u T ↔ Forced (outgoingSlots U) (chosenTarget U r u) T := by
  constructor
  · intro h p
    have hm := mem_product.mp p.property
    have he : p.val.2 = 0 ∨ p.val.2 = 1 := by simpa using hm.2
    rcases he with he | he
    · simpa [chosenTarget, he] using (h ⟨p.val.1, hm.1⟩).2
    · simpa [chosenTarget, he] using (h ⟨p.val.1, hm.1⟩).1
  · intro h i
    have hE : ((i.val, 1) : Slot n) ∈ outgoingSlots U := by simp [outgoingSlots, i.property]
    have hN : ((i.val, 0) : Slot n) ∈ outgoingSlots U := by simp [outgoingSlots, i.property]
    constructor
    · simpa [chosenTarget] using h ⟨(i.val, 1), hE⟩
    · simpa [chosenTarget] using h ⟨(i.val, 0), hN⟩

/-- One chosen successor in both directions for each selected tile has the exact expected mass. -/
theorem chosenMass_eq {c n : ℕ} (hc : 0 < c) (U : Finset (Fin n)) (r u : U → Fin n) :
    mass (@Chosen c n U r u) = ((c : ℝ)⁻¹) ^ (2 * U.card) := by
  rw [show @Chosen c n U r u = Forced (outgoingSlots U) (chosenTarget U r u) from
    funext fun T => propext (chosen_iff_forced U r u T), forcedMass_eq hc, outgoingSlots_card]

/-- A further equality between distinct incoming colours costs an additional inverse-colour factor. -/
theorem chosenMass_extra_le {c n : ℕ} (hc : 0 < c) (U : Finset (Fin n)) (r u : U → Fin n)
    (i j : Fin n) (e : Fin 4) (hij : i ≠ j) (he : e = 2 ∨ e = 3) :
    mass (fun T : Fin n → Fin 4 → Fin c => Chosen U r u T ∧ T i e = T j e) ≤
      ((c : ℝ)⁻¹) ^ (2 * U.card + 1) := by
  have hi : ((i, e) : Slot n) ∉ outgoingSlots U := by rcases he with rfl | rfl <;> simp [outgoingSlots]
  have hj : ((j, e) : Slot n) ∉ outgoingSlots U := by rcases he with rfl | rfl <;> simp [outgoingSlots]
  have hh : ((i, e) : Slot n) ≠ (j, e) := fun h => hij (congrArg Prod.fst h)
  simp only [show @Chosen c n U r u = Forced (outgoingSlots U) (chosenTarget U r u) from
    funext fun T => propext (chosen_iff_forced U r u T)]
  rw [← outgoingSlots_card]
  exact forcedMass_extra_le hc _ _ (i, e) (j, e) hi hj hh

end
end OpenProblems.QEDE018.WitnessPoisson

/-! ## Avoidance probabilities of finite event families -/

namespace OpenProblems.QEDE018.WitnessPoisson

open scoped BigOperators

/-- The mass removed from an event by excluding finitely many events is bounded by
the sum of the individual removed masses. -/
theorem avoidMassLoss_le_sum {Ω ι : Type*} (mass : (Ω → Prop) → ℝ)
    (E : ι → Ω → Prop)
    (hm : ∀ A B : Ω → Prop, (∀ ω, A ω → B ω) → mass A ≤ mass B)
    (hadd : ∀ A B : Ω → Prop,
      mass (fun ω => A ω ∧ ¬ B ω) + mass (fun ω => A ω ∧ B ω) = mass A)
    (A : Ω → Prop) (s : Finset ι) :
    mass A - mass (fun ω => A ω ∧ ∀ j ∈ s, ¬ E j ω) ≤
      ∑ j ∈ s, mass (fun ω => A ω ∧ E j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let B : Ω → Prop := fun ω => A ω ∧ ∀ j ∈ s, ¬ E j ω
    have heq : (fun ω => A ω ∧ ∀ j ∈ insert i s, ¬ E j ω) =
        (fun ω => B ω ∧ ¬ E i ω) := by
      funext ω
      apply propext
      simp only [B, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [heq, Finset.sum_insert hi]
    have h₁ := hadd B (E i)
    have h₂ := hm (fun ω => B ω ∧ E i ω) (fun ω => A ω ∧ E i ω)
      (fun ω h => ⟨h.1.1, h.2⟩)
    change mass A - mass B ≤ _ at ih
    linarith

/-- Adding one event changes the avoidance mass by its marginal probability
times the previous avoidance mass, up to the interactions with its neighbours. -/
theorem avoidMassInsertion_bound {Ω ι : Type*} [DecidableEq ι]
    (mass : (Ω → Prop) → ℝ) (E : ι → Ω → Prop) (D : ι → ι → Prop)
    [DecidableRel D]
    (hzero : mass (fun _ => False) = 0)
    (hm : ∀ A B : Ω → Prop, (∀ ω, A ω → B ω) → mass A ≤ mass B)
    (hadd : ∀ A B : Ω → Prop,
      mass (fun ω => A ω ∧ ¬ B ω) + mass (fun ω => A ω ∧ B ω) = mass A)
    (hind : ∀ (i : ι) (s : Finset ι), i ∉ s → (∀ j ∈ s, ¬ D i j) →
      mass (fun ω => E i ω ∧ ∀ j ∈ s, ¬ E j ω) =
        mass (E i) * mass (fun ω => ∀ j ∈ s, ¬ E j ω))
    (i : ι) (s : Finset ι) (hi : i ∉ s) :
    |mass (fun ω => ∀ j ∈ insert i s, ¬ E j ω) -
        (1 - mass (E i)) * mass (fun ω => ∀ j ∈ s, ¬ E j ω)| ≤
      ∑ j ∈ s.filter (D i), (mass (fun ω => E i ω ∧ E j ω) + mass (E i) * mass (E j)) := by
  let t := s.filter (D i)
  let u := s.filter (fun j => ¬ D i j)
  let A : Ω → Prop := fun ω => ∀ j ∈ s, ¬ E j ω
  let B : Ω → Prop := fun ω => ∀ j ∈ u, ¬ E j ω
  have hAB : ∀ ω, A ω → B ω := fun ω h j hj => h j (Finset.mem_filter.mp hj).1
  have hsplit (ω : Ω) : A ω ↔ B ω ∧ ∀ j ∈ t, ¬ E j ω := by
    constructor
    · intro h
      exact ⟨hAB ω h, fun j hj => h j (Finset.mem_filter.mp hj).1⟩
    · intro h j hj
      by_cases hd : D i j
      · exact h.2 j (Finset.mem_filter.mpr ⟨hj, hd⟩)
      · exact h.1 j (Finset.mem_filter.mpr ⟨hj, hd⟩)
  have hu : i ∉ u := fun h => hi (Finset.mem_filter.mp h).1
  have hnon : ∀ j ∈ u, ¬ D i j := fun j hj => (Finset.mem_filter.mp hj).2
  have hI : mass (fun ω => E i ω ∧ B ω) = mass (E i) * mass B :=
    hind i u hu hnon
  have hp : 0 ≤ mass (E i) := by
    rw [← hzero]
    exact hm _ _ (fun _ h => h.elim)
  have h₁ : mass B - mass A ≤ ∑ j ∈ t, mass (E j) := by
    have h := avoidMassLoss_le_sum mass E hm hadd B t
    rw [show (fun ω => B ω ∧ ∀ j ∈ t, ¬ E j ω) = A from
      funext (fun ω => propext (hsplit ω).symm)] at h
    exact h.trans (Finset.sum_le_sum (fun j _ => hm _ _ (fun _ h => h.2)))
  have h₂ : mass (fun ω => E i ω ∧ B ω) - mass (fun ω => E i ω ∧ A ω) ≤
      ∑ j ∈ t, mass (fun ω => E i ω ∧ E j ω) := by
    have h := avoidMassLoss_le_sum mass E hm hadd (fun ω => E i ω ∧ B ω) t
    have heq : (fun ω => (E i ω ∧ B ω) ∧ ∀ j ∈ t, ¬ E j ω) =
        (fun ω => E i ω ∧ A ω) := by
      funext ω
      apply propext
      rw [hsplit]
      tauto
    rw [heq] at h
    exact h.trans (Finset.sum_le_sum (fun j _ => hm _ _ (fun _ h => ⟨h.1.1, h.2⟩)))
  have h₃ : mass A ≤ mass B := hm _ _ hAB
  have h₄ : mass (fun ω => E i ω ∧ A ω) ≤ mass (fun ω => E i ω ∧ B ω) :=
    hm _ _ (fun ω h => ⟨h.1, hAB ω h.2⟩)
  have hins : (fun ω => ∀ j ∈ insert i s, ¬ E j ω) =
      (fun ω => A ω ∧ ¬ E i ω) := by
    funext ω
    apply propext
    simp only [A, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have hcomm : (fun ω => A ω ∧ E i ω) = (fun ω => E i ω ∧ A ω) :=
    funext (fun ω => propext and_comm)
  have hadd' := hadd A (E i)
  rw [← hins, hcomm] at hadd'
  have h₅ := mul_le_mul_of_nonneg_left h₁ hp
  have h₆ := mul_le_mul_of_nonneg_left h₃ hp
  have hn₁ : 0 ≤ ∑ j ∈ t, mass (fun ω => E i ω ∧ E j ω) := by
    apply Finset.sum_nonneg
    intro j _
    rw [← hzero]
    exact hm _ _ (fun _ h => h.elim)
  have hn₂ : 0 ≤ ∑ j ∈ t, mass (E i) * mass (E j) := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg hp
    rw [← hzero]
    exact hm _ _ (fun _ h => h.elim)
  change |mass (fun ω => ∀ j ∈ insert i s, ¬ E j ω) - (1 - mass (E i)) * mass A| ≤
    ∑ j ∈ t, (mass (fun ω => E i ω ∧ E j ω) + mass (E i) * mass (E j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hI] at h₂ h₄
  rw [← Finset.mul_sum] at hn₂
  apply abs_le.mpr
  constructor <;> nlinarith

/-- If each event is independent of avoidance of every set of its non-neighbours,
the error in the product approximation to the avoidance probability is bounded by
the ordered sum of pair interactions over distinct neighbours. -/
theorem avoidProbApprox {Ω ι : Type*} [DecidableEq ι]
    (mass : (Ω → Prop) → ℝ) (E : ι → Ω → Prop) (D : ι → ι → Prop)
    [DecidableRel D]
    (hzero : mass (fun _ => False) = 0)
    (hone : mass (fun _ => True) = 1)
    (hm : ∀ A B : Ω → Prop, (∀ ω, A ω → B ω) → mass A ≤ mass B)
    (hadd : ∀ A B : Ω → Prop,
      mass (fun ω => A ω ∧ ¬ B ω) + mass (fun ω => A ω ∧ B ω) = mass A)
    (hind : ∀ (i : ι) (s : Finset ι), i ∉ s → (∀ j ∈ s, ¬ D i j) →
      mass (fun ω => E i ω ∧ ∀ j ∈ s, ¬ E j ω) =
        mass (E i) * mass (fun ω => ∀ j ∈ s, ¬ E j ω))
    (s : Finset ι) :
    |mass (fun ω => ∀ j ∈ s, ¬ E j ω) - ∏ i ∈ s, (1 - mass (E i))| ≤
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => j ≠ i ∧ D i j),
        (mass (fun ω => E i ω ∧ E j ω) + mass (E i) * mass (E j)) := by
  have hp (i : ι) : 0 ≤ mass (E i) := by
    rw [← hzero]
    exact hm _ _ (fun _ h => h.elim)
  have hp' (i : ι) : mass (E i) ≤ 1 := by
    rw [← hone]
    exact hm _ _ (fun _ _ => trivial)
  let pairErr := fun (i j : ι) => mass (fun ω => E i ω ∧ E j ω) + mass (E i) * mass (E j)
  have hpair (i j : ι) : 0 ≤ pairErr i j := by
    apply add_nonneg _ (mul_nonneg (hp i) (hp j))
    rw [← hzero]
    exact hm _ _ (fun _ h => h.elim)
  change |mass (fun ω => ∀ j ∈ s, ¬ E j ω) - ∏ i ∈ s, (1 - mass (E i))| ≤
    ∑ i ∈ s, ∑ j ∈ s.filter (fun j => j ≠ i ∧ D i j), pairErr i j
  induction s using Finset.induction_on with
  | empty => simp [hone]
  | @insert i s hi ih =>
    let A : ℝ := mass (fun ω => ∀ j ∈ s, ¬ E j ω)
    let A' : ℝ := mass (fun ω => ∀ j ∈ insert i s, ¬ E j ω)
    let Q : ℝ := ∏ j ∈ s, (1 - mass (E j))
    let p : ℝ := mass (E i)
    have hloc := avoidMassInsertion_bound mass E D hzero hm hadd hind i s hi
    change |A' - (1 - p) * A| ≤ ∑ j ∈ s.filter (D i), pairErr i j at hloc
    change |A - Q| ≤ _ at ih
    have hp0 : 0 ≤ 1 - p := sub_nonneg.mpr (hp' i)
    have hp1 : 1 - p ≤ 1 := by dsimp [p]; linarith [hp i]
    have hfilter : (insert i s).filter (fun j => j ≠ i ∧ D i j) = s.filter (D i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hj, hd⟩
        · exact (hj h).elim
        · exact ⟨h, hd⟩
      · rintro ⟨hj, hd⟩
        exact ⟨Or.inr hj, fun h => hi (h ▸ hj), hd⟩
    have htail :
        ∑ k ∈ s, ∑ j ∈ s.filter (fun j => j ≠ k ∧ D k j), pairErr k j ≤
        ∑ k ∈ s, ∑ j ∈ (insert i s).filter (fun j => j ≠ k ∧ D k j), pairErr k j := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have h := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h.1, h.2⟩
      · intro j _ _
        exact hpair k j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hfilter]
    change |A' - (1 - p) * Q| ≤ _
    calc
      _ = |(A' - (1 - p) * A) + (1 - p) * (A - Q)| := by congr 1; ring
      _ ≤ |A' - (1 - p) * A| + |(1 - p) * (A - Q)| := abs_add_le _ _
      _ ≤ (∑ j ∈ s.filter (D i), pairErr i j) + |A - Q| := by
        rw [abs_mul, abs_of_nonneg hp0]
        exact add_le_add hloc (mul_le_of_le_one_left (abs_nonneg _) hp1)
      _ ≤ _ := add_le_add (le_refl _) (ih.trans htail)

/-- The product of complementary probabilities differs from the exponential
of their negative sum by at most the sum of their squares. -/
theorem avoidProduct_exp_bound {ι : Type*} (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι) :
    |(∏ i ∈ s, (1 - p i)) - Real.exp (-∑ i ∈ s, p i)| ≤ ∑ i ∈ s, (p i)^2 := by
  classical
  have hsingle (i : ι) : |(1 - p i) - Real.exp (-p i)| ≤ (p i)^2 := by
    have h : ‖-(p i)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (hp i).1]
      exact (hp i).2
    have h' := Real.norm_exp_sub_one_sub_id_le h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hp i).1] at h'
    rw [abs_sub_comm, show Real.exp (-p i) - (1 - p i) =
      Real.exp (-p i) - 1 - (-p i) by ring]
    exact h'
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, neg_add,
      Real.exp_add]
    let Q := ∏ j ∈ s, (1 - p j)
    let R := Real.exp (-∑ j ∈ s, p j)
    have hR0 : 0 ≤ R := Real.exp_nonneg _
    have hR1 : R ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Finset.sum_nonneg (fun j _ => (hp j).1)))
    have hq0 : 0 ≤ 1 - p i := sub_nonneg.mpr (hp i).2
    have hq1 : 1 - p i ≤ 1 := by linarith [(hp i).1]
    have hterm : |(1 - p i) * (Q - R)| ≤ |Q - R| := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_of_le_one_left (abs_nonneg _) hq1
    have hterm' : |((1 - p i) - Real.exp (-p i)) * R| ≤
        |(1 - p i) - Real.exp (-p i)| := by
      rw [abs_mul, abs_of_nonneg hR0, mul_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) hR1
    change |Q - R| ≤ _ at ih
    change |(1 - p i) * Q - Real.exp (-p i) * R| ≤ _
    calc
      _ = |((1 - p i) - Real.exp (-p i)) * R + (1 - p i) * (Q - R)| := by
        congr 1
        ring
      _ ≤ |((1 - p i) - Real.exp (-p i)) * R| + |(1 - p i) * (Q - R)| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add (hterm'.trans (hsingle i)) (hterm.trans ih)

end OpenProblems.QEDE018.WitnessPoisson

/-! ## Counting supports and passing to quadratic density -/

namespace OpenProblems.QEDE018.WitnessPoisson
noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

/-- Number of canonical supports at a fixed admissible area. -/
theorem shape_support_size_card (n K a : ℕ) (ha : a ∈ Icc 1 K) :
    (univ.filter (fun A : {A : Finset (Fin n) // 1 ≤ A.card ∧ A.card ≤ K} =>
      A.val.card = a)).card = n.choose a := by
  classical
  have ht := Finset.mem_Icc.mp ha
  calc
    _ = (powersetCard a (univ : Finset (Fin n))).card := by
      apply Finset.card_bij (fun A _ => A.val)
      · intro A hA
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hA).2⟩
      · intro A _ B _ h
        exact Subtype.ext h
      · intro A hA
        have h := (mem_powersetCard.mp hA).2
        let B : {A : Finset (Fin n) // 1 ≤ A.card ∧ A.card ≤ K} :=
          ⟨A, by rw [h]; exact ht⟩
        exact ⟨B, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    _ = _ := by simp [card_powersetCard]

/-- Summation of shape weights depending only on the size of their support. -/
theorem shape_sum_by_size (n K : ℕ) (f : ℕ → ℝ) :
    (∑ w : Shape n K, f (support w).card) =
      ∑ a ∈ Icc 1 K, (n.choose a : ℝ) * transitivePairCount a * f a := by
  classical
  let g (a : ℕ) := (transitivePairCount a : ℝ) * f a
  have hsum : (∑ w : Shape n K, f (support w).card) =
      ∑ A : {A : Finset (Fin n) // 1 ≤ A.card ∧ A.card ≤ K}, g A.val.card := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro A _
    simp only [support, sum_const, card_univ, nsmul_eq_mul, g]
    rw [← Nat.card_eq_fintype_card]
    rfl
  have ht (A : {A : Finset (Fin n) // 1 ≤ A.card ∧ A.card ≤ K}) (_ : A ∈ univ) :
      A.val.card ∈ Icc 1 K := mem_Icc.mpr A.property
  rw [hsum, ← sum_fiberwise_of_maps_to' ht g]
  apply sum_congr rfl
  intro a ha
  rw [sum_const, nsmul_eq_mul, shape_support_size_card n K a ha]
  unfold g
  ring

/-- At most the square of the factorial many ordered permutation pairs. -/
theorem goodPair_card_le (a : ℕ) :
    Fintype.card (GoodPair a) ≤ a.factorial ^ 2 := by
  classical
  calc
    _ ≤ Fintype.card (Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [pow_two, Fintype.card_perm]

/-- The number of shapes contained in one set of indices is bounded independently
of the ambient number of indices. -/
theorem shape_card_subset_le (n K : ℕ) (U : Finset (Fin n)) :
    (univ.filter (fun w : Shape n K => support w ⊆ U)).card
      ≤ 2 ^ U.card * U.card.factorial ^ 2 := by
  classical
  let S := univ.filter (fun w : Shape n K => support w ⊆ U)
  let f (w : S) : (A : U.powerset) × GoodPair A.val.card :=
    ⟨⟨support w.val, mem_powerset.mpr (mem_filter.mp w.property).2⟩, w.val.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨A,hA⟩,p⟩,hx⟩ ⟨⟨⟨B,hB⟩,q⟩,hy⟩ he
    have hAB : A = B := congrArg (fun x : (A : U.powerset) × GoodPair A.val.card => x.1.val) he
    subst B
    have hpq : p = q := eq_of_heq (Sigma.ext_iff.mp he).2
    subst q
    rfl
  calc
    S.card = Fintype.card S := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((A : U.powerset) × GoodPair A.val.card) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ A : U.powerset, Fintype.card (GoodPair A.val.card) := Fintype.card_sigma
    _ ≤ ∑ _A : U.powerset, U.card.factorial ^ 2 := by
      apply sum_le_sum
      intro A _
      exact (goodPair_card_le _).trans (Nat.pow_le_pow_left
        (Nat.factorial_le (card_le_card (mem_powerset.mp A.property))) _)
    _ = _ := by simp [card_powerset]

/-- The union of the supports of two canonical structures. -/
def shapeUnion {n K : ℕ} (p : Shape n K × Shape n K) : Finset (Fin n) :=
  support p.1 ∪ support p.2

/-- A pair of shapes contains at most twice the cutoff many indices. -/
theorem shapeUnion_card_le {n K : ℕ} (p : Shape n K × Shape n K) :
    (shapeUnion p).card ≤ 2 * K := by
  have h := card_union_le (support p.1) (support p.2)
  have h₁ := p.1.1.property.2
  have h₂ := p.2.1.property.2
  unfold shapeUnion support at *
  omega

/-- Number of pairs supported on a given union. -/
theorem shape_pair_union_card_le {n K : ℕ} (U : Finset (Fin n)) :
    (univ.filter (fun p : Shape n K × Shape n K => shapeUnion p = U)).card
      ≤ (2 ^ U.card * U.card.factorial ^ 2)^2 := by
  classical
  let S := univ.filter (fun w : Shape n K => support w ⊆ U)
  calc
    _ ≤ (S ×ˢ S).card := by
      apply card_le_card
      intro p hp
      have hu := (mem_filter.mp hp).2
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨mem_univ _, hu ▸ subset_union_left⟩,
        mem_filter.mpr ⟨mem_univ _, hu ▸ subset_union_right⟩⟩
    _ = S.card ^ 2 := by rw [card_product, pow_two]
    _ ≤ _ := Nat.pow_le_pow_left (shape_card_subset_le n K U) _

/-- A bound on the multiplicity of pairs of structures with a given union size. -/
theorem shape_pair_size_card_le (n K v : ℕ) :
    (univ.filter (fun p : Shape n K × Shape n K => (shapeUnion p).card = v)).card
      ≤ n ^ v * (2 ^ v * v.factorial ^ 2)^2 := by
  classical
  let S := univ.filter (fun p : Shape n K × Shape n K => (shapeUnion p).card = v)
  let D := powersetCard v (univ : Finset (Fin n))
  have hmap : (S : Set (Shape n K × Shape n K)).MapsTo shapeUnion D := by
    intro p hp
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hp).2⟩
  calc
    S.card = ∑ U ∈ D, (S.filter (fun p => shapeUnion p = U)).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _U ∈ D, (2 ^ v * v.factorial ^ 2)^2 := by
      apply sum_le_sum
      intro U hU
      have hcard := (mem_powersetCard.mp hU).2
      have hh := shape_pair_union_card_le (K := K) U
      rw [hcard] at hh
      exact (card_le_card (fun _ hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)).trans hh
    _ = n.choose v * (2 ^ v * v.factorial ^ 2)^2 := by
      simp [D, card_powersetCard]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

/-- Pair contributions with an additional equality are bounded by a constant
depending only on the cutoff and density, times the reciprocal colour count. -/
theorem shapeWeight_pair_sum_le {n K c : ℕ} {l : ℝ}
    (hc : 1 ≤ c) (hn : (n : ℝ) ≤ l * (c : ℝ)^2) :
    (∑ w : Shape n K, ∑ z : Shape n K,
        (c : ℝ)⁻¹ ^ (2 * (support w ∪ support z).card + 1)) ≤
      (∑ v ∈ range (2*K+1), l^v * (((2 ^ v * v.factorial ^ 2)^2 : ℕ) : ℝ)) / c := by
  classical
  have ht (p : Shape n K × Shape n K) (_ : p ∈ univ) :
      (shapeUnion p).card ∈ range (2*K+1) := by
    exact mem_range.mpr (Nat.lt_succ_of_le (shapeUnion_card_le p))
  change (∑ w : Shape n K, ∑ z : Shape n K,
    (c : ℝ)⁻¹ ^ (2 * (shapeUnion (w,z)).card + 1)) ≤ _
  rw [← Fintype.sum_prod_type (fun p : Shape n K × Shape n K =>
    (c : ℝ)⁻¹ ^ (2 * (shapeUnion p).card + 1))]
  change (∑ p : Shape n K × Shape n K,
    (c : ℝ)⁻¹ ^ (2 * (shapeUnion p).card + 1)) ≤ _
  rw [← sum_fiberwise_of_maps_to' ht (fun v => (c : ℝ)⁻¹ ^ (2*v+1)), sum_div]
  apply sum_le_sum
  intro v _
  rw [sum_const, nsmul_eq_mul]
  have hcount : ((univ.filter (fun p : Shape n K × Shape n K =>
      (shapeUnion p).card = v)).card : ℝ) ≤
      (n : ℝ)^v * (((2 ^ v * v.factorial ^ 2)^2 : ℕ) : ℝ) := by
    exact_mod_cast shape_pair_size_card_le n K v
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hc))
  calc
    _ ≤ ((l * (c : ℝ)^2)^v * (((2 ^ v * v.factorial ^ 2)^2 : ℕ) : ℝ)) *
          (c : ℝ)⁻¹ ^ (2*v+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine hcount.trans ?_
      gcongr
    _ = _ := by
      rw [mul_pow, inv_pow, pow_succ (c : ℝ) (2*v), pow_mul]
      field_simp [hc']

/-- The total pair bound tends to zero along quadratic density scaling. -/
theorem shapeWeight_pair_sum_tendsto (l : ℝ) (hl : 0 < l) (K : ℕ) :
    Tendsto (fun c : ℕ => ∑ w : Shape ⌊l * (c:ℝ)^2⌋₊ K,
      ∑ z : Shape ⌊l * (c:ℝ)^2⌋₊ K,
        (c : ℝ)⁻¹ ^ (2 * (support w ∪ support z).card + 1)) atTop (𝓝 0) := by
  classical
  let C : ℝ := ∑ v ∈ range (2*K+1), l^v * (((2 ^ v * v.factorial ^ 2)^2 : ℕ) : ℝ)
  have hC : Tendsto (fun c : ℕ => C / (c : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
  · exact Eventually.of_forall fun c => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with c hc
    exact shapeWeight_pair_sum_le hc (Nat.floor_le (mul_nonneg hl.le (sq_nonneg _)))

/-- Falling factorials scaled by a diverging denominator have the same limit
as the corresponding powers of the scaled numerator. -/
theorem witness_scaled_descFactorial_tendsto
    (n : ℕ → ℕ) (d : ℕ → ℝ) (a : ℝ)
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (h : Tendsto (fun c => (n c : ℝ) / d c) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun c => (Nat.descFactorial (n c) q : ℝ) / (d c)^q)
      atTop (𝓝 (a^q)) := by
  induction q with
  | zero =>
    simpa only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | succ q ih =>
    have hfactor : Tendsto (fun c => ((n c - q : ℕ) : ℝ) / d c) atTop (𝓝 a) := by
      have ht : Tendsto (fun c => (n c : ℝ) / d c - (q : ℝ) / d c) atTop (𝓝 a) := by
        simpa only [sub_zero] using h.sub (hd.const_div_atTop (q : ℝ))
      refine ht.congr' ?_
      filter_upwards [hn.eventually_ge_atTop q] with c hq
      show (n c : ℝ) / d c - (q : ℝ) / d c = ((n c - q : ℕ) : ℝ) / d c
      rw [Nat.cast_sub hq, sub_div]
    rw [pow_succ, mul_comm (a ^ q) a]
    refine (hfactor.mul ih).congr ?_
    intro c
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, div_mul_div_comm,
      mul_comm (d c) ((d c)^q)]

/-- The sum of the occurrence probabilities converges to the witness mean. -/
theorem shapeMean_tendsto (l : ℝ) (hl : 0 < l) (K : ℕ) :
    Tendsto (fun c : ℕ => ∑ w : Shape ⌊l * (c:ℝ)^2⌋₊ K,
      (c : ℝ)⁻¹^(2 * (support w).card)) atTop (𝓝 (witnessMean l K)) := by
  classical
  have hd : Tendsto (fun c : ℕ => (c : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun c : ℕ => ⌊l * (c:ℝ)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hd.const_mul_atTop hl)
  have hr : Tendsto (fun c : ℕ => (⌊l * (c:ℝ)^2⌋₊ : ℝ)/(c:ℝ)^2) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp hd
  have heq (c : ℕ) := shape_sum_by_size ⌊l * (c:ℝ)^2⌋₊ K
    (fun a => (c : ℝ)⁻¹^(2*a))
  simp_rw [heq]
  unfold witnessMean
  refine tendsto_finsetSum _ fun a _ => ?_
  have h := witness_scaled_descFactorial_tendsto
    (fun c => ⌊l * (c:ℝ)^2⌋₊) (fun c => (c:ℝ)^2) l hn hd hr a
  refine (h.const_mul (witnessWeight a)).congr ?_
  intro c
  unfold witnessWeight
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_pow, pow_mul]
  have hfac : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (transitivePairCount a : ℝ) *
        ((a.factorial : ℝ)⁻¹ * a.factorial) *
        ((⌊l * (c:ℝ)^2⌋₊ : ℕ).choose a : ℝ) * (((c:ℝ)^2)^a)⁻¹ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hfac, mul_one, mul_comm (transitivePairCount a : ℝ)]

/-- The sum of squared occurrence probabilities tends to zero. -/
theorem shapeSquares_tendsto (l : ℝ) (hl : 0 < l) (K : ℕ) :
    Tendsto (fun c : ℕ => ∑ w : Shape ⌊l * (c:ℝ)^2⌋₊ K,
      ((c : ℝ)⁻¹^(2 * (support w).card))^2) atTop (𝓝 0) := by
  classical
  have hi : Tendsto (fun c : ℕ => (c:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (hi.pow 2).mul (shapeMean_tendsto l hl K)
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun c => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with c hc
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    have hw : 1 ≤ (support w).card := w.1.property.1
    have h0 : 0 ≤ (c:ℝ)⁻¹ := by positivity
    have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
    have h1 : (c:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    rw [pow_two ((c:ℝ)⁻¹^ (2 * (support w).card))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity)

end
end OpenProblems.QEDE018.WitnessPoisson

/-! ## Occurrence probabilities for one and two structures -/

namespace OpenProblems.QEDE018.WitnessPoisson
noncomputable section
open Finset

/-- The probability weight assigned to a single shape. -/
def weight {n K : ℕ} (c : ℕ) (w : Shape n K) : ℝ :=
  ((c : ℝ)⁻¹) ^ (2 * (support w).card)

/-- Each shape event has its assigned weight. -/
theorem occurs_mass {c n K : ℕ} (hc : 0 < c) (w : Shape n K) :
    mass (@occurs c n K w) = weight c w := by
  exact chosenMass_eq hc (support w) (fun i => (successor w false i).val)
    (fun i => (successor w true i).val)

/-- Two distinct shapes with intersecting supports impose at least one extra constraint. -/
theorem occurs_pair_mass {c n K : ℕ} (hc : 0 < c) {v w : Shape n K}
    (hne : v ≠ w) (hmeet : ¬ Disjoint (support v) (support w)) :
    mass (fun T : Fin n → Fin 4 → Fin c => occurs v T ∧ occurs w T) ≤
      ((c : ℝ)⁻¹) ^ (2 * (support v ∪ support w).card + 1) := by
  obtain ⟨i, j, e, hij, he, hforced⟩ := forced_incoming_equality hne hmeet
  calc
    _ ≤ mass (fun T : Fin n → Fin 4 → Fin c =>
        Chosen (support v ∪ support w) (unionSuccessor v w false) (unionSuccessor v w true) T ∧
          T i e = T j e) :=
      mass_mono (fun _ h => ⟨occurs_union_constraints h.1 h.2, hforced h.1 h.2⟩)
    _ ≤ _ := chosenMass_extra_le hc _ _ _ i j e hij he

/-- The event of one shape is independent of simultaneous avoidance of shapes disjoint from it. -/
theorem occurs_independent {c n K : ℕ} (hc : 0 < c) (v : Shape n K)
    (s : Finset (Shape n K)) (hd : ∀ j ∈ s, Disjoint (support v) (support j)) :
    mass (fun T : Fin n → Fin 4 → Fin c => occurs v T ∧ ∀ j ∈ s, ¬ occurs j T) =
      mass (@occurs c n K v) * mass (fun T : Fin n → Fin 4 → Fin c => ∀ j ∈ s, ¬ occurs j T) := by
  apply mass_independent_of_disjoint hc (support v)
  · intro T S h
    exact occurs_congr h
  · intro T S h
    have heq (j : Shape n K) (hj : j ∈ s) : occurs j T ↔ occurs j S := by
      apply occurs_congr
      intro i hi
      exact h i (fun h' => disjoint_left.mp (hd j hj) h' hi)
    exact ⟨fun hT j hj hS => hT j hj ((heq j hj).mpr hS),
      fun hS j hj hT => hS j hj ((heq j hj).mp hT)⟩

/-- The complement of the witness probability is avoidance of every structure. -/
theorem complement_witProb {c n K : ℕ} (hc : 0 < c) :
    1 - witProb c n K = mass (fun T : Fin n → Fin 4 → Fin c =>
      ∀ j ∈ (Finset.univ : Finset (Shape n K)), ¬ occurs j T) := by
  classical
  have : Nonempty (Fin n → Fin 4 → Fin c) := ⟨fun _ _ => ⟨0, hc⟩⟩
  have hw : witProb c n K = mass (fun T : Fin n → Fin 4 → Fin c => HasSmallWitness T K) := by
    simp [witProb, mass, pow_mul]
  have h := mass_partition (fun _ : Fin n → Fin 4 → Fin c => True)
    (fun T => HasSmallWitness T K)
  simp only [mass_true, true_and] at h
  rw [hw, show (fun T : Fin n → Fin 4 → Fin c =>
      ∀ j ∈ (Finset.univ : Finset (Shape n K)), ¬ occurs j T) =
      (fun T => ¬ HasSmallWitness T K) from by
    funext T
    apply propext
    rw [hasSmallWitness_iff_occurs]
    simp only [mem_univ, true_implies, not_exists]]
  linarith

end
end OpenProblems.QEDE018.WitnessPoisson

/-! ## The small-witness limit -/

namespace OpenProblems.QEDE018.WitnessPoisson
noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

/-- An overlapping pair counts a common index twice in the product of its weights. -/
private theorem weight_mul_le {c n K : ℕ} (hc : 0 < c) {v w : Shape n K}
    (hmeet : ¬ Disjoint (support v) (support w)) : weight c v * weight c w ≤
      (c : ℝ)⁻¹ ^ (2 * (support v ∪ support w).card + 1) := by
  rw [weight, weight, ← pow_add]
  apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt hc))
  have hcard := card_union_add_card_inter (support v) (support w)
  have hpos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hmeet)
  omega

/-- Two sums control the error of the exponential approximation at a finite colour count.
The first bounds intersections and products for distinct overlapping pairs. The second
bounds the error of replacing the product of the avoidance factors by an exponential. -/
theorem witness_avoidance_bound {c n K : ℕ} (hc : 0 < c) :
    |(1 - witProb c n K) - Real.exp (-∑ w : Shape n K, weight c w)| ≤
      2 * (∑ v : Shape n K, ∑ w : Shape n K,
        (c : ℝ)⁻¹ ^ (2 * (support v ∪ support w).card + 1)) +
        ∑ w : Shape n K, (weight c w)^2 := by
  classical
  let _ : Nonempty (Fin n → Fin 4 → Fin c) := ⟨fun _ _ => ⟨0,hc⟩⟩
  let D (v w : Shape n K) := ¬ Disjoint (support v) (support w)
  let E := @occurs c n K
  have hh := avoidProbApprox mass E D mass_false mass_true (fun _ _ => mass_mono)
    (fun P Q => by rw [add_comm]; exact (mass_partition P Q).symm)
    (fun i s _ h => occurs_independent hc i s (fun j hj => not_not.mp (h j hj))) univ
  have hw (w : Shape n K) : mass (E w) = weight c w := occurs_mass hc w
  simp_rw [hw] at hh
  rw [complement_witProb hc]
  apply le_trans (abs_sub_le _ (∏ w : Shape n K, (1 - weight c w)) _)
  apply add_le_add _ (avoidProduct_exp_bound (weight c)
    (fun w => hw w ▸ ⟨mass_nonneg (E w), mass_le_one (E w)⟩) univ)
  refine hh.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f := fun w : Shape n K => 2 * (c : ℝ)⁻¹ ^ (2 * (support v ∪ support w).card + 1))
    (filter_subset (fun w : Shape n K => w ≠ v ∧ D v w) univ) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro w hwv
  obtain ⟨hne, hD⟩ := (mem_filter.mp hwv).2
  have h₁ := occurs_pair_mass hc (Ne.symm hne) hD
  have h₂ := weight_mul_le hc hD
  change mass (fun T => occurs v T ∧ occurs w T) + weight c v * weight c w ≤ _
  linarith

end
end OpenProblems.QEDE018.WitnessPoisson

namespace OpenProblems.QEDE018
open Filter
open scoped Topology

/-- At fixed area cutoff, the probability of at least one periodic witness tends
to the complement of the zero-count probability for the prescribed Poisson mean. -/
theorem witProb_tendsto_poisson (l : ℝ) (hl : 0 < l) (K : ℕ) :
    Filter.Tendsto (fun c : ℕ => witProb c ⌊l * (c : ℝ) ^ 2⌋₊ K) Filter.atTop
      (nhds (1 - Real.exp (-witnessMean l K))) := by
  classical
  let n (c : ℕ) := ⌊l * (c : ℝ)^2⌋₊
  let m (c : ℕ) := ∑ w : WitnessPoisson.Shape (n c) K, WitnessPoisson.weight c w
  have hm : Tendsto m atTop (𝓝 (witnessMean l K)) := WitnessPoisson.shapeMean_tendsto l hl K
  have he := (Real.continuous_exp.tendsto _).comp hm.neg
  have hbound := ((WitnessPoisson.shapeWeight_pair_sum_tendsto l hl K).const_mul 2).add
    (WitnessPoisson.shapeSquares_tendsto l hl K)
  rw [mul_zero, add_zero] at hbound
  have herr : Tendsto (fun c : ℕ => (1 - witProb c (n c) K) - Real.exp (-m c)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ hbound
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with c hc
    exact WitnessPoisson.witness_avoidance_bound hc
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (herr.add he)
  simpa [n, m, Function.comp_def] using h

end OpenProblems.QEDE018

theorem solution (l : ℝ) (hl : 0 < l) (K : ℕ) :
    Filter.Tendsto (fun c : ℕ => OpenProblems.QEDE018.witProb c ⌊l * (c : ℝ) ^ 2⌋₊ K) Filter.atTop
      (nhds (1 - Real.exp (-OpenProblems.QEDE018.witnessMean l K))) :=
  OpenProblems.QEDE018.witProb_tendsto_poisson l hl K
