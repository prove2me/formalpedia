-- Prove2me | Definitions.hex_4e.hex_d2.Def_P06_PairMatchingModel
-- name    : P06_PairMatchingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:15:06.147366+00:00
-- url     : https://prove2.me/theorems/4ed25751-40ba-5537-9167-3384303c3269
-- title:
--   Pair-product certificate slots and weighted matching gadget
-- statement:
--   A finite simple edge system, the pair-product and Boolean-axiom substitutions over F₂, the explicit matching gadget, its cost, and the exact-degree statement. The definition bundle also contains the checked auxiliary matching lemmas used to define and analyze the gadget.
-- source:
--   P06 pair-product-slot degree research result; the matching gadget and its exact cost are formalized here. Standard minimum-weight perfect matching is a separate external algorithmic result.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Bounds


namespace P06PairMatching

/-- If the selected incidences at a vertex do not exceed its clamped local
capacity, then the number of unmatched local gadget vertices (capacity
vertices plus the optional phantom vertex) has the same parity as the original
residual exponent. This is the local parity identity used by the matching
gadget; it does not assert a perfect matching or an optimization theorem. -/
theorem unmatched_local_parity (a degree selected : ℕ)
    (hselected : selected ≤ min a degree) :
    (min a degree - selected + (a - min a degree) % 2) % 2 =
      (a - selected) % 2 := by
  omega

/-- Equivalently, the gadget's remaining local vertices can be paired within
their clique exactly when the original residual exponent is even. -/
theorem unmatched_local_even_iff (a degree selected : ℕ)
    (hselected : selected ≤ min a degree) :
    (min a degree - selected + (a - min a degree) % 2) % 2 = 0 ↔
      (a - selected) % 2 = 0 := by
  rw [unmatched_local_parity a degree selected hselected]

/-- Exact degree optimization identity for pair-product slots. For each vertex,
`d v` counts selected incidences and `a v` is its target exponent. The
hypotheses are the incidence-capacity constraints and the handshake equation
`sum d = 2t`. -/
theorem pair_product_degree_formula
    {V : Type*} [DecidableEq V]
    (s : Finset V) (a d : V → ℕ) (t : ℕ)
    (hcapacity : ∀ v ∈ s, d v ≤ a v)
    (hhandshake : (∑ v ∈ s, d v) = 2 * t) :
    2 * (t + ∑ v ∈ s, (a v - d v + 1) / 2) =
      (∑ v ∈ s, a v) + (∑ v ∈ s, (a v - d v) % 2) := by
  have hround : ∀ v ∈ s,
      2 * ((a v - d v + 1) / 2) =
        (a v - d v) + (a v - d v) % 2 := by
    intro v hv
    omega
  have hroundSum :
      (∑ v ∈ s, 2 * ((a v - d v + 1) / 2)) =
        (∑ v ∈ s, (a v - d v)) + (∑ v ∈ s, (a v - d v) % 2) := by
    calc
      (∑ v ∈ s, 2 * ((a v - d v + 1) / 2)) =
          ∑ v ∈ s, ((a v - d v) + (a v - d v) % 2) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hround v hv
      _ = (∑ v ∈ s, (a v - d v)) + (∑ v ∈ s, (a v - d v) % 2) :=
            Finset.sum_add_distrib
  have hsubAdd :
      (∑ v ∈ s, (a v - d v)) + (∑ v ∈ s, d v) =
        ∑ v ∈ s, a v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact Nat.sub_add_cancel (hcapacity v hv)
  calc
    2 * (t + ∑ v ∈ s, (a v - d v + 1) / 2) =
        2 * t + ∑ v ∈ s, 2 * ((a v - d v + 1) / 2) := by
          rw [Nat.mul_add, Finset.mul_sum]
    _ = (∑ v ∈ s, d v) +
        (∑ v ∈ s, 2 * ((a v - d v + 1) / 2)) := by rw [hhandshake]
    _ = (∑ v ∈ s, d v) + (∑ v ∈ s, (a v - d v)) +
        (∑ v ∈ s, (a v - d v) % 2) := by
          rw [hroundSum]
          ac_rfl
    _ = (∑ v ∈ s, a v) + (∑ v ∈ s, (a v - d v) % 2) := by
      rw [← hsubAdd]
      ac_rfl

/-- A nonempty pair family always admits a nonempty multiplicity choice whose
residual-odd cost is no greater than the empty choice, assuming positive
exponents at every vertex. A single copy of an edge suffices if an endpoint is
odd; if both endpoints are even, two copies preserve parity. This is the
arithmetic empty-witness repair, independent of the matching gadget. -/
theorem nonempty_pair_empty_choice_repair
    {V : Type*} [DecidableEq V]
    (s : Finset V) (a : V → ℕ) (u w : V)
    (hu : u ∈ s) (hw : w ∈ s) (huw : u ≠ w)
    (hposu : 1 ≤ a u) (hposw : 1 ≤ a w) :
    ∃ k : ℕ, 0 < k ∧ k ≤ a u ∧ k ≤ a w ∧
      (∑ v ∈ s,
        (a v - (if v = u ∨ v = w then k else 0)) % 2) ≤
        (∑ v ∈ s, a v % 2) := by
  have huMod : a u % 2 = 0 ∨ a u % 2 = 1 := by omega
  have hwMod : a w % 2 = 0 ∨ a w % 2 = 1 := by omega
  let rest := (s.erase u).erase w
  have hsum (f : V → ℕ) :
      (∑ v ∈ s, f v) =
        f u + f w + (∑ v ∈ rest, f v) := by
    dsimp [rest]
    rw [← Finset.add_sum_erase s f hu]
    rw [← Finset.add_sum_erase (s.erase u) f]
    · ac_rfl
    · simp [Finset.mem_erase, hw, huw.symm]
  have hrest :
      ∀ k : ℕ,
        (∑ v ∈ rest,
          (a v - (if v = u ∨ v = w then k else 0)) % 2) =
          (∑ v ∈ rest, a v % 2) := by
    intro k
    apply Finset.sum_congr rfl
    intro v hv
    have hv' : v ≠ u ∧ v ≠ w := by
      rcases (Finset.mem_erase.mp hv) with ⟨hvw, hvu_mem⟩
      rcases (Finset.mem_erase.mp hvu_mem) with ⟨hvu, _⟩
      exact ⟨hvu, hvw⟩
    simp [hv'.1, hv'.2]
  rcases huMod with huEven | huOdd <;> rcases hwMod with hwEven | hwOdd
  · refine ⟨2, by omega, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hsum (fun v => (a v -
          (if v = u ∨ v = w then 2 else 0)) % 2),
        hsum (fun v => a v % 2), hrest 2]
      simp [huw, huEven, hwEven]
      omega
  · refine ⟨1, by omega, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hsum (fun v => (a v -
          (if v = u ∨ v = w then 1 else 0)) % 2),
        hsum (fun v => a v % 2), hrest 1]
      simp [huw, huEven, hwOdd]
      omega
  · refine ⟨1, by omega, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hsum (fun v => (a v -
          (if v = u ∨ v = w then 1 else 0)) % 2),
        hsum (fun v => a v % 2), hrest 1]
      simp [huw, huOdd, hwEven]
      omega
  · refine ⟨1, by omega, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hsum (fun v => (a v -
          (if v = u ∨ v = w then 1 else 0)) % 2),
        hsum (fun v => a v % 2), hrest 1]
      simp [huw, huOdd, hwOdd]
      omega


/-- The optional extra token makes the tokens not consumed locally even in
number, so they can be paired inside the token clique. Here the number
consumed locally is exactly the count of odd residuals, as forced by the
local pairing parity lemma. -/
theorem remaining_tokens_even
    {V : Type*} [DecidableEq V]
    (s : Finset V) (a d : V → ℕ) (t : ℕ)
    (hcapacity : ∀ v ∈ s, d v ≤ a v)
    (hhandshake : (∑ v ∈ s, d v) = 2 * t) :
    (s.card + ((s.card + (∑ v ∈ s, a v)) % 2) -
      (∑ v ∈ s, (a v - d v) % 2)) % 2 = 0 := by
  have hsubAdd :
      (∑ v ∈ s, (a v - d v)) + (∑ v ∈ s, d v) =
        ∑ v ∈ s, a v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact Nat.sub_add_cancel (hcapacity v hv)
  have hresidualSumMod :
      (∑ v ∈ s, (a v - d v)) % 2 = (∑ v ∈ s, a v) % 2 := by
    omega
  have hoddCountMod :
      ((∑ v ∈ s, (a v - d v) % 2) % 2) =
        (∑ v ∈ s, a v) % 2 := by
    rw [← Finset.sum_nat_mod s 2 (fun v => a v - d v)]
    exact hresidualSumMod
  have hsumBound (r : Finset V) :
      (∑ v ∈ r, (a v - d v) % 2) ≤ r.card := by
    induction r using Finset.induction with
    | empty => simp
    | @insert v r hv ih =>
        rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv]
        have hmod : (a v - d v) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
  have hoddCountLe := hsumBound s
  omega


/-- Local matching parity forces exactly one local token use for an odd
residual: `tokenUses` is restricted to zero or one, and the remaining local
vertices are paired internally. This is the local necessity implication for
the gadget's cost argument. -/
theorem local_token_use_exact
    (a degree selected tokenUses : ℕ)
    (hselected : selected ≤ min a degree)
    (htoken : tokenUses ≤ 1)
    (htokenLocal : tokenUses ≤
      min a degree - selected + (a - min a degree) % 2)
    (hpairedRemainder :
      (min a degree - selected + (a - min a degree) % 2 - tokenUses) % 2 = 0) :
    tokenUses = (a - selected) % 2 := by
  have hparity := unmatched_local_parity a degree selected hselected
  omega

/-- Summing the local necessity implication gives the exact number of
cost-one local-token edges in any matching whose local leftovers pair inside
the local cliques. The graph/matching hypotheses needed to derive
`hlocalPairing` are not proved in this file. -/
theorem local_token_cost_eq_residual_odds
    {V : Type*} [DecidableEq V]
    (s : Finset V) (a degree d tokenUses : V → ℕ)
    (hselected : ∀ v ∈ s, d v ≤ min (a v) (degree v))
    (htoken : ∀ v ∈ s, tokenUses v ≤ 1)
    (htokenLocal : ∀ v ∈ s,
      tokenUses v ≤ min (a v) (degree v) - d v +
        (a v - min (a v) (degree v)) % 2)
    (hpairedRemainder : ∀ v ∈ s,
      (min (a v) (degree v) - d v +
        (a v - min (a v) (degree v)) % 2 - tokenUses v) % 2 = 0) :
    (∑ v ∈ s, tokenUses v) =
      (∑ v ∈ s, (a v - d v) % 2) := by
  apply Finset.sum_congr rfl
  intro v hv
  exact local_token_use_exact (a v) (degree v) (d v) (tokenUses v)
    (hselected v hv) (htoken v hv) (htokenLocal v hv)
    (hpairedRemainder v hv)

/-- A canonical fixed-point-free involution on an even-sized finite index
type. It gives the pairing operation needed for any zero-cost clique. -/
def pairFin (n : ℕ) (hn : n % 2 = 0) (i : Fin n) : Fin n :=
  if h : i.val % 2 = 0 then
    ⟨i.val + 1, by have hi := i.isLt; omega⟩
  else
    ⟨i.val - 1, by omega⟩

theorem pairFin_involutive (n : ℕ) (hn : n % 2 = 0) (i : Fin n) :
    pairFin n hn (pairFin n hn i) = i := by
  apply Fin.ext
  by_cases h : i.val % 2 = 0
  · have hnext : (i.val + 1) % 2 ≠ 0 := by omega
    simp [pairFin, h, hnext]
  · have hprev : (i.val - 1) % 2 = 0 := by omega
    simp [pairFin, h, hprev]
    omega

theorem pairFin_ne (n : ℕ) (hn : n % 2 = 0) (i : Fin n) :
    pairFin n hn i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases h : i.val % 2 = 0
  · simp [pairFin, h] at hval
  · simp [pairFin, h] at hval
    omega

/-- A fixed-point-free involution on a finite type yields a perfect matching
of its mate graph, so the type's cardinality is even. -/
theorem even_card_of_fixedpointfree_involution
    {α : Type*} [Fintype α]
    (mate : α → α)
    (hinv : ∀ x, mate (mate x) = x)
    (hne : ∀ x, mate x ≠ x) :
    Fintype.card α % 2 = 0 := by
  let H : SimpleGraph α :=
    { Adj := fun x y => mate x = y
      symm := ⟨fun x y hxy => by simpa [hxy] using hinv x⟩
      loopless := ⟨fun x hxx => hne x hxx⟩ }
  have hperfect : (⊤ : H.Subgraph).IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro x
    refine ⟨mate x, rfl, ?_⟩
    intro y hy
    have hy' : H.Adj x y := by
      simpa only [SimpleGraph.Subgraph.top_adj] using hy
    change mate x = y at hy'
    exact hy'.symm
  obtain ⟨k, hk⟩ := hperfect.even_card
  omega


/-- Every finite even set admits a fixed-point-free involution, hence a
pairing using the edges of its complete graph. -/
theorem finite_set_pairing
    {V : Type*} [DecidableEq V]
    (s : Finset V) (heven : s.card % 2 = 0) :
    ∃ mate : {v // v ∈ s} → {v // v ∈ s},
      (∀ v, mate (mate v) = v) ∧ (∀ v, mate v ≠ v) := by
  classical
  let α := {v // v ∈ s}
  have hcard : Fintype.card α = s.card := by simp [α]
  have heven' : Fintype.card α % 2 = 0 := by rw [hcard]; exact heven
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let mate : α → α := fun v => e.symm (pairFin (Fintype.card α) heven' (e v))
  refine ⟨mate, ?_, ?_⟩
  · intro v
    dsimp [mate]
    simp only [Equiv.apply_symm_apply]
    rw [pairFin_involutive]
    exact e.symm_apply_apply v
  · intro v h
    have h' := congrArg e h
    dsimp [mate] at h'
    rw [Equiv.apply_symm_apply] at h'
    exact pairFin_ne (Fintype.card α) heven' (e v) h'

/-- A finite clique of even cardinality admits a fixed-point-free involution
whose pairs satisfy the specified adjacency relation. -/
theorem finite_clique_support_matching
    {α : Type*} [DecidableEq α]
    (s : Finset α) (adj : α → α → Prop)
    (heven : s.card % 2 = 0)
    (hclique : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y) :
    ∃ mate : {x // x ∈ s} → {x // x ∈ s},
      (∀ x, mate (mate x) = x) ∧
      (∀ x, mate x ≠ x) ∧
      (∀ x, adj x.1 (mate x).1) := by
  obtain ⟨mate, hinv, hfree⟩ := finite_set_pairing s heven
  refine ⟨mate, hinv, hfree, ?_⟩
  intro x
  exact hclique x.1 x.2 (mate x).1 (mate x).2
    (fun h => hfree x (Subtype.ext h.symm))

/-- Extend a mate on a support subtype by the identity outside the support. -/
def extendSupportMate
    {α : Type*} [DecidableEq α] {s : Finset α}
    (mate : {x // x ∈ s} → {x // x ∈ s}) : α → α :=
  fun x => if hx : x ∈ s then (mate ⟨x, hx⟩).1 else x

theorem extendSupportMate_stays
    {α : Type*} [DecidableEq α] {s : Finset α}
    (mate : {x // x ∈ s} → {x // x ∈ s})
    (x : α) (hx : x ∈ s) :
    extendSupportMate mate x ∈ s := by
  simp only [extendSupportMate, dif_pos hx]
  exact (mate ⟨x, hx⟩).2

theorem extendSupportMate_involutive
    {α : Type*} [DecidableEq α] {s : Finset α}
    (mate : {x // x ∈ s} → {x // x ∈ s})
    (hinv : ∀ x, mate (mate x) = x)
    (x : α) (hx : x ∈ s) :
    extendSupportMate mate (extendSupportMate mate x) = x := by
  have hy : (mate ⟨x, hx⟩).1 ∈ s := (mate ⟨x, hx⟩).2
  simpa only [extendSupportMate, dif_pos hx, dif_pos hy] using
    congrArg Subtype.val (hinv ⟨x, hx⟩)

theorem extendSupportMate_free
    {α : Type*} [DecidableEq α] {s : Finset α}
    (mate : {x // x ∈ s} → {x // x ∈ s})
    (hfree : ∀ x, mate x ≠ x)
    (x : α) (hx : x ∈ s) :
    extendSupportMate mate x ≠ x := by
  intro heq
  apply hfree ⟨x, hx⟩
  apply Subtype.ext
  simpa only [extendSupportMate, dif_pos hx] using heq

theorem extendSupportMate_adj
    {α : Type*} [DecidableEq α] {s : Finset α}
    (mate : {x // x ∈ s} → {x // x ∈ s})
    (adj : α → α → Prop)
    (hadj : ∀ x, adj x.1 (mate x).1)
    (x : α) (hx : x ∈ s) :
    adj x (extendSupportMate mate x) := by
  simpa only [extendSupportMate, dif_pos hx] using hadj ⟨x, hx⟩


/-- Glue fixed-point-free involutions on disjoint support finsets that cover
the whole type. Each block supplies a total mate function whose closure,
fixed-point-freeness, and adjacency are required only on that support. -/
theorem partitioned_involutions_glue
    {α ι : Type*} [DecidableEq α]
    (blocks : ι → Finset α)
    (hcover : ∀ x, ∃ i, x ∈ blocks i)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (blockMate : ι → α → α)
    (hstay : ∀ i x, x ∈ blocks i → blockMate i x ∈ blocks i)
    (hinv : ∀ i x (_hx : x ∈ blocks i), blockMate i (blockMate i x) = x)
    (hfree : ∀ i x (_hx : x ∈ blocks i), blockMate i x ≠ x)
    (adj : α → α → Prop)
    (hadj : ∀ i x (_hx : x ∈ blocks i), adj x (blockMate i x)) :
    ∃ mate : α → α,
      (∀ x, mate (mate x) = x) ∧
      (∀ x, mate x ≠ x) ∧
      (∀ x, adj x (mate x)) := by
  classical
  let index (x : α) : ι := Classical.choose (hcover x)
  have index_mem (x : α) : x ∈ blocks (index x) :=
    Classical.choose_spec (hcover x)
  have unique_index (x : α) (i : ι) (hx : x ∈ blocks i) :
      index x = i := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisjoint (index x) i hne))
      (index_mem x) hx
  let mate : α → α := fun x => blockMate (index x) x
  refine ⟨mate, ?_, ?_, ?_⟩
  · intro x
    have hx := index_mem x
    have hy := hstay (index x) x hx
    have hidx := unique_index (mate x) (index x) hy
    change blockMate (index (mate x)) (blockMate (index x) x) = x
    rw [hidx]
    exact hinv (index x) x hx
  · intro x h
    exact hfree (index x) x (index_mem x) (by simpa [mate] using h)
  · intro x
    exact hadj (index x) x (index_mem x)


/-- The finite simple edge system whose pair-product slots are optimized. -/
structure PairEdgeSystem (V E : Type*) where
  left : E → V
  right : E → V
  endpoints_ne : ∀ e, left e ≠ right e
  edge_unique : ∀ e₁ e₂,
    (left e₁ = left e₂ ∧ right e₁ = right e₂) ∨
      (left e₁ = right e₂ ∧ right e₁ = left e₂) → e₁ = e₂

/-- Polynomial variables corresponding to independent source slots. -/
inductive PairIPSVar (V E : Type*) where
  | q (v : V)
  | z (e : E)
  | w (v : V)
deriving DecidableEq

/-- The three source-slot constructors are equivalent to a nested sum. -/
def pairIPSVarEquiv (V E : Type*) :
    PairIPSVar V E ≃ V ⊕ (E ⊕ V) where
  toFun
    | .q v => Sum.inl v
    | .z e => Sum.inr (Sum.inl e)
    | .w v => Sum.inr (Sum.inr v)
  invFun
    | Sum.inl v => .q v
    | Sum.inr (Sum.inl e) => .z e
    | Sum.inr (Sum.inr v) => .w v
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro x
    rcases x with v | tail
    · rfl
    · rcases tail with e | v
      · rfl
      · rfl

noncomputable instance pairIPSVarFintype
    {V E : Type*} [Fintype V] [Fintype E] :
    Fintype (PairIPSVar V E) :=
  Fintype.ofEquiv (V ⊕ (E ⊕ V)) (pairIPSVarEquiv V E).symm

/-- Incidence degree contributed by edge multiplicities. -/
def pairIPSSelectedDegree
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (beta : E → ℕ) (v : V) : ℕ :=
  (∑ e : E, if v = G.left e then beta e else 0) +
    (∑ e : E, if v = G.right e then beta e else 0)

/-- Actual source substitution: pair slots become endpoint products and
Boolean slots become `q^2-q`. -/
noncomputable def pairIPSSourceSubst
    {V E : Type*} (G : PairEdgeSystem V E) :
    PairIPSVar V E → MvPolynomial V ℤ
  | .q v => MvPolynomial.X v
  | .z e => MvPolynomial.X (G.left e) * MvPolynomial.X (G.right e)
  | .w v => MvPolynomial.X v ^ 2 - MvPolynomial.X v

/-- The image of the uncoefficiented source monomial, regrouped by slot kind. -/
noncomputable def pairIPSMonomialImage
    {V E : Type*} [Fintype V] [Fintype E]
    (G : PairEdgeSystem V E) (m : PairIPSVar V E →₀ ℕ) :
    MvPolynomial V ℤ :=
  (∏ e : E,
    (MvPolynomial.X (G.left e) * MvPolynomial.X (G.right e)) ^ m (.z e)) *
    ((∏ v : V, MvPolynomial.X v ^ m (.q v)) *
      ∏ v : V, (MvPolynomial.X v ^ 2 - MvPolynomial.X v) ^ m (.w v))

/-- The evaluation of a source monomial is its coefficient times the
regrouped Z, q, and W factors. -/
theorem pairIPSEval_monomial
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (m : PairIPSVar V E →₀ ℕ) (c : ℤ) :
    MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
      (MvPolynomial.monomial m c) =
        MvPolynomial.C c * pairIPSMonomialImage G m := by
  classical
  rw [MvPolynomial.eval₂_monomial]
  congr 1
  unfold pairIPSMonomialImage
  calc
    m.prod (fun slot exponent => pairIPSSourceSubst G slot ^ exponent) =
        ∏ slot : PairIPSVar V E,
          pairIPSSourceSubst G slot ^ m slot := by
            rw [Finsupp.prod_fintype]
            intro slot
            simp
    _ = ∏ slot : V ⊕ (E ⊕ V),
          pairIPSSourceSubst G ((pairIPSVarEquiv V E).symm slot) ^
            m ((pairIPSVarEquiv V E).symm slot) := by
              apply Fintype.prod_equiv (pairIPSVarEquiv V E)
              intro slot
              simp
    _ = (∏ v : V, pairIPSSourceSubst G (.q v) ^ m (.q v)) *
        (∏ e : E, pairIPSSourceSubst G (.z e) ^ m (.z e)) *
        (∏ v : V, pairIPSSourceSubst G (.w v) ^ m (.w v)) := by
          rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
          simp [pairIPSVarEquiv]
          ac_rfl
    _ = pairIPSMonomialImage G m := by
          simp [pairIPSMonomialImage, pairIPSSourceSubst]
          ac_rfl

/-- The source endpoint product is the single monomial whose exponent is the
incidence profile of `beta`. -/
noncomputable def pairIPSIncidenceExponent
    {V E : Type*} [Fintype E]
    (G : PairEdgeSystem V E) (beta : E → ℕ) : V →₀ ℕ :=
  ∑ e : E,
    (Finsupp.single (G.left e) (beta e) +
      Finsupp.single (G.right e) (beta e))

/-- Evaluation of the incidence exponent at one vertex is its selected
incidence degree. -/
theorem pairIPSIncidenceExponent_apply
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (beta : E → ℕ) (v : V) :
    pairIPSIncidenceExponent G beta v =
      pairIPSSelectedDegree G beta v := by
  classical
  simp [pairIPSIncidenceExponent, pairIPSSelectedDegree,
    Finsupp.sum_apply, Finsupp.single_apply, eq_comm,
    Finset.sum_add_distrib]

/-- Explicit source certificate polynomial for selected multiplicities. -/
noncomputable def pairIPSCert
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ) :
    MvPolynomial (PairIPSVar V E) ℤ :=
  (∏ e : E,
      (MvPolynomial.X (PairIPSVar.z e) : MvPolynomial (PairIPSVar V E) ℤ) ^
        beta e) *
    ∏ v : V,
      (MvPolynomial.X (PairIPSVar.q v)) ^
          ((a v - pairIPSSelectedDegree G beta v) % 2) *
        (MvPolynomial.X (PairIPSVar.q v) +
          MvPolynomial.X (PairIPSVar.w v)) ^
          ((a v - pairIPSSelectedDegree G beta v) / 2)

/-- The polynomial source-degree budget: one unit per pair-slot copy and
`ceil(r_v/2)` for each residual factor. -/
def pairIPSSourceDegree
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ) : ℕ :=
  (∑ e : E, beta e) +
    ∑ v : V,
      ((a v - pairIPSSelectedDegree G beta v) % 2 +
        (a v - pairIPSSelectedDegree G beta v) / 2)

/-- The target exponent profile as a finitely supported function. -/
noncomputable def pairIPSTargetExponent
    {V : Type*} [Fintype V] (a : V → ℕ) : V →₀ ℕ :=
  ∑ v : V, Finsupp.single v (a v)

/-- Each coordinate of the target exponent profile is its prescribed
exponent. -/
theorem pairIPSTargetExponent_apply
    {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ℕ) (v : V) :
    pairIPSTargetExponent a v = a v := by
  classical
  simp [pairIPSTargetExponent, Finsupp.sum_apply,
    Finsupp.single_apply, eq_comm]

/-- The product target is exactly the corresponding multivariate monomial. -/
theorem pairIPSTargetMonomial_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ℕ) :
    MvPolynomial.monomial (pairIPSTargetExponent a) (1 : ℤ) =
      ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v := by
  classical
  symm
  rw [MvPolynomial.monomial_eq]
  simp only [map_one, one_mul]
  rw [Finsupp.prod_fintype _ _
    (by intro v; simp)]
  apply Finset.prod_congr rfl
  intro v hv
  rw [pairIPSTargetExponent_apply]
/-- Multiplicity degrees satisfy the graph handshake identity. -/
theorem pairIPS_degree_handshake
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (beta : E → ℕ) :
    (∑ v : V, pairIPSSelectedDegree G beta v) =
      2 * (∑ e : E, beta e) := by
  classical
  simp [pairIPSSelectedDegree, Finset.sum_add_distrib,
    Finset.sum_comm, eq_comm] <;> omega

/-- The source-degree objective equals half of total target degree plus the
number of odd residual exponents. -/
theorem pairIPS_objective_twice
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ)
    (hcapacity : ∀ v, pairIPSSelectedDegree G beta v ≤ a v) :
    2 * pairIPSSourceDegree G a beta =
      (∑ v : V, a v) +
        (∑ v : V, (a v - pairIPSSelectedDegree G beta v) % 2) := by
  classical
  have hcost :
      pairIPSSourceDegree G a beta =
        (∑ e : E, beta e) +
          ∑ v : V,
            ((a v - pairIPSSelectedDegree G beta v + 1) / 2) := by
    unfold pairIPSSourceDegree
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    omega
  have hhandshake :
      (∑ v : V, pairIPSSelectedDegree G beta v) =
        2 * (∑ e : E, beta e) :=
    pairIPS_degree_handshake G beta
  have hformula := pair_product_degree_formula
    (Finset.univ : Finset V) a (pairIPSSelectedDegree G beta)
    (∑ e : E, beta e)
    (by intro v hv; exact hcapacity v)
    (by simpa using hhandshake)
  simpa [hcost] using hformula
/-- Regrouping endpoint factors is an identity in the polynomial ring. -/
theorem pairIPS_endpoint_product
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (endpoint : E → V) (beta : E → ℕ) :
    (∏ e : E, (MvPolynomial.X (endpoint e) : MvPolynomial V ℤ) ^ beta e) =
      ∏ v : V,
        (MvPolynomial.X v) ^
          (∑ e : E, if v = endpoint e then beta e else 0) := by
  classical
  calc
    (∏ e : E, (MvPolynomial.X (endpoint e) : MvPolynomial V ℤ) ^ beta e) =
        ∏ e : E, ∏ v : V,
          if v = endpoint e then
            (MvPolynomial.X v : MvPolynomial V ℤ) ^ beta e
          else 1 := by
            apply Finset.prod_congr rfl
            intro e he
            simp [Finset.prod_ite_eq]
    _ = ∏ v : V, ∏ e : E,
          if v = endpoint e then
            (MvPolynomial.X v : MvPolynomial V ℤ) ^ beta e
          else 1 := Finset.prod_comm
    _ = ∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (∑ e : E, if v = endpoint e then beta e else 0) := by
            apply Finset.prod_congr rfl
            intro v hv
            calc
              (∏ e : E,
                if v = endpoint e then
                  (MvPolynomial.X v : MvPolynomial V ℤ) ^ beta e
                else 1) =
                  ∏ e : E,
                    (MvPolynomial.X v : MvPolynomial V ℤ) ^
                      (if v = endpoint e then beta e else 0) := by
                        apply Finset.prod_congr rfl
                        intro e he
                        split_ifs <;> simp
              _ = (MvPolynomial.X v : MvPolynomial V ℤ) ^
                    (∑ e : E, if v = endpoint e then beta e else 0) := by
                      rw [Finset.prod_pow_eq_pow_sum]

/-- The pair-slot factor is a monomial with the exact selected incidence
exponents. -/
theorem pairIPSEdgeFactor_monomial
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (beta : E → ℕ) :
    (∏ e : E,
      ((MvPolynomial.X (G.left e) : MvPolynomial V ℤ) *
        MvPolynomial.X (G.right e)) ^ beta e) =
        MvPolynomial.monomial (pairIPSIncidenceExponent G beta) 1 := by
  classical
  calc
    (∏ e : E,
      ((MvPolynomial.X (G.left e) : MvPolynomial V ℤ) *
        MvPolynomial.X (G.right e)) ^ beta e) =
        (∏ e : E,
          (MvPolynomial.X (G.left e) : MvPolynomial V ℤ) ^ beta e) *
        (∏ e : E,
          (MvPolynomial.X (G.right e) : MvPolynomial V ℤ) ^ beta e) := by
            calc
              _ = ∏ e : E,
                    (MvPolynomial.X (G.left e) : MvPolynomial V ℤ) ^ beta e *
                      (MvPolynomial.X (G.right e) : MvPolynomial V ℤ) ^ beta e := by
                        apply Finset.prod_congr rfl
                        intro e he
                        rw [mul_pow]
              _ = _ := Finset.prod_mul_distrib
    _ = (∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (∑ e : E, if v = G.left e then beta e else 0)) *
        (∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (∑ e : E, if v = G.right e then beta e else 0)) := by
          rw [pairIPS_endpoint_product G.left beta,
            pairIPS_endpoint_product G.right beta]
    _ = ∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            pairIPSIncidenceExponent G beta v := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro v hv
          rw [← pow_add, pairIPSIncidenceExponent_apply]
          rfl
    _ = MvPolynomial.monomial (pairIPSIncidenceExponent G beta) 1 := by
          symm
          rw [MvPolynomial.monomial_eq]
          simp [Finsupp.prod_fintype]

/-- Evaluating the edge-slot product at the true pair-product slots gives
the product of endpoint powers in the polynomial ring. -/
theorem pairIPSEdgeProduct_eval
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (beta : E → ℕ) :
    MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
      (∏ e : E,
        (MvPolynomial.X (PairIPSVar.z e) : MvPolynomial (PairIPSVar V E) ℤ) ^
          beta e) =
      ∏ v : V,
        (MvPolynomial.X v : MvPolynomial V ℤ) ^
          pairIPSSelectedDegree G beta v := by
  classical
  simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, pairIPSSourceSubst]
  calc
    (∏ e : E,
      ((MvPolynomial.X (G.left e) : MvPolynomial V ℤ) *
        MvPolynomial.X (G.right e)) ^ beta e) =
        (∏ e : E, (MvPolynomial.X (G.left e) : MvPolynomial V ℤ) ^ beta e) *
        (∏ e : E, (MvPolynomial.X (G.right e) : MvPolynomial V ℤ) ^ beta e) := by
          simp [Finset.prod_mul_distrib, mul_pow]
    _ = (∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (∑ e : E, if v = G.left e then beta e else 0)) *
        (∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (∑ e : E, if v = G.right e then beta e else 0)) := by
          rw [pairIPS_endpoint_product G.left beta,
            pairIPS_endpoint_product G.right beta]
    _ = ∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            pairIPSSelectedDegree G beta v := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro v hv
          rw [← pow_add]
          rfl

/-- Zeroing all source slots kills every certificate whose pair multiplicity
vector is nonzero. -/
theorem pairIPSCert_zero_eval
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ)
    (hnonzero : ∃ e, beta e ≠ 0) :
    MvPolynomial.eval₂ MvPolynomial.C
      (fun slot =>
        match slot with
        | .q v => MvPolynomial.X v
        | .z _ => 0
        | .w _ => 0)
      (pairIPSCert G a beta) = 0 := by
  classical
  obtain ⟨e, he⟩ := hnonzero
  rw [pairIPSCert, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod]
  apply mul_eq_zero.mpr
  left
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  simp [he]

/-- At the genuine source slots, the explicit polynomial is exactly the
target monomial whenever the selected incidence degrees fit the target. -/
theorem pairIPSCert_source_eval
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ)
    (hcapacity : ∀ v, pairIPSSelectedDegree G beta v ≤ a v) :
    MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
      (pairIPSCert G a beta) =
      ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v := by
  classical
  have hlocal (v : V) :
      MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
        ((MvPolynomial.X (PairIPSVar.q v) :
          MvPolynomial (PairIPSVar V E) ℤ) ^
            ((a v - pairIPSSelectedDegree G beta v) % 2) *
          (MvPolynomial.X (PairIPSVar.q v) +
            MvPolynomial.X (PairIPSVar.w v)) ^
            ((a v - pairIPSSelectedDegree G beta v) / 2)) =
        (MvPolynomial.X v : MvPolynomial V ℤ) ^
          (a v - pairIPSSelectedDegree G beta v) := by
    let r := a v - pairIPSSelectedDegree G beta v
    have hsum :
        (MvPolynomial.X v : MvPolynomial V ℤ) +
          ((MvPolynomial.X v : MvPolynomial V ℤ) ^ 2 -
            MvPolynomial.X v) =
          (MvPolynomial.X v : MvPolynomial V ℤ) ^ 2 := by ring
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, pairIPSSourceSubst]
    rw [hsum, ← pow_mul, ← pow_add]
    congr 1
    omega
  calc
    MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
        (pairIPSCert G a beta) =
        MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
          (∏ e : E,
            (MvPolynomial.X (PairIPSVar.z e) :
              MvPolynomial (PairIPSVar V E) ℤ) ^ beta e) *
        ∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (a v - pairIPSSelectedDegree G beta v) := by
              simp [pairIPSCert, MvPolynomial.eval₂_mul,
                MvPolynomial.eval₂_prod, hlocal]
    _ = (∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            pairIPSSelectedDegree G beta v) *
        ∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^
            (a v - pairIPSSelectedDegree G beta v) := by
              rw [pairIPSEdgeProduct_eval]
    _ = ∏ v : V,
          (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro v hv
              rw [← pow_add]
              congr 1
              exact Nat.add_sub_of_le (hcapacity v)

/-- Finite products do not exceed the sum of the factor total degrees. -/
theorem pairIPS_totalDegree_prod_le
    {α σ : Type*} (s : Finset α) (p : α → MvPolynomial σ ℤ) :
    (∏ x ∈ s, p x).totalDegree ≤ ∑ x ∈ s, (p x).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_left ih _)

/-- The parity quotient is the ceiling of half the residual exponent. -/
theorem pairIPS_residual_ceil (r : ℕ) :
    r % 2 + r / 2 = (r + 1) / 2 := by
  omega

/-- The source degree budget is exactly the pair-copy count plus the sum of
ceiling residual half-degrees. -/
theorem pairIPSSourceDegree_eq_ceil
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ) :
    pairIPSSourceDegree G a beta =
      (∑ e : E, beta e) +
        ∑ v : V,
          ((a v - pairIPSSelectedDegree G beta v + 1) / 2) := by
  unfold pairIPSSourceDegree
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  exact pairIPS_residual_ceil _

/-- The actual source certificate has total degree at most the number of
selected pair-slot copies plus the residual ceiling sum. -/
theorem pairIPSCert_totalDegree_le
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (beta : E → ℕ) :
    (pairIPSCert G a beta).totalDegree ≤ pairIPSSourceDegree G a beta := by
  classical
  unfold pairIPSCert pairIPSSourceDegree
  have hedge :
      (∏ e : E,
        (MvPolynomial.X (PairIPSVar.z e) :
          MvPolynomial (PairIPSVar V E) ℤ) ^ beta e).totalDegree ≤
        ∑ e : E, beta e := by
    calc
      _ ≤ ∑ e : E,
          ((MvPolynomial.X (PairIPSVar.z e) :
            MvPolynomial (PairIPSVar V E) ℤ) ^ beta e).totalDegree := by
              simpa using
                (pairIPS_totalDegree_prod_le Finset.univ
                  (fun e : E =>
                    (MvPolynomial.X (PairIPSVar.z e) :
                      MvPolynomial (PairIPSVar V E) ℤ) ^ beta e))
      _ ≤ ∑ e : E, beta e := by
            apply Finset.sum_le_sum
            intro e he
            calc
              _ ≤ beta e *
                  (MvPolynomial.X (PairIPSVar.z e) :
                    MvPolynomial (PairIPSVar V E) ℤ).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
              _ = beta e := by simp
  have hlocal :
      (∏ v : V,
        (MvPolynomial.X (PairIPSVar.q v) :
          MvPolynomial (PairIPSVar V E) ℤ) ^
            ((a v - pairIPSSelectedDegree G beta v) % 2) *
          (MvPolynomial.X (PairIPSVar.q v) +
            MvPolynomial.X (PairIPSVar.w v)) ^
            ((a v - pairIPSSelectedDegree G beta v) / 2)).totalDegree ≤
        ∑ v : V,
          ((a v - pairIPSSelectedDegree G beta v) % 2 +
            (a v - pairIPSSelectedDegree G beta v) / 2) := by
    calc
      _ ≤ ∑ v : V,
          ((MvPolynomial.X (PairIPSVar.q v) :
            MvPolynomial (PairIPSVar V E) ℤ) ^
              ((a v - pairIPSSelectedDegree G beta v) % 2) *
            (MvPolynomial.X (PairIPSVar.q v) +
              MvPolynomial.X (PairIPSVar.w v)) ^
              ((a v - pairIPSSelectedDegree G beta v) / 2)).totalDegree := by
                simpa using
                  (pairIPS_totalDegree_prod_le Finset.univ
                    (fun v : V =>
                      (MvPolynomial.X (PairIPSVar.q v) :
                        MvPolynomial (PairIPSVar V E) ℤ) ^
                          ((a v - pairIPSSelectedDegree G beta v) % 2) *
                        (MvPolynomial.X (PairIPSVar.q v) +
                          MvPolynomial.X (PairIPSVar.w v)) ^
                          ((a v - pairIPSSelectedDegree G beta v) / 2)))
      _ ≤ ∑ v : V,
          ((a v - pairIPSSelectedDegree G beta v) % 2 +
            (a v - pairIPSSelectedDegree G beta v) / 2) := by
              apply Finset.sum_le_sum
              intro v hv
              let r := a v - pairIPSSelectedDegree G beta v
              have hq :
                  ((MvPolynomial.X (PairIPSVar.q v) :
                    MvPolynomial (PairIPSVar V E) ℤ) ^ (r % 2)).totalDegree ≤
                    r % 2 := by
                calc
                  _ ≤ (r % 2) *
                      (MvPolynomial.X (PairIPSVar.q v) :
                        MvPolynomial (PairIPSVar V E) ℤ).totalDegree :=
                    MvPolynomial.totalDegree_pow _ _
                  _ = r % 2 := by simp
              have hsum :
                  (MvPolynomial.X (PairIPSVar.q v) +
                    MvPolynomial.X (PairIPSVar.w v) :
                      MvPolynomial (PairIPSVar V E) ℤ).totalDegree ≤ 1 := by
                calc
                  _ ≤ max
                    (MvPolynomial.X (PairIPSVar.q v) :
                      MvPolynomial (PairIPSVar V E) ℤ).totalDegree
                    (MvPolynomial.X (PairIPSVar.w v) :
                      MvPolynomial (PairIPSVar V E) ℤ).totalDegree :=
                    MvPolynomial.totalDegree_add _ _
                  _ = 1 := by simp
              have hw :
                  ((MvPolynomial.X (PairIPSVar.q v) +
                    MvPolynomial.X (PairIPSVar.w v) :
                      MvPolynomial (PairIPSVar V E) ℤ) ^ (r / 2)).totalDegree ≤
                    r / 2 := by
                calc
                  _ ≤ (r / 2) *
                      (MvPolynomial.X (PairIPSVar.q v) +
                        MvPolynomial.X (PairIPSVar.w v) :
                          MvPolynomial (PairIPSVar V E) ℤ).totalDegree :=
                    MvPolynomial.totalDegree_pow _ _
                  _ ≤ (r / 2) * 1 := Nat.mul_le_mul_left _ hsum
                  _ = r / 2 := by simp
              calc
                _ ≤ (r % 2) + (r / 2) :=
                  (MvPolynomial.totalDegree_mul _ _).trans
                    (Nat.add_le_add hq hw)
                _ = (a v - pairIPSSelectedDegree G beta v) % 2 +
                    (a v - pairIPSSelectedDegree G beta v) / 2 := rfl
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add hedge hlocal)

/-- Any nonzero target coefficient after substitution has at least one
nonzero source-monomial contribution from the original support. -/
theorem pairIPS_nonzero_coefficient_has_source_support
    {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (p : MvPolynomial σ ℤ) (subst : σ → MvPolynomial τ ℤ)
    (target : τ →₀ ℕ)
    (hcoeff : (MvPolynomial.eval₂ MvPolynomial.C subst p).coeff target ≠ 0) :
    ∃ m ∈ p.support,
      (MvPolynomial.eval₂ MvPolynomial.C subst
        (MvPolynomial.monomial m (MvPolynomial.coeff m p))).coeff target ≠ 0 := by
  classical
  have hsum :
      MvPolynomial.eval₂ MvPolynomial.C subst p =
        ∑ m ∈ p.support,
          MvPolynomial.eval₂ MvPolynomial.C subst
            (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    calc
      MvPolynomial.eval₂ MvPolynomial.C subst p =
          MvPolynomial.eval₂ MvPolynomial.C subst
            (∑ m ∈ p.support,
              MvPolynomial.monomial m (MvPolynomial.coeff m p)) :=
                congrArg (MvPolynomial.eval₂ MvPolynomial.C subst)
                  (MvPolynomial.as_sum p)
      _ = ∑ m ∈ p.support,
            MvPolynomial.eval₂ MvPolynomial.C subst
              (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
                rw [MvPolynomial.eval₂_sum]
  have hcoeff_sum :
      (MvPolynomial.eval₂ MvPolynomial.C subst p).coeff target =
        ∑ m ∈ p.support,
          (MvPolynomial.eval₂ MvPolynomial.C subst
            (MvPolynomial.monomial m (MvPolynomial.coeff m p))).coeff target := by
    calc
      (MvPolynomial.eval₂ MvPolynomial.C subst p).coeff target =
          (∑ m ∈ p.support,
            MvPolynomial.eval₂ MvPolynomial.C subst
              (MvPolynomial.monomial m (MvPolynomial.coeff m p))).coeff target := by
                rw [hsum]
      _ = ∑ m ∈ p.support,
            (MvPolynomial.eval₂ MvPolynomial.C subst
              (MvPolynomial.monomial m (MvPolynomial.coeff m p))).coeff target := by
                rw [MvPolynomial.coeff_sum]
  by_contra hnone
  push_neg at hnone
  have hzero :
      (∑ m ∈ p.support,
        (MvPolynomial.eval₂ MvPolynomial.C subst
          (MvPolynomial.monomial m (MvPolynomial.coeff m p))).coeff target) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    exact hnone m hm
  rw [hcoeff_sum, hzero] at hcoeff
  exact hcoeff rfl

/-- Any exponent in a product polynomial is bounded by the sum of the
coordinate bounds on its factors. The proof uses support multiplication. -/
theorem pairIPS_support_mul_coordinate_le
    {σ : Type*} [DecidableEq σ]
    (p q : MvPolynomial σ ℤ) (v : σ) (m : σ →₀ ℕ)
    (boundP boundQ : ℕ)
    (hp : ∀ r ∈ p.support, r v ≤ boundP)
    (hq : ∀ r ∈ q.support, r v ≤ boundQ)
    (hm : m ∈ (p * q).support) : m v ≤ boundP + boundQ := by
  have hmem := MvPolynomial.support_mul p q hm
  rcases Finset.mem_add.mp hmem with ⟨pExp, hpExp, qExp, hqExp, hsum⟩
  have h₁ := hp pExp hpExp
  have h₂ := hq qExp hqExp
  rw [← hsum, Finsupp.add_apply]
  omega

/-- Coordinate bounds add under finite products, by repeated use of
`MvPolynomial.support_mul`. -/
theorem pairIPS_support_prod_coordinate_le
    {α σ : Type*} [DecidableEq σ]
    (s : Finset α) (p : α → MvPolynomial σ ℤ) (v : σ)
    (bound : α → ℕ)
    (hfactor_bound : ∀ i ∈ s, ∀ m ∈ (p i).support, m v ≤ bound i) :
    ∀ m ∈ (∏ i ∈ s, p i).support, m v ≤ ∑ i ∈ s, bound i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro m hm
      have hm0 : m = 0 := by simpa using hm
      subst m
      simp
  | @insert i s hnot ih =>
      intro m hm
      have hrest : ∀ j ∈ s, ∀ r ∈ (p j).support, r v ≤ bound j := by
        intro j hj r hr
        exact hfactor_bound j (Finset.mem_insert_of_mem hj) r hr
      have hprod : m ∈ (p i * ∏ j ∈ s, p j).support := by
        simpa [Finset.prod_insert, hnot] using hm
      have hq : ∀ r ∈ (∏ j ∈ s, p j).support, r v ≤ ∑ j ∈ s, bound j := by
        intro r hr
        exact ih hrest r hr
      simpa [Finset.sum_insert, hnot] using
        (pairIPS_support_mul_coordinate_le
          (p i) (∏ j ∈ s, p j) v m (bound i) (∑ j ∈ s, bound j)
          (hfactor_bound i (Finset.mem_insert_self i s)) hq hprod)

/-- Every monomial in a power has coordinate exponent at most the power times
the corresponding coordinate bound of the base polynomial. -/
theorem pairIPS_support_pow_coordinate_le
    {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℤ) (v : σ) (n bound : ℕ)
    (hbase : ∀ m ∈ p.support, m v ≤ bound) :
    ∀ m ∈ (p ^ n).support, m v ≤ n * bound := by
  induction n with
  | zero =>
      intro m hm
      have hm0 : m = 0 := by simpa using hm
      subst m
      simp
  | succ n ih =>
      intro m hm
      rw [pow_succ] at hm
      have hmul := MvPolynomial.support_mul (p ^ n) p hm
      rcases Finset.mem_add.mp hmul with
        ⟨m₁, hm₁, m₂, hm₂, hsum⟩
      rw [← hsum, Finsupp.add_apply]
      have h₁ := ih m₁ hm₁
      have h₂ := hbase m₂ hm₂
      calc
        m₁ v + m₂ v ≤ n * bound + bound := Nat.add_le_add h₁ h₂
        _ = (n + 1) * bound := by rw [Nat.succ_mul]

/-- For each vertex, every exponent occurring in `(q_v^2-q_v)^w` is at most
`2w`; this is the W-slot coordinate bound used in the source lower bound. -/
theorem pairIPS_W_power_support_coordinate_le
    {σ : Type*} [DecidableEq σ] (v : σ) (w : ℕ) :
    ∀ m ∈
      ((MvPolynomial.X v : MvPolynomial σ ℤ) ^ 2 -
        MvPolynomial.X v) ^ w |>.support,
      m v ≤ 2 * w := by
  classical
  let q : MvPolynomial σ ℤ := MvPolynomial.X v
  have hq : ∀ m ∈ q.support, m v ≤ 1 := by
    intro m hm
    simp only [q, MvPolynomial.support_X, Finset.mem_singleton] at hm
    subst m
    simp
  have hq2 : ∀ m ∈ (q ^ 2).support, m v ≤ 2 :=
    pairIPS_support_pow_coordinate_le q v 2 1 hq
  have hneg : (-q).support = q.support := by
    ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff]
  have hbase : ∀ m ∈ (q ^ 2 - q).support, m v ≤ 2 := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    have hadd : m ∈ (q ^ 2).support ∪ (-q).support :=
      MvPolynomial.support_add (p := q ^ 2) (q := -q) hm
    rcases Finset.mem_union.mp hadd with hleft | hright
    · exact hq2 m hleft
    · rw [hneg] at hright
      exact le_trans (hq m hright) (by omega)
  intro m hm
  have hpow := pairIPS_support_pow_coordinate_le (q ^ 2 - q) v w 2 hbase m hm
  omega

/-- Coordinate support bound for a power of one source `q` variable. -/
theorem pairIPS_q_power_support_coordinate_le
    {σ : Type*} [DecidableEq σ] (u v : σ) (k : ℕ) :
    ∀ m ∈ ((MvPolynomial.X u : MvPolynomial σ ℤ) ^ k).support,
      m v ≤ if v = u then k else 0 := by
  have hbase : ∀ m ∈ (MvPolynomial.X u : MvPolynomial σ ℤ).support,
      m v ≤ if v = u then 1 else 0 := by
    intro m hm
    rw [MvPolynomial.support_X] at hm
    have hm' := Finset.mem_singleton.mp hm
    subst m
    simp [Finsupp.single_apply, eq_comm]
  have hpow := pairIPS_support_pow_coordinate_le
    (MvPolynomial.X u : MvPolynomial σ ℤ) v k
      (if v = u then 1 else 0) hbase
  intro m hm
  have h := hpow m hm
  by_cases huv : v = u <;> simp [huv] at h ⊢ <;> omega

/-- Coordinate support bound for one W-slot factor, including zero at every
other variable. -/
theorem pairIPS_W_power_support_coordinate_le_general
    {σ : Type*} [DecidableEq σ] (u v : σ) (k : ℕ) :
    ∀ m ∈
      (((MvPolynomial.X u : MvPolynomial σ ℤ) ^ 2 -
        MvPolynomial.X u) ^ k).support,
      m v ≤ if v = u then 2 * k else 0 := by
  classical
  let q : MvPolynomial σ ℤ := MvPolynomial.X u
  have hq : ∀ m ∈ q.support, m v ≤ if v = u then 1 else 0 := by
    intro m hm
    simp only [q, MvPolynomial.support_X, Finset.mem_singleton] at hm
    subst m
    simp [Finsupp.single_apply, eq_comm]
  have hq2 : ∀ m ∈ (q ^ 2).support, m v ≤
      2 * (if v = u then 1 else 0) :=
    pairIPS_support_pow_coordinate_le q v 2
      (if v = u then 1 else 0) hq
  have hneg : (-q).support = q.support := by
    ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff]
  have hbase : ∀ m ∈ (q ^ 2 - q).support,
      m v ≤ if v = u then 2 else 0 := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    have hadd : m ∈ (q ^ 2).support ∪ (-q).support :=
      MvPolynomial.support_add (p := q ^ 2) (q := -q) hm
    rcases Finset.mem_union.mp hadd with hleft | hright
    · have h := hq2 m hleft
      by_cases huv : v = u <;> simp [huv] at h ⊢ <;> omega
    · rw [hneg] at hright
      have h := hq m hright
      by_cases huv : v = u <;> simp [huv] at h ⊢ <;> omega
  have hpow := pairIPS_support_pow_coordinate_le
    (q ^ 2 - q) v k (if v = u then 2 else 0) hbase
  intro m hm
  have h := hpow m hm
  by_cases huv : v = u <;> simp [huv] at h ⊢ <;> omega

/-- Coordinate support bound for all source q-slots in one monomial image. -/
theorem pairIPS_q_product_support_coordinate_le
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (m : PairIPSVar V E →₀ ℕ) (v : V) :
    ∀ exponent ∈
      (∏ u : V,
        (MvPolynomial.X u : MvPolynomial V ℤ) ^ m (.q u)).support,
      exponent v ≤ m (.q v) := by
  classical
  have hbound : ∀ u ∈ (Finset.univ : Finset V),
      ∀ exponent ∈
        ((MvPolynomial.X u : MvPolynomial V ℤ) ^ m (.q u)).support,
        exponent v ≤ if v = u then m (.q u) else 0 := by
    intro u hu exponent hexp
    have h := pairIPS_q_power_support_coordinate_le u v (m (.q u)) exponent hexp
    by_cases hv : v = u <;> simp [hv] at h ⊢ <;> omega
  have hprod := pairIPS_support_prod_coordinate_le
    (Finset.univ : Finset V)
    (fun u : V =>
      (MvPolynomial.X u : MvPolynomial V ℤ) ^ m (.q u))
    v (fun u => if v = u then m (.q u) else 0) hbound
  intro exponent hexp
  have h := hprod exponent (by simpa using hexp)
  simpa using h

/-- Coordinate support bound for all source W-slots in one monomial image. -/
theorem pairIPS_w_product_support_coordinate_le
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (m : PairIPSVar V E →₀ ℕ) (v : V) :
    ∀ exponent ∈
      (∏ u : V,
        ((MvPolynomial.X u : MvPolynomial V ℤ) ^ 2 -
          MvPolynomial.X u) ^ m (.w u)).support,
      exponent v ≤ 2 * m (.w v) := by
  classical
  have hbound : ∀ u ∈ (Finset.univ : Finset V),
      ∀ exponent ∈
        (((MvPolynomial.X u : MvPolynomial V ℤ) ^ 2 -
          MvPolynomial.X u) ^ m (.w u)).support,
        exponent v ≤ if v = u then 2 * m (.w u) else 0 := by
    intro u hu exponent hexp
    exact pairIPS_W_power_support_coordinate_le_general
      u v (m (.w u)) exponent hexp
  have hprod := pairIPS_support_prod_coordinate_le
    (Finset.univ : Finset V)
    (fun u : V =>
      ((MvPolynomial.X u : MvPolynomial V ℤ) ^ 2 -
        MvPolynomial.X u) ^ m (.w u))
    v (fun u => if v = u then 2 * m (.w u) else 0) hbound
  intro exponent hexp
  have h := hprod exponent (by simpa using hexp)
  simpa using h

/-- Every support monomial in the image of a source monomial has at least
the pair-incidence exponent and at most that exponent plus the q- and
twice-W source exponents, coordinatewise. -/
theorem pairIPSMonomialImage_support_coordinate_bounds
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (m : PairIPSVar V E →₀ ℕ) (v : V)
    (exponent : V →₀ ℕ)
    (hmem : exponent ∈ (pairIPSMonomialImage G m).support) :
    pairIPSIncidenceExponent G (fun e => m (.z e)) v ≤ exponent v ∧
      exponent v ≤
        pairIPSIncidenceExponent G (fun e => m (.z e)) v +
          m (.q v) + 2 * m (.w v) := by
  classical
  let edgePart : MvPolynomial V ℤ :=
    ∏ e : E,
      ((MvPolynomial.X (G.left e) : MvPolynomial V ℤ) *
        MvPolynomial.X (G.right e)) ^ m (.z e)
  let qPart : MvPolynomial V ℤ :=
    ∏ u : V, (MvPolynomial.X u : MvPolynomial V ℤ) ^ m (.q u)
  let wPart : MvPolynomial V ℤ :=
    ∏ u : V,
      ((MvPolynomial.X u : MvPolynomial V ℤ) ^ 2 -
        MvPolynomial.X u) ^ m (.w u)
  have himage : pairIPSMonomialImage G m = edgePart * (qPart * wPart) := by
    rfl
  have hmem' : exponent ∈ (edgePart * (qPart * wPart)).support := by
    rw [← himage]
    exact hmem
  have houter := MvPolynomial.support_mul edgePart (qPart * wPart) hmem'
  rcases Finset.mem_add.mp houter with
    ⟨edgeExponent, hedge, restExponent, hrest, houterEq⟩
  have hinner := MvPolynomial.support_mul qPart wPart hrest
  rcases Finset.mem_add.mp hinner with
    ⟨qExponent, hq, wExponent, hw, hinnerEq⟩
  have hedgeMonomial :
      edgePart =
        MvPolynomial.monomial
          (pairIPSIncidenceExponent G (fun e => m (.z e))) 1 := by
    simpa [edgePart] using
      (pairIPSEdgeFactor_monomial G (fun e => m (.z e)))
  have hedgeExponent :
      edgeExponent = pairIPSIncidenceExponent G (fun e => m (.z e)) := by
    rw [hedgeMonomial] at hedge
    simpa [MvPolynomial.support_monomial] using hedge
  have hqBound := pairIPS_q_product_support_coordinate_le m v qExponent hq
  have hwBound := pairIPS_w_product_support_coordinate_le m v wExponent hw
  have hcoord :
      exponent v = edgeExponent v + qExponent v + wExponent v := by
    calc
      exponent v = (edgeExponent + restExponent) v :=
        congrArg (fun f : V →₀ ℕ => f v) houterEq.symm
      _ = edgeExponent v + restExponent v := Finsupp.add_apply _ _ _
      _ = edgeExponent v + (qExponent + wExponent) v :=
        congrArg (fun f : V →₀ ℕ => edgeExponent v + f v) hinnerEq.symm
      _ = edgeExponent v + qExponent v + wExponent v := by
        rw [Finsupp.add_apply]
        ac_rfl
  constructor <;> rw [hcoord, hedgeExponent] <;> omega

/-- A nonzero target coefficient after true substitution has a source-support
monomial whose expanded contribution has target exponent between the selected
pair incidence and incidence plus q/W slot exponents. The coefficient
extraction uses `support_mul` to remove the nonzero scalar coefficient. -/
theorem pairIPS_target_coefficient_source_coordinates
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E)
    (p : MvPolynomial (PairIPSVar V E) ℤ)
    (target : V →₀ ℕ) (v : V)
    (hcoeff :
      (MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p).coeff
        target ≠ 0) :
    ∃ m ∈ p.support,
      pairIPSIncidenceExponent G (fun e => m (.z e)) v ≤ target v ∧
        target v ≤
          pairIPSIncidenceExponent G (fun e => m (.z e)) v +
            m (.q v) + 2 * m (.w v) := by
  classical
  obtain ⟨m, hm, hcontribution⟩ :=
    pairIPS_nonzero_coefficient_has_source_support p
      (pairIPSSourceSubst G) target hcoeff
  have hsourceCoeff : MvPolynomial.coeff m p ≠ 0 :=
    (MvPolynomial.mem_support_iff).1 hm
  rw [pairIPSEval_monomial G m (MvPolynomial.coeff m p)] at hcontribution
  have himageCoeff :
      (MvPolynomial.C (MvPolynomial.coeff m p) *
        pairIPSMonomialImage G m).coeff target ≠ 0 := hcontribution
  have himageMem :
      target ∈ (MvPolynomial.C (MvPolynomial.coeff m p) *
        pairIPSMonomialImage G m).support :=
    (MvPolynomial.mem_support_iff).2 himageCoeff
  have hsupportMul :=
    MvPolynomial.support_mul (MvPolynomial.C (MvPolynomial.coeff m p))
      (pairIPSMonomialImage G m) himageMem
  rcases Finset.mem_add.mp hsupportMul with
    ⟨scalarExponent, hscalar, imageExponent, himage, hexponents⟩
  have hscalarZero : scalarExponent = 0 := by
    rw [MvPolynomial.support_C] at hscalar
    simpa [hsourceCoeff] using hscalar
  have htargetImage : imageExponent = target := by
    simpa [hscalarZero] using hexponents
  have hbounds :=
    pairIPSMonomialImage_support_coordinate_bounds G m v imageExponent himage
  rw [htargetImage] at hbounds
  exact ⟨m, hm, hbounds.1, hbounds.2⟩


/-- The total source-slot degree of a monomial is the sum of its Z, q, and W
slot exponents. -/
theorem pairIPS_monomial_degree_decomposition
    {V E : Type*} [Fintype V] [Fintype E]
    (m : PairIPSVar V E →₀ ℕ) :
    m.sum (fun _ exponent => exponent) =
      (∑ e : E, m (.z e)) +
        ∑ v : V, (m (.q v) + m (.w v)) := by
  classical
  have hsum :
      m.sum (fun _ exponent => exponent) =
        ∑ slot : PairIPSVar V E, m slot := by
    simpa using
      (Finsupp.sum_fintype m
        (fun (_ : PairIPSVar V E) (exponent : ℕ) => exponent)
        (by intro slot; rfl))
  calc
    m.sum (fun _ exponent => exponent) =
        ∑ slot : PairIPSVar V E, m slot := hsum
    _ = ∑ slot : V ⊕ (E ⊕ V),
          m ((pairIPSVarEquiv V E).symm slot) := by
            apply Fintype.sum_equiv (pairIPSVarEquiv V E)
            intro slot
            simp
    _ = (∑ e : E, m (.z e)) +
        ∑ v : V, (m (.q v) + m (.w v)) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp [pairIPSVarEquiv]
          rw [Finset.sum_add_distrib]
          ac_rfl

/-- The exponent vector of any contributing source monomial forces its total
source degree to be at least the exact pair-product objective for its fixed Z
multiplicities. -/
theorem pairIPS_monomial_source_degree_lower_bound
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (m : PairIPSVar V E →₀ ℕ)
    (hcapacity : ∀ v,
      pairIPSIncidenceExponent G (fun e => m (.z e)) v ≤ a v)
    (hsource : ∀ v,
      a v ≤ pairIPSIncidenceExponent G (fun e => m (.z e)) v +
        m (.q v) + 2 * m (.w v)) :
    pairIPSSourceDegree G a (fun e => m (.z e)) ≤
      m.sum (fun _ exponent => exponent) := by
  rw [pairIPSSourceDegree_eq_ceil]
  have hlocal (v : V) :
      ((a v -
          pairIPSSelectedDegree G (fun e => m (.z e)) v + 1) / 2) ≤
        m (.q v) + m (.w v) := by
    have hcap := hcapacity v
    have hsrc := hsource v
    rw [pairIPSIncidenceExponent_apply] at hcap
    rw [pairIPSIncidenceExponent_apply] at hsrc
    have hresidual :
        a v - pairIPSSelectedDegree G (fun e => m (.z e)) v ≤
          m (.q v) + 2 * m (.w v) := by omega
    apply (Nat.div_le_iff_le_mul (by omega : 0 < 2)).2
    omega
  have hsum :
      (∑ v : V,
        ((a v -
            pairIPSSelectedDegree G (fun e => m (.z e)) v + 1) / 2)) ≤
        ∑ v : V, (m (.q v) + m (.w v)) := by
    apply Finset.sum_le_sum
    intro v hv
    exact hlocal v
  calc
    (∑ e : E, m (.z e)) +
        ∑ v : V,
          ((a v -
              pairIPSSelectedDegree G (fun e => m (.z e)) v + 1) / 2) ≤
        (∑ e : E, m (.z e)) +
          ∑ v : V, (m (.q v) + m (.w v)) :=
      Nat.add_le_add_left hsum _
    _ = m.sum (fun _ exponent => exponent) :=
      (pairIPS_monomial_degree_decomposition m).symm

/-- Any nonzero target coefficient has one source-support monomial whose
coordinate bounds hold simultaneously at every vertex. -/
theorem pairIPS_target_coefficient_source_coordinates_all
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E)
    (p : MvPolynomial (PairIPSVar V E) ℤ)
    (target : V →₀ ℕ)
    (hcoeff :
      (MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p).coeff
        target ≠ 0) :
    ∃ m ∈ p.support,
      ∀ v,
        pairIPSIncidenceExponent G (fun e => m (.z e)) v ≤ target v ∧
          target v ≤
            pairIPSIncidenceExponent G (fun e => m (.z e)) v +
              m (.q v) + 2 * m (.w v) := by
  classical
  obtain ⟨m, hm, hcontribution⟩ :=
    pairIPS_nonzero_coefficient_has_source_support p
      (pairIPSSourceSubst G) target hcoeff
  have hsourceCoeff : MvPolynomial.coeff m p ≠ 0 :=
    (MvPolynomial.mem_support_iff).1 hm
  rw [pairIPSEval_monomial G m (MvPolynomial.coeff m p)] at hcontribution
  have himageMem :
      target ∈ (MvPolynomial.C (MvPolynomial.coeff m p) *
        pairIPSMonomialImage G m).support :=
    (MvPolynomial.mem_support_iff).2 hcontribution
  have hsupportMul :=
    MvPolynomial.support_mul (MvPolynomial.C (MvPolynomial.coeff m p))
      (pairIPSMonomialImage G m) himageMem
  rcases Finset.mem_add.mp hsupportMul with
    ⟨scalarExponent, hscalar, imageExponent, himage, hexponents⟩
  have hscalarZero : scalarExponent = 0 := by
    rw [MvPolynomial.support_C] at hscalar
    simpa [hsourceCoeff] using hscalar
  have htargetImage : imageExponent = target := by
    simpa [hscalarZero] using hexponents
  have hbounds :
      ∀ v,
        pairIPSIncidenceExponent G (fun e => m (.z e)) v ≤ imageExponent v ∧
          imageExponent v ≤
            pairIPSIncidenceExponent G (fun e => m (.z e)) v +
              m (.q v) + 2 * m (.w v) := by
    intro v
    exact pairIPSMonomialImage_support_coordinate_bounds G m v
      imageExponent himage
  rw [htargetImage] at hbounds
  exact ⟨m, hm, hbounds⟩

/-- A polynomial whose true-slot image has a nonzero target coefficient
contains a source monomial whose degree is at least its corresponding
pair-product objective. -/
theorem pairIPS_actual_source_degree_lower_bound
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E)
    (p : MvPolynomial (PairIPSVar V E) ℤ)
    (target : V →₀ ℕ)
    (hcoeff :
      (MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p).coeff
        target ≠ 0) :
    ∃ m ∈ p.support,
      pairIPSSourceDegree G (fun v => target v)
        (fun e => m (.z e)) ≤ p.totalDegree := by
  obtain ⟨m, hm, hcoord⟩ :=
    pairIPS_target_coefficient_source_coordinates_all G p target hcoeff
  have hcap : ∀ v,
      pairIPSIncidenceExponent G (fun e => m (.z e)) v ≤ target v :=
    fun v => (hcoord v).1
  have hsrc : ∀ v,
      target v ≤ pairIPSIncidenceExponent G (fun e => m (.z e)) v +
        m (.q v) + 2 * m (.w v) :=
    fun v => (hcoord v).2
  have hmonomial := pairIPS_monomial_source_degree_lower_bound
    G (fun v => target v) m hcap hsrc
  exact ⟨m, hm, hmonomial.trans (MvPolynomial.le_totalDegree hm)⟩


/-- A selected edge contributes its two endpoint incidences to the degree
profile used by the pair-product objective. -/
abbrev SelectedIncidences {V E : Type*}
    (_G : PairEdgeSystem V E) (S : Finset E) :=
  {p : E × Bool // p.1 ∈ S}

/-- The vertex owning one oriented endpoint incidence. -/
def PairEdgeSystem.incidenceOwner
    {V E : Type*} (G : PairEdgeSystem V E) (p : E × Bool) : V :=
  if p.2 then G.right p.1 else G.left p.1

/-- The fiber of selected endpoint incidences at a vertex. -/
abbrev SelectedIncidencesAt
    {V E : Type*} (G : PairEdgeSystem V E) (S : Finset E) (v : V) :=
  {p : SelectedIncidences G S // G.incidenceOwner p.1 = v}

/-- Sum of all selected-incidence fibers is equivalent to the selected
incidence type itself. -/
def selectedIncidenceFibersEquiv
    {V E : Type*}
    (G : PairEdgeSystem V E) (S : Finset E) :
    SelectedIncidences G S ≃
      Σ v : V, SelectedIncidencesAt G S v where
  toFun p := ⟨G.incidenceOwner p.1, ⟨p, rfl⟩⟩
  invFun x := x.2.1
  left_inv := by
    intro p
    rfl
  right_inv := by
    rintro ⟨v, ⟨p, hp⟩⟩
    cases hp
    rfl

/-- At a fixed vertex, selected endpoint incidences split into the disjoint
left- and right-endpoint edge families. -/
def selectedIncidencesAtEndpointEquiv
    {V E : Type*} [DecidableEq V]
    (G : PairEdgeSystem V E) (S : Finset E) (v : V) :
    SelectedIncidencesAt G S v ≃
      ({e : E // e ∈ S ∧ G.left e = v} ⊕
        {e : E // e ∈ S ∧ G.right e = v}) where
  toFun p := by
    rcases p with ⟨⟨⟨e, side⟩, heS⟩, hv⟩
    cases side
    · exact Sum.inl ⟨e, heS,
        by simpa [PairEdgeSystem.incidenceOwner] using hv⟩
    · exact Sum.inr ⟨e, heS,
        by simpa [PairEdgeSystem.incidenceOwner] using hv⟩
  invFun
    | Sum.inl e =>
        ⟨⟨(e.1, false), e.2.1⟩,
          by simpa [PairEdgeSystem.incidenceOwner] using e.2.2⟩
    | Sum.inr e =>
        ⟨⟨(e.1, true), e.2.1⟩,
          by simpa [PairEdgeSystem.incidenceOwner] using e.2.2⟩
  left_inv := by
    rintro ⟨⟨⟨e, side⟩, heS⟩, hv⟩
    cases side <;> rfl
  right_inv := by
    rintro (⟨e, heS, hv⟩ | ⟨e, heS, hv⟩) <;> rfl

/-- For a finite type, the cardinality of a predicate subtype is its sum of
indicator values. -/
theorem fintype_card_subtype_eq_sum_ite
    {E : Type*} [Fintype E] (p : E → Prop) [DecidablePred p] :
    Fintype.card {e // p e} =
      ∑ e : E, if p e then 1 else 0 := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The incidence-fiber cardinality is the selected pair-degree for the
indicator multiplicity of an edge subset. -/
theorem selectedIncidencesAt_card_eq_selectedDegree
    {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (S : Finset E) (v : V) :
    Fintype.card (SelectedIncidencesAt G S v) =
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v := by
  classical
  rw [Fintype.card_congr (selectedIncidencesAtEndpointEquiv G S v)]
  rw [Fintype.card_sum]
  rw [fintype_card_subtype_eq_sum_ite,
    fintype_card_subtype_eq_sum_ite]
  rw [pairIPSSelectedDegree]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro e he
    by_cases hS : e ∈ S
    · by_cases hv : v = G.left e
      · have hleft : G.left e = v := hv.symm
        rw [if_pos (And.intro hS hleft), if_pos hv, if_pos hS]
      · have hleft : ¬ G.left e = v := fun h => hv h.symm
        have hconj : ¬ (e ∈ S ∧ G.left e = v) := by
          rintro ⟨_, h⟩
          exact hleft h
        rw [if_neg hconj, if_neg hv]
    · have hconj : ¬ (e ∈ S ∧ G.left e = v) := by
        rintro ⟨heS, _⟩
        exact hS heS
      rw [if_neg hconj]
      by_cases hv : v = G.left e
      · rw [if_pos hv, if_neg hS]
      · rw [if_neg hv]
  · apply Finset.sum_congr rfl
    intro e he
    by_cases hS : e ∈ S
    · by_cases hv : v = G.right e
      · have hright : G.right e = v := hv.symm
        rw [if_pos (And.intro hS hright), if_pos hv, if_pos hS]
      · have hright : ¬ G.right e = v := fun h => hv h.symm
        have hconj : ¬ (e ∈ S ∧ G.right e = v) := by
          rintro ⟨_, h⟩
          exact hright h
        rw [if_neg hconj, if_neg hv]
    · have hconj : ¬ (e ∈ S ∧ G.right e = v) := by
        rintro ⟨heS, _⟩
        exact hS heS
      rw [if_neg hconj]
      by_cases hv : v = G.right e
      · rw [if_pos hv, if_neg hS]
      · rw [if_neg hv]

/-- The handshake identity for any selected edge set, expressed as the sum
of its per-vertex incidence-fiber cardinalities. -/
theorem selected_incidence_handshake
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (S : Finset E) :
    (∑ v : V, Fintype.card (SelectedIncidencesAt G S v)) =
      2 * S.card := by
  classical
  rw [← Fintype.card_sigma]
  rw [← Fintype.card_congr (selectedIncidenceFibersEquiv G S)]
  have edgeSideEquiv : SelectedIncidences G S ≃ {e : E // e ∈ S} × Bool :=
    { toFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := by
        rintro ⟨⟨e, side⟩, he⟩
        rfl
      right_inv := by
        rintro ⟨⟨e, he⟩, side⟩
        rfl }
  rw [Fintype.card_congr edgeSideEquiv]
  simp
  omega


/-- If each selected-incidence fiber fits its local capacity, choose all
vertex-local injections simultaneously. This is the endpoint-slot allocation
needed before constructing the selected port-capacity pairs. -/
noncomputable def selectedIncidenceSlotFamily
    {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (S : Finset E) (capacity : V → ℕ)
    (hbound : ∀ v, Fintype.card (SelectedIncidencesAt G S v) ≤ capacity v) :
    ∀ v, SelectedIncidencesAt G S v ↪ Fin (capacity v) :=
  fun v =>
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa using hbound v))


/-- Source-level form of the empty-choice repair: from any nonempty simple
pair family and positive target exponents, one edge with multiplicity one or
two yields a nonempty feasible choice with residual-odd cost no greater than
the empty choice. -/
theorem nonempty_pair_system_empty_choice_repair
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) :
    ∃ e : E, ∃ k : ℕ,
      0 < k ∧ k ≤ a (G.left e) ∧ k ≤ a (G.right e) ∧
        (∑ v : V,
          (a v -
            (if v = G.left e ∨ v = G.right e then k else 0)) % 2) ≤
          (∑ v : V, a v % 2) := by
  classical
  obtain ⟨e⟩ := hne
  obtain ⟨k, hkpos, hkle, hkre, hcost⟩ :=
    nonempty_pair_empty_choice_repair Finset.univ a
      (G.left e) (G.right e) (Finset.mem_univ _) (Finset.mem_univ _)
      (G.endpoints_ne e) (hpositive _) (hpositive _)
  exact ⟨e, k, hkpos, hkle, hkre, hcost⟩


/-- Feasible pair multiplicities: all vertex incidence degrees fit the target
and at least one pair slot is selected. -/
def pairIPSFeasibleBeta
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (a : V → ℕ) :=
  {beta : E → ℕ //
    (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      ∃ e, beta e ≠ 0}

/-- Every feasible pair-multiplicity vector is bounded coordinatewise by the
finite total target, hence the type of feasible choices is finite. -/
theorem pairIPS_feasible_beta_finite
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (a : V → ℕ) :
    Finite (pairIPSFeasibleBeta G a) := by
  classical
  let bound : ℕ := ∑ v : V, a v
  have hcoord (beta : pairIPSFeasibleBeta G a) (e : E) :
      beta.1 e ≤ bound := by
    have hleft : beta.1 e ≤ pairIPSSelectedDegree G beta.1 (G.left e) := by
      unfold pairIPSSelectedDegree
      have hsum :
          beta.1 e ≤
            ∑ f : E, if G.left e = G.left f then beta.1 f else 0 := by
        calc
          beta.1 e =
              (if G.left e = G.left e then beta.1 e else 0) := by simp
          _ ≤ ∑ f : E,
              if G.left e = G.left f then beta.1 f else 0 := by
                have h := Finset.single_le_sum
                  (s := (Finset.univ : Finset E))
                  (f := fun f =>
                    if G.left e = G.left f then beta.1 f else 0)
                  (by
                    intro f hf
                    split_ifs <;> exact Nat.zero_le _)
                  (Finset.mem_univ e)
                simpa using h
      omega
    have hcapacity := beta.2.1 (G.left e)
    have hsum : a (G.left e) ≤ bound := by
      unfold bound
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (G.left e))
    exact le_trans hleft (le_trans hcapacity hsum)
  let encode : pairIPSFeasibleBeta G a → (E → Fin (bound + 1)) :=
    fun beta e => ⟨beta.1 e, Nat.lt_succ_of_le (hcoord beta e)⟩
  exact Finite.of_injective encode (by
    intro beta₁ beta₂ heq
    apply Subtype.ext
    funext e
    exact congrArg Fin.val (congrFun heq e))


/-- The incidence degree of a single selected edge is `k` at its two distinct
endpoints and zero elsewhere. -/
theorem pairIPS_single_edge_degree
    {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (e : E) (k : ℕ) (v : V) :
    pairIPSSelectedDegree G (fun f => if f = e then k else 0) v =
      (if v = G.left e ∨ v = G.right e then k else 0) := by
  classical
  rw [pairIPSSelectedDegree]
  have hleft :
      (∑ f : E, if v = G.left f then
        (if f = e then k else 0) else 0) =
        (if v = G.left e then k else 0) := by
    simpa using
      (Finset.sum_eq_single (s := Finset.univ)
        (f := fun f : E =>
          if v = G.left f then (if f = e then k else 0) else 0) e
        (fun f hf hfe => by simp [hfe])
        (by simp))
  have hright :
      (∑ f : E, if v = G.right f then
        (if f = e then k else 0) else 0) =
        (if v = G.right e then k else 0) := by
    simpa using
      (Finset.sum_eq_single (s := Finset.univ)
        (f := fun f : E =>
          if v = G.right f then (if f = e then k else 0) else 0) e
        (fun f hf hfe => by simp [hfe])
        (by simp))
  rw [hleft, hright]
  by_cases hleftEq : v = G.left e
  · subst v
    simp [G.endpoints_ne e]
  · by_cases hrightEq : v = G.right e
    · subst v
      simp [G.endpoints_ne e, hleftEq]
    · simp [hleftEq, hrightEq]

/-- A nonempty pair family with positive target exponents has a nonzero
feasible multiplicity vector whose source objective is no larger than the
empty choice. -/
theorem pairIPS_empty_objective_repair
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) :
    ∃ beta : E → ℕ,
      (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      pairIPSSourceDegree G a beta ≤
        pairIPSSourceDegree G a (fun _ => 0) := by
  classical
  obtain ⟨e, k, hk, hkle, hkre, hparity⟩ :=
    nonempty_pair_system_empty_choice_repair G a hne hpositive
  let beta : E → ℕ := fun f => if f = e then k else 0
  have hcapacity : ∀ v, pairIPSSelectedDegree G beta v ≤ a v := by
    intro v
    rw [pairIPS_single_edge_degree G e k v]
    by_cases hv : v = G.left e ∨ v = G.right e
    · rcases hv with hleft | hright
      · subst v
        simpa [G.endpoints_ne e] using hkle
      · subst v
        simpa [G.endpoints_ne e] using hkre
    · simp [hv]
  have hnonzero : ∃ f, beta f ≠ 0 := by
    exact ⟨e, by simp [beta, hk.ne']⟩
  have hparity' :
      (∑ v : V,
        (a v - pairIPSSelectedDegree G beta v) % 2) ≤
        ∑ v : V, a v % 2 := by
    simpa [beta, pairIPS_single_edge_degree G e k] using hparity
  have hzeroCapacity :
      ∀ v, pairIPSSelectedDegree G (fun _ => 0) v ≤ a v := by
    intro v
    simp [pairIPSSelectedDegree]
  have hzeroParity :
      (∑ v : V,
        (a v - pairIPSSelectedDegree G (fun _ => 0) v) % 2) =
        ∑ v : V, a v % 2 := by
    simp [pairIPSSelectedDegree]
  have htwice :
      2 * pairIPSSourceDegree G a beta ≤
        2 * pairIPSSourceDegree G a (fun _ => 0) := by
    rw [pairIPS_objective_twice G a beta hcapacity,
      pairIPS_objective_twice G a (fun _ => 0) hzeroCapacity,
      hzeroParity]
    omega
  exact ⟨beta, hcapacity, hnonzero, by omega⟩


/-- The finite objective set consists of the exact source-degree objective of
each nonempty feasible pair-multiplicity vector. -/
noncomputable def pairIPSFeasibleObjectiveSet
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) : Finset ℕ := by
  classical
  letI : Finite (pairIPSFeasibleBeta G a) :=
    pairIPS_feasible_beta_finite G a
  letI : Fintype (pairIPSFeasibleBeta G a) :=
    Fintype.ofFinite (pairIPSFeasibleBeta G a)
  exact Finset.univ.image
    (fun beta : pairIPSFeasibleBeta G a =>
      pairIPSSourceDegree G a beta.1)

/-- The least feasible source objective; existence follows from a nonempty
edge system and positive target exponents, which allow selecting one copy of
an edge. -/
noncomputable def pairIPSOptimalSourceDegree
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) : ℕ := by
  classical
  letI : Finite (pairIPSFeasibleBeta G a) :=
    pairIPS_feasible_beta_finite G a
  letI : Fintype (pairIPSFeasibleBeta G a) :=
    Fintype.ofFinite (pairIPSFeasibleBeta G a)
  let objectives := pairIPSFeasibleObjectiveSet G a
  have hnonempty : objectives.Nonempty := by
    obtain ⟨e, k, hk, hkle, hkre, _⟩ :=
      nonempty_pair_system_empty_choice_repair G a hne hpositive
    let beta : E → ℕ := fun f => if f = e then k else 0
    have hbeta :
        (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
          ∃ e, beta e ≠ 0 := by
      constructor
      · intro v
        rw [pairIPS_single_edge_degree G e k v]
        by_cases hv : v = G.left e ∨ v = G.right e
        · rcases hv with hleft | hright
          · subst v
            simpa [G.endpoints_ne e] using hkle
          · subst v
            simpa [G.endpoints_ne e] using hkre
        · simp [hv]
      · refine ⟨e, ?_⟩
        simp [beta, hk.ne']
    refine ⟨pairIPSSourceDegree G a beta, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨beta, hbeta⟩, Finset.mem_univ _, rfl⟩
  exact objectives.min' hnonempty

/-- A finite minimum of feasible source objectives is attained by an actual
nonzero feasible multiplicity vector. -/
theorem pairIPSOptimalSourceBeta_attained
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) :
    ∃ beta : E → ℕ,
      (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      pairIPSSourceDegree G a beta =
        pairIPSOptimalSourceDegree G a hne hpositive := by
  classical
  letI : Finite (pairIPSFeasibleBeta G a) :=
    pairIPS_feasible_beta_finite G a
  letI : Fintype (pairIPSFeasibleBeta G a) :=
    Fintype.ofFinite (pairIPSFeasibleBeta G a)
  let objectives := pairIPSFeasibleObjectiveSet G a
  have hnonempty : objectives.Nonempty := by
    obtain ⟨e, k, hk, hkle, hkre, _⟩ :=
      nonempty_pair_system_empty_choice_repair G a hne hpositive
    let beta : E → ℕ := fun f => if f = e then k else 0
    have hbeta :
        (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
          ∃ e, beta e ≠ 0 := by
      constructor
      · intro v
        rw [pairIPS_single_edge_degree G e k v]
        by_cases hv : v = G.left e ∨ v = G.right e
        · rcases hv with hleft | hright
          · subst v
            simpa [G.endpoints_ne e] using hkle
          · subst v
            simpa [G.endpoints_ne e] using hkre
        · simp [hv]
      · exact ⟨e, by simp [beta, hk.ne']⟩
    refine ⟨pairIPSSourceDegree G a beta, ?_⟩
    exact Finset.mem_image.mpr
      ⟨⟨beta, hbeta⟩, Finset.mem_univ _, rfl⟩
  have hminmem : objectives.min' hnonempty ∈ objectives :=
    Finset.min'_mem objectives hnonempty
  unfold pairIPSFeasibleObjectiveSet at hminmem
  rcases Finset.mem_image.mp hminmem with ⟨b, hb, hvalue⟩
  refine ⟨b.1, b.2.1, b.2.2, ?_⟩
  have hopt :
      pairIPSOptimalSourceDegree G a hne hpositive =
        objectives.min' hnonempty := by
    rfl
  rw [hopt]
  exact hvalue
/-- A least feasible objective is realized by an explicit polynomial source
certificate with zero evaluation and the required target evaluation. -/
theorem pairIPSOptimalCertificate_exists
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) :
    ∃ beta : E → ℕ,
      (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      (pairIPSCert G a beta).totalDegree ≤
        pairIPSOptimalSourceDegree G a hne hpositive ∧
      MvPolynomial.eval₂ MvPolynomial.C
        (fun slot =>
          match slot with
          | .q v => MvPolynomial.X v
          | .z _ => 0
          | .w _ => 0)
        (pairIPSCert G a beta) = 0 ∧
      MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
        (pairIPSCert G a beta) =
          ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v := by
  obtain ⟨beta, hcap, hnonzero, hoptimal⟩ :=
    pairIPSOptimalSourceBeta_attained G a hne hpositive
  refine ⟨beta, hcap, hnonzero, ?_, ?_, ?_⟩
  · exact (pairIPSCert_totalDegree_le G a beta).trans_eq hoptimal
  · exact pairIPSCert_zero_eval G a beta hnonzero
  · exact pairIPSCert_source_eval G a beta hcap
/-- Any feasible nonempty multiplicity vector has objective at least the
minimum over the finite feasible family. -/
theorem pairIPSOptimalSourceDegree_le_feasible
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v)
    (beta : E → ℕ)
    (hcapacity : ∀ v, pairIPSSelectedDegree G beta v ≤ a v)
    (hnonzero : ∃ e, beta e ≠ 0) :
    pairIPSOptimalSourceDegree G a hne hpositive ≤
      pairIPSSourceDegree G a beta := by
  classical
  letI : Finite (pairIPSFeasibleBeta G a) :=
    pairIPS_feasible_beta_finite G a
  letI : Fintype (pairIPSFeasibleBeta G a) :=
    Fintype.ofFinite (pairIPSFeasibleBeta G a)
  let b : pairIPSFeasibleBeta G a := ⟨beta, hcapacity, hnonzero⟩
  let objectives := pairIPSFeasibleObjectiveSet G a
  have hmem : pairIPSSourceDegree G a beta ∈ objectives := by
    unfold objectives pairIPSFeasibleObjectiveSet
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hnonempty : objectives.Nonempty :=
    ⟨pairIPSSourceDegree G a beta, hmem⟩
  have hmin :
      objectives.min' hnonempty ≤ pairIPSSourceDegree G a beta :=
    Finset.min'_le objectives _ hmem
  simpa [pairIPSOptimalSourceDegree] using hmin

/-- Every actual source polynomial evaluating to the target monomial has
degree at least the least feasible nonzero pair objective. The empty Z-vector
case is repaired by a nonempty feasible choice without increasing objective. -/
theorem pairIPSOptimalSourceDegree_le_actual
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v)
    (p : MvPolynomial (PairIPSVar V E) ℤ)
    (heval :
      MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p =
        ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v) :
    pairIPSOptimalSourceDegree G a hne hpositive ≤ p.totalDegree := by
  classical
  let target := pairIPSTargetExponent a
  have htarget (v : V) : target v = a v :=
    pairIPSTargetExponent_apply a v
  have hmonomial :
      MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p =
        MvPolynomial.monomial target (1 : ℤ) := by
    calc
      _ = ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v := heval
      _ = MvPolynomial.monomial target (1 : ℤ) := by
        simpa [target] using (pairIPSTargetMonomial_eq a).symm
  have hcoeff :
      (MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p).coeff
        target ≠ 0 := by
    rw [hmonomial]
    simp [target]
  obtain ⟨m, hm, hcoord⟩ :=
    pairIPS_target_coefficient_source_coordinates_all G p target hcoeff
  let beta : E → ℕ := fun e => m (.z e)
  have hcapacityExp : ∀ v, pairIPSIncidenceExponent G beta v ≤ a v := by
    intro v
    calc
      pairIPSIncidenceExponent G beta v ≤ target v := (hcoord v).1
      _ = a v := htarget v
  have hcapacity : ∀ v, pairIPSSelectedDegree G beta v ≤ a v := by
    intro v
    calc
      pairIPSSelectedDegree G beta v =
          pairIPSIncidenceExponent G beta v :=
        (pairIPSIncidenceExponent_apply G beta v).symm
      _ ≤ a v := hcapacityExp v
  have hsource : ∀ v,
      a v ≤ pairIPSIncidenceExponent G beta v +
        m (.q v) + 2 * m (.w v) := by
    intro v
    calc
      a v = target v := (htarget v).symm
      _ ≤ pairIPSIncidenceExponent G beta v +
        m (.q v) + 2 * m (.w v) := (hcoord v).2
  have hdegree :
      pairIPSSourceDegree G a beta ≤ p.totalDegree :=
    (pairIPS_monomial_source_degree_lower_bound G a m hcapacityExp hsource).trans
      (MvPolynomial.le_totalDegree hm)
  by_cases hnonzero : ∃ e, beta e ≠ 0
  · exact (pairIPSOptimalSourceDegree_le_feasible G a hne hpositive
      beta hcapacity hnonzero).trans hdegree
  · have hzero : beta = fun _ => 0 := by
      funext e
      by_contra he
      exact hnonzero ⟨e, he⟩
    obtain ⟨beta', hcapacity', hnonzero', hcost'⟩ :=
      pairIPS_empty_objective_repair G a hne hpositive
    have hcost : pairIPSSourceDegree G a beta' ≤
        pairIPSSourceDegree G a beta := by
      rw [hzero]
      exact hcost'
    exact (pairIPSOptimalSourceDegree_le_feasible G a hne hpositive
      beta' hcapacity' hnonzero').trans (hcost.trans hdegree)

/-- The finite feasible-pair optimum is exactly the minimum total degree of
an actual source polynomial with zero-slot evaluation zero and true-slot
evaluation equal to the target monomial. -/
theorem pairIPSOptimalCertificate_exact_degree
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) :
    ∃ beta : E → ℕ,
      (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      MvPolynomial.eval₂ MvPolynomial.C
        (fun slot =>
          match slot with
          | .q v => MvPolynomial.X v
          | .z _ => 0
          | .w _ => 0)
        (pairIPSCert G a beta) = 0 ∧
      MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G)
        (pairIPSCert G a beta) =
          ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v ∧
      (pairIPSCert G a beta).totalDegree =
        pairIPSOptimalSourceDegree G a hne hpositive := by
  obtain ⟨beta, hcapacity, hnonzero, hupper, hzero, heval⟩ :=
    pairIPSOptimalCertificate_exists G a hne hpositive
  have hlower :=
    pairIPSOptimalSourceDegree_le_actual G a hne hpositive
      (pairIPSCert G a beta) heval
  refine ⟨beta, hcapacity, hnonzero, hzero, heval, ?_⟩
  exact Nat.le_antisymm hupper hlower


/-- Local gadget vertices: `capacity` vertices provide incidence ports, while
`phantom` vertices enforce the parity of the unused exponent without
providing incidence capacity. -/
inductive GadgetLocal (V : Type*) (a degree : V → ℕ)
    | capacity (v : V) (i : Fin (min (a v) (degree v)))
    | phantom (v : V) (i : Fin ((a v - min (a v) (degree v)) % 2))
    deriving DecidableEq

def GadgetLocal.owner {V : Type*} {a degree : V → ℕ} :
    GadgetLocal V a degree → V
  | .capacity v _ => v
  | .phantom v _ => v
theorem GadgetLocal.capacity_cast
    {V : Type*} {a degree : V → ℕ} {v w : V}
    (h : v = w) (i : Fin (min (a v) (degree v))) :
    GadgetLocal.capacity v i =
      GadgetLocal.capacity w
        (Fin.cast (congrArg (fun z => min (a z) (degree z)) h) i) := by
  cases h
  rfl



/-- The local vertices owned by `v` are exactly its capacity slots and its
possible parity phantom. -/
def GadgetLocal.fiberEquiv
    {V : Type*} {a degree : V → ℕ} (v : V) :
    {x : GadgetLocal V a degree // x.owner = v} ≃
      Fin (min (a v) (degree v)) ⊕
        Fin ((a v - min (a v) (degree v)) % 2) where
  toFun
    | ⟨.capacity w i, h⟩ =>
        Sum.inl (Fin.cast (congrArg (fun z => min (a z) (degree z)) h) i)
    | ⟨.phantom w i, h⟩ =>
        Sum.inr (Fin.cast
          (congrArg (fun z => (a z - min (a z) (degree z)) % 2) h) i)
  invFun
    | Sum.inl i => ⟨.capacity v i, rfl⟩
    | Sum.inr i => ⟨.phantom v i, rfl⟩
  left_inv := by
    rintro ⟨x, hx⟩
    cases x with
    | capacity w i =>
        change w = v at hx
        subst v
        rfl
    | phantom w i =>
        change w = v at hx
        subst v
        rfl
  right_inv := by
    intro x
    cases x with
    | inl i => rfl
    | inr i => rfl



theorem GadgetLocal.fiber_card
    {V : Type*} [Fintype V] {a degree : V → ℕ} (v : V)
    [Fintype {x : GadgetLocal V a degree // x.owner = v}] :
    Fintype.card {x : GadgetLocal V a degree // x.owner = v} =
      min (a v) (degree v) +
        (a v - min (a v) (degree v)) % 2 := by
  rw [Fintype.card_congr (GadgetLocal.fiberEquiv (a := a) (degree := degree) v)]
  simp

/-- The port, local, and token vertex tags of the weighted pair gadget.
`extra` is the (zero-or-one) optional global token count. -/
inductive GadgetVertex (V E : Type*) (a degree : V → ℕ) (extra : ℕ)
    | port (e : E) (side : Bool)
    | local (x : GadgetLocal V a degree)
    | token (x : V ⊕ Fin extra)
    deriving DecidableEq

/-- One orientation of each gadget edge. Symmetrizing this relation below
defines the undirected graph. -/
inductive GadgetEdgeForward
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) :
    GadgetVertex V E a degree extra → GadgetVertex V E a degree extra → Prop
    | portPair (e : E) :
        GadgetEdgeForward G (.port e false) (.port e true)
    | leftCapacity (e : E) (i : Fin (min (a (G.left e)) (degree (G.left e)))) :
        GadgetEdgeForward G (.port e false)
          (.local (.capacity (G.left e) i))
    | rightCapacity (e : E) (i : Fin (min (a (G.right e)) (degree (G.right e)))) :
        GadgetEdgeForward G (.port e true)
          (.local (.capacity (G.right e) i))
    | localPair (x y : GadgetLocal V a degree)
        (howner : x.owner = y.owner) (hne : x ≠ y) :
        GadgetEdgeForward G (.local x) (.local y)
    | localToken (x : GadgetLocal V a degree) :
        GadgetEdgeForward G (.local x) (.token (.inl x.owner))
    | tokenPair (x y : V ⊕ Fin extra) (hne : x ≠ y) :
        GadgetEdgeForward G (.token x) (.token y)

/-- Undirected adjacency in the pair gadget. -/
def GadgetAdj
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (x y : GadgetVertex V E a degree extra) : Prop :=
  GadgetEdgeForward G x y ∨ GadgetEdgeForward G y x
/-- Weight one is assigned precisely to local-token edges; every other gadget
edge has weight zero. -/
def GadgetWeight
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ} :
    GadgetVertex V E a degree extra → GadgetVertex V E a degree extra → ℕ
  | .local x, .token (.inl v) =>
      if x.owner = v then 1 else 0
  | .token (.inl v), .local x =>
      if x.owner = v then 1 else 0
  | _, _ => 0
/-- Degree of a vertex in the finite edge system, counting each edge once.
`endpoints_ne` ensures this agrees with the number of incident pair slots. -/
def PairEdgeSystem.degree
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.left e = v ∨ G.right e = v).card
/-- The number of oriented endpoint incidences at a vertex is bounded by
the number of incident pair slots. Simplicity of each pair (`endpoints_ne`)
ensures that an edge contributes at most one incidence at a fixed vertex. -/
theorem selectedIncidencesAt_card_le_degree
    {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (S : Finset E) (v : V) :
    Fintype.card (SelectedIncidencesAt G S v) ≤ G.degree v := by
  classical
  let IncidentEdge := {e : E // G.left e = v ∨ G.right e = v}
  have hcard : Fintype.card IncidentEdge = G.degree v := by
    rw [Fintype.card_subtype]
    rfl
  let forget : SelectedIncidencesAt G S v → IncidentEdge :=
    fun p =>
      ⟨p.1.1.1, by
        by_cases hside : p.1.1.2
        · exact Or.inr (by
            simpa [PairEdgeSystem.incidenceOwner, hside] using p.2)
        · exact Or.inl (by
            simpa [PairEdgeSystem.incidenceOwner, hside] using p.2)⟩
  have hinj : Function.Injective forget := by
    intro p q hpq
    rcases p with ⟨⟨⟨e, b⟩, heS⟩, hpv⟩
    rcases q with ⟨⟨⟨f, c⟩, hfS⟩, hqv⟩
    have hef : e = f := congrArg Subtype.val hpq
    subst f
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · simp [PairEdgeSystem.incidenceOwner] at hpv hqv
        exact False.elim (G.endpoints_ne e (hpv.trans hqv.symm))
      · simp [PairEdgeSystem.incidenceOwner] at hpv hqv
        exact False.elim (G.endpoints_ne e (hqv.trans hpv.symm))
      · rfl
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl hbc
  calc
    Fintype.card (SelectedIncidencesAt G S v) ≤ Fintype.card IncidentEdge :=
      Fintype.card_le_of_injective forget hinj
    _ = G.degree v := hcard


/-- The parity-correcting global token count from the source construction. -/
def optionalTokenCount
    {V : Type*} [Fintype V] (a : V → ℕ) : ℕ :=
  (Fintype.card V + ∑ v, a v) % 2

/-- Actual gadget vertex family with graph degrees as capacities and the
specified parity-correcting extra token. -/
abbrev P06GadgetVertex
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (a : V → ℕ) :=
  GadgetVertex V E a (G.degree) (optionalTokenCount a)

/-- The actual source-record gadget adjacency and weight. -/
abbrev P06GadgetAdj
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (x y : P06GadgetVertex G a) : Prop :=
  GadgetAdj G x y

abbrev P06GadgetWeight
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) (a : V → ℕ)
    (x y : P06GadgetVertex G a) : ℕ :=
  GadgetWeight x y
/-- The local gadget vertex type is a dependent sum of capacity and phantom
slots, making its finite size explicit. -/
def GadgetLocal.sigmaEquiv
    {V : Type*} (a degree : V → ℕ) :
    GadgetLocal V a degree ≃
      Σ v : V, Fin (min (a v) (degree v)) ⊕
        Fin ((a v - min (a v) (degree v)) % 2) where
  toFun
    | .capacity v i => ⟨v, Sum.inl i⟩
    | .phantom v i => ⟨v, Sum.inr i⟩
  invFun
    | ⟨v, Sum.inl i⟩ => .capacity v i
    | ⟨v, Sum.inr i⟩ => .phantom v i
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    rintro ⟨v, i | i⟩ <;> rfl

noncomputable instance gadgetLocalFintype
    {V : Type*} [Fintype V] (a degree : V → ℕ) :
    Fintype (GadgetLocal V a degree) :=
  Fintype.ofEquiv
    (Σ v : V, Fin (min (a v) (degree v)) ⊕
      Fin ((a v - min (a v) (degree v)) % 2))
    (GadgetLocal.sigmaEquiv a degree).symm
/-- Allocate to every selected incidence a distinct local capacity vertex.
The bound follows from the exact incidence-fiber count and the pair-slot
capacity constraint. -/
noncomputable def pairSelectedSlotFamily
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    ∀ v, SelectedIncidencesAt G S v ↪
      Fin (min (a v) (G.degree v)) :=
  selectedIncidenceSlotFamily G S
    (fun v => min (a v) (G.degree v)) (by
      intro v
      apply Nat.le_min.mpr
      constructor
      · rw [selectedIncidencesAt_card_eq_selectedDegree]
        exact hselected v
      · exact selectedIncidencesAt_card_le_degree G S v)

/-- Local capacity vertices already used by the selected endpoint incidences
at one owner. -/
noncomputable def pairSelectedLocalsAt
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) : Finset (GadgetLocal V a G.degree) :=
  Finset.univ.image fun p : SelectedIncidencesAt G S v =>
    GadgetLocal.capacity v ((pairSelectedSlotFamily G a S hselected v) p)

/-- Cardinality of the capacity vertices assigned at an owner is exactly the
number of selected incidences there. -/
theorem pairSelectedLocalsAt_card
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) :
    (pairSelectedLocalsAt G a S hselected v).card =
      Fintype.card (SelectedIncidencesAt G S v) := by
  classical
  unfold pairSelectedLocalsAt
  rw [Finset.card_image_of_injective Finset.univ]
  · simp
  · intro p q hpq
    exact (pairSelectedSlotFamily G a S hselected v).injective
      (eq_of_heq (GadgetLocal.capacity.inj hpq).2)

/-- The local vertices owned by one graph vertex. -/
noncomputable def gadgetLocalOwnedAt
    {V : Type*} [Fintype V] [DecidableEq V]
    (a degree : V → ℕ) (v : V) : Finset (GadgetLocal V a degree) :=
  Finset.univ.filter fun x => x.owner = v

/-- All unassigned local vertices at an owner, including the parity phantom. -/
noncomputable def pairLocalRemainderAt
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) : Finset (GadgetLocal V a G.degree) :=
  gadgetLocalOwnedAt a G.degree v \ pairSelectedLocalsAt G a S hselected v

theorem pairSelectedLocalsAt_subset_owned
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) :
    pairSelectedLocalsAt G a S hselected v ⊆ gadgetLocalOwnedAt a G.degree v := by
  classical
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
  simp only [gadgetLocalOwnedAt, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem pairLocalRemainderAt_subset_owned
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) :
    pairLocalRemainderAt G a S hselected v ⊆ gadgetLocalOwnedAt a G.degree v := by
  intro x hx
  exact (Finset.mem_sdiff.mp hx).1

/-- Owners whose residual local clique has odd cardinality; each consumes
its unique owner token in the forward construction. -/
noncomputable def pairOddOwnerSet
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    Finset V :=
  Finset.univ.filter fun v =>
    (pairLocalRemainderAt G a S hselected v).card % 2 = 1

noncomputable def pairUsedLocalTokens
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    Finset (V ⊕ Fin (optionalTokenCount a)) :=
  (pairOddOwnerSet G a S hselected).image Sum.inl

noncomputable def pairRemainingTokens
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    Finset (V ⊕ Fin (optionalTokenCount a)) :=
  Finset.univ \ pairUsedLocalTokens G a S hselected

/-- The parity-correcting global token count from the source construction. -/
theorem pairLocalRemainderAt_card
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) :
    (pairLocalRemainderAt G a S hselected v).card =
      min (a v) (G.degree v) +
        (a v - min (a v) (G.degree v)) % 2 -
          pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v := by
  classical
  have howned :
      (gadgetLocalOwnedAt a G.degree v).card =
        min (a v) (G.degree v) +
          (a v - min (a v) (G.degree v)) % 2 := by
    unfold gadgetLocalOwnedAt
    rw [← Fintype.card_subtype]
    exact GadgetLocal.fiber_card (a := a) (degree := G.degree) v
  have hassigned :
      (pairSelectedLocalsAt G a S hselected v).card =
        pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v := by
    rw [pairSelectedLocalsAt_card, selectedIncidencesAt_card_eq_selectedDegree]
  rw [pairLocalRemainderAt, Finset.card_sdiff_of_subset
    (pairSelectedLocalsAt_subset_owned G a S hselected v), howned, hassigned]

theorem pairLocalRemainderAt_parity
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) :
    (pairLocalRemainderAt G a S hselected v).card % 2 =
      (a v -
        pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) % 2 := by
  have hcapacity :
      Fintype.card (SelectedIncidencesAt G S v) ≤ min (a v) (G.degree v) := by
    apply Nat.le_min.mpr
    constructor
    · rw [selectedIncidencesAt_card_eq_selectedDegree]
      exact hselected v
    · exact selectedIncidencesAt_card_le_degree G S v
  have hselectedCount :
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤
        min (a v) (G.degree v) := by
    rw [← selectedIncidencesAt_card_eq_selectedDegree]
    exact hcapacity
  have hsplit :
      min (a v) (G.degree v) +
          (a v - min (a v) (G.degree v)) % 2 -
            pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v =
        min (a v) (G.degree v) -
            pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v +
          (a v - min (a v) (G.degree v)) % 2 := by
    omega
  rw [pairLocalRemainderAt_card, hsplit]
  exact unmatched_local_parity (a v) (G.degree v)
    (pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v)
    hselectedCount

theorem pairUsedLocalTokens_card
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    (pairUsedLocalTokens G a S hselected).card =
      ∑ v : V,
        (a v -
          pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) % 2 := by
  classical
  unfold pairUsedLocalTokens
  rw [Finset.card_image_of_injective _ Sum.inl_injective]
  have hfilter :
      (pairOddOwnerSet G a S hselected).card =
        Fintype.card {v : V //
          (pairLocalRemainderAt G a S hselected v).card % 2 = 1} := by
    unfold pairOddOwnerSet
    rw [Fintype.card_subtype]
  rw [hfilter, fintype_card_subtype_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro v hv
  have hpar := pairLocalRemainderAt_parity G a S hselected v
  have hmod := Nat.mod_lt
    (pairLocalRemainderAt G a S hselected v).card (by decide : 0 < 2)
  have hres := Nat.mod_lt
    (a v - pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v)
    (by decide : 0 < 2)
  by_cases hodd : (pairLocalRemainderAt G a S hselected v).card % 2 = 1
  · have hresOdd :
      (a v - pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) % 2 = 1 := by
        omega
    simp [hodd, hresOdd]
  · have hremEven :
      (pairLocalRemainderAt G a S hselected v).card % 2 = 0 := by
        omega
    have hresEven :
      (a v - pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) % 2 = 0 := by
        omega
    simp [hodd, hresEven]

theorem pairRemainingTokens_even
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    (pairRemainingTokens G a S hselected).card % 2 = 0 := by
  classical
  have hhandshake :
      (∑ v : V,
        pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) =
        2 * S.card := by
    calc
      _ = ∑ v : V, Fintype.card (SelectedIncidencesAt G S v) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [selectedIncidencesAt_card_eq_selectedDegree]
      _ = 2 * S.card := selected_incidence_handshake G S
  have heven := remaining_tokens_even Finset.univ
    a (fun v => pairIPSSelectedDegree G
      (fun e => if e ∈ S then 1 else 0) v) S.card
    (by intro v hv; exact hselected v) (by simpa using hhandshake)
  rw [pairRemainingTokens,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  rw [Finset.card_univ, pairUsedLocalTokens_card, optionalTokenCount]
  simpa using heven

/-- The local leftovers at an owner, augmented by its owner token exactly
when their cardinality is odd. This support is always even-sized. -/
noncomputable def pairLocalBlockSupport
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) : Finset (P06GadgetVertex G a) :=
  (pairLocalRemainderAt G a S hselected v).image GadgetVertex.local ∪
    (if (pairLocalRemainderAt G a S hselected v).card % 2 = 1 then
      {GadgetVertex.token (.inl v)} else ∅)

theorem pairLocalBlockSupport_even
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) :
    (pairLocalBlockSupport G a S hselected v).card % 2 = 0 := by
  classical
  let r := pairLocalRemainderAt G a S hselected v
  have hdisj :
      Disjoint
        (r.image (fun x => (GadgetVertex.local x : P06GadgetVertex G a)))
        (if r.card % 2 = 1 then
          {(GadgetVertex.token (.inl v) : P06GadgetVertex G a)} else ∅) := by
    by_cases hodd : r.card % 2 = 1
    · rw [if_pos hodd]
      apply Finset.disjoint_left.mpr
      intro x hx hxt
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      simp at hxt
    · rw [if_neg hodd]
      simp
  have hcard :
      (pairLocalBlockSupport G a S hselected v).card =
        r.card + (if r.card % 2 = 1 then 1 else 0) := by
    unfold pairLocalBlockSupport
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _
        (fun x y h => GadgetVertex.local.inj h)]
    by_cases hodd : r.card % 2 = 1 <;> simp [hodd]
  by_cases hodd : r.card % 2 = 1
  · rw [hcard, if_pos hodd]
    omega
  · have hremEven : r.card % 2 = 0 := by
      have hmod := Nat.mod_lt r.card (by decide : 0 < 2)
      omega
    rw [hcard, if_neg hodd]
    omega

theorem pairLocalBlockSupport_clique
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {a : V → ℕ} (G : PairEdgeSystem V E) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)
    (v : V) (x y : P06GadgetVertex G a)
    (hx : x ∈ pairLocalBlockSupport G a S hselected v)
    (hy : y ∈ pairLocalBlockSupport G a S hselected v)
    (hne : x ≠ y) :
    GadgetAdj G x y := by
  classical
  have hremOwner (z : GadgetLocal V a G.degree)
      (hz : z ∈ pairLocalRemainderAt G a S hselected v) : z.owner = v := by
    have hz' := pairLocalRemainderAt_subset_owned G a S hselected v hz
    simpa [gadgetLocalOwnedAt] using hz'
  rcases Finset.mem_union.mp hx with hxLocal | hxToken
  · rcases Finset.mem_image.mp hxLocal with ⟨xlocal, hxrem, rfl⟩
    rcases Finset.mem_union.mp hy with hyLocal | hyToken
    · rcases Finset.mem_image.mp hyLocal with ⟨ylocal, hyrem, rfl⟩
      apply Or.inl
      apply GadgetEdgeForward.localPair
      · exact (hremOwner xlocal hxrem).trans (hremOwner ylocal hyrem).symm
      · intro heq
        exact hne (congrArg GadgetVertex.local heq)
    · have hodd : (pairLocalRemainderAt G a S hselected v).card % 2 = 1 := by
        by_contra hnot
        have hmod := Nat.mod_lt
          (pairLocalRemainderAt G a S hselected v).card
          (by decide : 0 < 2)
        have hzero : (pairLocalRemainderAt G a S hselected v).card % 2 = 0 := by
          omega
        simp [hzero] at hyToken
      have hyEq : y = GadgetVertex.token (.inl v) := by
        simpa [hodd] using hyToken
      subst y
      apply Or.inl
      rw [← hremOwner xlocal hxrem]
      exact GadgetEdgeForward.localToken (G := G) xlocal
  · have hodd : (pairLocalRemainderAt G a S hselected v).card % 2 = 1 := by
      by_contra hnot
      have hmod := Nat.mod_lt
        (pairLocalRemainderAt G a S hselected v).card
        (by decide : 0 < 2)
      have hzero : (pairLocalRemainderAt G a S hselected v).card % 2 = 0 := by
        omega
      simp [hzero] at hxToken
    have hxEq : x = GadgetVertex.token (.inl v) := by
      simpa [hodd] using hxToken
    subst x
    rcases Finset.mem_union.mp hy with hyLocal | hyToken
    · rcases Finset.mem_image.mp hyLocal with ⟨ylocal, hyrem, rfl⟩
      apply Or.inr
      rw [← hremOwner ylocal hyrem]
      exact GadgetEdgeForward.localToken (G := G) ylocal
    · have hyEq : y = GadgetVertex.token (.inl v) := by
        simpa [hodd] using hyToken
      subst y
      exact (hne rfl).elim

/-- The four kinds of disjoint supports used by the constructive gadget
matching: selected incidence-port pairs, unselected port pairs, owner-local
cliques, and the even remainder of the global token clique. -/
inductive PairMatchingBlockIndex
    {V E : Type*} (G : PairEdgeSystem V E) (S : Finset E) : Type _
  | selected : (Σ v : V, SelectedIncidencesAt G S v) →
      PairMatchingBlockIndex G S
  | unselected : {e : E // e ∉ S} → PairMatchingBlockIndex G S
  | local : V → PairMatchingBlockIndex G S
  | remainingTokens : PairMatchingBlockIndex G S

/-- The exact supports of the selected, unselected, local, and global-token
matching blocks. -/
noncomputable def pairMatchingBlockSupport
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) (S : Finset E)
    (hselected : ∀ v,
      pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    PairMatchingBlockIndex G S → Finset (P06GadgetVertex G a)
  | .selected q =>
      insert
        (GadgetVertex.port q.2.1.1.1 q.2.1.1.2)
        {GadgetVertex.local
          (GadgetLocal.capacity q.1
            ((pairSelectedSlotFamily G a S hselected q.1) q.2))}
  | .unselected e =>
      insert (GadgetVertex.port e.1 false)
        {GadgetVertex.port e.1 true}
  | .local v => pairLocalBlockSupport G a S hselected v
  | .remainingTokens => (pairRemainingTokens G a S hselected).image GadgetVertex.token

/-- Sum representation of the three tagged vertex classes. -/
def GadgetVertex.sumEquiv
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ} :
    GadgetVertex V E a degree extra ≃
      ((E × Bool) ⊕ GadgetLocal V a degree) ⊕
        (V ⊕ Fin extra) where
  toFun
    | .port e side => Sum.inl (Sum.inl (e, side))
    | .local x => Sum.inl (Sum.inr x)
    | .token x => Sum.inr x
  invFun
    | Sum.inl (Sum.inl (e, side)) => .port e side
    | Sum.inl (Sum.inr x) => .local x
    | Sum.inr x => .token x
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    rintro (⟨⟨e, side⟩ | x⟩ | x) <;> rfl

noncomputable instance gadgetVertexFintype
    {V E : Type*} [Fintype V] [Fintype E] {a degree : V → ℕ}
    {extra : ℕ} :
    Fintype (GadgetVertex V E a degree extra) :=
  Fintype.ofEquiv
    (((E × Bool) ⊕ GadgetLocal V a degree) ⊕
      (V ⊕ Fin extra))
    GadgetVertex.sumEquiv.symm

/-- Exact gadget vertex count before applying the graph-degree bounds. -/
theorem gadgetVertex_card
    {V E : Type*} [Fintype V] [Fintype E] {a degree : V → ℕ}
    {extra : ℕ} :
    Fintype.card (GadgetVertex V E a degree extra) =
      2 * Fintype.card E +
        (∑ v : V,
          (min (a v) (degree v) +
            (a v - min (a v) (degree v)) % 2)) +
        Fintype.card V + extra := by
  rw [Fintype.card_congr GadgetVertex.sumEquiv]
  have hlocal :
      Fintype.card (GadgetLocal V a degree) =
        ∑ v : V,
          (min (a v) (degree v) +
            (a v - min (a v) (degree v)) % 2) := by
    rw [Fintype.card_congr (GadgetLocal.sigmaEquiv a degree),
      Fintype.card_sigma]
    simp
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hlocal]
  ring
 
/-- The finite graph whose adjacency relation is the gadget's specified
undirected edge relation. -/
def P06GadgetGraph
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) :
    SimpleGraph (GadgetVertex V E a degree extra) where
  Adj := GadgetAdj G
  symm := ⟨fun x y h => Or.symm h⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> cases h <;> simp_all [GadgetLocal.owner]⟩
/-- The sum of graph degrees counts the two endpoint incidences of every
original pair slot. -/
theorem PairEdgeSystem.degree_sum
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PairEdgeSystem V E) :
    (∑ v : V, G.degree v) = 2 * Fintype.card E := by
  classical
  let leftEquiv :
      (Σ v : V, {e : E // G.left e = v}) ≃ E :=
    { toFun := fun p => p.2.1
      invFun := fun e => ⟨G.left e, ⟨e, rfl⟩⟩
      left_inv := by
        rintro ⟨v, ⟨e, h⟩⟩
        subst v
        rfl
      right_inv := by
        intro e
        rfl }
  let rightEquiv :
      (Σ v : V, {e : E // G.right e = v}) ≃ E :=
    { toFun := fun p => p.2.1
      invFun := fun e => ⟨G.right e, ⟨e, rfl⟩⟩
      left_inv := by
        rintro ⟨v, ⟨e, h⟩⟩
        subst v
        rfl
      right_inv := by
        intro e
        rfl }
  have hleft :
      (∑ v : V, Fintype.card {e : E // G.left e = v}) =
        Fintype.card E := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr leftEquiv
  have hright :
      (∑ v : V, Fintype.card {e : E // G.right e = v}) =
        Fintype.card E := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr rightEquiv
  have hdegree (v : V) :
      G.degree v =
        Fintype.card {e : E // G.left e = v} +
          Fintype.card {e : E // G.right e = v} := by
    unfold PairEdgeSystem.degree
    let leftSet := Finset.univ.filter fun e => G.left e = v
    let rightSet := Finset.univ.filter fun e => G.right e = v
    have hdisjoint : Disjoint leftSet rightSet := by
      apply Finset.disjoint_left.mpr
      intro e hleft' hright'
      simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hleft' hright'
      exact G.endpoints_ne e (hleft'.trans hright'.symm)
    have hunion :
        Finset.univ.filter
          (fun e => G.left e = v ∨ G.right e = v) =
          leftSet ∪ rightSet := by
      ext e
      simp [leftSet, rightSet]
    rw [hunion, Finset.card_union_of_disjoint hdisjoint]
    rw [Fintype.card_subtype, Fintype.card_subtype]
  calc
    (∑ v : V, G.degree v) =
        ∑ v : V,
          (Fintype.card {e : E // G.left e = v} +
            Fintype.card {e : E // G.right e = v}) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hdegree v
    _ = (∑ v : V, Fintype.card {e : E // G.left e = v}) +
        ∑ v : V, Fintype.card {e : E // G.right e = v} := Finset.sum_add_distrib
    _ = Fintype.card E + Fintype.card E := by rw [hleft, hright]
    _ = 2 * Fintype.card E := by omega

/-- The graph's directed adjacency pairs, used to bound its edge-set size
without quotienting the symmetric relation. -/
abbrev P06GadgetOrderedAdjacency
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) :=
  {p : P06GadgetVertex G a × P06GadgetVertex G a //
    GadgetAdj G p.1 p.2}

noncomputable instance gadgetOrderedAdjacencyFintype
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) :
    Fintype (P06GadgetOrderedAdjacency G a) :=
  Fintype.ofFinite (P06GadgetOrderedAdjacency G a)

/-- There are at most N² ordered adjacency pairs in a gadget with N vertices. -/
theorem gadget_ordered_adjacency_card_le_square
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) :
    Fintype.card (P06GadgetOrderedAdjacency G a) ≤
      Fintype.card (P06GadgetVertex G a) *
        Fintype.card (P06GadgetVertex G a) := by
  classical
  calc
    Fintype.card (P06GadgetOrderedAdjacency G a) ≤
        Fintype.card
          (P06GadgetVertex G a × P06GadgetVertex G a) :=
      Fintype.card_le_of_injective Subtype.val (fun _ _ h => Subtype.ext h)
    _ = Fintype.card (P06GadgetVertex G a) *
        Fintype.card (P06GadgetVertex G a) := by simp

/-- The actual gadget vertex count is linear in the original graph's vertices
and edges: at most 4m+2n+1. -/
theorem gadget_vertex_card_le_linear
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PairEdgeSystem V E) (a : V → ℕ) :
    Fintype.card (P06GadgetVertex G a) ≤
      4 * Fintype.card E + 2 * Fintype.card V + 1 := by
  classical
  have hdegree := PairEdgeSystem.degree_sum G
  have hcapacity :
      (∑ v : V, min (a v) (G.degree v)) ≤ 2 * Fintype.card E := by
    calc
      (∑ v : V, min (a v) (G.degree v)) ≤
          ∑ v : V, G.degree v := by
            apply Finset.sum_le_sum
            intro v hv
            exact Nat.min_le_right _ _
      _ = 2 * Fintype.card E := hdegree
  have hphantom :
      (∑ v : V, (a v - min (a v) (G.degree v)) % 2) ≤
        Fintype.card V := by
    calc
      (∑ v : V, (a v - min (a v) (G.degree v)) % 2) ≤
          ∑ _v : V, 1 := by
            apply Finset.sum_le_sum
            intro v hv
            have hmod := Nat.mod_lt (a v - min (a v) (G.degree v)) (by decide : 0 < 2)
            omega
      _ = Fintype.card V := by simp
  have hlocal :
      (∑ v : V,
        (min (a v) (G.degree v) +
          (a v - min (a v) (G.degree v)) % 2)) ≤
        2 * Fintype.card E + Fintype.card V := by
    calc
      (∑ v : V,
        (min (a v) (G.degree v) +
          (a v - min (a v) (G.degree v)) % 2)) =
          (∑ v : V, min (a v) (G.degree v)) +
            ∑ v : V, (a v - min (a v) (G.degree v)) % 2 :=
        Finset.sum_add_distrib
      _ ≤ 2 * Fintype.card E + Fintype.card V :=
        Nat.add_le_add hcapacity hphantom
  have hextra : optionalTokenCount a ≤ 1 := by
    unfold optionalTokenCount
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  rw [gadgetVertex_card]
  omega





theorem gadgetAdj_symmetric
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (x y : GadgetVertex V E a degree extra) :
    GadgetAdj G x y ↔ GadgetAdj G y x := by
  simp [GadgetAdj, or_comm]

theorem gadgetAdj_irrefl
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (x : GadgetVertex V E a degree extra) :
    ¬ GadgetAdj G x x := by
  intro h
  rcases h with h | h <;> cases h <;> simp_all [GadgetLocal.owner]

/-- Any even subset of one local gadget clique can be matched using only its
zero-cost local-local edges. -/
theorem local_clique_has_matching
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (s : Finset (GadgetLocal V a degree))
    (v : V) (howner : ∀ x ∈ s, x.owner = v) (heven : s.card % 2 = 0) :
    ∃ mate : {x // x ∈ s} → {x // x ∈ s},
      (∀ x, mate (mate x) = x) ∧
      (∀ x, mate x ≠ x) ∧
      (∀ x, @GadgetAdj V E a degree extra G
        (.local x.1) (.local (mate x).1)) := by
  obtain ⟨mate, hinv, hne⟩ := finite_set_pairing s heven
  refine ⟨mate, hinv, hne, ?_⟩
  intro x
  apply Or.inl
  apply @GadgetEdgeForward.localPair V E a degree extra G
  · exact (howner x.1 x.2).trans (howner (mate x).1 (mate x).2).symm
  · intro hxy
    exact hne x (Subtype.ext hxy.symm)

/-- An odd local clique can consume its owner's token at one chosen local
vertex, leaving an even subset that is paired entirely inside the local
clique. This is the local construction step for a paid odd-residual vertex. -/
theorem odd_local_clique_with_token_data
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (s : Finset (GadgetLocal V a degree))
    (v : V) (howner : ∀ x ∈ s, x.owner = v) (hodd : s.card % 2 = 1) :
    ∃ x₀, x₀ ∈ s ∧
      @GadgetAdj V E a degree extra G (.local x₀) (.token (.inl v)) ∧
      ∃ mate : {x // x ∈ s.erase x₀} → {x // x ∈ s.erase x₀},
        (∀ x, mate (mate x) = x) ∧
        (∀ x, mate x ≠ x) ∧
        (∀ x, @GadgetAdj V E a degree extra G
          (.local x.1) (.local (mate x).1)) := by
  have hpos : 0 < s.card := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
  have hrestEven : (s.erase x₀).card % 2 = 0 := by
    rw [Finset.card_erase_of_mem hx₀]
    omega
  have hrestOwner : ∀ x ∈ s.erase x₀, x.owner = v := by
    intro x hx
    exact howner x (Finset.mem_of_mem_erase hx)
  obtain ⟨mate, hinv, hne, hadj⟩ :=
    local_clique_has_matching G (s.erase x₀) v hrestOwner hrestEven
  refine ⟨x₀, hx₀, ?_, mate, hinv, hne, hadj⟩
  apply Or.inl
  rw [← howner x₀ hx₀]
  exact GadgetEdgeForward.localToken (G := G) x₀


/-- Any even subset of the global token clique admits a zero-cost matching
using token-token edges only. -/
theorem token_clique_has_matching
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (s : Finset (V ⊕ Fin extra))
    (heven : s.card % 2 = 0) :
    ∃ mate : {x // x ∈ s} → {x // x ∈ s},
      (∀ x, mate (mate x) = x) ∧
      (∀ x, mate x ≠ x) ∧
      (∀ x, @GadgetAdj V E a degree extra G
        (.token x.1) (.token (mate x).1)) := by
  obtain ⟨mate, hinv, hne⟩ := finite_set_pairing s heven
  refine ⟨mate, hinv, hne, ?_⟩
  intro x
  apply Or.inl
  apply @GadgetEdgeForward.tokenPair V E a degree extra G
  intro hxy
  exact hne x (Subtype.ext hxy.symm)


/-- Every perfect-matching partner of a left port is either its mate port or
one of the capacity vertices at its left endpoint. -/
theorem left_port_partner_cases
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (e : E)
    {y : GadgetVertex V E a degree extra}
    (h : GadgetAdj G (.port e false) y) :
    y = .port e true ∨
      ∃ i : Fin (min (a (G.left e)) (degree (G.left e))),
        y = .local (.capacity (G.left e) i) := by
  rcases h with h | h <;> cases h <;> simp_all

/-- Right-port partners are exactly the opposite port or a capacity vertex at
the corresponding right endpoint. -/
theorem right_port_partner_cases
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (e : E)
    {y : GadgetVertex V E a degree extra}
    (h : GadgetAdj G (.port e true) y) :
    y = .port e false ∨
      ∃ i : Fin (min (a (G.right e)) (degree (G.right e))),
        y = .local (.capacity (G.right e) i) := by
  rcases h with h | h <;> cases h <;> simp_all

/-- A local gadget vertex can only be paired inside its own local clique, to
its owner token, or (if it is a capacity node) to an endpoint port. -/
theorem local_partner_cases
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (x : GadgetLocal V a degree)
    {y : GadgetVertex V E a degree extra}
    (h : GadgetAdj G (.local x) y) :
    (∃ z : GadgetLocal V a degree,
      y = .local z ∧ z.owner = x.owner ∧ z ≠ x) ∨
    y = .token (.inl x.owner) ∨
    (∃ e, y = .port e false ∧ G.left e = x.owner) ∨
    (∃ e, y = .port e true ∧ G.right e = x.owner) := by
  rcases h with h | h
  · cases h <;> simp_all [GadgetLocal.owner, ne_comm]
  · cases h <;> simp_all [GadgetLocal.owner, ne_comm]


/-- Involutivity makes a perfect-matching mate map injective. -/
theorem gadgetMate_injective
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    {mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra}
    (hinv : ∀ x, mate (mate x) = x) :
    Function.Injective mate := by
  intro x y hxy
  calc
    x = mate (mate x) := (hinv x).symm
    _ = mate (mate y) := congrArg mate hxy
    _ = y := hinv y
/-- Local vertices at `v` whose mate is another local vertex in the same
owner clique; these are precisely the internally paired leftovers in the
reverse analysis. -/
def InternalLocalAt
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (_G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (v : V) :=
  {x : GadgetLocal V a degree // x.owner = v ∧
    ∃ y : GadgetLocal V a degree, mate (.local x) = .local y}

/-- Local vertices paired to the unique owner token. -/
def TokenLocalAt
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (v : V) :=
  {x : GadgetLocal V a degree // x.owner = v ∧
    mate (.local x) = .token (.inl v)}
/-- A token can have at most one local partner in a perfect matching. -/
theorem tokenLocalAt_subsingleton
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V) :
    Subsingleton (TokenLocalAt mate v) := by
  constructor
  intro x y
  apply Subtype.ext
  have hm : mate (.local x.1) = mate (.local y.1) :=
    x.2.2.trans y.2.2.symm
  exact GadgetVertex.local.inj (gadgetMate_injective hinv hm)

/-- Consequently the token-v matching cost is either zero or one. -/
theorem tokenLocalAt_card_le_one
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    [Fintype (TokenLocalAt mate v)] :
    Fintype.card (TokenLocalAt mate v) ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.mpr
    (tokenLocalAt_subsingleton mate hinv v)

/-- Every internal local mate has a unique partner in the same internal-local
set, by the global involution and local partner classification. -/
theorem internal_local_mate_exists
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hadj : ∀ x, GadgetAdj G x (mate x))
    (v : V) (x : InternalLocalAt G mate v) :
    ∃ y : InternalLocalAt G mate v,
      mate (.local x.1) = .local y.1 ∧
      mate (.local y.1) = .local x.1 := by
  classical
  obtain ⟨y, hxy⟩ := x.2.2
  have howner : y.owner = v := by
    rcases local_partner_cases G x.1 (hadj (.local x.1)) with hlocal | hrest
    · rcases hlocal with ⟨z, hz, hzowner, hzne⟩
      have hzy : z = y := by
        exact GadgetVertex.local.inj (hz.symm.trans hxy)
      rw [← hzy, hzowner]
      exact x.2.1
    · rcases hrest with htoken | hrest
      · rw [hxy] at htoken
        cases htoken
      · rcases hrest with hleft | hright
        · rcases hleft with ⟨e, he, hend⟩
          rw [hxy] at he
          cases he
        · rcases hright with ⟨e, he, hend⟩
          rw [hxy] at he
          cases he
  have hyx : mate (.local y) = .local x.1 := by
    have h := hinv (.local x.1)
    rw [hxy] at h
    exact h
  exact ⟨⟨y, howner, ⟨x.1, hyx⟩⟩, hxy, hyx⟩

noncomputable def internalLocalMate
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hadj : ∀ x, GadgetAdj G x (mate x))
    (v : V) (x : InternalLocalAt G mate v) :
    InternalLocalAt G mate v :=
  Classical.choose (internal_local_mate_exists G mate hinv hadj v x)

theorem internalLocalMate_spec
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hadj : ∀ x, GadgetAdj G x (mate x))
    (v : V) (x : InternalLocalAt G mate v) :
    mate (.local x.1) = .local (internalLocalMate G mate hinv hadj v x).1 ∧
    mate (.local (internalLocalMate G mate hinv hadj v x).1) = .local x.1 :=
  Classical.choose_spec (internal_local_mate_exists G mate hinv hadj v x)

theorem internalLocalMate_involutive
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hadj : ∀ x, GadgetAdj G x (mate x))
    (v : V) (x : InternalLocalAt G mate v) :
    internalLocalMate G mate hinv hadj v
      (internalLocalMate G mate hinv hadj v x) = x := by
  apply Subtype.ext
  have hx := internalLocalMate_spec G mate hinv hadj v x
  have hy := internalLocalMate_spec G mate hinv hadj v
    (internalLocalMate G mate hinv hadj v x)
  have hlocal :
      @GadgetVertex.local V E a degree extra
        (internalLocalMate G mate hinv hadj v
          (internalLocalMate G mate hinv hadj v x)).1 =
        @GadgetVertex.local V E a degree extra x.1 := by
    calc
      @GadgetVertex.local V E a degree extra
          (internalLocalMate G mate hinv hadj v
            (internalLocalMate G mate hinv hadj v x)).1 =
          mate (@GadgetVertex.local V E a degree extra
            (internalLocalMate G mate hinv hadj v x).1) :=
            hy.1.symm
      _ = @GadgetVertex.local V E a degree extra x.1 := hx.2
  exact (@GadgetVertex.local.inj V E a degree extra _ _ hlocal)

theorem internalLocalMate_ne
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hfree : ∀ x, mate x ≠ x)
    (hadj : ∀ x, GadgetAdj G x (mate x))
    (v : V) (x : InternalLocalAt G mate v) :
    internalLocalMate G mate hinv hadj v x ≠ x := by
  intro h
  have hval := congrArg Subtype.val h
  have hx := internalLocalMate_spec G mate hinv hadj v x
  apply hfree (.local x.1)
  rw [hval] at hx
  exact hx.1

theorem internal_local_set_even
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hfree : ∀ x, mate x ≠ x)
    (hadj : ∀ x, GadgetAdj G x (mate x))
    (v : V)
    [Fintype (InternalLocalAt G mate v)] :
    Fintype.card (InternalLocalAt G mate v) % 2 = 0 := by
  apply even_card_of_fixedpointfree_involution
    (internalLocalMate G mate hinv hadj v)
  · exact internalLocalMate_involutive G mate hinv hadj v
  · exact internalLocalMate_ne G mate hinv hfree hadj v


/-- The two ports of each original edge are either matched together
(unselected) or each consumes one endpoint capacity vertex (selected). -/
theorem edge_ports_classification
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E) (e : E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (hadj : ∀ x, GadgetAdj G x (mate x)) :
    (mate (.port e false) = .port e true ∧
      mate (.port e true) = .port e false) ∨
    (∃ i : Fin (min (a (G.left e)) (degree (G.left e))),
      ∃ j : Fin (min (a (G.right e)) (degree (G.right e))),
        mate (.port e false) = .local (.capacity (G.left e) i) ∧
        mate (.port e true) = .local (.capacity (G.right e) j)) := by
  rcases left_port_partner_cases G e (hadj (.port e false)) with hport | ⟨i, hleft⟩
  · left
    refine ⟨hport, ?_⟩
    have h := hinv (.port e false)
    rw [hport] at h
    exact h
  · rcases right_port_partner_cases G e (hadj (.port e true)) with hport | ⟨j, hright⟩
    · exfalso
      have h := hinv (.port e false)
      rw [hleft] at h
      have hsame :
          mate (.local (.capacity (G.left e) i)) = mate (.port e true) :=
        h.trans hport.symm
      have heq :
          GadgetVertex.local (.capacity (G.left e) i) =
            GadgetVertex.port e true :=
        gadgetMate_injective hinv hsame
      cases heq
    · exact Or.inr ⟨i, j, hleft, hright⟩

/-- An original edge is selected exactly when its two ports use endpoint
capacity vertices rather than each other. -/
def IsSelectedByMate
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) (e : E) : Prop :=
  ∃ i : Fin (min (a (G.left e)) (degree (G.left e))),
    ∃ j : Fin (min (a (G.right e)) (degree (G.right e))),
      mate (.port e false) = .local (.capacity (G.left e) i) ∧
      mate (.port e true) = .local (.capacity (G.right e) j)

/-- The capacity slot used by the left endpoint port of a selected edge. -/
noncomputable def selectedLeftSlot
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) {e : E}
    (he : IsSelectedByMate G mate e) :
    Fin (min (a (G.left e)) (degree (G.left e))) :=
  Classical.choose he

/-- The capacity slot used by the right endpoint port of a selected edge. -/
noncomputable def selectedRightSlot
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) {e : E}
    (he : IsSelectedByMate G mate e) :
    Fin (min (a (G.right e)) (degree (G.right e))) :=
  Classical.choose (Classical.choose_spec he)

noncomputable def selectedLeftCapacity
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    {e : E} (he : IsSelectedByMate G mate e) :
    Σ v : V, Fin (min (a v) (degree v)) :=
  ⟨G.left e, selectedLeftSlot G mate he⟩

/-- Normalize the chosen left slot to a fixed vertex's capacity type. -/
noncomputable def selectedLeftSlotAt
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) {v : V}
    (e : {e : E // IsSelectedByMate G mate e ∧ G.left e = v}) :
    Fin (min (a v) (degree v)) :=
  Fin.cast (congrArg (fun w => min (a w) (degree w)) e.2.2)
    (selectedLeftSlot G mate e.2.1)


/-- Within a fixed left endpoint, distinct selected edges use distinct
capacity slots. -/
theorem selectedLeftSlotAt_injective
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    (e₁ e₂ : {e : E // IsSelectedByMate G mate e ∧ G.left e = v})
    (hslots : selectedLeftSlotAt G mate e₁ =
      selectedLeftSlotAt G mate e₂) :
    e₁ = e₂ := by
  have h₁ := Classical.choose_spec (Classical.choose_spec e₁.2.1)
  have h₂ := Classical.choose_spec (Classical.choose_spec e₂.2.1)
  have hleft₁ :
      mate (.port e₁.1 false) =
        .local (.capacity v (selectedLeftSlotAt G mate e₁)) := by
    have hcap := congrArg (@GadgetVertex.local V E a degree extra)
      (GadgetLocal.capacity_cast e₁.2.2
        (selectedLeftSlot G mate e₁.2.1))
    exact h₁.1.trans hcap
  have hleft₂ :
      mate (.port e₂.1 false) =
        .local (.capacity v (selectedLeftSlotAt G mate e₂)) := by
    have hcap := congrArg (@GadgetVertex.local V E a degree extra)
      (GadgetLocal.capacity_cast e₂.2.2
        (selectedLeftSlot G mate e₂.2.1))
    exact h₂.1.trans hcap
  have hm : mate (.port e₁.1 false) = mate (.port e₂.1 false) := by
    rw [hleft₁, hleft₂, hslots]
  have hp := gadgetMate_injective hinv hm
  have hedge : e₁.1 = e₂.1 := (GadgetVertex.port.inj hp).1
  exact Subtype.ext hedge

theorem selected_left_incidence_count_le_capacity
    {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    [Fintype {e : E // IsSelectedByMate G mate e ∧ G.left e = v}] :
    Fintype.card {e : E // IsSelectedByMate G mate e ∧ G.left e = v} ≤
      min (a v) (degree v) := by
  simpa using
    (Fintype.card_le_of_injective
      (selectedLeftSlotAt G mate)
      (fun e₁ e₂ hslots =>
        selectedLeftSlotAt_injective G mate hinv v e₁ e₂ hslots))

noncomputable def selectedRightSlotAt
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) {v : V}
    (e : {e : E // IsSelectedByMate G mate e ∧ G.right e = v}) :
    Fin (min (a v) (degree v)) :=
  Fin.cast (congrArg (fun w => min (a w) (degree w)) e.2.2)
    (selectedRightSlot G mate e.2.1)

/-- Within a fixed right endpoint, distinct selected edges use distinct
capacity slots. -/
theorem selectedRightSlotAt_injective
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    (e₁ e₂ : {e : E // IsSelectedByMate G mate e ∧ G.right e = v})
    (hslots : selectedRightSlotAt G mate e₁ =
      selectedRightSlotAt G mate e₂) :
    e₁ = e₂ := by
  have h₁ := Classical.choose_spec (Classical.choose_spec e₁.2.1)
  have h₂ := Classical.choose_spec (Classical.choose_spec e₂.2.1)
  have hright₁ :
      mate (.port e₁.1 true) =
        .local (.capacity v (selectedRightSlotAt G mate e₁)) := by
    have hcap := congrArg (@GadgetVertex.local V E a degree extra)
      (GadgetLocal.capacity_cast e₁.2.2
        (selectedRightSlot G mate e₁.2.1))
    exact h₁.2.trans hcap
  have hright₂ :
      mate (.port e₂.1 true) =
        .local (.capacity v (selectedRightSlotAt G mate e₂)) := by
    have hcap := congrArg (@GadgetVertex.local V E a degree extra)
      (GadgetLocal.capacity_cast e₂.2.2
        (selectedRightSlot G mate e₂.2.1))
    exact h₂.2.trans hcap
  have hm : mate (.port e₁.1 true) = mate (.port e₂.1 true) := by
    rw [hright₁, hright₂, hslots]
  have hp := gadgetMate_injective hinv hm
  have hedge : e₁.1 = e₂.1 := (GadgetVertex.port.inj hp).1
  exact Subtype.ext hedge

theorem selected_right_incidence_count_le_capacity
    {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    [Fintype {e : E // IsSelectedByMate G mate e ∧ G.right e = v}] :
    Fintype.card {e : E // IsSelectedByMate G mate e ∧ G.right e = v} ≤
      min (a v) (degree v) := by
  simpa using
    (Fintype.card_le_of_injective
      (selectedRightSlotAt G mate)
      (fun e₁ e₂ hslots =>
        selectedRightSlotAt_injective G mate hinv v e₁ e₂ hslots))

/-- An endpoint incidence records which side of a selected edge is at a
specified vertex. -/
def IsSelectedIncidenceAt
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (v : V) (p : E × Bool) : Prop :=
  IsSelectedByMate G mate p.1 ∧
    (if p.2 then G.right p.1 = v else G.left p.1 = v)

/-- Assign the incidence's matching slot, normalized to its common vertex's
capacity type. -/
noncomputable def selectedIncidenceSlotAt
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) {v : V}
    (p : {p : E × Bool // IsSelectedIncidenceAt G mate v p}) :
    Fin (min (a v) (degree v)) :=
  if hside : p.1.2 then
    selectedRightSlotAt G mate
      ⟨p.1.1, p.2.1, by simpa [hside] using p.2.2⟩
  else
    selectedLeftSlotAt G mate
      ⟨p.1.1, p.2.1, by simpa [hside] using p.2.2⟩

theorem selectedIncidenceSlotAt_injective
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    (p q : {p : E × Bool // IsSelectedIncidenceAt G mate v p})
    (hslot : selectedIncidenceSlotAt G mate p =
      selectedIncidenceSlotAt G mate q) :
    p = q := by
  have hport (r : {p : E × Bool // IsSelectedIncidenceAt G mate v p}) :
      mate (.port r.1.1 r.1.2) =
        .local (.capacity v (selectedIncidenceSlotAt G mate r)) := by
    rcases r with ⟨⟨e, side⟩, hselected, hvertex⟩
    cases side
    · have hspec :=
        Classical.choose_spec (Classical.choose_spec hselected)
      have hcap := congrArg (@GadgetVertex.local V E a degree extra)
        (GadgetLocal.capacity_cast hvertex (selectedLeftSlot G mate hselected))
      simpa [selectedIncidenceSlotAt, selectedLeftSlotAt, selectedLeftSlot] using
        hspec.1.trans hcap
    · have hspec :=
        Classical.choose_spec (Classical.choose_spec hselected)
      have hcap := congrArg (@GadgetVertex.local V E a degree extra)
        (GadgetLocal.capacity_cast hvertex (selectedRightSlot G mate hselected))
      simpa [selectedIncidenceSlotAt, selectedRightSlotAt, selectedRightSlot] using
        hspec.2.trans hcap
  have hlocal := congrArg
    (fun i : Fin (min (a v) (degree v)) =>
      @GadgetVertex.local V E a degree extra (.capacity v i)) hslot
  have hm : mate (.port p.1.1 p.1.2) = mate (.port q.1.1 q.1.2) :=
    (hport p).trans (hlocal.trans (hport q).symm)
  have hports := gadgetMate_injective hinv hm
  have hpair := GadgetVertex.port.inj hports
  apply Subtype.ext
  exact Prod.ext hpair.1 hpair.2

theorem selected_incidence_count_at_vertex_le_capacity
    {V E : Type*} [Fintype (E × Bool)] [DecidableEq E] [DecidableEq V]
    {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x) (v : V)
    [Fintype {p : E × Bool // IsSelectedIncidenceAt G mate v p}] :
    Fintype.card {p : E × Bool // IsSelectedIncidenceAt G mate v p} ≤
      min (a v) (degree v) := by
  simpa using
    (Fintype.card_le_of_injective
      (selectedIncidenceSlotAt G mate)
      (fun p q hslot =>
        selectedIncidenceSlotAt_injective G mate hinv v p q hslot))




/-- Distinct selected edges cannot consume the same left capacity vertex:
their assigned local nodes are injectively indexed by the selected edges. -/
theorem selectedLeftCapacity_injective
    {V E : Type*} [DecidableEq V] {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    (e₁ e₂ : {e : E // IsSelectedByMate G mate e})
    (hslots : selectedLeftCapacity G mate e₁.2 =
      selectedLeftCapacity G mate e₂.2) :
    e₁ = e₂ := by
  have h₁ := Classical.choose_spec (Classical.choose_spec e₁.2)
  have h₂ := Classical.choose_spec (Classical.choose_spec e₂.2)
  have hlocal := congrArg
    (fun z : Σ v : V, Fin (min (a v) (degree v)) =>
      @GadgetVertex.local V E a degree extra
        (.capacity z.1 z.2)) hslots
  have hm : mate (.port e₁.1 false) = mate (.port e₂.1 false) :=
    h₁.1.trans (hlocal.trans h₂.1.symm)
  have hp := gadgetMate_injective hinv hm
  have hedge : e₁.1 = e₂.1 := (GadgetVertex.port.inj hp).1
  exact Subtype.ext hedge

theorem selected_left_assignment_count_le_total_capacity
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra)
    (hinv : ∀ x, mate (mate x) = x)
    [Fintype {e : E // IsSelectedByMate G mate e}] :
    Fintype.card {e : E // IsSelectedByMate G mate e} ≤
      Fintype.card (Σ v : V, Fin (min (a v) (degree v))) := by
  apply Fintype.card_le_of_injective
    (fun e => selectedLeftCapacity G mate e.2)
  intro e₁ e₂ hslots
  exact selectedLeftCapacity_injective G mate hinv e₁ e₂ hslots

/-- A perfect matching is a fixed-point-free involution whose paired vertices
are adjacent in the gadget graph. -/
def IsGadgetPerfectMatching
    {V E : Type*} {a degree : V → ℕ} {extra : ℕ}
    (G : PairEdgeSystem V E)
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) : Prop :=
  (∀ x, mate (mate x) = x) ∧
  (∀ x, mate x ≠ x) ∧
  (∀ x, GadgetAdj G x (mate x))

/-- Matching cost is the number of original tokens paired to local vertices,
each of which is an edge of weight one. -/
noncomputable def GadgetMatchingCost
    {V E : Type*} [Fintype V] [DecidableEq V]
    {a degree : V → ℕ} {extra : ℕ}
    (mate : GadgetVertex V E a degree extra →
      GadgetVertex V E a degree extra) : ℕ := by
  classical
  exact (Finset.univ.filter fun v =>
    match mate (.token (.inl v)) with
    | .local x => x.owner = v
    | _ => False).card




end P06PairMatching


namespace P06PairMatching

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {a degree : V → ℕ} {extra : ℕ} (G : PairEdgeSystem V E)
  (mate : GadgetVertex V E a degree extra → GadgetVertex V E a degree extra)

/-- Edges recovered from the two port partners in a matching. -/
noncomputable def selectedEdgesByMate : Finset E :=
  Finset.univ.filter (IsSelectedByMate G mate)

omit [Fintype V] in
private theorem selected_card (v : V) :
    Fintype.card {p : E × Bool // IsSelectedIncidenceAt G mate v p} =
      Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v) := by
  have iff' (p : E × Bool) : IsSelectedIncidenceAt G mate v p ↔
      p.1 ∈ selectedEdgesByMate G mate ∧ G.incidenceOwner p = v := by
    rcases p with ⟨e, b⟩
    cases b <;> simp [IsSelectedIncidenceAt, selectedEdgesByMate, PairEdgeSystem.incidenceOwner]
  exact Fintype.card_congr {
    toFun := fun p => ⟨⟨p.1, ((iff' _).mp p.2).1⟩, ((iff' _).mp p.2).2⟩
    invFun := fun p => ⟨p.1.1, (iff' _).mpr ⟨p.1.2, p.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Fintype V] in
theorem selectedEdgesByMate_capacity (hm : IsGadgetPerfectMatching G mate) (v : V) :
    Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v) ≤
      min (a v) (degree v) := by
  rw [← selected_card]
  exact selected_incidence_count_at_vertex_le_capacity G mate hm.1 v

/-- Locals removed by the port pairs, counted at their actual owner. -/
private abbrev PortLocalAt (v : V) :=
  {x : GadgetLocal V a degree // x.owner = v ∧ ∃ e b, mate (.local x) = .port e b}

private theorem portLocalAt_card (hm : IsGadgetPerfectMatching G mate) (v : V) :
    Fintype.card (PortLocalAt mate v) =
      Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v) := by
  rw [← selected_card]
  let I := {p : E × Bool // IsSelectedIncidenceAt G mate v p}
  have partner (p : I) : ∃ x : PortLocalAt mate v,
      mate (.local x.1) = .port p.1.1 p.1.2 := by
    rcases p with ⟨⟨e, b⟩, ⟨i, j, hl, hr⟩, hv⟩
    cases b
    · have h := hm.1 (.port e false)
      rw [hl] at h
      exact ⟨⟨.capacity (G.left e) i, hv, e, false, h⟩, h⟩
    · have h := hm.1 (.port e true)
      rw [hr] at h
      exact ⟨⟨.capacity (G.right e) j, hv, e, true, h⟩, h⟩
  choose f hf using partner
  symm
  apply Fintype.card_congr (Equiv.ofBijective f _)
  constructor
  · intro p q hpq
    have h := hf p
    rw [hpq, hf q] at h
    exact Subtype.ext (Prod.ext (GadgetVertex.port.inj h.symm).1 (GadgetVertex.port.inj h.symm).2)
  · rintro ⟨x, hx, e, b, h⟩
    have hp := hm.1 (.local x)
    rw [h] at hp
    rcases edge_ports_classification G e mate hm.1 hm.2.2 with ⟨hl, hr⟩ | hs
    · cases b <;> simp [hl, hr] at hp
    have hv : if b then G.right e = v else G.left e = v := by
      obtain ⟨i, j, hl, hr⟩ := hs
      cases b
      · rw [hl] at hp
        exact (congrArg GadgetLocal.owner (GadgetVertex.local.inj hp)).trans hx
      · rw [hr] at hp
        exact (congrArg GadgetLocal.owner (GadgetVertex.local.inj hp)).trans hx
    let p : I := ⟨(e, b), hs, hv⟩
    exact ⟨p, Subtype.ext (GadgetVertex.local.inj (gadgetMate_injective hm.1
      ((hf p).trans h.symm)))⟩

noncomputable instance internalLocalAtFintype (v : V) : Fintype (InternalLocalAt G mate v) := by
  unfold InternalLocalAt
  infer_instance

noncomputable instance tokenLocalAtFintype (v : V) : Fintype (TokenLocalAt mate v) := by
  unfold TokenLocalAt
  infer_instance

/-- The remaining locals split into internal pairs and the owner-token partner.
The count uses the matching's own port assignments, not a canonical reallocation. -/
theorem matching_local_remainder_card (hm : IsGadgetPerfectMatching G mate) (v : V) :
    Fintype.card (InternalLocalAt G mate v) + Fintype.card (TokenLocalAt mate v) =
      min (a v) (degree v) - Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v) +
        (a v - min (a v) (degree v)) % 2 := by
  have split : Fintype.card {x : GadgetLocal V a degree // x.owner = v} =
      Fintype.card (PortLocalAt mate v) +
        (Fintype.card (InternalLocalAt G mate v) + Fintype.card (TokenLocalAt mate v)) := by
    unfold PortLocalAt InternalLocalAt TokenLocalAt
    simp only [fintype_card_subtype_eq_sum_ite, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x.owner = v
    · rcases local_partner_cases G x (hm.2.2 (.local x)) with
        ⟨y, h, _⟩ | h | ⟨e, h, _⟩ | ⟨e, h, _⟩ <;> simp [h, hx]
    · simp [hx]
  rw [GadgetLocal.fiber_card, portLocalAt_card G mate hm] at split
  have := selectedEdgesByMate_capacity G mate hm v
  omega

theorem matching_local_remainder_parity (hm : IsGadgetPerfectMatching G mate) (v : V) :
    (Fintype.card (InternalLocalAt G mate v) + Fintype.card (TokenLocalAt mate v)) % 2 =
      (a v - Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v)) % 2 := by
  rw [matching_local_remainder_card G mate hm]
  exact unmatched_local_parity _ _ _ (selectedEdgesByMate_capacity G mate hm v)

theorem matching_token_use_exact (hm : IsGadgetPerfectMatching G mate) (v : V) :
    Fintype.card (TokenLocalAt mate v) =
      (a v - Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v)) % 2 := by
  have hp := matching_local_remainder_parity G mate hm v
  have he := internal_local_set_even G mate hm.1 hm.2.1 hm.2.2 v
  have ht := tokenLocalAt_card_le_one mate hm.1 v
  omega

/-- Every original token contributes exactly its residual parity to the cost. -/
theorem matching_token_weight (hm : IsGadgetPerfectMatching G mate) (v : V) :
    GadgetWeight (.token (.inl v)) (mate (.token (.inl v))) =
      (a v - Fintype.card (SelectedIncidencesAt G (selectedEdgesByMate G mate) v)) % 2 := by
  rw [← matching_token_use_exact G mate hm]
  have ht := tokenLocalAt_card_le_one mate hm.1 v
  have pos : 0 < Fintype.card (TokenLocalAt mate v) ↔
      ∃ x : GadgetLocal V a degree, x.owner = v ∧ mate (.token (.inl v)) = .local x := by
    rw [Fintype.card_pos_iff]
    constructor
    · rintro ⟨⟨x, hx, h⟩⟩
      exact ⟨x, hx, by rw [← h, hm.1]⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hx, by rw [← h, hm.1]⟩⟩
  cases h : mate (.token (.inl v)) with
  | «local» x =>
    by_cases hx : x.owner = v <;> simp [h, GadgetWeight, hx] at pos ⊢ <;> omega
  | port e b => simp [h, GadgetWeight] at pos ⊢; omega
  | token t => simp [h, GadgetWeight] at pos ⊢; omega

/-- Reverse reduction: a perfect matching extracts a feasible edge set with
exactly the same cost, hence in particular gives the residual-odd lower bound. -/
theorem gadgetMatchingCost_eq_selected_residual (hm : IsGadgetPerfectMatching G mate) :
    GadgetMatchingCost mate =
      ∑ v, (a v - pairIPSSelectedDegree G
        (fun e => if e ∈ selectedEdgesByMate G mate then 1 else 0) v) % 2 := by
  unfold GadgetMatchingCost
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [← selectedIncidencesAt_card_eq_selectedDegree, ← matching_token_weight G mate hm]
  cases mate (.token (.inl v)) <;> simp [GadgetWeight]


section Forward

variable (a : V → ℕ) (S : Finset E)
  (hS : ∀ v, pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v)

local notation "B" => pairMatchingBlockSupport G a S hS
local notation "Q" => (Σ v, SelectedIncidencesAt G S v)
local notation "slot" => pairSelectedSlotFamily G a S hS

private theorem port_block (e : E) (b : Bool) :
    ∃! i, GadgetVertex.port e b ∈ B i := by
  by_cases he : e ∈ S
  · let p : SelectedIncidences G S := ⟨(e, b), he⟩
    refine ⟨.selected (selectedIncidenceFibersEquiv G S p), by
      simp [pairMatchingBlockSupport, selectedIncidenceFibersEquiv, p], ?_⟩
    rintro (q | f | v | _) h
    · simp [pairMatchingBlockSupport] at h
      apply congrArg PairMatchingBlockIndex.selected
      apply (selectedIncidenceFibersEquiv G S).symm.injective
      exact Subtype.ext (Prod.ext h.1.symm h.2.symm)
    · have hf := f.2
      simp [pairMatchingBlockSupport] at h
      rcases h with h | h <;> exact (hf (h.1 ▸ he)).elim
    · by_cases ho : (pairLocalRemainderAt G a S hS v).card % 2 = 1 <;>
        simp [pairMatchingBlockSupport, pairLocalBlockSupport, ho] at h
    · simp [pairMatchingBlockSupport] at h
  · refine ⟨.unselected ⟨e, he⟩, by cases b <;> simp [pairMatchingBlockSupport], ?_⟩
    rintro (q | f | v | _) h
    · simp [pairMatchingBlockSupport] at h
      exact (he (h.1.symm ▸ q.2.1.2)).elim
    · simp [pairMatchingBlockSupport] at h
      rcases h with h | h <;> exact congrArg PairMatchingBlockIndex.unselected
        (Subtype.ext h.1.symm)
    · by_cases ho : (pairLocalRemainderAt G a S hS v).card % 2 = 1 <;>
        simp [pairMatchingBlockSupport, pairLocalBlockSupport, ho] at h
    · simp [pairMatchingBlockSupport] at h

private theorem local_block (x : GadgetLocal V a G.degree) :
    ∃! i, GadgetVertex.local x ∈ B i := by
  let assigned (q : Q) : GadgetLocal V a G.degree := .capacity q.1 (slot q.1 q.2)
  have inj : Function.Injective assigned := by
    rintro ⟨v, p⟩ ⟨w, q⟩ h
    have hv : v = w := congrArg GadgetLocal.owner h
    subst w
    have hp := (slot v).injective (eq_of_heq (GadgetLocal.capacity.inj h).2)
    cases hp
    rfl
  have used (q : Q) : assigned q ∈ pairSelectedLocalsAt G a S hS (assigned q).owner :=
    Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩
  have rem (v : V) : GadgetVertex.local x ∈ B (.local v) ↔
      x.owner = v ∧ x ∉ pairSelectedLocalsAt G a S hS v := by
    simp only [pairMatchingBlockSupport, pairLocalBlockSupport]
    split <;> simp [pairLocalRemainderAt, gadgetLocalOwnedAt]
  by_cases hx : x ∈ pairSelectedLocalsAt G a S hS x.owner
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
    let q : Q := ⟨x.owner, p⟩
    refine ⟨.selected q, Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
      (congrArg GadgetVertex.local hp.symm))), ?_⟩
    rintro (r | f | v | _) h
    · have hr : x = assigned r := by simpa [assigned, pairMatchingBlockSupport] using h
      exact congrArg PairMatchingBlockIndex.selected (inj (hr.symm.trans hp.symm))
    · simp [pairMatchingBlockSupport] at h
    · obtain ⟨rfl, hn⟩ := (rem v).mp h
      exact (hn hx).elim
    · simp [pairMatchingBlockSupport] at h
  · refine ⟨.local x.owner, (rem _).mpr ⟨rfl, hx⟩, ?_⟩
    rintro (r | f | v | _) h
    · have hr : x = assigned r := by simpa [assigned, pairMatchingBlockSupport] using h
      subst x
      exact (hx (used r)).elim
    · simp [pairMatchingBlockSupport] at h
    · exact congrArg PairMatchingBlockIndex.local ((rem v).mp h).1.symm
    · simp [pairMatchingBlockSupport] at h

private theorem token_block (t : V ⊕ Fin (optionalTokenCount a)) :
    ∃! i, GadgetVertex.token t ∈ B i := by
  have loc (v : V) : GadgetVertex.token t ∈ B (.local v) ↔
      v ∈ pairOddOwnerSet G a S hS ∧ t = .inl v := by
    by_cases ho : (pairLocalRemainderAt G a S hS v).card % 2 = 1 <;>
      simp [pairMatchingBlockSupport, pairLocalBlockSupport, pairOddOwnerSet, ho]
  have rest : GadgetVertex.token t ∈ B .remainingTokens ↔
      t ∉ pairUsedLocalTokens G a S hS := by
    simp [pairMatchingBlockSupport, pairRemainingTokens]
  by_cases ht : t ∈ pairUsedLocalTokens G a S hS
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨.local v, (loc v).mpr ⟨hv, rfl⟩, ?_⟩
    rintro (q | f | w | _) h
    · simp [pairMatchingBlockSupport] at h
    · simp [pairMatchingBlockSupport] at h
    · exact congrArg PairMatchingBlockIndex.local (Sum.inl.inj ((loc w).mp h).2.symm)
    · exact ((rest.mp h) ht).elim
  · refine ⟨.remainingTokens, rest.mpr ht, ?_⟩
    rintro (q | f | w | _) h
    · simp [pairMatchingBlockSupport] at h
    · simp [pairMatchingBlockSupport] at h
    · obtain ⟨hw, rfl⟩ := (loc w).mp h
      exact (ht (Finset.mem_image.mpr ⟨w, hw, rfl⟩)).elim
    · rfl

theorem pairMatchingBlockSupport_partition (x : P06GadgetVertex G a) :
    ∃! i, x ∈ B i := by
  cases x with
  | port e b => exact port_block G a S hS e b
  | «local» x => exact local_block G a S hS x
  | token t => exact token_block G a S hS t

private theorem pair_block_clique (x y : P06GadgetVertex G a) (hadj : GadgetAdj G x y) :
    ({x, y} : Finset _).card % 2 = 0 ∧
    ∀ z ∈ ({x, y} : Finset _), ∀ w ∈ ({x, y} : Finset _), z ≠ w → GadgetAdj G z w := by
  have hne : x ≠ y := by
    rintro rfl
    exact gadgetAdj_irrefl G x hadj
  refine ⟨by simp [hne], ?_⟩
  intro z hz w hw h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (h rfl).elim
  · exact hadj
  · exact (gadgetAdj_symmetric G _ _).mp hadj
  · exact (h rfl).elim

private theorem blocks_even_clique (i : PairMatchingBlockIndex G S) :
    (B i).card % 2 = 0 ∧
      ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → GadgetAdj G x y := by
  cases i with
  | selected q =>
    apply pair_block_clique G a
    rcases q with ⟨v, ⟨⟨⟨e, b⟩, he⟩, hv⟩⟩
    subst v
    cases b
    · exact .inl (.leftCapacity e _)
    · exact .inl (.rightCapacity e _)
  | unselected e => exact pair_block_clique G a _ _ (.inl (.portPair e.1))
  | «local» v =>
    exact ⟨pairLocalBlockSupport_even G a S hS v,
      fun x hx y hy => pairLocalBlockSupport_clique G S hS v x y hx hy⟩
  | remainingTokens =>
    simp only [pairMatchingBlockSupport]
    constructor
    · rw [Finset.card_image_of_injective _ (fun _ _ h => GadgetVertex.token.inj h)]
      exact pairRemainingTokens_even G a S hS
    · intro x hx y hy h
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
      exact .inl (.tokenPair t u (fun he => h (congrArg GadgetVertex.token he)))

/-- Glue the even clique pairings while retaining support membership so each
port's prescribed role can be recovered from the resulting matching. -/
private theorem matching_respects_blocks :
    ∃ m : P06GadgetVertex G a → P06GadgetVertex G a,
      IsGadgetPerfectMatching G m ∧ ∀ x i, x ∈ B i → m x ∈ B i := by
  have part := pairMatchingBlockSupport_partition G a S hS
  have disj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    exact Finset.disjoint_left.mpr fun x hx hy => hij ((part x).unique hx hy)
  have pair (i : PairMatchingBlockIndex G S) :=
    finite_clique_support_matching (B i) (GadgetAdj G)
      (blocks_even_clique G a S hS i).1 (blocks_even_clique G a S hS i).2
  choose f hf using pair
  let rel (x y : P06GadgetVertex G a) := GadgetAdj G x y ∧ ∀ i, x ∈ B i → y ∈ B i
  have stay := fun i => extendSupportMate_stays (f i)
  have adj : ∀ i x, x ∈ B i → rel x (extendSupportMate (f i) x) := by
    intro i x hx
    refine ⟨extendSupportMate_adj (f i) (GadgetAdj G) (hf i).2.2 x hx, ?_⟩
    intro j hj
    rw [(part x).unique hj hx]
    exact stay i x hx
  obtain ⟨m, hinv, hfree, hrel⟩ := partitioned_involutions_glue B
    (fun x => (part x).exists) disj (fun i => extendSupportMate (f i)) stay
    (fun i => extendSupportMate_involutive (f i) (hf i).1)
    (fun i => extendSupportMate_free (f i) (hf i).2.1) rel adj
  exact ⟨m, ⟨hinv, hfree, fun x => (hrel x).1⟩, fun x => (hrel x).2⟩

/-- Every capacity-feasible edge set extends to a perfect matching of the
actual gadget, selecting precisely that set and paying its residual-odd cost. -/
theorem gadgetPerfectMatching_of_selected
    (hcapacity : ∀ v, pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v) :
    ∃ m : P06GadgetVertex G a → P06GadgetVertex G a,
      IsGadgetPerfectMatching G m ∧ selectedEdgesByMate G m = S ∧
      GadgetMatchingCost m =
        ∑ v, (a v - pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) % 2 := by
  obtain ⟨m, hm, stay⟩ := matching_respects_blocks G a S hcapacity
  have hs : selectedEdgesByMate G m = S := by
    ext e
    simp only [selectedEdgesByMate, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, j, hl, hr⟩
      by_contra he
      have h := stay (.port e false) (.unselected ⟨e, he⟩)
        (by simp [pairMatchingBlockSupport])
      simp [pairMatchingBlockSupport, hl] at h
    · intro he
      rcases edge_ports_classification G e m hm.1 hm.2.2 with ⟨hl, _⟩ | hs
      · let p : SelectedIncidences G S := ⟨(e, false), he⟩
        have h := stay (.port e false) (.selected (selectedIncidenceFibersEquiv G S p))
          (by simp [pairMatchingBlockSupport, selectedIncidenceFibersEquiv, p])
        simp [pairMatchingBlockSupport, hl, selectedIncidenceFibersEquiv, p] at h
      · exact hs
  refine ⟨m, hm, hs, ?_⟩
  rw [gadgetMatchingCost_eq_selected_residual G m hm, hs]


end Forward

section Optimum

variable (a : V → ℕ)

def selectedResidualCost (S : Finset E) : ℕ :=
  ∑ v, (a v - pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v) % 2

def feasibleEdgeSets : Finset (Finset E) :=
  Finset.univ.filter fun S : Finset E =>
    ∀ v, pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ a v

noncomputable def perfectGadgetMatchings :
    Finset (P06GadgetVertex G a → P06GadgetVertex G a) :=
  Finset.univ.filter (IsGadgetPerfectMatching G)

theorem feasibleEdgeSets_nonempty : (feasibleEdgeSets G a).Nonempty := by
  exact ⟨∅, by simp [feasibleEdgeSets, pairIPSSelectedDegree]⟩

theorem perfectGadgetMatchings_nonempty : (perfectGadgetMatchings G a).Nonempty := by
  obtain ⟨m, hm, _⟩ := gadgetPerfectMatching_of_selected G a ∅
    (by simp [pairIPSSelectedDegree])
  exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩

theorem matching_selected_feasible (m : P06GadgetVertex G a → P06GadgetVertex G a)
    (hm : IsGadgetPerfectMatching G m) :
    ∀ v, pairIPSSelectedDegree G (fun e => if e ∈ selectedEdgesByMate G m then 1 else 0) v ≤ a v := by
  intro v
  rw [← selectedIncidencesAt_card_eq_selectedDegree]
  exact (selectedEdgesByMate_capacity G m hm v).trans (min_le_left _ _)

/-- Exact equality of the two finite sets of attainable costs. -/
theorem gadgetMatchingCosts_eq_selectedCosts :
    (perfectGadgetMatchings G a).image GadgetMatchingCost =
      (feasibleEdgeSets G a).image (selectedResidualCost G a) := by
  ext c
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    have hp := (Finset.mem_filter.mp hm).2
    exact Finset.mem_image.mpr ⟨selectedEdgesByMate G m,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, matching_selected_feasible G a m hp⟩,
      (gadgetMatchingCost_eq_selected_residual G m hp).symm⟩
  · intro h
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨m, hm, _, hc⟩ := gadgetPerfectMatching_of_selected G a S (Finset.mem_filter.mp hS).2
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hc⟩

noncomputable def minSelectedCost : ℕ :=
  ((feasibleEdgeSets G a).image (selectedResidualCost G a)).min'
    ((feasibleEdgeSets_nonempty G a).image _)

noncomputable def minGadgetMatchingCost : ℕ :=
  ((perfectGadgetMatchings G a).image GadgetMatchingCost).min'
    ((perfectGadgetMatchings_nonempty G a).image _)

theorem minGadgetMatchingCost_eq_minSelectedCost :
    minGadgetMatchingCost G a = minSelectedCost G a := by
  unfold minGadgetMatchingCost minSelectedCost
  simp only [gadgetMatchingCosts_eq_selectedCosts]

theorem minGadgetMatchingCost_attained :
    ∃ m : P06GadgetVertex G a → P06GadgetVertex G a,
      IsGadgetPerfectMatching G m ∧ GadgetMatchingCost m = minGadgetMatchingCost G a := by
  obtain ⟨m, hm, hc⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((perfectGadgetMatchings G a).image GadgetMatchingCost)
    ((perfectGadgetMatchings_nonempty G a).image _))
  exact ⟨m, (Finset.mem_filter.mp hm).2, hc⟩

/-- Reducing multiplicities modulo two preserves all residual parities,
including when the resulting simple selection is empty. -/
theorem pairIPS_mod_two_selection (beta : E → ℕ)
    (hcap : ∀ v, pairIPSSelectedDegree G beta v ≤ a v) :
    ∃ S ∈ feasibleEdgeSets G a,
      (∑ v, a v) + selectedResidualCost G a S = 2 * pairIPSSourceDegree G a beta := by
  let S := Finset.univ.filter fun e => beta e % 2 = 1
  let b (e : E) := if e ∈ S then 1 else 0
  have hb (e : E) : b e = beta e % 2 := by
    simp only [b, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> omega
  have le (v : V) : pairIPSSelectedDegree G b v ≤ pairIPSSelectedDegree G beta v := by
    unfold pairIPSSelectedDegree
    apply Nat.add_le_add <;> apply Finset.sum_le_sum <;> intro e _ <;>
      rw [hb] <;> split <;> omega
  have parity (v : V) : pairIPSSelectedDegree G b v % 2 = pairIPSSelectedDegree G beta v % 2 := by
    have aux (f : E → V) :
        (∑ e, if v = f e then b e else 0) % 2 =
          (∑ e, if v = f e then beta e else 0) % 2 := by
      rw [Finset.sum_nat_mod Finset.univ 2 (fun e => if v = f e then beta e else 0)]
      apply congrArg (· % 2)
      apply Finset.sum_congr rfl
      intro e _
      rw [hb]
      split <;> simp
    unfold pairIPSSelectedDegree
    rw [Nat.add_mod, aux G.left, aux G.right, ← Nat.add_mod]
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => (le v).trans (hcap v)⟩, ?_⟩
  rw [pairIPS_objective_twice G a beta hcap]
  apply congrArg ((∑ v, a v) + ·)
  apply Finset.sum_congr rfl
  intro v _
  change (a v - pairIPSSelectedDegree G b v) % 2 = _
  have := parity v
  have := le v
  have := hcap v
  omega

/-- Extract a nonzero feasible multiplicity vector directly from any matching.
Only an empty selection needs the one- or two-copy edge repair. -/
theorem matching_nonempty_beta (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v)
    (m : P06GadgetVertex G a → P06GadgetVertex G a) (hm : IsGadgetPerfectMatching G m) :
    ∃ beta : E → ℕ, (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      2 * pairIPSSourceDegree G a beta ≤ (∑ v, a v) + GadgetMatchingCost m := by
  let b (e : E) := if e ∈ selectedEdgesByMate G m then 1 else 0
  have hc : ∀ v, pairIPSSelectedDegree G b v ≤ a v := matching_selected_feasible G a m hm
  have hobj : 2 * pairIPSSourceDegree G a b = (∑ v, a v) + GadgetMatchingCost m := by
    rw [pairIPS_objective_twice G a b hc, gadgetMatchingCost_eq_selected_residual G m hm]
  rw [← hobj]
  by_cases hn : ∃ e, b e ≠ 0
  · exact ⟨b, hc, hn, le_rfl⟩
  · push Not at hn
    obtain ⟨beta, hcap, hne', hle⟩ := pairIPS_empty_objective_repair G a hne hpositive
    refine ⟨beta, hcap, hne', ?_⟩
    rw [show b = fun _ => 0 from funext hn]
    exact Nat.mul_le_mul_left 2 hle

theorem pairIPSOptimalSourceDegree_twice_matching (hne : Nonempty E)
    (hpositive : ∀ v, 1 ≤ a v) :
    2 * pairIPSOptimalSourceDegree G a hne hpositive =
      (∑ v, a v) + minGadgetMatchingCost G a := by
  apply Nat.le_antisymm
  · obtain ⟨m, hm, hmin⟩ := minGadgetMatchingCost_attained G a
    obtain ⟨b, hc, hn, hle⟩ := matching_nonempty_beta G a hne hpositive m hm
    rw [← hmin]
    exact (Nat.mul_le_mul_left 2
      (pairIPSOptimalSourceDegree_le_feasible G a hne hpositive b hc hn)).trans hle
  · obtain ⟨b, hc, _, hb⟩ := pairIPSOptimalSourceBeta_attained G a hne hpositive
    obtain ⟨S, hS, heq⟩ := pairIPS_mod_two_selection G a b hc
    rw [← hb, ← heq, minGadgetMatchingCost_eq_minSelectedCost]
    exact Nat.add_le_add_left (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)) _

theorem minMatching_lower_bound_actual (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v)
    (p : MvPolynomial (PairIPSVar V E) ℤ)
    (heval : MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) p =
      ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v) :
    (∑ v, a v) + minGadgetMatchingCost G a ≤ 2 * p.totalDegree := by
  rw [← pairIPSOptimalSourceDegree_twice_matching G a hne hpositive]
  exact Nat.mul_le_mul_left 2 (pairIPSOptimalSourceDegree_le_actual G a hne hpositive p heval)

/-- A minimum matching supplies an actual zero-slot certificate attaining
the universal degree lower bound for this integer pair-product system. -/
theorem minMatching_exact_certificate (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v)
    (m : P06GadgetVertex G a → P06GadgetVertex G a) (hm : IsGadgetPerfectMatching G m)
    (hmin : GadgetMatchingCost m = minGadgetMatchingCost G a) :
    ∃ beta : E → ℕ, (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      MvPolynomial.eval₂ MvPolynomial.C
        (fun slot => match slot with
          | .q v => MvPolynomial.X v
          | .z _ => 0
          | .w _ => 0) (pairIPSCert G a beta) = 0 ∧
      MvPolynomial.eval₂ MvPolynomial.C (pairIPSSourceSubst G) (pairIPSCert G a beta) =
        ∏ v : V, (MvPolynomial.X v : MvPolynomial V ℤ) ^ a v ∧
      2 * (pairIPSCert G a beta).totalDegree = (∑ v, a v) + GadgetMatchingCost m := by
  obtain ⟨b, hc, hn, hle⟩ := matching_nonempty_beta G a hne hpositive m hm
  have hev := pairIPSCert_source_eval G a b hc
  refine ⟨b, hc, hn, pairIPSCert_zero_eval G a b hn, hev, ?_⟩
  apply Nat.le_antisymm
  · exact (Nat.mul_le_mul_left 2 (pairIPSCert_totalDegree_le G a b)).trans hle
  · rw [hmin]
    exact minMatching_lower_bound_actual G a hne hpositive _ hev


end Optimum

end P06PairMatching

namespace P06PairMatching
open MvPolynomial

variable {V E : Type*} (G : PairEdgeSystem V E)

noncomputable def pairIPSSourceSubstF2 : PairIPSVar V E → MvPolynomial V (ZMod 2)
  | .q v => X v
  | .z e => X (G.left e) * X (G.right e)
  | .w v => X v ^ 2 - X v

noncomputable def pairIPSZeroSubstF2 : PairIPSVar V E → MvPolynomial V (ZMod 2)
  | .q v => X v
  | .z _ => 0
  | .w _ => 0

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Keep only the capacity and the single excess-parity bit of a binary
exponent. The original sum of exponents is still used in the degree formula. -/
def gadgetExponent (a : V → ℕ) (v : V) : ℕ :=
  min (a v) (G.degree v) + (a v - min (a v) (G.degree v)) % 2

/-- Count unordered edges of the simple graph whose adjacency is `GadgetAdj`. -/
noncomputable def gadgetEdgeCount (a : V → ℕ) : ℕ :=
  Nat.card (P06GadgetGraph G : SimpleGraph (P06GadgetVertex G a)).edgeSet

def PairMatchingF2Statement (a : V → ℕ) : Prop :=
    IsLeast {d : ℕ | ∃ p : MvPolynomial (PairIPSVar V E) (ZMod 2),
      eval₂ C pairIPSZeroSubstF2 p = 0 ∧
      eval₂ C (pairIPSSourceSubstF2 G) p = (∏ v, (X v : MvPolynomial V (ZMod 2)) ^ a v) ∧
      p.totalDegree = d}
      (((∑ v, a v) + minGadgetMatchingCost G (gadgetExponent G a)) / 2) ∧
    (∀ v, gadgetExponent G a v ≤ G.degree v + 1) ∧
    optionalTokenCount (gadgetExponent G a) ≤ 1 ∧
    Fintype.card (P06GadgetVertex G (gadgetExponent G a)) ≤
      4 * (Fintype.card V + Fintype.card E) ∧
    gadgetEdgeCount G (gadgetExponent G a) ≤ 16 * (Fintype.card V + Fintype.card E) ^ 2

end P06PairMatching


