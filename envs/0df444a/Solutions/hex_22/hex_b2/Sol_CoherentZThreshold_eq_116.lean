-- Prove2me | solution 1 for CoherentZThreshold.eq_116
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:31:19.516011+00:00
-- url     : https://prove2.me/submissions/03a9bf42-4213-4f77-974d-1714bf8568eb

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

open CoherentZThreshold

namespace P2M_22b26958

attribute [local instance] Classical.propDecidable

/-- One step inside `S` along an edge of `G_X`. -/
def step {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n)) (a b : Fin n) :
    Prop :=
  a ∈ S ∧ b ∈ S ∧ (adjGraph H).Adj a b

/-- Reachability inside `S`. -/
def RS {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (step H S)

/-- The connected component of `x` in `S`. -/
noncomputable def comp {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  S.filter (fun y => RS H S x y)

variable {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))

lemma mem_comp {x y : Fin n} : y ∈ comp H S x ↔ y ∈ S ∧ RS H S x y := by
  unfold comp
  rw [Finset.mem_filter]

lemma mem_comp_self {x : Fin n} (hx : x ∈ S) : x ∈ comp H S x :=
  (mem_comp H S).2 ⟨hx, Relation.ReflTransGen.refl⟩

lemma RS_symm {x y : Fin n} (h : RS H S x y) : RS H S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

lemma RS_trans {x y z : Fin n} (h1 : RS H S x y) (h2 : RS H S y z) : RS H S x z :=
  Relation.ReflTransGen.trans h1 h2

lemma comp_subset (x : Fin n) : comp H S x ⊆ S := fun y hy => ((mem_comp H S).1 hy).1

lemma comp_closed (x : Fin n) :
    ∀ a ∈ comp H S x, ∀ b ∈ S, (adjGraph H).Adj a b → b ∈ comp H S x := by
  intro a ha b hb hab
  obtain ⟨haS, hxa⟩ := (mem_comp H S).1 ha
  exact (mem_comp H S).2 ⟨hb, Relation.ReflTransGen.tail hxa ⟨haS, hb, hab⟩⟩

lemma comp_eq_of_mem {x y : Fin n} (hy : y ∈ comp H S x) : comp H S y = comp H S x := by
  obtain ⟨-, hxy⟩ := (mem_comp H S).1 hy
  ext z
  rw [mem_comp, mem_comp]
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, RS_trans H S hxy hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, RS_trans H S (RS_symm H S hxy) hxz⟩

lemma comp_connected {x : Fin n} (hx : x ∈ S) : IsConnectedSet H (comp H S x) := by
  have key : ∀ a, ∀ (ha : a ∈ comp H S x),
      ((adjGraph H).induce (comp H S x : Set (Fin n))).Reachable
        ⟨x, mem_comp_self H S hx⟩ ⟨a, ha⟩ := by
    intro a ha
    have hRS : RS H S x a := ((mem_comp H S).1 ha).2
    revert ha
    induction hRS with
    | refl => intro ha; rfl
    | tail hxb hbc ih =>
      rename_i b c
      intro hc
      have hb : b ∈ comp H S x := (mem_comp H S).2 ⟨hbc.1, hxb⟩
      refine (ih hb).trans (SimpleGraph.Adj.reachable ?_)
      exact hbc.2.2
  intro a b
  exact ((key a.1 a.2).symm).trans (key b.1 b.2)

lemma syndrome_closed (γ : Finset (Fin n)) (hsub : γ ⊆ S)
    (hcl : ∀ a ∈ γ, ∀ b ∈ S, (adjGraph H).Adj a b → b ∈ γ)
    (hS : H *ᵥ indicator S = 0) : H *ᵥ indicator γ = 0 := by
  ext i
  have hSi := congrFun hS i
  simp only [Matrix.mulVec, dotProduct, indicator, Pi.zero_apply, mul_ite, mul_one,
    mul_zero] at hSi ⊢
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hSi ⊢
  by_cases h0 : ∀ x ∈ γ, H i x = 0
  · exact Finset.sum_eq_zero h0
  · obtain ⟨x0, hx0, hx0'⟩ : ∃ x ∈ γ, H i x ≠ 0 := by
      by_contra hcon
      exact h0 (fun x hx => not_not.mp fun h' => hcon ⟨x, hx, h'⟩)
    rw [Finset.sum_subset hsub]
    · exact hSi
    · intro x hxS hxγ
      by_contra hx
      apply hxγ
      apply hcl x0 hx0 x hxS
      rw [adjGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hxγ (h ▸ hx0), Or.inl ⟨i, hx0', hx⟩⟩

lemma comp_polymer {x : Fin n} (hx : x ∈ S) (hS : H *ᵥ indicator S = 0) :
    IsPolymer H (comp H S x) :=
  ⟨⟨x, mem_comp_self H S hx⟩, comp_connected H S hx,
    syndrome_closed H S _ (comp_subset H S x) (comp_closed H S x) hS⟩

/-- A connected set closed in `S` is the component of any of its points. -/
lemma eq_comp_of_closed (γ : Finset (Fin n)) (hconn : IsConnectedSet H γ) (hsub : γ ⊆ S)
    (hcl : ∀ a ∈ γ, ∀ b ∈ S, (adjGraph H).Adj a b → b ∈ γ) {x : Fin n} (hx : x ∈ γ) :
    γ = comp H S x := by
  ext y
  rw [mem_comp]
  constructor
  · intro hy
    refine ⟨hsub hy, ?_⟩
    have hr := hconn ⟨x, hx⟩ ⟨y, hy⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have := Relation.ReflTransGen.lift (p := step H S) (Subtype.val : ↥(γ : Set (Fin n)) → Fin n)
      (fun a b hab => ⟨hsub a.2, hsub b.2, hab⟩) _ _ hr
    exact this
  · rintro ⟨-, hxy⟩
    induction hxy with
    | refl => exact hx
    | tail _ hbc ih => exact hcl _ ih _ hbc.2.1 hbc.2.2

lemma sum_indicator_eq {ι : Type*} (Γ : Finset ι) (f : ι → Finset (Fin n))
    (hd : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → Disjoint (f a) (f b)) :
    ∑ a ∈ Γ, indicator (f a) = indicator (Γ.biUnion f) := by
  ext j
  simp only [Finset.sum_apply, indicator, Finset.mem_biUnion]
  by_cases h : ∃ a ∈ Γ, j ∈ f a
  · obtain ⟨a, ha, hja⟩ := h
    rw [if_pos ⟨a, ha, hja⟩, Finset.sum_eq_single a]
    · simp [hja]
    · intro b hb hba
      rw [if_neg]
      intro hjb
      exact Finset.disjoint_left.mp (hd a ha b hb (Ne.symm hba)) hja hjb
    · intro ha'
      exact absurd ha ha'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    exact fun hja => h ⟨a, ha, hja⟩

lemma supp_indicator {N : ℕ} (U : Finset (Fin N)) : supp (indicator U) = U := by
  ext j
  have e : j ∈ supp (indicator U) ↔ indicator U j = 1 := by
    unfold supp
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [e]
  unfold indicator
  by_cases h : j ∈ U
  · simp [h]
  · rw [if_neg h]
    exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩

lemma indicator_supp {N : ℕ} (c : F2Vec N) : indicator (supp c) = c := by
  ext j
  simp only [indicator, supp, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact (this _ h).symm

lemma compat_props {Γ : Finset (Polymer H)}
    (hΓ : RandKSATSample.Main.IsCompatibleFamily (Incompatible H) Γ) :
    ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → Disjoint γ.1 γ'.1 ∧ ¬ AdjacentSets H γ.1 γ'.1 := by
  intro γ hγ γ' hγ' hne
  have := hΓ γ hγ γ' hγ' hne
  unfold Incompatible at this
  exact not_not.mp this

lemma eq_comp_of_family {Γ : Finset (Polymer H)}
    (hΓ : RandKSATSample.Main.IsCompatibleFamily (Incompatible H) Γ)
    (hU : Γ.biUnion (fun γ => γ.1) = S) {γ : Polymer H} (hγ : γ ∈ Γ) {x : Fin n}
    (hx : x ∈ γ.1) : γ.1 = comp H S x := by
  have hsub : γ.1 ⊆ S := by
    intro y hy
    rw [← hU]
    exact Finset.mem_biUnion.2 ⟨γ, hγ, hy⟩
  apply eq_comp_of_closed H S γ.1 γ.2.2.1 hsub _ hx
  intro a ha b hb hab
  rw [← hU] at hb
  obtain ⟨γ', hγ', hb'⟩ := Finset.mem_biUnion.1 hb
  by_cases he : γ = γ'
  · rw [he]
    exact hb'
  · exact absurd ⟨a, ha, b, hb', hab⟩ (compat_props H hΓ γ hγ γ' hγ' he).2

lemma family_unique {Γ₁ Γ₂ : Finset (Polymer H)}
    (h1 : RandKSATSample.Main.IsCompatibleFamily (Incompatible H) Γ₁)
    (h2 : RandKSATSample.Main.IsCompatibleFamily (Incompatible H) Γ₂)
    (hU1 : Γ₁.biUnion (fun γ => γ.1) = S) (hU2 : Γ₂.biUnion (fun γ => γ.1) = S) :
    Γ₁ ⊆ Γ₂ := by
  intro γ hγ
  obtain ⟨x, hx⟩ := γ.2.1
  have hxS : x ∈ S := by
    rw [← hU1]
    exact Finset.mem_biUnion.2 ⟨γ, hγ, hx⟩
  rw [← hU2] at hxS
  obtain ⟨γ', hγ', hx'⟩ := Finset.mem_biUnion.1 hxS
  have e1 := eq_comp_of_family H S h1 hU1 hγ hx
  have e2 := eq_comp_of_family H S h2 hU2 hγ' hx'
  have : γ = γ' := Subtype.ext (e1.trans e2.symm)
  rw [this]
  exact hγ'

lemma biUnion_of_sum {Γ : Finset (Polymer H)}
    (hΓ : RandKSATSample.Main.IsCompatibleFamily (Incompatible H) Γ) {c : F2Vec n}
    (hc : ∑ γ ∈ Γ, indicator γ.1 = c) : Γ.biUnion (fun γ => γ.1) = supp c := by
  rw [sum_indicator_eq Γ (fun γ => γ.1) (fun a ha b hb hab => (compat_props H hΓ a ha b hb hab).1)]
    at hc
  rw [← hc, supp_indicator]

end P2M_22b26958

open P2M_22b26958

theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ Γ : Finset (Polymer C.HX),
      RandKSATSample.Main.IsCompatibleFamily (Incompatible C.HX) Γ →
        C.HX *ᵥ ∑ γ ∈ Γ, indicator γ.1 = 0) ∧
    (∀ c : F2Vec n, C.HX *ᵥ c = 0 →
      ∃! Γ : Finset (Polymer C.HX),
        RandKSATSample.Main.IsCompatibleFamily (Incompatible C.HX) Γ ∧ ∑ γ ∈ Γ, indicator γ.1 = c) ∧
    (∀ (α μ : F2Vec k) (x : F2Vec mX), Xi C θ α μ x = polymerPartition C θ α μ x) := by
  classical
  have part1 : ∀ Γ : Finset (Polymer C.HX),
      C.HX *ᵥ ∑ γ ∈ Γ, indicator γ.1 = 0 := by
    intro Γ
    rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero (fun γ _ => γ.2.2.2)
  have part2 : ∀ c : F2Vec n, C.HX *ᵥ c = 0 →
      ∃! Γ : Finset (Polymer C.HX),
        RandKSATSample.Main.IsCompatibleFamily (Incompatible C.HX) Γ ∧
          ∑ γ ∈ Γ, indicator γ.1 = c := by
    intro c hc
    set S := supp c with hSdef
    have hS : C.HX *ᵥ indicator S = 0 := by rw [hSdef, indicator_supp]; exact hc
    set Γ₀ : Finset (Polymer C.HX) :=
      Finset.univ.filter (fun γ => ∃ x ∈ S, γ.1 = comp C.HX S x) with hΓ₀
    have hcompat : RandKSATSample.Main.IsCompatibleFamily (Incompatible C.HX) Γ₀ := by
      intro γ hγ γ' hγ' hne
      simp only [hΓ₀, Finset.mem_filter, Finset.mem_univ, true_and] at hγ hγ'
      obtain ⟨x, hxS, hx⟩ := hγ
      obtain ⟨x', hx'S, hx'⟩ := hγ'
      have key : ∀ y, y ∈ γ.1 → y ∈ γ'.1 → False := by
        intro y hy hy'
        rw [hx] at hy
        rw [hx'] at hy'
        apply hne
        apply Subtype.ext
        rw [hx, hx', ← comp_eq_of_mem C.HX S hy, ← comp_eq_of_mem C.HX S hy']
      unfold Incompatible
      rw [not_not]
      refine ⟨Finset.disjoint_left.2 key, ?_⟩
      rintro ⟨a, ha, b, hb, hab⟩
      have hbS : b ∈ S := by
        rw [hx'] at hb
        exact comp_subset C.HX S x' hb
      have hb2 : b ∈ γ.1 := by
        rw [hx] at ha ⊢
        exact comp_closed C.HX S x a ha b hbS hab
      exact key b hb2 hb
    have hU : Γ₀.biUnion (fun γ => γ.1) = S := by
      ext y
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨γ, hγ, hy⟩
        simp only [hΓ₀, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        obtain ⟨x, -, hx⟩ := hγ
        rw [hx] at hy
        exact comp_subset C.HX S x hy
      · intro hy
        refine ⟨⟨comp C.HX S y, comp_polymer C.HX S hy hS⟩, ?_, mem_comp_self C.HX S hy⟩
        simp only [hΓ₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨y, hy, rfl⟩
    have hsum : ∑ γ ∈ Γ₀, indicator γ.1 = c := by
      rw [sum_indicator_eq Γ₀ (fun γ => γ.1)
        (fun a ha b hb hab => (compat_props C.HX hcompat a ha b hb hab).1), hU, hSdef,
        indicator_supp]
    refine ⟨Γ₀, ⟨hcompat, hsum⟩, ?_⟩
    rintro Γ ⟨hΓ, hΓsum⟩
    have hUΓ : Γ.biUnion (fun γ => γ.1) = S := biUnion_of_sum C.HX hΓ hΓsum
    exact Finset.Subset.antisymm (family_unique C.HX S hΓ hcompat hUΓ hU)
      (family_unique C.HX S hcompat hΓ hU hUΓ)
  refine ⟨fun Γ _ => part1 Γ, part2, ?_⟩
  intro α μ x
  symm
  unfold polymerPartition RandKSATSample.Main.partitionFn Xi
  apply Finset.sum_bij (fun Γ _ => ∑ γ ∈ Γ, indicator γ.1)
  · intro Γ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact part1 Γ
  · intro Γ₁ h1 Γ₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hc : C.HX *ᵥ ∑ γ ∈ Γ₂, indicator γ.1 = 0 := part1 Γ₂
    exact (part2 _ hc).unique ⟨h1, heq⟩ ⟨h2, rfl⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨Γ, ⟨hΓ1, hΓ2⟩, -⟩ := part2 c hc
    refine ⟨Γ, ?_, hΓ2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hΓ1
  · intro Γ hΓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ
    have hd := fun a ha b hb hab => (compat_props C.HX hΓ a ha b hb hab).1
    rw [sum_indicator_eq Γ (fun γ => γ.1) hd, supp_indicator, Finset.prod_biUnion]
    · rfl
    · intro a ha b hb hab
      exact hd a ha b hb hab
