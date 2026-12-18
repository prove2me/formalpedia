-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_3_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:31:21.968793+00:00
-- url     : https://prove2.me/submissions/f531a18b-335e-41ad-bdb6-c18255abfabc

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision
import Theorems.hex_c1.hex_6c.Thm_TransvCZAlmostGood_proposition_3_9

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open TransvCZAlmostGood
open Classical

namespace P311

variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]

lemma dim_sd (ρ : SD X) : dim ρ = ρ.1.card - 1 := rfl

lemma card_pos_sd (ρ : SD X) : 0 < ρ.1.card := Finset.card_pos.mpr ρ.2.1

lemma lt_sd {ρ ρ' : SD X} : ρ' < ρ ↔ ρ'.1 ⊂ ρ.1 := Iff.rfl

lemma joined_sd {ρ ρ' : SD X} : TransvCZAlmostGood.Joined ρ' ρ ↔ ρ'.1 ⊂ ρ.1 ∧ ρ.1.card = ρ'.1.card + 1 := by
  unfold TransvCZAlmostGood.Joined
  rw [lt_sd, dim_sd, dim_sd]
  have h1 := card_pos_sd ρ
  have h2 := card_pos_sd ρ'
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩

/-- a cell of `sd X` built from a nonempty subset of a simplex -/
def sub (ρ : SD X) (s : Finset X) (hs : s ⊆ ρ.1) (hne : s.Nonempty) : SD X :=
  ⟨s, (sdOSC X).down ρ.1 ρ.2 s hs hne⟩

variable (hX : IsRegularCellPoset X)
include hX

lemma dim_le_of_le {σ τ : X} (h : σ ≤ τ) : dim σ ≤ dim τ := hX.dim_strictMono.monotone h

lemma eq_of_le_dim {σ τ : X} (h : σ ≤ τ) (hd : dim σ = dim τ) : σ = τ := by
  rcases h.lt_or_eq with h | h
  · have := hX.dim_strictMono h; omega
  · exact h

/-- the boundary of a single cell vanishes only in dimension `0` -/
lemma bdry_single_ne (τ : X) (hτ : dim τ ≠ 0) :
    bdry (ZMod 2) (Pi.single τ (1 : ZMod 2)) ≠ 0 := by
  intro h0
  obtain ⟨y, hy, hby⟩ := hX.acyclic τ (dim τ) (Pi.single τ 1)
    (fun σ hσ => by
      by_cases hστ : σ = τ
      · subst hστ; exact ⟨le_refl _, rfl⟩
      · exact absurd (by simp [Pi.single_apply, hστ]) hσ)
    h0 (fun h => absurd h hτ)
  have hy0 : y = 0 := by
    funext σ
    by_contra hne
    obtain ⟨h1, h2⟩ := hy σ hne
    have := dim_le_of_le hX h1
    omega
  rw [hy0, map_zero] at hby
  have := congrFun hby τ
  simp at this

lemma exists_vertex (σ : X) : ∃ v : X, v ≤ σ ∧ dim v = 0 := by
  have hne : (Finset.univ.filter (· ≤ σ)).Nonempty := ⟨σ, by simp⟩
  obtain ⟨μ, hμmem, hmin⟩ := (Finset.univ.filter (· ≤ σ)).exists_minimal hne
  have hμ : μ ≤ σ := by simpa using hμmem
  refine ⟨μ, hμ, ?_⟩
  have hnone : ∀ τ : X, ¬ τ < μ := by
    intro τ hτ
    have hτmem : τ ∈ Finset.univ.filter (· ≤ σ) := by simp [le_trans hτ.le hμ]
    exact absurd (hmin hτmem hτ.le) (fun h => lt_irrefl _ (lt_of_lt_of_le hτ h))
  by_contra hd
  apply bdry_single_ne hX μ hd
  funext τ
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro σ' hσ'
  have hσ'' : τ < σ' := by
    rw [Finset.mem_filter] at hσ'
    exact hσ'.2.1
  by_cases h : σ' = μ
  · subst h; exact absurd hσ'' (hnone τ)
  · simp [Pi.single_apply, h]


omit hX

/-- boundary of a basis vector, for any cell poset -/
lemma bdry_single {Y : Type} [PartialOrder Y] [Fintype Y] [CellPoset Y] (K : Type) [Field K] (y : Y) :
    bdry K (Pi.single y (1 : K)) = ∑ y' ∈ Finset.univ.filter (fun y' => TransvCZAlmostGood.Joined y' y),
      Pi.single y' (1 : K) := by
  funext z
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- facets of a simplex with at least two vertices -/
lemma card_facets (ρ : SD X) (h : 2 ≤ ρ.1.card) :
    (Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ)).card = ρ.1.card := by
  symm
  apply Finset.card_bij (fun a ha => sub ρ (ρ.1.erase a) (Finset.erase_subset _ _)
    (by rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega))
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [joined_sd]
    refine ⟨Finset.erase_ssubset ha, ?_⟩
    show ρ.1.card = (ρ.1.erase a).card + 1
    rw [Finset.card_erase_of_mem ha]; omega
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : ρ.1.erase a₁ = ρ.1.erase a₂ := congrArg Subtype.val heq
    by_contra hne
    have : a₂ ∈ ρ.1.erase a₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, ha₂⟩
    rw [h1] at this
    simp at this
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [joined_sd] at hb
    obtain ⟨a, haρ, hab⟩ := Finset.exists_of_ssubset hb.1
    refine ⟨a, haρ, ?_⟩
    apply Subtype.ext
    show ρ.1.erase a = b.1
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hab (h ▸ hx), hb.1.subset hx⟩
    · rw [Finset.card_erase_of_mem haρ]; omega

/-- the number of intermediate simplices is even -/
lemma count_mid (ρ ρ'' : SD X) :
    Even (Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ'' ρ' ∧
      TransvCZAlmostGood.Joined ρ' ρ)).card := by
  by_cases h : ∃ ρ' : SD X, TransvCZAlmostGood.Joined ρ'' ρ' ∧ TransvCZAlmostGood.Joined ρ' ρ
  · obtain ⟨ρ0, h1, h2⟩ := h
    rw [joined_sd] at h1 h2
    have hsub : ρ''.1 ⊂ ρ.1 := h1.1.trans h2.1
    have hcard : ρ.1.card = ρ''.1.card + 2 := by omega
    have hc : (Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ'' ρ' ∧
        TransvCZAlmostGood.Joined ρ' ρ)).card = (ρ.1 \ ρ''.1).card := by
      symm
      apply Finset.card_bij (fun a ha => sub ρ (insert a ρ''.1)
        (Finset.insert_subset (Finset.mem_sdiff.mp ha).1 hsub.subset) (Finset.insert_nonempty _ _))
      · intro a ha
        have ha' := Finset.mem_sdiff.mp ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [joined_sd, joined_sd]
        have hci : (insert a ρ''.1).card = ρ''.1.card + 1 := Finset.card_insert_of_notMem ha'.2
        refine ⟨⟨Finset.ssubset_insert ha'.2, ?_⟩, ⟨?_, ?_⟩⟩
        · show (insert a ρ''.1).card = ρ''.1.card + 1
          exact hci
        · show insert a ρ''.1 ⊂ ρ.1
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset ha'.1 hsub.subset, ?_⟩
          intro heq
          have := congrArg Finset.card heq
          omega
        · show ρ.1.card = (insert a ρ''.1).card + 1
          omega
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : insert a₁ ρ''.1 = insert a₂ ρ''.1 := congrArg Subtype.val heq
        have hmem : a₁ ∈ insert a₂ ρ''.1 := h1 ▸ Finset.mem_insert_self a₁ ρ''.1
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd h (Finset.mem_sdiff.mp ha₁).2
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [joined_sd, joined_sd] at hb
        obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := hb
        obtain ⟨a, hab, haρ''⟩ := Finset.exists_of_ssubset hb1
        refine ⟨a, Finset.mem_sdiff.mpr ⟨hb3.subset hab, haρ''⟩, ?_⟩
        apply Subtype.ext
        show insert a ρ''.1 = b.1
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset hab hb1.subset
        · rw [Finset.card_insert_of_notMem haρ'']; omega
    rw [hc, Finset.card_sdiff_of_subset hsub.subset, hcard]
    exact ⟨1, by omega⟩
  · push Not at h
    have : Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ'' ρ' ∧
        TransvCZAlmostGood.Joined ρ' ρ) = ∅ := by
      apply Finset.filter_false_of_mem
      intro ρ' _ ⟨h1, h2⟩
      exact h ρ' h1 h2
    rw [this, Finset.card_empty]
    exact ⟨0, rfl⟩

/-- `∂∂ = 0` on `sd X` over `𝔽₂`, in the form needed -/
lemma double_sum_zero {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (f : SD X → M) (ρ : SD X) :
    ∑ ρ' ∈ Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ),
      ∑ ρ'' ∈ Finset.univ.filter (fun ρ'' : SD X => TransvCZAlmostGood.Joined ρ'' ρ'), f ρ'' = 0 := by
  calc ∑ ρ' ∈ Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ),
        ∑ ρ'' ∈ Finset.univ.filter (fun ρ'' : SD X => TransvCZAlmostGood.Joined ρ'' ρ'), f ρ''
      = ∑ ρ' : SD X, ∑ ρ'' : SD X, (if TransvCZAlmostGood.Joined ρ'' ρ' ∧
          TransvCZAlmostGood.Joined ρ' ρ then f ρ'' else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ρ' _
        split_ifs with h1
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro ρ'' _
          by_cases h2 : TransvCZAlmostGood.Joined ρ'' ρ' <;> simp [h1, h2]
        · symm
          apply Finset.sum_eq_zero
          intro ρ'' _
          simp [h1]
    _ = ∑ ρ'' : SD X, ∑ ρ' : SD X, (if TransvCZAlmostGood.Joined ρ'' ρ' ∧
          TransvCZAlmostGood.Joined ρ' ρ then f ρ'' else 0) := Finset.sum_comm
    _ = ∑ ρ'' : SD X, (Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ'' ρ' ∧
          TransvCZAlmostGood.Joined ρ' ρ)).card • f ρ'' := by
        apply Finset.sum_congr rfl
        intro ρ'' _
        rw [← Finset.sum_filter, Finset.sum_const]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro ρ'' _
        obtain ⟨k, hk⟩ := count_mid ρ ρ''
        rw [hk, ← two_mul, mul_nsmul]
        have h2 : ∀ v : M, 2 • v = 0 := by
          intro v
          rw [two_nsmul]
          have : (2 : ZMod 2) • v = 0 := by
            rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
          rw [← this, two_smul]
        rw [h2, smul_zero]


/-- the invariants of the inductive construction -/
def Good (a : SD X → X → ZMod 2) (ρ : SD X) : Prop :=
  ChainIn (below (carrier ρ)) (dim ρ) (a ρ) ∧
  bdry (ZMod 2) (a ρ) = ∑ ρ' ∈ Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ), a ρ' ∧
  (dim ρ = 0 → ∑ σ, a ρ σ = 1)

lemma dim_lt_of_joined {ρ ρ' : SD X} (h : TransvCZAlmostGood.Joined ρ' ρ) : dim ρ' < dim ρ := by
  have := h.2; omega

include hX in
lemma bdry_single_vertex (v : X) (hv : dim v = 0) : bdry (ZMod 2) (Pi.single v (1 : ZMod 2)) = 0 := by
  rw [bdry_single]
  apply Finset.sum_eq_zero
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have := hy.2; omega

include hX in
lemma exists_good (k : ℕ) : ∃ a : SD X → X → ZMod 2, ∀ ρ : SD X, dim ρ ≤ k → Good a ρ := by
  induction k with
  | zero =>
    refine ⟨fun ρ => Pi.single (Classical.choose (exists_vertex hX (carrier ρ))) 1, ?_⟩
    intro ρ hρ
    have hρ0 : dim ρ = 0 := by omega
    obtain ⟨hv1, hv2⟩ := Classical.choose_spec (exists_vertex hX (carrier ρ))
    set v := Classical.choose (exists_vertex hX (carrier ρ))
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ
      have : σ = v := by
        by_contra h
        apply hσ
        have e : (Pi.single v (1 : ZMod 2) : X → ZMod 2) σ = 0 := by
          rw [Pi.single_apply, if_neg h]
        exact e
      subst this
      exact ⟨hv1, by rw [hv2, hρ0]⟩
    · show bdry (ZMod 2) (Pi.single v 1) = _
      rw [bdry_single_vertex hX v hv2]
      symm
      apply Finset.sum_eq_zero
      intro ρ' hρ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
      have := dim_lt_of_joined hρ'
      omega
    · intro _
      show ∑ σ, (Pi.single v (1 : ZMod 2)) σ = 1
      simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    set z : SD X → X → ZMod 2 := fun ρ =>
      ∑ ρ' ∈ Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ), a ρ' with hz
    have hex : ∀ ρ : SD X, dim ρ = k + 1 →
        ∃ y : X → ZMod 2, ChainIn (below (carrier ρ)) (dim ρ) y ∧ bdry (ZMod 2) y = z ρ := by
      intro ρ hρ
      have hface : ∀ ρ' ∈ Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ),
          dim ρ' = k ∧ Good a ρ' := by
        intro ρ' hρ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
        have h1 := hρ'.2
        have hk : dim ρ' = k := by omega
        exact ⟨hk, ha ρ' (le_of_eq hk)⟩
      rw [hρ]
      apply hX.acyclic (carrier ρ) k (z ρ)
      · intro τ hτ
        simp only [hz, Finset.sum_apply] at hτ
        obtain ⟨ρ', hρ'mem, hρ'τ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
        obtain ⟨hk, hgood⟩ := hface ρ' hρ'mem
        obtain ⟨h1, h2⟩ := hgood.1 τ hρ'τ
        have hle : ρ' ≤ ρ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'mem
          exact hρ'mem.1.le
        exact ⟨le_trans h1 (carrier_monotone hle), by rw [h2, hk]⟩
      · simp only [hz, map_sum]
        rw [Finset.sum_congr rfl (fun ρ' hρ' => (hface ρ' hρ').2.2.1)]
        exact double_sum_zero a ρ
      · intro hk0
        simp only [hz, Finset.sum_apply]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl (fun ρ' hρ' => (hface ρ' hρ').2.2.2 (by rw [(hface ρ' hρ').1, hk0]))]
        rw [Finset.sum_const, card_facets ρ (by rw [dim_sd] at hρ; have := card_pos_sd ρ; omega)]
        have : ρ.1.card = 2 := by rw [dim_sd] at hρ; have := card_pos_sd ρ; omega
        rw [this]
        rfl
    refine ⟨fun ρ => if dim ρ ≤ k then a ρ else
      Classical.epsilon (fun y : X → ZMod 2 => ChainIn (below (carrier ρ)) (dim ρ) y ∧ bdry (ZMod 2) y = z ρ), ?_⟩
    intro ρ hρ
    have hsum : ∀ ρ0 : SD X, dim ρ0 ≤ k + 1 →
        ∑ ρ' ∈ Finset.univ.filter (fun ρ' : SD X => TransvCZAlmostGood.Joined ρ' ρ0),
          (if dim ρ' ≤ k then a ρ' else
            Classical.epsilon (fun y : X → ZMod 2 => ChainIn (below (carrier ρ')) (dim ρ') y ∧
              bdry (ZMod 2) y = z ρ')) = z ρ0 := by
      intro ρ0 hρ0
      apply Finset.sum_congr rfl
      intro ρ' hρ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
      have := dim_lt_of_joined hρ'
      rw [if_pos (by omega)]
    by_cases hle : dim ρ ≤ k
    · obtain ⟨g1, g2, g3⟩ := ha ρ hle
      refine ⟨?_, ?_, ?_⟩
      · simp only [if_pos hle]; exact g1
      · simp only [if_pos hle]
        rw [hsum ρ hρ]
        exact g2
      · simp only [if_pos hle]; exact g3
    · have hρk : dim ρ = k + 1 := by omega
      have hspec := Classical.epsilon_spec (hex ρ hρk)
      refine ⟨?_, ?_, ?_⟩
      · simp only [if_neg hle]; exact hspec.1
      · simp only [if_neg hle]
        rw [hsum ρ hρ]
        exact hspec.2
      · intro h0; omega


/-! ### The approximate inverse over `K` -/

section overK

variable (K : Type) [Field K] [CharP K 2]

noncomputable def ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

noncomputable def mkA (a : SD X → X → ZMod 2) : (SD X → K) →ₗ[K] (X → K) where
  toFun f σ := ∑ ρ, f ρ * ι K (a ρ σ)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma mkA_single (a : SD X → X → ZMod 2) (ρ : SD X) :
    mkA K a (Pi.single ρ 1) = fun σ => ι K (a ρ σ) := by
  funext σ
  simp only [mkA, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

lemma bdry_cast (g : X → ZMod 2) :
    bdry K (fun σ => ι K (g σ)) = fun τ => ι K (bdry (ZMod 2) g τ) := by
  funext τ
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, map_sum]

include hX in
lemma exists_facet (τ : X) (hτ : dim τ ≠ 0) : ∃ τ' : X, TransvCZAlmostGood.Joined τ' τ := by
  have h := bdry_single_ne hX τ hτ
  by_contra hcon
  push Not at hcon
  apply h
  rw [bdry_single]
  apply Finset.sum_eq_zero
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  exact absurd hy (hcon y)

lemma bdry_single_apply (τ τ' : X) (h : TransvCZAlmostGood.Joined τ' τ) :
    bdry K (Pi.single τ (1 : K)) τ' = 1 := by
  rw [bdry_single, Finset.sum_apply]
  rw [Finset.sum_eq_single τ']
  · simp
  · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
  · intro hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn; exact absurd h hn

end overK

end P311

open P311 in
theorem solution {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ A : (SD X → K) →ₗ[K] (X → K), IsApproxInverse A := by
  obtain ⟨a, ha⟩ := exists_good hX (Fintype.card X)
  have hgood : ∀ ρ : SD X, Good a ρ := by
    intro ρ
    apply ha ρ
    rw [dim_sd]
    have := Finset.card_le_univ ρ.1
    omega
  -- the chain map property
  have hchain : bdry K ∘ₗ mkA K a = mkA K a ∘ₗ bdry K := by
    apply LinearMap.pi_ext
    intro ρ c
    have hsc : (Pi.single ρ c : SD X → K) = c • Pi.single ρ 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul]
    congr 1
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [mkA_single, bdry_cast, (hgood ρ).2.1, bdry_single, map_sum]
    funext τ
    simp only [Finset.sum_apply, map_sum, mkA_single]
  refine ⟨mkA K a, ⟨hchain, ?_, ?_⟩⟩
  · -- carrier condition
    intro ρ σ hne
    rw [mkA_single] at hne
    have h0 : a ρ σ ≠ 0 := by
      intro h; apply hne; simp [h]
    exact (hgood ρ).1 σ h0
  · -- left inverse
    have hS := TransvCZAlmostGood.proposition_3_9 hX K
    have key : ∀ n : ℕ, ∀ τ : X, dim τ = n →
        mkA K a (subdivMap K X (Pi.single τ 1)) = Pi.single τ 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro τ hτ
      set w := mkA K a (subdivMap K X (Pi.single τ 1)) with hw
      -- support
      have hsupp : ∀ σ, σ ≠ τ → w σ = 0 := by
        intro σ hστ
        simp only [hw, mkA, LinearMap.coe_mk, AddHom.coe_mk]
        apply Finset.sum_eq_zero
        intro ρ _
        simp only [subdivMap, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h1 : dim ρ = dim (carrier ρ)
        · rw [if_pos h1]
          by_cases h2 : carrier ρ = τ
          · by_cases h3 : a ρ σ = 0
            · simp [h3]
            · obtain ⟨h4, h5⟩ := (hgood ρ).1 σ h3
              have h4' : σ ≤ carrier ρ := h4
              rw [h2] at h4'
              exfalso
              apply hστ
              apply eq_of_le_dim hX h4'
              rw [h5, h1, h2]
          · simp [Pi.single_apply, h2]
        · rw [if_neg h1, zero_mul]
      have hw_eq : w = w τ • Pi.single τ 1 := by
        funext σ
        by_cases h : σ = τ
        · subst h; simp
        · rw [hsupp σ h]; simp [Pi.single_apply, h]
      have hwτ : w τ = 1 := by
        by_cases hn : n = 0
        · -- the singleton simplex
          have hτ0 : dim τ = 0 := by omega
          set ρτ : SD X := ⟨{τ}, ⟨Finset.singleton_nonempty τ, by simp [IsChain]⟩⟩ with hρτ
          have hcarr : carrier ρτ = τ := by
            have := carrier_mem ρτ
            simpa [hρτ] using this
          have hdimρτ : dim ρτ = 0 := by rw [dim_sd]; simp [hρτ]
          have huniq : ∀ ρ : SD X, dim ρ = dim (carrier ρ) → carrier ρ = τ → ρ = ρτ := by
            intro ρ h1 h2
            rw [h2, hτ0, dim_sd] at h1
            have hc1 : ρ.1.card = 1 := by have := card_pos_sd ρ; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
            have hxc : carrier ρ = x := by
              have := carrier_mem ρ
              rw [hx] at this
              simpa using this
            apply Subtype.ext
            show ρ.1 = {τ}
            rw [hx, ← hxc, h2]
          have haρτ : a ρτ τ = 1 := by
            have hsum := (hgood ρτ).2.2 hdimρτ
            rw [Finset.sum_eq_single τ] at hsum
            · exact hsum
            · intro b _ hb
              by_contra hne
              obtain ⟨h1, h2⟩ := (hgood ρτ).1 b hne
              have h1' : b ≤ carrier ρτ := h1
              rw [hcarr] at h1'
              exact hb (eq_of_le_dim hX h1' (by rw [h2, hdimρτ, hτ0]))
            · simp
          simp only [hw, mkA, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single ρτ]
          · simp only [subdivMap, LinearMap.coe_mk, AddHom.coe_mk]
            rw [if_pos (by rw [hdimρτ, hcarr, hτ0]), hcarr, haρτ]
            simp
          · intro ρ _ hρ
            simp only [subdivMap, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases h1 : dim ρ = dim (carrier ρ)
            · rw [if_pos h1]
              by_cases h2 : carrier ρ = τ
              · exact absurd (huniq ρ h1 h2) hρ
              · simp [Pi.single_apply, h2]
            · rw [if_neg h1, zero_mul]
          · simp
        · -- positive dimension: compare boundaries
          have hτn : dim τ ≠ 0 := by omega
          obtain ⟨τ', hτ'⟩ := exists_facet hX τ hτn
          have hb1 : bdry K w = bdry K (Pi.single τ 1) := by
            have e1 : bdry K w = mkA K a (subdivMap K X (bdry K (Pi.single τ 1))) := by
              have := congrArg (fun F => F (subdivMap K X (Pi.single τ 1))) hchain
              simp only [LinearMap.coe_comp, Function.comp_apply] at this
              rw [hw, this]
              have := congrArg (fun F => F (Pi.single τ 1)) hS
              simp only [LinearMap.coe_comp, Function.comp_apply] at this
              rw [this]
            rw [e1, bdry_single, map_sum, map_sum]
            apply Finset.sum_congr rfl
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            have hdy : dim y < n := by have := hy.2; omega
            exact ih (dim y) hdy y rfl
          have hb2 : bdry K w = w τ • bdry K (Pi.single τ 1) := by
            conv_lhs => rw [hw_eq]
            rw [map_smul]
          have := congrFun (hb1.symm.trans hb2) τ'
          simp only [Pi.smul_apply, smul_eq_mul, bdry_single_apply K τ τ' hτ'] at this
          rw [mul_one] at this
          exact this.symm
      rw [hw_eq, hwτ, one_smul]
    apply LinearMap.pi_ext
    intro τ c
    have hsc : (Pi.single τ c : X → K) = c • Pi.single τ 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hsc, map_smul, LinearMap.id_apply]
    congr 1
    simp only [LinearMap.coe_comp, Function.comp_apply]
    exact key (dim τ) τ rfl
