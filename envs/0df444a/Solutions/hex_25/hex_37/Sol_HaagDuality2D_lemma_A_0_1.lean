-- Prove2me | solution 1 for HaagDuality2D.lemma_A_0_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:43:21.517854+00:00
-- url     : https://prove2.me/submissions/10bd3a6d-3ac2-410f-bb11-aa2255a8d1a8

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

open HaagDuality2D

namespace P2M_25373de2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Product of the embeddings of two local operators supported on a disjoint cover. -/
lemma embed_mul_embed {S T U : Finset Site} (hS : S ⊆ U) (hT : T ⊆ U) (hST : Disjoint S T)
    (hU : ∀ x ∈ U, x ∈ S ∨ x ∈ T) (X : LocalAlg ι S) (Y : LocalAlg ι T) (σ τ : U → ι) :
    (embed hS X * embed hT Y) σ τ =
      X (fun x => σ ⟨x.1, hS x.2⟩) (fun x => τ ⟨x.1, hS x.2⟩) *
        Y (fun x => σ ⟨x.1, hT x.2⟩) (fun x => τ ⟨x.1, hT x.2⟩) := by
  have hTS : ∀ x : T, (x : Site) ∉ S := fun x h => Finset.disjoint_left.mp hST h x.2
  let ρ₀ : U → ι := fun y => if y.1 ∈ S then τ y else σ y
  have e1 : (fun x : S => ρ₀ ⟨x.1, hS x.2⟩) = fun x => τ ⟨x.1, hS x.2⟩ :=
    funext fun x => if_pos x.2
  have e2 : (fun x : T => ρ₀ ⟨x.1, hT x.2⟩) = fun x => σ ⟨x.1, hT x.2⟩ :=
    funext fun x => if_neg (hTS x)
  have c1 : ∀ y : U, y.1 ∉ S → σ y = ρ₀ y := fun y hy => (if_neg hy).symm
  have c2 : ∀ y : U, y.1 ∉ T → ρ₀ y = τ y := fun y hy =>
    if_pos ((hU y.1 y.2).resolve_right hy)
  have uniq : ∀ ρ : U → ι, (∀ y : U, y.1 ∉ S → σ y = ρ y) →
      (∀ y : U, y.1 ∉ T → ρ y = τ y) → ρ = ρ₀ := by
    intro ρ h1 h2
    funext y
    by_cases hy : y.1 ∈ S
    · have hyT : y.1 ∉ T := Finset.disjoint_left.mp hST hy
      rw [h2 y hyT]; exact (if_pos hy).symm
    · rw [← h1 y hy]; exact (if_neg hy).symm
  rw [Matrix.mul_apply, Finset.sum_eq_single ρ₀]
  · dsimp only [embed]
    rw [if_pos c1, if_pos c2, mul_one, mul_one, e1, e2]
  · intro ρ _ hρ
    dsimp only [embed]
    by_cases h1 : ∀ y : U, y.1 ∉ S → σ y = ρ y
    · by_cases h2 : ∀ y : U, y.1 ∉ T → ρ y = τ y
      · exact absurd (uniq ρ h1 h2) hρ
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Locality: local operators on disjoint regions commute. -/
lemma rep_comm_of_disjoint (π : QLRep ι ℋ) {S T : Finset Site} (hST : Disjoint S T)
    (X : LocalAlg ι S) (Y : LocalAlg ι T) :
    π.rep S X * π.rep T Y = π.rep T Y * π.rep S X := by
  have hS : S ⊆ S ∪ T := Finset.subset_union_left
  have hT : T ⊆ S ∪ T := Finset.subset_union_right
  rw [← π.compat S (S ∪ T) hS X, ← π.compat T (S ∪ T) hT Y, ← map_mul, ← map_mul]
  congr 1
  ext σ τ
  rw [embed_mul_embed hS hT hST (fun x hx => Finset.mem_union.mp hx) X Y,
    embed_mul_embed hT hS hST.symm (fun x hx => (Finset.mem_union.mp hx).symm) Y X]
  ring

/-- An operator commuting with the local algebras of two disjoint regions commutes with the local
algebra of their union. -/
lemma commute_rep_of_cover (π : QLRep ι ℋ) {S T U : Finset Site} (hS : S ⊆ U) (hT : T ⊆ U)
    (hST : Disjoint S T) (hU : ∀ x ∈ U, x ∈ S ∨ x ∈ T) (A : ℋ →L[ℂ] ℋ)
    (hAS : ∀ X : LocalAlg ι S, Commute (π.rep S X) A)
    (hAT : ∀ Y : LocalAlg ι T, Commute (π.rep T Y) A) (Z : LocalAlg ι U) :
    Commute (π.rep U Z) A := by
  have resinj : ∀ σ σ' : U → ι, (fun x : S => σ ⟨x.1, hS x.2⟩) = (fun x : S => σ' ⟨x.1, hS x.2⟩) →
      (fun x : T => σ ⟨x.1, hT x.2⟩) = (fun x : T => σ' ⟨x.1, hT x.2⟩) → σ = σ' := by
    intro σ σ' h1 h2
    funext y
    rcases hU y.1 y.2 with hy | hy
    · exact congrFun h1 ⟨y.1, hy⟩
    · exact congrFun h2 ⟨y.1, hy⟩
  have key : ∀ σ τ : U → ι, Matrix.single σ τ (1 : ℂ) =
      embed hS (Matrix.single (fun x : S => σ ⟨x.1, hS x.2⟩) (fun x : S => τ ⟨x.1, hS x.2⟩) 1) *
        embed hT (Matrix.single (fun x : T => σ ⟨x.1, hT x.2⟩) (fun x : T => τ ⟨x.1, hT x.2⟩) 1) := by
    intro σ τ
    ext σ' τ'
    rw [embed_mul_embed hS hT hST hU, Matrix.single_apply, Matrix.single_apply,
      Matrix.single_apply, ite_zero_mul_ite_zero, mul_one]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨resinj _ _ h1 h3, resinj _ _ h2 h4⟩
  induction Z using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact Commute.zero_left _
  | h_add p q hp hq => rw [map_add]; exact hp.add_left hq
  | h_std_basis σ τ x =>
    have hx : Matrix.single σ τ x = x • Matrix.single σ τ (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hx, map_smul, key, map_mul, π.compat, π.compat]
    exact ((hAS _).mul_left (hAT _)).smul_left _

section MatrixUnits

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma f_single_mul (f : Matrix n n ℂ →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (a b c d : n) :
    f (Matrix.single a b 1) * f (Matrix.single c d 1) =
      if b = c then f (Matrix.single a d 1) else 0 := by
  rw [← map_mul]
  split_ifs with h
  · subst h; rw [Matrix.single_mul_single_same, mul_one]
  · rw [Matrix.single_mul_single_of_ne (h := h), map_zero]

lemma commute_yab (f : Matrix n n ℂ →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (y : ℋ →L[ℂ] ℋ) (a b : n)
    (X : Matrix n n ℂ) :
    Commute (f X) (∑ c, f (Matrix.single c a 1) * y * f (Matrix.single b c 1)) := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact Commute.zero_left _
  | h_add p q hp hq => rw [map_add]; exact hp.add_left hq
  | h_std_basis k l x =>
    have hx : Matrix.single k l x = x • Matrix.single k l (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hx, map_smul]
    apply Commute.smul_left
    show _ * _ = _ * _
    rw [Finset.mul_sum, Finset.sum_mul]
    have lhs : ∀ c, f (Matrix.single k l 1) * (f (Matrix.single c a 1) * y * f (Matrix.single b c 1)) =
        if l = c then f (Matrix.single k a 1) * y * f (Matrix.single b c 1) else 0 := by
      intro c
      rw [← mul_assoc, ← mul_assoc, f_single_mul]
      split_ifs <;> simp
    have rhs : ∀ c, f (Matrix.single c a 1) * y * f (Matrix.single b c 1) * f (Matrix.single k l 1) =
        if k = c then f (Matrix.single c a 1) * y * f (Matrix.single b l 1) else 0 := by
      intro c
      rw [mul_assoc (f (Matrix.single c a 1) * y), f_single_mul]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    simp_rw [lhs, rhs]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp

lemma sum_yab (f : Matrix n n ℂ →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (y : ℋ →L[ℂ] ℋ) :
    y = ∑ a, ∑ b, f (Matrix.single a b 1) *
      ∑ c, f (Matrix.single c a 1) * y * f (Matrix.single b c 1) := by
  have h1 : ∀ a b, f (Matrix.single a b 1) *
      ∑ c, f (Matrix.single c a 1) * y * f (Matrix.single b c 1) =
        f (Matrix.single a a 1) * y * f (Matrix.single b b 1) := by
    intro a b
    rw [Finset.mul_sum]
    have : ∀ c, f (Matrix.single a b 1) * (f (Matrix.single c a 1) * y * f (Matrix.single b c 1)) =
        if b = c then f (Matrix.single a a 1) * y * f (Matrix.single b c 1) else 0 := by
      intro c
      rw [← mul_assoc, ← mul_assoc, f_single_mul]
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h1]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Matrix.sum_single_one, map_one,
    one_mul, mul_one]

end MatrixUnits

end P2M_25373de2

open P2M_25373de2 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : QLRep ι ℋ) (Γ : Set Site) (S : Finset Site) (hS : (S : Set Site) ⊆ Γ)
    (h : vN π (Γ \ S) = commutant π (Γ \ S)ᶜ) :
    vN π Γ = commutant π Γᶜ := by
  apply Set.Subset.antisymm
  · intro y hy m hm
    obtain ⟨T, hT, Y, rfl⟩ := hm
    apply hy
    rintro _ ⟨S', hS', X, rfl⟩
    have hdisj : Disjoint S' T :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => hT hx2 (hS' hx1)
    exact rep_comm_of_disjoint π hdisj X Y
  · intro y hy
    have mono : vN π (Γ \ ↑S) ⊆ vN π Γ := by
      apply Set.centralizer_subset
      apply Set.centralizer_subset
      rintro _ ⟨T, hT, X, rfl⟩
      exact ⟨T, hT.trans Set.sdiff_subset, X, rfl⟩
    have hA : ∀ a b : S → ι,
        (∑ c, π.rep S (Matrix.single c a 1) * y * π.rep S (Matrix.single b c 1)) ∈
          commutant π (Γ \ ↑S)ᶜ := by
      intro a b m hm
      obtain ⟨T, hT, X, rfl⟩ := hm
      have hcov : T ⊆ S ∪ (T \ S) := by
        intro x hx
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ hxS
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      have hT'Γ : ((T \ S : Finset Site) : Set Site) ⊆ Γᶜ := by
        intro x hx
        rw [Finset.coe_sdiff] at hx
        intro hxΓ
        exact hT hx.1 ⟨hxΓ, hx.2⟩
      have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
      rw [← π.compat T (S ∪ (T \ S)) hcov X]
      refine (commute_rep_of_cover π Finset.subset_union_left Finset.subset_union_right hdisj
        (fun x hx => Finset.mem_union.mp hx) _ ?_ ?_ (embed hcov X)).eq
      · intro X'
        exact commute_yab (π.rep S) y a b X'
      · intro Y
        apply Commute.sum_right
        intro c _
        apply Commute.mul_right
        · apply Commute.mul_right
          · exact (rep_comm_of_disjoint π hdisj _ Y).symm
          · exact hy _ ⟨T \ S, hT'Γ, Y, rfl⟩
        · exact (rep_comm_of_disjoint π hdisj _ Y).symm
    have hvN : ∀ a b : S → ι,
        (∑ c, π.rep S (Matrix.single c a 1) * y * π.rep S (Matrix.single b c 1)) ∈ vN π Γ := by
      intro a b
      apply mono
      rw [h]
      exact hA a b
    intro z hz
    have hze : ∀ a b : S → ι, Commute z (π.rep S (Matrix.single a b 1)) :=
      fun a b => (hz _ ⟨S, hS, Matrix.single a b 1, rfl⟩).symm
    have hzy : ∀ a b : S → ι, Commute z
        (∑ c, π.rep S (Matrix.single c a 1) * y * π.rep S (Matrix.single b c 1)) :=
      fun a b => hvN a b z hz
    have hc : Commute z y := by
      rw [sum_yab (π.rep S) y]
      exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
        (hze a b).mul_right (hzy a b)
    exact hc.eq
