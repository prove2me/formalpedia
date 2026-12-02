-- Prove2me | solution 1 for FullRankSmallSetQLTC.IndependentChecks.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:58:29.934287+00:00
-- url     : https://prove2.me/submissions/232e14e3-8bf0-4f8a-87d8-6d92cba6e38f

import Mathlib
import Definitions.hex_17.hex_8b.Def_FullRankSmallSetQLTC_IndependentChecks_Graph
import Definitions.hex_b5.hex_1d.Def_FullRankSmallSetQLTC_IndependentChecks_Cubical

section
set_option autoImplicit false

namespace FullRankSmallSetQLTC.IndependentChecks.Dev.L35

open MulAction

theorem out_rel {G X : Type*} [Group G] [MulAction G X] (e : X) :
    ∃ h : G, h • e = (Quotient.mk (orbitRel G X) e).out := by
  have := Quotient.mk_out (s := orbitRel G X) e
  have h2 : (Quotient.mk (orbitRel G X) e).out ∈ orbit G e := orbitRel_apply.1 this
  exact h2.imp fun h hh => hh

theorem mk_eq_iff {G X : Type*} [Group G] [MulAction G X] (a b : X) :
    Quotient.mk (orbitRel G X) a = Quotient.mk (orbitRel G X) b ↔ ∃ h : G, h • b = a := by
  rw [Quotient.eq]
  exact orbitRel_apply.trans mem_orbit_iff

open Classical in
theorem orbitMatrix_cell_entry {G : Type*} [Group G] [Fintype G] {ιL ιR : Type*}
    [Fintype ιL] [Fintype ιR]
    (adj : Cell G ιL → Cell G ιR → Prop)
    (hinv : ∀ (k : G) ℓ r, adj (k • ℓ) (k • r) ↔ adj ℓ r) (σ : ιL) (τ : ιR) :
    orbitMatrix G adj (Quotient.mk (orbitRel G (Cell G ιR)) ⟨1, τ⟩)
        (Quotient.mk (orbitRel G (Cell G ιL)) ⟨1, σ⟩) =
      ((Finset.univ.filter fun g : G => adj ⟨1, σ⟩ ⟨g, τ⟩).card : ZMod 2) := by
  unfold orbitMatrix edgeOrbitMatrix
  simp only [Matrix.of_apply]
  congr 1
  symm
  apply Finset.card_bij
    (fun g _ => (Quotient.mk (orbitRel G (Cell G ιL × Cell G ιR)) (⟨1, σ⟩, ⟨g, τ⟩)))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h, hh⟩ := out_rel (G := G) ((⟨1, σ⟩, ⟨g, τ⟩) : Cell G ιL × Cell G ιR)
    rw [← hh]
    refine ⟨(hinv h _ _).2 hg, ?_, ?_⟩
    · rw [mk_eq_iff]
      exact ⟨h, rfl⟩
    · rw [mk_eq_iff]
      exact ⟨h * g, by show (⟨h * g * 1, τ⟩ : Cell G ιR) = ⟨h * g, τ⟩; rw [mul_one]⟩
  · intro a _ b _ hab
    rw [mk_eq_iff] at hab
    obtain ⟨h, hh⟩ := hab
    simp only [Prod.smul_def, Prod.mk.injEq] at hh
    obtain ⟨h1, h2⟩ := hh
    have e1 : h * 1 = 1 := congrArg Cell.grp h1
    have e2 : h * b = a := congrArg Cell.grp h2
    rw [mul_one] at e1
    rw [e1, one_mul] at e2
    exact e2.symm
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨hadj, hs, ht⟩ := ho
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hs
    obtain ⟨h2, hh2⟩ := (mk_eq_iff _ _).1 ht
    set e := o.out with he
    obtain ⟨⟨a, σ'⟩, ⟨b, τ'⟩⟩ := e
    simp only at *
    have ea : h * 1 = a := congrArg Cell.grp hh
    have es : σ = σ' := congrArg Cell.lab hh
    have eb : h2 * 1 = b := congrArg Cell.grp hh2
    have et : τ = τ' := congrArg Cell.lab hh2
    subst es et
    rw [mul_one] at ea eb
    subst ea eb
    refine ⟨h⁻¹ * h2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := (hinv h⁻¹ _ _).2 hadj
      change adj ⟨h⁻¹ * h, σ⟩ ⟨h⁻¹ * h2, τ⟩ at this
      rwa [inv_mul_cancel] at this
    · rw [← Quotient.out_eq o, ← he, mk_eq_iff]
      exact ⟨h⁻¹, Prod.ext (by
        show (⟨h⁻¹ * h, σ⟩ : Cell G ιL) = ⟨1, σ⟩
        rw [inv_mul_cancel]) rfl⟩


section LP
variable {G : Type*} [Group G] [Fintype G] {k : ℕ} {ιL ιR : Type*}
  [Fintype ιL] [Fintype ιR] (ϕL : ιL → (Fin (2 ^ k) → ZMod 2) → G)
  (ϕR : ιR → (Fin (2 ^ k) → ZMod 2) → G) (C : (Fin (2 ^ k) → ZMod 2) → Matrix ιR ιL (ZMod 2))

open Classical in
theorem lpAdj_inv (K : G) (ℓ : Cell G ιL) (r : Cell G ιR) :
    lpAdj ϕL ϕR C (K • ℓ) (K • r) ↔ lpAdj ϕL ϕR C ℓ r := by
  unfold lpAdj lpMult
  have : ∀ x : Fin (2 ^ k) → ZMod 2,
      (K * ℓ.grp * ϕL ℓ.lab x * (ϕR r.lab x)⁻¹ = K * r.grp ∧ C x r.lab ℓ.lab = 1) ↔
      (ℓ.grp * ϕL ℓ.lab x * (ϕR r.lab x)⁻¹ = r.grp ∧ C x r.lab ℓ.lab = 1) := by
    intro x
    rw [mul_assoc K, mul_assoc K, mul_right_inj]
  show 0 < ((hadamard k).filter fun x =>
    K * ℓ.grp * ϕL ℓ.lab x * (ϕR r.lab x)⁻¹ = K * r.grp ∧ C x r.lab ℓ.lab = 1).card ↔ _
  rw [Finset.filter_congr (fun x _ => this x)]

open Classical in
theorem lpAdjAt_inv (x : Fin (2 ^ k) → ZMod 2) (K : G) (ℓ : Cell G ιL) (r : Cell G ιR) :
    lpAdjAt ϕL ϕR C x (K • ℓ) (K • r) ↔ lpAdjAt ϕL ϕR C x ℓ r := by
  unfold lpAdjAt
  show _ ∧ (K * ℓ.grp * ϕL ℓ.lab x * (ϕR r.lab x)⁻¹ = K * r.grp) ∧ _ ↔ _
  rw [mul_assoc K, mul_assoc K, mul_right_inj]
  exact Iff.rfl

open Classical in
theorem entry_lpAdj (hdw : DistinctWitness ϕL ϕR) (σ : ιL) (τ : ιR) :
    orbitMatrix G (lpAdj ϕL ϕR C)
        (Quotient.mk (orbitRel G (Cell G ιR)) ⟨1, τ⟩)
        (Quotient.mk (orbitRel G (Cell G ιL)) ⟨1, σ⟩) =
      ∑ x ∈ hadamard k, C x τ σ := by
  rw [orbitMatrix_cell_entry _ (lpAdj_inv ϕL ϕR C)]
  set W := (hadamard k).filter fun x => C x τ σ = 1 with hW
  have hset : (Finset.univ.filter fun g : G => lpAdj ϕL ϕR C ⟨1, σ⟩ ⟨g, τ⟩) =
      W.image fun x => ϕL σ x * (ϕR τ x)⁻¹ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, lpAdj, lpMult,
      hW]
    rw [Finset.card_pos]
    constructor
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_filter] at hx
      exact ⟨x, ⟨hx.1, hx.2.2⟩, by simpa using hx.2.1⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨x, by simp [hx1, hx2]⟩
  have hinj : Set.InjOn (fun x => ϕL σ x * (ϕR τ x)⁻¹) (W : Set _) := by
    intro x hx x' hx' hxx
    have hg : ∀ y, y ∈ W → ϕL σ y * (ϕR τ y)⁻¹ = ϕL σ x * (ϕR τ x)⁻¹ →
        ϕL σ y = ϕL σ x * (ϕR τ x)⁻¹ * ϕR τ y := by
      intro y _ hyy
      rw [← hyy]; group
    have := hdw ⟨1, σ⟩ ⟨ϕL σ x * (ϕR τ x)⁻¹, τ⟩
    unfold sharedMiddle at this
    refine Finset.card_le_one.1 this x ?_ x' ?_
    · rw [Finset.mem_filter]
      have hx1 : x ∈ W := hx
      refine ⟨(Finset.mem_filter.1 hx1).1, ?_⟩
      simp only [one_mul]
      exact hg x hx1 rfl
    · rw [Finset.mem_filter]
      have hx1 : x' ∈ W := hx'
      refine ⟨(Finset.mem_filter.1 hx1).1, ?_⟩
      simp only [one_mul]
      exact hg x' hx1 hxx.symm ▸ rfl
  rw [hset, Finset.card_image_of_injOn hinj, hW]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  generalize C x τ σ = c
  revert c; decide

open Classical in
theorem entry_lpAdjAt (x : Fin (2 ^ k) → ZMod 2) (hx : x ∈ hadamard k) (σ : ιL) (τ : ιR) :
    orbitMatrix G (lpAdjAt ϕL ϕR C x)
        (Quotient.mk (orbitRel G (Cell G ιR)) ⟨1, τ⟩)
        (Quotient.mk (orbitRel G (Cell G ιL)) ⟨1, σ⟩) = C x τ σ := by
  rw [orbitMatrix_cell_entry _ (lpAdjAt_inv ϕL ϕR C x)]
  by_cases hc : C x τ σ = 1
  · have : (Finset.univ.filter fun g : G => lpAdjAt ϕL ϕR C x ⟨1, σ⟩ ⟨g, τ⟩) =
        {ϕL σ x * (ϕR τ x)⁻¹} := by
      ext g
      simp [lpAdjAt, hx, hc, eq_comm]
    rw [this, hc]; simp
  · have : (Finset.univ.filter fun g : G => lpAdjAt ϕL ϕR C x ⟨1, σ⟩ ⟨g, τ⟩) = ∅ := by
      ext g
      simp [lpAdjAt, hc]
    rw [this]
    have : C x τ σ = 0 := by
      generalize C x τ σ = c at hc; revert c; decide
    simp [this]
end LP

end FullRankSmallSetQLTC.IndependentChecks.Dev.L35

namespace FullRankSmallSetQLTC.IndependentChecks

open MulAction
open Classical in
theorem chk_lemma_3_5 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}
    {ιL ιR : Type*} [Fintype ιL] [Fintype ιR] [DecidableEq ιL] [DecidableEq ιR]
    [Nonempty ιL] [Nonempty ιR]
    (AL AR : Fin (2 ^ k) → Set G) (hAL : IsCubicalGenSet AL) (hAR : IsCubicalGenSet AR)
    (sL : ιL → Sig G (2 ^ k)) (sR : ιR → Sig G (2 ^ k))
    (hsL : Function.Injective sL) (hsR : Function.Injective sR)
    (hsigL : ∀ σ, IsSignature AL (sL σ)) (hsigR : ∀ τ, IsSignature AR (sR τ))
    (C : (Fin (2 ^ k) → ZMod 2) → Matrix ιR ιL (ZMod 2))
    (hdw : DistinctWitness (fun σ => normCube AL (sL σ)) (fun τ => normCube AR (sR τ))) :
    (∀ (σ : ιL) (τ : ιR),
      orbitMatrix G (lpAdj (fun σ => normCube AL (sL σ)) (fun τ => normCube AR (sR τ)) C)
          (Quotient.mk (orbitRel G (Cell G ιR)) ⟨1, τ⟩)
          (Quotient.mk (orbitRel G (Cell G ιL)) ⟨1, σ⟩) =
        ∑ x ∈ hadamard k, C x τ σ) ∧
    (∀ x ∈ hadamard k, ∀ (σ : ιL) (τ : ιR),
      orbitMatrix G (lpAdjAt (fun σ => normCube AL (sL σ)) (fun τ => normCube AR (sR τ)) C x)
          (Quotient.mk (orbitRel G (Cell G ιR)) ⟨1, τ⟩)
          (Quotient.mk (orbitRel G (Cell G ιL)) ⟨1, σ⟩) =
        C x τ σ) :=
  ⟨fun σ τ => Dev.L35.entry_lpAdj _ _ C hdw σ τ,
   fun x hx σ τ => Dev.L35.entry_lpAdjAt _ _ C x hx σ τ⟩

end FullRankSmallSetQLTC.IndependentChecks
end

theorem solution : type_of% @FullRankSmallSetQLTC.IndependentChecks.chk_lemma_3_5 := @FullRankSmallSetQLTC.IndependentChecks.chk_lemma_3_5
