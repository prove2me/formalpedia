-- Prove2me | Definitions.hex_9a.hex_89.Def_MTightCornerCertificateCounting
-- name    : MTightCornerCertificateCounting
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:21:53.693647+00:00
-- url     : https://prove2.me/theorems/9a896095-0d34-5812-a779-1098752897d0
-- title:
--   Matroid prophet module Submission.TightCorner.CertificateCounting
-- statement:
--   Module `Submission.TightCorner.CertificateCounting` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/CertificateCounting.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_4a.hex_89.Def_MTightCornerDensityIndependent
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Counting spanning certificates for a density expansion

This is the local counting lemma of `BOUND-IMPROVEMENT.md` §1.  Fix flats
`A ⊆ X` of a matroid `M` and a set `D : Set α`.  Assume the competitor
inequality coming from maximality of `X` for the density objective:
for every flat `B` with `A ⊆ B ⊆ X`,
`|D ∩ (X \ B)| ≥ κ * (r(X) - r(B))`.
Then there are at least `κ ^ (r(X) - r(A))` subsets `S ⊆ D ∩ (X \ A)` of
cardinality `r(X) - r(A)` with `M.closure (A ∪ S) = X`.

The proof is induction on `d = r(X) - r(A)`.  For `d > 0`, pick any
`e ∈ D ∩ (X \ A)`; adjoining `e` raises the rank of `A` by exactly one, so
induction above `M.closure (A ∪ {e})` gives `≥ κ ^ (d-1)` completions for
each of the `≥ κ * d` choices of `e`.  Adjoining `e` maps the resulting
`≥ κ * d * κ ^ (d-1)` pairs onto the target family, and each target set
`S` has at most `d` preimages (the distinguished element lies in `S` and
`S'` is recovered as `S \ {e}`).  Cancelling `d` gives `κ ^ d`.

The `densityExpansion_spanning_count` corollary specialises this to
`X = densityExpansion M hE κ D P` and `A = R`, deriving the competitor
hypothesis from `IsDensityMax.2.2`.
-/

namespace TightCorner

open Set OAI.MatroidProphet

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The family of `d`-subsets `S ⊆ D ∩ (X \ A)` spanning `X` over `A`:
`M.closure (A ∪ S) = X`. -/
noncomputable def spanFinset (M : Matroid α) (A X D : Set α) (d : ℕ) :
    Finset (Finset α) := by
  classical
  exact ((D ∩ (X \ A)).toFinset.powersetCard d).filter
    (fun S => M.closure (A ∪ ↑S) = X)

omit [DecidableEq α] in
lemma mem_spanFinset {M : Matroid α} {A X D : Set α} {d : ℕ} {S : Finset α} :
    S ∈ spanFinset M A X D d ↔
      ↑S ⊆ D ∩ (X \ A) ∧ S.card = d ∧ M.closure (A ∪ ↑S) = X := by
  classical
  unfold spanFinset
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hspan⟩
    have hsub' : ↑S ⊆ D ∩ (X \ A) := by
      intro x hx
      have hx2 : x ∈ S := Finset.mem_coe.mp hx
      have hx3 : x ∈ (D ∩ (X \ A)).toFinset := hsub hx2
      exact Set.mem_toFinset.mp hx3
    exact ⟨hsub', hcard, hspan⟩
  · rintro ⟨hsub, hcard, hspan⟩
    have hsub' : S ⊆ (D ∩ (X \ A)).toFinset := by
      intro x hx
      rw [Set.mem_toFinset]
      exact hsub (Finset.mem_coe.mpr hx)
    exact ⟨⟨hsub', hcard⟩, hspan⟩

omit [DecidableEq α] in
/-- Auxiliary rank fact: adjoining an element outside the closure of a flat
raises the rank by exactly one. -/
lemma natRank_closure_union_singleton_eq_succ_of_notMem {M : Matroid α}
    {A : Set α} (hA : M.IsFlat A) {e : α} (he : e ∉ M.closure A)
    (heE : e ∈ M.E) :
    natRank M (M.closure (A ∪ {e})) = natRank M A + 1 := by
  obtain ⟨B, hB⟩ := M.exists_isBasis A hA.subset_ground
  have heB : e ∉ M.closure B := by
    rw [hB.closure_eq_closure]
    exact he
  have hB' : M.IsBasis (insert e B) (insert e A) :=
    hB.insert_isBasis_insert_of_notMem_closure heB heE
  have hnotB : e ∉ B := by
    intro hx
    exact heB (M.subset_closure B (hB.subset.trans hA.subset_ground) hx)
  have h1 : natRank M (insert e A) = (insert e B).ncard :=
    natRank_eq_ncard_of_basis M hB'
  have h2 : natRank M A = B.ncard := natRank_eq_ncard_of_basis M hB
  have h3 : (insert e B).ncard = B.ncard + 1 :=
    Set.ncard_insert_of_notMem hnotB (Set.toFinite B)
  have hset : A ∪ {e} = insert e A := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  rw [natRank_closure, hset, h1, h2, h3]

/-- **Local counting lemma** (`BOUND-IMPROVEMENT.md` §1).

For flats `A ⊆ X` satisfying the competitor inequality
`κ * (r(X) - r(B)) ≤ |D ∩ (X \ B)|` for every flat `B` with `A ⊆ B ⊆ X`,
there are at least `κ ^ (r(X) - r(A))` subsets `S ⊆ D ∩ (X \ A)` of
cardinality `r(X) - r(A)` with `M.closure (A ∪ S) = X`. -/
theorem spanning_set_count_ge {M : Matroid α} {X D : Set α} (hX : M.IsFlat X)
    (κ : ℕ) (_hκ : 0 < κ) :
    ∀ (d : ℕ) (A : Set α), M.IsFlat A → A ⊆ X →
      natRank M X - natRank M A = d →
      (∀ B : Set α, M.IsFlat B → A ⊆ B → B ⊆ X →
        κ * (natRank M X - natRank M B) ≤ (D ∩ (X \ B)).ncard) →
      κ ^ d ≤ (spanFinset M A X D d).card := by
  intro d
  induction d with
  | zero =>
    intro A hA hAX hd _
    have hrA : natRank M A ≤ natRank M X := natRank_mono M hAX
    have hAX' : A = X := by
      have hcl : M.closure A = M.closure X :=
        closure_eq_of_subset_of_natRank_le M hAX (by omega)
      rw [hA.closure, hX.closure] at hcl
      exact hcl
    have hmem : (∅ : Finset α) ∈ spanFinset M A X D 0 := by
      rw [mem_spanFinset]
      exact ⟨by simp, by simp, by simp [hAX', hX.closure]⟩
    have hpos : 0 < (spanFinset M A X D 0).card := Finset.card_pos.mpr ⟨∅, hmem⟩
    simpa using hpos
  | succ d ih =>
    intro A hA hAX hd hcomp
    have hrA : natRank M A ≤ natRank M X := natRank_mono M hAX
    have hcompA := hcomp A hA Subset.rfl hAX
    rw [hd] at hcompA
    -- The elements available to adjoin.
    classical
    set E := (D ∩ (X \ A)).toFinset with hEdef
    have hmemE : ∀ e : α, e ∈ E ↔ e ∈ D ∩ (X \ A) := by
      intro e
      rw [hEdef]
      exact Set.mem_toFinset
    have hcardE : κ * (d + 1) ≤ E.card := by
      rw [hEdef, ← Set.ncard_eq_toFinset_card']
      exact hcompA
    have hAXcl : ∀ e : α, A ⊆ M.closure (A ∪ {e}) := fun e =>
      (M.subset_closure A hA.subset_ground).trans
        (M.closure_mono subset_union_left)
    have hAinsert : ∀ e : α, e ∈ M.E → insert e A ⊆ M.E := by
      intro e heE x hx
      rcases hx with rfl | hx
      · exact heE
      · exact hA.subset_ground hx
    -- Induction above `M.closure (A ∪ {e})` for each admissible `e`.
    have hstep : ∀ e ∈ E,
        κ ^ d ≤ (spanFinset M (M.closure (A ∪ {e})) X D d).card := by
      intro e heE
      have he := (hmemE e).mp heE
      have heX : e ∈ X := he.2.1
      have heA : e ∉ A := he.2.2
      have heE' : e ∈ M.E := hX.subset_ground heX
      have henot : e ∉ M.closure A := by
        rw [hA.closure]
        exact heA
      have hrank : natRank M (M.closure (A ∪ {e})) = natRank M A + 1 :=
        natRank_closure_union_singleton_eq_succ_of_notMem hA henot heE'
      have hAX' : M.closure (A ∪ {e}) ⊆ X := by
        have hsub : A ∪ {e} ⊆ X :=
          union_subset hAX (Set.singleton_subset_iff.mpr heX)
        exact (M.closure_mono hsub).trans_eq hX.closure
      have hd' : natRank M X - natRank M (M.closure (A ∪ {e})) = d := by
        rw [hrank]
        omega
      exact ih (M.closure (A ∪ {e})) (Matroid.isFlat_closure _) hAX' hd'
        (fun B hB hAB hBX => hcomp B hB ((hAXcl e).trans hAB) hBX)
    classical
    set src := E.sigma (fun e => spanFinset M (M.closure (A ∪ {e})) X D d) with
      hsrcdef
    set tgt := spanFinset M A X D (d + 1) with htgtdef
    -- An element of a completion is never the adjoined element `e`.
    have hnotmem : ∀ (e : α) (S' : Finset α),
        S' ∈ spanFinset M (M.closure (A ∪ {e})) X D d → e ∉ S' := by
      intro e S' hS'
      rw [mem_spanFinset] at hS'
      intro he2
      have hmem : e ∈ D ∩ (X \ M.closure (A ∪ {e})) :=
        hS'.1 (Finset.mem_coe.mpr he2)
      have heE2 : e ∈ M.E := hX.subset_ground hmem.2.1
      have hcl : e ∈ M.closure (A ∪ {e}) := by
        have hsub : ({e} : Set α) ⊆ A ∪ {e} := Set.subset_union_right
        exact M.subset_closure_of_subset' hsub
          (Set.singleton_subset_iff.mpr heE2) rfl
      exact hmem.2.2 hcl
    -- Adjoining `e` maps the source into the target family.
    have hmaps : ∀ p ∈ src, insert p.1 p.2 ∈ tgt := by
      intro p hp
      rw [hsrcdef, Finset.mem_sigma] at hp
      obtain ⟨heE, hS'⟩ := hp
      have he := (hmemE p.1).mp heE
      rw [mem_spanFinset] at hS'
      obtain ⟨hS'sub, hS'card, hS'span⟩ := hS'
      have hnotin : p.1 ∉ p.2 := hnotmem p.1 p.2 (by
        rw [mem_spanFinset]
        exact ⟨hS'sub, hS'card, hS'span⟩)
      rw [htgtdef, mem_spanFinset]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact he
        · have hx' := hS'sub (Finset.mem_coe.mpr hx)
          exact ⟨hx'.1, hx'.2.1, fun hxA => hx'.2.2 (hAXcl p.1 hxA)⟩
      · rw [Finset.card_insert_of_notMem hnotin, hS'card]
      · have hset : A ∪ ↑(insert p.1 p.2) = (A ∪ {p.1}) ∪ ↑p.2 := by
          ext x
          simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro (hx | rfl | hx)
            · exact Or.inl (Or.inl hx)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr hx
          · rintro ((hx | rfl) | hx)
            · exact Or.inl hx
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hx)
        have hcong : M.closure ((A ∪ {p.1}) ∪ ↑p.2) =
            M.closure (M.closure (A ∪ {p.1}) ∪ ↑p.2) :=
          M.closure_union_congr_left (M.closure_closure _).symm
        calc M.closure (A ∪ ↑(insert p.1 p.2))
            = M.closure ((A ∪ {p.1}) ∪ ↑p.2) := congrArg M.closure hset
          _ = M.closure (M.closure (A ∪ {p.1}) ∪ ↑p.2) := hcong
          _ = X := hS'span
    -- Each target set has at most `d + 1` preimages: the map `p ↦ p.1` is
    -- injective on a fiber, since `p.2 = S.erase p.1`.
    have hfiber : ∀ S ∈ tgt,
        (src.filter (fun p => insert p.1 p.2 = S)).card ≤ d + 1 := by
      intro S hS
      rw [htgtdef, mem_spanFinset] at hS
      obtain ⟨-, hScard, -⟩ := hS
      set fib := src.filter (fun p => insert p.1 p.2 = S) with hfibdef
      have hinj : Set.InjOn (fun p : Σ _e : α, Finset α => p.1) ↑fib := by
        intro p hp q hq hpq
        rw [hfibdef, Finset.mem_coe, Finset.mem_filter] at hp hq
        obtain ⟨hpS, hpeq⟩ := hp
        obtain ⟨hqS, hqeq⟩ := hq
        obtain ⟨e, S'⟩ := p
        obtain ⟨f, T'⟩ := q
        simp only at hpq
        subst hpq
        rw [hsrcdef, Finset.mem_sigma] at hpS hqS
        have hnotin1 : e ∉ S' := hnotmem e S' hpS.2
        have hnotin2 : e ∉ T' := hnotmem e T' hqS.2
        have h1 : S' = S.erase e := by
          calc S' = (insert e S').erase e := (Finset.erase_insert hnotin1).symm
            _ = S.erase e := by rw [hpeq]
        have h2 : T' = S.erase e := by
          calc T' = (insert e T').erase e := (Finset.erase_insert hnotin2).symm
            _ = S.erase e := by rw [hqeq]
        rw [h1, h2]
      have hmapsTo : Set.MapsTo (fun p : Σ _e : α, Finset α => p.1) ↑fib ↑S := by
        intro p hp
        rw [hfibdef, Finset.mem_coe, Finset.mem_filter] at hp
        obtain ⟨-, hpeq⟩ := hp
        rw [← hpeq]
        exact Finset.mem_insert_self _ _
      have hle : fib.card ≤ S.card :=
        Finset.card_le_card_of_injOn _ hmapsTo hinj
      rw [hScard] at hle
      exact hle
    -- Count the source in two ways and cancel `d + 1`.
    have hsrcle : src.card ≤ (d + 1) * tgt.card :=
      Finset.card_le_mul_card_image_of_maps_to hmaps (d + 1) hfiber
    have hsrcge : κ * (d + 1) * κ ^ d ≤ src.card := by
      have hsum : ∑ _e ∈ E, κ ^ d ≤
          ∑ e ∈ E, (spanFinset M (M.closure (A ∪ {e})) X D d).card :=
        Finset.sum_le_sum (fun e he => hstep e he)
      have hconst : (∑ _e ∈ E, κ ^ d) = E.card * κ ^ d := by
        rw [Finset.sum_const, Finset.card, smul_eq_mul, mul_comm]
      rw [hsrcdef, Finset.card_sigma]
      calc κ * (d + 1) * κ ^ d ≤ E.card * κ ^ d :=
            Nat.mul_le_mul_right _ hcardE
        _ = ∑ _e ∈ E, κ ^ d := hconst.symm
        _ ≤ ∑ e ∈ E, (spanFinset M (M.closure (A ∪ {e})) X D d).card := hsum
    have hkey : (d + 1) * κ ^ (d + 1) ≤ (d + 1) * tgt.card := by
      have heq : (d + 1) * κ ^ (d + 1) = κ * (d + 1) * κ ^ d := by
        rw [pow_succ]
        ring
      rw [heq]
      exact hsrcge.trans hsrcle
    exact Nat.le_of_mul_le_mul_left hkey (Nat.succ_pos d)

/-- **Corollary for the density expansion.**  With `Q = densityExpansion M hE κ D P`
and a flat `R` with `P ⊆ R ⊆ Q`, there are at least
`κ ^ (r(Q) - r(R))` subsets `S ⊆ D ∩ (Q \ R)` of cardinality `r(Q) - r(R)`
with `M.closure (R ∪ S) = Q`.

The competitor hypothesis is derived from `IsDensityMax.2.2`: for any flat
`B` with `R ⊆ B ⊆ Q`, comparing `densityObjective` at `B` and `Q` gives
`(D ∩ B).ncard - κ * r(B) ≤ (D ∩ Q).ncard - κ * r(Q)`, and
`(D ∩ (Q \ B)).ncard = (D ∩ Q).ncard - (D ∩ B).ncard` since `B ⊆ Q`. -/
theorem densityExpansion_spanning_count {M : Matroid α} (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D P R : Set α) (hR : M.IsFlat R)
    (hPR : P ⊆ R) (hRQ : R ⊆ densityExpansion M hE κ D P) :
    κ ^ (natRank M (densityExpansion M hE κ D P) - natRank M R) ≤
      (spanFinset M R (densityExpansion M hE κ D P) D
        (natRank M (densityExpansion M hE κ D P) - natRank M R)).card := by
  set Q := densityExpansion M hE κ D P with hQdef
  have hQ : IsDensityMax M κ D P Q := (densityExpansion_spec M hE κ D P).1
  have hcomp : ∀ B : Set α, M.IsFlat B → R ⊆ B → B ⊆ Q →
      κ * (natRank M Q - natRank M B) ≤ (D ∩ (Q \ B)).ncard := by
    intro B hB hRB hBQ
    have hPB : P ⊆ B := hPR.trans hRB
    have hm := hQ.2.2 B hB hPB
    dsimp [densityObjective] at hm
    have hrB : natRank M B ≤ natRank M Q := natRank_mono M hBQ
    have hdiff : (D ∩ (Q \ B)).ncard = (D ∩ Q).ncard - (D ∩ B).ncard := by
      have hsub : D ∩ B ⊆ D ∩ Q :=
        fun x hx => ⟨hx.1, hBQ hx.2⟩
      have hset : D ∩ (Q \ B) = (D ∩ Q) \ (D ∩ B) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      rw [hset]
      have hfin : (D ∩ B).ncard ≤ (D ∩ Q).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have happ : ((D ∩ Q) \ (D ∩ B)).ncard + (D ∩ B).ncard = (D ∩ Q).ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
      omega
    have hmul : κ * natRank M B + κ * (natRank M Q - natRank M B) =
        κ * natRank M Q := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hrB]
    -- From `hm` over ℤ (with `hdiff` substituted) to the natural inequality.
    rw [hdiff]
    have hle : (D ∩ B).ncard ≤ (D ∩ Q).ncard :=
      Set.ncard_le_ncard (fun x hx => ⟨hx.1, hBQ hx.2⟩) (Set.toFinite _)
    have hcast : ((κ * natRank M B + κ * (natRank M Q - natRank M B) : ℕ) : ℤ) =
        (κ : ℤ) * natRank M Q := by exact_mod_cast hmul
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    have hfinZ : ((κ * (natRank M Q - natRank M B) : ℕ) : ℤ) ≤
        (((D ∩ Q).ncard - (D ∩ B).ncard : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub hrB, Int.ofNat_sub hle] at hcast ⊢
      omega
    exact_mod_cast hfinZ
  exact spanning_set_count_ge hQ.1 κ hκ
    (natRank M Q - natRank M R) R hR hRQ rfl hcomp

end TightCorner


