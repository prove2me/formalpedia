-- Prove2me | Definitions.hex_2f.hex_da.Def_WeilConjectures_Etale_ProperBaseChangeP1Idempotents
-- name    : WeilConjectures_Etale_ProperBaseChangeP1Idempotents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:37.319517+00:00
-- url     : https://prove2.me/theorems/2fdac263-bb23-5ea7-a37a-6ec3ff267969
-- title:
--   Idempotents of global functions and clopen subsets
-- statement:
--   - `Idem R`: the idempotents of a ring $R$; `idemMap φ` the map they induce along a ring map.
--   - In a local ring an idempotent is $0$ or $1$.
--   - For a scheme $T$ and an idempotent $e\in\Gamma(T,\mathcal O)$: the germ of $e$ at $x$ is $1$ or $0$ according as $x\in D(e)$; $D(e)$ is clopen; idempotents are determined by $D(e)$; every clopen subset is $D(e)$ for some idempotent $e$; preimages of $D(e)$ are basic opens.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Idempotents of global functions and clopen subsets -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace WeilConjectures.Etale.ProperBaseChangeP1

universe u v

/-- The idempotent elements of a commutative ring. -/
abbrev Idem (R : CommRingCat.{u}) : Type u := {e : R // IsIdempotentElem e}

/-- The map on idempotents induced by a ring map. -/
def idemMap {R S : CommRingCat.{u}} (φ : R ⟶ S) : Idem R → Idem S :=
  fun e ↦ ⟨φ e.1, e.2.map φ.hom⟩

@[simp] lemma idemMap_val {R S : CommRingCat.{u}} (φ : R ⟶ S) (e : Idem R) :
    (idemMap φ e).1 = φ e.1 := rfl

lemma eq_ite_of_isIdempotentElem {R : Type*} [CommRing R] [IsLocalRing R] {g : R}
    (hg : IsIdempotentElem g) [Decidable (IsUnit g)] : g = if IsUnit g then 1 else 0 := by
  split_ifs with h
  · exact (IsIdempotentElem.iff_eq_one_of_isUnit h).1 hg
  · have h1 : IsUnit (1 - g) := (IsLocalRing.isUnit_or_isUnit_one_sub_self g).resolve_left h
    have h0 : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hg.eq, sub_self]
    obtain ⟨w, hw⟩ := h1
    calc g = g * (1 - g) * ↑w⁻¹ := by rw [← hw, mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h0, zero_mul]

section Scheme

variable {T : Scheme.{u}}

lemma memTop (x : T) : x ∈ (⊤ : T.Opens) := trivial

lemma germ_eq_ite {e : Γ(T, ⊤)} (he : IsIdempotentElem e) (x : T) [Decidable (x ∈ T.basicOpen e)] :
    T.presheaf.germ ⊤ x (memTop x) e = if x ∈ T.basicOpen e then 1 else 0 := by
  classical
  have hg : IsIdempotentElem (T.presheaf.germ ⊤ x (memTop x) e) := he.map _
  rw [eq_ite_of_isIdempotentElem hg]
  simp only [← T.mem_basicOpen e x (memTop x)]

theorem isClopen_basicOpen_of_isIdempotentElem {e : Γ(T, ⊤)} (he : IsIdempotentElem e) :
    IsClopen (T.basicOpen e : Set T) := by
  classical
  refine ⟨?_, (T.basicOpen e).isOpen⟩
  have : (T.basicOpen e : Set T)ᶜ = T.basicOpen (1 - e) := by
    ext x
    change x ∉ T.basicOpen e ↔ x ∈ T.basicOpen (1 - e)
    rw [T.mem_basicOpen (1 - e) x (memTop x), map_sub, map_one, germ_eq_ite he x]
    split_ifs with h <;> simp [h]
  rw [← isOpen_compl_iff, this]
  exact (T.basicOpen (1 - e)).isOpen

theorem eq_of_basicOpen_eq {e e' : Γ(T, ⊤)} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : T.basicOpen e = T.basicOpen e') : e = e' := by
  classical
  refine TopCat.Presheaf.section_ext T.sheaf ⊤ e e' fun x hx ↦ ?_
  change T.presheaf.germ ⊤ x (memTop x) e = T.presheaf.germ ⊤ x (memTop x) e'
  rw [germ_eq_ite he x, germ_eq_ite he' x, h]

theorem exists_isIdempotentElem_basicOpen_eq {U : Set T} (hU : IsClopen U) :
    ∃ e : Γ(T, ⊤), IsIdempotentElem e ∧ (T.basicOpen e : Set T) = U := by
  classical
  let U' : T.Opens := ⟨U, hU.isOpen⟩
  let V' : T.Opens := ⟨Uᶜ, hU.isClosed.isOpen_compl⟩
  let W : Bool → T.Opens := fun b ↦ match b with
    | true => U'
    | false => V'
  let sf : (b : Bool) → Γ(T, W b) := fun b ↦ match b with
    | true => (1 : Γ(T, U'))
    | false => (0 : Γ(T, V'))
  have hcov : (⊤ : T.Opens) ≤ iSup W := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ U
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  have hcompat : TopCat.Presheaf.IsCompatible T.sheaf.obj W sf := by
    intro b b'
    refine TopCat.Presheaf.section_ext T.sheaf _ _ _ fun x hx ↦ ?_
    change T.presheaf.germ _ x hx (T.presheaf.map _ (sf b)) =
      T.presheaf.germ _ x hx (T.presheaf.map _ (sf b'))
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    have h1 := hx.1
    have h2 := hx.2
    cases b <;> cases b'
    · rfl
    · exact absurd (h2 : x ∈ U) (h1 : x ∈ Uᶜ)
    · exact absurd (h1 : x ∈ U) (h2 : x ∈ Uᶜ)
    · rfl
  obtain ⟨s₀, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' T.sheaf W ⊤
    (fun b ↦ homOfLE le_top) hcov sf hcompat
  let s : Γ(T, ⊤) := s₀
  have hs' : ∀ b, T.presheaf.map (homOfLE le_top : W b ⟶ ⊤).op s = sf b := hs
  have hgerm : ∀ x : T, T.presheaf.germ ⊤ x (memTop x) s = if x ∈ U then 1 else 0 := by
    intro x
    by_cases hx : x ∈ U
    · rw [if_pos hx]
      have h1 := TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE le_top : U' ⟶ ⊤) x hx s
      rw [hs' true] at h1
      exact h1.symm.trans (map_one _)
    · rw [if_neg hx]
      have h1 := TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE le_top : V' ⟶ ⊤) x
        (show x ∈ Uᶜ from hx) s
      rw [hs' false] at h1
      exact h1.symm.trans (map_zero _)
  refine ⟨s, ?_, ?_⟩
  · refine TopCat.Presheaf.section_ext T.sheaf ⊤ (s * s) s fun x hx ↦ ?_
    change T.presheaf.germ ⊤ x (memTop x) (s * s) = T.presheaf.germ ⊤ x (memTop x) s
    rw [map_mul, hgerm x]
    split_ifs <;> simp
  · ext x
    change x ∈ T.basicOpen s ↔ x ∈ U
    rw [T.mem_basicOpen s x (memTop x), hgerm x]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      exact not_isUnit_zero

lemma preimage_basicOpen_top {S : Scheme.{u}} (g : S ⟶ T) (e : Γ(T, ⊤)) :
    g.base ⁻¹' (T.basicOpen e : Set T) = (S.basicOpen (g.appTop e) : Set S) := by
  exact congrArg SetLike.coe (Scheme.preimage_basicOpen g e)

end Scheme

end WeilConjectures.Etale.ProperBaseChangeP1


