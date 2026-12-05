-- Prove2me | Definitions.hex_ad.hex_4a.Def_WeilConjectures_TraceFormula_CorollaryPNHcChart
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcChart
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:28:13.580336+00:00
-- url     : https://prove2.me/theorems/ad4a64e7-a015-56af-bfbc-35caf830fe4b
-- title:
--   An affine chart of projective space as an open of a product with the projective line
-- statement:
--   For a commutative ring $R$ and $n\in\mathbb N$, with `DL` the standard open $D_+(x_{n+1})\subset\mathbb P^{n+1}_R$ and `VL` the open $D_+(x_n)\times D_+(y_1)\subset\mathbb P^n_R\times\mathbb P^1_R$ (`SP R n`):
--   - `α₁`, `α₂`, `αS`, `αV`: the map $[x_0:\dots:x_{n+1}]\mapsto([x_1:\dots:x_{n+1}],[x_0:x_{n+1}])$ from `DL` into `VL`;
--   - `βP`, `βD`: the inverse map, from coordinates `uV`, `wV`, `dV`;
--   - `chartIso`: the resulting isomorphism `DL` $\cong$ `VL`.
--   - `Describes.appLE_rX_of_eq_one`, `Describes.comp_top` and the coordinate lemmas (`rD`, `c₁`, `c₂`, ...) describe maps to projective space by homogeneous coordinates.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An affine chart of projective space as an open of a product with the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

section Tools

variable {R : Type} [CommRing R] {M : ℕ} {T T' : Scheme.{0}}

lemma _root_.WeilConjectures.TraceFormula.Proj.Describes.appLE_rX_of_eq_one {a : T ⟶ PS R M} {c : Fin (M + 1) → Γ(T, ⊤)}
    (hd : Describes a ⊤ c) (k₀ : Fin (M + 1)) (h1 : c k₀ = 1) (j : Fin (M + 1))
    (h : (⊤ : T.Opens) ≤ a ⁻¹ᵁ DX R M k₀) :
    a.appLE (DX R M k₀) ⊤ h (rX R M k₀ j) = c j := by
  have hW : (⊤ : T.Opens) ≤ T.basicOpen (c k₀) := by rw [h1, Scheme.basicOpen_one]
  have e := hd.ratio_eq k₀ j hW
  rw [resT_self, resT_self] at e
  simpa only [h1, mul_one] using e

lemma _root_.WeilConjectures.TraceFormula.Proj.Describes.comp_top {a : T ⟶ PS R M} {c : Fin (M + 1) → Γ(T, ⊤)} (hd : Describes a ⊤ c)
    (h : T' ⟶ T) : Describes (h ≫ a) ⊤ (fun k ↦ h.appLE ⊤ ⊤ (fun _ _ ↦ trivial) (c k)) :=
  (hd.comp h).res (fun _ _ ↦ trivial)

end Tools

variable (R : Type) [CommRing R] (n : ℕ)

/-- The standard open `D₊(x_{n+1})` of `ℙ^{n+1}_R`. -/
abbrev DL : (PS R (n + 1)).Opens := DX R (n + 1) (Fin.last (n + 1))

lemma top_le_DL : (⊤ : (DL R n).toScheme.Opens) ≤ (DL R n).ι ⁻¹ᵁ DL R n :=
  fun _ _ ↦ by simp

/-- The coordinate functions `x_j / x_{n+1}` on `DL`. -/
def rD (j : Fin (n + 1 + 1)) : Γ((DL R n).toScheme, ⊤) :=
  (DL R n).ι.appLE (DL R n) ⊤ (top_le_DL R n) (rX R (n + 1) (Fin.last (n + 1)) j)

lemma rD_last : rD R n (Fin.last (n + 1)) = 1 := by rw [rD, rX_self, map_one]

lemma describes_ιD : Describes (DL R n).ι ⊤ (rD R n) :=
  Describes.of_le _ _ (top_le_DL R n)

/-- The structure map of `DL` to `Spec R`. -/
abbrev fD : (DL R n).toScheme ⟶ Spec (.of R) := (DL R n).ι ≫ ProjSpace.π R (n + 1)

/-- Coordinates `(x₁ : … : x_{n+1})` on `DL`. -/
def c₁ (k : Fin (n + 1)) : Γ((DL R n).toScheme, ⊤) := rD R n k.succ

/-- Coordinates `(x₀ : x_{n+1})` on `DL`. -/
def c₂ : Fin 2 → Γ((DL R n).toScheme, ⊤) := ![rD R n 0, rD R n (Fin.last (n + 1))]

lemma c₁_last : c₁ R n (Fin.last n) = 1 := by rw [c₁, Fin.succ_last, rD_last]

lemma c₂_one : c₂ R n 1 = 1 := by simp [c₂, rD_last]

lemma hc₁ : ⨆ k, (DL R n).toScheme.basicOpen (c₁ R n k) = ⊤ :=
  top_le_iff.mp (le_iSup_of_le (Fin.last n) (by rw [c₁_last, Scheme.basicOpen_one]))

lemma hc₂ : ⨆ k, (DL R n).toScheme.basicOpen (c₂ R n k) = ⊤ :=
  top_le_iff.mp (le_iSup_of_le 1 (by rw [c₂_one, Scheme.basicOpen_one]))

/-- The map `DL ⟶ ℙ^n_R` given by `c₁`. -/
def α₁ : (DL R n).toScheme ⟶ PS R n := toPN (fD R n) (c₁ R n) (hc₁ R n)

/-- The map `DL ⟶ ℙ¹_R` given by `c₂`. -/
def α₂ : (DL R n).toScheme ⟶ PS R 1 := toPN (fD R n) (c₂ R n) (hc₂ R n)

/-- The map `DL ⟶ ℙ^n_R × ℙ¹_R`. -/
def αS : (DL R n).toScheme ⟶ SP R n :=
  pullback.lift (α₁ R n) (α₂ R n) (by rw [α₁, α₂, toPN_π, toPN_π])

@[reassoc (attr := simp)] lemma αS_p₁ : αS R n ≫ p₁ R n = α₁ R n := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma αS_p₂ : αS R n ≫ p₂ R n = α₂ R n := pullback.lift_snd _ _ _

/-- The open `D₊(x_n) × D₊(y₁)` of `ℙ^n_R × ℙ¹_R`. -/
abbrev VL : (SP R n).Opens := VS (R := R) (N := n) (Fin.last n, 1)

lemma αS_preimage : αS R n ⁻¹ᵁ VL R n = ⊤ := by
  have h1 := (describes_toPN (fD R n) (c₁ R n) (hc₁ R n)).preimage (Fin.last n)
  have h2 := (describes_toPN (fD R n) (c₂ R n) (hc₂ R n)).preimage 1
  rw [c₁_last, Scheme.basicOpen_one, inf_top_eq] at h1
  rw [c₂_one, Scheme.basicOpen_one, inf_top_eq] at h2
  change αS R n ⁻¹ᵁ (p₁ R n ⁻¹ᵁ _ ⊓ p₂ R n ⁻¹ᵁ _) = ⊤
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    αS_p₁, αS_p₂]
  rw [α₁, h1, α₂, h2, inf_top_eq]

lemma range_αS : Set.range (αS R n) ⊆ (VL R n : Set (SP R n)) := by
  rintro _ ⟨x, rfl⟩
  have : x ∈ αS R n ⁻¹ᵁ VL R n := by rw [αS_preimage]; trivial
  exact this

/-- The map `DL ⟶ VL`. -/
def αV : (DL R n).toScheme ⟶ (VL R n).toScheme :=
  IsOpenImmersion.lift (VL R n).ι (αS R n) (by rw [Scheme.Opens.range_ι]; exact range_αS R n)

@[reassoc (attr := simp)] lemma αV_ι : αV R n ≫ (VL R n).ι = αS R n :=
  IsOpenImmersion.lift_fac _ _ _

/-- First projection from `VL` to `ℙ^n_R`. -/
abbrev g₁ : (VL R n).toScheme ⟶ PS R n := (VL R n).ι ≫ p₁ R n
/-- Second projection from `VL` to `ℙ¹_R`. -/
abbrev g₂ : (VL R n).toScheme ⟶ PS R 1 := (VL R n).ι ≫ p₂ R n

lemma top_le_g₁ : (⊤ : (VL R n).toScheme.Opens) ≤ g₁ R n ⁻¹ᵁ DX R n (Fin.last n) := by
  intro x _
  exact x.2.1

lemma top_le_g₂ : (⊤ : (VL R n).toScheme.Opens) ≤ g₂ R n ⁻¹ᵁ DX R 1 1 := by
  intro x _
  exact x.2.2

/-- Coordinates `x_k / x_n` on `VL` from the first factor. -/
def uV (k : Fin (n + 1)) : Γ((VL R n).toScheme, ⊤) :=
  (g₁ R n).appLE (DX R n (Fin.last n)) ⊤ (top_le_g₁ R n) (rX R n (Fin.last n) k)

/-- Coordinates `y_e / y₁` on `VL` from the second factor. -/
def wV (e : Fin 2) : Γ((VL R n).toScheme, ⊤) :=
  (g₂ R n).appLE (DX R 1 1) ⊤ (top_le_g₂ R n) (rX R 1 1 e)

lemma uV_last : uV R n (Fin.last n) = 1 := by rw [uV, rX_self, map_one]
lemma wV_one : wV R n 1 = 1 := by rw [wV, rX_self, map_one]

/-- Homogeneous coordinates on `VL` defining the inverse map to `ℙ^{n+1}_R`. -/
def dV : Fin (n + 1 + 1) → Γ((VL R n).toScheme, ⊤) := Fin.cases (wV R n 0) (uV R n)

lemma dV_last : dV R n (Fin.last (n + 1)) = 1 := by
  rw [← Fin.succ_last, dV, Fin.cases_succ, uV_last]

lemma hd : ⨆ k, (VL R n).toScheme.basicOpen (dV R n k) = ⊤ :=
  top_le_iff.mp (le_iSup_of_le (Fin.last (n + 1)) (by rw [dV_last, Scheme.basicOpen_one]))

/-- The structure map of `VL` to `Spec R`. -/
abbrev fV : (VL R n).toScheme ⟶ Spec (.of R) := (VL R n).ι ≫ πS R n

/-- The map `VL ⟶ ℙ^{n+1}_R` given by `dV`. -/
def βP : (VL R n).toScheme ⟶ PS R (n + 1) := toPN (fV R n) (dV R n) (hd R n)

lemma βP_preimage : βP R n ⁻¹ᵁ DL R n = ⊤ := by
  have h := (describes_toPN (fV R n) (dV R n) (hd R n)).preimage (Fin.last (n + 1))
  rw [dV_last, Scheme.basicOpen_one, inf_top_eq] at h
  exact h

/-- The map `VL ⟶ DL`. -/
def βD : (VL R n).toScheme ⟶ (DL R n).toScheme :=
  IsOpenImmersion.lift (DL R n).ι (βP R n) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have : x ∈ βP R n ⁻¹ᵁ DL R n := by rw [βP_preimage]; trivial
    exact this)

@[reassoc (attr := simp)] lemma βD_ι : βD R n ≫ (DL R n).ι = βP R n :=
  IsOpenImmersion.lift_fac _ _ _

lemma appLE_appLE_top {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens}
    (e₁ : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appLE ⊤ ⊤ (fun _ _ ↦ trivial) (g.appLE U ⊤ e₁ s) =
      (f ≫ g).appLE U ⊤ (fun x _ ↦ e₁ (Set.mem_univ (f x))) s := by
  rw [appLE_appLE]

lemma αV_dV (j : Fin (n + 1 + 1)) :
    (αV R n).appLE ⊤ ⊤ (fun _ _ ↦ trivial) (dV R n j) = rD R n j := by
  induction j using Fin.cases with
  | zero =>
    change (αV R n).appLE ⊤ ⊤ _ (wV R n 0) = _
    rw [wV, appLE_appLE_top]
    have h : αV R n ≫ g₂ R n = α₂ R n := by simp
    rw [appLE_congr_hom h _ _ _ (by rw [← h]; exact fun x _ ↦ top_le_g₂ R n (Set.mem_univ _))]
    exact (describes_toPN (fD R n) (c₂ R n) (hc₂ R n)).appLE_rX_of_eq_one 1 (c₂_one R n) 0 _
  | succ k =>
    change (αV R n).appLE ⊤ ⊤ _ (uV R n k) = _
    rw [uV, appLE_appLE_top]
    have h : αV R n ≫ g₁ R n = α₁ R n := by simp
    rw [appLE_congr_hom h _ _ _ (by rw [← h]; exact fun x _ ↦ top_le_g₁ R n (Set.mem_univ _))]
    exact (describes_toPN (fD R n) (c₁ R n) (hc₁ R n)).appLE_rX_of_eq_one (Fin.last n)
      (c₁_last R n) k _

lemma βD_rD (j : Fin (n + 1 + 1)) :
    (βD R n).appLE ⊤ ⊤ (fun _ _ ↦ trivial) (rD R n j) = dV R n j := by
  rw [rD, appLE_appLE_top]
  have h : βD R n ≫ (DL R n).ι = βP R n := βD_ι R n
  rw [appLE_congr_hom h _ _ _ (by rw [← h]; exact fun x _ ↦ top_le_DL R n (Set.mem_univ _))]
  exact (describes_toPN (fV R n) (dV R n) (hd R n)).appLE_rX_of_eq_one (Fin.last (n + 1))
    (dV_last R n) j _

lemma αV_βP : αV R n ≫ βP R n = (DL R n).ι := by
  have hdesc := (describes_toPN (fV R n) (dV R n) (hd R n)).comp_top (αV R n)
  have hf : (fun k ↦ (αV R n).appLE ⊤ ⊤ (fun _ _ ↦ trivial) (dV R n k)) = rD R n :=
    funext (αV_dV R n)
  rw [hf] at hdesc
  refine Describes.eq ?_ fun _ ↦ ⟨⊤, rD R n, trivial, hdesc, describes_ιD R n⟩
  rw [βP, Category.assoc, toPN_π, fV, ← Category.assoc, αV_ι, πS, ← Category.assoc, αS_p₁, α₁,
    toPN_π]

lemma βD_α₁ : βD R n ≫ α₁ R n = g₁ R n := by
  have hdesc := (describes_toPN (fD R n) (c₁ R n) (hc₁ R n)).comp_top (βD R n)
  have hf : (fun k ↦ (βD R n).appLE ⊤ ⊤ (fun _ _ ↦ trivial) (c₁ R n k)) = uV R n := by
    funext k
    rw [c₁, βD_rD, dV, Fin.cases_succ]
  rw [← α₁, hf] at hdesc
  refine Describes.eq ?_ fun _ ↦ ⟨⊤, uV R n, trivial, hdesc,
    Describes.of_le _ _ (top_le_g₁ R n)⟩
  rw [α₁, Category.assoc, toPN_π, fD, ← Category.assoc, βD_ι, βP, toPN_π]
  simp [fV, πS]

lemma βD_α₂ : βD R n ≫ α₂ R n = g₂ R n := by
  have hdesc := (describes_toPN (fD R n) (c₂ R n) (hc₂ R n)).comp_top (βD R n)
  have hf : (fun k ↦ (βD R n).appLE ⊤ ⊤ (fun _ _ ↦ trivial) (c₂ R n k)) = wV R n := by
    funext e
    fin_cases e
    · change (βD R n).appLE ⊤ ⊤ _ (rD R n 0) = _
      rw [βD_rD]; rfl
    · change (βD R n).appLE ⊤ ⊤ _ (rD R n (Fin.last (n + 1))) = _
      rw [βD_rD, dV_last]
      exact (wV_one R n).symm
  rw [← α₂, hf] at hdesc
  refine Describes.eq ?_ fun _ ↦ ⟨⊤, wV R n, trivial, hdesc,
    Describes.of_le _ _ (top_le_g₂ R n)⟩
  rw [α₂, Category.assoc, toPN_π, fD, ← Category.assoc, βD_ι, βP, toPN_π, fV, πS,
    ← Category.assoc, Category.assoc, pullback.condition]
  rfl

/-- The isomorphism between the chart `DL` of `ℙ^{n+1}_R` and the open `VL` of `ℙ^n_R × ℙ¹_R`. -/
def chartIso : (DL R n).toScheme ≅ (VL R n).toScheme where
  hom := αV R n
  inv := βD R n
  hom_inv_id := by
    rw [← cancel_mono (DL R n).ι, Category.assoc, βD_ι, αV_βP, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (VL R n).ι, Category.assoc, αV_ι, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, αS_p₁, βD_α₁]
    · rw [Category.assoc, αS_p₂, βD_α₂]

lemma chartIso_hom_ι : (chartIso R n).hom ≫ (VL R n).ι = αS R n := αV_ι R n

end WeilConjectures.TraceFormula.ModEll.PNHc


