-- Prove2me | Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:46.400839+00:00
-- url     : https://prove2.me/theorems/7472707e-bed6-5219-b100-0898890783aa
-- title:
--   The Godement resolution of an equivariant homomorphism sheaf
-- statement:
--   For $G$ finite acting on a sheaf $A$ and on a finite group $M$ by $\sigma$:
--   - `actionResolution A`: the normalized Godement resolution of $A$ with its $G$-action; `stage A q`: its $q$-th quotient; `resolutionTermIso`: its $q$-th term is the Godement step of the $q$-th stage.
--   - `resolution σ A`: the equivariant homomorphisms from $M$ into it; its terms are acyclic, and when $A$ is killed by $n$ with stalks injective over $\mathbb Z/n[G]$ it is exact in positive degrees.
--   - `augmentationMap`, `augmentationMap_kernel`, `augmentation`: the augmentation from the equivariant homomorphism sheaf, a kernel and then a quasi-isomorphism.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_04.hex_3b.Def_WeilConjectures_CurveTrace_PerfectFiniteHomGodement
import Definitions.hex_ab.hex_2e.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSequence
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_53.hex_bd.Def_WeilConjectures_CurveTrace_PerfectLiftGroupAction
import Definitions.hex_ae.hex_a0.Def_WeilConjectures_CurveTrace_PerfectResolutionCriterion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement resolution of an equivariant homomorphism sheaf -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (SmallEtaleAbelianSheaf X) G)

/-- The normalized Godement resolution of a sheaf with group action. -/
def actionResolution : CochainComplex (Action (SmallEtaleAbelianSheaf X) G) ℕ :=
  liftGroupAction (Godement.Normalized.complex X A.V)
    (((Godement.Normalized.complexFunctor X).mapEnd A.V).comp A.ρ)

/-- The iterated Godement quotient of a sheaf with group action. -/
abbrev stage (q : ℕ) := ((Godement.quotientIter X q).mapAction G).obj A

/-- A term of the resolution as the Godement step of a stage. -/
def resolutionTermIso (q : ℕ) : (actionResolution A).X q ≅
    ((Godement.step X).mapAction G).obj (stage A q) :=
  Action.mkIso (Iso.refl _) (fun _ => by rfl)

/-- The equivariant homomorphism sheaves into the Godement resolution. -/
def resolution : CochainComplex (SmallEtaleAbelianSheaf X) ℕ :=
  ((functor σ).mapHomologicalComplex (ComplexShape.up ℕ)).obj (actionResolution A)

theorem resolution_term_acyclic (q : ℕ) :
    Abelian.IsExtAcyclic (Godement.integralSheaf X) ((resolution σ A).X q) :=
  (godement_acyclic σ (stage A q)).of_iso
    ((functor σ).mapIso (resolutionTermIso A q)).symm

theorem resolution_d (q : ℕ) :
    (resolution σ A).d q (q + 1) =
      (functor σ).map (godementQuotientProjection (stage A q)) ≫
        (functor σ).map (godementUnit (stage A (q + 1))) := by
  change (functor σ).map ((actionResolution A).d q (q + 1)) = _
  rw [← Functor.map_comp]
  congr 1
  apply Action.hom_ext
  change (Godement.Normalized.complex X A.V).d q (q + 1) = _
  simp [Godement.Normalized.complex, CochainComplex.of_d,
    Godement.Normalized.boundary_app, godementQuotientProjection, godementUnit, stage, Functor.mapAction]

theorem resolutionTermIso_comm (q : ℕ) :
    ((functor σ).mapIso (resolutionTermIso A q)).hom ≫
      (functor σ).map (godementQuotientProjection (stage A q)) ≫
        (functor σ).map (godementUnit (stage A (q + 1))) =
      (resolution σ A).d q (q + 1) ≫
        ((functor σ).mapIso (resolutionTermIso A (q + 1))).hom := by
  change (functor σ).map (resolutionTermIso A q).hom ≫
    (functor σ).map (godementQuotientProjection (stage A q)) ≫
      (functor σ).map (godementUnit (stage A (q + 1))) =
    (functor σ).map ((actionResolution A).d q (q + 1)) ≫
      (functor σ).map (resolutionTermIso A (q + 1)).hom
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Action.hom_ext
  change (𝟙 _ ≫ _) ≫ _ = (Godement.Normalized.complex X A.V).d q (q + 1) ≫ 𝟙 _
  simp [Godement.Normalized.complex, CochainComplex.of_d, Godement.Normalized.boundary_app,
    godementQuotientProjection, godementUnit, stage, Functor.mapAction]

variable (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))

include hA hi in
theorem resolution_exactAt_succ (q : ℕ) : (resolution σ A).ExactAt (q + 1) := by
  let S₀ := (godementSequence (stage A q)).map (functor σ)
  let S₁ := (godementSequence (stage A (q + 1))).map (functor σ)
  let S₂ := (godementSequence (stage A (q + 1 + 1))).map (functor σ)
  have h₀ : S₀.ShortExact := iterated_godement_shortExact σ A n hA q hi
  have h₁ : S₁.ShortExact := iterated_godement_shortExact σ A n hA (q + 1) hi
  have h₂ : S₂.ShortExact := iterated_godement_shortExact σ A n hA (q + 1 + 1) hi
  let : Epi S₀.g := h₀.epi_g
  let : Mono S₂.f := h₂.mono_f
  rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 1 + 1) (by simp) (by simp)]
  let T := ShortComplex.mk (S₀.g ≫ S₁.f) (S₁.g ≫ S₂.f)
    (by simp [Category.assoc, reassoc_of% S₁.zero])
  have hT : T.Exact := exact_epi_mono_factors S₀.g S₁.f S₁.g S₂.f S₁.zero h₁.exact
  let e : (resolution σ A).sc' q (q + 1) (q + 1 + 1) ≅ T :=
    ShortComplex.isoMk ((functor σ).mapIso (resolutionTermIso A q))
      ((functor σ).mapIso (resolutionTermIso A (q + 1)))
      ((functor σ).mapIso (resolutionTermIso A (q + 1 + 1)))
      (resolutionTermIso_comm σ A q) (resolutionTermIso_comm σ A (q + 1))
  exact ShortComplex.exact_of_iso e.symm hT

/-- The augmentation map into degree zero of the resolution. -/
def augmentationMap : (functor σ).obj A ⟶ (resolution σ A).X 0 :=
  (functor σ).map (godementUnit A)

theorem augmentationMap_zero : augmentationMap σ A ≫ (resolution σ A).d 0 1 = 0 := by
  rw [resolution_d]
  change (functor σ).map (godementUnit A) ≫
    (functor σ).map (godementQuotientProjection A) ≫ _ = 0
  have hz : godementUnit A ≫ godementQuotientProjection A = 0 := (godementSequence A).zero
  rw [← Functor.map_comp_assoc, hz, Functor.map_zero, zero_comp]

include hA hi in
/-- The augmentation map is the kernel of the first differential. -/
def augmentationMap_kernel :
    IsLimit (KernelFork.ofι (augmentationMap σ A) (augmentationMap_zero σ A)) := by
  let S₀ := (godementSequence (stage A 0)).map (functor σ)
  let S₁ := (godementSequence (stage A 1)).map (functor σ)
  have h₀ : S₀.ShortExact := iterated_godement_shortExact σ A n hA 0 hi
  have h₁ : S₁.ShortExact := iterated_godement_shortExact σ A n hA 1 hi
  let : Mono S₀.f := h₀.mono_f
  let : Mono S₁.f := h₁.mono_f
  exact isKernelCompMono h₀.exact.fIsKernel S₁.f (resolution_d σ A 0)

/-- The augmentation as a map of complexes from the single complex. -/
def augmentation : (CochainComplex.single₀ (SmallEtaleAbelianSheaf X)).obj ((functor σ).obj A) ⟶
    resolution σ A :=
  ResolutionCriterion.augmentation _ _ (augmentationMap σ A) (augmentationMap_zero σ A)

include hA hi in
theorem augmentation_quasiIso : QuasiIso (augmentation σ A) :=
  ResolutionCriterion.quasiIso _ _ _ _ (augmentationMap_kernel σ A n hA hi)
    (resolution_exactAt_succ σ A n hA hi)

end WeilConjectures.CurveTrace.FiniteHom


