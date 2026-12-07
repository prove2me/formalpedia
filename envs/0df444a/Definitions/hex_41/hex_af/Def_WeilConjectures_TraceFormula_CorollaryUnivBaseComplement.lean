-- Prove2me | Definitions.hex_41.hex_af.Def_WeilConjectures_TraceFormula_CorollaryUnivBaseComplement
-- name    : WeilConjectures_TraceFormula_CorollaryUnivBaseComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:49.879725+00:00
-- url     : https://prove2.me/theorems/41af7ac3-9818-5c39-bb1f-7c48060b47d5
-- title:
--   Linear extension of a semilinear map from a free module, as a chain map on a base-changed matrix complex, and its effect on cohomology
-- statement:
--   Let $\sigma\colon R\to A$ be a homomorphism of commutative rings. For an $A$-module $M$ and a $\sigma$-semilinear map $g\colon R^n\to M$, `tildeU σ g` is the $A$-linear map $A^n\to M$ with the same values on the standard basis.
--
--   - `TraceFormula.Univ.tildeU_comp`: for $w\in R^n$, `tildeU σ g` sends $\sigma(w)$ (coordinatewise) to $g(w)$.
--   - `TraceFormula.Univ.isChain_tildeU`: assume $\sigma$ surjective. Let $C$ be a matrix complex over $R$, $L$ a complex of $A$-modules and $(g_i)$ a $\sigma$-semilinear chain map from the complex of modules of $C$ to $L$. Then the maps `tildeU σ g_i` form a chain map from the complex of modules of the base-changed matrix complex $\sigma(C)$ to $L$.
--   - `TraceFormula.Univ.Hmap_tildeU`: on cohomology, the map induced by $\sigma$ from $C$ to $\sigma(C)$ followed by the map induced by this chain map is the map induced by $(g_i)$.
--
--   **Formalization Note.** $R$, $A$ are in `Type`; complexes are indexed by $\mathbb N$. The file declares further variables (additive isomorphisms between two pairs of complexes) that these statements do not use. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hC : ∀ i x, eC (i + 1) (C.d i x) = C'.d i (eC i x))` is not a hypothesis of `isChain_tildeU`, `Hmap_tildeU`; `(hD : ∀ i y, eD (i + 1) (D.d i y) = D'.d i (eD i y))` is not a hypothesis of `Hmap_tildeU`; `(hf : ∀ i x, eD i (f i x) = f' i (eC i x))` is not a hypothesis of `Hmap_tildeU`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_9d.hex_f0.Def_WeilConjectures_TraceFormula_CorollaryModelBase
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Transfer

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S]
  {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u, v'} R} {C' : WeilConjectures.TraceFormula.Model.Cx.{u', w} S} {D' : WeilConjectures.TraceFormula.Model.Cx.{u', w'} S}
  {f : ∀ i, C.X i →ₗ[R] D.X i} {f' : ∀ i, C'.X i →ₗ[S] D'.X i}
  (eC : ∀ i, C.X i ≃+ C'.X i) (eD : ∀ i, D.X i ≃+ D'.X i)
  (hC : ∀ i x, eC (i + 1) (C.d i x) = C'.d i (eC i x))
  (hD : ∀ i y, eD (i + 1) (D.d i y) = D'.d i (eD i y))
  (hf : ∀ i x, eD i (f i x) = f' i (eC i x))

include hC hD hf

end Transfer

section Up

variable {R : Type} [CommRing R]

end Up

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

lemma _root_.WeilConjectures.TraceFormula.Univ.tildeU_comp {n : ℕ} {M : Type w} [AddCommGroup M] [Module A M] (g : (Fin n → R) →ₛₗ[σ] M)
    (w : Fin n → R) : WeilConjectures.TraceFormula.Univ.tildeU σ g (σ ∘ w) = g w := by
  have hw : w = ∑ b, w b • (Pi.single b 1 : Fin n → R) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, WeilConjectures.TraceFormula.Univ.tildeU, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smulₛₗ]
  rfl

variable (hσ : Function.Surjective σ)

include hσ

variable {r r' : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx R r} {D : WeilConjectures.TraceFormula.MatCx R r'}

lemma _root_.WeilConjectures.TraceFormula.Univ.isChain_tildeU {L : WeilConjectures.TraceFormula.Model.Cx.{0, w} A} {g : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (hg : WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx L g) :
    WeilConjectures.TraceFormula.Model.Cx.IsChain (C.map σ).toCx L fun i ↦ WeilConjectures.TraceFormula.Univ.tildeU σ (n := r i) (g i) := fun i v ↦ by
  obtain ⟨w, rfl⟩ := WeilConjectures.TraceFormula.Model.exists_comp_eq hσ v
  change WeilConjectures.TraceFormula.Univ.tildeU σ (g (i + 1)) ((C.d i).map σ *ᵥ (σ ∘ w)) = L.d i (WeilConjectures.TraceFormula.Univ.tildeU σ (g i) (σ ∘ w))
  rw [WeilConjectures.TraceFormula.Model.map_mulVec_comp, WeilConjectures.TraceFormula.Univ.tildeU_comp, WeilConjectures.TraceFormula.Univ.tildeU_comp]
  exact hg i w

lemma _root_.WeilConjectures.TraceFormula.Univ.Hmap_tildeU {L : WeilConjectures.TraceFormula.Model.Cx.{0, w} A} {g : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (hg : WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx L g) (i : ℕ) (x : C.H i) :
    WeilConjectures.TraceFormula.Model.Cx.Hmap (WeilConjectures.TraceFormula.Univ.isChain_tildeU hσ hg) i
      (WeilConjectures.TraceFormula.MatCx.Hmap (C := C) (C' := C.map σ) (f := σ) (fun _ ↦ rfl) i x) = WeilConjectures.TraceFormula.Model.Cx.Hmap hg i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  exact congrArg L.cls (Subtype.ext (WeilConjectures.TraceFormula.Univ.tildeU_comp (g i) (z : Fin (r i) → R)))

end Tilde

section BaseChange

end BaseChange

section QIso

end QIso

end WeilConjectures.TraceFormula.Univ

end


