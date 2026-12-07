-- Prove2me | Definitions.hex_57.hex_7c.Def_WeilConjectures_TraceFormula_CorollaryModelMatComplement
-- name    : WeilConjectures_TraceFormula_CorollaryModelMatComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:42.824672+00:00
-- url     : https://prove2.me/theorems/577c389b-720d-5d23-b669-7de10c10c698
-- title:
--   Maps of matrix complexes as chain maps of the associated complexes of modules, and the induced maps on cohomology
-- statement:
--   Let $R$ be a commutative ring. A matrix complex of ranks $r$ (`MatCx R r`) is a sequence of matrices $d_i$ of size $r(i+1)\times r(i)$ with $d_{i+1}d_i=0$; it defines a complex of free modules $R^{r(i)}$ (`toCx`). A map of matrix complexes $C\to D$ is a family of matrices $f_i$ with $f_{i+1}d^C_i=d^D_if_i$ (`Minimal.IsHom`).
--
--   - `TraceFormula.Model.isChain_lin`: for a map of matrix complexes, the linear maps defined by the matrices $f_i$ form a chain map between the associated complexes of modules.
--   - `TraceFormula.Model.Hhom_eq_Hmap`: the map on cohomology defined for matrix complexes (`Minimal.Hhom`) agrees with the map on cohomology induced by this chain map (`Cx.Hmap`).
--   - `TraceFormula.Model.Hendo_eq_Hmap`: the same for an endomorphism of a matrix complex.
--
--   **Formalization Note.** Complexes are indexed by $\mathbb N$ with differentials of degree $+1$; `Cx` and `MatCx` are structures of this project, not Mathlib's `HomologicalComplex`.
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
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : WeilConjectures.TraceFormula.MatCx R r} {D : WeilConjectures.TraceFormula.MatCx R r'} {E : WeilConjectures.TraceFormula.MatCx R r''}

lemma _root_.WeilConjectures.TraceFormula.Model.isChain_lin {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : WeilConjectures.TraceFormula.Minimal.IsHom C D f) :
    WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx D.toCx (WeilConjectures.TraceFormula.Model.lin f) := fun i (x : Fin (r i) → R) ↦ by
  show f (i + 1) *ᵥ (C.d i *ᵥ x) = D.d i *ᵥ (f i *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf i]


lemma _root_.WeilConjectures.TraceFormula.Model.Hhom_eq_Hmap {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : WeilConjectures.TraceFormula.Minimal.IsHom C D f) (i : ℕ)
    (x : C.H i) : WeilConjectures.TraceFormula.Minimal.Hhom hf i x = WeilConjectures.TraceFormula.Model.Cx.Hmap (WeilConjectures.TraceFormula.Model.isChain_lin hf) i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rfl

lemma _root_.WeilConjectures.TraceFormula.Model.Hendo_eq_Hmap {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ)
    (x : C.H i) : WeilConjectures.TraceFormula.MatCx.Hendo hφ i x = WeilConjectures.TraceFormula.Model.Cx.Hmap (WeilConjectures.TraceFormula.Model.isChain_lin (C := C) (D := C) hφ) i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rfl

end Mat

section Nakayama

end Nakayama

end WeilConjectures.TraceFormula.Model

end


