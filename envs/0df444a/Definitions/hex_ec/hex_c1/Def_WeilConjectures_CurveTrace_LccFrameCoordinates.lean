-- Prove2me | Definitions.hex_ec.hex_c1.Def_WeilConjectures_CurveTrace_LccFrameCoordinates
-- name    : WeilConjectures_CurveTrace_LccFrameCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:25.708352+00:00
-- url     : https://prove2.me/theorems/ecc18809-1eb4-54be-9545-bb0d55688e8c
-- title:
--   Coordinates of sections of a sheaf in a frame, and their behaviour under restriction and deck transformations
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ an abelian group and $U$ an étale $X$-scheme. Let $R$ be a relative frame representation of $L$ with values in $M$ over $U$ (`RelRepr L M U`): an étale $P\to U$ with a frame $z\colon M\to L(P)$, universal among frames over étale objects of $U$. For $a\colon V\to P$ and a locally constant function $c\colon V\to M$, $\Phi_a(c)\in L(V)$ denotes the section with coordinates $c$ in the frame $z$ restricted along $a$; by definition of a frame, $\Phi_a$ is bijective.
--
--   - `coordinates`: for $a\colon V\to P$, the additive isomorphism $L(V)\cong\{\text{locally constant } V\to M\}$ inverse to $\Phi_a$.
--   - `Phi_coordinates`: $\Phi_a(\mathrm{coordinates}_a(s))=s$.
--   - `coordinates_natural`: for $b\colon W\to V$, the coordinates of $s|_W$ with respect to $b\,;a$ are the pullback along $b$ of the coordinates of $s$ with respect to $a$.
--   - `Phi_deck`: for an additive automorphism $e$ of $M$, with associated deck transformation $\mathrm{deck}(e)\colon P\to P$, one has $\Phi_{a;\mathrm{deck}(e)}(c)=\Phi_a(e\circ c)$.
--   - `coordinates_deck`: the coordinates of $s$ with respect to $a\,;\mathrm{deck}(e)$ are $e^{-1}$ applied to the coordinates of $s$ with respect to $a$.
--
--   **Formalization Note.** Schemes are in universe $0$ and $M$ is in `Type`. Sections $L(V)$ are `Γs L V`; the deck transformation is the one defined in the bundle on the Galois action of frame covers.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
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
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_6a.hex_8c.Def_WeilConjectures_CurveTrace_LccFrameDescent
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FrameCover

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] {U : X.Etale} (R : WeilConjectures.TraceFormula.Finiteness.RelRepr L M U)

def _root_.WeilConjectures.CurveTrace.FrameCover.coordinates (V : X.Etale) (a : V ⟶ R.P) : WeilConjectures.TraceFormula.Finiteness.Γs L V ≃+ LocallyConstant V.left M :=
  (AddEquiv.ofBijective (WeilConjectures.TraceFormula.Finiteness.PhiHom R.z a) (R.frame V a)).symm

theorem _root_.WeilConjectures.CurveTrace.FrameCover.Phi_coordinates (V : X.Etale) (a : V ⟶ R.P) (s : WeilConjectures.TraceFormula.Finiteness.Γs L V) :
    WeilConjectures.TraceFormula.Finiteness.Phi R.z a (WeilConjectures.CurveTrace.FrameCover.coordinates R V a s) = s :=
  (AddEquiv.ofBijective (WeilConjectures.TraceFormula.Finiteness.PhiHom R.z a) (R.frame V a)).apply_symm_apply s

theorem _root_.WeilConjectures.CurveTrace.FrameCover.coordinates_natural {V W : X.Etale} (a : V ⟶ R.P) (b : W ⟶ V) (s : WeilConjectures.TraceFormula.Finiteness.Γs L V) :
    WeilConjectures.CurveTrace.FrameCover.coordinates R W (b ≫ a) (L.obj.map b.op s) = WeilConjectures.TraceFormula.Finiteness.lcComap b (WeilConjectures.CurveTrace.FrameCover.coordinates R V a s) := by
  apply (R.frame W (b ≫ a)).injective
  rw [WeilConjectures.CurveTrace.FrameCover.Phi_coordinates, WeilConjectures.TraceFormula.Finiteness.Phi_natural, WeilConjectures.CurveTrace.FrameCover.Phi_coordinates]

theorem _root_.WeilConjectures.CurveTrace.FrameCover.Phi_deck {V : X.Etale} (a : V ⟶ R.P) (e : M ≃+ M) (c : LocallyConstant V.left M) :
    WeilConjectures.TraceFormula.Finiteness.Phi R.z (a ≫ WeilConjectures.CurveTrace.FrameCover.deck R e) c = WeilConjectures.TraceFormula.Finiteness.Phi R.z a (c.map e) := by
  rw [← WeilConjectures.TraceFormula.Finiteness.Phi_frRes R.z (WeilConjectures.CurveTrace.FrameCover.deck R e) a c, WeilConjectures.CurveTrace.FrameCover.deck_frame, ← WeilConjectures.CurveTrace.FrameCover.frSmul_const R.z e, WeilConjectures.TraceFormula.Finiteness.Phi_frSmul]
  congr 1

theorem _root_.WeilConjectures.CurveTrace.FrameCover.coordinates_deck {V : X.Etale} (a : V ⟶ R.P) (e : M ≃+ M) (s : WeilConjectures.TraceFormula.Finiteness.Γs L V) :
    WeilConjectures.CurveTrace.FrameCover.coordinates R V (a ≫ WeilConjectures.CurveTrace.FrameCover.deck R e) s = (WeilConjectures.CurveTrace.FrameCover.coordinates R V a s).map e.symm := by
  apply (R.frame V (a ≫ WeilConjectures.CurveTrace.FrameCover.deck R e)).injective
  rw [WeilConjectures.CurveTrace.FrameCover.Phi_coordinates, WeilConjectures.CurveTrace.FrameCover.Phi_deck]
  have hc : ((WeilConjectures.CurveTrace.FrameCover.coordinates R V a s).map e.symm).map e = WeilConjectures.CurveTrace.FrameCover.coordinates R V a s := by
    apply LocallyConstant.ext
    intro x
    exact e.apply_symm_apply _
  rw [hc, WeilConjectures.CurveTrace.FrameCover.Phi_coordinates]

end WeilConjectures.CurveTrace.FrameCover

end


