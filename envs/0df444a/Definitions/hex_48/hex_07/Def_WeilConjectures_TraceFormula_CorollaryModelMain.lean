-- Prove2me | Definitions.hex_48.hex_07.Def_WeilConjectures_TraceFormula_CorollaryModelMain
-- name    : WeilConjectures_TraceFormula_CorollaryModelMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:49.51318+00:00
-- url     : https://prove2.me/theorems/4807791a-54dc-5bca-bf98-bd2599aabda0
-- title:
--   The structure of a compatible system of flat complexes of $\mathbb Z/\ell^{\nu+1}$-modules with endomorphisms computing the étale cohomology of a scheme with a self-map
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme and $g\colon X\to X$ a morphism. Complexes are cochain complexes of modules indexed by $\mathbb N$ (the structure `Cx` of this project).
--
--   - `TraceFormula.Model.LamModel ℓ X g`: the structure consisting of, for every $\nu\ge0$,
--     - a complex $L_\nu$ of flat $\mathbb Z/\ell^{\nu+1}$-modules, zero in large degrees (fields `L`, `flat`, `bound`);
--     - a chain endomorphism $F_\nu$ of $L_\nu$ (fields `F`, `F_chain`);
--     - a chain map $\rho_\nu\colon L_{\nu+1}\to L_\nu$, semilinear over the reduction $\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$, inducing bijections $\mathbb Z/\ell^{\nu+1}\otimes L_{\nu+1}^i\to L_\nu^i$, and commuting with the maps $F$ up to homotopy (fields `ρ`, `ρ_chain`, `bc`, `ρ_F`);
--     - additive isomorphisms $e_\nu\colon H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})\cong H^i(L_\nu)$ carrying reduction to the map induced by $\rho_\nu$ and pullback along $g$ to the map induced by $F_\nu$ (fields `e`, `e_red`, `e_frob`).
--   - `TraceFormula.Model.redZ_surjective`: the reduction $\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$ is surjective. This statement holds for every natural number $\ell$, prime or not.
--
--   The flatness field is registered as an instance. The file constructs no such structure.
--
--   **Formalization Note.** $X$ is in an arbitrary universe; the modules of the complexes are in `Type`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_9d.hex_f0.Def_WeilConjectures_TraceFormula_CorollaryModelBase
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime]


structure _root_.WeilConjectures.TraceFormula.Model.LamModel (X : Scheme.{u}) (g : X ⟶ X) where
  L : ∀ ν, WeilConjectures.TraceFormula.Model.Cx.{0, 0} (ZMod (ℓ ^ (ν + 1)))
  flat : ∀ ν i, Module.Flat (ZMod (ℓ ^ (ν + 1))) ((L ν).X i)
  bound : ∀ ν, ∃ M, ∀ i, M < i → Subsingleton ((L ν).X i)
  F : ∀ ν i, (L ν).X i →ₗ[ZMod (ℓ ^ (ν + 1))] (L ν).X i
  F_chain : ∀ ν, WeilConjectures.TraceFormula.Model.Cx.IsChain (L ν) (L ν) (F ν)
  ρ : ∀ ν i, (L (ν + 1)).X i →ₛₗ[WeilConjectures.Etale.redZ (ℓ := ℓ) ν] (L ν).X i
  ρ_chain : ∀ ν, WeilConjectures.TraceFormula.Model.Cx.IsChain (L (ν + 1)) (L ν) (ρ ν)
  ρ_F : ∀ ν, WeilConjectures.TraceFormula.Model.Cx.Htp (L (ν + 1)) (L ν) (fun i ↦ (ρ ν i).comp (F (ν + 1) i))
    fun i ↦ (F ν i).comp (ρ ν i)
  bc : ∀ ν i, Function.Bijective (WeilConjectures.TraceFormula.Model.bcMap (WeilConjectures.Etale.redZ (ℓ := ℓ) ν) (ρ ν i))
  e : ∀ ν i, WeilConjectures.Etale.Hfin ℓ X ν i ≃+ (L ν).H i
  e_red : ∀ ν i (x : WeilConjectures.Etale.Hfin ℓ X (ν + 1) i),
    e ν i (WeilConjectures.Etale.redH ℓ X ν i x) = WeilConjectures.TraceFormula.Model.Cx.Hmap (ρ_chain ν) i (e (ν + 1) i x)
  e_frob : ∀ ν i (x : WeilConjectures.Etale.Hfin ℓ X ν i),
    e ν i (WeilConjectures.Etale.pullbackFin ℓ g ν i x) = WeilConjectures.TraceFormula.Model.Cx.Hmap (F_chain ν) i (e ν i x)

attribute [instance] WeilConjectures.TraceFormula.Model.LamModel.flat

variable {ℓ}

omit [Fact ℓ.Prime] in
lemma _root_.WeilConjectures.TraceFormula.Model.redZ_surjective (ν : ℕ) : Function.Surjective (WeilConjectures.Etale.redZ (ℓ := ℓ) ν) :=
  ZMod.ringHom_surjective _

section Assembly

end Assembly

section Hyp

end Hyp

end WeilConjectures.TraceFormula.Model

end


