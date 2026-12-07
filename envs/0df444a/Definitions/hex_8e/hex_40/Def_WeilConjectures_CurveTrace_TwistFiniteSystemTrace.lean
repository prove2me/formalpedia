-- Prove2me | Definitions.hex_8e.hex_40.Def_WeilConjectures_CurveTrace_TwistFiniteSystemTrace
-- name    : WeilConjectures_CurveTrace_TwistFiniteSystemTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:08.70364+00:00
-- url     : https://prove2.me/theorems/8e4071a9-4173-5d23-a439-f1a4d97aba03
-- title:
--   The trivializations of a free system of finite-level cohomology groups are linear over $\mathbb Z/\ell^{\nu+1}$
-- statement:
--   Let $\ell$ be a prime, $Y$ a scheme and $i$, $a$ natural numbers. A free system of rank $a$ in degree $i$ (`FreeSystem ℓ Y i a`) is a family of additive isomorphisms $e_\nu\colon H^i(Y_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})\cong(\mathbb Z/\ell^{\nu+1})^a$, $\nu\ge0$, compatible with the reduction maps.
--
--   The file contains one definition.
--
--   - `Twist.systemLevelLinearEquiv`: for a free system $S$ and $\nu\ge0$, the isomorphism $e_\nu$ as a $\mathbb Z/\ell^{\nu+1}$-linear isomorphism.
--
--   The file contains no trace statement.
--
--   **Formalization Note.** Schemes are in universe $0$. Linearity is automatic for additive maps between $\mathbb Z/N$-modules (`AddMonoidHom.toZModLinearMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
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
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_af.hex_e7.Def_WeilConjectures_Etale_FreeSystem
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{0}} {i a : ℕ} (S : WeilConjectures.Etale.FreeSystem ℓ Y i a)

def _root_.WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv (ν : ℕ) : WeilConjectures.Etale.Hfin ℓ Y ν i ≃ₗ[ZMod (ℓ ^ (ν + 1))]
    (Fin a → ZMod (ℓ ^ (ν + 1))) :=
  { S.e ν with map_smul' := ((S.e ν).toAddMonoidHom.toZModLinearMap _).map_smul }

end WeilConjectures.CurveTrace.Twist

end


