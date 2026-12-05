-- Prove2me | Definitions.hex_68.hex_1e.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3
-- name    : WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:15:42.821966+00:00
-- url     : https://prove2.me/theorems/681e95e6-1520-56ef-b505-42d8b4aab849
-- title:
--   The trace $R^2f_!(\mathbb Z/\ell^{\nu+1})\to\mathbb Z/\ell^{\nu+1}$ of a quasi-finite chart over the affine line
-- statement:
--   With the notation of `WeilConjectures_Etale_AffineLineChartLerayIsoHeavy2`, and $\zeta$ as for the affine-line trace, `affineLineChartTrace` is the composite $$R^2f_!\,\mathbb Z/\ell^{\nu+1}\cong R^2\pi_!\,u_!\,\mathbb Z/\ell^{\nu+1}\xrightarrow{R^2\pi_!(\mathrm{Tr}_u)}R^2\pi_!\,\mathbb Z/\ell^{\nu+1}\cong\mathbb Z/\ell^{\nu+1},$$ where $\mathrm{Tr}_u$ is the trace of the finite part of the chart on constant sheaves.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the trace map for the affine line $\mathbb A^1_S$ defined through $\mathbb P^1_S$, and its composition with the trace of a quasi-finite map, pp. 140–141 (PDF pp. 156–157). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Théorème 2.9 (the trace morphism $\mathrm{Tr}_f$ and its compatibility with composition), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_29.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy1
import Definitions.hex_16.hex_b8.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace $R^2f_!(\mathbb Z/\ell^{\nu+1})\to\mathbb Z/\ell^{\nu+1}$ of a quasi-finite chart over the affine line -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace `R²f_!(ℤ/ℓ^(ν+1)) ⟶ ℤ/ℓ^(ν+1)` of the chart, through the affine line. -/
def affineLineChartTrace (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1)) :
    (RfShriek.higher cf.j cf.p 2).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
      constZN (Spec (.of A)) (ℓ ^ (ν + 1)) :=
  (affineLineChartLerayIso ℓ K hℓ A u c cf hf).hom.app ν ≫
    (RfShriek.higher (P1.ιU A) (P1.π A) 2).map ((qfTraceConst c).app ((CurveTr.Lseq ℓ).obj ν)) ≫
      (affineLineTraceLevel ℓ K hℓ A ν hζ hu).hom

end WeilConjectures.Etale


