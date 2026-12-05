-- Prove2me | Definitions.hex_9b.hex_c2.Def_WeilConjectures_Etale_ChartTraceZHeavy
-- name    : WeilConjectures_Etale_ChartTraceZHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:36:14.538413+00:00
-- url     : https://prove2.me/theorems/9bc2e672-9285-5d0b-ae0e-a8bf02c26cab
-- title:
--   The chart trace with coefficients $\mathbb Z/\ell^{\nu+1}$ for a compactified chart
-- statement:
--   Let $\ell$, $K$, $A$ be as for the affine-line trace, $u:X\to\mathbb A^1_A$ flat and locally of finite presentation with a finite compactification model $c$, and $X\xrightarrow{j}P\xrightarrow{p}\operatorname{Spec}A$ a compactification of $X\to\operatorname{Spec}A$ ($j$ open immersion, $p$ proper and locally projective over $K$). Given $\zeta$ as for the affine-line trace and an isomorphism $E:\mathbb Z/\ell^{\nu+1}\cong\Lambda_\nu$ with the $\nu$-th term of the coefficient system, `chartTraceZ` is the trace $$R^2p_*j_!\,\mathbb Z/\ell^{\nu+1}\longrightarrow\mathbb Z/\ell^{\nu+1}$$ obtained from `affineLineChartTrace` by conjugation with $E$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the trace map for the affine line $\mathbb A^1_S$ defined through $\mathbb P^1_S$, and its composition with the trace of a quasi-finite map, pp. 140–141 (PDF pp. 156–157). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Théorème 2.9 (the trace morphism $\mathrm{Tr}_f$ and its compatibility with composition), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_1e.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The chart trace with coefficients $\mathbb Z/\ell^{\nu+1}$ for a compactified chart -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TorsionColim (zmodAb)
open WeilConjectures.PoincareDuality.CurveTr (Dsh Lseq)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace `R²p_* j_!(ℤ/ℓ^(ν+1)) ⟶ ℤ/ℓ^(ν+1)` of a compactified chart, with coefficients `ℤ/ℓ^(ν+1)`. -/
def chartTraceZ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X P : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p] (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of A)) [IsProper p]
    (fac : j ≫ p = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (hf : LocallyProjective K p) (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (Lseq ℓ).obj ν) :
    (RfShriek.higher j p 2).obj (const X (zmodAb (ℓ ^ (ν + 1)))) ⟶
      const (Spec (.of A)) (zmodAb (ℓ ^ (ν + 1))) :=
  (RfShriek.higher j p 2).map
      ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map E.hom :
        const X (zmodAb (ℓ ^ (ν + 1))) ⟶ (Dsh ℓ X).obj ν) ≫
    affineLineChartTrace ℓ K hℓ A u c { P := P, j := j, p := p, fac := fac } hf ν hζ hu ≫
    ((constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1}).map E.inv :
      constZN (Spec (.of A)) (ℓ ^ (ν + 1)) ⟶ const (Spec (.of A)) (zmodAb (ℓ ^ (ν + 1))))

end WeilConjectures.Etale


