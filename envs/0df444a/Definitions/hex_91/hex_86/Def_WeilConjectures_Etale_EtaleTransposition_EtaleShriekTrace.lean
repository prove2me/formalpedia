-- Prove2me | Definitions.hex_91.hex_86.Def_WeilConjectures_Etale_EtaleTransposition_EtaleShriekTrace
-- name    : WeilConjectures_Etale_EtaleTransposition_EtaleShriekTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:50.263229+00:00
-- url     : https://prove2.me/theorems/9186a711-c7f4-50b9-8098-a343d8ccb4f2
-- title:
--   Traces of étale morphisms on compactly supported cohomology and the duality pairing
-- statement:
--   Let $\ell$ be a prime, $a:W\to P$ and $u:U\to W$ étale, and $\mathbb Q_\ell/\mathbb Z_\ell$ the constant sheaf.
--
--   - `etaleShriek_preservesFiniteLimits`, `etaleRestr_additive`: for étale $u$, $u_!$ preserves finite limits and $u^*$ is additive (registered as instances);
--   - `etaleShriekTrace`: $a_!u_!u^*G\to a_!G$, the image under $a_!$ of the counit of $u_!\dashv u^*$;
--   - `compactEtaleTrace`: the induced map $H^q(P,(a\circ u)_!u^*G)\to H^q(P,a_!G)$;
--   - `qRestrIso`: $u^*(\mathbb Q_\ell/\mathbb Z_\ell)_W\cong(\mathbb Q_\ell/\mathbb Z_\ell)_U$;
--   - `etaleTopTrace`: from a trace $\mathrm{Tr}:H^n(P,a_!\mathbb Q_\ell/\mathbb Z_\ell)\to\mathbb Q_\ell/\mathbb Z_\ell$, the composite trace for $(a\circ u)_!$;
--   - `etaleRestrictExt`: the restriction $\operatorname{Ext}^s(G,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Ext}^s(u^*G,\mathbb Q_\ell/\mathbb Z_\ell)$;
--   - `compactPairing`: for $r+s=n$, the pairing $H^r(P,a_!G)\times\operatorname{Ext}^s(G,\mathbb Q_\ell/\mathbb Z_\ell)\to\mathbb Q_\ell/\mathbb Z_\ell$, $(y,x)\mapsto\mathrm{Tr}(y\cdot a_!x)$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.1.8 (a) and (6.2.7.3)–(6.2.7.4), PDF p. 224, 273. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Traces of étale morphisms on compactly supported cohomology and the duality pairing -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.EtaleTransposition

/-- Extension by zero along an étale morphism preserves finite limits. Registered as an instance. -/
instance etaleShriek_preservesFiniteLimits {U W : Scheme.{0}} (u : U ⟶ W) [Etale u] :
    PreservesFiniteLimits (shriek u) :=
  preservesFiniteLimits_of_natIso ((shriekShAdj u).leftAdjointUniq (shriekAdj u))

/-- Restriction along an étale morphism is additive. Registered as an instance. -/
instance etaleRestr_additive {U W : Scheme.{0}} (u : U ⟶ W) [Etale u] : (restr u).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {P W U : Scheme.{0}} (a : W ⟶ P) [Etale a] (u : U ⟶ W) [Etale u]

/-- The map `a_! u_! u^* G ⟶ a_! G` induced by the counit of `u_! ⊣ u^*`. -/
def etaleShriekTrace (G : SmallEtaleAbelianSheaf W) :
    (shriek a).obj ((shriek u).obj ((restr u).obj G)) ⟶ (shriek a).obj G :=
  (shriek a).map ((shriekAdj u).counit.app G)

/-- The map on cohomology `H^q(P, (u ≫ a)_! u^* G) → H^q(P, a_! G)` induced by the trace of `u`. -/
def compactEtaleTrace (G : SmallEtaleAbelianSheaf W) (q : ℕ) :
    SmallEtaleCohomology P ((shriek (u ≫ a)).obj ((restr u).obj G)) q →+
      SmallEtaleCohomology P ((shriek a).obj G) q :=
  (Sheaf.H.map (etaleShriekTrace a u G) q).comp
    (Sheaf.H.map ((shriekCompIso u a).hom.app ((restr u).obj G)) q)

/-- The restriction of the constant sheaf `ℚ_ℓ/ℤ_ℓ` along `u` is the constant sheaf. -/
def qRestrIso : (restr u).obj (qSh ℓ W) ≅ qSh ℓ U :=
  (restrIsoPullback u).app _ ≪≫ constIso u _

/-- The trace for `(u ≫ a)_!` obtained from a trace for `a_!` by composing with the trace of `u`. -/
def etaleTopTrace {n : ℕ} (Tr : SmallEtaleCohomology P ((shriek a).obj (qSh ℓ W)) n →+ QlZl ℓ) :
    SmallEtaleCohomology P ((shriek (u ≫ a)).obj (qSh ℓ U)) n →+ QlZl ℓ :=
  Tr.comp ((compactEtaleTrace a u (qSh ℓ W) n).comp
    (Sheaf.H.map ((shriek (u ≫ a)).map (qRestrIso ℓ u).inv) n))

/-- Restriction of an `Ext` class with values in `ℚ_ℓ/ℤ_ℓ` along `u`. -/
def etaleRestrictExt {G : SmallEtaleAbelianSheaf W} {s : ℕ} (x : Ext G (qSh ℓ W) s) :
    Ext ((restr u).obj G) (qSh ℓ U) s :=
  (x.mapExactFunctor (restr u)).comp (Ext.mk₀ (qRestrIso ℓ u).hom) (add_zero s)

/-- The pairing of compactly supported cohomology with `Ext` into `ℚ_ℓ/ℤ_ℓ`, through the trace. -/
def compactPairing {G : SmallEtaleAbelianSheaf W} {r s n : ℕ} (h : r + s = n)
    (Tr : SmallEtaleCohomology P ((shriek a).obj (qSh ℓ W)) n →+ QlZl ℓ)
    (x : Ext G (qSh ℓ W) s) (y : SmallEtaleCohomology P ((shriek a).obj G) r) : QlZl ℓ :=
  Tr (y.comp (x.mapExactFunctor (shriek a)) h)

end WeilConjectures.Etale.EtaleTransposition


