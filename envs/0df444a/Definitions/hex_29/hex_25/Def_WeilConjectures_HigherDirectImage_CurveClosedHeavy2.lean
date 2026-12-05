-- Prove2me | Definitions.hex_29.hex_25.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveClosedHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:44:10.863286+00:00
-- url     : https://prove2.me/theorems/2925a624-abbe-50de-bbc6-c033e1d1eaa3
-- title:
--   Proper base change as restriction, and the specialization map between closed fibres
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a specialization $\alpha:\bar t\to\bar s$, $\varphi:X_{O,\bar t}\to X_{O,\bar s}$ is the induced map and `closedSp α`: $H^q(X_{0,\bar s},F)\to H^q(X_{0,\bar t},F)$ is the composite of the inverse of the (bijective) restriction $H^q(X_{O,\bar s},F)\to H^q(X_{0,\bar s},F)$, pullback along $\varphi$, and restriction to $X_{0,\bar t}$. The file proves: for $A$ of finite type over a perfect field and $F$ torsion, the restriction $H^q(X_O,p_O^*F)\to H^q(X_0,i_0^*p_O^*F)$ is bijective; it introduces `resI0Equiv` (this isomorphism) and `closedSp`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_23.hex_6a.Thm_WeilConjectures_HigherDirectImage_Closed_bijective_res_i0_of_res
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_a1.hex_eb.Def_WeilConjectures_P1Proper_ElemFibHeavy2
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
import Definitions.hex_e8.hex_76.Def_WeilConjectures_HigherDirectImage_CurveClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Proper base change as restriction, and the specialization map between closed fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Closed

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Res WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Res

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

theorem bijective_res_i0_all (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] (q : ℕ) (F : SmallEtaleAbelianSheaf D.X)
    (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (res (i0 D s) ((smallEtalePullback (pO D s)).obj F) q) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  exact WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res D s q _ (P1Proper.Assembly.bijective_res_P1_of_esurj
    (WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all (s := s) K) q _
    (isTorsionSheaf_GO D s hF))

/-- The restriction isomorphism `H^q(X_O, F) ≃ H^q(X_0, F|)`. -/
def resI0Equiv (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
    (q : ℕ) (F : SmallEtaleAbelianSheaf D.X) (hF : HenselPair.IsTorsionSheaf F) :
    Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
        ((smallEtalePullback (pO D s)).obj F) q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q :=
  AddEquiv.ofBijective (res (i0 D s) _ q) (bijective_res_i0_all D s K q F hF)

end Res

section PhiRes

universe u

variable {S Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
  [IsSepClosed Ω'] {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

end PhiRes

section XO

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

end XO

section ClosedSp

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

/-- The specialization map between cohomology of closed fibres. -/
def closedSp (q : ℕ) (F : SmallEtaleAbelianSheaf D.X) (hF : HenselPair.IsTorsionSheaf F) :
    Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q →+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D t)) (topEtale _))
        ((smallEtalePullback (i0 D t)).obj ((smallEtalePullback (pO D t)).obj F)) q :=
  (res (i0 D t) _ q).comp <| (CohColim.push (kappa D α F).hom).comp <|
    (res (phiXO D α) _ q).comp (resI0Equiv D s K q F hF).symm.toAddMonoidHom

end ClosedSp

end WeilConjectures.HigherDirectImage.Closed


