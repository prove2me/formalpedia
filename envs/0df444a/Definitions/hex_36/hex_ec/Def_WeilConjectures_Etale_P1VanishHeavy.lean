-- Prove2me | Definitions.hex_36.hex_ec.Def_WeilConjectures_Etale_P1VanishHeavy
-- name    : WeilConjectures_Etale_P1VanishHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:11:01.098048+00:00
-- url     : https://prove2.me/theorems/36ec3c0c-80ce-5561-9ef4-e56b859da7fc
-- title:
--   Vanishing on the closed fibre of $\mathbb P^1$ from Gabber's theorem on the charts
-- statement:
--   Let $J$ be an acyclic abelian sheaf on $\mathbb P^1_A$ killed by some $n>0$. If restriction to the reduction is surjective in all degrees for torsion sheaves over the henselizations of the pairs $(A[T],IA[T])$ and $(A[T,T^{-1}],IA[T,T^{-1}])$, then $H^{q+1}$ of $i^{*}J$ vanishes on each chart and on their intersection (`subsingleton_U₀`, `subsingleton_V₀`, `subsingleton_W₀`), and by Mayer–Vietoris $H^{q+2}(\mathbb P^1_{A/I},i^{*}J)=0$ (`vanish_closedFiber_ext`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H): the projective line over a henselian local ring, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_8d.hex_43.Thm_WeilConjectures_Etale_P1Vanish_vanish_chart
import Definitions.hex_80.hex_95.Def_WeilConjectures_ProjectiveLineHeavy
import Definitions.hex_5d.hex_f7.Def_WeilConjectures_Etale_P1Vanish

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing on the closed fibre of $\mathbb P^1$ from Gabber's theorem on the charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open ProjLine Henselization

variable (A : Type u) [CommRing A] (I : Ideal A)

variable {A I} {J : SmallEtaleAbelianSheaf (P1 A)} {n : ℕ} (hn : 0 < n) (hJn : n • 𝟙 J = 0)
  (hJ : Acyclic J)

include hn hJn hJ

theorem subsingleton_U₀ (hG : GabberHyp (I.map (C : A →+* Polynomial A))) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (U₀ A I))
      ((smallEtalePullback (closedImm A I)).obj J) (q + 1)) := by
  refine subsingleton_ext_of_restr _ _ _ ?_
  refine vanish_of_vanish_comp (P1.ιU (A ⧸ I)) (closedImm A I) ?_ q
  exact WeilConjectures.Etale.P1Vanish.vanish_chart hn hJn hJ _ hG (P1.ιU A) (chartQuotIso A I) _
    (by rw [← Category.assoc, chartQuotIso_comp, P1.ιU_bcMap])

theorem subsingleton_V₀ (hG : GabberHyp (I.map (C : A →+* Polynomial A))) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (V₀ A I))
      ((smallEtalePullback (closedImm A I)).obj J) (q + 1)) := by
  refine subsingleton_ext_of_restr _ _ _ ?_
  refine vanish_of_vanish_comp (P1.ιV (A ⧸ I)) (closedImm A I) ?_ q
  exact WeilConjectures.Etale.P1Vanish.vanish_chart hn hJn hJ _ hG (P1.ιV A) (chartQuotIso A I) _
    (by rw [← Category.assoc, chartQuotIso_comp, P1.ιV_bcMap])

theorem subsingleton_W₀ (hG : GabberHyp (I.map (laurentBase A))) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (W₀ A I))
      ((smallEtalePullback (closedImm A I)).obj J) (q + 1)) := by
  refine subsingleton_ext_of_restr _ _ _ ?_
  refine vanish_of_vanish_comp (W₀ A I).hom (closedImm A I) ?_ q
  refine WeilConjectures.Etale.P1Vanish.vanish_chart hn hJn hJ _ hG
    (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial A) (LaurentRing A))) ≫ P1.ιU A)
    ((isoW₀ A I).hom ≫ laurentQuotIso A I) _ ?_
  rw [← isoW₀_hom_comp, Category.assoc, Category.assoc, ← Category.assoc (laurentQuotIso A I),
    laurentQuotIso_comp, ← Spec.map_comp_assoc, laurent_square, Spec.map_comp_assoc,
    ← P1.ιU_bcMap]
  rfl

theorem vanish_closedFiber_ext (hGU : GabberHyp (I.map (C : A →+* Polynomial A)))
    (hGW : GabberHyp (I.map (laurentBase A))) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (topEtale (P1 (A ⧸ I))))
      ((smallEtalePullback (closedImm A I)).obj J) (q + 2)) :=
  mv_subsingleton (smallEtaleSiteTopology (P1 (A ⧸ I))) _
    (etaleInter_isPullback (U₀ A I) (V₀ A I))
    (ofTwoArrows_toTermObj_mem (U₀ A I) (V₀ A I) (range_U₀_union_V₀ A I)) (q + 1)
    (subsingleton_U₀ hn hJn hJ hGU (q + 1)) (subsingleton_V₀ hn hJn hJ hGU (q + 1))
    (subsingleton_W₀ hn hJn hJ hGW q)

omit hn hJn hJ

end WeilConjectures.Etale.P1Vanish


