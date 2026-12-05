-- Prove2me | Definitions.hex_f5.hex_4b.Def_WeilConjectures_TraceFormula_AdditivityCompactProj
-- name    : WeilConjectures_TraceFormula_AdditivityCompactProj
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:25.448689+00:00
-- url     : https://prove2.me/theorems/f54baf74-3840-5bcc-9a3d-ed0ac279b6a0
-- title:
--   Points and stalks used in the compact-support comparison
-- statement:
--   Elementary lemmas on schemes and étale sheaves:
--   - `specMk_maximalIdeal_apply`: the closed fibre of the strict henselization $\mathcal O^{sh}_s$ maps to its closed point;
--   - `fibreκι_apply`: points of the geometric fibre `fibreκ f s` of $f:Y\to\operatorname{Spec}A$ lie over $s$;
--   - `isZero_of_isEmpty`: every abelian étale sheaf on an empty scheme is zero;
--   - `ext_subsingleton_of_isZero`: $\mathrm{Ext}^q(X,Y)$ is trivial when $Y=0$;
--   - `extZeroPull'_nsmul`: extension by zero preserves $n\cdot\mathrm{id}=0$;
--   - `geomPt_comp_apply`: the geometric point attached to $t\in T$ maps to $i_Z(k(t))$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points and stalks used in the compact-support comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

lemma specMk_maximalIdeal_apply {Ω : Type} [Field Ω] [IsSepClosed Ω] {S : Scheme.{0}}
    (s : Spec (.of Ω) ⟶ S)
    (y : Spec (.of (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) :
    HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s)) y = IsLocalRing.closedPoint (OSh s) := by
  let _ := Ideal.Quotient.field (IsLocalRing.maximalIdeal (OSh s))
  rw [HenselPair.specMk, Spec.map_apply]
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime y.asIdeal]
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_bot, CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem]
  rfl

lemma fibreκι_apply {A : Type} [CommRing A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) (y : fibreκ f s) :
    f (fibreκι f s y) = s default := by
  have h : fibreκι f s ≫ f = pullback.snd _ _ ≫
      HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s)) ≫ ShStalk.tc s := by
    rw [fibreκι, Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc]
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    specMk_maximalIdeal_apply, ← HigherDirectImage.Sp.cPt_default, ← Scheme.Hom.comp_apply, HigherDirectImage.Sp.cPt_tc]

lemma isZero_of_isEmpty {T : Scheme.{0}} [IsEmpty T] (H : SmallEtaleAbelianSheaf T) : IsZero H :=
  isZero_of_isZero_obj H fun V ↦
    have : IsEmpty V.left := ⟨fun v ↦ isEmptyElim (show T from V.hom.base v)⟩
    isZero_obj_of_isEmpty H V

lemma ext_subsingleton_of_isZero {C : Type*} [Category* C] [Abelian C] [HasExt C] (X : C)
    {Y : C} (hY : IsZero Y) (q : ℕ) : Subsingleton (Ext X Y q) := by
  refine ⟨fun a b ↦ ?_⟩
  rw [← Ext.comp_mk₀_id a, ← Ext.comp_mk₀_id b, hY.eq_of_src (𝟙 Y) 0, Ext.mk₀_zero,
    Ext.comp_zero, Ext.comp_zero]

lemma extZeroPull'_nsmul {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)
    {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))} {n : ℕ} (hG : n • 𝟙 G' = 0) :
    n • 𝟙 (extZeroPull' p L G') = 0 := by
  change n • 𝟙 ((shriek (j' p L) ⋙ smallEtalePushforward (iZ' p L)).obj G') = 0
  rw [← (shriek (j' p L) ⋙ smallEtalePushforward (iZ' p L)).map_id, ← Functor.map_nsmul, hG,
    Functor.map_zero]

lemma geomPt_comp_apply {X : Scheme.{0}} (L : LocClosed X) (t : L.T) :
    ((geomPt L.T t ≫ L.k) ≫ L.iZ) default = L.iZ (L.k t) := by
  simp only [Scheme.Hom.comp_apply, geomPt_default]

end WeilConjectures.TraceFormula.Additivity


