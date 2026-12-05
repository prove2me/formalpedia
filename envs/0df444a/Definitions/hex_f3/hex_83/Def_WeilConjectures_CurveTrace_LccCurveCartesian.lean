-- Prove2me | Definitions.hex_f3.hex_83.Def_WeilConjectures_CurveTrace_LccCurveCartesian
-- name    : WeilConjectures_CurveTrace_LccCurveCartesian
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:08.088199+00:00
-- url     : https://prove2.me/theorems/f383b1e7-9231-5300-a100-69c330980dbd
-- title:
--   A finite map extending a finite cover of an open is cartesian
-- statement:
--   If $p:Y\to U$ is finite, $a:Y\to C$ and $j:U\to X$ open immersions, $f:C\to X$ finite with $C$ integral and $f\circ a=j\circ p$, then $Y=U\times_XC$ (`compactified_isPullback`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_c0.Def_WeilConjectures_CurveTrace_LccCurveExtension
import Definitions.hex_ef.hex_58.Def_WeilConjectures_CurveTrace_LccCurveFiniteMap
import Definitions.hex_76.hex_52.Def_WeilConjectures_CurveTrace_LccCurveOpenModel
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A finite map extending a finite cover of an open is cartesian -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {Y U C X : Scheme.{0}} [Nonempty Y] [IsIntegral C]
  (p : Y ⟶ U) [IsFinite p] (a : Y ⟶ C) [IsOpenImmersion a]
  (j : U ⟶ X) [IsOpenImmersion j] (f : C ⟶ X) [IsFinite f]
  (h : a ≫ f = p ≫ j)

include h in

theorem compactified_isPullback : IsPullback p a j f := by
  let b : Y ⟶ pullback j f := pullback.lift p a h.symm
  have hb₁ : b ≫ pullback.fst j f = p := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd j f = a := pullback.lift_snd _ _ _
  have : Nonempty ↥(pullback j f) := ⟨b (Classical.choice (inferInstance : Nonempty Y))⟩
  have : IsIntegral (pullback j f) := isIntegral_of_isOpenImmersion (pullback.snd j f)
  have : IsOpenImmersion (b ≫ pullback.snd j f) := hb₂ ▸ inferInstance
  have : IsOpenImmersion b := IsOpenImmersion.of_comp b (pullback.snd j f)
  have : IsFinite (b ≫ pullback.fst j f) := hb₁ ▸ inferInstance
  have : IsFinite b := IsFinite.of_comp b (pullback.fst j f)
  have hsurj : Function.Surjective b := Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨b.isClosedMap.isClosed_range, b.isOpenEmbedding.isOpen_range⟩
      (Set.range_nonempty _))
  apply IsOpenImmersion.isPullback p a j f h
  ext x
  change f x ∈ Set.range j ↔ x ∈ Set.range a
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
    obtain ⟨y, rfl⟩ := hsurj w
    exact ⟨y, by simpa only [← Scheme.Hom.comp_apply, hb₂] using hw₂⟩
  · rintro ⟨y, rfl⟩
    exact ⟨p y, congrArg (fun g : Y ⟶ X => g y) h.symm⟩

end WeilConjectures.CurveTrace.CurveExtension


