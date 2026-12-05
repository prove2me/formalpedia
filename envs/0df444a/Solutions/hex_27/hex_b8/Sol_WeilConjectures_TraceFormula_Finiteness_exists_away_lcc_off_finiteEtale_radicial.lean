-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_off_finiteEtale_radicial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:15.053539+00:00
-- url     : https://prove2.me/submissions/9b5910a4-30d5-41c3-ae83-be6713ad8910

import Mathlib
import Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain
import Definitions.hex_80.hex_95.Def_WeilConjectures_ProjectiveLineHeavy
import Theorems.hex_89.hex_f5.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_radicial_sep
import Theorems.hex_5a.hex_43.Thm_WeilConjectures_TraceFormula_Finiteness_exists_closed_finiteEtale_lcc_off
import Theorems.hex_6c.hex_17.Thm_WeilConjectures_TraceFormula_Finiteness_exists_lcc_basicOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_off_finiteEtale_radicial`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine WeilConjectures.Etale

open CommRingCat (ofHom)

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ULift.algebra'

/-- Generic structure of a constructible sheaf on the projective line -/
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F) :
    ∃ (a : A) (_ : a ≠ 0) (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsNoetherianRing B)
      (_ : Algebra (Localization.Away a) B),
      IsFiniteRadicialExt (Localization.Away a) B (ringExpChar A) ∧
      ∃ (Z : Scheme.{0}) (i : Z ⟶ P1 B) (_ : IsClosedImmersion i),
        IsFinite (i ≫ P1.π B) ∧ Etale (i ≫ P1.π B) ∧
        IsFiniteLocallyConstant ((smallEtalePullback (jCompl i)).obj
          ((smallEtalePullback (P1.bcMap (Localization.Away a) B ≫
            P1.bcMap A (Localization.Away a))).obj F)) := by
  obtain ⟨f₀, hf₀, hlcc⟩ := exists_lcc_basicOpen hF
  obtain ⟨a, ha, B, iB, dB, algB, hfin, hinj, hrad, g, hg, hsep, N, hN⟩ :=
    exists_away_radicial_sep hf₀
  have hm : P1.ιU B ≫ P1.bcMap (Localization.Away a) B ≫ P1.bcMap A (Localization.Away a) =
      Spec.map (ofHom (Polynomial.mapRingHom ((algebraMap (Localization.Away a) B).comp
        (algebraMap A (Localization.Away a))))) ≫ P1.ιU A := by
    rw [← Category.assoc, P1.ιU_bcMap, Category.assoc, P1.ιU_bcMap, ← Category.assoc,
      ← Spec.map_comp]
    congr 2
    ext1
    apply RingHom.ext
    intro p
    simp
  obtain ⟨Z, i, hi, h1, h2, h3⟩ := exists_closed_finiteEtale_lcc_off _ _ hm hlcc hg hsep hN
  have : IsNoetherianRing B := IsNoetherianRing.of_finite (Localization.Away a) B
  exact ⟨a, ha, B, iB, dB, this, algB, ⟨hfin, hinj, hrad⟩, Z, i, hi, h1, h2, h3⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
