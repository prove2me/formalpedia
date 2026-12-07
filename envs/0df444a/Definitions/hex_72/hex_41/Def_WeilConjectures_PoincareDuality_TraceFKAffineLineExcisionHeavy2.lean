-- Prove2me | Definitions.hex_72.hex_41.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy2
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:22.077931+00:00
-- url     : https://prove2.me/theorems/7241f0f4-78a5-5938-9a49-237ba3268df4
-- title:
--   Excision of a finite closed subscheme
-- statement:
--   For a closed $i$ finite over the base, $R^{n+2}p_*$ of $j_!j^*F\to F$ is an isomorphism; in particular for the section at infinity of $\mathbb P^1_A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_3e.hex_98.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Excision of a finite closed subscheme -/

open private WeilConjectures.PoincareDuality.TraceFK.boundary_higher_zero from Definitions.hex_3e.hex_98.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy1

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι infι_π isClosedImmersion_infι)
open WeilConjectures.P1Proper.JShriek (sc₁ exact₁ exact₂)

namespace WeilConjectures.PoincareDuality.TraceFK
open private boundary_higher_zero from Definitions.hex_3e.hex_98.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy1

variable (A : Type) [CommRing A]

variable {D P S : Scheme.{0}} (i : D ⟶ P) (p : P ⟶ S) [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency.types false in

theorem isIso_higher_excision_of_finite [IsFinite (i ≫ p)]
    (F : SmallEtaleAbelianSheaf P) (n : ℕ) :
    IsIso ((higherDirectImage p (n + 1 + 1)).map (excisionComplex i F).f) := by
  let E := excisionComplex i F
  let hE := WeilConjectures.Etale.excision_shortExact i F
  let L := sc₁ p hE (n + 1)
  let R := E.map (higherDirectImage p (n + 1 + 1))
  have hm : Mono L.g :=
    (L.exact_iff_mono ((boundary_higher_zero i p F n).eq_of_src _ _)).1 (exact₁ p hE (n + 1))
  have he : Epi R.f :=
    (R.exact_iff_epi ((boundary_higher_zero i p F (n + 1)).eq_of_tgt _ _)).1
      (exact₂ p hE (n + 1 + 1))
  change IsIso R.f
  have : Mono R.f := hm
  exact isIso_of_mono_of_epi _

theorem isIso_affineLine_excision (F : SmallEtaleAbelianSheaf (P1 A)) :
    letI := isClosedImmersion_infι A
    IsIso ((higherDirectImage (P1.π A) 2).map (excisionComplex (infι A) F).f) := by
  let := isClosedImmersion_infι A
  have : IsFinite (infι A ≫ P1.π A) := by rw [infι_π]; infer_instance
  exact isIso_higher_excision_of_finite (infι A) (P1.π A) F 0

end WeilConjectures.PoincareDuality.TraceFK


