-- Prove2me | Definitions.hex_f0.hex_ba.Def_WeilConjectures_PoincareDuality_TraceFKOpenTraceAugmentation
-- name    : WeilConjectures_PoincareDuality_TraceFKOpenTraceAugmentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:37.535147+00:00
-- url     : https://prove2.me/theorems/f0ba60a6-8157-5021-ad9a-39b8de685fe7
-- title:
--   Transport of generator sheaves along equal maps
-- statement:
--   `generatorTransport`: generator sheaves of equal étale maps are isomorphic.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
import Definitions.hex_82.hex_39.Def_WeilConjectures_PoincareDuality_TraceFKOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of generator sheaves along equal maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


namespace WeilConjectures.PoincareDuality.TraceFK

/-- Generator sheaves of equal étale maps are isomorphic. -/
private def generatorTransport {V U : Scheme.{0}} {a a' : V ⟶ U} [Etale a] [Etale a']
    (h : a = a') (A : Ab.{1}) :
    (shriek a).obj (const V A) ≅ (shriek a').obj (const V A) := by
  subst a'
  exact Iso.refl _

end WeilConjectures.PoincareDuality.TraceFK


