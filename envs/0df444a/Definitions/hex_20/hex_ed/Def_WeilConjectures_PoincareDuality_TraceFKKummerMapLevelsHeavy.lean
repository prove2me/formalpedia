-- Prove2me | Definitions.hex_20.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevelsHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKKummerMapLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:49.496656+00:00
-- url     : https://prove2.me/theorems/20eda7a5-4175-5222-b2b5-a1e594b0b135
-- title:
--   The Kummer map of the projective line across levels
-- statement:
--   The Kummer maps of $\mathbb P^1_A$ at levels $\nu$ and $\nu+1$ are compatible with $\Lambda_\nu\to\Lambda_{\nu+1}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevelsHeavy
import Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer map of the projective line across levels -/

open private WeilConjectures.PoincareDuality.TraceFK.constant_kummer_transition WeilConjectures.PoincareDuality.TraceFK.level from Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine


open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.PoincareDuality.TraceFK
open private constant_kummer_transition level from Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

set_option backward.isDefEq.respectTransparency.types false in

theorem projectiveLineKummerMap_iotaLam (A : Type) [CommRing A] {ζ η : A}
    (hζ : ζ ^ level ℓ ν = 1) (hη : η ^ level ℓ (ν + 1) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < level ℓ ν → IsUnit (ζ ^ k - 1))
    (hv : ∀ k : ℕ, 0 < k → k < level ℓ (ν + 1) → IsUnit (η ^ k - 1))
    (h : η ^ ℓ = ζ) (hm : IsUnit (level ℓ ν : Γ(P1 A, ⊤)))
    (hm' : IsUnit (level ℓ (ν + 1) : Γ(P1 A, ⊤))) :
    projectiveLineKummerMap A (level ℓ ν) hζ hu hm ≫
        (higherDirectImage (P1.π A) 2).map
          ((constantSheaf (smallEtaleSiteTopology (P1 A)) Ab.{1}).map (iotaLam.{0} ℓ ν)) =
      (constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1}).map (iotaLam.{0} ℓ ν) ≫
        projectiveLineKummerMap A (level ℓ (ν + 1)) hη hv hm' := by
  unfold projectiveLineKummerMap
  apply constant_kummer_transition ℓ ν
  refine (higherGlobalSection_coefficient (P1.π A) 2 _ _).trans ?_
  have hc := zClass_iotaLam (P1.π A) ℓ ν hζ hu hη hv h hm hm' (projectiveLinePicClass A)
  refine (congrArg (higherGlobalSection (P1.π A) 2) hc).trans ?_
  exact map_nsmul (higherGlobalSectionHom (P1.π A) 2 _) ℓ _

end WeilConjectures.PoincareDuality.TraceFK


