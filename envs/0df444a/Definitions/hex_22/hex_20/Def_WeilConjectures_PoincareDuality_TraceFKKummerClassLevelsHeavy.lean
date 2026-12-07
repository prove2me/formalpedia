-- Prove2me | Definitions.hex_22.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevelsHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKKummerClassLevelsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:48.194442+00:00
-- url     : https://prove2.me/theorems/2220f2f0-9fc9-5f9e-8cda-565153d62bd8
-- title:
--   Compatibility of Kummer classes across levels
-- statement:
--   For compatible primitive roots of unity, the Kummer classes at levels $\nu$ and $\nu+1$ are compatible with the inclusion $\Lambda_\nu\to\Lambda_{\nu+1}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_57.hex_11.Thm_WeilConjectures_PoincareDuality_TraceFK_phiR_iotaLam
import Definitions.hex_00.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatibility of Kummer classes across levels -/

open private WeilConjectures.PoincareDuality.TraceFK.comp_mk₀_nsmul_id WeilConjectures.PoincareDuality.TraceFK.extClass_transition WeilConjectures.PoincareDuality.TraceFK.level from Definitions.hex_00.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevels

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.PoincareDuality.TraceFK
open private comp_mk₀_nsmul_id extClass_transition level from Definitions.hex_00.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevels

variable {X : Scheme.{0}} {R : Type} [CommRing R] (s : X ⟶ Spec (.of R))
  (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

set_option backward.isDefEq.respectTransparency.types false in

theorem zClass_iotaLam {ζ η : R} (hζ : ζ ^ level ℓ ν = 1)
    (hu : ∀ k : ℕ, 0 < k → k < level ℓ ν → IsUnit (ζ ^ k - 1))
    (hη : η ^ level ℓ (ν + 1) = 1)
    (hv : ∀ k : ℕ, 0 < k → k < level ℓ (ν + 1) → IsUnit (η ^ k - 1))
    (h : η ^ ℓ = ζ) (hn : IsUnit (level ℓ ν : Γ(X, ⊤)))
    (hn' : IsUnit (level ℓ (ν + 1) : Γ(X, ⊤)))
    (δ : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (Gm X) 1) :
    (zClass s (level ℓ ν) hζ hu hn δ).comp
      (Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν)))
      (add_zero 2) = ℓ • zClass s (level ℓ (ν + 1)) hη hv hn' δ := by
  exact extClass_transition
    (Kummer.shortExact (X := X) (level ℓ ν) hn)
    (Kummer.shortExact (X := X) (level ℓ (ν + 1)) hn')
    (kummerInclusion ℓ ν) (constIsoMuR s (level ℓ ν) hζ hu)
    (constIsoMuR s (level ℓ (ν + 1)) hη hv)
    ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν))
    (WeilConjectures.PoincareDuality.TraceFK.phiR_iotaLam ℓ ν s hζ hη h) δ δ ℓ (comp_mk₀_nsmul_id δ ℓ)

end WeilConjectures.PoincareDuality.TraceFK


