-- Prove2me | Definitions.hex_15.hex_f2.Def_WeilConjectures_PoincareDuality_TraceFKBoundedTopExactHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKBoundedTopExactHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:59:40.633407+00:00
-- url     : https://prove2.me/theorems/15f2b615-a49e-55b6-abbe-c3dab77df9c3
-- title:
--   Compactly supported cohomology vanishes above the top degree
-- statement:
--   For $U$ open in a proper locally projective $P$ over an algebraically closed field, smooth of dimension $d$, $H^q_c(U,F)=0$ for $q>2d$ and $\ell$-power torsion $F$ (`compactH_vanishing_bounded`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Theorems.hex_3b.hex_ac.Thm_WeilConjectures_Etale_RfShriek_vanishing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology vanishes above the top degree -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

theorem compactH_vanishing_bounded {K : Type} [Field K] [IsAlgClosed K]
    {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p]
    (hproj : TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (N r : ℕ)
    (hN : ℓ ^ N • 𝟙 F = 0) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  have hdim (s : Spec (.of K)) :
      topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d :=
    (topologicalKrullDim_subspace_le U _).trans hd
  have hunit : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast (𝟙 (Spec (.of K))) ℓ hℓ
  exact RfShriek.subsingleton_H_of_isZero_higherDirectImage p ((shriek j).obj F) r
    (WeilConjectures.Etale.RfShriek.vanishing j p K hproj d hdim ℓ hunit F ⟨N, hN⟩ r hr)

end WeilConjectures.PoincareDuality.TraceFK


