-- Prove2me | Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:06:25.753221+00:00
-- url     : https://prove2.me/theorems/7e132148-26ac-5cc3-afd7-984623fb0001
-- title:
--   Cm Host Unit Add Conj Eq One
-- statement:
--   Definitions and structural lemmas for Cm Host Unit Add Conj Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean

import Definitions.hex_0e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueIntegralGood
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate WithZero
section Host
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
end Host
section RQ
end RQ
section Letters
open MvPolynomial
variable {T : Type} {r : T → ℕ} {n : ℕ}
def lEq : Letter T r n ≃ (Σ σ : T, Fin (r σ)) × Fin n where
  toFun x := (⟨x.1, x.2.1⟩, x.2.2)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Letters
end ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA


