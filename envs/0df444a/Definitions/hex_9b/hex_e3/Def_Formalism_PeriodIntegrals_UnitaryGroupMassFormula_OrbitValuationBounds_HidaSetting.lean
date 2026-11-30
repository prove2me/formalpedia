-- Prove2me | Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:26:19.340092+00:00
-- url     : https://prove2.me/theorems/9be3e42c-7317-4e1c-aafc-c502d7e6af1d
-- title:
--   Hida Setting
-- statement:
--   Definitions and structural lemmas for Hida Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
def wOrb (D : D7) (p i : ℕ) (z : Pl D) (s : ZMod (nP D p)) : ℝ := wPl D (i + 1) (orbMap D p z s)
def eOrb (E : Ent D) (p : ℕ) (u : D.what₂.Word) (i : ℕ) (z : Pl D) (s : ZMod (nP D p)) : ℝ :=
  if IsTopPl D (orbMap D p z s) then
    E.size u i (orbMap D p z s) - E.row u i (orbMap D p z s) 0 -
      (((D.R.k : ℝ) - 1) * wOrb D p i z s - 2 * wOrb D p i z s)
  else E.size u i (orbMap D p z s) - ((D.R.k : ℝ) - 1) * wOrb D p i z s
end PI.OrbBoundFW


