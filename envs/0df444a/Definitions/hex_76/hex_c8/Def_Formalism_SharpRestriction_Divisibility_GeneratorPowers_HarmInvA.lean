-- Prove2me | Definitions.hex_76.hex_c8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvA
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T13:51:52.306289+00:00
-- url     : https://prove2.me/theorems/76c8e17a-d4ca-49f3-b899-29daa3ed98bc
-- title:
--   Harm Inv A
-- statement:
--   Definitions and structural lemmas for Harm Inv A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/HarmInvA.lean

import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Theorems.hex_36.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_mul
import Theorems.hex_0d.hex_fa.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_one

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
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvA
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdJet Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {R : Type} [CommRing R]
def psJetM {ι : Type} [Fintype ι] [DecidableEq ι] (D : ℕ) : MvPowerSeries ι R →* Jet R ι D where
  toFun := psJet D
  map_one' := psJet_one D
  map_mul' := psJet_mul D
end Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvA


