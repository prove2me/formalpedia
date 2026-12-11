-- Prove2me | Definitions.hex_e6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntUnitRoot
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntUnitRoot
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T05:20:58.498168+00:00
-- url     : https://prove2.me/theorems/e66eca9b-ffaf-532f-a20e-43b7b8c4916b
-- title:
--   Exists Int Unit Root
-- statement:
--   Definitions and structural lemmas for Exists Int Unit Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntUnitRoot.lean

import Mathlib
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabel
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDetRoot
import Theorems.hex_22.hex_62.Thm_Formalism_FG_FormalGroupCoefficients_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IntegralHilbertNinety
abbrev swapEquiv (D : D7) : Af D.host.F ⊗[D.host.F] D.host.E ≃+* Formalism.IndefR.Lev.EAf D :=
  (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).toRingEquiv
end GlobalTheory.IntegralHilbertNinety


