-- Prove2me | Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalCharSpreadCommutesWithRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalCharSpreadCommutesWithRestriction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:50:30.691015+00:00
-- url     : https://prove2.me/theorems/753c69c9-109f-54e9-8879-6b1ffb4bff9a
-- title:
--   Universal Char Spread Commutes With Restriction
-- statement:
--   Definitions and structural lemmas for Universal Char Spread Commutes With Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniversalCharSpreadCommutesWithRestriction.lean

import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SurjConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.SpreadRestrict
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X}
end GlobalTheory.SpreadRestrict
end


