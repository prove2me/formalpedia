-- Prove2me | Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastMemUnder
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastMemUnder
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:03:58.75157+00:00
-- url     : https://prove2.me/theorems/eb3f62d0-3fa8-5ddf-983e-ae8bb90d2fa7
-- title:
--   Nat Cast Mem Under
-- statement:
--   Definitions and structural lemmas for Nat Cast Mem Under, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCastMemUnder.lean

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SeriesTie.PlaceChoice
variable {D : D7}
abbrev under (P : Pl D.host.E) : Ideal (𝓞 D.host.K) := P.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))
def choice (D : D7) : Set (Pl D.host.E) :=
  {P | ∃ P', IsConjPl D.host P P' ∧
    (WellOrderingRel (under P) (under P') ∨ (under P = under P' ∧ WellOrderingRel P P'))}
end GlobalTheory.SeriesTie.PlaceChoice
end


