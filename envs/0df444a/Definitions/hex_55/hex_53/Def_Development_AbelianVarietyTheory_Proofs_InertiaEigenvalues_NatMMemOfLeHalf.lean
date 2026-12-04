-- Prove2me | Definitions.hex_55.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatMMemOfLeHalf
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatMMemOfLeHalf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:14:41.793949+00:00
-- url     : https://prove2.me/theorems/5553d565-c8d9-5fe6-8aef-92af989eca66
-- title:
--   Nat MMem Of Le Half
-- statement:
--   Definitions and structural lemmas for Nat MMem Of Le Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatMMemOfLeHalf.lean

import Mathlib
import Definitions.hex_f4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspCoefficient
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CoverHalf Formalism.IndefR.FWT Formalism.L2.DIV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnivCover
variable {D : D7}
def delDet (V : HSp D) {C : Type} [AddCommGroup C] (u : GlobalTheory.ExportSeries.UnivTwist D C) (Q : Finset (Pl D.host.E))
    (g : GA D V) : ↥Q → C :=
  Multiplicative.toAdd (GlobalTheory.ExportSeries.detChar V (u.delQ Q) g)
example (V : HSp D) {C : Type} [AddCommGroup C] (Q : Finset (Pl D.host.E)) (g : GA D V) :
    delDet V (⟨fun _ => 1, fun _ => 1⟩ : GlobalTheory.ExportSeries.UnivTwist D C) Q g = 0 := by
  funext q
  rfl
end GlobalTheory.UnivCover


