-- Prove2me | Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesRationalOnGoodCoversOfUntwisted
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesRationalOnGoodCoversOfUntwisted
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:00.879478+00:00
-- url     : https://prove2.me/theorems/ada3e391-9110-5a88-b4c7-b760dae89fbb
-- title:
--   Theta Series Rational On Good Covers Of Untwisted
-- statement:
--   Definitions and structural lemmas for Theta Series Rational On Good Covers Of Untwisted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaSeriesRationalOnGoodCoversOfUntwisted.lean

import Mathlib
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormsDetTwistMulRationalStatement
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaWeilTwist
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
  Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.SerRatRay
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SerStdTwist
end GlobalTheory.SerStdTwist


