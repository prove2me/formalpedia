-- Prove2me | Definitions.hex_4e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT4OfRationalRows
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT4OfRationalRows
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:53:33.401453+00:00
-- url     : https://prove2.me/theorems/4e7e8d36-920c-5492-af9f-09e32131a5d1
-- title:
--   Adm T4 Of Rational Rows
-- statement:
--   Definitions and structural lemmas for Adm T4 Of Rational Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmT4OfRationalRows.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_52.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLatticeConditionOfSeriesComparisonUniversal
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT4OfRootsInFieldStatement
import Definitions.hex_36.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalTwistedSeriesDistributionOfCompatibilitStatement
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Definitions.hex_b0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInputs
import Definitions.hex_b5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLawsOfSides
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LawsOfSerSide
import Definitions.hex_2d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfSides
import Definitions.hex_da.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnivSupOfXi
import Definitions.hex_f4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiType
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_b4.hex_24.Thm_GlobalTheory_Dict_ZGeo_roots
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwInputs
example {D : D7} {X : RealSide D} (hX : FieldOk X) :
    ∀ (k : Fin 2) (z : ℂ), z ^ (D.host.g k * (D.host.g k - 1)) = 1 → z ∈ (Formalism.L2.Host.embLL0 D).fieldRange := hX.roots
end GlobalTheory.TwInputs


