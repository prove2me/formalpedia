-- Prove2me | Definitions.hex_86.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalPartDenominatorBoundedByPrimePower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalPartDenominatorBoundedByPrimePower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T06:24:29.167191+00:00
-- url     : https://prove2.me/theorems/8695da06-74be-570a-8911-64659308dc49
-- title:
--   Rational Part Denominator Bounded By Prime Power
-- statement:
--   Definitions and structural lemmas for Rational Part Denominator Bounded By Prime Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalPartDenominatorBoundedByPrimePower.lean

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatAtTrivAtOfSplit
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_12.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedPrimeToDenomGLAndInvOfEqOneOffFinite
import Definitions.hex_1d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixBoundedDenominatorPrimeToOfIntegralStatement
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixExistsPrimePowClearsDenominatorsOverStatement
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteMatrixEqOneOfEqOneAtPlacesOverStatement
import Definitions.hex_dc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedDenomRationalMatrixOfFinitePartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
open GlobalTheory.StdAtPrime
namespace GlobalTheory.MoveDenom
end GlobalTheory.MoveDenom


