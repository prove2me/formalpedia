-- Prove2me | Definitions.hex_47.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableOrbitalIntegralPreservedLatticeIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableOrbitalIntegralPreservedLatticeIsometry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:56:35.551318+00:00
-- url     : https://prove2.me/theorems/4731377b-70f9-5235-8ff2-f964bd350b4d
-- title:
--   Stable Orbital Integral Preserved Lattice Isometry
-- statement:
--   Definitions and structural lemmas for Stable Orbital Integral Preserved Lattice Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableOrbitalIntegralPreservedLatticeIsometry.lean

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEllipticElementsOfLocalLatticeIsometStatement
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEquivCentralizerWithMeasureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IsomPhi
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (gam centMeas orbCls torEmb)
end GlobalTheory.IsomPhi


