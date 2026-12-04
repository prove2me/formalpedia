-- Prove2me | Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegEigenLatticePolarizedAbelianScheme
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegEigenLatticePolarizedAbelianScheme
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:48:31.35897+00:00
-- url     : https://prove2.me/theorems/dd99ff89-d188-51c4-8edf-770ec2098964
-- title:
--   Two Mul Deg Eigen Lattice Polarized Abelian Scheme
-- statement:
--   Definitions and structural lemmas for Two Mul Deg Eigen Lattice Polarized Abelian Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TwoMulDegEigenLatticePolarizedAbelianScheme.lean

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegEigLatEqOfIso
import Definitions.hex_96.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfPolAV
import Definitions.hex_33.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeOfIso
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
namespace GlobalTheory.LamF
end GlobalTheory.LamF


