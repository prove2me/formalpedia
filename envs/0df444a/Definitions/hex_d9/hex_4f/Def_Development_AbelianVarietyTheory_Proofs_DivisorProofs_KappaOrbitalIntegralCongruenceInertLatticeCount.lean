-- Prove2me | Definitions.hex_d9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOrbitalIntegralCongruenceInertLatticeCount
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOrbitalIntegralCongruenceInertLatticeCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:03.021506+00:00
-- url     : https://prove2.me/theorems/d94f6436-02a9-5f3a-b018-0e360670c5ab
-- title:
--   Kappa Orbital Integral Congruence Inert Lattice Count
-- statement:
--   Definitions and structural lemmas for Kappa Orbital Integral Congruence Inert Lattice Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaOrbitalIntegralCongruenceInertLatticeCount.lean

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_53.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdAdjoinRootAlgebrasGeneratedByPairStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianMultiplicationModelNonsplitStatement
import Definitions.hex_36.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnitaryOfSameHermitianMultiplicationModelStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianModelsConjUnitaryDifferByNormStatement
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZeroStatement
import Definitions.hex_c6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfHermitianMultiplicationModelStatement
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralCongruenceLevelEqCountStatement
import Definitions.hex_77.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKernelSignEqEtaGramDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
namespace GlobalTheory.KapLat
end GlobalTheory.KapLat


