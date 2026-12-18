-- Prove2me | Definitions.hex_97.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjQExpansionFamilyDiagOneUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjQExpansionFamilyDiagOneUnitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:59:38.996071+00:00
-- url     : https://prove2.me/theorems/97a9fd94-8d9e-51ce-8892-805eeb3b8699
-- title:
--   Galois Conj QExpansion Family Diag One Unit Statement
-- statement:
--   Definitions and structural lemmas for Galois Conj QExpansion Family Diag One Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisConjQExpansionFamilyDiagOneUnitStatement.lean

import Mathlib
import Definitions.hex_68.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjQExpansionFamilyDiagOneUnit
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory.WpFam


