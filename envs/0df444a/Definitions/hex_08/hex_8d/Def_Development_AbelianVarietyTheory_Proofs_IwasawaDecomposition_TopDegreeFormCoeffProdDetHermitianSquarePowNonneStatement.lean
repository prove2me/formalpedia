-- Prove2me | Definitions.hex_08.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:57:07.770014+00:00
-- url     : https://prove2.me/theorems/088d0621-0158-5b71-9276-f675bbb0aa1e
-- title:
--   Top Degree Form Coeff Prod Det Hermitian Square Pow Nonne Statement
-- statement:
--   Definitions and structural lemmas for Top Degree Form Coeff Prod Det Hermitian Square Pow Nonne Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdDetHermitianSquarePowNonneStatement.lean

import Mathlib
import Definitions.hex_d9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonne
import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology


