-- Prove2me | Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:20:03.559878+00:00
-- url     : https://prove2.me/theorems/297e5d54-8004-5cb1-ae5a-89f26ccd75d3
-- title:
--   Lattice Sum Polynomial Bound Statement
-- statement:
--   Definitions and structural lemmas for Lattice Sum Polynomial Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSumPolynomialBoundStatement.lean

import Mathlib
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound
import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus


