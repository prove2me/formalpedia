-- Prove2me | Definitions.hex_92.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOperatorBoundedByPolynomialRootsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOperatorBoundedByPolynomialRootsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:30:36.829969+00:00
-- url     : https://prove2.me/theorems/92296cd9-18af-502f-a4d3-6de565c3a8d5
-- title:
--   Skew Operator Bounded By Polynomial Roots Statement
-- statement:
--   Definitions and structural lemmas for Skew Operator Bounded By Polynomial Roots Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOperatorBoundedByPolynomialRootsStatement.lean

import Mathlib
import Definitions.hex_8d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOperatorBoundedByPolynomialRoots
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


