-- Prove2me | Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:35:59.256553+00:00
-- url     : https://prove2.me/theorems/660fbea8-6da7-5500-975d-546abc0e4683
-- title:
--   Adelic Lattice Completion Local Global Statement
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Completion Local Global Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobalStatement.lean

import Mathlib
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct


