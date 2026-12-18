-- Prove2me | Definitions.hex_1e.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_GenAll
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_GenAll
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:00:30.6028+00:00
-- url     : https://prove2.me/theorems/1ef314a8-8af7-5466-b2a4-743d20eb716c
-- title:
--   Gen All
-- statement:
--   Definitions and structural lemmas for Gen All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/GenAll.lean

import Definitions.hex_41.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdinaryHeckeAlgebraIntegral
import Definitions.hex_fb.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsMore
import Definitions.hex_72.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsAlt
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_Dlam
import Definitions.hex_e7.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsBis
import Definitions.hex_2f.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.Lev UpperTheory.V.AlgebraTools UpperTheory.V.Th
open scoped TensorProduct


