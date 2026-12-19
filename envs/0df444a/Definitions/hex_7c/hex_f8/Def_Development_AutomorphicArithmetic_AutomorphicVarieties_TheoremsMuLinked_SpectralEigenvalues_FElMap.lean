-- Prove2me | Definitions.hex_7c.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_FElMap
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_FElMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T13:20:36.43645+00:00
-- url     : https://prove2.me/theorems/7cf86afe-5696-5449-a5fd-25b7339ca82b
-- title:
--   FEl Map
-- statement:
--   Definitions and structural lemmas for FEl Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/FElMap.lean

import Definitions.hex_41.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdinaryHeckeAlgebraIntegral
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsTer
import Definitions.hex_a5.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_LamW
import Definitions.hex_7a.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsFurther
import Definitions.hex_28.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_BetaLam
import Definitions.hex_bf.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_BetaSurj
import Definitions.hex_1e.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_GenAll
import Definitions.hex_50.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_RepSingle
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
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


