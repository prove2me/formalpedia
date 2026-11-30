-- Prove2me | Definitions.hex_2f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTensorCoord
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTensorCoord
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:32:45.930052+00:00
-- url     : https://prove2.me/theorems/2f2d16f9-e9cb-4d7f-af0a-cdabd0cd3d1b
-- title:
--   Exists Tensor Coord
-- statement:
--   Definitions and structural lemmas for Exists Tensor Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsTensorCoord.lean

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
namespace GlobalTheory.RootSplitting
section General
variable {F E K : Type} [Field F] [Field E] [Algebra F E] [Field K] [Algebra F K]
end General
end GlobalTheory.RootSplitting


