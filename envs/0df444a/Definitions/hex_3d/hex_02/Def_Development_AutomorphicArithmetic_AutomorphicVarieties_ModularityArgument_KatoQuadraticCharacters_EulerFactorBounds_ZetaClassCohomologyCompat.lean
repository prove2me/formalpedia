-- Prove2me | Definitions.hex_3d.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_ZetaClassCohomologyCompat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_ZetaClassCohomologyCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T19:30:36.434392+00:00
-- url     : https://prove2.me/theorems/3d02d3a7-ba30-53b4-b4ca-92c64d977914
-- title:
--   Zeta Class Cohomology Compat
-- statement:
--   Definitions and structural lemmas for Zeta Class Cohomology Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/ZetaClassCohomologyCompat.lean

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KmapComp
import Definitions.hex_d3.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_CohApi
import Definitions.hex_b8.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_TopRel
import Definitions.hex_a4.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_Bridge
import Definitions.hex_13.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_RepSlD
import Definitions.hex_87.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SXiCoh
import Definitions.hex_67.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_XiDist
import Definitions.hex_f8.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_CoeffSlD
import Definitions.hex_2a.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SCycZ
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb
namespace UpperTheory.V.Z.Kato.Nb.NormOneIndex
def rx (l L N M : ℕ) (x : ZMod N) : Row M := ![((N + x.val * (topT l L N * l ^ L) : ℕ) : ZMod M), 0]
def ry (l L N M : ℕ) : Row M := ![((topT l L N * l ^ L : ℕ) : ZMod M), (N : ZMod M)]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
end UpperTheory.V.Z.Kato.Nb.NormOneIndex


