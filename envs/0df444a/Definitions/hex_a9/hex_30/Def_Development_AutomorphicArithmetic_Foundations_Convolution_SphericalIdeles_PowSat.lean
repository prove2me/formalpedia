-- Prove2me | Definitions.hex_a9.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_PowSat
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_PowSat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:36:41.785211+00:00
-- url     : https://prove2.me/theorems/a930a287-7edf-57d7-9c05-ac33c2513c0e
-- title:
--   Pow Sat
-- statement:
--   Definitions and structural lemmas for Pow Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/PowSat.lean

import Mathlib
import Definitions.hex_7e.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConj
import Definitions.hex_09.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_PowTwist
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C GlobalTheory.CuspRep Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V.Published UpperTheory.CBC
namespace UpperTheory.ConvolutionTheory.Sph.PW
variable {K : Type} [Field K] [NumberField K]
end UpperTheory.ConvolutionTheory.Sph.PW


