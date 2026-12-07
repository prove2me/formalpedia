-- Prove2me | Definitions.hex_98.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:52:59.379184+00:00
-- url     : https://prove2.me/theorems/9886f066-14b5-5045-9191-90b3a0fbdbdc
-- title:
--   Finsum Log Gauss Abs Le Fractional Ideal Index
-- statement:
--   Definitions and structural lemmas for Finsum Log Gauss Abs Le Fractional Ideal Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLogGaussAbsLeFractionalIdealIndex.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_9f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogISupInt
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsEqISup
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
namespace GlobalTheory.GaussFrac
variable {F : Type} [Field F] [NumberField F]
def scaledIdeal (c : 𝓞 F) (I : Submodule (𝓞 F) F) : Ideal (𝓞 F) :=
  (I.map (LinearMap.lsmul (𝓞 F) F c)).comap (Algebra.linearMap (𝓞 F) F)
end GlobalTheory.GaussFrac


