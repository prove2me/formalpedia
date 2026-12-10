-- Prove2me | Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
-- name    : Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:34:36.759831+00:00
-- url     : https://prove2.me/theorems/b3c7a483-a287-5258-a668-172cac5b8355
-- title:
--   Diag Unit Mem And Normalizes KOne
-- statement:
--   Definitions and structural lemmas for Diag Unit Mem And Normalizes KOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DiagUnitMemAndNormalizesKOne.lean

import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section TwK1b
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))
def NormalizesKOne (n r c : ℕ) (g : Sp E n ≃ₗ[E] Sp E n) : Prop :=
  g ∈ LocE.JQ P (qOf P) r n 0 ∧ g ∈ stabL E n (LocE.sclLat P (qOf P) n (kOneLastExponents n c)) ∧
    g ∈ stabL E n (LocE.sclLat P (qOf P) n (twistedLevelExponent n c))
end TwK1b
end Formalism.L2.Col


