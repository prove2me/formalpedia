-- Prove2me | Definitions.hex_f7.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_CorrBwd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_CorrBwd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:49:54.929576+00:00
-- url     : https://prove2.me/theorems/f79a70bd-bee6-5b12-aeea-fa758419cc69
-- title:
--   Corr Bwd
-- statement:
--   Definitions and structural lemmas for Corr Bwd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/CorrBwd.lean

import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
import Definitions.hex_6f.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_BwdSmooth
import Definitions.hex_00.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_EvFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Dr
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
def piMultilinearForm {ι V N J : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    (F : J → V [⋀^ι]→ₗ[ℝ] N) : V [⋀^ι]→ₗ[ℝ] (J → N) where
  toMultilinearMap := MultilinearMap.pi fun j => (F j).toMultilinearMap
  map_eq_zero_of_eq' v _ _ h hne := funext fun j => (F j).map_eq_zero_of_eq v h hne


