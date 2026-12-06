-- Prove2me | Definitions.hex_38.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_HeckePolCoeffMem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_HeckePolCoeffMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:16:57.499488+00:00
-- url     : https://prove2.me/theorems/381ddcc6-e9ac-51e3-a346-4d765e35cb14
-- title:
--   Hecke Pol Coeff Mem
-- statement:
--   Definitions and structural lemmas for Hecke Pol Coeff Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/HidaOrdinaryHecke/HeckePolCoeffMem.lean

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


