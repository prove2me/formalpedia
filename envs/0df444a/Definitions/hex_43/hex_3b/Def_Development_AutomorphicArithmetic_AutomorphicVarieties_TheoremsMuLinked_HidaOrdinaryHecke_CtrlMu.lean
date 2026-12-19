-- Prove2me | Definitions.hex_43.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_CtrlMu
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_CtrlMu
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T13:50:51.829689+00:00
-- url     : https://prove2.me/theorems/433b7282-990a-57b6-b646-7eac17b21253
-- title:
--   Ctrl Mu
-- statement:
--   Definitions and structural lemmas for Ctrl Mu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/HidaOrdinaryHecke/CtrlMu.lean

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_93.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_SphRed
import Definitions.hex_38.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_HeckePolCoeffMem
import Definitions.hex_eb.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_ClosedSub
import Definitions.hex_cd.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_AnnFin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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


