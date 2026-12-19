-- Prove2me | Definitions.hex_a1.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TwistedDualFrobeniusCompatibility
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TwistedDualFrobeniusCompatibility
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T15:11:56.656517+00:00
-- url     : https://prove2.me/theorems/a13f420b-3ad7-5b11-9e0b-7d1bfff449ff
-- title:
--   Twisted Dual Frobenius Compatibility
-- statement:
--   Definitions and structural lemmas for Twisted Dual Frobenius Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TwistedDualFrobeniusCompatibility.lean

import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeDualRep
import Definitions.hex_51.hex_ae.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CyclotomicBarContinuous
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Af.Gu UpperTheory.V.Published GlobalTheory.MonoConj
open scoped Matrix
noncomputable def dPerp {k : Type} [Field k] {a : ℕ} (W : Submodule k (Fin a → k)) : Submodule k (Fin a → k) :=
  W.dualAnnihilator.comap (dotProductEquiv k (Fin a)).toLinearMap


