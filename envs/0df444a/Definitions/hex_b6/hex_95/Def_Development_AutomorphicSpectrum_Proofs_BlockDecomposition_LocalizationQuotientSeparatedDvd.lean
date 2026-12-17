-- Prove2me | Definitions.hex_b6.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationQuotientSeparatedDvd
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationQuotientSeparatedDvd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:44:41.588222+00:00
-- url     : https://prove2.me/theorems/b695e390-1028-5cb1-af6f-6fcf0d28d178
-- title:
--   Localization Quotient Separated Dvd
-- statement:
--   Definitions and structural lemmas for Localization Quotient Separated Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationQuotientSeparatedDvd.lean

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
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
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SymmetricIndexRegularity
end GlobalTheory.CompanionTheory.SymmetricIndexRegularity


