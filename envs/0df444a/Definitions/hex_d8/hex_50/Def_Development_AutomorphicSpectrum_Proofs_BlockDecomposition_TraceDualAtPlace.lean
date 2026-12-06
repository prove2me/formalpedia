-- Prove2me | Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:06:28.095929+00:00
-- url     : https://prove2.me/theorems/d8505a85-2873-5460-a38e-8cc74ca44e33
-- title:
--   Trace Dual At Place
-- statement:
--   Definitions and structural lemmas for Trace Dual At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Gunr.TraceDual
open NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
section Abstract
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
end Abstract
section Base
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {K : Type*} [Field K] [Algebra F K] {d : ℕ}
end Base
end GlobalTheory.CompanionTheory.Gunr.TraceDual
end


