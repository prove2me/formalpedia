-- Prove2me | Definitions.hex_f7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiCpl1Stab
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiCpl1Stab
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:42:10.589966+00:00
-- url     : https://prove2.me/theorems/f753824e-79c4-5e27-be21-43a577cf690b
-- title:
--   Xi Cpl1 Stab
-- statement:
--   Definitions and structural lemmas for Xi Cpl1 Stab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/XiCpl1Stab.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical
noncomputable section
namespace GlobalTheory.StabLaw
section
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
end
end GlobalTheory.StabLaw


