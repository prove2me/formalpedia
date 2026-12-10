-- Prove2me | Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
-- name    : Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:49:36.185189+00:00
-- url     : https://prove2.me/theorems/7a062122-7f86-53c9-a589-41ba3bed71d9
-- title:
--   Unfolding Nonvanishing Double Coset Holds
-- statement:
--   Definitions and structural lemmas for Unfolding Nonvanishing Double Coset Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingNonvanishingDoubleCosetHolds.lean

import Definitions.hex_d2.hex_5c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwistedEisensteinNonvanishing
import Definitions.hex_ec.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwFinal
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Theorems.hex_5b.hex_de.Thm_Formalism_HermitianLattices_WeilRepresentation_CocycleEighthPower_t_odd
import Theorems.hex_82.hex_6d.Thm_Formalism_L2_Col_Dat_Ok_f_le_k
import Theorems.hex_cb.hex_e4.Thm_TwistedEisensteinNonvanishing
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
def toTwistedEisensteinRanks (R : Ranks) : PI.TwistedEisensteinNonvanishing.Ranks :=
  { ord := R.ord, k := R.k, m := R.m, t := R.t, k_even := R.k_even, m_even := R.m_even, t_odd := R.t_odd, two_le_m := R.two_le_m,
    m_add_three_le_k := R.m_add_three_le_k, rank_add_five_le := R.rank_add_five_le, three_m_lt_t := R.three_m_lt_t,
    m_le_f := R.m_le_f, f_le_k := R.f_le_k, m_sq_le_N := R.m_sq_le_N }
section Br
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
end Br
end Formalism.L2.Col


