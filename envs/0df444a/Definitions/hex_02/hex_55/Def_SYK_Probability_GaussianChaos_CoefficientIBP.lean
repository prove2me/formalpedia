-- Prove2me | Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
-- name    : SYK_Probability_GaussianChaos_CoefficientIBP
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:57:57.115132+00:00
-- url     : https://prove2.me/theorems/02551c1f-1ad8-5876-babc-09374a632d62
-- title:
--   Coefficient IBP
-- statement:
--   Definitions and structural lemmas for Coefficient IBP, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/CoefficientIBP.lean

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end SYK.GaussianChaos


