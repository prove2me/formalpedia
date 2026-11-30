-- Prove2me | Definitions.hex_dc.hex_23.Def_LowRankUnivariateSOS
-- name    : LowRankUnivariateSOS
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T04:01:57.932884+00:00
-- url     : https://prove2.me/theorems/dc230a3a-bb45-5aa7-bfcf-789aadff10c0
-- title:
--   Low Rank Univariate SOS
-- statement:
--   Definitions and structural lemmas for Low Rank Univariate SOS, from Chenyang Yuan (yuanchenyang/lean_low_rank_univariate_sos; formalizing Legat, Yuan, and Parrilo, SIAM J. Optim. 2023; see pinned Apache-2.0 LICENSE and README.md)'s pinned Low-rank univariate sum of squares has no spurious second-order critical points (rank 2) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuanchenyang/lean_low_rank_univariate_sos/blob/1fccd921a4530a088ab6e230f832041ab3c5c7f3/LowRankUnivariateSOS.lean

import Definitions.hex_72.hex_6c.Def_LowRankUnivariateSOS_Certificate
import Definitions.hex_81.hex_7b.Def_LowRankUnivariateSOS_FactoredCase
import Definitions.hex_cc.hex_eb.Def_LowRankUnivariateSOS_H1Case
import Definitions.hex_0f.hex_35.Def_LowRankUnivariateSOS_PeelingStep
import Definitions.hex_e7.hex_e6.Def_LowRankUnivariateSOS_PolynomialModel
import Definitions.hex_f9.hex_b6.Def_LowRankUnivariateSOS_RankTwoMain
import Definitions.hex_2f.hex_42.Def_LowRankUnivariateSOS_Socp
import Definitions.hex_eb.hex_57.Def_LowRankUnivariateSOS_UnivariateAlgebra
import Definitions.hex_42.hex_7b.Def_LowRankUnivariateSOS_UnivariateAlgebraCore
import Definitions.hex_e8.hex_cb.Def_LowRankUnivariateSOS_UnivariateSOS
set_option autoImplicit true


