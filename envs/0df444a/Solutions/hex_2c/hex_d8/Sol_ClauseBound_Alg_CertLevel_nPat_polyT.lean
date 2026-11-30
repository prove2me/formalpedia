-- Prove2me | solution 1 for ClauseBound.Alg.CertLevel.nPat_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T01:26:13.954715+00:00
-- url     : https://prove2.me/submissions/e82bca38-ce49-4569-a368-c4bde2b65313

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Theorems.hex_cf.hex_b3.Thm_ClauseBound_Alg_CertLevel_nRectG_unary
import Theorems.hex_da.hex_03.Thm_ClauseBound_Alg_CertLevel_cnt_unary
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_20.hex_b8.Thm_Groundwork_PolyT_pow_unary
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertLevel
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F
variable {α : Type} [Enc α] {P : PiecesF}
variable (hP : P.Keeps)
include hP
namespace ClauseBound.Alg.CertLevel
theorem _root_.solution {s : α → Step} {l : α → U} (hs : PolyT s) (hl : PolyT l) : PolyT fun x => nPat P (s x) (l x).length :=
  PolyT.pow_unary (cnt_unary hP hs hl).poly (nRectG_unary hs)
end ClauseBound.Alg.CertLevel
