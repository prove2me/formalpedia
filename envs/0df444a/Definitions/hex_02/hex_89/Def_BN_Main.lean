-- Prove2me | Definitions.hex_02.hex_89.Def_BN_Main
-- name    : BN_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T12:30:54.529263+00:00
-- url     : https://prove2.me/theorems/0289ca18-c4f0-4d0b-830b-37c3b0afc7c0
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Main.lean

import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
set_option autoImplicit true
namespace BN
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
end
end BN


