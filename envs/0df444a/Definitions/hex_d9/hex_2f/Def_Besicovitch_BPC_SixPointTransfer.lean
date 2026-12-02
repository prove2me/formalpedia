-- Prove2me | Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
-- name    : Besicovitch_BPC_SixPointTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:53:21.549958+00:00
-- url     : https://prove2.me/theorems/d92fbfd0-2a93-5e75-bfde-e0bdc615307d
-- title:
--   Six Point Transfer
-- statement:
--   Definitions and structural lemmas for Six Point Transfer, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/SixPointTransfer.lean

module
public import Definitions.hex_85.hex_16.Def_Besicovitch_BPC_Extraction
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Definitions.hex_92.hex_e5.Def_Besicovitch_BPC_Parameters
public import Definitions.hex_cc.hex_1e.Def_Besicovitch_BPC_RootBalls
public import Definitions.hex_35.hex_f4.Def_Besicovitch_SixPoint_FiniteProperty
public import Definitions.hex_61.hex_de.Def_Besicovitch_SixPoint_Normalization
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
end Besicovitch


