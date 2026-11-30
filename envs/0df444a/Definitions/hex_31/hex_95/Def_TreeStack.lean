-- Prove2me | Definitions.hex_31.hex_95.Def_TreeStack
-- name    : TreeStack
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T23:37:38.04695+00:00
-- url     : https://prove2.me/theorems/31955590-bc44-4004-8ecf-25746cc6751e
-- title:
--   Tree Stack
-- statement:
--   Definitions and structural lemmas for Tree Stack, from jfairfaxball-348 (jfairfaxball-348/TreeStack-Structural-Certificates-for-Stacking-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned TreeStack: Csernák-Soukup stacking number equality stack(T) = estim(T) for nontrivial trees development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/TreeStack-Structural-Certificates-for-Stacking-on-Trees/blob/457b88b785e50a749710108a935a661a9d992348/TreeStack.lean

import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_dc.hex_4c.Def_TreeStack_PebblingMove
import Definitions.hex_de.hex_50.Def_TreeStack_Transfer
import Definitions.hex_85.hex_9a.Def_TreeStack_Estimator
import Definitions.hex_f0.hex_30.Def_TreeStack_Branch
import Definitions.hex_d4.hex_8e.Def_TreeStack_Message
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
import Definitions.hex_ff.hex_39.Def_TreeStack_Obstruction
import Definitions.hex_81.hex_80.Def_TreeStack_Defect
import Definitions.hex_95.hex_62.Def_TreeStack_Support
import Definitions.hex_14.hex_78.Def_TreeStack_ForestOwner
import Definitions.hex_7b.hex_a7.Def_TreeStack_DefectCharge
import Definitions.hex_49.hex_44.Def_TreeStack_Auxiliary
import Definitions.hex_a1.hex_49.Def_TreeStack_AuxiliaryCharge
import Definitions.hex_d6.hex_51.Def_TreeStack_GlobalCharge
import Definitions.hex_22.hex_14.Def_TreeStack_LeafSlack
import Definitions.hex_17.hex_bf.Def_TreeStack_HeightSource
import Definitions.hex_c3.hex_53.Def_TreeStack_Consolidation
import Definitions.hex_0a.hex_2d.Def_TreeStack_UpperBound
import Definitions.hex_56.hex_bb.Def_TreeStack_Stacking
set_option autoImplicit false


