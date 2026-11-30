-- Prove2me | Definitions.hex_9b.hex_0b.Def_SumOfSetsInSeveralDimensions
-- name    : SumOfSetsInSeveralDimensions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T04:11:14.837251+00:00
-- url     : https://prove2.me/theorems/9b0b261d-63ac-55e6-a290-1d0f5353e01e
-- title:
--   Sum Of Sets In Several Dimensions
-- statement:
--   Definitions and structural lemmas for Sum Of Sets In Several Dimensions, from Gabriel Dahia (gdahia/SumOfSetsInSeveralDimensions; see pinned Apache-2.0 LICENSE and source headers)'s pinned Ruzsa's lower bound for sumsets in several dimensions and asymmetric Freiman lemma development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/SumOfSetsInSeveralDimensions/blob/1f8da867debcce675e07cac515ea9598c1245a92/SumOfSetsInSeveralDimensions.lean

module
public import Definitions.hex_a8.hex_5a.Def_SumOfSetsInSeveralDimensions_AffineDim
public import Definitions.hex_40.hex_31.Def_SumOfSetsInSeveralDimensions_AffineDimSumset
public import Definitions.hex_44.hex_b7.Def_SumOfSetsInSeveralDimensions_ClosedForm
public import Definitions.hex_6d.hex_a3.Def_SumOfSetsInSeveralDimensions_Construction
public import Definitions.hex_05.hex_24.Def_SumOfSetsInSeveralDimensions_FreimanDimension
public import Definitions.hex_ac.hex_1c.Def_SumOfSetsInSeveralDimensions_FreimanDimensionSumsetBounds
public import Definitions.hex_67.hex_a1.Def_SumOfSetsInSeveralDimensions_GeometricDeletion
public import Definitions.hex_11.hex_d2.Def_SumOfSetsInSeveralDimensions_LowerBound
public import Definitions.hex_6f.hex_6a.Def_SumOfSetsInSeveralDimensions_LowerBoundFunction
public import Definitions.hex_1a.hex_b2.Def_SumOfSetsInSeveralDimensions_LowerBoundValues
public import Definitions.hex_ad.hex_0a.Def_SumOfSetsInSeveralDimensions_MinCardAdd
public import Definitions.hex_4c.hex_9c.Def_SumOfSetsInSeveralDimensions_Normalize
set_option autoImplicit true
@[expose] public section


