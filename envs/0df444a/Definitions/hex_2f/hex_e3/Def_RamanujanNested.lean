-- Prove2me | Definitions.hex_2f.hex_e3.Def_RamanujanNested
-- name    : RamanujanNested
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:01:41.286037+00:00
-- url     : https://prove2.me/theorems/2fe31690-da49-4378-9d30-e323f6501f60
-- title:
--   Ramanujan Nested
-- statement:
--   Definitions and structural lemmas for Ramanujan Nested, from Flaman55 (Flaman55/RamanujanNestedRadicals; see pinned Apache-2.0 LICENSE and source headers)'s pinned Convergence and exact values of Ramanujan-type nested radicals development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested.lean

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Definitions.hex_28.hex_02.Def_RamanujanNested_Reconstruction
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Definitions.hex_1c.hex_70.Def_RamanujanNested_LinearChainNthRoot
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
public import Definitions.hex_58.hex_6a.Def_RamanujanNested_OscillatoryNthRoot
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Definitions.hex_a9.hex_ff.Def_RamanujanNested_ProfileGap
set_option autoImplicit true
@[expose] public section


