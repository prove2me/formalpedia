-- Prove2me | Definitions.hex_94.hex_27.Def_LeanPool_PebblingLean
-- name    : LeanPool_PebblingLean
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T06:14:21.212673+00:00
-- url     : https://prove2.me/theorems/942798f3-8faf-4d5d-92ad-20fb578d7836
-- title:
--   Pebbling Lean
-- statement:
--   Definitions and structural lemmas for Pebbling Lean, from Lior Pachter; LeanPool contributors's pinned Optimal Pebbling Number of the Hypercube development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean.lean

module
public import Definitions.hex_5f.hex_8a.Def_LeanPool_PebblingLean_Basic
public import Definitions.hex_00.hex_6f.Def_LeanPool_PebblingLean_Hypercube
public import Definitions.hex_f3.hex_0b.Def_LeanPool_PebblingLean_Weight
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Definitions.hex_4f.hex_6d.Def_LeanPool_PebblingLean_FiniteProbability
public import Definitions.hex_77.hex_2b.Def_LeanPool_PebblingLean_Concentration
public import Definitions.hex_c7.hex_56.Def_LeanPool_PebblingLean_Delivery
public import Definitions.hex_d8.hex_c8.Def_LeanPool_PebblingLean_GraphIso
public import Definitions.hex_eb.hex_3e.Def_LeanPool_PebblingLean_HypercubePath
public import Definitions.hex_d9.hex_52.Def_LeanPool_PebblingLean_HypercubeProduct
public import Definitions.hex_b8.hex_90.Def_LeanPool_PebblingLean_Product
public import Definitions.hex_96.hex_a1.Def_LeanPool_PebblingLean_UpperBound
public import Definitions.hex_c7.hex_2e.Def_LeanPool_PebblingLean_UpperBoundDelivery
public import Definitions.hex_de.hex_b6.Def_LeanPool_PebblingLean_UpperBoundProbability
public import Definitions.hex_11.hex_dd.Def_LeanPool_PebblingLean_UpperBoundRecurrence
public import Definitions.hex_fe.hex_01.Def_LeanPool_PebblingLean_UpperBoundLoss
public import Definitions.hex_98.hex_48.Def_LeanPool_PebblingLean_UpperBoundParameters
public import Definitions.hex_96.hex_ad.Def_LeanPool_PebblingLean_Paper
public import Definitions.hex_7e.hex_1f.Def_LeanPool_PebblingLean_Examples
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity.Finset
set_option autoImplicit true
@[expose] public section
@[expose] public section


