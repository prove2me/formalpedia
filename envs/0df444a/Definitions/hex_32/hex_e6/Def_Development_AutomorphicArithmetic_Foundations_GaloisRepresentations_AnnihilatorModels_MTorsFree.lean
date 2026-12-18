-- Prove2me | Definitions.hex_32.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MTorsFree
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MTorsFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:40.954282+00:00
-- url     : https://prove2.me/theorems/32e6752d-18e1-5db0-9c98-1f2560447ad1
-- title:
--   MTors Free
-- statement:
--   Definitions and structural lemmas for MTors Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MTorsFree.lean

import Mathlib
import Definitions.hex_00.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_OrdReadOf
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBiduality
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.IwLevel (InSub IsIsogDeg)
open GlobalTheory.AbDual (evc IsAdditive swap)
attribute [local instance] Ideal.Quotient.field
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.crystallineComparison.Mod


