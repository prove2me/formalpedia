-- Prove2me | Definitions.hex_de.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalLevelData
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalLevelData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:59:59.482251+00:00
-- url     : https://prove2.me/theorems/de046190-d6e6-5323-bb38-f0ce8872241f
-- title:
--   Side Rational Level Data
-- statement:
--   Definitions and structural lemmas for Side Rational Level Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalLevelData.lean

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightContragredientExistsUnique
import Definitions.hex_1e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicModularFormsIrreducibleDecompositionStatement
import Definitions.hex_7e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyLocalConditionStatement
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigensystemMultiplicitiesStatement
import Definitions.hex_79.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyCrystallineWeightsStatement
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyHeckeCompatibleStatement
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyDeterminantStatement
import Definitions.hex_ff.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyIrreducibleStatement
import Definitions.hex_03.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPolarizedStatement
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyTraceFrobeniusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Classical in

noncomputable def GlobalTheory.AutPart.jumpOf (a : ℕ) (z : ℂ) : ℤ :=
  if h : ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2 then -h.choose else 0


