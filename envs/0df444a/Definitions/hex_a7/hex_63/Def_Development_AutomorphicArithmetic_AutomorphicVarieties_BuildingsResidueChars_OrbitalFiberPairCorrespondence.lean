-- Prove2me | Definitions.hex_a7.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberPairCorrespondence
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberPairCorrespondence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:23:17.947745+00:00
-- url     : https://prove2.me/theorems/a7634a5c-009a-568e-8a53-16746a1ce4a1
-- title:
--   Orbital Fiber Pair Correspondence
-- statement:
--   Definitions and structural lemmas for Orbital Fiber Pair Correspondence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbitalFiberPairCorrespondence.lean

import Definitions.hex_f9.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FibAbs
import Definitions.hex_f6.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberDecomposition
import Definitions.hex_9b.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberPushforward
import Definitions.hex_16.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitalFiberOfBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction UpperTheory.V.Z.Sym
structure PairSp (H G : Type) [Group G] (U : Subgroup G) : Type where
  fst : H
  snd : G ⧸ U
@[instance_reducible] def pairAct {H G : Type} [Group H] [Group G] (j : H →* G) (U : Subgroup G) :
    MulAction H (PairSp H G U) where
  smul h p := ⟨h * p.1 * h⁻¹, j h • p.2⟩
  one_smul p := by
    show (⟨(1 : H) * p.1 * (1 : H)⁻¹, j 1 • p.2⟩ : PairSp H G U) = p
    simp
  mul_smul a b p := by
    show (⟨a * b * p.1 * (a * b)⁻¹, j (a * b) • p.2⟩ : PairSp H G U) =
      ⟨a * (b * p.1 * b⁻¹) * a⁻¹, j a • j b • p.2⟩
    simp [mul_assoc, mul_smul]


