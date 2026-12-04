-- Prove2me | Definitions.hex_d6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:34:47.147569+00:00
-- url     : https://prove2.me/theorems/d670c4c0-c5b2-5fe2-a7be-ea4cbaf04659
-- title:
--   Alt ENsmul Left
-- statement:
--   Definitions and structural lemmas for Alt ENsmul Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocalStatement
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNotMemDvdLocallyAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TwPerSelfDual
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
section Mod
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Mod
end GlobalTheory.TwPerSelfDual


