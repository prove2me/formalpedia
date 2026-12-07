-- Prove2me | Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:15:07.113749+00:00
-- url     : https://prove2.me/theorems/b20753db-9ee5-58dc-8b68-715f9fa8b080
-- title:
--   Exists Lattice Frame Lifting Spanning Vectors Mod
-- statement:
--   Definitions and structural lemmas for Exists Lattice Frame Lifting Spanning Vectors Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLatticeFrameLiftingSpanningVectorsMod.lean

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LiftFrameMod
section Alg
variable {R : Type} [CommRing R] {n : ℕ}
end Alg
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
section Val
variable {A K Γ : Type} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (φ : A →+* K)
end Val
end GlobalTheory.LiftFrameMod
end


