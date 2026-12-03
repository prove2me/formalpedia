-- Prove2me | solution 1 for GlobalTheory.EdgeLoc.pint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:46:06.541062+00:00
-- url     : https://prove2.me/submissions/f322efa3-0b6d-49e0-8eff-ca6ee20fce15

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerDlogModPrimePowLevelLStatement
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_f9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometricStatement
import Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmulStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.EdgeLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.EdgeLoc
theorem _root_.solution (k : ℕ) : IsInt p ((p : Ω) ^ k) := by
  have := Basic.isInt_intCast (p := p) (Ω := Ω) ((p : ℤ) ^ k)
  push_cast at this
  exact this
end GlobalTheory.EdgeLoc
