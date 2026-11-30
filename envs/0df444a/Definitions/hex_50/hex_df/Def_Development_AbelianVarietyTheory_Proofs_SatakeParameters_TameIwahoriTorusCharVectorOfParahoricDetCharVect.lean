-- Prove2me | Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriTorusCharVectorOfParahoricDetCharVect
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriTorusCharVectorOfParahoricDetCharVect
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:31:54.252275+00:00
-- url     : https://prove2.me/theorems/50dfe8a5-3f7f-553b-aad7-0c275439f0c7
-- title:
--   Tame Iwahori Torus Char Vector Of Parahoric Det Char Vect
-- statement:
--   Definitions and structural lemmas for Tame Iwahori Torus Char Vector Of Parahoric Det Char Vect, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriTorusCharVectorOfParahoricDetCharVect.lean

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
noncomputable section
namespace GlobalTheory.TameParahoric
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.TameParahoric


