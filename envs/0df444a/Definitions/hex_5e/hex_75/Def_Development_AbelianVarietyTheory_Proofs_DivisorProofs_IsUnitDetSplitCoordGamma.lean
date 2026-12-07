-- Prove2me | Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:43.767478+00:00
-- url     : https://prove2.me/theorems/5e7533de-011d-5d2b-b1fd-4079fff2581a
-- title:
--   Is Unit Det Split Coord Gamma
-- statement:
--   Definitions and structural lemmas for Is Unit Det Split Coord Gamma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.SplitCoord.GamInv
open GlobalTheory.SplitCoord
def uniqueFirstBlockThree {m : ℕ} : Unique (Fin (GlobalTheory.IndLineGL.blk3 m 0)) := inferInstanceAs (Unique (Fin 1))
def uniqueLastBlockThree {m : ℕ} : Unique (Fin (GlobalTheory.IndLineGL.blk3 m 2)) := inferInstanceAs (Unique (Fin 1))
attribute [local instance] uniqueFirstBlockThree uniqueLastBlockThree
end GlobalTheory.SplitCoord.GamInv


