-- Prove2me | Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTorusElementExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTorusElementExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:42.162282+00:00
-- url     : https://prove2.me/theorems/aaea61f1-2ec1-5bbc-87fc-d63f043c3602
-- title:
--   Unitary Torus Element Exists
-- statement:
--   Definitions and structural lemmas for Unitary Torus Element Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTorusElementExists.lean

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreRest
import Definitions.hex_d8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagKey
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
namespace GlobalTheory.FrameTorus
open Matrix
section Gen
variable {A : Type} [CommRing A] {n q : ℕ}
end Gen
section Gen2
variable {A : Type} [CommRing A] {n q : ℕ}
end Gen2
section Conc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def colMat {n p : ℕ} (u : Fin p → Fin n → E) : Matrix (Fin n) (Fin p) E := Matrix.of fun k i => u i k
end Conc
end GlobalTheory.FrameTorus


