-- Prove2me | Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
-- name    : Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:00:46.007924+00:00
-- url     : https://prove2.me/theorems/00822e46-23d6-5051-a918-673ae509ff80
-- title:
--   RLLines
-- statement:
--   Definitions and structural lemmas for RLLines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
namespace PositivityTheory.RL
section Banach
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
end Banach
section Mat
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end Mat
section Frame
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
end Frame
section Adele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def ofInf (c : ∀ w : InfinitePlace F, w.Completion) : AF F := ((c : Ainf F), (0 : Af F))
variable {β : Type} [Fintype β] [DecidableEq β]
end Adele
end PositivityTheory.RL
end


