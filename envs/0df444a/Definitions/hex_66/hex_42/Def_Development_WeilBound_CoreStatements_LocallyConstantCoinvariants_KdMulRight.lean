-- Prove2me | Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
-- name    : Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:13:47.474972+00:00
-- url     : https://prove2.me/theorems/66425bec-2ee7-5871-befd-d6062085fe9c
-- title:
--   Kd Mul Right
-- statement:
--   Definitions and structural lemmas for Kd Mul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Sgl
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
end Sgl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β γ : Type}
def secM (sec : Fv F v × Fv F v → AE F E) (P Q : Matrix α β (Fv F v)) : Matrix α β (AE F E) := Matrix.of fun i j => sec (P i j, Q i j)
namespace IsSec
variable (h : IsSec σ t sec)
include h
variable [Fintype β] [DecidableEq β]
end IsSec
end PositivityTheory.KCo


