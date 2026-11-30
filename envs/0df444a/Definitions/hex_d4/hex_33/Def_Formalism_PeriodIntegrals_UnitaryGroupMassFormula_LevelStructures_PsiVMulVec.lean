-- Prove2me | Definitions.hex_d4.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_PsiVMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_PsiVMulVec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:19:27.480616+00:00
-- url     : https://prove2.me/theorems/d4337911-418c-4207-8a90-25815e83e32a
-- title:
--   Psi VMul Vec
-- statement:
--   Definitions and structural lemmas for Psi VMul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/PsiVMulVec.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_78.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobProdOfK2LocT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
open Matrix
open Classical
section Idem
variable {D : D7} (X : HidaSetting D)
def idemAf (p : HeightOneSpectrum (𝓞 X.B.I.F)) : Af X.B.I.F :=
  RestrictedProduct.mk (fun v => if v = p then (1 : Fv X.B.I.F v) else 0)
    (Filter.Eventually.of_forall (fun v => by
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _))
theorem idemAf_int (p : HeightOneSpectrum (𝓞 X.B.I.F)) : idemAf X p ∈ Formalism.UG.intAd X.B.I.F := by
  intro v
  show (if v = p then (1 : Fv X.B.I.F v) else 0) ∈ v.adicCompletionIntegers X.B.I.F
  split_ifs
  · exact one_mem _
  · exact zero_mem _
def idemT (p : HeightOneSpectrum (𝓞 X.B.I.F)) : Formalism.MainNotions.S.IntAf X.B.I.F X.B.I.E :=
  ⟨(1 : X.B.I.E) ⊗ₜ[X.B.I.F] idemAf X p,
    Subring.subset_closure (Or.inr ⟨⟨idemAf X p, idemAf_int X p⟩, rfl⟩)⟩
end Idem
end MassDataLevelSSteps


