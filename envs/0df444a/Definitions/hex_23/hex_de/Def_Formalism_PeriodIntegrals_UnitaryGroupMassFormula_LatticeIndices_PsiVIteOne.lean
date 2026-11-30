-- Prove2me | Definitions.hex_23.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:51.220552+00:00
-- url     : https://prove2.me/theorems/23de859a-b92b-564e-9838-9e0f21658c04
-- title:
--   Psi VIte One
-- statement:
--   Definitions and structural lemmas for Psi VIte One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PsiVIteOne.lean

import Definitions.hex_51.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitLatticeBasisExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
def colV : IdxD D → Formalism.L2.SG.HidaSetting.VA X.B.I
  | Sum.inl a => X.e0 a
  | Sum.inr (Sum.inl (Sum.inl i)) => X.bw i
  | Sum.inr (Sum.inl (Sum.inr _)) => X.z0
  | Sum.inr (Sum.inr c) => X.f0 (Fin.rev c)
def rowV : IdxD D → Formalism.L2.SG.HidaSetting.VA X.B.I
  | Sum.inl a => X.f0 a
  | Sum.inr (Sum.inl (Sum.inl i)) => X.bwd i
  | Sum.inr (Sum.inl (Sum.inr _)) => X.z0
  | Sum.inr (Sum.inr c) => X.e0 (Fin.rev c)
def sgnV : IdxD D → FpX X p
  | Sum.inr (Sum.inl (Sum.inr _)) => -1
  | _ => 1
end Loc
end MassDataIdxSteps


