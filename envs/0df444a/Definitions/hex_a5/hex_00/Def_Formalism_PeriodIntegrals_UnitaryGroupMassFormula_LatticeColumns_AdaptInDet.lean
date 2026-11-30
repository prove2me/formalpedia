-- Prove2me | Definitions.hex_a5.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptInDet
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptInDet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:01.543173+00:00
-- url     : https://prove2.me/theorems/a5003871-4b39-5893-821c-48d7292868af
-- title:
--   Adapt In Det
-- statement:
--   Definitions and structural lemmas for Adapt In Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/AdaptInDet.lean

import Definitions.hex_a5.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl
  MassDataIdxFrA MassDataIdxAdA MassDataIdxSteps Formalism.FourierDecayAlt.S3
open scoped Matrix TensorProduct
variable {D : D7}
section B
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (P : GL (IdxD D) (FpX X p))
def vT : IdxD D → Fin X.B.I.n → TpX X p
  | Sum.inr (Sum.inl (Sum.inl i)) => adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)
  | Sum.inl a => ratV (F := X.B.I.F) (FpX X p) (vecAt (k := D.R.k) (frameOf X u) (Sum.inl a))
  | Sum.inr (Sum.inl (Sum.inr v)) => ratV (F := X.B.I.F) (FpX X p) (vecAt (k := D.R.k) (frameOf X u) (Sum.inr (Sum.inl (Sum.inr v))))
  | Sum.inr (Sum.inr c) => ratV (F := X.B.I.F) (FpX X p) (vecAt (k := D.R.k) (frameOf X u) (Sum.inr (Sum.inr c)))
def mT : Matrix (IdxD D) (IdxD D) (FpX X p) := fun j t => crd1 X p θ P (vT X hb u p t) j
end B
end PIW.MassDataColumns


