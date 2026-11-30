-- Prove2me | Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T17:05:18.274114+00:00
-- url     : https://prove2.me/theorems/f9ab83e0-7dc3-5c86-b1f1-609ffd73e95e
-- title:
--   Second Coords Projection Orth
-- statement:
--   Definitions and structural lemmas for Second Coords Projection Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsProjectionOrth.lean

import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_AdqHRRatV
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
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
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
section Loc
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))
abbrev adqE (a : Fin D.R.rS) : Fin X.B.I.n → TpX X p :=
  ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.eX a))
abbrev adqF (a : Fin D.R.rS) : Fin X.B.I.n → TpX X p :=
  ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.fY a))
abbrev adqZ : Fin X.B.I.n → TpX X p :=
  ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.zu u))
def adqTau : FpX X p := crd2 X p θ Q (adqZ X u p) ⬝ᵥ crd1 X p θ Q (adqZ X u p)
def adqProj (y : IdxD D → FpX X p) : IdxD D → FpX X p :=
  y - ∑ a, (crd2 X p θ Q (adqE X p a) ⬝ᵥ y) • crd1 X p θ Q (adqF X p a) -
    ((adqTau X u p θ Q)⁻¹ * (crd2 X p θ Q (adqZ X u p) ⬝ᵥ y)) • crd1 X p θ Q (adqZ X u p)
end Loc
end MassDataIdxSteps


