-- Prove2me | Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:32.559178+00:00
-- url     : https://prove2.me/theorems/9d19c98a-2d62-5d35-9593-7d3f309ef1e9
-- title:
--   Second Coords Congruent Mod
-- statement:
--   Definitions and structural lemmas for Second Coords Congruent Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsCongruentMod.lean

import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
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
abbrev adqRef (t : IdxD D) : Fin X.B.I.n → TpX X p := adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (colV X t)
abbrev adqRefR (s : IdxD D) : Fin X.B.I.n → TpX X p := adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (rowV X s)
def adqCol : IdxD D → IdxD D → FpX X p
  | Sum.inl a => crd1 X p θ Q (adqE X p a)
  | Sum.inr (Sum.inl (Sum.inl i)) =>
      adqProj X u p θ Q (crd1 X p θ Q (adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)))
  | Sum.inr (Sum.inl (Sum.inr _)) => crd1 X p θ Q (adqZ X u p)
  | Sum.inr (Sum.inr c) => crd1 X p θ Q (adqF X p (Fin.rev c))
def adqC : Matrix (IdxD D) (IdxD D) (FpX X p) := fun i t => adqCol X hb u p θ Q t i
def adqR : Matrix (IdxD D) (IdxD D) (FpX X p) :=
  fun s i => sgnV X p s * crd2 X p θ Q (adqRefR X hb u p s) i
end Loc
end MassDataIdxSteps


