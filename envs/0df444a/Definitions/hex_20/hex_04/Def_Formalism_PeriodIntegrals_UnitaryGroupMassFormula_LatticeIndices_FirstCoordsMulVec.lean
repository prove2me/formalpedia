-- Prove2me | Definitions.hex_20.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstCoordsMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstCoordsMulVec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:41.140313+00:00
-- url     : https://prove2.me/theorems/2004ebbc-bf66-572b-9d96-7a71baa41af4
-- title:
--   First Coords Mul Vec
-- statement:
--   Definitions and structural lemmas for First Coords Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstCoordsMulVec.lean

import Definitions.hex_d3.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfTransitive
import Definitions.hex_32.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CongSpanSingleIff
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
open scoped TensorProduct
abbrev IdxD (D : D7) : Type := Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
abbrev OvA : ValuationSubring (FpX X p) := p.1.adicCompletionIntegers X.B.I.F
abbrev gA : OvA X p := ((gOf p : ℕ) : OvA X p)
def crd1 (v : Fin X.B.I.n → TpX X p) : IdxD D → FpX X p :=
  ((Q⁻¹ : GL (IdxD D) (FpX X p)) : Matrix (IdxD D) (IdxD D) (FpX X p)) *ᵥ (pr1 θ v ∘ (idxEquiv X).symm)
def crd2 (v : Fin X.B.I.n → TpX X p) : IdxD D → FpX X p :=
  (Q : Matrix (IdxD D) (IdxD D) (FpX X p))ᵀ *ᵥ
    ((Matrix.reindex (idxEquiv X) (idxEquiv X) (jm1 X.B.I.J θ))ᵀ *ᵥ (pr2 θ v ∘ (idxEquiv X).symm))
def SplitA : Prop :=
  ∀ (S : Set (Fin X.B.I.n → TpX X p)) (y : Fin X.B.I.n → TpX X p),
    InModP X p (gOf p) S y ↔
      MassDataIdxFrA.CongSpan (OvA X p) (gA X p) (crd1 X p θ Q '' S) (crd1 X p θ Q y) ∧
      MassDataIdxFrA.CongSpan (OvA X p) (gA X p) (crd2 X p θ Q '' S) (crd2 X p θ Q y)
def CongG (v w : IdxD D → FpX X p) : Prop :=
  ∃ z, MassDataIdxFrA.IntVec (OvA X p) z ∧ v = w + ((gA X p : OvA X p) : FpX X p) • z
def AdaptA : Prop :=
  (∀ a : Fin D.R.rS, CongG X p (crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 (X.e0 a))) (Pi.single (Sum.inl a) 1)) ∧
  CongG X p (crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 X.z0)) (Pi.single zI 1) ∧
  (∀ i : Fin D.R.k, CongG X p (crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 (X.bw i))) (Pi.single (wI i) 1)) ∧
  (∀ a : Fin D.R.rS, CongG X p (crd2 X p θ Q (PI.FinKW.vecV X.B.I p.1 (X.e0 a)))
    (Pi.single (Sum.inr (Sum.inr (Fin.rev a))) 1)) ∧
  CongG X p (crd2 X p θ Q (PI.FinKW.vecV X.B.I p.1 X.z0)) (-Pi.single zI 1) ∧
  ∀ i : Fin D.R.k, pr2 θ (PI.FinKW.vecV X.B.I p.1 (X.bw i)) = 0
end Loc
end MassDataIdxSteps


