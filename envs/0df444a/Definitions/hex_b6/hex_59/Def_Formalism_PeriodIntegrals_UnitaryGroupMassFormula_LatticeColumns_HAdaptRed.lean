-- Prove2me | Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:31:23.188631+00:00
-- url     : https://prove2.me/theorems/b659dbeb-d33c-4c51-8506-edbec51ffc6a
-- title:
--   HAdapt Red
-- statement:
--   Definitions and structural lemmas for HAdapt Red, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HAdaptRed.lean

import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
import Definitions.hex_82.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelClauseAdaptedBasis
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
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
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
section In
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
def cV (s : Idx D.R.rS D.R.k) : Idx D.R.rS D.R.k → FpX X p :=
  pr1 θ (ratV (F := X.B.I.F) (FpX X p) (vecAt (frameOf X u) s)) ∘ (idxEquiv X).symm
def aV (s : Idx D.R.rS D.R.k) : Idx D.R.rS D.R.k → FpX X p :=
  (Matrix.reindex (idxEquiv X) (idxEquiv X) (jm1 X.B.I.J θ))ᵀ *ᵥ
    (pr2 θ (ratV (F := X.B.I.F) (FpX X p) (vecAt (frameOf X u) s)) ∘ (idxEquiv X).symm)
def yV (i : Fin D.R.k) : Idx D.R.rS D.R.k → FpX X p :=
  pr1 θ (((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (PI.MassDataKppVolLemmas.piV X.B.I p.1 (finHA X hb (X.xu u))) :
      GL (Fin X.B.I.n) (TpX X p)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ
      PI.FinKW.vecV X.B.I p.1 (X.bw i)) ∘ (idxEquiv X).symm
end In
def AdaptIn (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) : Prop :=
  ∃ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p, IsSplitEquiv X p θ ∧
    ∃ P : GL (Idx D.R.rS D.R.k) (FpX X p), LatBasis X p θ (reindex₂ X p P) ∧
    ∃ (l : Idx D.R.rS D.R.k → FpX X p) (o : Idx D.R.rS D.R.k → Fin D.R.k → FpX X p) (uu : FpX X p),
      (∀ s t, ¬ IsW s → ¬ IsW t → aV X u p θ s ⬝ᵥ cV X u p θ t = if t = dlH s then l s else 0) ∧
      (∀ s i, ¬ IsW s → aV X u p θ s ⬝ᵥ yV X hb u p θ i = ((gOf p : ℕ) : FpX X p) * o s i) ∧
      (∀ s, ¬ IsW s → l s ≠ 0) ∧ (∀ s, ¬ IsW s → (l s)⁻¹ ∈ p.1.adicCompletionIntegers X.B.I.F) ∧
      (∀ s i, o s i ∈ p.1.adicCompletionIntegers X.B.I.F) ∧
      IntO (p.1.adicCompletionIntegers X.B.I.F).toSubring
        (((P⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *
          ofCols (colv (cV X u p θ) (yV X hb u p θ))) ∧
      uu ∈ p.1.adicCompletionIntegers X.B.I.F ∧
      (((P⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *
          ofCols (colv (cV X u p θ) (yV X hb u p θ))).det * uu = 1
def AdaptInAll : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (_hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    X.MeasTie hb → X.LevelSubgroupNormalized → ∀ p : TypX X, AdaptIn X hb u p
end PIW.MassDataColumns


