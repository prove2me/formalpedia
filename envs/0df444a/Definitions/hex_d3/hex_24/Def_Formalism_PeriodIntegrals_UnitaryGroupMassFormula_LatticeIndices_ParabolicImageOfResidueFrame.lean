-- Prove2me | Definitions.hex_d3.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfResidueFrame
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfResidueFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:19.638258+00:00
-- url     : https://prove2.me/theorems/d3245d9e-65f8-4c92-a5f6-f49d036f1963
-- title:
--   Parabolic Image Of Residue Frame
-- statement:
--   Definitions and structural lemmas for Parabolic Image Of Residue Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParabolicImageOfResidueFrame.lean

import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed
import Definitions.hex_14.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicReductionImage
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxStImB MassDataIdxRed
section Loc
variable {D : D7} (X : HidaSetting D)
abbrev SuX (u : D.what₂.Word) (p : TypX X) : Subgroup (HAp X p) :=
  Ssub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)
def StSImgB (u : D.what₂.Word) (p : TypX X) : Prop :=
  ∃ K : Subgroup (HAp X p), (K : Set (HAp X p)) = KvX X p ∧
    ∃ ψ : K →* GL (Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k) (Op X p), Function.Surjective ψ ∧
      (∀ x : K, (∀ i j, ((ψ x : Matrix (Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k) (Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k) (Op X p))
        - 1) i j ∈ Ideal.span {((gOf p : ℕ) : Op X p)}) ↔ (x : HAp X p) ∈ KgX X p) ∧
      ∃ c, ((SuX X u p).comap K.subtype).map ψ = (sG (Op X p) D.R.rS D.R.k).map (MulAut.conj c).toMonoidHom
def StFrameB (u : D.what₂.Word) (p : TypX X) : Prop :=
  ∃ K : Subgroup (HAp X p), (K : Set (HAp X p)) = KvX X p ∧
    ∃ ψ : K →* GL (Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k) (Op X p), Function.Surjective ψ ∧
      (∀ x : K, (∀ i j, ((ψ x : Matrix (Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k) (Formalism.FourierDecayAlt.S3.Idx D.R.rS D.R.k) (Op X p))
        - 1) i j ∈ Ideal.span {((gOf p : ℕ) : Op X p)}) ↔ (x : HAp X p) ∈ KgX X p) ∧
      ∃ c, ∀ x : K, (x : HAp X p) ∈ SuX X u p ↔ c⁻¹ * ψ x * c ∈ sG (Op X p) D.R.rS D.R.k
end Loc
end MassDataIdxSteps


