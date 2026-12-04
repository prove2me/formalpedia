-- Prove2me | Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:50.815149+00:00
-- url     : https://prove2.me/theorems/beebc7ea-8817-5798-82b7-e36b973e04fc
-- title:
--   Discrete Series Of Formal Degree
-- statement:
--   Definitions and structural lemmas for Discrete Series Of Formal Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/DiscreteSeriesOfFormalDegree.lean

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_dd.hex_83.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MassUpperBoundClosed
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def volumeAtLevelZero (D : D7) (n : ℕ) : Prop :=
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) → W.rank = n → D.vol W = massI D n
def GenusMassAt (D : D7) (n : ℕ) : Prop :=
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) → W.rank = n →
    Formalism.HermitianLatticesTheory.mass W.hT W.L0 = massI D n
def ClassFinAt (D : D7) (n : ℕ) : Prop :=
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) → W.rank = n →
    ∃ (m : ℕ) (g : Fin m → HA (AF D.host.F) D.sp.cm.sig W.gram),
      (∀ x, ∃ i, ∃ γ : GamA D W, ∃ k : StabFin.SFin D.sp.cm.sig W.gram (L0c D W),
        x = (γ : HA (AF D.host.F) D.sp.cm.sig W.gram) * g i * k) ∧
      (∀ i j (γ γ' : GamA D W) (k k' : StabFin.SFin D.sp.cm.sig W.gram (L0c D W)),
        (γ : HA (AF D.host.F) D.sp.cm.sig W.gram) * g i * k =
          (γ' : HA (AF D.host.F) D.sp.cm.sig W.gram) * g j * k' → i = j)
def ClassMassAt (D : D7) (n : ℕ) : Prop :=
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) → W.rank = n →
    ∀ (m : ℕ) (g : Fin m → HA (AF D.host.F) D.sp.cm.sig W.gram),
      (∀ x, ∃ i, ∃ γ : GamA D W, ∃ k : StabFin.SFin D.sp.cm.sig W.gram (L0c D W),
        x = (γ : HA (AF D.host.F) D.sp.cm.sig W.gram) * g i * k) →
      (∀ i j (γ γ' : GamA D W) (k k' : StabFin.SFin D.sp.cm.sig W.gram (L0c D W)),
        (γ : HA (AF D.host.F) D.sp.cm.sig W.gram) * g i * k =
          (γ' : HA (AF D.host.F) D.sp.cm.sig W.gram) * g j * k' → i = j) →
      ∑ i, ((Nat.card (Unfold.stab (GamA D W) (StabFin.SFin D.sp.cm.sig W.gram (L0c D W)) (g i)) : ℝ))⁻¹ =
        Formalism.HermitianLatticesTheory.mass W.hT W.L0
def ClassItemsAt (D : D7) (n : ℕ) : Prop := GenusMassAt D n ∧ ClassFinAt D n ∧ ClassMassAt D n
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end


