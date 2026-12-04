-- Prove2me | Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:40.977242+00:00
-- url     : https://prove2.me/theorems/39633622-97bd-52c7-abad-0e1ea94564a9
-- title:
--   Main Eq Class
-- statement:
--   Definitions and structural lemmas for Main Eq Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.Pf.MainEqCut
  Formalism.L2.SG.Pf.MainEqSteps
namespace Formalism.L2.SG.Pf.MainEqClass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def PairOfRowC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), ConcTie X Y →
    ∀ t₁ t₂ : TauC Y u u, t₁ ∈ (Y.tO u u).genSet → t₂ ∈ (Y.tO u u).genSet →
      (Y.tO u u).rowOf t₁ = (Y.tO u u).rowOf t₂ →
      IsPair t₁.lam (lf D (X.Fu u)) t₁.frame t₂.frame (t₂.lin * t₁.lin⁻¹) (gS D)
def LiftIotaEqC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), ConcTie X Y →
    ∀ s₁ s₂ : TauC Y u u, s₁.G ≠ 0 → s₂.G ≠ 0 → s₁.generic → s₂.generic →
      (Y.tO u u).rowOf s₁ = (Y.tO u u).rowOf s₂ →
        IotaCompat s₁.lam (lf D (X.Fu u)) s₁.frame s₂.frame (s₂.lin * s₁.lin⁻¹) (gS D)
def GUnramC : Prop :=
  ∀ D : D7, ∀ i, Formalism.L2.SG.LemmaN.Unram D.host.E (D.host.g i)
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
section Pf
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)
def carr (t : TauC Y u u) : TermDef.Carrier (TermDef.PD D t.lam (lf D (X.Fu u)) u) := ⟨t.frame, t.rep.2.2.2.2⟩
end Pf
end Formalism.L2.SG.Pf.MainEqClass
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqClass
end Formalism.L2.SG.Pf


