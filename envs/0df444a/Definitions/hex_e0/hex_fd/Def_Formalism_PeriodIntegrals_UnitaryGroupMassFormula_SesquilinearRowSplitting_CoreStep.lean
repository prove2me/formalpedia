-- Prove2me | Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:38:43.821512+00:00
-- url     : https://prove2.me/theorems/e0fda363-f61e-4dca-8a8a-dc3216129edb
-- title:
--   Core Step
-- statement:
--   Definitions and structural lemmas for Core Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/CoreStep.lean

import Mathlib
import Definitions.hex_bd.hex_49.Def_Formalism_PeriodIntegrals_SplitRow
import Definitions.hex_53.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoordStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.SRW
def CoreHyp {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) {r : ℕ} {T : E}
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V) : Prop :=
  Submodule.IsLattice E Λ ∧ Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ ∧ F0.z ∈ Λ ∧
    (∀ c : E, c • F0.z ∈ Lsub Λ (⟨F0, F0.z⟩ : LFlag S r T) → ∃ o : 𝓞 E, (o : E) = c) ∧
    XLam Λ (⟨F0, F0.z⟩ : LFlag S r T) = Formalism.L2.SG.Saturated.latSpan aa F0.e ∧
    (∀ a, aa a ≠ 0) ∧ (∀ a, ∀ x ∈ aa a, star x ∈ aa a) ∧
    (∃ x : 𝓞 E, (x : E) + star (x : E) = 1)
def CoreStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V), CoreHyp S aa F0 Λ → Formalism.L2.SG.Saturated.IsSplitBy aa F0 Λ
def AaStep : Prop :=
  ∀ D : D7, ∀ a : Fin D.R.rS, Formalism.L2.SG.Saturated.aaS D a ≠ 0 ∧
    ∀ x ∈ Formalism.L2.SG.Saturated.aaS D a, (letI := D.host.cmStar; star x) ∈ Formalism.L2.SG.Saturated.aaS D a
def TrStep : Prop :=
  ∀ D : D7, ∃ x : 𝓞 D.host.E, (x : D.host.E) + (letI := D.host.cmStar; star (x : D.host.E)) = 1
end PI.SRW


