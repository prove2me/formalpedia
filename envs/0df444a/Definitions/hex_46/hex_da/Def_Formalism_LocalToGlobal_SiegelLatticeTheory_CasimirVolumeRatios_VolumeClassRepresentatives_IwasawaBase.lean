-- Prove2me | Definitions.hex_46.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T15:11:16.753299+00:00
-- url     : https://prove2.me/theorems/46dab369-c4d2-5c28-b642-941cf0390d0c
-- title:
--   Iwasawa Base
-- statement:
--   Definitions and structural lemmas for Iwasawa Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/IwasawaBase.lean

import Definitions.hex_dc.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_WittLeviObjects
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.S.S7.IwasawaBase
open MeasureTheory NumberField
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
variable (I : AutInst)
def BaseExists : Prop :=
  ∀ (I : AutInst) {J : ℕ} (c : Composition J) (W : Fin c.length → Submodule I.E (Fin I.n → I.E)),
    IsIsoFlag I c W → 2 * J ≤ I.n → ∃ D : BaseDatum I J, ∀ i, D.toWittFrame.flag c i = W i
def IwaBase (kp : (X : CData) → (J : ℕ) → Composition J → ℝ) : Prop :=
  ∀ (X : CData) (n₀ : ℕ) (A : ℝ), X.HypB n₀ A → X.FinVol → 2 * X.qq + 2 ≤ X.I.n →
    ∀ (J : ℕ) (c : Composition J), 1 ≤ J → J ≤ X.qq → ∀ D : BaseDatum X.I J,
      ∀ FP : Set X.I.GA, IsFD (X.I.muA X.μf) (PPF X.I (D.toWittFrame.flag c) : Set X.I.GA) FP →
        ∀ Ψ : (Fin c.length → ℝ) → ℝ≥0∞, Measurable Ψ →
          ∫⁻ x in FP, (cn_Reg c.length).indicator Ψ (gradSize X.I (x * D.y) (D.toWittFrame.flag c))
              ∂(X.I.muA X.μf) ≤
            ENNReal.ofReal (X.I.vol X.μf X.fund * kp X J c) *
              ∫⁻ t in cn_Reg c.length, Ψ t * ENNReal.ofReal
                (cn_dens c.blocksFun (X.I.n - 2 * J) X.I.f t * cn_wt c.blocksFun X.I.f t)
end Formalism.L2.S.S7.IwasawaBase
end


