-- Prove2me | Definitions.hex_0a.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZFinal
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZFinal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:46:20.735784+00:00
-- url     : https://prove2.me/theorems/0afdc5f1-0b33-5c3b-99e6-52ae92cb9cfd
-- title:
--   Amp NZFinal
-- statement:
--   Definitions and structural lemmas for Amp NZFinal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZFinal.lean

import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Definitions.hex_6a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpFinal
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
def AmpOrbCoefDD : Prop :=
  ∀ Cg cb Cu cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl → ∀ (D : D7) (large₂ : SizeData₂ D),
    Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
    ∀ τ w w', HypTT D w w' → ∀ θ (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W)
      (A : LocS W) (hA : GoodS D (lamD D τ) A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w'),
    ∃ (v v' : A.H) (l : W.Wp) (l' : W.Wq) (ξ : W.Wp) (ξ' : W.Wq) (κ : ℂ), κ ≠ 0 ∧
      v ∈ PI.UpqRep.smoothVecs (k := D.R.k) (r := D.R.rS) A.σ ∧
      v' ∈ PI.UpqRep.smoothVecs (k := D.R.k) (r := D.R.rS) A.σ ∧
      Formalism.FourierDecayAlt.ThreeDimData.be W.z (toBessel D τ w w' θ W (lamD D τ) A hW hA hT hT').c W.π A.σ W.μW
                (toBessel D τ w w' θ W (lamD D τ) A hW hA hT hT').μN v v = (innerSL ℂ l).smulRight l ∧
      Formalism.FourierDecayAlt.ThreeDimData.be W.z' (toBessel D τ w w' θ W (lamD D τ) A hW hA hT hT').c W.π' A.σ W.μW'
                (toBessel D τ w w' θ W (lamD D τ) A hW hA hT hT').μN v' v' = (innerSL ℂ l').smulRight l' ∧
      ⟪l, ξ⟫_ℂ ≠ 0 ∧ ⟪ξ', l'⟫_ℂ ≠ 0 ∧
      OrbEq D hW hA hT hT' (fun g => κ • Formalism.MainNotions.S.Pv.AmpDD.coefF (toBessel D τ w w' θ W (lamD D τ) A hW hA hT hT')
        v v' ξ ξ' g)
end Formalism.MainNotions.S.Pv.LemmaJ


