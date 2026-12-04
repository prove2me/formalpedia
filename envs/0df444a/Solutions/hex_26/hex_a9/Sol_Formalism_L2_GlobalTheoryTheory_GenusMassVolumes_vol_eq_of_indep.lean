-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.vol_eq_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:44.775042+00:00
-- url     : https://prove2.me/submissions/cebbdd3b-2bcd-4613-8a19-7da188482ce5

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hT : VolTie D) (hI : VolSigIndep D) (W W₀ : HSpace D.host.E) (P Q P₀ Q₀ : ℕ)
    (hW : W.SigOK) (hW₀ : W₀.SigOK) (hs : ∀ τ, W.sig τ = (P, Q)) (hs₀ : ∀ τ, W₀.sig τ = (P₀, Q₀))
    (hr : W.rank = W₀.rank) : D.vol W = D.vol W₀ := by
  obtain ⟨⟨μ, hμ⟩, hall⟩ := hT W P Q hW hs
  obtain ⟨⟨𝓕, h𝓕⟩, hF⟩ := hall μ hμ
  obtain ⟨⟨μ₀, hμ₀⟩, hall₀⟩ := hT W₀ P₀ Q₀ hW₀ hs₀
  obtain ⟨⟨𝓕₀, h𝓕₀⟩, hF₀⟩ := hall₀ μ₀ hμ₀
  have e := hI W W₀ P Q P₀ Q₀ hW hW₀ hs hs₀ hr μ 𝓕 μ₀ 𝓕₀ hμ h𝓕 hμ₀ h𝓕₀
  rw [hF 𝓕 h𝓕, hF₀ 𝓕₀ h𝓕₀] at e
  exact (ENNReal.ofReal_eq_ofReal_iff (D.vol_pos W).le (D.vol_pos W₀).le).1 e
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
