-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.hasFiniteLength_parabolicInd_of_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:19:06.55268+00:00
-- url     : https://prove2.me/submissions/60e33410-a90a-40b2-8eab-708902b652b4

import Mathlib
import Definitions.hex_82.hex_53.Def_GroundTheory_AutomorphicForms_FiniteLengthCuspidal
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Theorems.hex_9d.hex_dd.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_leviParabolicInd
import Theorems.hex_d5.hex_67.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_parabolicInd_of_isCuspidal
import Theorems.hex_60.hex_c2.Thm_GroundTheory_Automorphic_Parabolic_parabolicIndMap_injective
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {β : Fin n → ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (levi F n β) W} [ρ.IsIrreducible]
    (hρ : IsSmooth ρ) : HasFiniteLength (parabolicInd F n β ρ) := by
  obtain ⟨γ, h, X, _, _, τ, hτi, hτs, hτc, Φ, hΦ⟩ := exists_embedding_leviParabolicInd hρ
  have he : Injective (inductionStages τ h).toIntertwiningMap := fun a b hab =>
    (inductionStages τ h).toLinearEquiv.injective hab
  exact hasFiniteLength_of_injective
    ((inductionStages τ h).toIntertwiningMap.comp (parabolicIndMap Φ))
    (he.comp (parabolicIndMap_injective Φ hΦ))
    (hasFiniteLength_parabolicInd_of_isCuspidal hτs hτc)
end GroundTheory.Automorphic.Parabolic
