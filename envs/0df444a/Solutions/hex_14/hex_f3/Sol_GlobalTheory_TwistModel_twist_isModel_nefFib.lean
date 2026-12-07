-- Prove2me | solution 1 for GlobalTheory.TwistModel.twist_isModel_nefFib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:02:52.898648+00:00
-- url     : https://prove2.me/submissions/e24d5384-9e95-426e-b6cd-8bcb57639048

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCompAlgebraMap
import Definitions.hex_a0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistIsModelNefFib
import Theorems.hex_57.hex_12.Thm_GlobalTheory_TwistModel_induced_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TwistModel
namespace GlobalTheory.TwistModel
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (ci : InfinitePlace F → ℝ) (cf : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support cf).Finite → (A.IsModel → (A.twist ci cf).IsModel) ∧ (A.NefFib → (A.twist ci cf).NefFib) := by
  intro F _ _ C Y A ci cf hcf
  refine ⟨fun ⟨M, L, k, cf₀, h⟩ => ?_, fun ⟨M, L, k, cf₀, h, hN⟩ => ?_⟩
  · obtain ⟨L', -, h'⟩ := induced_twist h ci hcf
    exact ⟨M, L', k, _, h'⟩
  · obtain ⟨L', hB, h'⟩ := induced_twist h ci hcf
    refine ⟨M, L', k, _, h', ?_⟩
    unfold ArInt.NefFib at hN ⊢
    rw [hB]
    exact hN
end GlobalTheory.TwistModel
