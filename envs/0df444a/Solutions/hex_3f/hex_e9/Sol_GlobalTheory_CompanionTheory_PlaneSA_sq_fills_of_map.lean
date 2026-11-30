-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.sq_fills_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:45.878465+00:00
-- url     : https://prove2.me/submissions/54c566b9-6fb5-46f8-a284-5eb84337fa52

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_98.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSquareRootsNearOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution {K : Type*} [Monoid K] [TopologicalSpace K]
    (h : Filter.map (fun x : K => x ^ 2) (𝓝 1) = 𝓝 1) (V : Set K) (hV : V ∈ 𝓝 (1 : K)) :
    ∀ᶠ x in 𝓝 (1 : K), ∃ μ ∈ V, μ ^ 2 = x := by
  have : (fun x : K => x ^ 2) '' V ∈ 𝓝 (1 : K) := by
    rw [← h]; exact Filter.image_mem_map hV
  filter_upwards [this] with x hx
  obtain ⟨μ, hμ, rfl⟩ := hx
  exact ⟨μ, hμ, rfl⟩
end GlobalTheory.CompanionTheory.PlaneSA
