-- Prove2me | solution 1 for GlobalTheory.HerrClassMaps.fits_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:06.436968+00:00
-- url     : https://prove2.me/submissions/30489153-b27f-4390-b53c-62994a066744

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps
variable {l : ℕ} [Fact l.Prime] {G LL O V M : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  [AddCommGroup M] [Module O M]
namespace GlobalTheory.HerrClassMaps
theorem _root_.solution {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {j : ↥L.T →ₗ[O] M} {a : G → M →ₗ[O] M}
    {lam : G →* Multiplicative ℤ_[l]} {b z : M} {c : ↥(latticeCocycles L)} :
    Fits L j a lam b z c ↔ ∀ g, (lam g = 1 → j ⟨_, mem_T c g⟩ = -(a g b - b)) ∧
      (lam g = Multiplicative.ofAdd 1 → j ⟨_, mem_T c g⟩ = z - (a g b - b)) := by
  refine ⟨fun h g => h g _ rfl, fun h g t ht => ?_⟩
  have : t = ⟨_, mem_T c g⟩ := Subtype.ext ht
  rw [this]; exact h g
end GlobalTheory.HerrClassMaps
