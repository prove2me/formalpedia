-- Prove2me | solution 1 for GlobalTheory.HerrClassMaps.eu_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:39:15.561104+00:00
-- url     : https://prove2.me/submissions/944d3bdd-4296-432f-9c2a-c91a8e8e2a7a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Theorems.hex_b1.hex_3e.Thm_GlobalTheory_HerrClassMaps_existsUnique_fits
import Theorems.hex_87.hex_31.Thm_GlobalTheory_HerrClassMaps_TWact_one
import Theorems.hex_83.hex_c2.Thm_GlobalTheory_HerrClassMaps_TWact_mul
import Theorems.hex_e8.hex_f2.Thm_GlobalTheory_HerrClassMaps_TWmap_act
import Theorems.hex_4f.hex_e2.Thm_GlobalTheory_HerrClassMaps_TWact_one_tmul
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_HerrClassMaps_fixed_one
import Theorems.hex_06.hex_5d.Thm_GlobalTheory_HerrClassMaps_fixed_two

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
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {RW : Type} [CommRing RW] [Algebra O RW]
  (φR : RW →ₐ[O] RW) (gR : G → (RW →ₐ[O] RW))
variable {φR gR} [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
namespace GlobalTheory.HerrClassMaps
theorem _root_.solution (g1 : ∀ r, gR 1 r = r) (gmul : ∀ g h r, gR (g * h) r = gR g (gR h r))
    (gφ : ∀ g r, φR (gR g r) = gR g (φR r))
    (T : LocLat G Qp LL O) (hT : Setup φR gR l T) (lam : G →* Multiplicative ℤ_[l])
    (g₀ : G) (lcont : Continuous lam) (h₀ : lam g₀ = Multiplicative.ofAdd 1) (b y z : TW RW T)
    (hb : TWmap φR T b - b = y) (hfix : ∀ h, lam h = 1 → TWact (gR h) T h y = y ∧ TWact (gR h) T h z = z)
    (hz : TWact (gR g₀) T g₀ y - y = TWmap φR T z - z) :
    ∃! c : ↥(latticeCocycles T.L), Fits T.L (jT RW T) (fun g => TWact (gR g) T g) lam b z c := by
  obtain ⟨⟨-, hker⟩, τ, h1, h2, h3, h4, h5, h6⟩ := hT
  let _ := τ
  have comm : ∀ g x, TWmap φR T (TWact (gR g) T g x) = TWact (gR g) T g (TWmap φR T x) :=
    fun g x => TWmap_act _ _ (gφ g) T g x
  refine existsUnique_fits T.L (jT RW T) (fun g => TWact (gR g) T g) lam g₀ (TWact_one _ g1 T)
    (fun g h => TWact_mul _ _ _ (gmul _ _) T g h) h3 h4 h5 h6
    (fun g t => TWact_one_tmul _ T g t) lcont h₀ b z (fun h hh => ⟨(hfix h hh).2, ?_⟩) ?_
  · obtain ⟨t, ht⟩ := hker _ (fixed_one _ _ (comm h) b y hb (hfix h hh).1)
    exact ⟨t, ht.symm⟩
  · obtain ⟨t, ht⟩ := hker _ (fixed_two _ _ (comm g₀) b y z hb hz)
    exact ⟨t, ht.symm⟩
end GlobalTheory.HerrClassMaps
