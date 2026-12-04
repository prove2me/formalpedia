-- Prove2me | solution 1 for GlobalTheory.DiffVanish.interNum_update_of_cls_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:40:18.557437+00:00
-- url     : https://prove2.me/submissions/08b80f43-a805-4c74-aee4-0d4937b43fe2

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Theorems.hex_b6.hex_15.Thm_GlobalTheory_DiffVanish_multiDiff_update_add_of_le_card
import Theorems.hex_15.hex_6b.Thm_GlobalTheory_cls_update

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules} {d : ℕ}
  {ι : Type} [Fintype ι] {L : ι → LB X} {M A B : LB X}
open GlobalTheory.DiffVanish
variable (h : DiffVanish (d + 1) (chiPic k F))
include h
variable [DecidableEq ι] (hd : d ≤ Fintype.card ι) (hL : ∀ i, (L i).IsLB) (i : ι)
include hd hL
namespace GlobalTheory.DiffVanish
theorem _root_.solution {κ : Type*} (s : Finset κ) {P : κ → LB X}
    (hP : ∀ j, (P j).IsLB) (n : κ → ℤ) (hM : M.IsLB)
    (e : cls M hM = ∑ j ∈ s, n j • cls (P j) (hP j)) :
    interNum k F (Function.update L i M) =
      ∑ j ∈ s, n j * interNum k F (Function.update L i (P j)) := by
  let ψ : Pic X →+ ℤ := AddMonoidHom.mk'
    (fun c ↦ multiDiff (Function.update (fun j ↦ cls (L j) (hL j)) i c) (chiPic k F) 0)
    fun a b ↦ congrFun (h.multiDiff_update_add_of_le_card hd _ i a b) 0
  have hψ : ∀ (N : LB X) (hN : N.IsLB), interNum k F (Function.update L i N) = ψ (cls N hN) :=
    fun N hN ↦ by rw [interNum_eq_multiDiff k F (isLB_update hL i hN), cls_update hL i hN]; rfl
  rw [hψ M hM, e, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, hψ _ (hP j), smul_eq_mul]
end GlobalTheory.DiffVanish
