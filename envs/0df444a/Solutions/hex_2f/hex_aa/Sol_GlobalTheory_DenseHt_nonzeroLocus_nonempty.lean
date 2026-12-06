-- Prove2me | solution 1 for GlobalTheory.DenseHt.nonzeroLocus_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:50.801329+00:00
-- url     : https://prove2.me/submissions/8cc1c17c-60bb-4bba-96d8-cf2705da40e7

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_76.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBoundStatement
import Definitions.hex_57.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmall
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
open GlobalTheory GlobalTheory.DenseHt
namespace GlobalTheory.DenseHt
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {M : LB X} (s : M.Sec) (hs : s ≠ 0) :
    (Out.nonzeroLocus s : Set X).Nonempty := by
  by_contra hne
  apply hs
  have h0 : ∀ i, s.f i = 0 := fun i => by
    refine (basicOpen_eq_bot_iff (s.f i)).1 ?_
    refine le_bot_iff.1 fun y hy => hne ⟨y, ?_⟩
    exact (le_iSup (fun k => X.basicOpen (s.f k)) i) hy
  obtain ⟨f, hf⟩ := s
  obtain rfl : f = fun _ => 0 := funext h0
  rfl
end GlobalTheory.DenseHt
