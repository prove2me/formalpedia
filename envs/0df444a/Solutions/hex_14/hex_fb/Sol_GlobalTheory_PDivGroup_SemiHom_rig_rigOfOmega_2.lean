-- Prove2me | solution 2 for GlobalTheory.PDivGroup.SemiHom.rig_rigOfOmega
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:10.623937+00:00
-- url     : https://prove2.me/submissions/4add30e0-e8b3-430f-8093-ad1e70185d37

import Mathlib
import Definitions.hex_45.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqZeroOfCobOneEqZero_fe26957659067348
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.SemiHom
variable {σ : O →+* O'} {τ : O' →+* O''} {G H : PDivGroup p O} {G' H' : PDivGroup p O'}
  {G'' : PDivGroup p O''}
variable (s : SemiHom σ G' G)
theorem solution (w : G.omega) : s.rig (G.rigOfOmega w) = G'.rigOfOmega (s.omega w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
