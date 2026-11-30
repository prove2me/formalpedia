-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_95a27e8332a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:30.958211+00:00
-- url     : https://prove2.me/submissions/fe5dc38c-37f1-453b-9289-33e9c060ac44

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Theorems.hex_53.hex_de.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_of_pos_20ee9aca1e16
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
variable {A N}
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (p : Spec (.of A)) {f : MvPolynomial (Fin (N + 1)) A} {n : ℕ}
    (hf : f ∈ ProjSpace.grading A N n) :
    f ∈ ((baseSection A N).base p).asHomogeneousIdeal ↔
      MvPolynomial.eval (Pi.single 0 1) f ∈ p.asIdeal := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) A) ∉ ((baseSection A N).base p).asHomogeneousIdeal := by
    rw [mem_baseSection_of_pos p Nat.one_pos (ProjSpace.X_mem 0), eval_X, Pi.single_eq_same]
    exact (Ideal.ne_top_iff_one _).1 p.isPrime.ne_top
  have hX := mem_baseSection_of_pos p (by omega : 0 < 1 + n)
    (SetLike.mul_mem_graded (ProjSpace.X_mem 0) hf)
  rw [map_mul, eval_X, Pi.single_eq_same, one_mul] at hX
  have hp := ((baseSection A N).base p).isPrime
  constructor
  · intro h
    exact hX.1 (((baseSection A N).base p).asHomogeneousIdeal.toIdeal.mul_mem_left _ h)
  · intro h
    exact (hp.mem_or_mem (hX.2 h)).resolve_left h0
end GroundTheory.Heights₂.Heights.ProjScheme
