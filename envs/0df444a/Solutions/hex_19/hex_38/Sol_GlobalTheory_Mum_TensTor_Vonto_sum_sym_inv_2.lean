-- Prove2me | solution 2 for GlobalTheory.Mum.TensTor.Vonto.sum_sym_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:30:55.723469+00:00
-- url     : https://prove2.me/submissions/f61656f2-c417-48ee-b744-b73a8cb64830

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_06.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGtOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor GlobalTheory.Mum.TensTor.Vonto
theorem _root_.solution {G : Type} [AddCommGroup G] {r : ℕ} (W C : Matrix (Fin r) (Fin r) ℤ)
    (h : (W + W.transpose) * C = 1) (a : Fin r → Fin r → G) :
    ∑ i, ∑ j, W i j • ((∑ k, C j k • a i k) + ∑ k, C i k • a j k) = ∑ i, a i i := by
  have key : ∀ i k, ∑ j, (W i j * C j k + W j i * C j k) = (1 : Matrix (Fin r) (Fin r) ℤ) i k := by
    intro i k; rw [← h]; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  calc ∑ i, ∑ j, W i j • ((∑ k, C j k • a i k) + ∑ k, C i k • a j k)
      = ∑ i, ∑ k, (∑ j, (W i j * C j k + W j i * C j k)) • a i k := by
        simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, add_smul, Finset.sum_smul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · refine Finset.sum_comm.trans ?_
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, a i i := by
        simp only [key, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
