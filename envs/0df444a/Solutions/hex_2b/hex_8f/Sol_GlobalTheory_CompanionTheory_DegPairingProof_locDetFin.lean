-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.locDetFin
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:23:24.162215+00:00
-- url     : https://prove2.me/submissions/f05dcca0-a545-41b5-90b6-4bb0d29051b4

import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (hM : MulF) {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) K) (hg : g.det ≠ 0) :
    Real.log ‖g.det‖ ≤ n * Real.posLog (sz g)  := by
  classical
  have hbdd : BddAbove (Set.range fun p : Fin n × Fin n => ‖g p.1 p.2‖) := (Set.finite_range _).bddAbove
  have hsz : ∀ i j, ‖g i j‖ ≤ sz g := fun i j => le_ciSup hbdd (i, j)
  have hnn : 0 ≤ sz g := Real.iSup_nonneg (fun _ => norm_nonneg _)
  have hbound : ‖g.det‖ ≤ (sz g) ^ n := by
    rw [Matrix.det_apply']
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hnn n) ?_
    intro σ _
    have hε : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)‖ = (1 : ℝ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hε, one_mul, norm_prod]
    calc ∏ i, ‖g (σ i) i‖ ≤ ∏ _i : Fin n, sz g :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hsz _ _)
      _ = (sz g) ^ n := by simp
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hdetpos : 0 < ‖g.det‖ := norm_pos_iff.2 hg
    have hszpos : 0 < sz g := by
      by_contra hle
      have h0 : sz g = 0 := le_antisymm (not_lt.1 hle) hnn
      rw [h0, zero_pow hpos.ne'] at hbound
      exact absurd hbound (not_le.2 hdetpos)
    calc Real.log ‖g.det‖ ≤ Real.log ((sz g) ^ n) := Real.log_le_log hdetpos hbound
      _ = n * Real.log (sz g) := by rw [Real.log_pow]
      _ ≤ n * Real.posLog (sz g) := mul_le_mul_of_nonneg_left (by simp [Real.posLog]) (Nat.cast_nonneg n)

