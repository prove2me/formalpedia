-- Prove2me | solution 2 for Nikodym.LowerBound.lineRes_restrictTotalDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:07:11.894793+00:00
-- url     : https://prove2.me/submissions/80ce8622-d72f-4420-90f1-859d544fdbf2

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
theorem natDeg_mono_aux (α : Fin d →₀ ℕ) (a : K) :
    (lineRes b v (monomial α a)).natDegree ≤ α.degree := by
  rw [lineRes, MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (algebraMap K (Polynomial K) a).natDegree = 0 := by
    rw [Polynomial.algebraMap_eq]; exact Polynomial.natDegree_C a
  have hlin : ∀ i, (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have h2 : (α.prod fun i k => (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X) ^ k).natDegree
      ≤ α.degree := by
    unfold Finsupp.prod
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    unfold Finsupp.degree
    apply Finset.sum_le_sum
    intro i _
    refine (Polynomial.natDegree_pow_le).trans ?_
    have := hlin i
    nlinarith
  omega

theorem mem_degLT_aux {t : ℕ} {f : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) :
    lineRes b v f ∈ Polynomial.degreeLT K (t + 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hf
  rw [Polynomial.mem_degreeLT]
  have hnat : (lineRes b v f).natDegree ≤ t := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    refine (natDeg_mono_aux b v s (f.coeff s)).trans ?_
    have h := MvPolynomial.le_totalDegree hs
    have e : s.degree = s.sum fun _ e => e := rfl
    omega
  exact (Polynomial.degree_le_of_natDegree_le hnat).trans_lt (by exact_mod_cast Nat.lt_succ_self t)

theorem solution (t : ℕ) :
    (restrictTotalDegree (Fin d) K t).map (lineRes b v).toLinearMap ≤
      Polynomial.degreeLT K (t + 1) := by
  rw [Submodule.map_le_iff_le_comap]
  intro f hf
  exact mem_degLT_aux b v hf

