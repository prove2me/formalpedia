-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_le_rank_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:50:14.136954+00:00
-- url     : https://prove2.me/submissions/37eeae45-6597-4bf5-ab56-afb09cc5418c

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_6c.hex_29.Thm_P2M_Nikodym_LowerBound_isHomogeneousElem_of_mem_map_mk__55eacd91350f
import Theorems.hex_07.hex_c0.Thm_Nikodym_LowerBound_eq_zero_of_fiberMap_eq_zero
import Theorems.hex_55.hex_ab.Thm_Nikodym_LowerBound_finrank_quotient_pointIdeal_pow


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n k : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin (k + 1) → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] fracModule
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J}
    (hli : LinearIndependent (MvPolynomial (Fin (k + 1)) K) r)
    (b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin (k + 1)) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)))
    (hb : ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i))
    {c : MvPolynomial (Fin (k + 1)) K} (hc0 : c ≠ 0)
    (hc : ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin (k + 1)) K) (Set.range r))
    {a : Fin k → K} (ha : dehom c ∉ pointIdeal a) (t : ℕ) :
    homHilbert J t ≤ Δ * (t + k).choose k := by
  set R_t := (homogeneousSubmodule (Fin n) K t).map (Ideal.Quotient.mkₐ K J).toLinearMap
  let Φ := (fiberMap halg hli hc a t).comp R_t.subtype
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    exact Subtype.ext (eq_zero_of_fiberMap_eq_zero hJh hy hN halg hli b hb hc0 hc ha
      (isHomogeneousElem_of_mem_map_mkₐ F.2) hF)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  -- the `Module K` instance on the quotient is found along a different path here, so `rw` fails
  have hfin : Module.finrank K (MvPolynomial (Fin k) K ⧸ pointIdeal a ^ (t + 1)) =
      (t + k).choose k := by
    have h := finrank_quotient_pointIdeal_pow (K := K) (x := a) (r := t + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h
  exact hle.trans (le_of_eq (congrArg (Δ * ·) hfin))
end Nikodym.LowerBound
