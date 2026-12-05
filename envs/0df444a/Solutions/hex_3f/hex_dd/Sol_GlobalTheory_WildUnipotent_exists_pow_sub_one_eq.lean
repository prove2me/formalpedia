-- Prove2me | solution 1 for GlobalTheory.WildUnipotent.exists_pow_sub_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:46.241018+00:00
-- url     : https://prove2.me/submissions/77b33de6-eae8-4f00-9b1b-ed314789498b

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModL
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstant
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildUnipotent
open Polynomial
theorem solution {O : Type} [CommRing O] {n l : ℕ} (hl : l.Prime) (u : Matrix (Fin n) (Fin n) O)
    (hu : u.charpoly = (X - 1) ^ n) (M : ℕ) :
    ∃ c : Matrix (Fin n) (Fin n) O, u ^ (l ^ (n + M)) - 1 = ((l : O) ^ (M + 1)) • c := by
  have h0 : (u - 1) ^ n = 0 := by
    have := Matrix.aeval_self_charpoly u
    rw [hu] at this
    simpa using this
  have h1 : (u - 1) ^ (l ^ n) = 0 := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le h0
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hl (1 : O[X]) (X - 1) n
  have h2 : (l : O[X]) ∣ X ^ (l ^ n) - (1 + (X - 1) ^ (l ^ n)) := by
    rw [add_sub_cancel, one_pow] at hr
    rw [hr, add_sub_cancel_left, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := dvd_sub_pow_of_dvd_sub h2 M
  refine ⟨aeval u c, ?_⟩
  have h3 := congrArg (aeval u) hc
  simp only [map_sub, map_pow, map_add, map_one, aeval_X, h1, add_zero, one_pow, map_mul, map_natCast] at h3
  rw [pow_add, pow_mul, h3, Algebra.smul_def, map_pow, map_natCast]
