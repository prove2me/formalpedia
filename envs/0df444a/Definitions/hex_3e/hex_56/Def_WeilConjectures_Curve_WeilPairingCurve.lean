-- Prove2me | Definitions.hex_3e.hex_56.Def_WeilConjectures_Curve_WeilPairingCurve
-- name    : WeilConjectures_Curve_WeilPairingCurve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:46:42.701417+00:00
-- url     : https://prove2.me/theorems/3e5669e4-bec3-5d52-aa6b-99c5ac5bfd6a
-- title:
--   Function fields finite over K(T), K algebraically closed: curves with a perfect Weil pairing
-- statement:
--   Let $K$ be algebraically closed and $L$ a finite extension of $K(T)$. Then $L$ is finite over $K(x)$ for some transcendental $x$, essentially of finite type over $K$, and a curve over $K$ (`IsCurveOver`); in characteristic $p$, $\operatorname{Pic}^0$ is divisible by every nonzero integer. For $n\ne0$ in $K$ and finite $n$-torsion, there is a perfect divisorial Weil pairing on $\operatorname{Pic}^0[n]$ (from the public platform statements on Weil pairings over algebraically closed fields); the same for any function field $F/K$ finite over some $K(t)$.
-- source:
--   Uses public platform statements (`AlgebraicCurve.Pic0.nonempty_divisorialWeilPairingData_of_isAlgClosed` and others). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.Data.Finsupp.SMul
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_ea.hex_35.Def_AlgebraicCurve_JacobianH1Autoduality
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_4b.hex_ca.Def_AlgebraicCurve_PlaceEvaluationAlgebra
import Definitions.hex_04.hex_67.Def_AlgebraicCurve_WeilDatum
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Theorems.hex_38.hex_74.Thm_AlgebraicCurve_DivisorialWeilPairingData_perfect_of_divisible_coprime_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_55.hex_b8.Thm_AlgebraicCurve_Pic0_nonempty_divisorialWeilPairingData_of_isAlgClosed
import Theorems.hex_3a.hex_95.Thm_AlgebraicCurve_exists_finiteDimensional_isSeparable_adjoin_of_constantFieldExtension_of_isAlgClosed
import Theorems.hex_d5.hex_b5.Thm_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Function fields finite over K(T), K algebraically closed: curves with a perfect Weil pairing -/

noncomputable section

open AlgebraicCurve IntermediateField

namespace WeilConjectures.Curve

variable {K : Type*} [Field K] [IsAlgClosed K]

section RatFunc

variable (L : Type*) [Field L] [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  [FiniteDimensional (RatFunc K) L]

omit [IsAlgClosed K] in

lemma hfg_ratFunc : ∃ x : L, Transcendental K x ∧ FiniteDimensional K⟮x⟯ L :=
  ⟨algebraMap (RatFunc K) L RatFunc.X,
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) L).injective).2 RatFunc.transcendental_X,
    FunctionField.FiniteDimensional.adjoin_algebraMap_X⟩

omit [IsAlgClosed K] in
lemma essFiniteType_ratFunc : Algebra.EssFiniteType K L := by
  have : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors (Polynomial K))
  have : Algebra.EssFiniteType K (RatFunc K) := Algebra.EssFiniteType.comp K (Polynomial K) _
  exact Algebra.EssFiniteType.comp K (RatFunc K) L

theorem isCurveOver_ratFunc : IsCurveOver K L := by
  obtain ⟨x, hx, -⟩ := hfg_ratFunc (K := K) L
  have hgen : IntermediateField.adjoin K (Set.range (algebraMap L L)) = ⊤ := by
    rw [Algebra.algebraMap_self, RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]
  obtain ⟨t, hfin, hsep⟩ :=
    exists_finiteDimensional_isSeparable_adjoin_of_constantFieldExtension_of_isAlgClosed K L K L
      (hfg_ratFunc (K := K) L) (hfg_ratFunc (K := K) L) hgen
  have ht : Transcendental K t := by
    intro halg
    have : FiniteDimensional K K⟮t⟯ := adjoin.finiteDimensional halg.isIntegral
    have : FiniteDimensional K L := Module.Finite.trans K⟮t⟯ L
    exact hx (Algebra.IsAlgebraic.isAlgebraic x)
  have := essFiniteType_ratFunc (K := K) L
  exact isCurveOver_iff_exists_transcendental_finiteDimensional.2 ⟨t, ht, hfin, hsep⟩

theorem divisible_ratFunc (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℤ) (hm : m ≠ 0) (x : Pic0 K L) :
    ∃ y, m • y = x := by
  have := isCurveOver_ratFunc (K := K) L
  obtain ⟨y, hy⟩ := Pic0.exists_nsmul_eq_of_charP K L p (hfg_ratFunc (K := K) L) m.natAbs
    (Int.natAbs_ne_zero.2 hm) x
  rcases Int.natAbs_eq m with h | h
  · exact ⟨y, by rw [h, natCast_zsmul, hy]⟩
  · exact ⟨-y, by rw [h, neg_smul, smul_neg, neg_neg, natCast_zsmul, hy]⟩

end RatFunc

theorem exists_perfect_weilPairing (p : ℕ) [Fact p.Prime] [CharP K p] (F : Type*) [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
    [Finite (Pic0.torsion K F n)] :
    haveI := isCurveOver_ratFunc (K := K) F
    ∃ e : DivisorialWeilPairingData K F n, e.Perfect := by
  have := isCurveOver_ratFunc (K := K) F
  obtain ⟨e⟩ := Pic0.nonempty_divisorialWeilPairingData_of_isAlgClosed K F (hfg_ratFunc (K := K) F) n
  refine ⟨e, DivisorialWeilPairingData.perfect_of_divisible_coprime_of_isAlgClosed hn ?_ e⟩
  intro L' _ _ _ _ _ m hm x
  exact divisible_ratFunc L' p m (by rintro rfl; exact hm (by simp)) x

omit [IsAlgClosed K] in

theorem exists_ratFunc_algebra (F : Type*) [Field F] [Algebra K F] (t : F) (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] :
    ∃ _ : Algebra (RatFunc K) F, IsScalarTower K (RatFunc K) F ∧ FiniteDimensional (RatFunc K) F := by
  let e := RatFunc.algEquivOfTranscendental t ht
  let φ : RatFunc K →ₐ[K] F := (IntermediateField.val K⟮t⟯).comp e.toAlgHom
  let : Algebra (RatFunc K) F := φ.toRingHom.toAlgebra
  have htow : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  refine ⟨this, htow, ?_⟩
  let : Algebra (RatFunc K) K⟮t⟯ := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc K) K⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (RatFunc K) K⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc K) K⟮t⟯) e.surjective
  exact Module.Finite.trans K⟮t⟯ F

theorem exists_perfect_weilPairing_of_hfg (p : ℕ) [Fact p.Prime] [CharP K p] (F : Type*) [Field F]
    [Algebra K F] [IsCurveOver K F]
    (hfg : ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F) (n : ℕ) [NeZero n]
    (hn : (n : K) ≠ 0) [Finite (Pic0.torsion K F n)] :
    ∃ e : DivisorialWeilPairingData K F n, e.Perfect := by
  obtain ⟨t, ht, hfin⟩ := hfg
  obtain ⟨_, _, _⟩ := exists_ratFunc_algebra F t ht
  obtain ⟨e⟩ := Pic0.nonempty_divisorialWeilPairingData_of_isAlgClosed K F ⟨t, ht, hfin⟩ n
  refine ⟨e, DivisorialWeilPairingData.perfect_of_divisible_coprime_of_isAlgClosed hn ?_ e⟩
  intro L' _ _ _ _ _ m hm x
  exact divisible_ratFunc L' p m (by rintro rfl; exact hm (by simp)) x

end WeilConjectures.Curve


