-- Prove2me | Definitions.hex_07.hex_d2.Def_WeilConjectures_TraceFormula_QuasiIsoModelComplement
-- name    : WeilConjectures_TraceFormula_QuasiIsoModelComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:36:05.849233+00:00
-- url     : https://prove2.me/theorems/07d2126f-f583-53cb-8c6e-49e776ccf370
-- title:
--   Alternating traces are invariant under homotopy and homotopy equivalence
-- statement:
--   Homotopic endomorphisms of a matrix complex have the same alternating trace (`altTrace_eq_of_htpic`), homotopy is compatible with powers (`Htpic.pow`), and alternating traces of powers are invariant under conjugation by a homotopy equivalence (`HEquiv.altTrace_conj_pow`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_QuasiIsoModel`, holding declarations of the same source module that the published file lacks.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_38.hex_15.Def_FiniteFields_FiniteField_Frobenius
import Definitions.hex_73.hex_c3.Def_FiniteFields_LinearAlgebra_Fredholm
import Definitions.hex_9c.hex_99.Def_FiniteFields_LinearAlgebra_TracePower
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_cd.hex_41.Def_WeilConjectures_Etale_WeilData
import Definitions.hex_b8.hex_e4.Def_WeilConjectures_InverseRoots
import Definitions.hex_74.hex_8f.Def_WeilConjectures_TraceFormula_HomotopyLevelSystem
import Definitions.hex_8f.hex_14.Def_WeilConjectures_TraceFormula_HomotopyLevelSystemComplement
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f3.hex_a5.Def_WeilConjectures_TraceFormula_LevelSystemComplement
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_0d.hex_59.Def_WeilConjectures_TraceFormula_MinimalModelRectificationComplement
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_46.hex_d8.Def_WeilConjectures_TraceFormula_PerfectModelComplement
import Definitions.hex_34.hex_88.Def_WeilConjectures_WeilAssembly
import Definitions.hex_3f.hex_e5.Def_WeilConjectures_WeilCohomology_Duality
import Definitions.hex_06.hex_5a.Def_WeilConjectures_Zeta
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Alternating traces are invariant under homotopy and homotopy equivalence -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Assembly

universe u

section Trace

variable {R : Type*} [CommRing R] {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

lemma altTrace_eq_of_htpic {a b : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (ha : C.IsEndo a)
    (hb : C.IsEndo b) (h : Htpic C C a b) (N : ℕ) (hN : ∀ i, N < i → r i = 0) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * Matrix.trace (b i) =
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (a i) := by
  obtain ⟨s, hs⟩ := h
  have := altTrace_pow_eq_of_htpy ha hb s (fun i ↦ by rw [hs i, hcorr_self]) N hN 1
  simpa only [pow_one] using this

lemma Htpic.pow {a b : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (ha : C.IsEndo a)
    (hb : C.IsEndo b) (h : Htpic C C a b) (m : ℕ) :
    Htpic C C (fun i ↦ a i ^ m) fun i ↦ b i ^ m := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := pow_eq_add_htpy ha hb s (fun i ↦ by rw [hs i, hcorr_self]) m
  exact ⟨t, fun i ↦ by dsimp only; rw [ht i, hcorr_self]⟩

lemma HEquiv.conj_pow_htpic (K : HEquiv C D) {ψ : ∀ i, Matrix (Fin (r' i)) (Fin (r' i)) R}
    (hψ : D.IsEndo ψ) (m : ℕ) :
    Htpic C C (fun i ↦ (K.g i * (ψ i * K.f i)) ^ m) fun i ↦ K.g i * (ψ i ^ m * K.f i) := by
  have hX : IsHom C C fun i ↦ K.g i * (ψ i * K.f i) := (K.hf.comp hψ).comp K.hg
  induction m with
  | zero =>
    exact K.gf.congr (fun i ↦ (pow_zero _).symm) fun i ↦ by rw [pow_zero, Matrix.one_mul]
  | succ m ih =>
    have hψm : IsHom D D fun i ↦ ψ i ^ m := IsHom.endo_iff.mpr (hψ.pow m)
    have h1 := ih.comp_right hX
    have h2 := (K.fg.comp_left (hψm.comp K.hg)).comp_right (K.hf.comp hψ)
    exact (h1.congr (fun i ↦ (pow_succ _ _).symm) fun _ ↦ rfl).trans
      (h2.symm.congr (fun i ↦ by simp only [Matrix.mul_assoc])
        fun i ↦ by simp only [pow_succ, Matrix.mul_one, Matrix.mul_assoc])

lemma HEquiv.altTrace_conj_pow (K : HEquiv C D) {ψ : ∀ i, Matrix (Fin (r' i)) (Fin (r' i)) R}
    (hψ : D.IsEndo ψ) (N : ℕ) (hr : ∀ i, N < i → r i = 0) (hr' : ∀ i, N < i → r' i = 0)
    (m : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * Matrix.trace ((K.g i * (ψ i * K.f i)) ^ m) =
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (ψ i ^ m) := by
  have hX : C.IsEndo fun i ↦ K.g i * (ψ i * K.f i) := (K.hf.comp hψ).comp K.hg
  have hψm : IsHom D D fun i ↦ ψ i ^ m := IsHom.endo_iff.mpr (hψ.pow m)
  have hY : C.IsEndo fun i ↦ K.g i * (ψ i ^ m * K.f i) := (K.hf.comp hψm).comp K.hg
  refine Eq.trans (altTrace_eq_of_htpic (hX.pow m) hY (K.conj_pow_htpic hψ m) N hr).symm ?_
  have hcyc : ∀ i, Matrix.trace (K.g i * (ψ i ^ m * K.f i)) =
      Matrix.trace (ψ i ^ m * (K.f i * K.g i)) := fun i ↦ by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [hcyc]
  have hZ : D.IsEndo fun i ↦ ψ i ^ m * (K.f i * K.g i) := (K.hg.comp K.hf).comp hψm
  exact altTrace_eq_of_htpic (hψ.pow m) hZ
    ((K.fg.comp_left hψm).congr (fun i ↦ Matrix.mul_one _) fun _ ↦ rfl) N hr'

end Trace

variable {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ}

lemma Rectified.φ_htpic {Q : QuasiIsoSystem ℓ N} (Rc : Rectified Q) (ν : ℕ) :
    Htpic (Rc.S.C ν) (Rc.S.C ν) (Rc.S.φ ν)
      fun i ↦ (Rc.E ν).g i * (Q.φ ν i * (Rc.E ν).f i) := by
  have h1 := (Rc.E ν).gf.comp_right (IsHom.endo_iff.mpr (Rc.S.φ_endo ν))
  have h2 := (Rc.E_frob ν).comp_left (Rc.E ν).hg
  exact (h1.congr (fun i ↦ Matrix.one_mul _) fun i ↦ by simp only [Matrix.mul_assoc]).trans h2

theorem Rectified.altTrace_eq {Q : QuasiIsoSystem ℓ N} (Rc : Rectified Q) (ν m : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ZMod (ℓ ^ (ν + 1))) ^ i * Matrix.trace (Rc.S.φ ν i ^ m) =
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (Q.φ ν i ^ m) := by
  have hX : (Rc.S.C ν).IsEndo fun i ↦ (Rc.E ν).g i * (Q.φ ν i * (Rc.E ν).f i) :=
    ((Rc.E ν).hf.comp (IsHom.endo_iff.mpr (Q.φ_endo ν))).comp (Rc.E ν).hg
  rw [← (Rc.E ν).altTrace_conj_pow (Q.φ_endo ν) N Rc.r_eq_zero (Q.rk_eq_zero ν) m]
  exact altTrace_eq_of_htpic ((Rc.S.φ_endo ν).pow m) (hX.pow m)
    (Htpic.pow (Rc.S.φ_endo ν) hX (Rc.φ_htpic ν) m) N Rc.r_eq_zero |>.symm

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

def GlueTraceQI {n : ℕ} (M : QuasiIsoModel ℓ (geom f) (geomFrob p f) (2 * n)) : Prop :=
  ∀ m, 1 ≤ m → ∀ ν, ((pointCount p f m : ℕ) : ZMod (ℓ ^ (ν + 1))) =
    ∑ i ∈ Finset.range (2 * n + 1), (-1) ^ i * Matrix.trace (M.Q.φ ν i ^ m)

theorem glueTraceHtpy_of_glueTraceQI {n : ℕ} (M : QuasiIsoModel ℓ (geom f) (geomFrob p f) (2 * n))
    (Rc : Rectified M.Q) (hT : GlueTraceQI p f ℓ M) : GlueTraceHtpy p f ℓ (M.toHtpyModel Rc) := by
  intro m hm ν
  rw [hT m hm ν]
  exact (Rc.altTrace_eq ν m).symm

theorem quasiIsoModelHyp_of_htpyModelHyp (h : HtpyModelHyp p ℓ) : QuasiIsoModelHyp p ℓ := by
  intro k _ _ _ n X f hs hg hproj hℓ
  obtain ⟨M⟩ := h k n X f hs hg hproj hℓ
  exact ⟨quasiIsoModelOfHtpy M⟩

theorem htpyModelHyp_of_quasiIsoModelHyp (hmin : MinimalModelHyp ℓ) (h : QuasiIsoModelHyp p ℓ) :
    HtpyModelHyp p ℓ := by
  intro k _ _ _ n X f hs hg hproj hℓ
  obtain ⟨M⟩ := h k n X f hs hg hproj hℓ
  obtain ⟨Rc⟩ := htpySystem_of_quasiIsoSystem hmin M.Q
  exact ⟨M.toHtpyModel Rc⟩

theorem htpyModelHyp_iff_quasiIsoModelHyp (hmin : MinimalModelHyp ℓ) :
    HtpyModelHyp p ℓ ↔ QuasiIsoModelHyp p ℓ :=
  ⟨quasiIsoModelHyp_of_htpyModelHyp p ℓ, htpyModelHyp_of_quasiIsoModelHyp p ℓ hmin⟩

end Weil

end WeilConjectures.TraceFormula.Minimal


