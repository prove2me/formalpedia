-- Prove2me | Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:55:21.316214+00:00
-- url     : https://prove2.me/theorems/7627c813-20df-543b-b1b1-2826ec8b7865
-- title:
--   Vertex Degree Indices — Theorem 2.5 development
-- statement:
--   Selected constructions and results for vertex degree indices, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   The zero exponent is none; some n represents the positive exponent n+1.
--
--   The nonnegative distinguished-coordinate degrees are exactly a natural
--   exponent together with the remaining integer multidegree.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_VertexDegreeIndices.lean, selected declarations in lines 25–68; source SHA-256 bcb15bf8d69fb228343ff96c19c3bf399c605ff6e609739f28ade06a6172f192; exact-source certificate Sapelo2 job 50985839.

import Mathlib
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Definitions.hex_3d.hex_dd.Def_LPCA
import Definitions.hex_14.hex_fb.Def_LPCA_Proofs_BassLyubeznik_SignedCore_Common_Defs
import Definitions.hex_8c.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_dd_sum_Defs
import Definitions.hex_40.hex_e0.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_insert_Defs
import Definitions.hex_cb.hex_d3.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_mul_self_Defs
import Definitions.hex_bd.hex_d2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_exists_insert_of_inc_ne_zero_Defs
import Definitions.hex_97.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_hc_inc_sum_Defs
import Definitions.hex_60.hex_23.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_eq_zero_Defs
import Definitions.hex_90.hex_fe.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_inc_sum_Defs
import Definitions.hex_86.hex_e4.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_insert_Defs
import Definitions.hex_a5.hex_50.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_sdiff_Defs
import Definitions.hex_62.hex_49.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_erase_self_Defs
import Definitions.hex_3e.hex_4c.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_gt_Defs
import Definitions.hex_3c.hex_a2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_lt_Defs
import Definitions.hex_68.hex_73.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_sdiff_add_Defs
import Definitions.hex_19.hex_9f.Def_LPCA_Solutions_LPCA_CechComplex_Defs
import Definitions.hex_0e.hex_17.Def_LPCA_Solutions_LPCA_CechComplex_MinusOne20261025_Defs
import Definitions.hex_a0.hex_ae.Def_LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_ce.hex_0c.Def_LPCA_Solutions_LPCA_CechDifferential_MinusOne20261025_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_5e.hex_9b.Def_LPCA_Solutions_LPCA_CechSquareZero_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_0a.hex_cd.Def_LPCA_Solutions_LPCA_CechTerms_MinusOne20261025_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_bd.hex_fd.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixOne20261024_Defs
import Definitions.hex_e2.hex_9f.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixTwo20261211_Defs
import Definitions.hex_71.hex_56.Def_LPCA_Solutions_LPCA_CechVariableNaturality_Defs
import Definitions.hex_bc.hex_ae.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixOne20261024_Defs
import Definitions.hex_0f.hex_74.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixTwo20261211_Defs
import Definitions.hex_bb.hex_73.Def_LPCA_Solutions_LPCA_ComplementCech_Defs
import Definitions.hex_b1.hex_1b.Def_LPCA_Solutions_LPCA_ComplementCech_SixOne20261024_Defs
import Definitions.hex_e9.hex_da.Def_LPCA_Solutions_LPCA_ComplementLocalizations_SixOne20261024_Defs
import Definitions.hex_96.hex_c2.Def_LPCA_Solutions_LPCA_ComplementNaturality_SixOne20261024_Defs
import Definitions.hex_6c.hex_7c.Def_LPCA_Solutions_LPCA_ComplementRings_Defs
import Definitions.hex_db.hex_29.Def_LPCA_Solutions_LPCA_ComplementRings_SixOne20261024_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs

set_option autoImplicit false

namespace LPCA

universe u

variable {V : Type u} [DecidableEq V]







theorem extendVertexDegree_recover (i : V) (a : V → ℤ) :
    extendVertexDegree i (a i) (a ∘ complementEmbedding i) = a :=
  (Equiv.funSplitAt i ℤ).symm_apply_apply a

/-- The nonnegative distinguished-coordinate degrees are exactly a natural
exponent together with the remaining integer multidegree. -/
def nonnegativeVertexDegreeEquiv (i : V) :
    {a : V → ℤ // 0 ≤ a i} ≃ ℕ × ({v : V // v ≠ i} → ℤ) where
  toFun a := ((a.1 i).toNat, a.1 ∘ complementEmbedding i)
  invFun p := ⟨extendVertexDegree i (p.1 : ℤ) p.2, by simp⟩
  left_inv a := by
    apply Subtype.ext
    change extendVertexDegree i ((a.1 i).toNat : ℤ) (a.1 ∘ complementEmbedding i) = a.1
    have hc : ((a.1 i).toNat : ℤ) = a.1 i := by omega
    rw [hc, extendVertexDegree_recover]
  right_inv p := by
    rcases p with ⟨n, b⟩
    simp

/-- The zero exponent is none; some n represents the positive exponent n+1. -/
def exponentOptionEquiv : ℕ ≃ Option ℕ where
  toFun n := match n with | 0 => none | n + 1 => some n
  invFun o := match o with | none => 0 | some n => n + 1
  left_inv n := by cases n <;> rfl
  right_inv o := by cases o <;> rfl

def vertexDegreeIndexEquiv (i : V) :
    {a : V → ℤ // 0 ≤ a i} ≃ Option ℕ × ({v : V // v ≠ i} → ℤ) :=
  (nonnegativeVertexDegreeEquiv i).trans
    (Equiv.prodCongr exponentOptionEquiv (Equiv.refl _))

def vertexDegreeSigmaEquiv (i : V) :
    {a : V → ℤ // 0 ≤ a i} ≃ Σ _ : Option ℕ, ({v : V // v ≠ i} → ℤ) :=
  (vertexDegreeIndexEquiv i).trans (Equiv.sigmaEquivProd _ _).symm

def vertexExponent : Option ℕ → ℤ
  | none => 0
  | some n => (n : ℤ) + 1

theorem vertexDegreeSigmaEquiv_symm (i : V) (o : Option ℕ)
    (b : {v : V // v ≠ i} → ℤ) :
    ((vertexDegreeSigmaEquiv i).symm ⟨o, b⟩).1 =
      extendVertexDegree i (vertexExponent o) b := by
  cases o <;> rfl

end LPCA


