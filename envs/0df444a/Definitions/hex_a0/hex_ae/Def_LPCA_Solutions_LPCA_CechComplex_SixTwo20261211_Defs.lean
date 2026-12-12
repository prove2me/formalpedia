-- Prove2me | Definitions.hex_a0.hex_ae.Def_LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:49:06.281707+00:00
-- url     : https://prove2.me/theorems/a0aef8ae-c30b-57b0-bd3b-180f4601c11d
-- title:
--   Čech Complex — Theorem 2.5 and 6.2 development
-- statement:
--   Selected constructions and results for Čech complex, part of the development underlying the vertex-prime (Theorem 2.5) and coordinate-prime (Theorem 6.2) structure theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_CechComplex.lean, selected declarations in lines 70–112; source SHA-256 c4507c811dadad21ddcde9a68723e7a1508c377d36bdc9fd89b44bb6566b577f; exact-source certificate Sapelo2 job 50985839.

import Mathlib
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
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
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_ce.hex_0c.Def_LPCA_Solutions_LPCA_CechDifferential_MinusOne20261025_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_5e.hex_9b.Def_LPCA_Solutions_LPCA_CechSquareZero_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_0a.hex_cd.Def_LPCA_Solutions_LPCA_CechTerms_MinusOne20261025_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs

set_option autoImplicit false

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

attribute [local instance 2000] localizedTermAddCommGroup localizedTermModule









theorem negativeDegreeCechComplex_isZero
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (T : Finset V) (a : V → ℤ)
    (hT : i ∉ T) (ha : a i < 0) :
    IsZero (localizedCechComplex k rank K T a) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro p
  haveI : Subsingleton ((localizedCechComplex k rank K T a).X p) :=
    negativeDegreeActualTerm_subsingleton k K i T a p hT ha
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  exact Subsingleton.elim _ _







theorem negativeDegreeCechCohomology_isZero
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (T : Finset V) (a : V → ℤ) (q : ℕ)
    (hT : i ∉ T) (ha : a i < 0) :
    IsZero (localizedCechCohomology k rank K T a q) :=
  Functor.map_isZero
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q)
    (negativeDegreeCechComplex_isZero k rank K i T a hT ha)

end LPCA


