-- Prove2me | Definitions.hex_0d.hex_91.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_VertexComplementAction_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:53:22.477012+00:00
-- url     : https://prove2.me/theorems/0d9193fb-f168-58a3-9696-75ca753b1008
-- title:
--   Vertex Complement Action — Theorem 2.5 development
-- statement:
--   Selected constructions and results for vertex complement action, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). Of its declarations, the headline proofs use positiveDegreeComplementCechCohomologyIso_variable, positiveDegreeComplementCechComplexIso_variable, zeroDegreeComplementCechCohomologyIso_variable, zeroDegreeComplementCechComplexIso_variable; the others (positiveDegreeComplementCechCohomologyIso_variable_assoc, positiveDegreeComplementCechComplexIso_variable_assoc, zeroDegreeComplementCechCohomologyIso_variable_assoc, zeroDegreeComplementCechComplexIso_variable_assoc) are supplementary and are not used in the proofs of the two headline theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_VertexComplementAction.lean, selected declarations in lines 29–112; source SHA-256 3cedd8c43650112927d338668b08bb195ab3eb942fbb5ed18be7c5d2d41f597e; exact-source certificate Sapelo2 job 50985839.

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
import Definitions.hex_65.hex_4b.Def_LPCA_Solutions_LPCA_ComplementCechVariables_SixOne20261024_Defs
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
import Definitions.hex_9d.hex_d5.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixOne20261024_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]



@[reassoc] theorem zeroDegreeComplementCechComplexIso_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (a b : V → ℤ)
    (j : {v : V // v ≠ i}) (ha : a i = 0) (hb : b i = 0)
    (hab : ∀ v, b v = a v + if v = j.1 then 1 else 0) :
    localizedCechVariableMap k rank K (vertexSupport i) a b j.1 hab ≫
        (zeroDegreeComplementCechComplexIso k rank K i b hb).hom =
      (zeroDegreeComplementCechComplexIso k rank K i a ha).hom ≫
        localizedCechVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ
          (a ∘ complementEmbedding i) (b ∘ complementEmbedding i) j
          (increment_restrict (complementEmbedding i) a b j hab) := by
  have hs := zeroDegreeCechComplexIso_variable k rank K i (vertexSupport i)
    a b j.1 hab (vertex_not_mem_support i) ha hb
  have hr := restrictionCechComplexIso_variable k rank (deletion K i)
    (complementEmbedding i) (deletion_faces_in_complement K i) Finset.univ a b j
    (zero_outside_complement i a ha) (zero_outside_complement i b hb) hab
  simp only [zeroDegreeComplementCechComplexIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hs]
  erw [hr]

@[reassoc] theorem positiveDegreeComplementCechComplexIso_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (a b : V → ℤ)
    (j : {v : V // v ≠ i}) (ha : 0 < a i) (hb : 0 < b i)
    (hab : ∀ v, b v = a v + if v = j.1 then 1 else 0) :
    localizedCechVariableMap k rank K (vertexSupport i) a b j.1 hab ≫
        (positiveDegreeComplementCechComplexIso k rank K i b hb).hom =
      (positiveDegreeComplementCechComplexIso k rank K i a ha).hom ≫
        localizedCechVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ
          (a ∘ complementEmbedding i) (b ∘ complementEmbedding i) j
          (increment_restrict (complementEmbedding i) a b j hab) := by
  let a0 := Function.update a i 0
  let b0 := Function.update b i 0
  have hu := increment_update a b i j.1 j.2 hab
  have hs := positiveDegreeCechComplexIso_variable k rank K i (vertexSupport i)
    a b j.1 j.2 hab (vertex_not_mem_support i) ha hb
  have hr := restrictionCechComplexIso_variable k rank (link K {i})
    (complementEmbedding i) (link_faces_in_complement K i) Finset.univ a0 b0 j
    (zero_outside_complement i a0 (by simp [a0]))
    (zero_outside_complement i b0 (by simp [b0])) hu
  have ht := localizedCechVariableMap_transport k ((complementEmbedding i).trans rank)
    (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ
    (a0 ∘ complementEmbedding i) (b0 ∘ complementEmbedding i)
    (a ∘ complementEmbedding i) (b ∘ complementEmbedding i) j
    (update_restrict_complement i a) (update_restrict_complement i b)
    (increment_restrict (complementEmbedding i) a0 b0 j hu)
    (increment_restrict (complementEmbedding i) a b j hab)
  simp only [positiveDegreeComplementCechComplexIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hs]
  erw [reassoc_of% hr, ht]

@[reassoc] theorem zeroDegreeComplementCechCohomologyIso_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (a b : V → ℤ)
    (j : {v : V // v ≠ i}) (q : ℕ) (ha : a i = 0) (hb : b i = 0)
    (hab : ∀ v, b v = a v + if v = j.1 then 1 else 0) :
    localizedCechCohomologyVariableMap k rank K (vertexSupport i) a b j.1 q hab ≫
        (zeroDegreeComplementCechCohomologyIso k rank K i b q hb).hom =
      (zeroDegreeComplementCechCohomologyIso k rank K i a q ha).hom ≫
        localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ
          (a ∘ complementEmbedding i) (b ∘ complementEmbedding i) j q
          (increment_restrict (complementEmbedding i) a b j hab) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _ =
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _ ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _
  rw [← Functor.map_comp, ← Functor.map_comp, zeroDegreeComplementCechComplexIso_variable]

@[reassoc] theorem positiveDegreeComplementCechCohomologyIso_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (a b : V → ℤ)
    (j : {v : V // v ≠ i}) (q : ℕ) (ha : 0 < a i) (hb : 0 < b i)
    (hab : ∀ v, b v = a v + if v = j.1 then 1 else 0) :
    localizedCechCohomologyVariableMap k rank K (vertexSupport i) a b j.1 q hab ≫
        (positiveDegreeComplementCechCohomologyIso k rank K i b q hb).hom =
      (positiveDegreeComplementCechCohomologyIso k rank K i a q ha).hom ≫
        localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ
          (a ∘ complementEmbedding i) (b ∘ complementEmbedding i) j q
          (increment_restrict (complementEmbedding i) a b j hab) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _ =
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _ ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).map _
  rw [← Functor.map_comp, ← Functor.map_comp, positiveDegreeComplementCechComplexIso_variable]

end LPCA


