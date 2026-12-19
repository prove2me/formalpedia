-- Prove2me | Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
-- name    : CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:05.412025+00:00
-- url     : https://prove2.me/theorems/7d7e7219-e436-57b1-9b6a-4d7406ed4836
-- title:
--   CVQKD Gaussian definitions for Parallel / SourceReplacement / Regrouping (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.SourceReplacement.Regrouping` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_SourceReplacement_Regrouping` with the additional declarations required specifically by the Gaussian-modulation proof. Full occupation regrouping and the action of an arbitrary bounded block map on the transmitted subsystem. No finite occupation projection is used. Specifically, it provides `abEveSplit_optical_product`, `opticalCoeff_packAB`, `packAB`, `recordAmplitude_eq_pack` (4 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.SourceReplacement.Regrouping` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/SourceReplacement/Regrouping.lean#L26-L136

import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Full occupation regrouping and the action of an arbitrary bounded block map
on the transmitted subsystem. No finite occupation projection is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Components CVQKD.TraceClass

def packAB (n : ℕ) (α β : Outcome n) : Amplitudes (ABModes n) :=
  renameAmplitude (abModeEquiv n) (sumAmplitude α β)

theorem opticalCoeff_packAB (n : ℕ) (α β : Outcome n) (a b : Occupation (Fin n)) :
    opticalCoeff (packAB n α β) (abOccupationPair n (a,b)) =
      opticalCoeff α a * opticalCoeff β b := by
  change opticalCoeff (renameAmplitude (abModeEquiv n) (sumAmplitude α β))
    (Finsupp.equivMapDomain (abModeEquiv n) (a.sumElim b)) = _
  rw [opticalCoeff_renameAmplitude, opticalCoeff_sumAmplitude]

theorem recordAmplitude_eq_pack (n : ℕ) (x y : Outcome n) :
    recordAmplitude n x y = packAB n x (conjugateRecord n y) := by
  ext ⟨r,i⟩
  fin_cases i <;> rfl

section Eve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem abEveSplit_optical_product (n : ℕ) (α β : Outcome n) (e : E) :
    abEveSplit n (eveProduct (opticalCoherent (packAB n α β)) e) =
      eveProduct (opticalCoherent α) (eveProduct (opticalCoherent β) e) := by
  ext a b
  simp only [abEveSplit_apply, eveProduct_apply, opticalCoherent_apply,
    opticalCoeff_packAB, lp.coeFn_smul, Pi.smul_apply, smul_smul]

end Eve

end CVQKD.Parallel.SourceReplacement


