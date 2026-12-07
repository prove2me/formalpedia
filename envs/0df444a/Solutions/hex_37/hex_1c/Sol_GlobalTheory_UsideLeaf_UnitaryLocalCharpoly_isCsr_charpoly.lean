-- Prove2me | solution 1 for GlobalTheory.UsideLeaf.UnitaryLocalCharpoly.isCsr_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:13:39.423896+00:00
-- url     : https://prove2.me/submissions/46bb7dfd-17ee-47a1-9aa4-a8183d3e6d52

import Mathlib
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_9e.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_IntegralUnitaryConjugacyLattice
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_CharpolyDvdOfAevalEqZero
import Definitions.hex_9d.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ExistsPolyOfCommute
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_3a.Thm_GlobalTheory_UTr_IsCyc_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.UsideLeaf GlobalTheory.UsideLeaf.UnitaryLocalCharpoly
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.UsideLeaf.UnitaryLocalCharpoly
theorem _root_.solution {R : Type} [CommRing R] (s : R →+* R) {n : ℕ} (M J Ji : Matrix (Fin n) (Fin n) R)
    (hJ : Ji * J = 1) (hM : cT s M * J * M = J) : GlobalTheory.UTr.IsCsr s M.charpoly := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hJ' : J * Ji = 1 := mul_eq_one_comm.1 hJ
  let u : (Matrix (Fin n) (Fin n) R)ˣ := ⟨Ji, J, hJ, hJ'⟩
  set N := Ji * cT s M * J with hNdef
  have hNM : N * M = 1 := by
    rw [hNdef, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT s M), hM, hJ]
  have hdeg : M.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdegN : N.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hNc : N.charpoly = (cT s M).charpoly := by
    have := Matrix.charpoly_units_conj u (cT s M)
    rw [← Matrix.coe_units_inv] at this
    exact this
  have hmap : M.charpoly.map s = N.charpoly := by
    rw [hNc, ← Matrix.charpoly_map, ← Matrix.charpoly_transpose]; rfl
  have hrev : (M.charpoly.map s).reflect n = N.charpolyRev := by
    rw [hmap, ← Matrix.reverse_charpoly, Polynomial.reverse, hdegN]
  have hdetN : N.det * M.det = 1 := by rw [← Matrix.det_mul, hNM, Matrix.det_one]
  have hNd : N.det = s M.det := by
    have h1 : N.det = (cT s M).det := by
      rw [hNdef, Matrix.det_mul, Matrix.det_mul, mul_comm (Ji.det), mul_assoc, ← Matrix.det_mul, hJ,
        Matrix.det_one, mul_one]
    rw [h1, cT, Matrix.det_transpose, RingHom.map_det]; rfl
  have h0 : M.charpoly.coeff 0 = (-1) ^ n * M.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  have hs0 : s (M.charpoly.coeff 0) = (-1) ^ n * N.det := by
    rw [h0, map_mul, map_pow, map_neg, map_one, hNd]
  refine ⟨Matrix.charpoly_monic M, ?_⟩
  rw [hdeg, hrev, Matrix.charpolyRev, hs0]
  have hA : (1 - (X : R[X]) • N.map C) * M.map C = -charmatrix M := by
    rw [sub_mul, one_mul, smul_mul_assoc, ← Matrix.map_mul, hNM, Matrix.map_one _ (map_zero C) (map_one C),
      charmatrix, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply, neg_sub]; rfl
  have e1 : (1 - (X : R[X]) • N.map C).det * C M.det = (-1) ^ n * M.charpoly := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.det_mul, hA, Matrix.det_neg, Fintype.card_fin]; rfl
  have e2 : C N.det * C M.det = (1 : R[X]) := by rw [← C_mul, hdetN, C_1]
  rw [C_mul, C_pow, C_neg, C_1]
  linear_combination (-C N.det) * e1 + (1 - (X : R[X]) • N.map C).det * e2
end GlobalTheory.UsideLeaf.UnitaryLocalCharpoly
