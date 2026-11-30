-- Prove2me | Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:33:52.881857+00:00
-- url     : https://prove2.me/theorems/294e235a-a298-5afe-b464-88de94427b23
-- title:
--   Longest Element Transpose
-- statement:
--   Definitions and structural lemmas for Longest Element Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
namespace PI.UnitaryGroupMassFormula.HwConjInf
section
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
def W0 (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R := (Fin.revPerm.toPEquiv).toMatrix
theorem longest_element_conj {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    W0 R n * M * W0 R n = M.submatrix Fin.rev Fin.rev := by
  rw [W0, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j; simp
theorem longest_element_mul_self {R : Type} [CommRing R] : W0 R n * W0 R n = 1 := by
  have h := longest_element_conj (R := R) (n := n) 1
  rw [Matrix.mul_one] at h
  rw [h]; exact Matrix.submatrix_one_equiv Fin.revPerm
def w0L : GL (Fin n) L := ⟨W0 L n, W0 L n, longest_element_mul_self, longest_element_mul_self⟩
theorem conjAL_incl (x : L) : conjAL L (Algebra.TensorProduct.includeLeftRingHom x) =
    Algebra.TensorProduct.includeLeftRingHom ((IsCMField.complexConj L : L →+* L) x) := by
  simp [conjAL, Algebra.TensorProduct.map_tmul]
theorem map_mem_GA (g : GL (Fin n) L) (hg : g ∈ GQ0 L n) :
    Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) g ∈ GA L n := by
  change (g.val.map _) * conjT (conjAL L) (g.val.map _) = 1
  have hg' : g.val * conjT _ g.val = 1 := hg
  have : conjT (conjAL L) (g.val.map (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L)) =
      (conjT (IsCMField.complexConj L : L →+* L) g.val).map Algebra.TensorProduct.includeLeftRingHom := by
    ext i j; simp only [conjT, Matrix.transpose_apply, Matrix.map_apply]; exact conjAL_incl _
  rw [this, ← Matrix.map_mul, hg', Matrix.map_one _ (map_zero _) (map_one _)]
def toGQ (g : GL (Fin n) L) (hg : g ∈ GQ0 L n) : GQ L n :=
  ⟨⟨_, map_mem_GA g hg⟩, ⟨g, hg, rfl⟩⟩
end
end PI.UnitaryGroupMassFormula.HwConjInf


