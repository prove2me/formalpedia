-- Prove2me | solution 1 for GlobalTheory.VolAt.ClosureLat.exists_pow_smul_mem_homLat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:09:59.630035+00:00
-- url     : https://prove2.me/submissions/07c254b7-b518-4697-aa34-adcfc94d2f40

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
import Theorems.hex_68.hex_ca.Thm_GlobalTheory_VolAt_ClosureLat_exists_pow_smul_matrix
import Theorems.hex_61.hex_20.Thm_GlobalTheory_VolAt_ClosureLat_mem_colSpan_iff_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
open GlobalTheory.VolAt.ClosureLat
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq]
theorem solution {ϖ : W} (hp : Irreducible ϖ) {k k' : ℕ}
    (a : Matrix (Fin k) (Fin k) Qq) (b : Matrix (Fin k') (Fin k') Qq) (hb : IsUnit b.det) :
    ∃ N : ℕ, ∀ M : Matrix (Fin k') (Fin k) W,
      algebraMap W Qq (ϖ ^ N) • M.map (algebraMap W Qq) ∈ homLat W (colSpan W a) (colSpan W b) := by
  obtain ⟨e₁, B, hB⟩ := exists_pow_smul_matrix (W := W) hp b⁻¹
  obtain ⟨e₂, A, hA⟩ := exists_pow_smul_matrix (W := W) hp a
  refine ⟨e₁ + e₂, fun M z hz => ?_⟩
  obtain ⟨v, rfl⟩ := (mem_colSpan_iff_mulVec (W := W) a z).1 hz
  refine (mem_colSpan_iff_mulVec (W := W) b _).2 ⟨(B * M * A) *ᵥ v, ?_⟩
  have h1 : (fun i => algebraMap W Qq (((B * M * A) *ᵥ v) i)) =
      (B.map (algebraMap W Qq) * M.map (algebraMap W Qq) * A.map (algebraMap W Qq)) *ᵥ
        (fun i => algebraMap W Qq (v i)) := by
    ext i
    rw [RingHom.map_mulVec, Matrix.map_mul, Matrix.map_mul]
    rfl
  have hbb : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b hb
  rw [h1, ← hB, ← hA]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hbb, Matrix.one_mul, pow_add, map_mul, smul_smul]
  rw [mul_comm (algebraMap W Qq (ϖ ^ e₁))]
