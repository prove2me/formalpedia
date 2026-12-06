-- Prove2me | Definitions.hex_f3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixPreservesLatticeMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixPreservesLatticeMultiple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:46.060985+00:00
-- url     : https://prove2.me/theorems/f3aaddd6-e69d-52c8-afca-80b2c6927f9d
-- title:
--   Local Matrix Preserves Lattice Multiple
-- statement:
--   Definitions and structural lemmas for Local Matrix Preserves Lattice Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixPreservesLatticeMultiple.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
namespace GlobalTheory.SphLineComm.Bound
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.SphLineComm.Bound
end
noncomputable section
namespace GlobalTheory.SphLineComm.Bound
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def satHat {d : ℕ} (W : Spc F E d) : AddSubgroup (Fin d → AE F E) where
  carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ n • y ∈ latHat W}
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro y z ⟨n1, h1, hy⟩ ⟨n2, h2, hz⟩
    refine ⟨n1 * n2, mul_ne_zero h1 h2, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact (latHat W).nsmul_mem hy n2
    · rw [mul_smul]; exact (latHat W).nsmul_mem hz n1
  neg_mem' := by
    rintro y ⟨n, h, hy⟩
    exact ⟨n, h, by rw [smul_neg]; exact neg_mem hy⟩
def atV (v : Pl F) (c : Fv F v) : AF F := LinearMap.inr F (Ainf F) (Af F) (singleFin v c)
end GlobalTheory.SphLineComm.Bound
end
noncomputable section
namespace GlobalTheory.SphLineComm.Bound
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.SphLineComm.Bound
end


