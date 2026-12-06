-- Prove2me | Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:58:49.119732+00:00
-- url     : https://prove2.me/theorems/4ef54814-1841-5dbf-8a23-c3a79cab16b9
-- title:
--   Restricted Lattice Self Dual
-- statement:
--   Definitions and structural lemmas for Restricted Lattice Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5e.hex_4b.Thm_P2M_GlobalTheory_EisRestrict___injective_acd7a5853a51
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.EisRestrictDual
section Local
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E)
end Local
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Lat
end GlobalTheory.EisRestrictDual
namespace GlobalTheory.EisRestrictDual
section Glob
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
end Glob
end GlobalTheory.EisRestrictDual
namespace GlobalTheory.EisRestrictDual
open GlobalTheory.EisMidHt (firstColumn)
section Frame
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
def projOrthogonal : (Fin n → E) →ₗ[E] (Fin n → E) :=
  LinearMap.id - (hRight σ J (firstColumn Y)).smulRight (firstColumn X) - (hRight σ J (firstColumn X)).smulRight (firstColumn Y)
def lInv : (Fin n → E) →ₗ[E] (Fin (dim σ J X Y) → E) :=
  (LinearMap.exists_leftInverse_of_injective (ι σ J X Y) (LinearMap.ker_eq_bot.2 (ι_injective σ J X Y))).choose
def T : Matrix (Fin (dim σ J X Y)) (Fin n) E := LinearMap.toMatrix' ((lInv σ J X Y).comp (projOrthogonal σ J X Y))
variable {σ J X Y}
section Witt
variable (hxx : hE σ J (firstColumn X) (firstColumn X) = 0) (hyy : hE σ J (firstColumn Y) (firstColumn Y) = 0)
  (hxy : hE σ J (firstColumn X) (firstColumn Y) = 1) (hyx : hE σ J (firstColumn Y) (firstColumn X) = 1)
include hxx hyy hxy hyx
end Witt
end Frame
end GlobalTheory.EisRestrictDual
namespace GlobalTheory.EisRestrictDual
open GlobalTheory.EisMidHt (firstColumn)
end GlobalTheory.EisRestrictDual


