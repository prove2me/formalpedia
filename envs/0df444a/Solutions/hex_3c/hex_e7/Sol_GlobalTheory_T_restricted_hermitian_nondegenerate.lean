-- Prove2me | solution 1 for GlobalTheory.T.restricted_hermitian_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:03:35.380978+00:00
-- url     : https://prove2.me/submissions/60d96992-1f9c-4c25-bb7e-a211af1977fe

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedHermitianNondegenerate
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedHermitianNondegenerateStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_91.hex_f0.Thm_GlobalTheory_EisRestrict_isHermND_restrictedForm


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    IsHermND σ (J0 σ J X Y) := by
  first | exact @GlobalTheory.EisRestrict.isHermND_restrictedForm | exact GlobalTheory.EisRestrict.isHermND_restrictedForm | (intros; apply GlobalTheory.EisRestrict.isHermND_restrictedForm <;> assumption)
end _root_.GlobalTheory.T
