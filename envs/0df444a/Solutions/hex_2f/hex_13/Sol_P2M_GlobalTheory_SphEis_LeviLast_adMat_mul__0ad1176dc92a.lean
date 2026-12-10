-- Prove2me | solution 1 for P2M_GlobalTheory_SphEis_LeviLast_adMat_mul__0ad1176dc92a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:39.149554+00:00
-- url     : https://prove2.me/submissions/18bd76bd-347e-4780-8092-aace1d250560

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsLv
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumns
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFrameCols
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquiv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.LeviLast
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.SphEis.LeviLast
theorem _root_.solution {a b c : ℕ} (A : Matrix (Fin a) (Fin b) E) (B : Matrix (Fin b) (Fin c) E) :
    adMat F (A * B) = adMat F A * adMat F B := Matrix.map_mul
end GlobalTheory.SphEis.LeviLast
