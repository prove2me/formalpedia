-- Prove2me | solution 1 for GlobalTheory.CuspScale.ratPts_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:08.939846+00:00
-- url     : https://prove2.me/submissions/2e4cd9d9-2b5a-4c68-bdb3-b23911628964

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_22.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalScaleHermitianForm
import Theorems.hex_3d.hex_60.Thm_GlobalTheory_CuspScale_hfin_smul
import Theorems.hex_e5.hex_c3.Thm_GlobalTheory_CuspScale_toJ_val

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.CuspScale
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.CuspScale
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) {k : E} (hk : k ≠ 0) (g : GAd σ (k • J)) :
    g ∈ ratPts σ (k • J) ↔ toJ J hk g ∈ ratPts σ J := by
  change g.1 ∈ HFin (AF F) σ (k • J) ↔ (toJ J hk g).1 ∈ HFin (AF F) σ J
  rw [hfin_smul (AF F) J hk, toJ_val]
end GlobalTheory.CuspScale
