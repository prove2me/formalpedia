-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_eq_lineSum_add_midSum_add_bigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:32.917201+00:00
-- url     : https://prove2.me/submissions/6c6ad883-d456-49b1-a386-ccb63ba0d4a8

import Mathlib
import Definitions.hex_cd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_7d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBoundStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4b.hex_5b.Thm_GlobalTheory_EisCT_eis_eq_three_sums
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ) (Eis : ℂ → GAd σ J → ℂ), HidaSetting σ J X Y L a h → IsSerG σ J (col0 X) h Eis →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ g,
    Eis s g = GlobalTheory.EisCT.lineSum σ J (col0 X) T h s g + GlobalTheory.EisCT.midSum σ J (col0 X) T h s g +
      GlobalTheory.EisCT.bigSum σ J (col0 X) T h s g := by
  first | exact @GlobalTheory.EisCT.eis_eq_three_sums | exact GlobalTheory.EisCT.eis_eq_three_sums | (intros; apply GlobalTheory.EisCT.eis_eq_three_sums <;> assumption)
end _root_.GlobalTheory.T
