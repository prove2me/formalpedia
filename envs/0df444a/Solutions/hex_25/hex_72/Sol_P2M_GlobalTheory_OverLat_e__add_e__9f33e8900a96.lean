-- Prove2me | solution 1 for P2M_GlobalTheory_OverLat_e__add_e__9f33e8900a96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:36.60208+00:00
-- url     : https://prove2.me/submissions/304a5791-f253-45f1-a035-2b70cce0ad13

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Theorems.hex_78.hex_66.Thm_P2M_GlobalTheory_OverLat_prP_e__0356cc09f39e
import Theorems.hex_f4.hex_71.Thm_P2M_GlobalTheory_OverLat_prPbar_e__a4d15927564b
import Theorems.hex_ce.hex_a0.Thm_P2M_GlobalTheory_OverLat_prP_e__1578cb4f5367
import Theorems.hex_e0.hex_e6.Thm_P2M_GlobalTheory_OverLat_prPbar_e__81e2a32f7de2
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_OverLat_vec_ext
import Theorems.hex_09.hex_3f.Thm_GlobalTheory_OverLat_map_smul_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
  {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
namespace GlobalTheory.OverLat
theorem _root_.solution (hs : IsSplitting σ v s) (x : Fin k → E ⊗[F] v.adicCompletion F) :
    e₁ hs • x + e₂ hs • x = x :=
  vec_ext s (fun i => by rw [Pi.add_apply, map_add, map_smul_vec, map_smul_vec, prP_e₁, prP_e₂]; ring)
    (fun i => by rw [Pi.add_apply, map_add, map_smul_vec, map_smul_vec, prPbar_e₁, prPbar_e₂]; ring)
end GlobalTheory.OverLat
