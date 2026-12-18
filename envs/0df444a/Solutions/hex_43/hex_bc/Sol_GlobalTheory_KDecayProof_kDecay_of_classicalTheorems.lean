-- Prove2me | solution 1 for GlobalTheory.KDecayProof.kDecay_of_classicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:23:33.112813+00:00
-- url     : https://prove2.me/submissions/15ef0476-216c-4a10-9e50-9465eb21cfd8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Theorems.hex_5d.hex_9e.Thm_GlobalTheory_KDecayProof_kDecay_of_parts
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_49.hex_5a.Thm_GlobalTheory_T_schwartz_orbit_decay
import Theorems.hex_72.hex_f4.Thm_GlobalTheory_T_theta_basic_properties
import Theorems.hex_ae.hex_73.Thm_GlobalTheory_T_weil_convergence_of_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal TensorProduct Matrix
open NumberField MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.ThK
open GlobalTheory GlobalTheory.KDecayProof
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.KDecayProof
theorem _root_.solution (hP : KP) : KDecay :=
  kDecay_of_parts hP.siegelSetUnitary (GlobalTheory.T.theta_basic_properties hP.base) (GlobalTheory.T.weil_convergence_of_kernel hP) (GlobalTheory.T.schwartz_orbit_decay hP)
end GlobalTheory.KDecayProof
