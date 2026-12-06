-- Prove2me | solution 1 for GlobalTheory.AdelicLocalPoint.localComponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:25:20.328594+00:00
-- url     : https://prove2.me/submissions/04eea41b-859a-48c3-ae21-2a54e2420b3c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_43.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximation
import Theorems.hex_53.hex_ee.Thm_GlobalTheory_AdelicLocalPoint_mat_atV
import Theorems.hex_fd.hex_0b.Thm_GlobalTheory_AdelicLocalPoint_smul_eq_alg
import Theorems.hex_4d.hex_0a.Thm_GlobalTheory_AdelicLocalPoint_cut_sub_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdelicLocalPoint
namespace GlobalTheory.AdelicLocalPoint
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (d : ℕ) (W : Spc F E d) (hf : UA σ W.J), ∃ h : Pl F → UA σ W.J, ∀ v, h v ∈ UAt σ W (evFin F v) ∧
      ∀ u : AF F, At (evFin F v) u → u • mat (h v) = u • mat hf := by
  intro F E _ _ _ _ _ σ d W hf
  refine ⟨fun v => atV v hf, fun v => ⟨?_, ?_⟩⟩
  · intro w hw
    rw [mat_atV, cut_sub_one, smul_eq_alg, smul_smul, idem, ← map_mul, mul_comm, liftV_one_mul_eq, hw, map_zero,
      map_zero, zero_smul]
  · intro u hu
    have h1 : evFin F v (1 - GlobalTheory.LatVac.liftV v 1) = 0 := by
      rw [map_sub, map_one, GlobalTheory.LatVac.evFin_liftV, sub_self]
    have h2 : (1 - GlobalTheory.LatVac.liftV v 1) * u = 0 := hu _ h1
    have h3 : u * GlobalTheory.LatVac.liftV v 1 = u := by linear_combination -h2
    have h4 : u * (1 - GlobalTheory.LatVac.liftV v 1) = 0 := by linear_combination h2
    rw [mat_atV, smul_eq_alg, smul_eq_alg u (mat hf), cut, smul_add, smul_smul, smul_smul, idem, ← map_mul, h3,
      ← map_one (algebraMap (AF F) (AE F E)), ← map_sub, ← map_mul, h4, map_zero, zero_smul, add_zero]
end GlobalTheory.AdelicLocalPoint
