-- Prove2me | solution 1 for GlobalTheory.OrbFinP.finConj_res_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:02.462913+00:00
-- url     : https://prove2.me/submissions/fa379b91-0160-4876-9b13-9f91172ffdfe

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
import Theorems.hex_70.hex_dd.Thm_GlobalTheory_OrbFinP_finConj_pi
import Theorems.hex_14.hex_05.Thm_GlobalTheory_OrbFinP_finConj_map
import Theorems.hex_a7.hex_db.Thm_GlobalTheory_OrbFinP_finConj_field
import Theorems.hex_77.hex_f6.Thm_GlobalTheory_OrbFinP_glPi_mem_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_05.Thm_GlobalTheory_LKLoc_isCompact_Kint
import Theorems.hex_39.hex_41.Thm_GlobalTheory_LKLoc_isOpen_Kint
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f2.hex_60.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinP
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.OrbFinP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [hK : FiniteDimensional ℚ_[p] K] (n r : ℕ)
    (k m : ℕ) (hm : 0 < m) (e : KQ p K r ≃+* (Fin k → ReciprocityTheory.DiscreteGroups.LocalClassField.Kn p K m))
    (hint : ∀ x : KQ p K r, x ∈ intKQ p K r ↔ ∀ i, e x i ∈ GlobalTheory.LKLoc.intR p K m)
    (g : GL (Fin n) K) (hg : (g : Matrix (Fin n) (Fin n) K).charpoly.Separable) :
    FinConj (Kres p K n r) (GeneralLinearGroup.map (inclK p K r).toRingHom g) := by
  have hp0 : ‖algebraMap ℚ_[p] (ReciprocityTheory.DiscreteGroups.LocalClassField.Kn p K m) p‖ = (p : ℝ)⁻¹ := by
    show ‖algebraMap ℚ_[p] (PadicAlgCl p) p‖ = _
    rw [PadicAlgCl.norm_extends, Padic.norm_p]
  have hp1 : (p : ℝ)⁻¹ ≠ 1 := inv_ne_one.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have hp2 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  letI : NontriviallyNormedField (ReciprocityTheory.DiscreteGroups.LocalClassField.Kn p K m) :=
    NontriviallyNormedField.ofNormNeOne ⟨algebraMap ℚ_[p] (ReciprocityTheory.DiscreteGroups.LocalClassField.Kn p K m) p, ?_, ?_⟩
  rotate_left
  · intro h; rw [h, norm_zero] at hp0; exact hp2 hp0.symm
  · rw [hp0]; exact hp1
  refine finConj_map (glPi _ n e) _ _ (fun k => glPi_mem_iff _ n e _ _ hint k) _ ?_
  refine finConj_pi _ _ fun i => ?_
  refine finConj_field _ (GlobalTheory.LKLoc.isOpen_Kint p K n m) (GlobalTheory.LKLoc.isCompact_Kint p K hK n m hm) _ ?_
  have hmat : ((glPi _ n e (GeneralLinearGroup.map (inclK p K r).toRingHom g) i : GL (Fin n) _) :
      Matrix (Fin n) (Fin n) _) = (g : Matrix (Fin n) (Fin n) K).map
        (((Pi.evalRingHom _ i).comp e.toRingHom).comp (inclK p K r).toRingHom) := by
    ext a b; rfl
  rw [hmat, Matrix.charpoly_map]
  exact hg.map
end GlobalTheory.OrbFinP
