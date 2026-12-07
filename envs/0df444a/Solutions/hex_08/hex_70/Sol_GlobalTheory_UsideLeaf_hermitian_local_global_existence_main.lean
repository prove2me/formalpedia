-- Prove2me | solution 1 for GlobalTheory.UsideLeaf.hermitian_local_global_existence.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:00.087156+00:00
-- url     : https://prove2.me/submissions/e0fdcd65-322c-41cd-a6b0-276397405ddc

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_7a.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_LatticeStep
import Definitions.hex_f6.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_NormStep
import Definitions.hex_69.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianLocalGlobalExistence
import Theorems.hex_e5.hex_73.Thm_GlobalTheory_UsideLeaf_hermitian_local_global_existence_local_good
import Theorems.hex_7b.hex_33.Thm_GlobalTheory_UsideLeaf_hermitian_local_global_existence_eventually_int_coeff
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_UsideLeaf_hermitian_local_global_existence_eventually_int_mat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_3a.Thm_GlobalTheory_UTr_IsCyc_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.UsideLeaf.hermitian_local_global_existence
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (γ₀ : GL (Fin n) E), γ₀.val.charpoly ∈ Ell E n → ∀ H₀ : Matrix (Fin n) (Fin n) E, IsHerm (IsCMField.complexConj E).toRingEquiv.toRingHom H₀ → H₀.det ≠ 0 → cT (IsCMField.complexConj E).toRingEquiv.toRingHom γ₀.val * H₀ * γ₀.val = H₀ → ∀ H : ∀ w : Pl E, Matrix (Fin n) (Fin n) (w.adicCompletion E), (∀ w, ¬ IsSplitAt w → IsHerm (cj w) (H w) ∧ (H w).det ≠ 0 ∧ cT (cj w) (γ₀.val.map (algebraMap E (w.adicCompletion E))) * H w * γ₀.val.map (algebraMap E (w.adicCompletion E)) = H w) → (∀ᶠ w in cofinite, ¬ IsSplitAt w → ∃ k m : GL (Fin n) (w.adicCompletion E), k⁻¹ * GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ₀ * k ∈ GlobalTheory.LFun.KGL w n ∧ m ∈ GlobalTheory.LFun.KGL w n ∧ m.val = cT (cj w) k.val * H w * k.val) → (∀ᶠ w in cofinite, ¬ IsSplitAt w → ∃ c : GL (Fin n) (w.adicCompletion E), c.val * γ₀.val.map (algebraMap E (w.adicCompletion E)) = γ₀.val.map (algebraMap E (w.adicCompletion E)) * c.val ∧ H w = cT (cj w) c.val * H₀.map (algebraMap E (w.adicCompletion E)) * c.val) := by
  intro E _ _ _ hU n γ₀ hEll H₀ hH₀ hd hγH H hH hlat
  obtain ⟨A, B, hAB⟩ := hEll.2.2.1
  filter_upwards [hlat, GlobalTheory.UsideLeaf.hermitian_local_global_existence.eventually_int_mat γ₀.val,
    GlobalTheory.UsideLeaf.hermitian_local_global_existence.eventually_int_mat (γ₀⁻¹ : GL (Fin n) E).val,
    GlobalTheory.UsideLeaf.hermitian_local_global_existence.eventually_int_mat H₀, GlobalTheory.UsideLeaf.hermitian_local_global_existence.eventually_int_mat H₀⁻¹,
    GlobalTheory.UsideLeaf.hermitian_local_global_existence.eventually_int_coeff A, GlobalTheory.UsideLeaf.hermitian_local_global_existence.eventually_int_coeff B]
    with w hw h1 h2 h3 h4 h5 h6 hns
  obtain ⟨k, m, hk, hm, hkm⟩ := hw hns
  exact GlobalTheory.UsideLeaf.hermitian_local_global_existence.local_good E hU n γ₀ H₀ hH₀ hd hγH A B hAB w hns h1 h2 h3 h4 h5 h6 (H w) (hH w hns)
    k m hk hm hkm
end GlobalTheory.UsideLeaf.hermitian_local_global_existence
