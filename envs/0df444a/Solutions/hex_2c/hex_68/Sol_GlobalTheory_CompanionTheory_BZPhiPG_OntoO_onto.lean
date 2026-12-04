-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.OntoO.onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:07.492837+00:00
-- url     : https://prove2.me/submissions/8d0d5199-ae85-4bd5-9d93-ffc01a8848a4

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_d4.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSubmoduleOfBumpsStatement
import Definitions.hex_81.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpTranslateMemSubmoduleStatement
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmallCompactOpenBetweenStatement
import Definitions.hex_2b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
import Definitions.hex_52.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOpenCellRetractionStatement
import Definitions.hex_fa.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCellStatement
import Definitions.hex_af.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStableStatement
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
import Definitions.hex_fc.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedParabolicNearOneStatement
import Definitions.hex_16.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureOpenNonemptyNeZeroStatement
import Definitions.hex_22.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjective
import Theorems.hex_58.hex_6c.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_onto_abs
import Theorems.hex_f6.hex_82.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_bump_abs
import Theorems.hex_3d.hex_ef.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_forcing
import Theorems.hex_72.hex_a9.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_eO_translate
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6e.hex_98.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_compactOpen
import Theorems.hex_62.hex_0d.Thm_GlobalTheory_CompanionTheory_LeibPhi_isOpen_ker_dpow
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bb.hex_cc.Thm_GlobalTheory_T_closed_cell_right_stable
import Theorems.hex_6d.hex_f3.Thm_GlobalTheory_T_continuous_shifted_orbit_map
import Theorems.hex_72.hex_ba.Thm_GlobalTheory_T_evaluation_maps_linear
import Theorems.hex_eb.hex_22.Thm_GlobalTheory_T_haar_measure_open_nonempty_ne_zero
import Theorems.hex_ac.hex_89.Thm_GlobalTheory_T_locally_constant_compact_support_unipotent
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_T_mirabolic_cell_structure_data
import Theorems.hex_10.hex_95.Thm_GlobalTheory_T_open_cell_parabolic_near_identity
import Theorems.hex_83.hex_90.Thm_GlobalTheory_T_open_evaluation_induced
import Theorems.hex_6b.hex_04.Thm_GlobalTheory_T_smooth_vector_fixed_parabolic_near_one
import Theorems.hex_a2.hex_a8.Thm_GlobalTheory_T_weyl_not_mem_closed_cell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ}
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1)) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) (y : cIndSpace (HPG k i (t + 1)) (sigO τ σ ψ)) :
  ∃ f : XS τ σ, (∀ x ∈ Cl k i t, evX f x = 0) ∧ eO ψ f = (y : smoothPart (ind (HPG k i (t + 1)) (sigO τ σ ψ))).1.1 := by
  refine onto_abs (HPG k (i + 1) (t + 1)) (sigX τ σ) (HPG k i (t + 1)) (sigO τ σ ψ)
    (GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k _) (Cl k i t) (sO k i t) (GlobalTheory.T.closed_cell_right_stable k i t) (eO ψ)
    (fun f g => (GlobalTheory.T.evaluation_maps_linear k i t ψ hψ τ σ hτ hσ f g 0).2.2.1)
    (fun c f => (GlobalTheory.T.evaluation_maps_linear k i t ψ hψ τ σ hτ hσ f f c).2.2.2)
    (dpowM (i + (t + 1)) (-1 / 2)) (eO_translate ψ) (fun v hv O hO => ?_) y
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, qO τ σ ψ v₀ = v := LinearMap.rTensor_surjective σ.V (Submodule.mkQ_surjective _) v
  have h0 : v₀ ≠ 0 := fun h => hv (hv₀.symm.trans ((congrArg (qO τ σ ψ) h).trans (map_zero _)))
  have grp := GlobalTheory.T.mirabolic_cell_structure_data k ψ hψ i t
  have hker : IsOpen ((dpowM (k := k) (i + (t + 1)) (-1 / 2)).ker : Set (Mir k (i + (t + 1)))) :=
    (GlobalTheory.CompanionTheory.LeibPhi.isOpen_ker_dpow (k := k) (i + (t + 1) + 1) (-1 / 2)).preimage continuous_subtype_val
  let _ : MeasurableSpace (Fin (t + 1) → k) := borel _
  exact bump_abs (muD k (t + 1)) (HPG k (i + 1) (t + 1)) (sigX τ σ) (HPG k i (t + 1)) (sigO τ σ ψ)
    (GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k _) (GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k _) (sO k i t) (GlobalTheory.T.continuous_shifted_orbit_map k i t)
    (wEl k i t) (dEmb k i t) 0 (GlobalTheory.T.weyl_not_mem_closed_cell k i t).2 (Cl k i t) grp.2.2.1 grp.2.2.2.1 (GlobalTheory.T.weyl_not_mem_closed_cell k i t).1 (qO τ σ ψ)
    (dpowM (i + (t + 1)) (-1 / 2)) hker (eO ψ) (fun f m => rfl) (fun f y => GlobalTheory.T.locally_constant_compact_support_unipotent k i t τ σ f y)
    (fun f hf => GlobalTheory.T.open_evaluation_induced k i t ψ hψ τ σ hτ hσ f hf) (fun O hO => GlobalTheory.T.open_cell_parabolic_near_identity k i t O hO) (fun O hO => forcing k i t O hO)
    (GlobalTheory.T.haar_measure_open_nonempty_ne_zero k (t + 1)) v₀ h0 (GlobalTheory.T.smooth_vector_fixed_parabolic_near_one k i t τ σ hτ hσ v₀) v hv₀ O hO
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
