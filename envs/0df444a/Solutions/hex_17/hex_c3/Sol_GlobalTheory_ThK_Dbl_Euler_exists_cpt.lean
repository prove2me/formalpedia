-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.exists_cpt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:48:25.595015+00:00
-- url     : https://prove2.me/submissions/f24d236c-33b2-4a8a-87c7-49ea0bf66b39

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_b6.hex_ab.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocMeas
import Theorems.hex_ea.hex_37.Thm_GlobalTheory_ThK_Dbl_Euler_at_iff
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_ThK_Dbl_Euler_gen_mem
import Theorems.hex_66.hex_17.Thm_GlobalTheory_ThK_Dbl_Euler_gen_surj
import Theorems.hex_0e.hex_00.Thm_GlobalTheory_ThK_Dbl_Euler_isCompact_latHat
import Theorems.hex_3e.hex_16.Thm_GlobalTheory_ThK_Dbl_Euler_lat_gen
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_ThK_Dbl_Euler_mem_loc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.ThK.Dbl.Euler
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.ThK.Dbl.Euler
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.ThK.Dbl.Euler
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.ThK.Dbl.Euler
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.ThK.Dbl.Euler
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {v : Pl F}
theorem solution (hL : Y.L.IsLattice E) (v : Pl F) : ∃ C : Set (Matrix (Fin n) (Fin n) (AE F E)), IsCompact C ∧
    ∀ g ∈ locGrp σ Y v, IntAt v g → mat g ∈ C := by
  obtain ⟨m, x, hs, -⟩ := lat_gen hL
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have : ContinuousSMul (AF F) (AE F E) := IsModuleTopology.toContinuousSMul _ _
  choose c hc using fun j : Fin n => gen_surj hL hs (Pi.single j 1)
  refine ⟨_, (isCompact_univ_pi fun _ : Fin m => isCompact_latHat hL).image
    (f := fun y => (1 - idem v) • 1 + Matrix.of fun r j => ∑ i, c j i • y i r)
    (continuous_matrix fun r j => by simp only [Matrix.of_apply, Matrix.add_apply]; fun_prop), fun g hg h => ?_⟩
  refine ⟨fun i => mat g *ᵥ (idem v • incV F (x i).1), fun i _ => (h _ ?_ (at_iff.2 (by rw [smul_smul, idem_sq]))).1, ?_⟩
  · exact gen_mem (mul_one (idem v) ▸ idem_mem (by rw [map_one]; exact one_mem _)) (x i).2
  · refine Eq.trans ?_ (congrArg mat (mem_loc.1 hg))
    show (1 - idem v) • 1 + _ = (1 - idem v) • 1 + idem v • mat g
    refine (add_right_inj _).2 (Matrix.ext fun r j => ?_)
    have e := congrFun (congrArg (fun w => idem v • mat g *ᵥ w) (hc j)) r
    simp only [Fintype.linearCombination_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, Finset.sum_apply,
      Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply] at e
    simp only [Matrix.of_apply, Matrix.mulVec_smul, Pi.smul_apply, Matrix.smul_apply, ← e]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
