-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DefiniteTransport.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:41.699031+00:00
-- url     : https://prove2.me/submissions/f7653452-ced4-41fd-b4d1-0687851545d0

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_83.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryGroupCompactQuotient
import Theorems.hex_ea.hex_0e.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_herm_map
import Theorems.hex_54.hex_8a.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_AEq_inclR
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.DefU.ClassFin GlobalTheory.LFun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DefiniteTransport
theorem _root_.solution (H : Matrix (Fin n) (Fin n) E) (γ : GL (Fin n) E)
    (hγ : γ ∈ UJ ((sg E : E →ₐ[Fr E] E) : E →+* E) H) :
    ∃ t : HH H, t ∈ GlobalTheory.Mass.ratIn (AFr E) (sg E) H ∧ toGLH H t = ratF E n γ := by
  have hu : cT ((sg E : E →ₐ[Fr E] E) : E →+* E) γ.val * H * γ.val = H := hγ
  have hs : ∀ y : E, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (AFr E) ((sg E : E →ₐ[Fr E] E) y) =
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AFr E) (sg E) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (AFr E) y) := fun y => by
    change (1 : AFr E) ⊗ₜ[Fr E] _ = Algebra.TensorProduct.map (AlgHom.id (Fr E) (AFr E)) (sg E) ((1 : AFr E) ⊗ₜ[Fr E] y)
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hm : Formalism.UG.bc (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (AFr E)) γ ∈ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HR (AFr E) (sg E) H := by
    exact herm_map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (AFr E)) _ (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AFr E) (sg E)) hs _ _ hu
  refine ⟨⟨_, hm⟩, ⟨γ, hγ, rfl⟩, Units.ext (Matrix.ext fun i j => ?_)⟩
  exact AEq_inclR _
end GlobalTheory.CompanionTheory.DefiniteTransport
