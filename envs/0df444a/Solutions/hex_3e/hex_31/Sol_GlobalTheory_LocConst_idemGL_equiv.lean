-- Prove2me | solution 1 for GlobalTheory.LocConst.idemGL_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:37.077896+00:00
-- url     : https://prove2.me/submissions/9eb3a40c-fd87-499a-8101-ff1365e3d7ba

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlaceStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_d3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlace
import Theorems.hex_60.hex_71.Thm_GlobalTheory_LocConst_map_redK
import Theorems.hex_b9.hex_21.Thm_GlobalTheory_LocConst_real_map_KO
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_Orb_SplitAt_mem_stabLoc_iff
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocConst
open ValuativeRel GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.LocConst
theorem _root_.solution (s : SplitAt σ J L v) (μ : Measure (GLoc σ J v)) {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GL (Fin n) (ResF v)) W) (g : GLoc σ J v) :
    idemGL (Fv F v) (Measure.map s.equiv μ)
      (τ.comp (Matrix.GeneralLinearGroup.map (resEquiv v : 𝓀[Fv F v] →+* ResF v))) (s.equiv g) = s.idem μ τ g := by
  by_cases hg : g ∈ stabLoc σ J L v
  · have hE : s.equiv g ∈ GlobalTheory.SplitWeil.KO (Fv F v) (Fin n) := s.mem_stabLoc_iff.1 hg
    refine (typeIdem_coe _ (GlobalTheory.LocGL.redK (Fv F v) (Fin n)) _ ⟨_, hE⟩).trans
      (Eq.trans ?_ (typeIdem_coe μ s.red τ ⟨g, hg⟩).symm)
    have hc : Representation.character (τ.comp (Matrix.GeneralLinearGroup.map (resEquiv v : 𝓀[Fv F v] →+* ResF v)))
        (GlobalTheory.LocGL.redK (Fv F v) (Fin n) ⟨_, hE⟩) = τ.character (s.red ⟨g, hg⟩) := by
      rw [← map_redK s g hg hE]
      rfl
    rw [real_map_KO, hc]
  · exact (typeIdem_of_notMem _ (GlobalTheory.LocGL.redK (Fv F v) (Fin n)) _
      (fun h => hg (s.mem_stabLoc_iff.2 h))).trans (typeIdem_of_notMem μ s.red τ hg).symm
end GlobalTheory.LocConst
