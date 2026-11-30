-- Prove2me | solution 1 for GlobalTheory.HalfLift.exists_isometry_agreeing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:11:27.14221+00:00
-- url     : https://prove2.me/submissions/db65e6f5-e3d6-403e-86e2-a40fa4c44ed0

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_70.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCompletedIsometryInducingHalfLevelAutomorp
import Definitions.hex_e6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAdelicUnitaryOfLatticeIsometries
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
import Definitions.hex_b4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsometryAgreeing
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f2.hex_0c.Thm_GlobalTheory_LevelIsometry_exists_isometry_inducing
import Theorems.hex_74.hex_4d.Thm_GlobalTheory_LevelIsometry_modN_smul_of_mem_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfLift
namespace GlobalTheory.HalfLift
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H) (l : Level H) (g g' : Dw.La →ₗ[𝓞 E] Dw.La)
    (h : ∀ a, g' (g a) - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) ∧
      g (g' a) - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)) :
    ∃ s : Sim Dw, (∀ n, s.ν n = 1) ∧
      ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), Dw.ModN l.M (s.f l.M a - g a) := by
  have hle : ∀ f : Dw.La →ₗ[𝓞 E] Dw.La, l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) ≤
      (l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)).comap f := fun f => by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  obtain ⟨s, h1, h2, -⟩ := GlobalTheory.LevelIsometry.exists_isometry_inducing E H Dw l
    (LinearEquiv.ofLinear (Submodule.mapQ _ _ g (hle g)) (Submodule.mapQ _ _ g' (hle g'))
      (Submodule.linearMap_qext _ (LinearMap.ext fun a => (Submodule.Quotient.eq _).2 (h a).2))
      (Submodule.linearMap_qext _ (LinearMap.ext fun a => (Submodule.Quotient.eq _).2 (h a).1)))
  refine ⟨s, h1, fun a ha => ?_⟩
  have key : ∀ x, s.f l.M x - g x ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := fun x =>
    (Submodule.Quotient.eq _).1 (h2 x)
  refine Submodule.smul_induction_on ha (fun r hr y _ => ?_) fun y z hy hz => ?_
  · rw [map_smul, map_smul, ← smul_sub]
    exact GlobalTheory.LevelIsometry.modN_smul_of_mem_smul Dw l hr (key y)
  · rw [map_add, map_add, add_sub_add_comm]
    exact GlobalTheory.SimAlg.modN_add hy hz
end GlobalTheory.HalfLift
