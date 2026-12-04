-- Prove2me | solution 1 for PositivityTheory.Sph.sphTri_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:30.803911+00:00
-- url     : https://prove2.me/submissions/9b4c767c-5670-44c7-a3d0-21e10957ddcb

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_ac.hex_1c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitLoc
import Definitions.hex_e4.hex_81.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxSplit
import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Theorems.hex_96.hex_62.Thm_PositivityTheory_Sph_IsVacSph_isSph
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology ValuativeRel GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.Sph
theorem _root_.solution (h1 : SphSplit) (h2 : VacInert) : SphTri := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v
  rcases isEmpty_or_nonempty (E →ₐ[F] Fv F v) with he | he
  · obtain ⟨p, q⟩ := h2 F E σ B a a' G X om om' hT v he
    exact ⟨Or.inl fun ω ρ L => ⟨_, (p ω ρ L).isSph (hT.geo.hM.vac v).1⟩,
      Or.inl fun ω ρ L => ⟨_, (q ω ρ L).isSph (hT.geo.hM'.vac v).1⟩⟩
  · exact h1 F E σ B a a' G X om om' hT v he
end PositivityTheory.Sph
