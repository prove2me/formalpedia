-- Prove2me | solution 1 for Formalism.L2.Pj.fibre_uniformisation_level_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:07.934132+00:00
-- url     : https://prove2.me/submissions/7f74962c-3e7c-4b29-a242-da1dd0c00d8a

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Theorems.hex_4a.hex_b7.Thm_Formalism_L2_Pj_fibTri_of
import Theorems.hex_ea.hex_f9.Thm_Formalism_L2_Pj_fibreU_J


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {hN : N1c} {Q : Par D} {hpq : ∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q} {j : ℕ} {hj : InR D j}
    {σ : Q.c.F →+* ℂ} {hσ : GoodEmb Q.c σ} {hR : RelabType Q.c σ (Q.Dw j)} {hM : ModelEx hN Q hpq j hj σ hσ hR}
    (hF : FrameEx hM) (hT : TanLin (Q.Xo j)) (hU : ExpUniq (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hL : ExpLin (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR)) (hTE : ExpTan (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hD : PerDom (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM))
    (hFb : PerFib (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM)) : FibreU (unfJ hF) :=
  fibreU_J hF hT (fibTri_of _ _ _ hM.choose_spec.1 hR hU hL hTE hD hFb)
end Formalism.L2.Pj
