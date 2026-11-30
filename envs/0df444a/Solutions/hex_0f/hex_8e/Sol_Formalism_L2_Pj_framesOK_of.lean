-- Prove2me | solution 1 for Formalism.L2.Pj.framesOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:22.505491+00:00
-- url     : https://prove2.me/submissions/87e9b454-eb26-4af3-ac85-5958e0858172

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Theorems.hex_7f.hex_3b.Thm_Formalism_L2_Pj_frameOK_unOf
import Theorems.hex_37.hex_bb.Thm_Formalism_L2_Pj_bor_unOf
import Theorems.hex_ad.hex_0a.Thm_Formalism_L2_Pj_gam_unOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {g : ℕ}
  {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
  {M : ModelsOf F r}
  (hTE : ExpTan e F) (hEL : ExpLin e F) (hLE : LieEig e F) (hP : PerAt e F M) (s : GenSec e F M)
  (hs : IsGenSec e F M s)
namespace Formalism.L2.Pj
theorem _root_.solution (hEU : ExpUniq e F) (hPB : PerBor e F M) (hPG : PerGam e F M) (hW : WtBor e F M)
    (hG : GenAt e F M hTE hEL hLE hP) : ∃ un, FramesOK e F M un := by
  obtain ⟨s, hs, hU, hB, hΓ, hD⟩ := hG
  refine ⟨unOf e F M hTE hEL hLE hP s hs, ?_⟩
  unfold FramesOK
  exact ⟨frameOK_unOf hTE hEL hLE hP s hs hU,
    fun k x b hb h => bor_unOf hTE hEL hLE hP s hs hEU hPB hW hB k x b hb h,
    fun k γ hγ x h => gam_unOf hTE hEL hLE hP s hs hEU hPG hΓ k γ hγ x h, hD⟩
end Formalism.L2.Pj
