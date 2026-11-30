-- Prove2me | solution 1 for Formalism.L2.Pj.blockDiagonal_comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:43.597143+00:00
-- url     : https://prove2.me/submissions/ca43fc2c-5eb0-468f-a951-58b31013d037

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable {g : ℕ} {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
namespace Formalism.L2.Pj
theorem _root_.solution {Di : Datum H} (A : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ)
    (hA : ∀ τ, IsUnit (A τ).det) (P : Di.La →+ (Fin g → ℂ)) (a : Di.La) :
    blkP (e := e) A hA P a = blkE e A hA (P a) := rfl
end Formalism.L2.Pj
