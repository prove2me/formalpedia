-- Prove2me | solution 1 for GlobalTheory.FlagMod.exOf_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:43.194481+00:00
-- url     : https://prove2.me/submissions/7c2966e3-3957-4ed3-a6c8-cd2084ac175f

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Theorems.hex_a5.hex_f8.Thm_GlobalTheory_FlagMod_exOf_big
import Theorems.hex_dd.hex_6d.Thm_GlobalTheory_FlagMod_exOf_small
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.FlagMod
theorem _root_.solution {la : Weight Dw} {e : Ix Dw → ℤ} (h0 : e none = 0)
    (h1 : ∀ (τ : Psi H) (i : Fin (Dw.mult τ.1)) hi, la τ ⟨i, hi⟩ = e (some ⟨τ.1, i⟩))
    (h2 : ∀ (τ : Psi H) (i : Fin (Dw.mult (conjEmb τ.1))) hi,
      -la τ ⟨Dw.p + (Dw.q - 1 - i), hi⟩ = e (some ⟨conjEmb τ.1, i⟩)) : exOf Dw la 0 = e := by
  funext ix
  rcases ix with _ | ⟨σ, i⟩
  · exact h0.symm
  · by_cases h : σ (H.rt : E) = H.rt0
    · exact (exOf_big la ⟨σ, h⟩ i).trans (h1 ⟨σ, h⟩ i _)
    · obtain ⟨τ, rfl⟩ : ∃ τ : Psi H, σ = conjEmb τ.1 :=
        ⟨⟨conjEmb σ, GlobalTheory.AllWt.conj_mem h⟩, (GlobalTheory.AllWt.conjEmb_conjEmb σ).symm⟩
      exact (exOf_small la τ i).trans (h2 τ i _)
end GlobalTheory.FlagMod
