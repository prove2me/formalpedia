-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.uwG_locSupp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:08.076415+00:00
-- url     : https://prove2.me/submissions/67113e76-6ae2-46ea-ab04-18af15bc3fe8

import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_da.hex_7d.Thm_Formalism_FourierDecayAlt_P_PBG_vLet_zero_near
import Theorems.hex_f2.hex_88.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_isOpen_dminNe
import Theorems.hex_cb.hex_b8.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_smooth_vLet
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n : ℕ}
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (z z' : Fin (2 * n + k + 1) → ℂ) (i : ℕ)
    (hi : i ≤ n) {H : B.Mat k n → E} {Cs : Set (B.Mat k n)} (hCs : IsClosed Cs)
    (hL : ∀ g ∈ B.GV k n, Dmin k n z z' g ⟨i, by omega⟩ ≠ 0 → CapelliWordSumExpansion.Loc ⊤ H g)
    (hS : ∀ g ∈ B.GV k n, g ∉ Cs → H g = 0) :
    ∀ (w : List C.Letter) (ew : Wd.Ix (Fin w.length)),
      (∀ g ∈ B.GV k n, Dmin k n z z' g ⟨i, by omega⟩ ≠ 0 → CapelliWordSumExpansion.Loc ⊤ (D.uwG k n z z' H i hi w ew) g) ∧
        ∀ g ∈ B.GV k n, g ∉ Cs → D.uwG k n z z' H i hi w ew g = 0 := by
  set Dm : Set (Q.Mx k n) := {g | Dmin k n z z' g ⟨i, by omega⟩ ≠ 0} with hDm
  have hDo : IsOpen Dm := isOpen_dminNe z z' i hi
  have hH : Q.SmoothLev k n 0 Dm H := by
    intro g₀ hg₀
    obtain ⟨U, F, hU, hgU, hF, hE⟩ := hL g₀ hg₀.1.1 hg₀.2
    exact ⟨U, F, hU, hgU, hF, fun g hg hgl => hE g hg hgl.1⟩
  have hSm : ∀ (w : List C.Letter) (ew : Wd.Ix (Fin w.length)),
      Q.SmoothLev k n 0 Dm (D.uwG k n z z' H i hi w ew) := by
    intro w
    induction w with
    | nil => intro ew; exact hH
    | cons l w ih =>
      intro ew
      exact Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.smooth_vLet z z' i hi l _ hDo (ih _) (fun g hg => hg)
  have hSu : ∀ (w : List C.Letter) (ew : Wd.Ix (Fin w.length)),
      ∀ g ∈ B.GV k n, g ∉ Cs → D.uwG k n z z' H i hi w ew g = 0 := by
    intro w
    induction w with
    | nil => intro ew; exact hS
    | cons l w ih =>
      intro ew g hg hgC
      exact Formalism.FourierDecayAlt.P.PBG.vLet_zero_near z z' i hi l _ _ hCs.isOpen_compl (fun x hx hxG => ih _ x hxG hx) g hgC hg
  intro w ew
  refine ⟨fun g hg hd => ?_, hSu w ew⟩
  obtain ⟨U, F, hU, hgU, hF, hE⟩ := hSm w ew g ⟨Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hg, hd⟩
  exact ⟨U, F, hU, hgU, hF, fun x hx hxG => hE x hx (Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hxG)⟩
