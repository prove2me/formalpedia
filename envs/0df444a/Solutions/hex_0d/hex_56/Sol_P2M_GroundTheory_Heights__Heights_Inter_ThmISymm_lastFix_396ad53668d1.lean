-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_lastFix_396ad53668d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:37.965651+00:00
-- url     : https://prove2.me/submissions/8b3570a8-44a2-413a-867c-a470ca6e84df

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_ac.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ThmIExistsFamily
import Definitions.hex_80.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChoice
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_6a.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmISymm
import Theorems.hex_b3.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_recR_comp_perm_30ab7bd66c6c
import Theorems.hex_7f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_rAt_87cee1e706cb
import Theorems.hex_3d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIExists_isSectionOn_segre_f966ae4bfd55
import Theorems.hex_45.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIExists_isSectionOn_up_95943556fabe
import Theorems.hex_4a.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIExists_isSmoothHerm_segreLine_1e1d36fff7ac
import Theorems.hex_9f.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIExists_smooth_tensor_f6b0ee1175f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.ThmISymm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
namespace GroundTheory.Heights₂.Heights.Inter.ThmISymm
theorem _root_.solution
    (hEU : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.AI.I1.ExistsUniqueStatement (ZMod p) ι)
    (hSy : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.AI.I1.SymmStatement (ZMod p) ι)
    (hGN : ReciprocityTheory.ChartRestriction.G.AI.I1.GeoNumStatement ι) (hFC : FibreCompStatement)
    (hR : IsRFamily I) {P : Ideal (MRing ι)} {m : ℕ} (hP : IsArithVar P (m + 1 + 1))
    (ih : ∀ W, IsArithVar W (m + 1) → ∀ L : Fin (m + 1) → HermLine ι, (∀ j, IsSmoothHerm (L j)) →
      ∀ τ : Equiv.Perm (Fin (m + 1)), I W (m + 1) (L ∘ τ) = I W (m + 1) L)
    (L : Fin (m + 1) → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j)) (A : HermLine ι) (hA : IsSmoothHerm A)
    (τ : Equiv.Perm (Fin (m + 1))) :
    I P (m + 1 + 1) (Fin.snoc (L ∘ τ) A) = I P (m + 1 + 1) (Fin.snoc L A) := by
  set H : HermLine ι := ThmIExists.segreLine (ThmIExists.shift A)
  have hH : IsSmoothHerm H := ThmIExists.isSmoothHerm_segreLine _
  have ht := ThmIExists.isSectionOn_up hP A
  have hu := ThmIExists.isSectionOn_segre hP (ThmIExists.shift A)
  have key : ∀ L' : Fin (m + 1) → HermLine ι, (∀ j, IsSmoothHerm (L' j)) →
      I P (m + 1 + 1) (Fin.snoc L' A) =
        recR I P L' (A.tensor H) (ThmIExists.secOf P (ThmIExists.upDeg A)) -
          recR I P L' H (ThmIExists.secOf P fun _ => ThmIExists.shift A) := by
    intro L' hL'
    have h1 := hR.1 P (m + 1) L' A H hP hL' hA hH
    rw [rAt I hR hP hL' (ThmIExists.smooth_tensor hA hH) ht, rAt I hR hP hL' hH hu] at h1
    linarith
  rw [key (L ∘ τ) (fun j => hL (τ j)), key L hL,
    recR_comp_perm hEU hSy hGN hFC I hP L _ ht τ (fun W hW => ih W hW L hL τ),
    recR_comp_perm hEU hSy hGN hFC I hP L _ hu τ (fun W hW => ih W hW L hL τ)]
end GroundTheory.Heights₂.Heights.Inter.ThmISymm
