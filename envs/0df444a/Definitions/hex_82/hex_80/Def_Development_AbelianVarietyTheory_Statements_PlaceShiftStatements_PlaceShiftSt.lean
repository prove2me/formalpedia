-- Prove2me | Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:49:36.134531+00:00
-- url     : https://prove2.me/theorems/8280ea0e-ad90-534e-bd1f-faa9465c5f1f
-- title:
--   Place Shift St
-- statement:
--   Definitions and structural lemmas for Place Shift St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PlaceShiftSt.lean

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_HTLat_isSplitting_embO
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatCM
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.HTLat.OmegaRank GlobalTheory.EigenSplit GlobalTheory.Frames ReciprocityTheory.ChartRestriction.G.Pdiv Formalism.L2.Pj
open scoped CategoryTheory.Obj NNReal
def PlaceShiftSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (w : HeightOneSpectrum (𝓞 E)), ∃ κ₁ κ₂ : ℝ,
      ∀ τ : E →+* ℂ_[ℓ], (∀ a : 𝓞 E, a ∈ w.asIdeal ↔ ‖τ (a : E)‖ < 1) →
      letI := H.starRing; letI := algPadicInt ℓ; letI := algPadicField ℓ; haveI := towerPadic ℓ; haveI := factPadic ℓ
      ∀ [IsAdicComplete (Ideal.span {(ℓ : 𝓞_ℂ_[ℓ])}) 𝓞_ℂ_[ℓ]]
        (P : Point ℓ (Valued.v : Valuation ℂ_[ℓ] ℝ≥0) 𝓞_ℂ_[ℓ] (𝓞 E)) (p q : ℕ),
        (∀ φ : E →+* ℂ_[ℓ], Module.finrank ℂ_[ℓ] (P.eigW (embO P.integers φ)) =
          open Classical in if φ (H.rt : E) = τ (H.rt : E) then p else q) →
        ∀ (x : Fin p → LieG P.Gt) (x' : Fin q → LieG P.Gt) (g : Matrix (Fin p) (Fin p) ℂ_[ℓ])
          (g' : Matrix (Fin q) (Fin q) ℂ_[ℓ]),
          Submodule.span 𝓞_ℂ_[ℓ] (Set.range fun i => P.bLie (x i)) = P.wRec (embO P.integers τ) →
          Submodule.span 𝓞_ℂ_[ℓ] (Set.range fun i => P.bLie (x' i)) =
            P.wRec ((embO P.integers τ).comp (starRingEnd (𝓞 E))) →
          IsLatBasis ℂ_[ℓ] (open Classical in P.latTQuot (σ := fun φ : E →+* ℂ_[ℓ] => embO P.integers φ)
            (isSplitting_embO P.integers) τ) (fun i => ∑ j, g i j • P.bLie (x j)) →
          IsLatBasis ℂ_[ℓ] (P.latTSub ((embO P.integers τ).comp (starRingEnd (𝓞 E))))
            (fun i => ∑ j, g' i j • P.bLie (x' j)) →
          Real.log ‖g.det‖ - Real.log ‖g'.det‖ = p * κ₁ + q * κ₂
end GlobalTheory.FlatCM
end


