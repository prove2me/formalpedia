-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.absorption_over_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:52:13.67291+00:00
-- url     : https://prove2.me/submissions/da3f5ec0-ec96-4cb9-8ec7-a6c895eae6b3

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_22.hex_3b.Thm_Formalism_MainNotions_BlochKatoDuality_Br_absorption_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution (h1 : bkACore PD) (h2 : bkBCore PD) (h4 : cycIntCore PD)
    (h6 : drDualCore PD) : ArcTheoremGlobal PD := by
  intro LL _ _ _ O _ _ hO V X U X' U' χ PX PU LT LT' e hH LY φ hφ y hy
  obtain ⟨⟨hD, hV, hF⟩, _, _, hR, _⟩ := id hO
  exact absorption_all PD hO h1 h2 h4 h6 hH LY φ hφ y hy
end Formalism.MainNotions.BlochKatoDuality.Br
