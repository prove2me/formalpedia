-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KWP.killWinFromCut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:36.165301+00:00
-- url     : https://prove2.me/submissions/ab5c9388-7386-4bde-af7a-8fe963678489

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_e2.hex_bc.Thm_Formalism_MainNotions_UnusedSlot80_KWP_part_b
import Theorems.hex_51.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_KWP_part_a
import Theorems.hex_2c.hex_4d.Thm_Formalism_MainNotions_UnusedSlot80_KWP_part_c
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
open Formalism.MainNotions.LocalTheoryWindows
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hvp : v (algebraMap O LL ((PD.p : ℕ) : O)) = 1) : Formalism.MainNotions.UnusedSlot80.CutU.KillWinFromCut W := by
  intro hR hKL hS hπ hRAT hInv hCA h5 A hOK c hc f h1 h2 h3
  exact ⟨part_a W hR hKL hCA h5 hS hπ hRAT A hOK hc h1 h2 h3,
    part_b W hKL hCA h5 hS hπ hRAT A hOK hc h1 h2,
    part_c W hR hKL hCA h5 hS hπ hRAT hInv hinj hO2 hvp A hOK hc h1 h2 h3⟩
end Formalism.MainNotions.UnusedSlot80.KWP
