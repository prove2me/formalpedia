-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LiftingTheory_hstra__bij_33cb2d4f9322
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:00.102831+00:00
-- url     : https://prove2.me/submissions/2aabc7f2-27fc-4834-b55d-85ed54459414

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_bc.hex_8f.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstra__apply_811743f87016

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (h9 : P9π₀ W) : Function.Bijective (hstraΘ W h9) := by
  constructor
  · intro a b hab
    obtain ⟨f, _, hf⟩ := h9.2.1 (hstraΘ W h9 a : ↥W.AΔ) (hstraΘ W h9 a).2
    rw [hf a (fun i => hstraΘ_apply W h9 a i), hf b (fun i => by rw [hab]; exact hstraΘ_apply W h9 b i)]
  · intro a
    obtain ⟨f, hf, _⟩ := h9.2.1 a a.2
    refine ⟨f, Subtype.ext ?_⟩
    funext i
    rw [hstraΘ_apply, hf i]
end Formalism.MainNotions.LiftingTheory
