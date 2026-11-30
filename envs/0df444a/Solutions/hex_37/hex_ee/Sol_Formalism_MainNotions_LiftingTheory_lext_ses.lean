-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lext_ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:16:59.766199+00:00
-- url     : https://prove2.me/submissions/a707f811-ccf0-4304-8f5c-2a90a8644f27

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [IsTopologicalRing LL] (T U : LocLat G Qp LL O) (lam : U.V →ₗ[LL] LL)
    (c : G → T.V) (hc : c ∈ latticeCocycles T.L) (hlam : ∀ y ∈ U.L.T, ∃ o : O, lam y = algebraMap O LL o)
    (htriv : ∀ g x, U.ρ g x = x) :
    IsSESLat (Qp := Qp) (lext_ι T U lam c hc hlam) (lext_π T U lam c hc hlam htriv) := by
  refine ⟨LinearMap.inl_injective, LinearMap.snd_surjective,
    fun y hy => ⟨(0, y), ⟨T.L.T.zero_mem, hy⟩, rfl⟩, fun z => ⟨fun h => ⟨z.1, ?_⟩, ?_⟩,
    fun y hy => hy.1⟩
  · exact Prod.ext rfl (Eq.symm h)
  · rintro ⟨y, rfl⟩
    rfl
end Formalism.MainNotions.LiftingTheory
