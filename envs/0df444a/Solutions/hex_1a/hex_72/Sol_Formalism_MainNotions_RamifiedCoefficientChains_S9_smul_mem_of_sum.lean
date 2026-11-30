-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.smul_mem_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:54:48.082294+00:00
-- url     : https://prove2.me/submissions/bd978c33-1411-4fad-8836-4cac4df88934

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_9a.hex_98.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_coboundary_le_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {ι : Type}
    (s : Finset ι) (κ : ι → G → T₂.V) (x : G → T₂.V) (a b : ℕ)
    (hκ : ∀ c ∈ s, ((PD.p : O) ^ a) • κ c ∈ F.ImF PD)
    (hx : ((PD.p : O) ^ b) • x - (∑ c ∈ s, κ c) ∈ latticeCoboundaries T₂.L ∨
      ((PD.p : O) ^ b) • x + (∑ c ∈ s, κ c) ∈ latticeCoboundaries T₂.L) :
    ((PD.p : O) ^ (a + b)) • x ∈ F.ImF PD := by
  have hsumI : ((PD.p : O) ^ a) • (∑ c ∈ s, κ c) ∈ F.ImF PD := by
    rw [Finset.smul_sum]
    exact Submodule.sum_mem _ hκ
  rw [pow_add, mul_smul]
  rcases hx with h1 | h1
  · have := Submodule.add_mem _ (Submodule.smul_mem _ ((PD.p : O) ^ a) (coboundary_le_image F h1)) hsumI
    rwa [← smul_add, sub_add_cancel] at this
  · have := Submodule.sub_mem _ (Submodule.smul_mem _ ((PD.p : O) ^ a) (coboundary_le_image F h1)) hsumI
    rwa [← smul_sub, add_sub_cancel_right] at this
end Formalism.MainNotions.RamifiedCoefficientChains.S9
