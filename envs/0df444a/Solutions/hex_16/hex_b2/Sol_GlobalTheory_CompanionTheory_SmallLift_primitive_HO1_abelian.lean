-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallLift.primitive_HO1_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:48:54.134031+00:00
-- url     : https://prove2.me/submissions/99a5df31-b91b-43d3-afb4-0ff6de3e15a2

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleRestrictCompositeInjectiveCohomologyFo
import Definitions.hex_f3.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveTorsorClassAdditive
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7c.hex_64.Thm_GlobalTheory_CechDR_IsPullO_eq_pullHO1
import Theorems.hex_a5.hex_9c.Thm_GlobalTheory_CompanionTheory_HopfSys_primitive_structure_sheaf_cohomology_class
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallLift
namespace GlobalTheory.CompanionTheory.SmallLift
theorem _root_.solution : DescentSt → LowSt → AxOSt → AllAb fun _ _ A _ _ ↦ ∀ (c : HO1 A.hom) (a b d : HO1 (A ⊗ A).hom), IsPullO (wOver (fst A A * snd A A)) c a → IsPullO (wOver (fst A A)) c b → IsPullO (wOver (snd A A)) c d → a = b + d := by
  intro _ _ hAx R _ A _ g hA hg c a b d ha hb hd
  have hm : fst A A * snd A A = μ[A] := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  have p := GlobalTheory.CompanionTheory.HopfSys.primitive_structure_sheaf_cohomology_class A (hAx R A g hA hg) c
  revert ha
  rw [hm]
  intro ha
  rw [ha.eq_pullHO1, hb.eq_pullHO1, hd.eq_pullHO1]
  exact p
end GlobalTheory.CompanionTheory.SmallLift
