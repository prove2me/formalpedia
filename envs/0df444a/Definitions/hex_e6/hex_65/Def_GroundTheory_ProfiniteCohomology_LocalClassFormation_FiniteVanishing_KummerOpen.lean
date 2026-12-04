-- Prove2me | Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:33:46.44348+00:00
-- url     : https://prove2.me/theorems/e66534e9-4f68-5ce5-ab40-ecda39b381fe
-- title:
--   Kummer Open
-- statement:
--   Definitions and structural lemmas for Kummer Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/KummerOpen.lean

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
section Res
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] (n : ℕ)
  (V : Subgroup Gal(Ksep/K))
abbrev kummerSequenceRes : ShortComplex (Rep (ULift.{0} ℤ) V) :=
  (kummerSequence K Ksep n).map (Rep.resFunctor V.subtype)
instance isDiscreteRep_kummerSequenceRes_X₁ : IsDiscreteRep (kummerSequenceRes (K := K) n V).X₁ :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_kummerSequenceRes_X₂ : IsDiscreteRep (kummerSequenceRes (K := K) n V).X₂ :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_kummerSequenceRes_X₃ : IsDiscreteRep (kummerSequenceRes (K := K) n V).X₃ :=
  isDiscreteRep_res_subtype _ _
end Res
section Local
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ} (hn : (n : K) ≠ 0)
  (V : OpenSubgroup Gal(Ksep/K))
instance isDiscreteRep_res_galRootsOfUnity (W : Subgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n)) :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_res_galUnits (W : Subgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res W.subtype (galUnits.{0} K Ksep)) :=
  isDiscreteRep_res_subtype _ _
end Local
end GroundTheory.ProfCoh


