-- Prove2me | Definitions.hex_13.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_PointRepUnramifiedAtAuxiliaryPlace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_PointRepUnramifiedAtAuxiliaryPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:21:36.251427+00:00
-- url     : https://prove2.me/theorems/134612a6-e9eb-5d73-baa1-996a1336c436
-- title:
--   Point Rep Unramified At Auxiliary Place
-- statement:
--   Definitions and structural lemmas for Point Rep Unramified At Auxiliary Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/PointRepUnramifiedAtAuxiliaryPlace.lean

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_33.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCoefOf
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_70.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_LatInt
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_c8.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNontrivialCharacterPgroup
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_2c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_MapApi
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial IsLocalRing UpperTheory.V UpperTheory.V.W Topology
open UpperTheory.V.HV (Coef)
theorem isLocalHom_inclusion_coef_of_le {l : ℕ} [Fact l.Prime] (c c' : Coef l) (hle : c.O ≤ c'.O) :
    IsLocalHom (Subalgebra.inclusion hle).toRingHom := by
  refine RingHom.IsIntegral.isLocalHom ?_ (Subalgebra.inclusion_injective hle)
  intro z
  obtain ⟨p, hp, hpz⟩ := (Algebra.IsIntegral.isIntegral z : IsIntegral ℤ_[l] z)
  refine ⟨p.map (algebraMap ℤ_[l] c.O), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hpz
  exact RingHom.ext fun a => rfl


