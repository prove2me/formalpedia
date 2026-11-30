-- Prove2me | Definitions.hex_ad.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_RmapsEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_RmapsEx
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:03:39.176373+00:00
-- url     : https://prove2.me/theorems/adce27ff-12ea-57a8-99ba-5059909b394c
-- title:
--   Rmaps Ex
-- statement:
--   Definitions and structural lemmas for Rmaps Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/RmapsEx.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_8e.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SinfExt
import Definitions.hex_94.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_TupNOfRep
import Definitions.hex_36.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LamComap
import Definitions.hex_e3.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpoCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
noncomputable def rm_cc (O : Type) [CommRing O] (D q n : ℕ) : Sinf O Unit D q n →ₐ[O] abelian₂ O Unit D :=
  { (MvPowerSeries.constantCoeff : Sinf O Unit D q n →+* abelian₂ O Unit D) with
    commutes' := fun c => by
      rw [MvPowerSeries.algebraMap_apply]
      exact MvPowerSeries.constantCoeff_C _ }


