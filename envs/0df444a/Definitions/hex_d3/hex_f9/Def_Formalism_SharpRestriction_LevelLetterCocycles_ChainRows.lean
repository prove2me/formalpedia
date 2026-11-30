-- Prove2me | Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:49:33.144897+00:00
-- url     : https://prove2.me/theorems/d3f99d10-e722-53aa-badd-a8f80d4e1447
-- title:
--   Chain Rows
-- statement:
--   Definitions and structural lemmas for Chain Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ChainRows.lean

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions
structure RowsAllN : Prop where
  bloch_kato_dropping_admitted : ∀ D : D7, LocalSituation.Conclusion5 D
  bloch_kato_rank_admitted : ∀ D : D7, LocalSituation.adm5 D
  euler_characteristic_admitted : ∀ D : D7, LocalSituation.adm6 D
  bloch_kato_exactness_admitted : ∀ D : D7, LocalSituation.adm7 D
  tate_duality_admitted : ∀ D : D7, LocalSituation.adm8 D
  selmer_control_admitted : ∀ D : D7, RamifiedCoefficientChains.adm11 D
  automorphic_lift_admitted : ∀ D : D7, RamifiedCoefficientChains.adm12 D
  hecke_eigenvalue_admitted : ∀ D : D7, RamifiedCoefficientChains.adm13 D
  frobenius_semilinearity_admitted : ∀ D : D7, RamifiedCoefficientChains.adm15 D
  crystalline_dimension_admitted : ∀ D : D7, TruncatedSeriesCountingBounds.adm8 D
  dimension_formula_admitted : ∀ D : D7, TruncatedSeriesCountingBounds.adm9 D
  galois_invariants_admitted : ∀ D : D7, TruncatedSeriesCountingBounds.adm10 D
  dual_rank_formula_admitted : ∀ D : D7, TruncatedSeriesCountingBounds.adm15 D
  period_ring_admitted : ∀ D : D7, TruncatedSeriesCountingBounds.adm16 D
  congruence_prime_admitted : ∀ D : D7, ElementDenominator.adm7 D
  local_factor_bound_admitted : ∀ D : D7, ElementDenominator.adm8 D
  ramification_bound_admitted : ∀ D : D7, ElementDenominator.adm11 D
  residual_irreducibility_admitted : ∀ D : D7, ElementDenominator.adm12 D
  wach_filtration_admitted : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), LiftingTheory.adm22 D HW F
  wach_lattice_duality_admitted : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), LiftingTheory.adm23 D HW F
  lattice_saturation_admitted : ∀ D : D7, tableLineDegreeTwo.adm19 D
  fontaine_comparison_admitted : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), tableLineDegreeTwo.adm20 D HW F
  hecke_module_freeness_admitted : ∀ D : D7, tableLineDegreeTwo.adm22 D
  delta_invariant_admitted : ∀ D : D7, WachCoordinates.adm14 D
  fontaine_congruence_admitted : ∀ D : D7, PairedCharacterCondition.FontaineAtPlacesOverL (D := D)
  fontaine_local_admitted : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i
  colength_bound_admitted : ∀ D : D7, LocalTheoryWindows.ArchimedeanSignatureMatching D
  lifting_generators_admitted : ∀ D : D7, LocalTheoryWindows.adm5 D
  unramified_length_admitted : ∀ (D : D7) (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i), EmbeddingTypes.UnramifiedTrivialH1f (D := D) i dc
  crysOn : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), CrysOnCond D HW F
  litFont : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), InvariantsGenerators.LitFont D HW F
  crysIffWD : ∀ D : D7, CrysIffWD D.nd D.naut
  potCrysIffWD : ∀ D : D7, PotCrysIffWD D.nd D.naut
end Formalism.MainNotions.N
end


