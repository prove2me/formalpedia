-- Prove2me | Definitions.hex_3d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PolarizedLinkage_PlainRec
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PolarizedLinkage_PlainRec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T09:54:59.599039+00:00
-- url     : https://prove2.me/theorems/3d0d2955-933a-5185-a30c-96b30ad2b1ec
-- title:
--   Plain Rec
-- statement:
--   Definitions and structural lemmas for Plain Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PolarizedLinkage/PlainRec.lean

import Definitions.hex_c8.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AAcrossOf
import Definitions.hex_9d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinUnl
import Definitions.hex_5d.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_UnlFull
import Definitions.hex_f0.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PlainIff
import Definitions.hex_51.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlainTorExistsChars
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolySmulScaleRoots
import Definitions.hex_9e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialOfIsSubquotient
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsExtensionPreservesCuspidal
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_d7.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairIrreducibleUnlinked
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GalOfCusp UpperTheory.Zero.LLC UpperTheory.V.Af UpperTheory.V.Z.Gam
open UpperTheory.GalN.V GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open scoped commutatorElement
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Win.MonodromyFreeReciprocity
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Loc
section WD
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end WD
end UpperTheory.V.Z.Win.MonodromyFreeReciprocity


