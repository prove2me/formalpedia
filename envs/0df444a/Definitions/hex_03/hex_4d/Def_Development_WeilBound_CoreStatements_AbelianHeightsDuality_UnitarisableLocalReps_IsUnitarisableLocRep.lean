-- Prove2me | Definitions.hex_03.hex_4d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitarisableLocalReps_IsUnitarisableLocRep
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitarisableLocalReps_IsUnitarisableLocRep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:17:04.315547+00:00
-- url     : https://prove2.me/theorems/034d181d-c9d6-5c0c-8a36-f27d2170385a
-- title:
--   Is Unitarisable Loc Rep
-- statement:
--   Definitions and structural lemmas for Is Unitarisable Loc Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitarisableLocalReps/IsUnitarisableLocRep.lean

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_72.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisable
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.UnitaryBC
open scoped GlobalTheory.CuspRep.CuspidalL2GL
namespace PositivityTheory.PRW.SatakeDual
section Transport
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {n : ℕ}
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
end Transport
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
abbrev invW (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) : GL (Fin a) (w.adicCompletion E) ≃* GL (Fin a) (w.adicCompletion E) :=
  ConjPlace.invT (RingEquiv.refl (w.adicCompletion E)) a
end PositivityTheory.PRW.SatakeDual
end


