-- Prove2me | solution 1 for GlobalTheory.TrEll.finite_of_eventually_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:12.984627+00:00
-- url     : https://prove2.me/submissions/2147cf54-ad9a-4556-a0ed-ce90aa88dec0

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_b3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalClassTermEqVolumeMulProdOrbitalIntegralsStatement
import Definitions.hex_64.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryTorusNormClassesAtAllPlacesStatement
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalUnitaryClassesIffLocalClassFamiliesStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
import Definitions.hex_0e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinsumRestrictedFamilyEqProdFinsum
import Definitions.hex_ea.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCharpolyKernelEqStableOrbitalIntegrals
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt (ratClass classKernel)
namespace GlobalTheory.TrEll
theorem _root_.solution {V Y : Type} [Finite Y] {C : V → Type} [∀ v, One (C v)] [∀ v, Finite (C v)]
    {X : ∀ v, Set (C v)} {p : (∀ v, X v) × Y → Prop} (A : Set {q // p q})
    (h : ∀ᶠ v in cofinite, ∀ i ∈ A, (i.1.1 v).1 = 1) : A.Finite := by
  have : Finite {v | ¬ ∀ i ∈ A, (i.1.1 v).1 = 1} := eventually_cofinite.1 h
  refine Set.Finite.of_finite_image
    (f := fun i : {q // p q} => ((fun v : {v | ¬ ∀ i ∈ A, (i.1.1 v).1 = 1} => i.1.1 v), i.1.2)) (Set.toFinite _)
    fun i hi j hj e => Subtype.ext (Prod.ext (funext fun v => ?_) (congrArg Prod.snd e :))
  by_cases hv : ∀ i ∈ A, (i.1.1 v).1 = 1
  · exact Subtype.ext ((hv i hi).trans (hv j hj).symm)
  · exact congrFun (congrArg Prod.fst e) ⟨v, hv⟩
end GlobalTheory.TrEll
