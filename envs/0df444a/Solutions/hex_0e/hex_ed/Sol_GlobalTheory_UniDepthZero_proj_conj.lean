-- Prove2me | solution 1 for GlobalTheory.UniDepthZero.proj_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:08:24.970076+00:00
-- url     : https://prove2.me/submissions/44281db7-fe90-40bc-a1eb-7a2be4016ee1

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralAndGoodOfIsSpherical
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsoty
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedNeBotOfFixedVector
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_19.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FixedNeBotOfEquiv_e36500a4a0ecb708
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_86.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMemKOneOfSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.RecT GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UniDepthZero
theorem solution {L : Type} [Field L] [NumberField L] [IsCMField L]
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (i i₀ : L →ₐ[maximalRealSubfield L] v.adicCompletion (maximalRealSubfield L))
    (hi : i = i₀.comp (IsCMField.complexConj L).toAlgHom) (x : AL L) :
    (SplitPlace.proj (⟨v, i⟩ : SplitPlace L)) x = (SplitPlace.proj (⟨v, i₀⟩ : SplitPlace L)) (conjAL L x) := by
  subst hi
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [SplitPlace.proj, conjAL, Algebra.TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
