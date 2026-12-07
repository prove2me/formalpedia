-- Prove2me | solution 1 for PositivityTheory.QuaternionShaBounds.ClassGroupInjection.theta_prod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:04:52.70232+00:00
-- url     : https://prove2.me/submissions/e65e0f2f-fc8c-4706-9d2d-70551f6b1fb7

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_a8.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_MinusLenLeOfCl
import Definitions.hex_f5.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycMemPrincIff
import Mathlib
import Definitions.hex_dd.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycRange
import Definitions.hex_95.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalQuot
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_10.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClMapBasic
import Definitions.hex_56.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClProd
import Definitions.hex_08.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClSubUniv
import Definitions.hex_3c.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_LenOfCard
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullMem
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_76.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_RingEquivalences_OrderOfOneAddPrimePowZmodPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base
open UpperTheory.V.ZK
open PositivityTheory PositivityTheory.QuaternionShaBounds PositivityTheory.QuaternionShaBounds.ClassGroupInjection
theorem solution {C M ι : Type} [CommGroup C] [AddCommGroup M] (θ : C → M) (h : ∀ a b, θ (a * b) = θ a + θ b)
    (s : Finset ι) (f : ι → C) (n : ι → ℤ) : θ (∏ i ∈ s, f i ^ n i) = ∑ i ∈ s, n i • θ (f i) := by
  classical
  let ψ : Additive C →+ M := AddMonoidHom.mk' (fun c => θ (Additive.toMul c)) (fun a b => h _ _)
  have hz : ∀ (c : C) (k : ℤ), θ (c ^ k) = k • θ c := fun c k => by
    have := map_zsmul ψ k (Additive.ofMul c)
    simpa [ψ] using this
  induction s using Finset.induction_on with
  | empty =>
    have := h 1 1
    simpa using this
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h, ih, hz]
