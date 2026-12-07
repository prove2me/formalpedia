-- Prove2me | solution 1 for PositivityTheory.QuaternionShaBounds.ShaAssumptions.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:54.326638+00:00
-- url     : https://prove2.me/submissions/4994973c-a28f-4f57-8d37-74b4120c3b33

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
import Theorems.hex_5c.hex_0a.Thm_UpperTheory_V_Base_cycU_le_levU
import Theorems.hex_5b.hex_a2.Thm_UpperTheory_V_Kum_restrMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank
  UpperTheory.V.Base
open UpperTheory.V.ZK
open PositivityTheory PositivityTheory.QuaternionShaBounds PositivityTheory.QuaternionShaBounds.ShaAssumptions
variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.QuaternionShaBounds.ShaAssumptions
theorem _root_.solution (E : ℕ) {n m : ℕ} (h : n ≤ m) (ψ : Kum.Un L Ω l n → QZ l)
    (hψ : ψ ∈ Kum.EqHom l (Kum.Un L Ω l n) (qzG L Ω l (E : ℤ))) :
    ∃ ψ' ∈ Kum.EqHom l (Kum.Un L Ω l m) (qzG L Ω l (E : ℤ)),
      Kum.restr ℤ_[l] (QZ l) (cycU_le_levU l ⊤ m) ψ' = Kum.restr ℤ_[l] (QZ l) (cycU_le_levU l ⊤ n) ψ ∧
      ∀ u, ∃ v, ψ' u = ψ v :=
  ⟨Kum.restr ℤ_[l] (QZ l) (Kum.levU_anti (l := l) ⊤ h) ψ,
    (Kum.restrMem L Ω l _ _ _ ℤ_[l] (QZ l) _).2.1 ⟨ψ, hψ, rfl⟩, rfl, fun _ => ⟨_, rfl⟩⟩
end PositivityTheory.QuaternionShaBounds.ShaAssumptions
