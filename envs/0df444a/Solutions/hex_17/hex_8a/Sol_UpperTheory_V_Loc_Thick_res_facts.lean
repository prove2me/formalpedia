-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.res_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:48.127481+00:00
-- url     : https://prove2.me/submissions/018ce009-a7c9-40c0-a325-684d1e3e98d0

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_75.hex_ea.Thm_UpperTheory_V_Loc_Thick_isCrys_res_iff
import Theorems.hex_dd.hex_a0.Thm_UpperTheory_V_Loc_Thick_isDR_res_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_DRFil_isDR_of_isCrys
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_4d.hex_8a.Thm_GlobalTheory_Per_TiedRestrict_restrict_crys_deRham
import Theorems.hex_7c.hex_98.Thm_UpperTheory_V_Loc_tiedP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [FiniteDimensional LL V]
  [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V'] [FiniteDimensional LL V']
open GlobalTheory.BKRightExact
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (K K' : FinExt l) (h : K.1 ≤ K'.1) (ρ : Representation LL ↥(GK K) V) :
    (IsCrys ((PP l).PD K) ρ → IsDR ((PP l).PD K) ρ) ∧
      (IsCrys ((PP l).PD K) ρ → IsCrys ((PP l).PD K') (ρ.comp (incl h) : Representation LL ↥(GK K') V)) ∧
      (IsDR ((PP l).PD K') (ρ.comp (incl h) : Representation LL ↥(GK K') V) → IsDR ((PP l).PD K) ρ) := by
  obtain ⟨T⟩ := tiedP l
  let L : FinExt l := ⟨⊥, inferInstance⟩
  letI : Algebra ↥L.1 LL :=
    ((algebraMap ℚ_[l] LL).comp (IntermediateField.botEquiv ℚ_[l] (Om l)).toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower ℚ_[l] ↥L.1 LL := IsScalarTower.of_algebraMap_eq fun x =>
    (congrArg (algebraMap ℚ_[l] LL) ((IntermediateField.botEquiv ℚ_[l] (Om l)).commutes x)).symm
  haveI : FiniteDimensional ↥L.1 LL := Module.Finite.of_restrictScalars_finite ℚ_[l] _ _
  letI : Module ↥L.1 V := Module.compHom V (algebraMap ↥L.1 LL)
  haveI : IsScalarTower ↥L.1 LL V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower ℚ_[l] ↥L.1 V := IsScalarTower.to₁₂₄ ℚ_[l] ↥L.1 LL V
  haveI : FiniteDimensional ↥L.1 V := Module.Finite.trans LL V
  have := GlobalTheory.Per.TiedRestrict.restrict_crys_deRham l _ _ T K K' L h V (res ↥L.1 ρ)
  refine ⟨fun h => (isDR_res_iff _ ↥L.1 ρ).1
    (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ T K L V _ ((isCrys_res_iff _ ↥L.1 ρ).2 h)).1, fun h1 => ?_, fun h1 => ?_⟩
  · exact (isCrys_res_iff ((PP l).PD K') ↥L.1 (ρ.comp (incl h) : Representation LL ↥(GK K') V)).1
      (this.1 ((isCrys_res_iff _ ↥L.1 ρ).2 h1))
  · have h2 := (isDR_res_iff ((PP l).PD K') ↥L.1 (ρ.comp (incl h) : Representation LL ↥(GK K') V)).2 h1
    exact (isDR_res_iff _ ↥L.1 ρ).1 (this.2.2 h2)
end UpperTheory.V.Loc.Thick
