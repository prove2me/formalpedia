-- Prove2me | solution 1 for Formalism.L2.DIV.mk_card_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:38:58.78616+00:00
-- url     : https://prove2.me/submissions/e8ce11c0-d1be-4fef-81e8-5db9ba24d07e

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_e4.hex_3a.Thm_Formalism_L2_DIV_mk_isLattice
import Theorems.hex_91.hex_03.Thm_Formalism_L2_DIV_mk_finrank
import Theorems.hex_56.hex_2c.Thm_Formalism_L2_DIV_mkAct_injective
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hM : Formalism.HermitianLatticeCounting.S6.MinkowskiBound) (Λ : Submodule (𝓞 E) (Fin n → E))
    (hΛ : Submodule.IsLattice E Λ) (Γ : Subgroup (GL (Fin n) E)) (hfin : Finite Γ) (hst : Γ ≤ stabGL Λ) :
    Nat.card Γ ∣ minkNum (Module.finrank ℚ E * n) := by
  have hlat := mk_isLattice Λ hΛ
  have hfree : Module.Free ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) := Submodule.IsLattice.free ℚ _
  have hfinm : Module.Finite ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) := Submodule.IsLattice.finite ℚ _
  let b := Module.finBasisOfFinrankEq ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) (mk_finrank Λ hΛ)
  let φ : Γ →* GL (Fin (Module.finrank ℚ E * n)) ℤ :=
    (Units.map ((LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom :
      Module.End ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) →* _)).comp
      (((mkAct Λ).comp (Subgroup.inclusion hst)).toHomUnits)
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h1 : LinearMap.toMatrixAlgEquiv b (mkAct Λ (Subgroup.inclusion hst x)) =
        LinearMap.toMatrixAlgEquiv b (mkAct Λ (Subgroup.inclusion hst y)) := congrArg Units.val hxy
    have h2 : mkAct Λ (Subgroup.inclusion hst x) = mkAct Λ (Subgroup.inclusion hst y) :=
      (LinearMap.toMatrixAlgEquiv b).injective h1
    exact Subgroup.inclusion_injective hst (mkAct_injective Λ hΛ.span_eq_top h2)
  have hcard : Nat.card Γ = Nat.card φ.range := Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv
  have hfr : Finite φ.range := Finite.of_equiv _ (MonoidHom.ofInjective hφ).toEquiv
  rw [hcard]
  exact hM _ φ.range hfr
end Formalism.L2.DIV
