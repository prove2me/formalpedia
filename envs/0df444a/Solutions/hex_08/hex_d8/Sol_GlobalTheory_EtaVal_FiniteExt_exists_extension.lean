-- Prove2me | solution 1 for GlobalTheory.EtaVal.FiniteExt.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:51:59.432105+00:00
-- url     : https://prove2.me/submissions/5aa4a700-85e8-496e-aedb-affc9b94bb26

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FiniteExtensionRamificationEmbedding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EtaVal GlobalTheory.EtaVal.FiniteExt
namespace GlobalTheory.EtaVal.FiniteExt
theorem _root_.solution {A B C : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C]
    (φ : A →+* B) (hφ : Function.Injective φ) (hint : φ.IsIntegral) (e : A →+* C)
    (he : Function.Injective e) (h1 : ∀ a, ‖e a‖ ≤ 1) :
    ∃ g : B →+* C, Function.Injective g ∧ (∀ a, g (φ a) = e a) ∧ ∀ b, ‖g b‖ ≤ 1 := by
  letI : Algebra A B := φ.toAlgebra
  letI : Algebra A C := e.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hint⟩
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hφ
  haveI : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).2 he
  let g : B →ₐ[A] C := IsAlgClosed.lift
  refine ⟨g.toRingHom, ?_, fun a => g.commutes a, fun b => ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := A) ?_
    rw [eq_bot_iff]
    intro a ha
    have : g (algebraMap A B a) = 0 := ha
    rw [g.commutes] at this
    exact he (this.trans (map_zero e).symm)
  · have hb : IsIntegral A (g b) := (Algebra.IsIntegral.isIntegral b).map g
    let v := NormedField.valuation (K := C)
    let e' : A →+* v.integer := e.codRestrict v.integer (fun a => by
      rw [Valuation.mem_integer_iff]
      exact_mod_cast h1 a)
    letI : Algebra A v.integer := e'.toAlgebra
    haveI : IsScalarTower A v.integer C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hb' : IsIntegral v.integer (g b) := hb.tower_top
    have := (Valuation.integer.integers v).isIntegral_iff_v_le_one.1 hb'
    exact_mod_cast this
end GlobalTheory.EtaVal.FiniteExt
