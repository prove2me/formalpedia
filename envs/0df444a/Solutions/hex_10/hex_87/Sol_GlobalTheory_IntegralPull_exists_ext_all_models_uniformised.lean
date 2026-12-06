-- Prove2me | solution 1 for GlobalTheory.IntegralPull.exists_ext_all_models_uniformised
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:37.515244+00:00
-- url     : https://prove2.me/submissions/d8555c97-016f-4cf3-b48c-452a7c3ca627

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_37.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GeneratesOfNonzeroOnSpecialFibre
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsExtensionAllModelsUniformized
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_bc.hex_05.Thm_GlobalTheory_IntegralPull_exists_index
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_IntegralPull_exists_unif_of_split
import Theorems.hex_56.hex_65.Thm_GlobalTheory_IntegralPull_integral_baseChange
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_UnifAfterExt_exists_split_baseChange
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_38.hex_57.Thm_GlobalTheory_framedPoint_baseChange_laws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.IntegralPull
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), y.IsAlg → ∃ (T' : CDVR) (io' : c.F →+* T'.Fr) (y' : IntFr Xo c T' io') (e' : ℕ), y'.IsAlg ∧ 0 < e' ∧ (∀ I : IntData Xo c T' io' y'.1, ∃ P : PELUnif (maximalIdeal T'.V) I.G, P.TorsionIso) ∧ letI := io.toAlgebra; letI := io'.toAlgebra; ∃ φ : T.Fr →ₐ[c.F] T'.Fr, (∀ a : T.Fr, a ≠ 0 → vV T'.V (φ a) = (e' : ℤ) * vV T.V a) ∧ FrMap φ y.1 y'.1 := by
  intro E _ _ _ H Dw l Xo c T io y hy
  have hy' : T.FinRes := hy
  obtain ⟨y, hft, hint⟩ := y
  have hint0 := hint
  obtain ⟨G, t', m1, m2, -⟩ := hint
  have : Finite (ResidueField T.V) := hy'
  obtain ⟨W', _, _, _, _, _, hfin, hinj, hres, hS⟩ :=
    GlobalTheory.UnifAfterExt.exists_split_baseChange T.V G.G G.semi
  have : CharZero W' := charZero_of_injective_algebraMap hinj
  let T' : Formalism.L2.Pj.CDVR :=
    { V := W', cr := inferInstance, dom := inferInstance, dvr := inferInstance, cpl := inferInstance,
      ch0 := inferInstance }
  have hg : Function.Injective ((algebraMap T'.V T'.Fr).comp (algebraMap T.V W')) :=
    (IsFractionRing.injective T'.V T'.Fr).comp hinj
  let ψ : T.Fr →+* T'.Fr := IsFractionRing.lift hg
  have hψ : ∀ a, ψ (algebraMap T.V T.Fr a) = algebraMap T'.V T'.Fr (algebraMap T.V W' a) :=
    fun a => IsFractionRing.lift_algebraMap hg a
  letI := io.toAlgebra
  letI := (ψ.comp io).toAlgebra
  let φ : T.Fr →ₐ[c.F] T'.Fr := { ψ with commutes' := fun _ => rfl }
  obtain ⟨z, hz⟩ := GlobalTheory.FramedBaseChange.exists_frMap GlobalTheory.abelianSchemeLaws_all.1 E H Dw l Xo c T.Fr T'.Fr φ y
  have hzT : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) z := by
    unfold FromTest at hft ⊢
    obtain ⟨p, φ0, y0, h0⟩ := hft
    exact ⟨p, φ.comp φ0, y0, ((GlobalTheory.framedPoint_baseChange_laws E H Dw l Xo c).2.1 _ _ _ φ0 φ y0 y z h0).1 hz⟩
  have hzI : Integral T' (ψ.comp io) z :=
    integral_baseChange T T' io (ψ.comp io) (algebraMap T.V W') hinj φ (fun a => hψ a) y z hz hint0
  have : Module.Finite T.V W' := hfin
  have : FaithfulSMul T.V W' := (faithfulSMul_iff_algebraMap_injective T.V W').mpr hinj
  have : IsLocalHom (algebraMap T.V W') := inferInstance
  obtain ⟨r, hr0, hr⟩ := exists_index (K' := T.Fr) (K'' := T'.Fr) (algebraMap T.V W') ψ hψ
  have hx : z.x = spMap ψ ≫ y.x := hz.1
  refine ⟨T', ψ.comp io, ⟨z, hzT, hzI⟩, r, hres, hr0, ?_, φ, fun a _ => hr a, hz⟩
  intro I'
  exact exists_unif_of_split T T' (algebraMap T.V W') ψ hψ m1 m2 hx I'.m1 I'.m2 hS
