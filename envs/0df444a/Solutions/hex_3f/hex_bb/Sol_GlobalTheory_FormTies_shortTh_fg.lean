-- Prove2me | solution 1 for GlobalTheory.FormTies.shortTh_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:22.887302+00:00
-- url     : https://prove2.me/submissions/b75b3f21-3740-49a7-9e96-53e1214b6dcf

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Theorems.hex_2b.hex_d7.Thm_GlobalTheory_FormTies_runScalar_kappa_ne_zero
import Theorems.hex_dd.hex_b3.Thm_GlobalTheory_FormTies_shortTh_fg_of_Thc_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
variable {D : D7}
variable {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.FormTies
theorem _root_.solution (X : WeightAlgebra.PJ D B P6 j) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) {p : ℕ} (hp : 0 < p)
    (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) (hM : Submodule.IsLattice B.KO (B.Mlat j ka))
    (h2 : WeightAlgebra.H2 X (scalOfP B hinj EX p ka wL wF T) ka wL wF) : (X.shortTh ka).FG :=
  shortTh_fg_of_Thc_le X ka (runScalar_kappa_ne_zero hinj EX hp ka wL wF T) h2.2.2.2 hM.fg
end GlobalTheory.FormTies
