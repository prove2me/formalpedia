-- Prove2me | solution 1 for GlobalTheory.UPoinc.UCompact.isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:07:38.128567+00:00
-- url     : https://prove2.me/submissions/4913e02b-76d0-400e-95e5-1dddbad0a8fd

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_1c.hex_74.Thm_GlobalTheory_BaseTransition_ded
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
attribute [instance] UTrait.ring UTrait.dom UTrait.loc
attribute [instance] UCompact.ring
namespace GlobalTheory.UPoinc
namespace UCompact
theorem _root_.solution {Xo : Moduli D l} {c : Coeff l} (C : UCompact Xo c) :
    letI := C.b.toAlgebra
    IsFractionRing C.o c.F := by
  letI := C.b.toAlgebra
  haveI := C.ded
  haveI : FaithfulSMul C.o c.F := (faithfulSMul_iff_algebraMap_injective _ _).2 C.inj
  exact IsFractionRing.of_field _ _ C.frac
end UCompact
end GlobalTheory.UPoinc
