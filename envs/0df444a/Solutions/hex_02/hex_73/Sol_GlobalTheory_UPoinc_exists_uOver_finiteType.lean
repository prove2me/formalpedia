-- Prove2me | solution 1 for GlobalTheory.UPoinc.exists_uOver_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:46:46.465484+00:00
-- url     : https://prove2.me/submissions/fc72185a-c334-414f-933d-40994406261e

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Theorems.hex_e9.hex_84.Thm_GlobalTheory_UPoinc_uOver_baseChange_iff
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_UPoinc_exists_uOver_id
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_KeyTf_exists_polAV_finiteType_subring
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc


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
variable {Xo : Moduli D l} {c : Coeff l} {R R' : Type} [CommRing R] [CommRing R'] {P : PolAV (Sp R)} {σ : R →+* R'}
  {u : Sp R' ⟶ Xo.XF c}
namespace GlobalTheory.UPoinc
theorem _root_.solution [IsDomain R'] [IsLocalRing R'] (u : Sp R' ⟶ Xo.XF c) :
    ∃ (R : Subring R') (P : PolAV (Sp R)), Algebra.FiniteType ℤ R ∧ UOver Xo c P R.subtype u := by
  obtain ⟨P, hP⟩ := exists_uOver_id u
  obtain ⟨R, P₀, φ, hR, -, hφ, hL⟩ := KeyTf.exists_polAV_finiteType_subring R' P
  exact ⟨R, P₀, hR, (uOver_baseChange_iff hφ hL _).1 hP⟩
end GlobalTheory.UPoinc
