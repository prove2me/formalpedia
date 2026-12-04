-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.pulls_of_secScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:06.212532+00:00
-- url     : https://prove2.me/submissions/ab2e575f-5654-4f3d-a299-f7aa59f36235

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_35.hex_da.Thm_GlobalTheory_RigidGeneric_sw_scale
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {W X X' X'' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {k n m : ℕ}
  {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.RigidGeneric
theorem _root_.solution (hL : L.IsLB) {p : X'' ⟶ X} {g : X'' ⟶ X'} {g' : X' ⟶ X''} (e : g' ≫ g = 𝟙 _)
    {w : LB.Iso (L.pull p) (L'.pull g)} {v : LB.Iso L' (L.pull (g' ≫ p))}
    (hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι) (i : L'.ι), p (g' (r z)) ∈ L.U j → r z ∈ L'.U i →
      Geo.Tor.gw v r z j i = (Geo.Tor.gw w (r ≫ g') z i (fun _ => j))⁻¹)
    {a b : H0 L' k} {s : H0 (L.pull p) k} {t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ)))}
    {σ : H0 L k} (hs : Pulls w a s)
    (ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ X'') (z : Z) (j : L.ι), p (r z) ∈ L.U j →
      gs r z (LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)) (t.f fun _ => j) = sw r z s (fun _ => j))
    {q : X'' ⟶ Sp R} {q' : X' ⟶ Sp S} {φ : R →+* S} (hq : g' ≫ q = q' ≫ spMap φ) {c : R}
    (h : GeneratorPullback.SecScal L (fun _ : Fin 1 => p) (fun _ => (k : ℤ)) t (fun _ : Fin 1 => 𝟙 X) (fun _ => (k : ℤ)) σ p (scal q c))
    (hb : fn b = consts L' q' (φ c) * fn a) : Pulls v σ b := fun Z r z j i hj hi => by
  obtain ⟨J, hJ, eJ⟩ := exists_good L hL z (fun _ : Unit => (r ≫ g') ≫ p) (fun _ => j) (fun _ _ _ => rfl) (fun _ => hj)
  have e₁ := ExpInt.secScal_sval h (r ≫ g') z hJ
  rw [sval_of σ _ z J (fun _ => j) (fun _ => by rw [Category.comp_id]; exact eJ ()),
    sval_of t _ z J (fun _ => j) (fun _ => eJ ()), ht Z (r ≫ g') z j hj, ExpInt.gs_scal, Category.assoc r g' q, hq,
    ← Category.assoc, cst_comp, Category.assoc] at e₁
  have e₂ := hs Z (r ≫ g') z i (fun _ => j)
    (by show (g' ≫ g) (r z) ∈ _; rw [e]; exact hi) (mem_pull.2 hj)
  rw [Category.assoc, e, Category.comp_id] at e₂
  rw [hv Z r z j i hj hi, sw_scale hb r z hi, e₂, inv_pow, mul_left_comm, Units.inv_mul_cancel_left]
  exact e₁
end GlobalTheory.RigidGeneric
