-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:41.445475+00:00
-- url     : https://prove2.me/submissions/a0d16342-9df6-4a18-8f7d-59c7294e4807

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
namespace GlobalTheory.RigidGeneric
theorem _root_.solution {X X' Y Y' W' : Scheme.{0}} {L : LB X} {L' : LB X'} {M : LB Y} {M' : LB Y'} (l : L.IsLB)
    (l' : L'.IsLB) (m : M.IsLB) (m' : M'.IsLB) {ψ : Y ⟶ X} {p : W' ⟶ X'} {g : W' ⟶ Y'} {g' : Y' ⟶ W'}
    (e : g ≫ g' = 𝟙 _) {Φ : Y' ⟶ Y} {v : LB.Iso M (L.pull ψ)} (hv : PGen v) {w₀ : LB.Iso M' (M.pull Φ)} (h₀ : PGen w₀)
    {w : LB.Iso (L'.pull p) (M'.pull g)} (hw : PGen w) {v' : LB.Iso M' (L'.pull (g' ≫ p))}
    (hv' : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : L'.ι) (i : M'.ι), p (g' (r z)) ∈ L'.U j → r z ∈ M'.U i →
      Geo.Tor.gw v' r z j i = (Geo.Tor.gw w (r ≫ g') z i (fun _ => j))⁻¹) (F : W' ⟶ X) (hF : F = g ≫ Φ ≫ ψ) :
    ∃ u : LB.Iso (L'.pull p) (L.pull F), u.IsGen ∧ ∀ (k : ℕ) (σ : H0 L k) (σ' : H0 L' k) (a : H0 M k) (a' : H0 M' k),
      Pulls v σ a → Pulls w₀ a a' → Pulls v' σ' a' → ∀ (Z : Scheme.{0}) (r : Z ⟶ W') (z : Z) (j : L.ι) (j' : L'.ι),
        F (r z) ∈ L.U j → p (r z) ∈ L'.U j' →
        sw (r ≫ F) z σ j = (Geo.Tor.gw u r z j (fun _ => j') ^ k).val * sw (r ≫ p) z σ' j' := by
  subst hF
  obtain ⟨w₁, T₁⟩ := exists_comp m v w₀ hv h₀ l m'
  have h₁ := T₁.pgen_comp m hv h₀
  obtain ⟨u, T⟩ := exists_comp m' w₁ w h₁ hw l (pull_isLB l' p)
  refine ⟨u, (isGen_iff u).2 (T.pgen_comp m' h₁ hw), fun k σ σ' a a' i₁ i₂ i₃ Z r z j j' hj hj' => ?_⟩
  obtain ⟨i, hi⟩ := exists_chart m' (g (r z))
  have hp : p (g' (g (r z))) ∈ L'.U j' := by
    show (g ≫ g' ≫ p) (r z) ∈ _
    rw [← Category.assoc, e, Category.id_comp]; exact hj'
  have e₁ := (i₁.comp T₁ m i₂) Z (r ≫ g) z j i hj hi
  have e₂ := i₃ Z (r ≫ g) z j' i hp hi
  rw [hv' Z (r ≫ g) z j' i hp hi, Category.assoc, Category.assoc, ← Category.assoc g, e, Category.id_comp,
    Category.comp_id] at e₂
  rw [Category.assoc] at e₁
  rw [e₁, e₂, T Z r z j i (fun _ => j') hj hi (mem_pull.2 hj'), mul_pow, Units.val_mul, inv_pow, _root_.mul_assoc,
    Units.mul_inv_cancel_left]
end GlobalTheory.RigidGeneric
