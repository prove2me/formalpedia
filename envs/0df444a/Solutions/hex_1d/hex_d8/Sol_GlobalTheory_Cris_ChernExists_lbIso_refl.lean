-- Prove2me | solution 1 for GlobalTheory.Cris.ChernExists.lbIso_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:32.423427+00:00
-- url     : https://prove2.me/submissions/121ef898-759d-4fd3-9909-b7c1f5336faa

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)
namespace GlobalTheory.Cris.ChernExists
theorem _root_.solution {L : LB X} (hL : L.IsLB) : LBIso L L := by
  refine ⟨⟨fun p ↦ L.g p.1 p.2⟩, fun p q ↦ ?_⟩
  have rr : ∀ {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(X, U)ˣ),
      res h' (res h a) = res (h'.trans h) a := fun h h' a ↦ Units.ext (by
    change (X.presheaf.map _ ≫ X.presheaf.map _).hom a.val = _
    rw [← X.presheaf.map_comp]; rfl)
  let W := L.U p.1 ⊓ L.U p.2 ⊓ (L.U q.1 ⊓ L.U q.2)
  have a1 : W ≤ L.U p.1 := inf_le_left.trans inf_le_left
  have a2 : W ≤ L.U p.2 := inf_le_left.trans inf_le_right
  have b1 : W ≤ L.U q.1 := inf_le_right.trans inf_le_left
  have b2 : W ≤ L.U q.2 := inf_le_right.trans inf_le_right
  have e1 := congrArg (res (le_inf (le_inf a1 a2) b2)) (hL.cocycle p.1 p.2 q.2)
  have e2 := congrArg (res (le_inf (le_inf a1 b1) b2)) (hL.cocycle p.1 q.1 q.2)
  simp only [map_mul, rr] at e1 e2
  change res (le_inf a1 a2) (L.g p.1 p.2) = res (le_inf a1 b1) (L.g p.1 q.1) *
    (res (le_inf a2 b2) (L.g p.2 q.2))⁻¹ * res (le_inf b1 b2) (L.g q.1 q.2)
  rw [mul_right_comm, e2, ← e1, mul_inv_cancel_right]
end GlobalTheory.Cris.ChernExists
