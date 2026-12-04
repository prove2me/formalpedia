-- Prove2me | Definitions.hex_7f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFullSetCompEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFullSetCompEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:37:01.151372+00:00
-- url     : https://prove2.me/theorems/7f17bfb5-5556-5c17-a069-4515ef4cec0f
-- title:
--   Is Full Set Comp Equiv
-- statement:
--   Definitions and structural lemmas for Is Full Set Comp Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsFullSetCompEquiv.lean

import Mathlib
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
namespace GlobalTheory.LevDict
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.DrinLev.HT GlobalTheory.UPel.HT.WPart
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow}
  {i₀ : Fin D.a} {πw : WProj D b i₀} {N : ℕ} {T : Type} [CommRing T] [Algebra Ow T]
  {o : Obj b N (spMap (algebraMap Ow T))} {H : VarpiDivModule p Ow T}
def ptImg (wp : WPart πw o H) {k : ℕ} (h : H.G.A k →ₐ[T] T) : Sp T ⟶ o.A.left :=
  spMap ((h.comp (wp.iH.app k : wp.G.A k →ₐ[T] H.G.A k)).toRingHom) ≫ (wp.t.y k).left
end GlobalTheory.LevDict
namespace GlobalTheory.LevDict
open GlobalTheory.UPel.HT GlobalTheory.DrinLev.HT
theorem isFullSet_comp_equiv {S : Scheme.{0}} {Z : Over S} {J J' : Type} {P : J → (𝟙_ (Over S) ⟶ Z)}
    (h : GlobalTheory.DrinLev.IsFullSet Z P) (e : J' ≃ J) : GlobalTheory.DrinLev.IsFullSet Z (P ∘ e) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(Equiv.finite_iff e).2 h1, ?_, fun c f => ?_⟩
  · rw [Nat.card_congr e]; exact h2
  · rw [h3 c f]
    exact (finprod_comp_equiv e (f := fun i => c.ev (P i) f)).symm
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {S : Scheme.{0}}
  {s : S ⟶ Sp R}
def htLevelAct {o : Obj b N s} {w : Ideal (𝓞 D.F)} {m : ℕ} {e : D.O} (L : HTLevel o w m e)
    (g : GL (Fin D.n) (𝓞 D.F ⧸ w ^ m)) : HTLevel o w m e where
  α x := L.α (g.val.mulVec x)
  map_add x y := by rw [Matrix.mulVec_add]; exact L.map_add _ _
  map_smul c x := by rw [Matrix.mulVec_smul]; exact L.map_smul _ _
  full := by
    obtain ⟨G, β, hβ, hf⟩ := L.full
    exact ⟨G, fun x => β (GlobalTheory.VDiv.glEquiv g x), fun x => hβ (GlobalTheory.VDiv.glEquiv g x), isFullSet_comp_equiv hf (GlobalTheory.VDiv.glEquiv g).toEquiv⟩
end GlobalTheory.LevDict


