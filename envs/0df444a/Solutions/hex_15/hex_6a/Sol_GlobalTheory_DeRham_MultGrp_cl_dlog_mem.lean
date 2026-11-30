-- Prove2me | solution 1 for GlobalTheory.DeRham.MultGrp.cl_dlog_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:19.91024+00:00
-- url     : https://prove2.me/submissions/f29ac76f-8967-42e6-99db-d89d9578402d

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
import Theorems.hex_49.hex_02.Thm_GlobalTheory_DeRham_MultGrp_coordVal_mul
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_85.hex_5d.Thm_GlobalTheory_Cris_IsMor_of_over
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham GlobalTheory.DeRham.MultGrp
variable {R : Type} [CommRing R]
namespace GlobalTheory.DeRham.MultGrp
theorem _root_.solution : Form.cl _ (dlog R) ∈ primDR (Gm (Sp R)) := by
  intro Y f g
  have m : ∀ f : Y ⟶ Gm (Sp R), IsMor (dp0 R) (gmStr R) (dp0 R) (Y.hom ≫ 𝟙 _) (RingHom.id R) f.left :=
    fun f ↦ IsMor.of_over _ (by rw [← Category.assoc, Over.w])
  let u : (Y ⟶ Gm (Sp R)) → ∀ T : Thick (dp0 R) (Y.hom ≫ 𝟙 _), T.B := fun f T ↦ unitLift ((m f).obj T)
  let a : (Y ⟶ Gm (Sp R)) → ∀ {T T' : Thick (dp0 R) (Y.hom ≫ 𝟙 _)}, (T ⟶ T') → T'.B :=
    fun f _ _ φ ↦ dlogVal ((m f).functor.map φ)
  have hu : ∀ (f : Y ⟶ Gm (Sp R)) (T : Thick (dp0 R) (Y.hom ≫ 𝟙 _)), T.π (u f T) = coordVal (T.x ≫ f.left) := fun f T ↦ π_unitLift ((m f).obj T)
  have ha : ∀ (f : Y ⟶ Gm (Sp R)) {T T' : Thick (dp0 R) (Y.hom ≫ 𝟙 _)} (φ : T ⟶ T'), a f φ ∈ T'.J :=
    fun f _ _ φ ↦ dlogVal_mem ((m f).functor.map φ)
  have hb : ∀ (f : Y ⟶ Gm (Sp R)) {T T' : Thick (dp0 R) (Y.hom ≫ 𝟙 _)} (φ : T ⟶ T'),
      dpExp T'.δ (a f φ) * φ.φ (u f T) = u f T' :=
    fun f _ _ φ ↦ exp_dlogVal ((m f).functor.map φ)
  have hun : ∀ T : Thick (dp0 R) (Y.hom ≫ 𝟙 _), IsUnit (T.π (u f T * u g T)) := fun T ↦ by
    rw [map_mul, hu, hu]; exact (isUnit_coordVal _).mul (isUnit_coordVal _)
  choose c hc hc' using fun T ↦ exists_log T (hun T) (v := u (f * g) T)
    (by rw [map_mul, hu, hu, hu, coordVal_mul])
  have key : H1.mk _ ((m (f * g)).coef.pullbackOneCocycle (dlog R).1) =
      H1.mk _ ((m f).coef.pullbackOneCocycle (dlog R).1 + (m g).coef.pullbackOneCocycle (dlog R).1) := by
    refine H1.mk_eq_mk.2 ⟨c, ?_⟩
    funext T T' φ
    change (c T' - φ.φ (c T) : T'.B) = a (f * g) φ - (a f φ + a g φ)
    have h1 := φ.mem (hc T)
    have := log_unique T' (u := φ.φ (u f T * u g T)) (by rw [← φ.comm]; exact (hun T).map _)
      (add_mem (hc T') (add_mem (ha f φ) (ha g φ))) (add_mem (ha (f * g) φ) h1) (by
        rw [exp_add _ (hc T') (add_mem (ha f φ) (ha g φ)), exp_add _ (ha f φ) (ha g φ),
          exp_add _ (ha (f * g) φ) h1, ← map_exp φ (hc T), _root_.mul_assoc (dpExp _ (a (f * g) φ)),
          ← map_mul, hc', hb, ← hc', ← hb f φ, ← hb g φ, map_mul]
        ring)
    linear_combination this
  rw [map_add] at key
  exact key
end GlobalTheory.DeRham.MultGrp
