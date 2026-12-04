-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.til_eq_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:25:58.813673+00:00
-- url     : https://prove2.me/submissions/f965ea5e-9021-4293-95d8-ccb5357e24f5

import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Theorems.hex_28.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_Br_isExt_mul
import Theorems.hex_3f.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_Br_isExt_inv
import Theorems.hex_ba.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Br_isExt_map
import Theorems.hex_b0.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_Br_til_eq_ext
import Theorems.hex_a2.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_Br_til_ext
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7}
variable {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 2000000
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hC : CrdFacts D)
    (hSD : ∀ c, dualSet (sigD D : D.host.E →+* D.host.E) (gramP D) (Tf.clsP.lat c) = (Tf.clsP.lat c : Set (Fin (D.R.N D.R.m - 1) → D.host.E)))
    (hdeg : Module.finrank ℚ D.host.E < (D.mem u).A.T - 1) (v : (D.mem u).A.vT)
    (c c' : (D.fm u).clsP) (h : (D.fm u).til c = (D.fm u).til c') :
    ∃ (δ : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
      (k : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))
      (G : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
      IsExt D Tf.til.z0 (RingHom.id D.host.E) δ ((Tf.til.ga c').1.1 * ((Tf.til.ga c)⁻¹).1.1) ∧
      (∀ x y, hform (sigD D : D.host.E →+* D.host.E) (gramP D) (δ *ᵥ x) (δ *ᵥ y) =
        hform (sigD D : D.host.E →+* D.host.E) (gramP D) x y) ∧
      IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) k G.1 ∧
      G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U ∧
      (Tf.clsP.y c').1.1 * k = δ.map (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) * (Tf.clsP.y c).1.1 := by
  set incl : D.host.E →+* D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F :=
    inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) with hincl
  obtain ⟨δ, hδE, hδi⟩ := til_eq_ext Tf hC hSD hdeg v c c' h
  have hdet : ∀ d : (D.fm u).clsP, IsUnit ((Tf.clsP.y d).1.1).det := fun d =>
    (Matrix.isUnit_iff_isUnit_det _).mp (Tf.clsP.y d).1.isUnit
  have ext_of : ∀ d : (D.fm u).clsP, ∃ Gd : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F),
      IsExt D Tf.til.z0 incl (Tf.clsP.y d).1.1 Gd.1 := by
    intro d
    obtain ⟨g, hg, hu⟩ := til_ext Tf incl (Tf.clsP.y d).1.1
    exact ⟨((Matrix.isUnit_iff_isUnit_det g).mpr (hu (hdet d))).unit, hg⟩
  obtain ⟨Gc, hGc⟩ := ext_of c
  obtain ⟨Gc', hGc'⟩ := ext_of c'
  have e1 := Tf.tilAd.til_ad c Gc hGc
  have e2 := Tf.tilAd.til_ad c' Gc' hGc'
  rw [← h] at e2
  have hGc1 : Gc = bc incl (Tf.til.ga c).1 * ((Tf.cls D.R.m le_rfl (Or.inr rfl)).y ((D.fm u).til c)).1 *
      ((Tf.tilAd.ka c).1)⁻¹ := eq_mul_inv_of_mul_eq e1.symm
  have hGc2 : Gc' = bc incl (Tf.til.ga c').1 * ((Tf.cls D.R.m le_rfl (Or.inr rfl)).y ((D.fm u).til c)).1 *
      ((Tf.tilAd.ka c').1)⁻¹ := eq_mul_inv_of_mul_eq e2.symm
  set Γ := bc incl (Tf.til.ga c').1 * (bc incl (Tf.til.ga c).1)⁻¹ with hΓ
  refine ⟨δ, ((Tf.clsP.y c').1.1)⁻¹ * δ.map incl * (Tf.clsP.y c).1.1, Gc'⁻¹ * Γ * Gc, hδE, hδi, ?_, ?_, ?_⟩
  · have hinv : IsExt D Tf.til.z0 incl ((Tf.clsP.y c').1.1)⁻¹ (Gc'⁻¹).1 :=
      isExt_inv hGc' (Units.inv_mul Gc') (Matrix.mul_nonsing_inv _ (hdet c'))
    have hΓ1 : (Γ.1 : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) =
        ((Tf.til.ga c').1.1 * ((Tf.til.ga c)⁻¹).1.1).map incl := by
      rw [hΓ, Units.val_mul, Matrix.map_mul]
      congr 1
    have hG : IsExt D Tf.til.z0 incl (δ.map incl) Γ.1 := by rw [hΓ1]; exact isExt_map hδE
    rw [Units.val_mul, Units.val_mul]
    exact isExt_mul (isExt_mul hinv hG) hGc
  · have : Gc'⁻¹ * Γ * Gc = (Tf.tilAd.ka c').1 * ((Tf.tilAd.ka c).1)⁻¹ := by
      rw [hGc1, hGc2, hΓ]; group
    rw [this]
    exact Subgroup.mul_mem _ (Tf.tilAd.ka c').2 (Subgroup.inv_mem _ (Tf.tilAd.ka c).2)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet c'), Matrix.one_mul]
end Formalism.L2.GlobalTheoryTheory.Br
