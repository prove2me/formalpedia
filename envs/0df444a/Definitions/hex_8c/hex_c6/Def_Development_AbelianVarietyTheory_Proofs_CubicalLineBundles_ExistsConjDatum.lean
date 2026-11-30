-- Prove2me | Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjDatum
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:50.971536+00:00
-- url     : https://prove2.me/theorems/8cc6eb56-415d-4f4f-a2a8-cea42ca90da1
-- title:
--   Exists Conj Datum
-- statement:
--   Definitions and structural lemmas for Exists Conj Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsConjDatum.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CM.ConjDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem bar_bar (H : Host E) (a : 𝓞 E) : H.bar (H.bar a) = a := by
  apply RingOfIntegers.ext
  rw [H.bar_eq, H.bar_eq, IsCMField.complexConj_apply_apply]
theorem emb_bar (H : Host E) (τ : E →+* ℂ) (a : 𝓞 E) :
    τ ((H.bar a : 𝓞 E) : E) = starRingEnd ℂ (τ (a : E)) := by
  rw [H.bar_eq, IsCMField.complexEmbedding_complexConj]
def ConjLat {H : Host E} (D : Datum H) : Type := D.La
instance {H : Host E} (D : Datum H) : AddCommGroup (ConjLat D) := D.acg
instance {H : Host E} (D : Datum H) : Module (𝓞 E) (ConjLat D) :=
  Module.compHom D.La (H.bar : 𝓞 E →+* 𝓞 E)
def toLat {H : Host E} (D : Datum H) : ConjLat D ≃+ D.La := AddEquiv.refl _
theorem toLat_smul {H : Host E} (D : Datum H) (s : 𝓞 E) (a : ConjLat D) :
    toLat D (s • a) = H.bar s • toLat D a := rfl
theorem finite {H : Host E} (D : Datum H) : Module.Finite (𝓞 E) (ConjLat D) := by
  have := D.fin
  let f : D.La →ₛₗ[(H.bar : 𝓞 E →+* 𝓞 E)] ConjLat D :=
    { toFun := (toLat D).symm
      map_add' := map_add _
      map_smul' := fun s a => by
        apply (toLat D).injective
        rw [toLat_smul]
        simp [bar_bar] }
  exact Module.Finite.of_surjective f (toLat D).symm.surjective
theorem projective {H : Host E} (D : Datum H) : Module.Projective (𝓞 E) (ConjLat D) := by
  have := D.proj
  have i1 : RingHomInvPair (H.bar : 𝓞 E →+* 𝓞 E) (H.bar : 𝓞 E →+* 𝓞 E) :=
    ⟨RingHom.ext (bar_bar H), RingHom.ext (bar_bar H)⟩
  let f : D.La ≃ₛₗ[(H.bar : 𝓞 E →+* 𝓞 E)] ConjLat D :=
    { (toLat D).symm with
      map_smul' := fun s a => by
        apply (toLat D).injective
        rw [toLat_smul]
        simp [bar_bar] }
  exact Module.Projective.of_equiv f
theorem finrank_eq {H : Host E} (D : Datum H) :
    Module.finrank (𝓞 E) (ConjLat D) = Module.finrank (𝓞 E) D.La := by
  unfold Module.finrank
  rw [rank_eq_of_equiv_equiv H.bar (toLat D) H.bar.bijective (toLat_smul D)]
def conj {H : Host E} (D : Datum H) : Datum H where
  La := ConjLat D
  fin := finite D
  proj := projective D
  EF := D.EF
  alt := D.alt
  unimod := D.unimod
  adj := fun a x y => D.adj (H.bar a) x y
  p := D.q
  q := D.p
  rank := by rw [finrank_eq, D.rank]; push_cast; ring
  dom := by
    obtain ⟨J, h1, h2, h3, h4⟩ := D.dom
    refine ⟨J, h1, h2, h3, fun a A t hA ht => h4 (H.bar a) A t hA ?_⟩
    rw [ht]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [emb_bar, Complex.conj_conj, add_comm]
end GlobalTheory.CM.ConjDatum
namespace GlobalTheory.CM
end GlobalTheory.CM
end


