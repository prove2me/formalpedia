-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpInj.le_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:43.91309+00:00
-- url     : https://prove2.me/submissions/5f8adf89-d214-4ba8-879f-62d0393bd673

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSumsStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNorm
import Theorems.hex_5e.hex_ba.Thm_GlobalTheory_LevelHecke_UpInj_mem_of_one
import Theorems.hex_d9.hex_4d.Thm_GlobalTheory_LevelHecke_UpInj_f_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.UpInj
variable {R V k W : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k] [AddCommGroup W] [Module k W]
  {res : R →+* k} {t : R} {Λ : Submodule R V} {π : V → W}
namespace GlobalTheory.LevelHecke.UpInj
theorem _root_.solution (hs : Function.Surjective res) {q q' : Pr R V k} (ho : q.Ok res) (hk : q.IsKer Λ)
    (ho' : q'.Ok res) (hk' : q'.IsKer Λ) {e e' : V} (he : q.f e = 1) (he' : q'.f e' = 1) (h : e - e' ∈ Λ)
    (y : V) (hy : y ∈ q.L) : y ∈ q'.L ∧ q'.f y = q.f y := by
  have m := mem_of_one ho he
  have m' := mem_of_one ho' he'
  obtain ⟨a, ha⟩ := hs (q.f y)
  have h1 : y - a • e ∈ Λ := (hk _).2 ⟨sub_mem hy (q.L.smul_mem _ m), by
    rw [f_sub ho hy (q.L.smul_mem _ m), ho.smul _ _ m, he, ha, mul_one, sub_self]⟩
  have h2 : y - a • e' ∈ Λ := by
    have := add_mem h1 (Λ.smul_mem a h)
    rwa [smul_sub, sub_add_sub_cancel] at this
  obtain ⟨h3, h4⟩ := (hk' _).1 h2
  have h5 : y ∈ q'.L := by
    have := add_mem h3 (q'.L.smul_mem a m')
    rwa [sub_add_cancel] at this
  refine ⟨h5, ?_⟩
  rw [f_sub ho' h5 (q'.L.smul_mem _ m'), ho'.smul _ _ m', he', mul_one, ha] at h4
  exact sub_eq_zero.1 h4
end GlobalTheory.LevelHecke.UpInj
