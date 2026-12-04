-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpInj.rel_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:59.962485+00:00
-- url     : https://prove2.me/submissions/a6f59f6e-2042-4873-b96e-8ff6e8ed58e6

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSumsStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNorm
import Theorems.hex_5e.hex_ba.Thm_GlobalTheory_LevelHecke_UpInj_mem_of_one
import Theorems.hex_27.hex_56.Thm_GlobalTheory_LevelHecke_UpInj_te_mem
import Theorems.hex_da.hex_84.Thm_GlobalTheory_LevelHecke_UpInj_mem_of_pi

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
theorem _root_.solution (ht : res t = 0) (htf : ∀ x : V, t • x = 0 → x = 0)
    (hsat : ∀ s x, res s ≠ 0 → s • x ∈ Λ → x ∈ Λ) (hr : Red res t Λ π) (q : Pr R V k) :
    ¬ Rel res t Λ π q 0 := by
  rintro ⟨ho, hk, e, he, h⟩
  have := ((hk _).1 (mem_of_pi htf hsat hr (te_mem ht ho hk (mem_of_one ho he)) h)).2
  rw [he] at this
  exact one_ne_zero this
end GlobalTheory.LevelHecke.UpInj
