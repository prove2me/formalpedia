-- Prove2me | solution 1 for GlobalTheory.KS.Model.HxiT_gal_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:06.180207+00:00
-- url     : https://prove2.me/submissions/549bcd82-a12b-4479-b27f-2b7458e2c314

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Theorems.hex_3e.hex_88.Thm_GlobalTheory_KS_Model_opT_comm_pull
import Theorems.hex_f2.hex_1c.Thm_GlobalTheory_KS_Model_galMap_matBC
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KS
open GlobalTheory.KS.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
variable (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E]
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
namespace GlobalTheory.KS.Model
theorem _root_.solution {A : Over S} [GrpObj A] (act : OActN O A) (p : S ⟶ Spec (CommRingCat.of k)) {m : ℕ}
    (ε : Matrix (Fin m) (Fin m) O →₀ E) (d : ℕ) (t i : ℤ) (σ : Ω ≃ₐ[k] Ω)
    (x : HEt l E (GlobalTheory.Et.geom Ω ((pow A m).hom ≫ p)) (i + d) t)
    (hx : x ∈ HxiT l act p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ε d t i) :
    galEt l E Ω ((pow A m).hom ≫ p) (i + d) t σ x ∈ HxiT l act p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ε d t i := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (opT_comm_pull l act p _ ε (i + d) t _ (galMap_matBC Ω act p σ) y).symm⟩
end GlobalTheory.KS.Model
