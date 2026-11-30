-- Prove2me | solution 1 for GlobalTheory.SteinFibre.mem_under_fromSpec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:30.922388+00:00
-- url     : https://prove2.me/submissions/ce48947c-1e2f-4440-a1e3-4d63403b5e9e

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {X : Scheme.{0}} {W : X.Opens} (hW : IsAffineOpen W)
    (y : Spec Γ(X, W)) (hy : hW.fromSpec y ∈ W) (t : Γ(X, ⊤)) :
    t ∈ under (hW.fromSpec y) ↔ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t ∈ y.asIdeal := by
  haveI : y.asIdeal.IsPrime := y.isPrime
  letI : Algebra Γ(X, W) (X.presheaf.stalk (hW.fromSpec y)) :=
    X.presheaf.algebra_section_stalk ⟨_, hy⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (hW.fromSpec y)) y.asIdeal :=
    hW.isLocalization_stalk' y hy
  have h := IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (hW.fromSpec y)) y.asIdeal
    (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t)
  rw [mem_under_iff, ← X.presheaf.germ_res_apply (homOfLE le_top) _ hy t]
  change ¬ IsUnit (algebraMap Γ(X, W) (X.presheaf.stalk (hW.fromSpec y)) _) ↔ _
  rw [h]
  simp [Ideal.primeCompl]
end GlobalTheory.SteinFibre
