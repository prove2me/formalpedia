-- Prove2me | solution 1 for GlobalTheory.EtC.ChernSpec.firstChernClassTateTwist_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:59.424027+00:00
-- url     : https://prove2.me/submissions/207d5e87-908a-4555-949c-07cf720a679a

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
import Theorems.hex_51.hex_33.Thm_GlobalTheory_EtC_ChernSpec_rep_unique
import Theorems.hex_82.hex_e1.Thm_GlobalTheory_EtC_ChernSpec_rep_comp
import Theorems.hex_ee.hex_73.Thm_GlobalTheory_EtC_ChernSpec_face_forms
import Theorems.hex_44.hex_63.Thm_GlobalTheory_EtC_firstChernClassTateTwist_cocycle_representative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ChernSpec
open GlobalTheory.EtC.ClsSpec
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.EtC.ChernSpec
theorem _root_.solution (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (L : E' ⟶ ofCat (glCat 1)) (hE' : Inv q E') :
    pull _ f _ _ (c1 q L) = c1 q (f ≫ L) := by
  have hE : Inv q E := fun U ⟨x⟩ => hE' U ⟨x.map f⟩
  obtain ⟨γ, hγ, h0, h1, h2⟩ := firstChernClassTateTwist_cocycle_representative q hE' L
  obtain ⟨γ', hγ', h0', h1', h2'⟩ := firstChernClassTateTwist_cocycle_representative q hE (f ≫ L)
  obtain ⟨k0, k1, k2⟩ := rep_comp q f L γ.1 h0 h1 (face_forms q L γ.1 h2)
  have key := rep_unique q hE (f ≫ L) _ γ'.1 k0 k1 k2 h0' h1' (face_forms q (f ≫ L) γ'.1 h2')
  rw [← hγ, ← hγ']
  change CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains (ZMod q)).map f)) γ (zero_add 2)) = _
  congr 1
  exact Cocycle.ext key
end GlobalTheory.EtC.ChernSpec
