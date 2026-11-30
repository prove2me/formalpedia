-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.Comp.p_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:56.551556+00:00
-- url     : https://prove2.me/submissions/e573b93a-eb57-41c0-8bf8-a96b63f2c078

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_fb.hex_c4.Thm_GlobalTheory_SelmerFlat_Comp_smul_inc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable (O : Type) {O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} (b : ι → O')
variable {O b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
open GlobalTheory.SelmerFlat.Comp
variable (S : Comp O b A A')
namespace GlobalTheory.SelmerFlat.Comp
theorem _root_.solution (hb : Gen O b) (a : ι) (c : O') {d : O} (hd : d ≠ 0) :
    ∃ o : O, ∀ x, d • x = 0 → S.p a (c • S.inc x) = o • x := by
  obtain ⟨s, r, c', hc⟩ := hb d hd c
  by_cases ha : a ∈ s
  · exact ⟨r a, fun x hx => by rw [S.smul_inc hc hx]; exact S.p_sum s (fun a => r a • x) ha⟩
  · exact ⟨0, fun x hx => by rw [S.smul_inc hc hx, zero_smul]; exact S.p_sum_not s (fun a => r a • x) ha⟩
end GlobalTheory.SelmerFlat.Comp
