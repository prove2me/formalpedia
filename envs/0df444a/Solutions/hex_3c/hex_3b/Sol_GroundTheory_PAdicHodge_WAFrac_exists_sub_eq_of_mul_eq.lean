-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_sub_eq_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:11:26.175207+00:00
-- url     : https://prove2.me/submissions/ad6ae6c3-566b-4e7f-9bf7-7ffa227b3b1e

import Mathlib
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_fc.hex_6b.Thm_GroundTheory_PAdicHodge_WAFrac_galois_sub_of_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {G R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    {t : R} [IsLocalization.Away t S] (hinj : Function.Injective (algebraMap R S))
    (gR : G → R →+* R) (gS : G → S →+* S) (hfg : ∀ σ x, gS σ (algebraMap R S x) = algebraMap R S (gR σ x))
    (hgS : ∀ σ, Function.Injective (gS σ)) {a b β : R} (hb : b ≠ 0) {m : ℕ} (hβ : β * b = t ^ m * a)
    (T : G → R) (hrel : ∀ σ, gR σ a * b - a * gR σ b = T σ * gR σ b * b) :
    ∃ u : S, ∀ σ, gS σ u - u = algebraMap R S (T σ) := by
  set f := algebraMap R S
  set v := IsLocalization.Away.invSelf t (S := S)
  have hvt : f t * v = 1 := IsLocalization.Away.mul_invSelf t
  refine ⟨f β * v ^ m, fun σ => ?_⟩
  have hu : f β * v ^ m * f b = f a := by
    have e : f β * v ^ m * f b = f (β * b) * v ^ m := by rw [map_mul]; ring
    rw [e, hβ, map_mul, map_pow]
    calc f t ^ m * f a * v ^ m = (f t * v) ^ m * f a := by ring
      _ = f a := by rw [hvt, one_pow, one_mul]
  have hfb : f b ≠ 0 := fun h0 => hb (hinj (by rw [h0, map_zero]))
  exact galois_sub_of_mul_eq f (gR σ) (gS σ) (hfg σ) hfb
    (fun h0 => hfb (hgS σ (by rw [h0, map_zero]))) (hrel σ) hu
end GroundTheory.PAdicHodge.WAFrac
