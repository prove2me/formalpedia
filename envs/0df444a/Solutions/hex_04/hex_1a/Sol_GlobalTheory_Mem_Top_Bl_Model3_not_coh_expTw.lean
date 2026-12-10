-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model3.not_coh_expTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:19:04.89214+00:00
-- url     : https://prove2.me/submissions/db9dfca0-9e67-454b-8ca8-7388b591e9b2

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
namespace GlobalTheory.Mem.Top.Bl.Model3
theorem _root_.solution (hc) (v : B.places.Pl) :
    ¬ Coh B (expTw B {B.places.resChar v} (Module.finrank ℚ B.LL + 1) hc) := by
  intro h
  obtain ⟨z, hz⟩ := h.roots v
  have hp := B.places.resChar_prime v
  have hz' : IsPrimitiveRoot z (B.places.resChar v ^ (Module.finrank ℚ B.LL + 1)) := by
    have e : (expTw B {B.places.resChar v} (Module.finrank ℚ B.LL + 1) hc).k v = Module.finrank ℚ B.LL + 1 :=
      if_pos (Finset.mem_singleton_self _)
    rwa [e] at hz
  have hpos : 0 < B.places.resChar v ^ (Module.finrank ℚ B.LL + 1) := pow_pos hp.pos _
  have l := IsPrimitiveRoot.lcm_totient_le_finrank hz' hz' (by
    rw [Nat.lcm_self]; exact Polynomial.cyclotomic.irreducible_rat hpos)
  rw [Nat.lcm_self, Nat.totient_prime_pow_succ hp] at l
  have a : Module.finrank ℚ B.LL < B.places.resChar v ^ Module.finrank ℚ B.LL := Nat.lt_pow_self hp.one_lt
  have b : 1 ≤ B.places.resChar v - 1 := by have := hp.two_le; omega
  have := Nat.mul_le_mul_left (B.places.resChar v ^ Module.finrank ℚ B.LL) b
  omega
end GlobalTheory.Mem.Top.Bl.Model3
