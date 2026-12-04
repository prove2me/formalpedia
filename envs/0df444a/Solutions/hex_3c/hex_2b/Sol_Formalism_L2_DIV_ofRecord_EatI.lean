-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_EatI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:42.4433+00:00
-- url     : https://prove2.me/submissions/c57d5b4c-d382-438c-8490-e6aee49a36b2

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_59.hex_0b.Thm_Formalism_L2_DIV_ofRecord_w
import Theorems.hex_64.hex_cc.Thm_Formalism_L2_DIV_ofRecord_ordP
import Theorems.hex_65.hex_4b.Thm_Formalism_L2_DIV_ofRecord_FOrb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
open Classical
include hh
namespace Formalism.L2.DIV
theorem _root_.solution (hDel : D.s.Del = (Del : ℚ)) (hEta : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) (K : Consts) (c : ErrC)
    {j : ℕ} (hj : 1 ≤ j) : (ofRecord D L Del h0).EatI c.c6 K.dl1 K.dl2 j p = EatI L K c j p := by
  have hS : (ofRecord D L Del h0).Sc = L.Sc := by
    rw [L.Sc_eq, hDel]
    unfold NumDatum.Sc
    push_cast
    rfl
  have hE : (ofRecord D L Del h0).eta = L.etaSz := hEta.symm
  have kA : (ofRecord D L Del h0).kindA p = kindA D p := rfl
  have kB : (ofRecord D L Del h0).kindBC p = kindBC D p := rfl
  have kT : (ofRecord D L Del h0).topsBC p = topsBC D p := by
    unfold NumDatum.topsBC Formalism.BasicNotions.topsBC
    rw [kB]
    ext z
    constructor <;> intro hz <;> rw [Finset.mem_filter] at hz ⊢ <;> exact hz
  have s1 : (∑ z ∈ kindA D p, (ofRecord D L Del h0).FOrb j p z) = ∑ z ∈ kindA D p, FOrb D j p z :=
    Finset.sum_congr rfl (fun z _ => ofRecord_FOrb D L Del h0 hh hj z)
  have s2 : (∑ z ∈ kindBC D p, (ofRecord D L Del h0).w j z) = ∑ z ∈ kindBC D p, wPl D j z :=
    Finset.sum_congr rfl (fun z _ => ofRecord_w D L Del h0 hj z)
  have hX : (ofRecord D L Del h0).EatX c.c6 j p = EatX L c j p := by
    have hc : (ofRecord D L Del h0).IsCs p ↔ IsCs D p := by
      unfold NumDatum.IsCs IsCs
      rw [hh]
      exact Iff.rfl
    unfold NumDatum.EatX EatX
    by_cases h : IsCs D p
    · rw [if_pos (hc.2 h), if_pos h, kB, s2]
      rfl
    · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
  unfold NumDatum.EatI EatI
  rw [hX, kA, kB, kT, s1, s2, ofRecord_ordP D L Del h0 hh, hS, hE]
  rfl
end Formalism.L2.DIV
