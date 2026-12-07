-- Prove2me | solution 1 for GOSNIZK.CircuitZK.wi_two_openings
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:09:17.454273+00:00
-- url     : https://prove2.me/submissions/d49e9f7e-9aa6-4a36-8522-ce9bcc4643b7

import Mathlib
import Definitions.hex_c9.hex_0c.Def_GOSNIZK_CircuitZK_Scheme

set_option autoImplicit false

namespace GOSW
open GOSNIZK.CircuitZK

theorem main {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]
    [Fintype Rp] [Nonempty Rp]
    (S : Scheme N R C CK XK TK Rp Pf) (hTO : S.PerfectTrapdoorOpening) (hWI : S.PerfectWI)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) (m m' : ZMod N) (hm : m = 0 ∨ m = 1)
    (hm' : m' = 0 ∨ m' = 1) (r r' : R) (h : S.com kt.1 m r = S.com kt.1 m' r') :
    (PMF.uniformOfFintype Rp).map (S.P01 kt.1 m r) = (PMF.uniformOfFintype Rp).map (S.P01 kt.1 m' r') := by
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
  · -- both open to 0: go through a trapdoor 1-opening
    have h1 := hTO kt hkt 0 r 1
    have a := hWI kt hkt r _ h1.symm
    have b := hWI kt hkt r' _ (h.symm.trans h1.symm)
    rw [a, b]
  · exact hWI kt hkt r r' h
  · exact (hWI kt hkt r' r h.symm).symm
  · have h0 := hTO kt hkt 1 r 0
    have a := hWI kt hkt _ r h0
    have b := hWI kt hkt _ r' (h0.trans h)
    rw [← a, ← b]

end GOSW

open GOSNIZK.CircuitZK in
theorem solution {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]
    [Fintype Rp] [Nonempty Rp]
    (S : Scheme N R C CK XK TK Rp Pf) (hTO : S.PerfectTrapdoorOpening) (hWI : S.PerfectWI)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) (m m' : ZMod N) (hm : m = 0 ∨ m = 1)
    (hm' : m' = 0 ∨ m' = 1) (r r' : R) (h : S.com kt.1 m r = S.com kt.1 m' r') :
    (PMF.uniformOfFintype Rp).map (S.P01 kt.1 m r) = (PMF.uniformOfFintype Rp).map (S.P01 kt.1 m' r') :=
  GOSW.main S hTO hWI kt hkt m m' hm hm' r r' h
