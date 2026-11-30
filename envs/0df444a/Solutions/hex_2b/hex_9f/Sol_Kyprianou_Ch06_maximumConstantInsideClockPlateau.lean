-- Prove2me | solution 1 for Kyprianou.Ch06.maximumConstantInsideClockPlateau
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:11:56.231253+00:00
-- url     : https://prove2.me/submissions/6eb33af6-802d-4034-96fa-e1ee5ef40324

import Theorems.hex_ec.hex_79.Thm_Kyprianou_Ch06_strictPassagePrefixSupremumSplit
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- The running maximum cannot increase within the interior of a clock plateau. -/
theorem solution {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hsupp : HasLocalTimeSupportAtMaximum X L w)
    (a t u : NNReal) (hat : a ≤ t) (htu : t < u)
    (hL : L a w = L u w) :
    runningMaximum X t w = runningMaximum X a w := by
  have hnonempty (v : NNReal) : ((fun r => X r w) '' Icc 0 v).Nonempty :=
    ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
  have hm : runningMaximum X a w ≤ runningMaximum X t w :=
    csSup_le_csSup (hb t) (hnonempty a) (image_mono (Icc_subset_Icc_right hat))
  apply le_antisymm _ hm
  by_contra! hlt
  obtain ⟨x,hax,hxt⟩ := exists_between hlt
  let tau : WithTop NNReal := sInf ((fun r : NNReal => (r:WithTop NNReal)) ''
    {r | 0 < r ∧ x < X r w})
  have hsplit := strictPassagePrefixSupremumSplit (fun r => X r w) x hr hb
  have ht : tau ≤ (t : WithTop NNReal) := hsplit.2.1 t hxt
  have htop : tau ≠ ⊤ := ne_of_lt (lt_of_le_of_lt ht (WithTop.coe_lt_top t))
  obtain ⟨r,hrtau⟩ : ∃ r : NNReal, tau = (r : WithTop NNReal) := by
    cases he : tau with
    | top => exact (htop he).elim
    | coe r => exact ⟨r,rfl⟩
  have hrt : r ≤ t := WithTop.coe_le_coe.mp (hrtau ▸ ht)
  have hxr : x ≤ X r w := (hsplit.2.2 r t hrtau hrt).1
  have har : a < r := by
    by_contra! hra
    have hle : X r w ≤ runningMaximum X a w :=
      le_csSup (hb a) ⟨r,⟨zero_le,hra⟩,rfl⟩
    linarith
  have hcontact : X r w = runningMaximum X r w := by
    apply le_antisymm (le_csSup (hb r) ⟨r,⟨zero_le,le_rfl⟩,rfl⟩)
    apply csSup_le (hnonempty r)
    rintro _ ⟨v,hv,rfl⟩
    rcases lt_or_eq_of_le hv.2 with hvr | hvr
    · by_contra! hh
      have hv0 : 0 < v := by
        by_contra! hn
        have hvz : v = 0 := le_antisymm hn zero_le
        change X r w < X v w at hh
        rw [hvz] at hh
        have hle : X 0 w ≤ runningMaximum X a w :=
          le_csSup (hb a) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
        linarith
      have hle : tau ≤ (v:WithTop NNReal) :=
        sInf_le ⟨v,⟨hv0,lt_of_le_of_lt hxr hh⟩,rfl⟩
      rw [hrtau] at hle
      exact (not_le_of_gt hvr) (WithTop.coe_le_coe.mp hle)
    · subst v
      exact le_rfl
  exact (Kyprianou.Ch06.Bridges.clockPlateauInteriorNoContactV2
    X L w a r u (L a w) har (hrt.trans_lt htu) ⟨rfl,hL.symm⟩ hsupp) hcontact
