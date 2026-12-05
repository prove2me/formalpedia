-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.regularParameterSystems_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:38.297556+00:00
-- url     : https://prove2.me/submissions/3ab640b4-461f-4a2c-9d26-7d7c6b6287c0

import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Regular.IsSMulRegular
import Theorems.hex_ba.hex_72.Thm_WeilConjectures_PoincareDuality_TraceFK_regularParameters_exchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.regularParameterSystems_exchange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open Relation RingTheory.Sequence Submodule IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK

theorem radical_ofList_eq_maximalIdeal {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (rs : List R) (hr : IsRegular R rs)
    (hd : ringKrullDim R = rs.length) : (Ideal.ofList rs).radical = maximalIdeal R := by
  let I := Ideal.ofList rs
  have hI : I ≠ ⊤ := fun h ↦ hr.top_ne_smul (by
    change (⊤ : Submodule R R) = I • ⊤
    rw [h, top_smul])
  have hd' : ringKrullDim (R ⧸ I) + rs.length = 0 + rs.length := by
    calc
      _ = ringKrullDim R := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hr
      _ = _ := hd.trans (zero_add _).symm
  have : Ring.KrullDimLE 0 (R ⧸ I) := Ring.krullDimLE_iff.mpr
    (ENat.WithBot.add_natCast_cancel.mp hd').le
  have : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  obtain ⟨n, hn⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I
  refine le_antisymm ((maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr (le_maximalIdeal hI)) ?_
  intro x hx
  exact ⟨n, hn (Ideal.pow_mem_pow hx n)⟩

/-- Exchanging regular systems of parameters -/
theorem _root_.solution {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {n : ℕ} (hd : ringKrullDim R = n)
    {a b : List R} (ha : IsRegular R a) (hb : IsRegular R b)
    (hla : a.length = n) (hlb : b.length = n) :
    ReflTransGen (fun s t ↦ RegularParameterStep R s t ∧
      (Ideal.ofList s).radical = maximalIdeal R ∧ (Ideal.ofList t).radical = maximalIdeal R) a b := by
  have hc := regularParameters_exchange n ha hb hla hlb
  clear hb hlb
  have hpath : b.length = n ∧ ReflTransGen (fun s t ↦ RegularParameterStep R s t ∧
      (Ideal.ofList s).radical = maximalIdeal R ∧ (Ideal.ofList t).radical = maximalIdeal R) a b := by
    induction hc with
    | refl => exact ⟨hla, .refl⟩
    | @tail s t _ hst ih =>
      have ht : t.length = n := by
        cases hst
        simpa only [List.length_append, List.length_cons] using ih.1
      have hsr : IsRegular R s := by cases hst with | replace _ _ _ _ hs _ => exact hs
      have htr : IsRegular R t := by cases hst with | replace _ _ _ _ _ hrTarget => exact hrTarget
      exact ⟨ht, ih.2.tail ⟨hst,
        radical_ofList_eq_maximalIdeal s hsr (hd.trans (congrArg Nat.cast ih.1).symm),
        radical_ofList_eq_maximalIdeal t htr (hd.trans (congrArg Nat.cast ht).symm)⟩⟩
  exact hpath.2

end WeilConjectures.PoincareDuality.TraceFK

end
