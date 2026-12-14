-- Prove2me | Definitions.hex_37.hex_5a.Def_DSubmissionMultiscaleAuxIndex2
-- name    : DSubmissionMultiscaleAuxIndex2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:51:41.089392+00:00
-- url     : https://prove2.me/theorems/375a70ca-4d54-5411-94eb-cc5972e436a0
-- title:
--   D module Submission.Multiscale.AuxIndex
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2
import Definitions.hex_9f.hex_24.Def_DSubmissionRippleRoleMoves

set_option autoImplicit false

/-! # The explicit numbering of auxiliary slots

Inside slots come first, ordered by position with the pivot `p₀` skipped, so
that the endpoint bundle axes `[0, h)` are inside axes. Out slots follow,
ordered by position and then by the binary code of the nonzero letter offset
(code minus one). The planner computes flag tapes and
charts with these formulas. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
variable (S : Shape)

/-- Out slots before position `p`. -/
def outOffset (p : Fin S.L) : ℕ := ∑ q ∈ univ.filter (fun q : Fin S.L => q < p), (2 ^ S.r q - 1)
def outTotal : ℕ := ∑ q : Fin S.L, (2 ^ S.r q - 1)
def auxDim : ℕ := S.outTotal + (S.L - 1)

theorem outOffset_add_le_of_lt {p q : Fin S.L} (h : p < q) :
    S.outOffset p + (2 ^ S.r p - 1) ≤ S.outOffset q := by
  have hins : univ.filter (fun q' : Fin S.L => q' ≤ p) =
      insert p (univ.filter fun q' : Fin S.L => q' < p) := by
    ext x; simp [le_iff_lt_or_eq, or_comm]
  have hnot : p ∉ univ.filter fun q' : Fin S.L => q' < p := by simp
  have : S.outOffset p + (2 ^ S.r p - 1) =
      ∑ q' ∈ univ.filter (fun q' : Fin S.L => q' ≤ p), (2 ^ S.r q' - 1) := by
    rw [hins, sum_insert hnot, outOffset, add_comm]
  rw [this, outOffset]
  apply sum_le_sum_of_subset
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact lt_of_le_of_lt hx h

theorem outOffset_add_le_total (p : Fin S.L) :
    S.outOffset p + (2 ^ S.r p - 1) ≤ S.outTotal := by
  have hnot : p ∉ univ.filter fun q' : Fin S.L => q' < p := by simp
  rw [outOffset, add_comm, ← sum_insert (f := fun q => 2 ^ S.r q - 1) hnot, outTotal]
  exact sum_le_sum_of_subset (subset_univ _)

theorem loc_pos {k : ℕ} (y : Bits k) (hy : y ≠ 0) : 1 ≤ (bits k).loc y := by
  have h0 : (bits k).loc 0 = 0 := by simp [bits_loc]
  by_contra h
  exact hy ((bits k).inj (by omega))

theorem loc_lt {k : ℕ} (y : Bits k) : (bits k).loc y < 2 ^ k := (bits k).bd y

/-- The raw slot numbering. -/
noncomputable def auxVal : S.Aux → ℕ
  | .inl ⟨p, y⟩ => (S.L - 1) + (S.outOffset p + ((bits (S.r p)).loc y.1 - 1))
  | .inr p => if p.1.val < S.p₀.val then p.1.val else p.1.val - 1

theorem auxVal_out_lt (p : Fin S.L) (y : {y : S.Letter p // y ≠ 0}) :
    S.auxVal (.inl ⟨p, y⟩) < (S.L - 1) + (S.outOffset p + (2 ^ S.r p - 1)) := by
  have h1 := loc_pos y.1 y.2
  have h2 := loc_lt y.1
  simp only [auxVal]; omega

theorem auxVal_lt (a : S.Aux) : S.auxVal a < S.auxDim := by
  rcases a with ⟨p, y⟩ | ⟨p, hp⟩
  · have := S.auxVal_out_lt p y
    have := S.outOffset_add_le_total p
    unfold auxDim; omega
  · have h1 := p.isLt
    have h2 := S.p₀.isLt
    have h3 : p.val ≠ S.p₀.val := fun h => hp (Fin.ext h)
    simp only [auxVal, auxDim]; split_ifs <;> omega

theorem auxVal_injective : Function.Injective S.auxVal := by
  rintro (⟨p, y⟩ | ⟨p, hp⟩) (⟨q, z⟩ | ⟨q, hq⟩) h
  · rcases lt_trichotomy p q with hpq | rfl | hpq
    · have h1 := S.auxVal_out_lt p y
      have h2 := S.outOffset_add_le_of_lt hpq
      simp only [auxVal] at h h1; omega
    · have h1 := loc_pos y.1 y.2
      have h2 := loc_pos z.1 z.2
      simp only [auxVal] at h
      have : y = z := Subtype.ext ((bits (S.r p)).inj (by omega))
      rw [this]
    · have h1 := S.auxVal_out_lt q z
      have h2 := S.outOffset_add_le_of_lt hpq
      simp only [auxVal] at h h1; omega
  · have h1 := loc_pos y.1 y.2
    have h3 : q.val ≠ S.p₀.val := fun h => hq (Fin.ext h)
    have h4 := q.isLt
    simp only [auxVal] at h; split_ifs at h <;> omega
  · have h1 := loc_pos z.1 z.2
    have h3 : p.val ≠ S.p₀.val := fun h => hp (Fin.ext h)
    have h4 := p.isLt
    simp only [auxVal] at h; split_ifs at h <;> omega
  · have h3 : p.val ≠ S.p₀.val := fun h => hp (Fin.ext h)
    have h4 : q.val ≠ S.p₀.val := fun h => hq (Fin.ext h)
    simp only [auxVal] at h
    have : p.val = q.val := by split_ifs at h <;> omega
    have : p = q := Fin.ext this
    subst this; rfl

theorem card_letter (p : Fin S.L) : Fintype.card (S.Letter p) = 2 ^ S.r p := by
  simp [Letter, Space, F]

theorem card_aux : Fintype.card S.Aux = S.auxDim := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_subtype_compl, Fintype.card_unique, card_letter, Fintype.card_fin]
  rfl

/-- The numbering of auxiliary slots. -/
noncomputable def auxIndex : S.Aux ≃ Fin S.auxDim :=
  Equiv.ofBijective (fun a => ⟨S.auxVal a, S.auxVal_lt a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => S.auxVal_injective (congrArg Fin.val h), by
        rw [card_aux, Fintype.card_fin]⟩)

theorem auxIndex_out (p : Fin S.L) (y : S.Letter p) (hy : y ≠ 0) :
    (S.auxIndex (.inl ⟨p, ⟨y, hy⟩⟩)).val = (S.L - 1) + (S.outOffset p + ((bits (S.r p)).loc y - 1)) := by
  rfl

theorem auxIndex_in (p : Fin S.L) (hp : p ≠ S.p₀) :
    (S.auxIndex (.inr ⟨p, hp⟩)).val =
      (if p.val < S.p₀.val then p.val else p.val - 1) := by
  rfl

/-- The ambient dimension: one query slot plus the auxiliary slots equals the
number of symbols. -/
theorem card_sym : Fintype.card S.Sym = S.auxDim + 1 := by
  rw [Fintype.card_sigma]
  simp only [card_letter]
  have hL : 1 ≤ S.L := Nat.lt_of_le_of_lt (Nat.zero_le _) S.p₀.isLt
  have : ∑ p : Fin S.L, 2 ^ S.r p = ∑ p : Fin S.L, ((2 ^ S.r p - 1) + 1) :=
    sum_congr rfl fun p _ => (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  rw [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    auxDim, outTotal]
  omega

end Multiscale.Shape


