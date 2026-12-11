-- Prove2me | Definitions.hex_f3.hex_ea.Def_SQChunk047
-- name    : SQChunk047
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:12:54.094659+00:00
-- url     : https://prove2.me/theorems/f3eaf6e9-0eea-5fec-9d88-37b14a91255e
-- title:
--   SQChunk047
-- statement:
--   SQChunk047 following staged handoff handoffs/squareexp/chunk_47.lean. Square-exponent chunk 47 continuing the OAI SpectralBooks MatrixExponent assembly; depends on published Def_SQChunk002, 009, 011, 013, 018, 019, 034, 041, 042, 043, 045 and now-published Def_SQChunk046 (job bcb83614 PUBLISHED tid e2b7b8e4). Sandbox-validated under Lean v4.33.1.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_47.lean (gate run139).

import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Definitions.hex_08.hex_7d.Def_SQChunk019
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_ea.hex_04.Def_SQChunk041
import Definitions.hex_2a.hex_0d.Def_SQChunk042
import Definitions.hex_24.hex_db.Def_SQChunk043
import Definitions.hex_c4.hex_e9.Def_SQChunk045
import Definitions.hex_e2.hex_b7.Def_SQChunk046
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Processor.WindowSize -/

section
/-! # Finite size estimates before the working width is chosen -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Controller
variable {F : Type} [Field F] [Fintype F] {N l d B n r h C : ℕ}

theorem Bank.data_le_budget (M : Bank (Fin n)) (F : Type) [Field F] [Fintype F] :
    Fintype.card M.Data ≤ M.budget F := by
  simp only [Bank.Data, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Bank.budget]
  apply Finset.sum_le_sum
  intro i _
  have : 0 < templateCost F := by unfold templateCost; positivity
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ this)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

namespace Window

theorem position_card (n r a h : ℕ) :
    Fintype.card (Position n r a h) = (r ^ n) ^ 2 * 2 ^ n * h * a := by
  simp [Position, Packet, Template, Label, Spectral.Cube]
  ring

theorem position_bound (hp : (r ^ n) ^ 2 * 2 ^ n * h ≤ C * N * d) :
    Fintype.card (Position n r (rounds n r h (12 * (C * N * d))) h) ≤ 13 * C * N * d := by
  let M := (r ^ n) ^ 2 * 2 ^ n * h
  rw [position_card]
  have he : rounds n r h (12 * (C * N * d)) = 12 * (C * N * d) / M + 1 := by
    simp [rounds, Label, Spectral.Cube, M]
  rw [he]
  change M * (12 * (C * N * d) / M + 1) ≤ _
  rw [mul_add, mul_one]
  exact (Nat.add_le_add (Nat.mul_div_le _ _) hp).trans_eq (by ring)

variable (P : Format N l d n r h)

theorem total_positions (hpos : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d)
    (hB : B * d ≤ 4 * r) : Fintype.card (Position n r (B * P.count) h) ≤ 52 * C * N * r := by
  calc
    _ = B * Fintype.card (Position n r P.count h) := by rw [position_card, position_card]; ring
    _ ≤ B * (13 * C * N * d) := Nat.mul_le_mul_left _ hpos
    _ = 13 * C * N * (B * d) := by ring
    _ ≤ 13 * C * N * (4 * r) := Nat.mul_le_mul_left _ hB
    _ = _ := by ring

variable (hp : Fintype.card (Position n r (B * P.count) h) ≤ 52 * C * N * r)

include hp in
theorem packet_bound (hh : 0 < h) : Fintype.card (Packet n r (B * P.count)) ≤ 52 * C * N * r := by
  refine le_trans ?_ hp
  rw [Fintype.card_prod (Packet n r (B * P.count))]
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

include hp in
theorem rows_bound (hh : 0 < h) (hr : 0 < r) : r ^ 2 * packetRows P B ≤ 52 * C * N := by
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    _ = (PacketKernel.templates n r * r ^ 3) * (B * P.count) := by unfold packetRows; ring
    _ ≤ (r ^ n) ^ 2 * (B * P.count) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = Fintype.card (Packet n r (B * P.count)) := by simp [Packet, Template, Label, pow_two]
    _ ≤ _ := packet_bound P hp hh

include hp in
theorem guess_bound (hl : l ≤ N) (hr : 0 < r) :
    Fintype.card (XIn P B) ≤ (16 + 104 * C) * N := by
  have hs : Fintype.card (SlotKey.Domain n r (B * P.count) h) ≤ 104 * C * N := by
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = (Fintype.card (SlotKey n r) / r * r) * (B * P.count * h) := by
        simp only [SlotKey.Domain, Fintype.card_prod, Fintype.card_fin, SlotKey.count]
        ring
      _ ≤ Fintype.card (SlotKey n r) * (B * P.count * h) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = 2 * Fintype.card (Position n r (B * P.count) h) := by
        simp only [SlotKey, Position, Packet, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      _ ≤ 2 * (52 * C * N * r) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have hi : Fintype.card (PinIndex.Domain N l r) ≤ l + 12 * N := by
    simp only [PinIndex.Domain, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [show 4 * N / r * (3 * r) = 3 * (4 * N / r * r) by ring]
    have := Nat.div_mul_le_self (4 * N) r
    omega
  rw [Fintype.card_sum, Fintype.card_sum (α := PinIndex.Domain N l r), add_mul]
  have ht : Fintype.card (Machine.Ports N l l) ≤ 3 * N := by simp [Machine.Ports]; omega
  omega

end Window
end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-!
# A single working width at each sufficiently large scale

The number of lanes exceeds the length of the processor by a
polylogarithmic factor. Packet slots and private bits are counted
per worker, before any diagram is chosen.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Controller Filter
variable {F : Type} [Field F] [Fintype F] {N l d B n r h C Q w W : ℕ}

private theorem rough_keys (hn : 2 ≤ n) (hr : 1 ≤ r) (hp : r ^ (16 * n) ≤ N) :
    3 * r * Fintype.card (Name n r) ≤ 9 * (6 + 2 * 2 ^ n) * N ∧
    Fintype.card (Query n r) ≤ 9 * (6 + 2 * 2 ^ n) * N := by
  let T := (r ^ n) ^ 2
  have ht (j : ℕ) (hj : j ≤ n * 2) : r ^ j ≤ T := by
    unfold T; rw [← pow_mul]
    exact Nat.pow_le_pow_right hr hj
  have h₁ : r * r ^ n ≤ T := by rw [← pow_succ']; exact ht _ (by omega)
  have h₂ : r ^ n ≤ T := ht _ (by omega)
  have h₃ : r ^ 3 ≤ T := ht _ (by omega)
  have h₄ : 1 ≤ T := ht 0 (by omega)
  have h₅ : r ^ 2 * T ≤ N := by
    unfold T
    rw [← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right hr (by omega)).trans hp
  have ha : Fintype.card (Name n r) + 1 ≤ (6 + 2 * 2 ^ n) * T := by
    rw [name_card]
    change 3 * r * r ^ n + r ^ n + T * 2 ^ n * 2 + r ^ 3 + 1 ≤ _
    nlinarith only [h₁, h₂, h₃, h₄]
  have hb : (3 * r) * (3 * r) * (Fintype.card (Name n r) + 1) ≤ 9 * (6 + 2 * 2 ^ n) * N := by
    calc
      _ ≤ (3 * r) * (3 * r) * ((6 + 2 * 2 ^ n) * T) := Nat.mul_le_mul_left _ ha
      _ = 9 * (6 + 2 * 2 ^ n) * (r ^ 2 * T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₅
  constructor
  · exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_succ _)).trans hb
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ← mul_assoc]
    exact hb

private def threshold (A : Expansion F n h) (C : ℕ) :=
  100000000 + 3 * n + 9 * (6 + 2 * 2 ^ n) + (16 + 104 * C) +
  PacketKernel.rate A + PacketKernel.batchRate A + 512 * PacketKernel.rowSize A +
  36 * Fintype.card A.I + 15 * PacketKernel.frameRate A * (52 * C + 1) +
  2 * PacketKernel.rowSize A * (52 * C + 1)

private theorem finite_window (P : Format N l d n r h) (A : Expansion F n h) (hn : 2 ≤ n)
    (M : Bank (Fin n)) (S : Controller P A hn M B) (hh : 0 < h)
    (hN : N = 2 ^ w) (hr : 3 ≤ r) (hp : r ^ (16 * n) ≤ N) (hl : l ≤ N)
    (hpos : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d) (hB : B * d ≤ 4 * r)
    (hM : M.budget F ≤ N * w ^ Q) (hT : threshold A C ≤ w)
    (hW : w ≤ W) (hs : W ≤ 2 * w) (hu : 2 ^ W ≤ N * w ^ (Q + 10)) (hd : N * w ^ (Q + 4) ≤ 2 ^ W) :
    Window P A M B C Q w W := by
  unfold threshold at hT
  have hw : 100000000 ≤ w := by omega
  have hNr : 0 < N := by rw [hN]; positivity
  have hNw : w < N := by rw [hN]; exact Nat.lt_two_pow_self
  have hr' : 0 < r := by omega
  have hpow (j : ℕ) (hj : j ≤ 16 * n) : r ^ j ≤ N := (Nat.pow_le_pow_right hr' hj).trans hp
  have hrN : r ≤ N := by simpa using hpow 1 (by omega)
  have hr₂ := hpow 2 (by omega)
  have hr₃ := hpow 3 (by omega)
  have spaces (k : ℕ) (hk : k < Q + 4) : N * w ^ k < 2 ^ W :=
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hk) hNr).trans_le hd
  have hcap : N * w < 2 ^ W := by simpa using spaces 1 (by omega)
  have constant (k : ℕ) (hk : k ≤ w) : k * N ≤ 2 ^ W :=
    (Nat.mul_le_mul_right N hk).trans (by rw [mul_comm]; exact hcap.le)
  have hNV : N ≤ 2 ^ W := by simpa using constant 1 (by omega)
  have htot := Window.total_positions P hpos hB
  have hpack := Window.packet_bound P htot hh
  have hrow := Window.rows_bound P htot hh hr'
  have hrow' : r ^ 2 * (1 + packetRows P B) ≤ (52 * C + 1) * N := by rw [mul_add, add_mul]; omega
  have hpack' : Fintype.card (Packet n r (B * P.count)) < N ^ 3 := by
    apply hpack.trans_lt
    calc
      _ ≤ 52 * C * N * N := Nat.mul_le_mul_left _ hrN
      _ < N * N * N := by gcongr; omega
      _ = _ := by ring
  have hcnt : countWidth P B ≤ 3 * w := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 3, pow_mul, ← hN]
    exact hpack'
  have hc : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ W := by
    rw [Fintype.card_prod, Fintype.card_prod (Class r) A.I, Fintype.card_fin,
      show Fintype.card (Class r) = r ^ 3 by simp [Diagonal.Class]; ring]
    calc
      _ ≤ 9 * (N * Fintype.card A.I * (3 * w)) := by gcongr
      _ = (27 * Fintype.card A.I) * N * w := by ring
      _ ≤ w * N * w := by gcongr; omega
      _ ≤ _ := by rw [show w * N * w = N * w ^ 2 by ring]; exact (spaces 2 (by omega)).le
  have hkeys := rough_keys hn (by omega) hp
  have hkey := constant (9 * (6 + 2 * 2 ^ n)) (by omega)
  refine ⟨hs, hu, ?_, hr, constant _ (by omega), hkeys.1.trans hkey, hc, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, hpos⟩
  · refine ⟨by omega, by omega, hNV, hr', hp.trans hNV, ?_, by omega, ?_, ?_, hkeys.2.trans hkey,
      by omega⟩
    · rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (hpow 5 (by omega))).trans (constant _ (by omega))
    · intro i z
      have hz : A.cross z i ≤ PacketKernel.reserve A := PacketKernel.width_le A z i true
      unfold Expansion.chargeBits PacketKernel.rowSize PacketKernel.prefixSize at *
      omega
    · exact hpack'.trans_le ((Nat.pow_le_pow_left hNV 3).trans
        (Nat.pow_le_pow_right (by positivity) (by decide)))
  · have hsl : 1 + packetRows P B ≤ (52 * C + 1) * N :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans hrow'
    calc
      _ ≤ 2 * ((packetRows P B + 1) * PacketKernel.rowSize A) := (PacketKernel.height_bounds A _).2
      _ ≤ 2 * (((52 * C + 1) * N) * PacketKernel.rowSize A) := by gcongr; omega
      _ = N * (2 * PacketKernel.rowSize A * (52 * C + 1)) := by ring
      _ ≤ N * w := by gcongr; omega
      _ < _ := hcap
  · rw [Fintype.card_prod, PacketKernel.card_spot]
    calc
      _ ≤ 3 * r ^ 2 * (PacketKernel.frameRate A * (1 + packetRows P B) * (1 + countWidth P B)) :=
        Nat.mul_le_mul_left _ (PacketKernel.frame_width A)
      _ = 3 * PacketKernel.frameRate A * (r ^ 2 * (1 + packetRows P B)) * (1 + countWidth P B) := by ring
      _ ≤ 3 * PacketKernel.frameRate A * ((52 * C + 1) * N) * (5 * w) := by gcongr; omega
      _ = (15 * PacketKernel.frameRate A * (52 * C + 1)) * N * w := by ring
      _ ≤ w * N * w := by gcongr; omega
      _ ≤ _ := by rw [show w * N * w = N * w ^ 2 by ring]; exact (spaces 2 (by omega)).le
  · exact (Window.guess_bound P htot hl hr').trans (constant _ (by omega))
  · exact (M.data_le_budget F).trans (hM.trans (spaces Q (by omega)).le)
  · have := S.literal
    omega
  · rw [mul_right_comm]
    exact (Nat.mul_le_mul_left _ hrN).trans (constant _ (by omega))

theorem window (n h C Q : ℕ) (hn : 2 ≤ n) (hh : 0 < h) (hC : 4 ≤ C)
    (A : Expansion F n h) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ fa : Machine.Ports N l l → Label n r,
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ M : Bank (Fin n), M.budget F ≤ N * w ^ Q → Nonempty (Controller P A hn M B) →
          ∃ W, Window P A M B C Q w W := by
  obtain ⟨δ, _, hs⟩ := Diagonal.scales C n h (Fintype.card A.I) hC hn
  filter_upwards [hs, eventually_ge_atTop (threshold A C), eventually_ge_atTop (32 * n),
    poly_bound (Q + 4) 1 (by decide)] with w hs hT hw he
  intro N r d l B fa P M hM hS
  obtain ⟨hd, hd', _⟩ := batch_floor w n
  have sc : Scales C n h (Fintype.card A.I) N r l l d 0 B :=
    hs.2 d 0 hd hd' (by simp)
  have hr : 3 ≤ r := by
    have h₁ : 2 ≤ w / (16 * n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact (show 3 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) h₁)
  have hp : r ^ (16 * n) ≤ N := by
    unfold r N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self w (16 * n))
  have hw' : 2 ≤ w := by omega
  let j := Nat.clog 2 (w ^ (Q + 4))
  have hj : j ≤ w := Nat.clog_le_of_le_pow (by simpa only [Nat.div_one] using he)
  have hlog := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w ^ (Q + 4))).le
  have hhigh : 2 ^ j ≤ w ^ (Q + 10) := calc
    _ ≤ 2 ^ (Nat.log 2 (w ^ (Q + 4)) + 1) := Nat.pow_le_pow_right (by decide) hlog
    _ ≤ w ^ (Q + 4) * w := by rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) hw'
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨w + j, finite_window P A hn M hS.some hh rfl hr hp (Nat.div_le_self _ _)
    (Window.position_bound sc.padding) sc.copies hM hT (by omega) (by omega) ?_ ?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul_left N hhigh
  · rw [pow_add (2 : ℕ)]; exact Nat.mul_le_mul_left N (Nat.le_pow_clog (by decide) _)

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Processor.Resistance -/

/-!
# Diagonal resistance over a finite field

One processor works for every replacement of the prescribed size.
Its literal codes can then be chosen independently at the different
sites. The controller and its size bound require no complexity assumptions.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Filter

variable {F : Type} [Field F] [Fintype F]

private theorem fit_window {N w W Q s : ℕ} (hs : W ≤ 2 * w) (hb : 2 ^ W ≤ N * w ^ (Q + 10))
    (hw : 200 ≤ w) : 2 ^ W * (100 + W) ^ (Q + s) ≤ N * w ^ ((Q + 10) + 2 * (Q + s)) := by
  rw [pow_add w, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_left (by nlinarith : 100 + W ≤ w ^ 2) _)

theorem control (F : Type) [Field F] [Fintype F] : ControlBound F := by
  classical
  intro n h K Q hn hh hK A
  let t := (Q + 10) + 2 * (Q + 660)
  refine ⟨max t 5 + 1, ?_⟩
  filter_upwards [window n h K Q hn hh hK A, dispatch_scale A hn K t,
    eventually_ge_atTop 200] with w getW dispatch hw
  intro N r d l B fa hf _ P M hm hlabel hroom hex
  obtain ⟨W, H⟩ := getW fa M hm hex
  have hr : 0 < r := lt_of_lt_of_le (by decide) H.three
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero (3 * r) := ⟨by omega⟩
  have hn4 : 0 < N / 4 := by have := hex.some.links; have := Nat.le_pow (a := 3 * r) (by decide : 0 < 2); omega
  let _ : NeZero (N / 4) := ⟨hn4.ne'⟩
  let e := Fintype.equivFin (Name n r)
  let _ : LinearOrder (Name n r) := LinearOrder.lift' e e.injective
  have he : P.which = (Format.prescribed d h P.count P.colors).which := rfl
  have hg : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N := hf
  have hc (i) : Nonempty (Cells.Domain P ↪ Fin (2 ^ M.width i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    apply (Nat.mul_le_mul_right_iff hr).mp
    exact (Cells.domain_size P hlabel (by omega) H.positions).trans (hroom i)
  let a : Cells.Address P M := fun i => (hc i).some
  let C := Cells.install hn he hg a hex.some
  have hwW : w ≤ W := by
    by_contra! hlt
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    exact hh.not_ge H.limits.bits
  have hM : M.budget F ≤ 2 ^ W * (100 + W) ^ Q :=
    hm.trans (Nat.mul_le_mul H.limits.bits (Nat.pow_le_pow_left (by omega) _))
  refine ⟨C.numberInOrder, dispatch fa M C.numberInOrder ?_⟩
  intro i
  obtain ⟨f, hf, he⟩ := C.handles H he hg a rfl hM i
  exact ⟨f, hf.mono (fit_window H.small H.cost hw), he⟩

/-- A cheaply realizable family resists all sufficiently small
simultaneous implementations, even with quasilinear macro gates. -/
theorem resists (F : Type) [Field F] [Finite F] (K q : ℕ) :
    Diagonal.Resists F (Cheap F K q) := by
  let _ := Fintype.ofFinite F
  exact resists_of_programmable (programmable_of_control (control F) K q)

theorem hard_of_descent {F : Type} [Field F] [Finite F] {K q : ℕ}
    (h : Diagonal.Descent F (Cheap F K q)) : Tagged.Hard F :=
  hard_of_resists (resists F K q) h

end OAI.LinearAlgebra.MatrixExponent.Processor

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Rounds.Scale -/

/-! # Weighted expansions with independent exterior positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset

variable {F : Type} [Field F] {x y : Wire} {a b : ℕ}

/-- The index budget counts binary choices. Scalar factors include any
zero-arity stations removed between rounds. -/
def Expansion (f : Val x → Val y → F) (n : ℕ) (P : Board F x y a → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Board F x y a) (c : I → F),
    Fintype.card I ≤ 2 ^ n ∧ (∀ x y, ∑ i, c i * (q i).diagram.eval x y = f x y) ∧ ∀ i, P (q i)

variable {f : Val x → Val y → F} {P P' : Board F x y a → Prop} {Q : Board F x y b → Prop}
  {n m : ℕ}

theorem Expansion.single (q : Board F x y a) (hq : P q) : Expansion q.diagram.eval n P :=
  ⟨Unit, inferInstance, fun _ => q, fun _ => 1, Nat.one_le_pow _ _ (by decide),
    fun _ _ => by simp, fun _ => hq⟩

theorem Expansion.mono (hf : Expansion f n P) (h : n ≤ m) (hp : ∀ q, P q → P' q) :
    Expansion f m P' := by
  obtain ⟨I, _, q, c, hi, he, hq⟩ := hf
  exact ⟨I, inferInstance, q, c, hi.trans (Nat.pow_le_pow_right (by decide) h), he, fun i => hp _ (hq i)⟩

theorem Expansion.bind (hf : Expansion f n P) (hg : ∀ q, P q → Expansion q.diagram.eval m Q) :
    Expansion f (n + m) Q := by
  obtain ⟨I, _, q, c, hi, he, hp⟩ := hf
  choose J hJ t d ht he' hp' using fun i => hg (q i) (hp i)
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun p => t p.1 p.2, fun p => c p.1 * d p.1 p.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma, pow_add]
    refine le_trans (sum_le_sum (s := univ) fun i _ => ht i) ?_
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (2 ^ m) hi
  · intro x y
    rw [Fintype.sum_sigma, ← he x y]
    apply sum_congr rfl
    intro i _
    rw [← he' i x y, mul_sum]
    exact sum_congr rfl (fun j _ => mul_assoc _ _ _)
  · exact fun p => hp' p.1 p.2

omit [Field F] in
theorem Board.Ready.relax {P : Board F x y a} {g g' D T : ℕ} {L L' θ θ' : ℝ}
    (h : P.Ready g D T L θ) (hg : g ≤ g') (hL : L ≤ L') (hθ : θ' ≤ θ) :
    P.Ready g' D T L' θ' := by
  refine ⟨fun v => (h.1 v).trans hg, h.2.1.trans hL,
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)), fun v => ?_⟩
  exact ⟨(h.2.2.2 v).1, (h.2.2.2 v).2.imp_right fun ht =>
    (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)).trans ht⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Iterating rounds with uniform control of all summands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

/-- A round divides the total budget by `2^gain` and multiplies the
width by `2^growth`. The initial host degree bound is five. -/
structure Design (δ : ℝ) where
  D : ℕ
  steps : ℕ
  gain : ℕ
  growth : ℕ
  overhead : ℕ
  floor : ℝ
  large : 8 ≤ D
  steps_pos : 0 < steps
  gain_pos : 0 < gain
  growth_pos : 0 < growth
  overhead_large : 2 ≤ overhead
  floor_pos : 0 < floor
  floor_le : floor ≤ 4
  ratio : (growth : ℝ) ≤ gain * (1 + δ / 3)

namespace Design

variable {δ : ℝ} (p : Design δ)

def width (T i : ℕ) := 2 ^ (p.growth * i) * T

def budget (L : ℝ) (i : ℕ) := L / (2 : ℝ) ^ (p.gain * i)

def bits (T : ℕ) (L : ℝ) := p.overhead * (1 + Nat.clog 2 (T + 1)) * ⌈L / (T : ℝ)⌉₊

def Works (F : Type) [Field F] (T : ℕ) : Prop :=
  ∀ {x y : Wire} {h : ℕ} (P : Board F x y h) (r a : ℕ) (L : ℝ),
    P.Ready 5 p.D T L p.floor → a + p.steps * r ≤ h → p.overhead ≤ 2 ^ r →
    ((wd x + wd y : ℕ) : ℝ) * p.D ≤ L → (p.overhead : ℝ) * T * P.seats ≤ L * (2 : ℝ) ^ r →
    Expansion P.diagram.eval (p.bits T L) (fun Q : Board F x y a =>
      Q.Ready 5 p.D (2 ^ p.growth * T) (L / 2 ^ p.gain) p.floor ∧ Q.seats ≤ p.overhead * P.seats)

theorem width_succ (T i : ℕ) : p.width T (i + 1) = 2 ^ p.growth * p.width T i := by
  simp only [width, mul_add, mul_one, pow_add]
  ring

theorem budget_succ (L : ℝ) (i : ℕ) : p.budget L (i + 1) = p.budget L i / 2 ^ p.gain := by
  simp only [budget, mul_add, mul_one, pow_add, div_div]

theorem iterate {F : Type} [Field F] {x y : Wire} {h : ℕ} (P : Board F x y h)
    (T j a r : ℕ) (L : ℝ) (initial : P.Ready 5 p.D T L p.floor)
    (steps : a + p.steps * j * r = h) (size : p.overhead ≤ 2 ^ r)
    (ok : ∀ i < j, p.Works F (p.width T i))
    (exposed : ∀ i < j, ((wd x + wd y : ℕ) : ℝ) * p.D ≤ p.budget L i)
    (slack : ∀ i < j, (p.overhead : ℝ) * p.width T i * (p.overhead ^ i * P.seats : ℕ) ≤
      p.budget L i * (2 : ℝ) ^ r) :
    Expansion P.diagram.eval (∑ i ∈ Finset.range j, p.bits (p.width T i) (p.budget L i))
      (fun Q : Board F x y a => Q.Ready 5 p.D (p.width T j) (p.budget L j) p.floor ∧
        Q.seats ≤ p.overhead ^ j * P.seats) := by
  induction j generalizing a with
  | zero =>
    have : a = h := by simpa using steps
    subst a
    refine Expansion.single P ?_
    simpa only [width, budget, pow_zero, mul_zero, div_one, one_mul, le_refl, and_true]
  | succ j ih =>
    have he := ih (a + p.steps * r) (by rw [← steps]; ring)
      (fun i hi => ok i (by omega)) (fun i hi => exposed i (by omega))
      (fun i hi => slack i (by omega))
    rw [Finset.sum_range_succ]
    apply he.bind
    rintro q ⟨hr, hb⟩
    have hm := ok j (by omega) q r a (p.budget L j) hr le_rfl size (exposed j (by omega))
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by positivity)).trans (slack j (by omega)))
    refine hm.mono le_rfl (fun t ht => ?_)
    rw [p.width_succ, p.budget_succ, pow_succ', mul_assoc]
    exact ⟨ht.1, ht.2.trans (Nat.mul_le_mul_left _ hb)⟩

end Design
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

section
/-!
# Restarting a round after tether restoration

The full degree may grow as a power whose exponent itself grows
exponentially in the number of beats. Only its logarithm enters the
mass loss. The square loss uses the shorter tree at a frozen member.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

private theorem tether_steps (l j : ℕ) :
    Detour.steps (Tether.width (2 ^ l) (2 ^ j) (2 ^ j)) ≤ 2 * (l + 2 * j + 2) + 3 := by
  have h : Nat.clog 2 (Tether.width (2 ^ l) (2 ^ j) (2 ^ j)) ≤ l + 2 * j + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [Tether.width, Nat.clog_pow _ _ (by decide)]
    have hs : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by rw [pow_succ]; have := Nat.one_le_pow j 2 (by decide); omega
    calc
      _ ≤ 2 ^ l * 2 ^ (j + 1) * 2 ^ (j + 1) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  unfold Detour.steps
  omega

/-- Choose a working scale, number of beats and restart multiplier
before choosing the input network or working extension. -/
theorem choose_restart (c e b H d₀ : ℕ) (A B δ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d v p : ℕ,
      let D : ℕ := 2 ^ d
      let t := 2 * v
      let s := D ^ (c + 15)
      let a : ℝ := Nat.clog 2 s
      let m : ℝ := Detour.steps (Tether.width (D ^ (c * e ^ t)) s s)
      d₀ ≤ d ∧ 0 < v ∧ 0 < p ∧ (p : ℝ) ≤ v * (1 + δ / 3) ∧ b ^ t ≤ D ∧ H ^ t ≤ D ∧
      2 * ((1 / 2) ^ t * A * (1 + (d : ℝ)) ^ 2 + B * ((A + 1) / Real.sqrt D)) +
        (1 + 2 * (m + a)) * (A / Real.sqrt D) ≤ 1 / (2 : ℝ) ^ v ∧
      3 * (1 + 4 * a) * A + 9 ≤ (2 : ℝ) ^ p / (2 : ℝ) ^ v ∧
      3 * (1 + A * (D : ℝ)) ≤ (D : ℝ) * (2 : ℝ) ^ p / 2 := by
  let k := 29 * A + 2 * B * (A + 1) + 9
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨d, v, p, hd, hv, hvd, hscale, hvp, hp, hsmall, hgain⟩ :=
    Shaving.choose_round hδ hδ' (e + b + H) (k * (c + 15)) (by positivity) 2 d₀
  let D : ℕ := 2 ^ d
  let t := 2 * v
  let s := D ^ (c + 15)
  let a : ℝ := Nat.clog 2 s
  let m : ℝ := Detour.steps (Tether.width (D ^ (c * e ^ t)) s s)
  let G := (2 : ℝ) ^ v
  let E := (D : ℝ) ^ (1 / 100 : ℝ)
  have hD : 1 ≤ (D : ℝ) := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hGE : G ≤ E := by
    have ht : (100 : ℝ) * v ≤ d := by exact_mod_cast hvd
    unfold G E D
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast 2 v]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE : 1 ≤ E := hG.trans hGE
  have hED : E ≤ (D : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1 / 100 : ℝ) ≤ 1)
  have hroot : G ^ 2 * E ≤ Real.sqrt D := calc
    _ ≤ E ^ 2 * E := by gcongr
    _ = (D : ℝ) ^ ((1 / 100 : ℝ) * 3) := by
      rw [← pow_succ, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]
    _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have grow (x : ℕ) (hx : x ≤ e + b + H) : (x : ℝ) ^ t ≤ E := calc
    _ ≤ ((e : ℝ) + b + H) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hx) _
    _ ≤ _ := by simpa only [E, D, Nat.cast_pow, Nat.cast_ofNat] using hscale
  have bound (x : ℕ) (hx : x ≤ e + b + H) : x ^ t ≤ D := by
    exact_mod_cast (grow x hx).trans hED
  have hp' : 0 < p := by
    have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hvp
    exact_mod_cast this
  let f := (1 + (d : ℝ)) ^ 2 * ((c : ℝ) + 15)
  have hdf : (1 + (d : ℝ)) ^ 2 ≤ f := le_mul_of_one_le_right (by positivity) (by linarith)
  have hf : 1 ≤ f := le_trans (one_le_pow₀ (by linarith)) hdf
  have hfE : f ≤ f * E := le_mul_of_one_le_right (by positivity) hE
  have hf₂ : (d : ℝ) * (c + 15) ≤ f :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have ha : a ≤ f := by
    simpa only [a, s, D, ← pow_mul, Nat.clog_pow 2 _ (by decide), Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat] using hf₂
  have hm : m ≤ 13 * f * E := by
    have hm' : Detour.steps (Tether.width (D ^ (c * e ^ t)) s s) ≤
        2 * (d * (c * e ^ t) + 2 * (d * (c + 15)) + 2) + 3 := by
      simpa only [D, s, pow_mul] using tether_steps (d * (c * e ^ t)) (d * (c + 15))
    have h : m ≤ 2 * ((d : ℝ) * (c * (e : ℝ) ^ t) + 2 * (d * (c + 15)) + 2) + 3 := by
      unfold m
      exact_mod_cast hm'
    have hi : (d : ℝ) * c * (e : ℝ) ^ t ≤ f * E := mul_le_mul
      (le_trans (by gcongr; linarith) hf₂) (grow e (by omega)) (by positivity) (by positivity)
    linarith only [h, hi, hf₂, hfE, hf]
  have hfirst : k * f ≤ G / 2 := by unfold f G; linarith only [hsmall]
  have hsecond : 2 * k * f ≤ (2 : ℝ) ^ p / G := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold G f
    linarith only [hgain]
  have hbase : 29 * A + 9 ≤ k := by unfold k; nlinarith [mul_nonneg hB hA]
  refine ⟨d, v, p, hd, hv, hp', hp, bound b (by omega), bound H (by omega), ?_, ?_, ?_⟩
  · have hcore : 2 * A * (1 + d) ^ 2 ≤ G / 2 :=
      (mul_le_mul (by linarith : 2 * A ≤ k) hdf (by positivity) hk).trans hfirst
    have htail : 2 * B * (A + 1) + (1 + 2 * (m + a)) * A ≤ G / 2 * E := by
      have h₁ := mul_le_mul_of_nonneg_right (show 1 + 2 * (m + a) ≤ 29 * f * E by linarith only [hm, ha, hf, hfE]) hA
      have h₂ := le_mul_of_one_le_right (show 0 ≤ 2 * B * (A + 1) by positivity) (hf.trans hfE)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hfirst (by positivity : 0 ≤ E))
      unfold k
      linarith only [h₁, h₂, hf, hfE]
    have hpow : (1 / 2 : ℝ) ^ t = 1 / G ^ 2 := by simp only [t, G, one_div_pow, pow_mul']
    change 2 * ((1 / 2 : ℝ) ^ t * A * (1 + d) ^ 2 + B * ((A + 1) / Real.sqrt D)) + (1 + 2 * (m + a)) * (A / Real.sqrt D) ≤ 1 / G
    calc
      _ = (2 * A * (1 + d) ^ 2) / G ^ 2 + (2 * B * (A + 1) + (1 + 2 * (m + a)) * A) / Real.sqrt D := by rw [hpow]; ring
      _ ≤ (G / 2) / G ^ 2 + (G / 2 * E) / (G ^ 2 * E) := by gcongr
      _ = _ := by field_simp; ring
  · have hi := mul_le_mul_of_nonneg_right (show 3 * (1 + 4 * a) ≤ 15 * f by linarith only [ha, hf]) hA
    have := mul_le_mul_of_nonneg_right hbase (show 0 ≤ f by positivity)
    change 3 * (1 + 4 * a) * A + 9 ≤ (2 : ℝ) ^ p / G
    linarith only [hi, this, hf, hsecond, mul_nonneg hA (show 0 ≤ f by positivity)]
  · have hi : 6 * (1 + A) ≤ (2 : ℝ) ^ p := calc
      _ ≤ 2 * k := by linarith
      _ ≤ 2 * k * f := le_mul_of_one_le_right (by positivity) hf
      _ ≤ (2 : ℝ) ^ p / G := hsecond
      _ ≤ _ := div_le_self (by positivity) hG
    have := mul_le_mul_of_nonneg_left hi (show 0 ≤ (D : ℝ) by positivity)
    change 3 * (1 + A * (D : ℝ)) ≤ (D : ℝ) * (2 : ℝ) ^ p / 2
    linarith only [hD, this]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # From the initial stack to the terminal family of charged boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Design

open Finset
variable {δ : ℝ} (p : Design δ)

private theorem width_pow (t i : ℕ) : p.width (2 ^ t) i = 2 ^ (t + p.growth * i) := by
  rw [width, pow_add, mul_comm]

private theorem bits_le (t i j S : ℕ) (hi : i ≤ j) :
    p.bits (p.width (2 ^ t) i) (p.budget ((S : ℝ) * 2 ^ t) i) ≤
      p.overhead * (2 + t + p.growth * j) * S := by
  have hw : 0 < p.width (2 ^ t) i := by rw [width_pow]; positivity
  have hlog : Nat.clog 2 (p.width (2 ^ t) i + 1) ≤ 1 + t + p.growth * j := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [p.width_pow, show 1 + t + p.growth * j = (t + p.growth * j) + 1 by omega, pow_succ]
    have a : 2 ^ (t + p.growth * i) ≤ (2 : ℕ) ^ (t + p.growth * j) := by gcongr; omega
    have b : 0 < (2 : ℕ) ^ (t + p.growth * j) := by positivity
    omega
  have hs : ⌈p.budget ((S : ℝ) * 2 ^ t) i / p.width (2 ^ t) i⌉₊ ≤ S := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (Nat.cast_pos.mpr hw)]
    refine le_trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) ?_
    rw [width_pow, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    · norm_num
    · omega
  unfold bits
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hs

/-- Each round can spend the same exponent of two on grouping.
Both the exterior condition and slack are checked before iteration. -/
theorem run {F : Type} [Field F] {x y : Wire} (G : Diagram F x y) (t j a r m : ℕ)
    (size : G.cost ≤ m) (arity : ∀ v, G.arity v ≤ 2 ^ t)
    (ok : ∀ i < j, p.Works F (p.width (2 ^ t) i))
    (ext : (wd x + wd y) * p.D * 2 ^ (p.gain * j) ≤ m)
    (room : p.overhead ^ (j + 1) * 2 ^ ((p.gain + p.growth) * j) ≤ 2 ^ r) :
    let h := a + p.steps * j * r
    let d := 2 ^ t * 2 ^ h
    let S := 32 * m * (t + 1) * 2 ^ h
    Expansion (power G.eval d) (j * (p.overhead * (2 + t + p.growth * j) * S))
      (fun Q : Board F _ _ a =>
        Q.Ready 5 p.D (2 ^ (t + p.growth * j)) (((S : ℝ) * 2 ^ t) / (2 : ℝ) ^ (p.gain * j)) p.floor ∧
        Q.seats ≤ p.overhead ^ j * S) := by
  intro h d S
  obtain ⟨P, he, hp, initial⟩ := Stack.initial G t h p.D p.floor arity p.large p.floor_le
  have total : 16 * P.seats ≤ S := calc
    _ ≤ 16 * (2 * m * (t + 1) * 2 ^ h) := by
      unfold Board.seats
      gcongr
      exact hp.trans (by gcongr)
    _ = _ := by unfold S; ring
  have hseat : P.seats ≤ S := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans total
  let L := (S : ℝ) * 2 ^ t
  have start : P.Ready 5 p.D (2 ^ t) L p.floor := by
    refine initial.relax le_rfl ?_ le_rfl
    have hx : 16 * (P.seats : ℝ) ≤ S := by exact_mod_cast total
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have limit i (hi : i ≤ j) : p.overhead ^ (i + 1) * 2 ^ ((p.gain + p.growth) * i) ≤ 2 ^ r := by
    have := p.overhead_large
    refine le_trans ?_ room
    gcongr <;> omega
  have hsize : p.overhead ≤ 2 ^ r := by simpa using limit 0 (Nat.zero_le j)
  have exposed i (hi : i < j) :
      ((wd (copies x d) + wd (copies y d) : ℕ) : ℝ) * p.D ≤ p.budget L i := by
    have hx : (wd x + wd y) * p.D * 2 ^ (p.gain * i) ≤ m := by
      apply le_trans _ ext
      gcongr; omega
    rw [budget, le_div_iff₀ (by positivity), wd_copies, wd_copies, ← Nat.mul_add]
    have hm : m * 2 ^ h ≤ S := by
      unfold S
      exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    have he : d * (wd x + wd y) * p.D * 2 ^ (p.gain * i) ≤ S * 2 ^ t := calc
      _ = ((wd x + wd y) * p.D * 2 ^ (p.gain * i)) * 2 ^ h * 2 ^ t := by unfold d; ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hx).trans hm)
    unfold L
    exact_mod_cast he
  have slack i (hi : i < j) :
      (p.overhead : ℝ) * p.width (2 ^ t) i * (p.overhead ^ i * P.seats : ℕ) ≤ p.budget L i * 2 ^ r := by
    have hh : p.overhead * p.width (2 ^ t) i * (p.overhead ^ i * P.seats) * 2 ^ (p.gain * i) ≤
        S * 2 ^ t * 2 ^ r := calc
      _ = (P.seats * 2 ^ t) * (p.overhead ^ (i + 1) * 2 ^ ((p.gain + p.growth) * i)) := by
        rw [width, add_mul, pow_add 2 (p.gain * i) (p.growth * i), pow_succ p.overhead]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hseat) (limit i hi.le)
    rw [budget, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold L
    exact_mod_cast hh
  have ht := p.iterate P (2 ^ t) j a r L start rfl hsize ok exposed slack
  have hb : (∑ i ∈ range j, p.bits (p.width (2 ^ t) i) (p.budget L i)) ≤
      j * (p.overhead * (2 + t + p.growth * j) * S) := by
    simpa using sum_le_sum (s := range j) (fun i hi => p.bits_le t i j S (mem_range.mp hi).le)
  rw [he, width_pow] at ht
  exact ht.mono hb (fun _ hq => ⟨hq.1, hq.2.trans (Nat.mul_le_mul_left _ hseat)⟩)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Design
end

/-!
# A uniform choice of stack and group sizes

The reserve exponent `M` affects the number of remaining blocks.
The exponent controlling the cost of one group is independent of `M`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

variable {δ : ℝ} (p : Design δ)

/-- All size parameters here are exponents of two. -/
structure Levels (p : Design δ) (M : ℕ) where
  j : ℕ
  stack : ℕ
  height : ℕ

def Design.groupRate := p.overhead + (p.gain + p.growth)

namespace Levels

variable {p} {M : ℕ} (v : Levels p M)

def group := p.groupRate * (v.j + 1)
def remaining := M * v.height
def blocks := v.remaining + p.steps * v.j * v.group
def batch := 2 ^ v.stack * 2 ^ v.blocks
def finalWidth := 2 ^ (v.stack + p.growth * v.j)
def allocation (m : ℕ) := 32 * m * (v.stack + 1) * 2 ^ v.blocks
def finalBudget (m : ℕ) := (v.allocation m : ℝ) * 2 ^ v.stack / (2 : ℝ) ^ (p.gain * v.j)
def selector (m : ℕ) := v.j * (p.overhead * (2 + v.stack + p.growth * v.j) * v.allocation m)

theorem room : p.overhead ^ (v.j + 1) * 2 ^ ((p.gain + p.growth) * v.j) ≤ 2 ^ v.group := by
  unfold group Design.groupRate
  rw [add_mul p.overhead, pow_add 2, pow_mul 2 p.overhead]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ v.j)))

def Suits (n T₀ : ℕ) (a b ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  0 < v.j ∧ 1 < h ∧ h ≤ (2 : ℝ) ^ v.height ∧ (2 : ℝ) ^ v.height ≤ 2 * h ∧
  h ^ b ≤ (2 : ℝ) ^ v.stack ∧ (2 : ℝ) ^ v.stack ≤ 2 * h ^ b ∧ T₀ ≤ 2 ^ v.stack ∧
  h ^ a ≤ (2 : ℝ) ^ (p.gain * v.j) ∧ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) ≤ h ^ (2 * a) ∧
  (v.finalWidth : ℝ) ≤ (2 : ℝ) ^ (p.growth + 1) * h ^ (b + (1 + δ / 3) * a) ∧
  v.finalWidth ≤ (Nat.clog 2 n) ^ 4 ∧
  (2 : ℝ) ^ v.group ≤ (2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a) ∧
  (v.batch : ℝ) ≤ (n : ℝ) ^ ξ

end Levels

theorem Design.levels (hδ : δ ≤ 1) (T₀ M : ℕ) {a b ξ : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ := by
  have ht := Shaving.tendsto_height
  filter_upwards [Shaving.stage_parameters p.gain p.growth p.groupRate p.steps M
    p.gain_pos a b δ ξ ha ha' hb hb' p.ratio hξ, ht.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop hb).comp ht).eventually_ge_atTop (T₀ : ℝ),
    ((tendsto_rpow_atTop ha).comp ht).eventually_ge_atTop ((p.D : ℝ) * (2 : ℝ) ^ p.gain),
    ht.eventually_ge_atTop ((2 : ℝ) ^ (p.growth + 1))] with n scales hh hlow hgain hmax
  let h : ℝ := Nat.clog 2 n
  have hpos : 0 < h := zero_lt_one.trans hh
  obtain ⟨j, t, l, hj, hl, hl', hw, hw', hg, hg', hq, hr, hd⟩ := scales
  let v : Levels p M := ⟨j, t, l⟩
  have hbig : (v.finalWidth : ℝ) ≤ (2 : ℝ) ^ (p.growth + 1) * h ^ (b + (1 + δ / 3) * a) := by
    calc
      _ = (2 : ℝ) ^ t * 2 ^ (p.growth * j) := by
        change ((2 ^ (t + p.growth * j) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
      _ ≤ (2 * h ^ b) * ((2 : ℝ) ^ p.growth * h ^ ((1 + δ / 3) * a)) :=
        mul_le_mul hw' hq (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add hpos, pow_succ]; ring
  refine ⟨v, hj, hh, hl, hl', hw, hw', ?_, hg, ?_, hbig, ?_, hr, ?_⟩
  · have : (T₀ : ℝ) ≤ (2 : ℝ) ^ t := hlow.trans hw
    exact_mod_cast this
  · calc
      _ ≤ (p.D : ℝ) * ((2 : ℝ) ^ p.gain * h ^ a) := mul_le_mul_of_nonneg_left hg' (by positivity)
      _ ≤ h ^ a * h ^ a := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgain (by positivity)
      _ = _ := by rw [← Real.rpow_add hpos, two_mul]
  · have hbound : b + (1 + δ / 3) * a ≤ 3 := by nlinarith
    have hh' : (v.finalWidth : ℝ) ≤ h ^ 4 := calc
      _ ≤ _ := hbig
      _ ≤ h * h ^ (3 : ℝ) := mul_le_mul hmax (Real.rpow_le_rpow_of_exponent_le hh.le hbound)
        (by positivity) hpos.le
      _ = h ^ (4 : ℕ) := by norm_num; ring
    unfold h at hh'
    exact_mod_cast hh'
  · unfold Levels.batch Levels.blocks Levels.remaining Levels.group
    simp only [v, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    rw [show t + (M * l + p.steps * j * (p.groupRate * (j + 1))) =
        t + M * l + p.groupRate * (j + 1) * (p.steps * j) by ring]
    exact hd

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Budgets at the exit of a round -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

/-- Fixed parameters after the number of beats has been chosen. -/
structure Plan where
  C : ℕ
  d : ℕ
  v : ℕ
  p : ℕ
  b : ℕ
  n : ℕ
  e : ℕ
  K : ℕ
  loss : ℝ

namespace Plan
variable (s : Plan)

def D := 2 ^ s.d
def c := s.C + 12
def A := 10000 * (s.C + 1)
def ρ : ℝ := (1 / 2) ^ (2 * s.v)
def full := s.D ^ (s.c * s.e)
def slots := s.D ^ (s.c + 15)
def w := Tether.width s.full s.slots s.slots
def M := s.D ^ (s.c + 2)
def floor : ℝ := 1 / ((s.M : ℝ) * (2 : ℝ) ^ s.p)
def seats := (1 + s.slots * 2 ^ (Nat.clog 2 s.slots + 1)) * (1 + 2 ^ (Nat.clog 2 s.w + 1)) * s.K * s.D ^ s.C
def cover := (s.A * (1 + s.d) ^ 2 + s.A + 1) * s.M

structure Fits : Prop where
  degree : s.c ≤ s.D
  overhead : s.K ≤ s.D
  unit : s.b ≤ s.D
  mass : 2 * (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) +
    (1 + 2 * ((Detour.steps s.w : ℝ) + Nat.clog 2 s.slots)) * (s.A / Real.sqrt s.D) ≤ 1 / (2 : ℝ) ^ s.v
  squares : 3 * (1 + 4 * (Nat.clog 2 s.slots : ℝ)) * s.A + 9 ≤ (2 : ℝ) ^ s.p / (2 : ℝ) ^ s.v
  max : 3 * (1 + (s.A : ℝ) * s.D) ≤ (s.D : ℝ) * (2 : ℝ) ^ s.p / 2

theorem small : s.C ≤ s.c := Nat.le_add_right _ _
theorem two (hs : s.Fits) : 2 ≤ s.D := (show 2 ≤ s.c by unfold c; omega).trans hs.degree
theorem cost_le : (s.C : ℝ) * 10000 ≤ s.A := by simp [A]; linarith

/-- Round down to a multiple of the complete subdivision factor. -/
theorem units (hs : s.Fits) (hb : 0 < s.b) (T : ℕ) (ht : s.b * s.D ^ s.c ≤ T) :
    ∃ z : ℕ, 0 < z ∧ (s.b * z) * s.D ^ s.c ≤ T ∧ T ≤ z * s.M := by
  let n := s.b * s.D ^ s.c
  have hd := s.two hs
  have hn : 0 < n := by unfold n; positivity
  let z := T / n
  have hz : 0 < z := Nat.div_pos ht hn
  refine ⟨z, hz, ?_, ?_⟩
  · rw [mul_comm s.b, mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hcap : 2 * n ≤ s.M := by
    unfold M n
    rw [pow_add, pow_two]
    calc
      _ = s.D ^ s.c * (2 * s.b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hs.unit)
  calc
    T ≤ z * n + n := (Nat.lt_div_mul_add hn).le
    _ ≤ z * (2 * n) := by have := Nat.le_mul_of_pos_left n hz; nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ hcap

theorem slots_cover (hs : s.Fits) (T z : ℕ) (hz : T ≤ z * s.M) :
    (s.D : ℝ) ^ 4 * T ≤ (s.slots : ℝ) * z := by
  have hd : 0 < s.D := by have := s.two hs; omega
  have bound : s.D ^ 4 * T ≤ s.slots * z := calc
    _ ≤ s.D ^ 4 * (z * s.M) := Nat.mul_le_mul_left _ hz
    _ = s.D ^ (s.c + 6) * z := by unfold M; rw [pow_add, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd (by omega))
  exact_mod_cast bound

theorem floor_le (T z : ℕ) (hz : T ≤ z * s.M) :
    s.floor * (2 ^ s.p * T : ℕ) ≤ z := by
  have hd : 0 < s.D := by unfold D; positivity
  have hm : (0 : ℝ) < s.M := by unfold M; positivity
  have ht : (T : ℝ) / s.M ≤ z := (div_le_iff₀ hm).mpr (by exact_mod_cast hz)
  refine le_trans ?_ ht
  unfold floor
  push_cast
  field_simp
  exact le_rfl

end Plan
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Splitting a concentrated term into core and frozen border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u : ℕ}
  (Q : LocalTerm F x y h u) (hD : 2 ≤ D) (hu : 0 < u)

namespace LocalTerm

def fringe := Q.freeze.fringe (fun t => Q.charge t.val) (fun t => Q.cover t.val)
  (1 / (D : ℝ) ^ 4) (by positivity)
  (by exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))))

theorem divisible : Q.freeze.Divisible u := fun v w _ _ => Q.width v w

abbrev host := Q.frame.host hu Q.divisible (Q.fringe hD) rfl

theorem parallel (i : slots Q.freeze.x ⊕ slots Q.freeze.y) :
    u ≤ (Q.host hD hu).parallelBits i := Q.frame.host_parallel hu Q.divisible _ rfl Q.width i

end LocalTerm

namespace Concentrated
variable {Q hD hu} {C d : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  (hq : Concentrated P Q C d 10)
include hq

/-- Balance the count and the square sum at the scale `T √D`. -/
theorem frozen_mass (hD : 2 ≤ D) (hT : 0 < T) :
    (Q.fringe hD).Z ≤ (C : ℝ) * W / Real.sqrt D := by
  have hz : (Q.fringe hD).reserve = 0 := by simp [Fringe.reserve, LocalTerm.fringe, Freeze.fringe]
  rw [Fringe.Z, hz, add_zero]
  have hsq : (Real.sqrt D) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have each (i : Q.freeze.Fixed) :
      Q.charge i.val * Real.sqrt D * (2 * (T : ℝ)) ≤ (D : ℝ) * T * T + (Q.charge i.val) ^ 2 := by
    nlinarith only [sq_nonneg (Q.charge i.val - Real.sqrt D * (T : ℝ)),
      congrArg (fun x => x * (T : ℝ) ^ 2) hsq]
  have hs := sum_le_sum (fun i (_ : i ∈ univ) => each i)
  simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) * T by positivity)
  change (∑ i : Q.freeze.Fixed, Q.charge i.val) * Real.sqrt D * (2 * (T : ℝ)) ≤ _
  have hc := mul_le_mul_of_nonneg_right hq.frozenCount (Nat.cast_nonneg (α := ℝ) T)
  linarith [hq.frozenSquare]

theorem core_mass (hD : 2 ≤ D) (hu : 0 < u) :
    ((Q.host hD hu).X : ℝ) ≤ C * W * (1 + (d : ℝ)) ^ 2 := by
  let A := Q.host hD hu
  have size : Fintype.card Q.freeze.core.E = A.X := by
    change Fintype.card A.diagram.E = _
    simp [HostNet.X, Fintype.card_congr A.units.bits]
  have hb : A.X ≤ ∑ i, Q.freeze.core.arity i := by
    rw [Diagram.sum_arity, size]
    omega
  refine (Nat.cast_le.mpr hb).trans (le_trans ?_ hq.coreSum)
  rw [Nat.cast_sum]
  exact sum_le_sum fun i _ => Q.cover i.val

omit hq in
private theorem max_at {A B : Type} [Fintype A] (f : A → B) (hf : Function.Injective f)
    (x : A → ℝ) (n : ℝ) (hn : 0 ≤ n) (hx : ∀ i, x i ≤ n) (b : B) :
    push f x b ≤ n :=
  push_max f (fun _ => True) x n hn hx (fun _ h => (h trivial).elim) hf.injOn b

theorem bounded (hD : 2 ≤ D) (hu : 0 < u) (hC : C ≤ D) :
    (Q.host hD hu).Bounded C (D ^ C) ((T : ℝ) / D) := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hd : (0 : ℝ) < D := by positivity
  refine ⟨hq.coreDegree, hq.fullDegree, fun v i => ?_⟩
  rw [show (Q.host hD hu).load v i = _ from Q.frame.host_load hu Q.divisible _ rfl (v, i)]
  have hcore : push (fun t : Q.freeze.Core => Q.frame.place t.val)
      (fun t => (Q.diagram.arity t.val : ℝ)) (v, i) ≤ (T : ℝ) / D ^ 2 := by
    apply max_at _ (Q.one.comp Subtype.val_injective) _ _ (by positivity)
    intro t
    apply (Q.cover _).trans
    refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ (hq.coreMax t))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide))
      ((Nat.cast_nonneg _).trans (Q.cover _))
  have hf : push (fun t : Q.freeze.Fixed => Q.frame.place t.val)
      (Q.fringe hD).charge (v, i) ≤ (D : ℝ) ^ 2 * T := by
    apply max_at _ (Q.one.comp Subtype.val_injective) _ _ (by positivity)
    intro t
    refine (hq.frozenMax t).trans ?_
    rw [pow_two]
    gcongr
  calc
    _ ≤ (T : ℝ) / D ^ 2 + 1 / (D : ℝ) ^ 4 * (D ^ 2 * T) :=
      add_le_add hcore (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1 / (D : ℝ) ^ 4))
    _ = 2 * ((T : ℝ) / D) / D := by field_simp; ring
    _ ≤ (T : ℝ) / D := by
      rw [div_le_iff₀ hd, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hD' (by positivity)

end Concentrated
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Turning a reduced core back into a charged board -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

theorem Plan.restored {F V : Type} [Fintype V] {x y : Wire} {h z T : ℕ} {L : ℝ}
    {R : Fringe x y V} {G : HostNet F R h z} {s : Plan} (hs : s.Fits)
    (A : G.Restore s.full s.slots s.slots) (hL : 0 ≤ L)
    (bound : G.Bounded 3 s.full T)
    (hw : (G.X : ℝ) ≤ (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L)
    (hf : R.Z ≤ s.A / Real.sqrt s.D * L)
    (hsq : (∑ i, R.charge i ^ 2) ≤ (s.A : ℝ) * L * T)
    (hmax : ∀ i, R.charge i ≤ (s.A : ℝ) * s.D * T) :
    (∑ p, A.charge p) ≤ L / (2 : ℝ) ^ s.v ∧
      (∑ p, A.charge p ^ 2) ≤ L / (2 : ℝ) ^ s.v * (2 ^ s.p * T : ℕ) ∧
      ∀ p, A.charge p ≤ (s.D : ℝ) * (2 ^ s.p * T : ℕ) / 2 := by
  have mass : (∑ p, A.charge p) ≤ L / (2 : ℝ) ^ s.v := calc
    _ ≤ _ := A.mass
    _ ≤ (2 * (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) +
      (1 + 2 * ((Detour.steps s.w : ℝ) + Nat.clog 2 s.slots)) * (s.A / Real.sqrt s.D)) * L := by
        conv_rhs => rw [add_mul, mul_assoc 2, mul_assoc (1 + 2 * ((Detour.steps s.w : ℝ) + Nat.clog 2 s.slots))]
        exact add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num))
          (mul_le_mul_of_nonneg_left hf (by positivity))
    _ ≤ _ := by simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hs.mass hL
  refine ⟨mass, ?_, ?_⟩
  · have hm : (∑ p, A.charge p) ≤ L := mass.trans (div_le_self hL (one_le_pow₀ (by norm_num)))
    calc
      _ ≤ _ := A.squares T (Nat.cast_nonneg _) bound
      _ ≤ 3 * (1 + 4 * (Nat.clog 2 s.slots : ℝ)) * (s.A * L * T) + 9 * T * L := by gcongr
      _ = (3 * (1 + 4 * (Nat.clog 2 s.slots : ℝ)) * s.A + 9) * (L * T) := by ring
      _ ≤ ((2 : ℝ) ^ s.p / (2 : ℝ) ^ s.v) * (L * T) := mul_le_mul_of_nonneg_right hs.squares (by positivity)
      _ = _ := by push_cast; ring
  · intro v
    calc
      _ ≤ _ := A.maximum T _ (Nat.cast_nonneg _) (by positivity) bound hmax v
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hs.max (Nat.cast_nonneg (α := ℝ) T)
        push_cast
        linarith

variable {F : Type} [Field F] {x y : Wire} {h a u z D : ℕ} (Q : LocalTerm F x y h u)

private abbrev recovered {hD : 2 ≤ D} {G : HostNet F (Q.fringe hD) a z}
    {N r : ℕ} (A : G.Restore N r r) : Board F x y a where
  V := A.Space
  diagram := A.graph Q.freeze.border rfl
  place := Prod.swap
  one := Prod.swap_injective
  adj := A.adj
  sym := Tether.adj_symm A.sw G.C G.cs
  edge e := ⟨(A.supported _ _ e).1.symm, (A.supported _ _ e).2⟩
  charge := A.charge
  cover := A.charge_covers Q.freeze.border rfl (fun t => Q.cover t.val)

variable {Q} {s : Plan} (hs : s.Fits) {L : ℝ} {T R g : ℕ}
  {P : Input F x y h s.D T R g (10000 * L)}
  (hq : Concentrated P Q s.C s.d 10)
include hq

omit [Field F] in
theorem Concentrated.raw (hL : 0 ≤ L) (hT : 0 < T) (hu : 0 < u) :
    (Q.fringe (s.two hs)).Z ≤ (s.A / Real.sqrt s.D) * L ∧
      ((Q.host (s.two hs) hu).X : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 * L := by
  have hc : (s.C : ℝ) * (10000 * L) ≤ s.A * L := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.cost_le hL
  constructor
  · refine (hq.frozen_mass _ hT).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _)
  · refine (hq.core_mass _ hu).trans ?_
    rw [mul_right_comm (s.A : ℝ)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem Concentrated.recover (hL : 0 ≤ L) (hT : 0 < T) (hu : 0 < u) (hz : 0 < z)
    (hzu : z ≤ u) (hunit : T ≤ z * s.M) (hc : 0 ≤ s.loss)
    (G : HostNet F (Q.fringe (s.two hs)) a z)
    (same : (Q.host (s.two hs) hu).Preserves G)
    (sites : G.seats ≤ s.K * (Q.host (s.two hs) hu).seats)
    (bound : G.Bounded 3 s.full T)
    (width : (G.X : ℝ) ≤ s.ρ * (Q.host (s.two hs) hu).X +
      s.loss * ((Q.fringe (s.two hs)).Z + L / s.D)) :
    ∃ B : Board F x y a,
      B.diagram.eval = (Q.freeze.border.attach G.diagram).eval ∧
      B.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
      B.seats ≤ s.seats * (Fintype.card P.V * 2 ^ h) := by
  have hd := s.two hs
  have hd' : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by omega)
  have hcap : (s.D : ℝ) ^ 4 * T ≤ (s.slots : ℝ) * z := s.slots_cover hs T z hunit
  have lower (i : Q.freeze.Fixed) : (z : ℝ) ≤ (Q.fringe hd).charge i :=
    (Nat.cast_le.mpr hzu).trans (Q.floor _)
  have upper (i : Q.freeze.Fixed) : (Q.fringe hd).charge i ≤ (s.slots : ℝ) * z := calc
    _ ≤ (s.C : ℝ) * s.D * T := hq.frozenMax i
    _ ≤ (s.D : ℝ) ^ 2 * T := by
      rw [pow_two]
      gcongr
      exact s.small.trans hs.degree
    _ ≤ (s.D : ℝ) ^ 4 * T := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd' (by decide)) (Nat.cast_nonneg _)
    _ ≤ _ := hcap
  have contact i : (z : ℝ) ≤ G.parallelBits i :=
    Nat.cast_le.mpr (hzu.trans ((Q.parallel hd hu i).trans (same.parallelBits _ i)))
  have allocated : (T : ℝ) ≤ (Q.fringe hd).scale * (s.slots * (z : ℝ)) := by
    change _ ≤ 1 / (s.D : ℝ) ^ 4 * _
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (T : ℝ)]
    exact hcap
  obtain ⟨A⟩ := G.restore s.full s.slots s.slots T z (Nat.cast_pos.mpr hz) bound allocated
    (fun i => ⟨lower i, upper i⟩) contact
  obtain ⟨hf, hx⟩ := hq.raw hs hL hT hu
  have slack : L / (s.D : ℝ) ≤ L / Real.sqrt s.D :=
    div_le_div_of_nonneg_left hL (by positivity) (Real.sqrt_le_self_iff.mpr (.inr hd'))
  have hw : (G.X : ℝ) ≤ (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L := calc
    _ ≤ _ := width
    _ ≤ s.ρ * (s.A * (1 + (s.d : ℝ)) ^ 2 * L) + s.loss * (s.A / Real.sqrt s.D * L + L / Real.sqrt s.D) :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by unfold Plan.ρ; positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hf slack) hc)
    _ = _ := by ring
  have hsq : (∑ i, (Q.fringe hd).charge i ^ 2) ≤ (s.A : ℝ) * L * T :=
    hq.frozenSquare.trans (mul_le_mul_of_nonneg_right (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s.cost_le hL) (Nat.cast_nonneg T))
  have hmax (i : Q.freeze.Fixed) : (Q.fringe hd).charge i ≤ (s.A : ℝ) * s.D * T := by
    refine (hq.frozenMax i).trans ?_
    gcongr
    unfold Plan.A
    omega
  obtain ⟨mass, square, mx⟩ := Plan.restored hs A hL bound hw hf hsq hmax
  refine ⟨recovered Q A, A.eval Q.freeze.border rfl, ⟨Tether.adj_degree _ _ bound.1, mass, square, ?_⟩, ?_⟩
  · intro v
    exact ⟨mx v, (A.floor z le_rfl contact lower v).imp_right ((s.floor_le T z hunit).trans ·)⟩
  · let N := (1 + s.slots * 2 ^ (Nat.clog 2 s.slots + 1)) * (1 + 2 ^ (Nat.clog 2 s.w + 1))
    have hb : G.seats ≤ s.K * s.D ^ s.C * (Fintype.card P.V * 2 ^ h) := calc
      _ ≤ s.K * (Fintype.card Q.V * 2 ^ h) := sites
      _ ≤ s.K * ((s.D ^ s.C * Fintype.card P.V) * 2 ^ h) := by gcongr; exact hq.cells
      _ = _ := by ring
    calc
      _ = N * G.seats := by
        change Fintype.card (Tether.Host G.V _ _ _) * 2 ^ a = _
        rw [Tether.size]
        unfold N Plan.w HostNet.seats
        ring
      _ ≤ N * (s.K * s.D ^ s.C * (Fintype.card P.V * 2 ^ h)) := Nat.mul_le_mul_left N hb
      _ = _ := by unfold N Plan.seats; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Reducing one term of the local expansion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a r u z : ℕ}
  {Q : LocalTerm F x y h u} {s : Plan} (hs : s.Fits)
  (p : Reduction F s.c 3 s.b s.n s.e s.K s.ρ s.loss)
  {L : ℝ} {T R g : ℕ} {P : Input F x y h s.D T R g (10000 * L)}
  (hq : Concentrated P Q s.C s.d 10)
include hs p hq

/-- Execute all beats, restore the frozen members and reattach their
tables in each summand. -/
theorem Concentrated.process (hL : 0 ≤ L) (hT : 0 < T) (hz : 0 < z)
    (hu : u = s.b * z) (hunit : u * s.D ^ s.c ≤ T) (hunit' : T ≤ z * s.M)
    (ha : a + s.n * r ≤ h) (hr : s.K ≤ 2 ^ r)
    (slack : (s.K * s.D ^ s.C : ℕ) * (T : ℝ) * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r) :
    Expansion Q.diagram.eval (s.K * (s.cover * ⌈L / (T : ℝ)⌉₊))
      (fun B : Board F x y a => B.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
        B.seats ≤ s.seats * (Fintype.card P.V * 2 ^ h)) := by
  have hd := s.two hs
  have hd' : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by omega)
  have hd₀ : (0 : ℝ) < s.D := zero_lt_one.trans_le hd'
  have hzu : z ≤ u := by rw [hu]; exact Nat.le_mul_of_pos_left _ p.unit
  have hu₀ := hz.trans_le hzu
  have hc : 0 < s.c := by unfold Plan.c; omega
  have hdeg := Nat.le_self_pow hc.ne' s.D
  let G := Q.host hd hu₀
  let B := (T : ℝ) / s.D
  have hB : (u : ℝ) ≤ B := (le_div_iff₀ hd₀).mpr (by
    exact_mod_cast (Nat.mul_le_mul_left u hdeg).trans hunit)
  have hG : G.Bounded s.c (s.D ^ s.c) B :=
    (hq.bounded hd hu₀ (s.small.trans hs.degree)).mono s.small
      (Nat.pow_le_pow_right (by omega) s.small) le_rfl
  have hseat : G.seats ≤ s.D ^ s.C * (Fintype.card P.V * 2 ^ h) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hq.cells
  have hslack : (s.K : ℝ) * B * G.seats ≤ (L / s.D) * (2 : ℝ) ^ r := calc
    _ ≤ (s.K : ℝ) * B * (s.D ^ s.C * (Fintype.card P.V * 2 ^ h) : ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hseat) (by unfold B; positivity)
    _ = ((s.K * s.D ^ s.C : ℕ) * (T : ℝ) * (Fintype.card P.V * 2 ^ h : ℕ)) / s.D := by
      unfold B; push_cast; ring
    _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right slack hd₀.le
  have hcover : (G.X : ℝ) + ((Q.fringe hd).Z + L / s.D) ≤ (s.cover * ⌈L / (T : ℝ)⌉₊ : ℕ) * (z : ℝ) := by
    obtain ⟨hf, hx⟩ := hq.raw hs hL hT hu₀
    have hf' := hf.trans (mul_le_mul_of_nonneg_right
      (div_le_self (Nat.cast_nonneg s.A) (Real.one_le_sqrt.mpr hd')) hL)
    have hround : L ≤ (⌈L / (T : ℝ)⌉₊:ℝ) * (z * s.M) := calc
      _ ≤ (⌈L / (T : ℝ)⌉₊:ℝ) * T := (div_le_iff₀ (Nat.cast_pos.mpr hT)).mp (Nat.le_ceil _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hunit') (by positivity)
    have hh := mul_le_mul_of_nonneg_left hround (by positivity : (0 : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 + s.A + 1)
    have := div_le_self hL hd'
    unfold Plan.cover G
    push_cast
    linarith
  obtain ⟨I, _, Q', num, eval, ok⟩ := p.run G z r a (s.D ^ s.c) _ B (L / s.D) hz hu hB
    (hs.degree.trans hdeg) hG (by positivity) ha hr hslack hcover
  have hload : s.K * B ≤ (T : ℝ) := by
    unfold B
    rw [← mul_div_assoc, div_le_iff₀ hd₀, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.overhead) (Nat.cast_nonneg _)
  have term (i : I) : ∃ Z : Board F x y a,
      Z.diagram.eval = (Q.freeze.border.attach (Q' i).diagram).eval ∧
      Z.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
      Z.seats ≤ s.seats * (Fintype.card P.V * 2 ^ h) := by
    obtain ⟨same, size, hbd, wd, _⟩ := ok i
    refine hq.recover hs hL hT hu₀ hz hzu hunit' p.loss _ same size ?_ wd
    simpa only [Plan.full, pow_mul] using hbd.mono le_rfl le_rfl hload
  choose Z he hZ using term
  refine ⟨I, inferInstance, Z, fun _ => 1, num, fun x y => ?_, hZ⟩
  simp only [one_mul, he]
  exact (Q.freeze.border.attach_sum Q.freeze.core _ eval x y).trans (Q.freeze.reconstruct x y)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Rounds.Downstream -/

/-! # Combining the local and beat selectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

/-- A common upper bound on the fixed overheads, independent of the
width scale, working field and input tensor. -/
def Plan.budget (s : Plan) (A : ℕ) := s.seats + (s.K * s.cover + A * 10000) + s.K * s.D ^ s.C + s.K

variable {F : Type} [Field F] {x y : Wire} {h a r z : ℕ}
  {s : Plan} (hs : s.Fits) (p : Reduction F s.c 3 s.b s.n s.e s.K s.ρ s.loss)
  {L : ℝ} {T R g A : ℕ} {P : Input F x y h s.D T R g (10000 * L)}
include hs p

theorem LocalExpansion.finish (hT : 0 < T) (hz : 0 < z)
    (unit : (s.b * z) * s.D ^ s.c ≤ T) (unit' : T ≤ z * s.M)
    (ex : LocalExpansion P (s.b * z) s.C s.d 10 A)
    (ha : a + s.n * r ≤ h) (hr : s.budget A ≤ 2 ^ r)
    (slack : (s.budget A : ℝ) * T * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r) :
    Expansion P.diagram.eval (s.budget A * (1 + Nat.clog 2 (T + 1))*⌈L / (T : ℝ)⌉₊)
      (fun B : Board F x y a => B.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
        B.seats ≤ s.budget A * (Fintype.card P.V * 2 ^ h)) := by
  have hL : 0 ≤ L := by
    have : (0 : ℝ) ≤ 10000 * L := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * s.D * T) |>.trans P.occupied
    linarith
  let m := ⌈L / (T : ℝ)⌉₊
  let n := 1 + Nat.clog 2 (T + 1)
  have hocc : (univ.image P.place).card ≤ 10000 * m := by
    have hD : (1 : ℝ) ≤ s.D := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (s.two hs))
    have hf := (div_le_iff₀ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)).mp (Nat.le_ceil (L / (T : ℝ)))
    have hb : ((univ.image P.place).card : ℝ) * T ≤ 10000 * (m : ℝ) * T := calc
      _ ≤ ((univ.image P.place).card : ℝ) * s.D * T :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hD) (by positivity)
      _ ≤ 10000 * L := P.occupied
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf (by norm_num)
    exact_mod_cast le_of_mul_le_mul_right hb (Nat.cast_pos.mpr hT)
  have hk : s.K ≤ s.budget A := by unfold Plan.budget; omega
  have hh : s.K * s.D ^ s.C ≤ s.budget A := by unfold Plan.budget; omega
  have hsl : (s.K * s.D ^ s.C : ℕ) * (T : ℝ) * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r := by
    refine le_trans ?_ slack
    gcongr
  obtain ⟨I, _, Q, c, hi, he, hc⟩ := ex
  have second i := (hc i).process hs p hL hT hz rfl unit unit' ha (hk.trans hr) hsl
  choose J hJ B b hj he' hB using second
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun q => B q.1 q.2, fun q => c q.1 * b q.1 q.2, ?_, ?_, ?_⟩
  · have hi' : Fintype.card I ≤ 2 ^ (A * n * (10000 * m)) :=
      hi.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hocc))
    have hn : 1 ≤ n := by unfold n; omega
    have hs' : A * 10000 + s.K * s.cover ≤ s.budget A := by unfold Plan.budget; omega
    have hnum : A * n * (10000 * m) + s.K * (s.cover * m) ≤ s.budget A * n * m := calc
      _ ≤ A * n * (10000 * m) + s.K * (s.cover * m) * n :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
      _ = (A * 10000 + s.K * s.cover) * n * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs')
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : I, 2 ^ (s.K * (s.cover * m)) := sum_le_sum fun i _ => hj i
      _ ≤ 2 ^ (A * n * (10000 * m)) * 2 ^ (s.K * (s.cover * m)) := by
        simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right _ hi'
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hnum
  · intro x y
    rw [Fintype.sum_sigma, ← he x y]
    apply sum_congr rfl
    intro i _
    rw [← he' i x y, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  · rintro ⟨i, j⟩
    exact ⟨(hB i j).1, (hB i j).2.trans (Nat.mul_le_mul_right _ (by unfold Plan.budget; omega))⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

section
/-!
# A round from local concentration

The subdivision factor and reset overhead are fixed over the ground
field. Only the input packet width and the necessary working-field
size change as the scale grows.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Filter

theorem downstream {k : Type} [Field k] (tag : Radix.WideTag k) (law : LocalLaw k 10)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (g : ℕ) (hg : 0 < g) :
    ∃ (D n v p H : ℕ) (θ : ℝ),
      g < D ∧ 0 < n ∧ 0 < v ∧ 0 < p ∧ (p : ℝ) ≤ v * (1 + δ / 3) ∧ 0 < θ ∧
      ∃ (A : ℕ) (M : Type) (_ : Field M) (_ : Finite M) (_ : Algebra k M),
        ∀ᶠ T : ℕ in atTop, ∃ R : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧
          ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra M K),
            A * (1 + T) ^ A ≤ Fintype.card K →
            ∀ (x y : Wire) (h a r : ℕ) (L : ℝ) (P : Input K x y h D T R g (10000 * L)),
              a + n * r ≤ h → H ≤ 2 ^ r →
              (H : ℝ) * T * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r →
              Expansion P.diagram.eval (H * (1 + Nat.clog 2 (T + 1))*⌈L / (T : ℝ)⌉₊)
                (fun B : Board K x y a => B.Ready 4 D (2 ^ p * T) (L / (2 : ℝ) ^ v) θ ∧
                  B.seats ≤ H * (Fintype.card P.V * 2 ^ h)) := by
  obtain ⟨C, hC⟩ := law g hg
  obtain ⟨d₀, hex⟩ := eventually_atTop.mp hC
  obtain ⟨b, n, e, H, B, hn, he, beat⟩ := beats (.inl tag) (C + 12) (by omega)
  have hB := (beat 1 (by decide) k).loss
  obtain ⟨d, v, p, hlarge, hv, hp, hvp, hb, hK, hm, hq, ha⟩ :=
    choose_restart (C + 12) e b H (d₀ + g + C + 12) (↑(10000 * (C + 1) : ℕ)) B δ (by positivity) hB hδ hd
  let s : Plan := ⟨C, d, v, p, b ^ (2 * v), n * (2 * v), e ^ (2 * v), H ^ (2 * v), B⟩
  have grow : d < s.D := Nat.lt_two_pow_self
  have fits : s.Fits := ⟨(show C + 12 ≤ s.D by omega), hK, hb, hm, hq, ha⟩
  have red (K : Type) [Field K] [Algebra k K] :
      Reduction K s.c 3 s.b s.n s.e s.K s.ρ s.loss :=
    beat (2 * v) (by omega) K
  have pos := (red k).unit
  obtain ⟨A, M, _, _, _, go⟩ := hex d (by omega)
  have hd' : 0 < s.D := by unfold Plan.D; positivity
  have hf : 0 < s.floor := by unfold Plan.floor Plan.M; positivity
  refine ⟨s.D, s.n, v, p, s.budget A, s.floor, by omega, Nat.mul_pos hn (by omega), hv, hp, hvp, hf,
    A, M, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [go, eventually_ge_atTop (s.b * s.D ^ s.c)] with T hloc hT
  obtain ⟨R, hR, hRT, ex⟩ := hloc
  obtain ⟨z, hz, hunit, hunit'⟩ := s.units fits pos T hT
  refine ⟨R, hR, hRT, ?_⟩
  intro K fK tK aK hcard x y h a r L P hlen hr slack
  let : Algebra k K := ((algebraMap M K).comp (algebraMap k M)).toAlgebra
  have ok : (s.b * z) * s.D ^ s.C ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd' s.small)).trans hunit
  have hlocal := ex K fK tK aK hcard (s.b * z) (Nat.mul_pos pos hz) ok x y h (10000 * L) P
  exact hlocal.finish fits (red K) (lt_of_lt_of_le (by positivity) hT) hz hunit hunit' hlen hr slack

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Rounds.Costs -/

/-!
# Packing the occurrences into sphere cells

First treat the group number as a host coordinate. Split it off again
after choosing simultaneous balanced partitions. The candidate host
is common to all groups, while the occupied cells can vary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h a g D T : ℕ} {L θ : ℝ}
variable (P : Board F x y h)

structure Cells (a g D T : ℕ) (L : ℝ) where
  V : Type
  [fv : Fintype V]
  seats : Fintype.card V * 2 ^ a ≤ 2 * P.seats
  A : Type
  [fa : Fintype A]
  size : (Fintype.card A : ℝ) * D * T ≤ 17 * L
  site : A ↪ V × Cell a
  cell : P.diagram.V → A
  mass : ∀ c, push cell P.charge c ≤ (D : ℝ) * T
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := site (cell (P.diagram.source e))
    let p := site (cell (P.diagram.target e))
    p.2 = q.2 ∧ p.1 ∈ adj q.1

attribute [instance] Cells.fv Cells.fa

theorem Board.charge_nonneg (v : P.diagram.V) : 0 ≤ P.charge v :=
  (Nat.cast_nonneg _).trans (P.cover v)

abbrev Board.groupLoad (a : ℕ) (ha : a ≤ h) (v : P.V × Cell a) (i : Cell (h - a)) :=
  push (splitAddr P.V a ha ∘ P.place) P.charge (v, i)

abbrev Board.Plan (a : ℕ) (ha : a ≤ h) (g D T : ℕ) :=
  Grouping (inGroup a P.adj) (inGroup a P.adj) g g 1 ((D : ℝ) * T / 2) (P.groupLoad a ha)

theorem Board.groupBound (ha : a ≤ h) (ok : P.Ready g D T L θ) (v : P.V × Cell a) (i : Cell (h - a)) :
    0 ≤ P.groupLoad a ha v i ∧ P.groupLoad a ha v i ≤ (D : ℝ) * T / 2 := by
  refine ⟨push_nonneg _ _ P.charge_nonneg _, ?_⟩
  exact push_max _ (fun _ => True) P.charge _ (by positivity) (fun v => (ok.2.2.2 v).1)
    (by simp) ((splitAddr _ a ha).injective.comp P.one).injOn _

private theorem inGroup_sym (v z : P.V × Cell a) (hz : z ∈ inGroup a P.adj v) :
    v ∈ inGroup a P.adj z := by
  obtain ⟨he, hb⟩ := (mem_inGroup _ _ _ _).mp hz
  exact (mem_inGroup _ _ _ _).mpr ⟨P.sym _ _ he, hb.symm⟩

def Board.withCells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a))
    (G : P.Plan a ha.le g D T) : Cells P a ((4 * g) ^ 300) D T L := by
  let f := splitAddr P.V a ha.le ∘ P.place
  let w v i := push f P.charge (v, i)
  let N := inGroup a P.adj
  let B := (D : ℝ) * T / 2
  have hb : 0 < B := by unfold B; positivity
  let loc (p : (P.V × Cell a) × Cell (h - a)) := G.loc p.1 p.2
  let place : G.Colony ↪ Site P.V (h - a) × Cell a :=
    ⟨splitSite ∘ G.site, splitSite.injective.comp G.site_injective⟩
  have eq : (2 : ℝ) ^ 1 * B = (D : ℝ) * T := by unfold B; ring
  have count : (Fintype.card G.Colony : ℝ) * D * T ≤ 17 * L := by
    have total : (∑ v, ∑ i, w v i) ≤ L := by
      rw [← Fintype.sum_prod_type (push f P.charge), sum_push]
      exact ok.2.1
    have hs : (Fintype.card (P.V × Cell a) : ℝ) * ((D : ℝ) * T) ≤ L := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (h - a))
      refine le_trans ?_ slack
      simp only [Board.seats, Fintype.card_prod, card_cell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have he : (2 : ℝ) ^ a * 2 ^ (h - a) = 2 ^ h := by rw [← pow_add, Nat.add_sub_of_le ha.le]
      rw [← he]
      exact le_of_eq (by ring)
    have hm := G.card_bound
    change (Fintype.card G.Colony : ℝ) ≤ Fintype.card (P.V × Cell a) + 16 * (∑ v, ∑ i, w v i) / ((2 : ℝ) ^ 1 * B) at hm
    rw [eq] at hm
    have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ (D : ℝ) * T by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  refine {
    V := Site P.V (h - a)
    seats := ?_
    A := G.Colony
    size := count
    site := place
    cell := loc ∘ f
    mass := ?_
    adj := near P.adj g
    sym := near_symm P.sym g
    degree := near_card P.adj g hg ok.1
    edge := ?_ }
  · refine (Nat.mul_le_mul_right _ (Site.card P.V (h - a))).trans_eq ?_
    unfold Board.seats
    have he : (2 : ℕ) ^ (h - a) * 2 ^ a = 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel ha.le]
    rw [← he]
    ring
  · intro c
    rw [← push_comp]
    refine le_trans ?_ eq.le
    have hm := G.here_load hb.le (G.site c)
    simp only [Grouping.here, G.site_injective.eq_iff] at hm
    refine le_trans ?_ hm
    exact sum_le_sum (fun p _ => by unfold loc; split_ifs <;> rfl)
  · intro e
    let v := P.place (P.diagram.source e)
    let z := P.place (P.diagram.target e)
    obtain ⟨he, hz⟩ := P.edge e
    change z.2 = v.2 at he
    have h' : (z.1, ancestor ha.le z.2) ∈ N (v.1, ancestor ha.le v.2) :=
      (mem_inGroup _ _ _ _).mpr ⟨hz, congrArg (ancestor ha.le) he⟩
    have hd := G.here_full (inGroup_sym P) le_rfl h' (suffix a v.2)
    have hm := split_near P.adj g hd
    change (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).2 = _ ∧
      (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).1 ∈ _
    rw [congrArg (suffix a) he]
    exact ⟨hm.1.symm, hm.2⟩

theorem cells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a)) :
    Nonempty (Cells P a ((4 * g) ^ 300) D T L) := by
  let N := inGroup a P.adj
  have hd v : (N v).card ≤ g := by simpa [N, inGroup] using ok.1 v.1
  obtain ⟨G⟩ := pack_group N N g g hg hg (inGroup_sym P) (inGroup_sym P) (fun _ => subset_rfl) hd hd
    (le_refl 1) (by omega : 1 ≤ h - a) _ (by positivity) _ (P.groupBound ha.le ok)
  exact ⟨P.withCells hg hD hT ha ok slack G⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Moving exterior bits to identity stations

Introduce one identity per exterior bit. Coarsening these by cell gives
one immobile station in each cell that has exterior ports.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F V : Type} [Field F] {x y : Wire}

private def forget (T : Type) : (Σ _ : T, Unit) ≃ T where
  toFun := Sigma.fst
  invFun t := ⟨t, ()⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ident (F : Type) [Field F] (x y : Wire) : Border F (slots x ⊕ slots y) x y x y where
  table _ := ⟨.bit, .bit, fun i j => if i = j then 1 else 0⟩
  src := forget _
  dst := (forget _).trans (Equiv.sumComm _ _)

theorem ident_tensor (t : slots x ⊕ slots y) : (ident F x y).tensor t = t := by
  cases t <;> rfl

private theorem weight_ident (s u : Val x) (t v : Val y) :
    (ident F x y).weight s t u v = if s = u ∧ t = v then 1 else 0 := by
  unfold Border.weight
  rw [Fintype.prod_sum_type]
  change (∏ i, if bits x s i = bits x u i then (1 : F) else 0) *
    (∏ j, if bits y v j = bits y t j then 1 else 0) = _
  have delta (a : Wire) (b c : Val a) :
      (∏ i, if bits a b i = bits a c i then (1 : F) else 0) = if b = c then 1 else 0 := by
    by_cases h : b = c
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ((bits a).injective.ne h)
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [delta, eq_comm (a := v), ite_mul, one_mul, zero_mul, ite_and]

variable (G : Diagram F x y)

theorem eval_ident : ((ident F x y).attach G).eval = G.eval := by
  funext s t
  rw [Border.eval_attach]
  simp [weight_ident, ite_and, mul_ite]

theorem port_ident (i : slots x ⊕ slots y) : portEnd ((ident F x y).attach G) i = Sum.inr i := by
  cases i <;> rfl

variable [Fintype V] (o : G.V → V)

theorem port_coarsen (i : slots x ⊕ slots y) :
    portEnd (G.coarsen o) i = o (portEnd G i) := by cases i <;> rfl

theorem arity_coarsen (v : V) : (G.coarsen o).arity v ≤ push o (fun i => (G.arity i : ℝ)) v := by
  let f := fun i => (o (G.source i), o (G.target i))
  let e : (G.coarsen o).E ↪ G.E := Function.Embedding.subtype _
  have ha := site_arity (G.coarsen o) id v
  have h₁ : push id (fun i : (G.coarsen o).V => ((G.coarsen o).arity i : ℝ)) v =
      (G.coarsen o).arity v := by simp [push]
  rw [h₁] at ha
  rw [ha, site_arity]
  apply add_le_add
  · simp only [port_load, Function.id_comp]
    rw [show portEnd (G.coarsen o) = o ∘ portEnd G from funext (port_coarsen _ _)]
  · exact Nat.cast_le.mpr (degree_select f e v)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# The mobile and immobile stations in a cell

Use `D` slots for mobile stations and one for the exterior identity.
Discard the scalar slots only after retaining their product.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T : ℕ} {L : ℝ}
variable {P : Board F x y h} (C : Cells P a g D T L) (bin : P.diagram.V → Fin D)

abbrev Slot := C.A × Option (Fin D)
abbrev before (P : Board F x y h) := (ident F x y).attach P.diagram

def pack (v : P.diagram.V) : C.A × Fin D := (C.cell v, bin v)

def seat : (before P).V → C.Slot
  | .inl v => (C.cell v, some (bin v))
  | .inr q => (C.cell (portEnd P.diagram q), none)

abbrev grouped := (before P).coarsen (C.seat bin)
abbrev stations := (C.grouped bin).prune

def place (v : (C.stations bin).V) := C.site v.val.1

theorem evaluation : ∃ c : F, ∀ x y,
    c * (C.stations bin).eval x y = P.diagram.eval x y := by
  obtain ⟨c, hc⟩ := (C.grouped bin).eval_prune
  refine ⟨c, fun x y => (hc _ _).trans ?_⟩
  rw [Diagram.eval_coarsen, eval_ident]

theorem port (q : slots x ⊕ slots y) :
    (portEnd (C.stations bin) q).val = (C.cell (portEnd P.diagram q), none) := by
  cases q <;> rfl

theorem loopless (e : (C.stations bin).E) :
    (C.stations bin).source e ≠ (C.stations bin).target e :=
  fun h => e.property (congrArg Subtype.val h)

theorem contact (e : (C.stations bin).E) :
    let p := C.place bin ((C.stations bin).source e)
    let q := C.place bin ((C.stations bin).target e)
    q.2 = p.2 ∧ (q.1 = p.1 ∨ q.1 ∈ C.adj p.1) := by
  rcases e with ⟨i|j|k, _⟩
  · exact ⟨(C.edge i).1, .inr (C.edge i).2⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

def estimate (q : C.Slot) : ℝ :=
  q.2.elim (2 * exterior P.diagram C.cell q.1)
    (fun i => push (C.pack bin) P.charge (q.1, i))

omit [Field F] in
theorem estimate_nonneg (q : C.Slot) : 0 ≤ C.estimate bin q := by
  obtain ⟨c, _|i⟩ := q
  · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  · exact push_nonneg _ _ P.charge_nonneg _

theorem arity (v : (C.stations bin).V) : (C.stations bin).arity v ≤ C.estimate bin v.1 := by
  refine (arity_coarsen (before P) (C.seat bin) v.val).trans ?_
  unfold push
  rw [Fintype.sum_sum_type]
  obtain ⟨⟨c, _|i⟩, hv⟩ := v
  · simp only [seat, Prod.mk.injEq, reduceCtorEq, and_false, ite_false, sum_const_zero, zero_add,
      and_true]
    change _ ≤ 2 * (exterior P.diagram C.cell c : ℝ)
    rw [port_load, push, mul_sum]
    apply sum_le_sum
    intro q _
    change (if C.cell (portEnd P.diagram q) = c then (2 : ℝ) else 0) ≤ _
    simp [Function.comp_apply, mul_ite]
  · simp only [seat, Prod.mk.injEq, reduceCtorEq, and_false, ite_false, sum_const_zero, add_zero,
      Option.some.injEq]
    apply sum_le_sum
    intro v _
    simp only [pack, Prod.mk.injEq]
    split_ifs
    · exact P.cover v
    · exact le_rfl

omit [Field F] in
theorem exterior_le (c : C.A) : (exterior P.diagram C.cell c : ℝ) ≤ (D : ℝ) * T := calc
  _ ≤ push C.cell (fun v => (P.diagram.arity v : ℝ)) c := by
    rw [site_arity]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  _ ≤ push C.cell P.charge c := push_le_push _ P.cover _
  _ ≤ _ := C.mass c

omit [Field F] in
theorem cell_estimate (c : C.A) : (∑ i, C.estimate bin (c, i)) ≤ 3 * (D : ℝ) * T := by
  rw [Fintype.sum_option]
  change 2 * (exterior P.diagram C.cell c : ℝ) + (∑ i, push (C.pack bin) P.charge (c, i)) ≤ _
  rw [← push_fst, push_comp, show Prod.fst ∘ C.pack bin = C.cell from rfl]
  linarith [C.exterior_le c, C.mass c]

omit [Field F] in
theorem estimate_squares
    (bound : ∑ z, (push (C.pack bin) P.charge z) ^ 2 ≤ 3 * L * T)
    (exposed : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    (∑ z, (C.estimate bin z) ^ 2) ≤ 7 * L * T := by
  have he : (∑ c, (exterior P.diagram C.cell c : ℝ)) = wd x + wd y := by
    simp only [port_load, sum_push, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_sum, card_slots, Nat.cast_add]
  have he' : (∑ c, (2 * (exterior P.diagram C.cell c : ℝ)) ^ 2) ≤ 4 * L * T := calc
    _ ≤ ∑ c, 4 * ((D : ℝ) * T) * exterior P.diagram C.cell c := by
      apply sum_le_sum
      intro c _
      nlinarith only [mul_le_mul_of_nonneg_right (C.exterior_le c)
        (Nat.cast_nonneg (α := ℝ) (exterior P.diagram C.cell c))]
    _ ≤ _ := by
      rw [← mul_sum, he]
      rw [Nat.cast_add] at exposed
      linarith only [mul_le_mul_of_nonneg_right exposed (Nat.cast_nonneg (α := ℝ) T)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  rw [sum_add_distrib]
  rw [Fintype.sum_prod_type] at bound
  exact (add_le_add he' bound).trans_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

/-!
# Uniform width for the local input

A station can touch at most `D+1` slots in each of at most `g+1`
cells. Padding both orientations therefore adds at most `4T` to
its arity when `g < D` and `R D² ≤ T`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T R : ℕ} {L : ℝ}
variable {P : Board F x y h} (C : Cells P a g D T L) (bin : P.diagram.V → Fin D)

theorem count_slots (s : Finset C.V) (i : Cell a) (p : (C.stations bin).V → Prop)
    [DecidablePred p]
    (hp : ∀ v, p v → (C.place bin v).1 ∈ s ∧ (C.place bin v).2 = i) :
    Fintype.card {v // p v} ≤ s.card * (D + 1) := by
  let f (v : {v // p v}) : s × Option (Fin D) :=
    (⟨(C.place bin v.1).1, (hp _ v.2).1⟩, v.1.val.2)
  have inj : Function.Injective f := by
    intro v w he
    have ha := congrArg (fun t : s × Option (Fin D) => t.1.val) he
    have hz := (hp _ v.2).2.trans (hp _ w.2).2.symm
    have hb := congrArg Prod.snd he
    exact Subtype.ext (Subtype.ext (Prod.ext (C.site.injective (Prod.ext ha hz)) hb))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj

omit [Field F] in
private theorem width_pos {G : Diagram F x y} {v w : G.V} (h : 0 < G.width v w) :
    ∃ e, G.source e = v ∧ G.target e = w := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp h
  exact ⟨e.1, e.2⟩

private theorem contacts (v : (C.stations bin).V) :
    Fintype.card {w // 0 < (C.stations bin).width v w ∨ 0 < (C.stations bin).width w v} ≤
      (g + 1) * (D + 1) := by
  let p := C.place bin v
  let s := insert p.1 (C.adj p.1)
  have hs : s.card ≤ g + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (C.degree p.1) _)
  refine le_trans (C.count_slots bin s p.2 _ ?_) (Nat.mul_le_mul_right _ hs)
  intro w hw
  rw [show s = insert p.1 (C.adj p.1) from rfl, mem_insert]
  rcases hw with hw | hw
  · obtain ⟨e, hs, ht⟩ := width_pos hw
    have he := C.contact bin e
    rw [hs, ht] at he
    exact ⟨he.2, he.1⟩
  · obtain ⟨e, hs, ht⟩ := width_pos hw
    have he := C.contact bin e
    rw [hs, ht] at he
    exact ⟨he.2.imp Eq.symm (C.sym _ _), he.1.symm⟩

abbrev padded (R : ℕ) := (C.stations bin).pad R

theorem arity_padded (hg : g < D) (hR : R * D ^ 2 ≤ T) (v : (C.stations bin).V) :
    ((C.padded bin R).arity v : ℝ) ≤ C.estimate bin v.1 + 4 * T := by
  have hm : 2 * R * ((g + 1) * (D + 1)) ≤ 4 * T := calc
    _ ≤ 2 * R * (D * (2 * D)) := by gcongr <;> omega
    _ = 4 * (R * D ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hR
  have hx : (C.padded bin R).arity v ≤ (C.stations bin).arity v + 4 * T :=
    ((C.stations bin).arity_pad R v).trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left (2 * R) (C.contacts bin v)).trans hm) _)
  exact (Nat.cast_le.mpr hx).trans (by push_cast; exact add_le_add_left (C.arity bin v) _)

private theorem sum_slots (f : C.Slot → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ v : (C.stations bin).V, f v.1) ≤ ∑ z, f z := by
  let e : (C.stations bin).V ↪ C.Slot := Function.Embedding.subtype _
  change (∑ v : (C.stations bin).V, f (e v)) ≤ _
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hf z

theorem padded_mass (hg : g < D) (hR : R * D ^ 2 ≤ T) (p : C.V × Cell a) :
    push (C.place bin) (fun v => ((C.padded bin R).arity v : ℝ)) p ≤ 100 * (D : ℝ) * T := by
  let f (z : C.Slot) := if C.site z.1 = p then C.estimate bin z + 4 * T else 0
  have hf z : 0 ≤ f z := by
    have := C.estimate_nonneg bin z
    unfold f
    positivity
  refine le_trans ?_ ((C.sum_slots bin f hf).trans ?_)
  · apply sum_le_sum
    intro v _
    by_cases h : C.site v.1.1 = p
    · simpa only [f, place, h, ite_true] using C.arity_padded bin hg hR v
    · simp only [f, place, h, ite_false, le_refl]
  rw [Fintype.sum_prod_type]
  by_cases hp : ∃ c, C.site c = p
  · obtain ⟨c, rfl⟩ := hp
    rw [Fintype.sum_eq_single c]
    swap
    · intro b hb
      simp [f, hb]
    simp only [f, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have ht : (T : ℝ) ≤ D * T := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ D by omega))
    nlinarith only [ht, C.cell_estimate bin c, Nat.cast_nonneg (α := ℝ) T]
  · have hn c : C.site c ≠ p := fun he => hp ⟨c, he⟩
    simp only [f, hn, ite_false, sum_const_zero]
    positivity

theorem padded_squares (hg : g < D) (hR : R * D ^ 2 ≤ T)
    (budget : ∑ z, (C.estimate bin z) ^ 2 ≤ 7 * L * T) :
    (∑ v, ((C.padded bin R).arity v : ℝ) ^ 2) ≤ 10000 * L * T := by
  let f (z : C.Slot) := 2 * (C.estimate bin z) ^ 2 + 32 * (T : ℝ) ^ 2
  have hf z : 0 ≤ f z := by unfold f; positivity
  refine le_trans ?_ ((C.sum_slots bin f hf).trans ?_)
  · apply sum_le_sum
    intro v _
    have he := C.arity_padded bin hg hR v
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) he 2
    unfold f
    nlinarith only [this, sq_nonneg (C.estimate bin v.1 - 4 * T)]
  have hL : 0 ≤ L := by
    have hn : (0 : ℝ) ≤ (Fintype.card C.A : ℝ) * D * T := by positivity
    linarith [C.size]
  have count : Fintype.card C.Slot ≤ 2 * Fintype.card C.A * D := by
    simp only [Slot, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hcount : (Fintype.card C.Slot : ℝ) * T ≤ 34 * L := by
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg (α := ℝ) T)
    push_cast at hx
    linarith only [hx, C.size]
  have ht := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg (α := ℝ) T)
  simp only [f, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  nlinarith only [budget, ht, mul_nonneg hL (Nat.cast_nonneg (α := ℝ) T)]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

/-! # The grouping step before local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T R : ℕ} {L θ : ℝ}

def Cells.input {P : Board F x y h} (C : Cells P a g D T L)
    (hg : g < D) (hR : 0 < R) (hr : R * D ^ 2 ≤ T)
    (hL : 0 ≤ L) (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) (b : P.diagram.V → Fin D)
    (hb' : ∑ z, (push (C.pack b) P.charge z) ^ 2 ≤ 3 * L * T) :
    Input F x y a D T R g (10000 * L) := by
  let G := C.stations b
  let p := C.place b
  let mobile (v : G.V) := v.val.2 ≠ none
  have present : (univ.image p).card ≤ Fintype.card C.A := by
    refine (card_le_card (t := univ.image C.site) ?_).trans card_image_le
    rintro z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ v.val.1)
  have fixed : Fintype.card {v : G.V // ¬mobile v} ≤ Fintype.card C.A := by
    apply Fintype.card_le_of_injective (fun v : {v : G.V // ¬mobile v} => v.val.val.1)
    intro v w he
    exact Subtype.ext (Subtype.ext (Prod.ext he ((not_ne_iff.mp v.2).trans (not_ne_iff.mp w.2).symm)))
  have hsize (m : ℕ) (hm : m ≤ Fintype.card C.A) : (m : ℝ) * D * T ≤ 10000 * L := calc
    _ ≤ (Fintype.card C.A : ℝ) * D * T := by gcongr
    _ ≤ _ := C.size.trans (by linarith)
  exact {
    V := C.V
    diagram := G.pad R
    place := p
    adj := C.adj
    sym := C.sym
    degree := C.degree
    edge e := by
      obtain ⟨i, h₁, h₂⟩ := G.contact_pad R e
      rw [← h₁, ← h₂]
      exact C.contact b i
    loopless e := by
      obtain ⟨i, h₁, h₂⟩ := G.contact_pad R e
      rw [← h₁, ← h₂]
      exact C.loopless b i
    positive v := v.property.trans_le (G.arity_le_pad R v)
    width := G.divisible_pad hR
    mobile := mobile
    ext t := by
      have hv : portEnd (G.pad R) t = portEnd G t := by cases t <;> rfl
      unfold mobile
      rw [hv, C.port b]
      exact not_not.mpr rfl
    occupied := by exact_mod_cast hsize _ present
    immobile := by
      have hh := hsize _ fixed
      simp only [Fintype.card_eq_nat_card] at hh ⊢
      exact_mod_cast hh
    count m := by
      have hx := C.count_slots b {m.1} m.2 (fun v => C.place b v = m)
        (fun _ he => by rw [he]; simp)
      rw [card_singleton, one_mul] at hx
      exact hx.trans (by omega)
    mass := C.padded_mass b hg hr
    squares := C.padded_squares b hg hr (C.estimate_squares b hb' ext) }

private theorem Cells.prepare {P : Board F x y h} (C : Cells P a g D T L)
    (hg : g < D) (hR : 0 < R) (hr : R * D ^ 2 ≤ T)
    (sum : ∑ v, P.charge v ≤ L) (sq : ∑ v, P.charge v ^ 2 ≤ L * T)
    (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    ∃ (Q : Input F x y a D T R g (10000 * L)) (c : F),
      (∀ i j, c * Q.diagram.eval i j = P.diagram.eval i j) ∧
      Fintype.card Q.V * 2 ^ a ≤ 2 * P.seats := by
  obtain ⟨b, hb⟩ := bins C.cell P.charge D T (by omega) P.charge_nonneg C.mass
  have hb' : ∑ z, (push (C.pack b) P.charge z) ^ 2 ≤ 3 * L * T := by
    refine hb.trans ?_
    linarith only [sq, mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) T)]
  let G := C.stations b
  let Q := C.input hg hR hr ((sum_nonneg fun v _ => P.charge_nonneg v).trans sum) ext b hb'
  obtain ⟨c, hc⟩ := C.evaluation b
  refine ⟨Q, c, fun i j => ?_, C.seats⟩
  change c * (G.pad R).eval i j = _
  rw [G.eval_pad]
  exact hc i j

/-- The first grouping step supplies the input to local concentration with
an absolute change in the total budget. -/
theorem prepare (P : Board F x y h) (hg : 0 < g) (hd : (4 * g) ^ 300 < D) (ht : 0 < T)
    (hR : 0 < R) (hr : R * D ^ 2 ≤ T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a)) (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    ∃ (Q : Input F x y a D T R ((4 * g) ^ 300) (10000 * L)) (c : F),
      (∀ i j, c * Q.diagram.eval i j = P.diagram.eval i j) ∧
      Fintype.card Q.V * 2 ^ a ≤ 2 * P.seats := by
  obtain ⟨C⟩ := cells P hg (by omega) ht ha ok slack
  exact C.prepare hd hR hr ok.2.1 ok.2.2.1 ext

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Adding the sphere grouping to the downstream round -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset

def localDegree := (4 * 5 : ℕ) ^ 300

theorem localDegree_large : 8 ≤ localDegree := by
  unfold localDegree
  generalize he : 300 = n
  exact (by decide : 8 ≤ 4 * 5).trans (Nat.le_self_pow (by omega : n ≠ 0) _)

variable {F : Type} [Field F] {δ : ℝ}

theorem Design.step (p : Design δ) (T R H n : ℕ) (θ : ℝ)
    (hD : localDegree < p.D) (ht : 0 < T) (hR : 0 < R) (hr' : R * p.D ^ 2 ≤ T)
    (hH : 2 * H ≤ p.overhead) (hd : p.D ≤ p.overhead) (hs : p.steps = n + 1) (hf : p.floor ≤ θ)
    (next : ∀ (x y : Wire) (h a r : ℕ) (L : ℝ)
      (Q : Input F x y h p.D T R localDegree (10000 * L)),
      a + n * r ≤ h → H ≤ 2 ^ r → (H : ℝ) * T * (Fintype.card Q.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r →
      Expansion Q.diagram.eval (H * (1 + Nat.clog 2 (T + 1))*⌈L / (T : ℝ)⌉₊) (fun S : Board F x y a =>
        S.Ready 4 p.D (2 ^ p.growth * T) (L / 2 ^ p.gain) θ ∧ S.seats ≤ H * (Fintype.card Q.V * 2 ^ h))) :
    p.Works F T := by
  intro x y h P r a L ok ha hsize ext slack
  have hr : 0 < r := by
    by_contra! h
    have := p.overhead_large
    rw [show r = 0 by omega, pow_zero] at hsize
    omega
  have hL : 0 ≤ L := (by positivity : 0 ≤ ((wd x + wd y : ℕ) : ℝ) * p.D).trans ext
  let b := a + n * r
  have hb : b + r ≤ h := by
    rw [hs, add_mul, one_mul] at ha
    unfold b
    omega
  have budget : (P.seats : ℝ) * p.D * T ≤ L * (2 : ℝ) ^ (h - b) := calc
    _ = (p.D : ℝ) * T * P.seats := by ring
    _ ≤ (p.overhead : ℝ) * T * P.seats := by gcongr
    _ ≤ L * (2 : ℝ) ^ r := slack
    _ ≤ _ := by gcongr <;> solve | norm_num | omega
  obtain ⟨Q, c, he, hq⟩ := prepare P (by decide : 0 < 5) hD ht hR hr' (by omega : b < h) ok budget ext
  have cap : H * (Fintype.card Q.V * 2 ^ b) ≤ p.overhead * P.seats := calc
    _ ≤ H * (2 * P.seats) := Nat.mul_le_mul_left _ hq
    _ = 2 * H * P.seats := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hH
  have hsl : (H : ℝ) * T * (Fintype.card Q.V * 2 ^ b : ℕ) ≤ L * (2 : ℝ) ^ r := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg (α := ℝ) T)
    simp only [Nat.cast_mul] at ht' ⊢
    linarith
  obtain ⟨I, _, Q', coeff, hI, he', out⟩ := next x y b a r L Q le_rfl (by omega) hsl
  refine ⟨I, inferInstance, Q', fun i => c * coeff i, hI.trans ?_, ?_, ?_⟩
  · unfold bits
    gcongr <;> omega
  · intro x y
    simp only [mul_assoc, ← mul_sum, he', he]
  · exact fun i => ⟨(out i).1.relax (by decide) le_rfl hf, (out i).2.trans cap⟩

/-- One working extension can serve arbitrarily many width scales. -/
theorem design (tag : Radix.WideTag F) (law : LocalLaw F 10) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (p : Design δ) (A T₀ : ℕ) (M : Type) (_ : Field M) (_ : Finite M) (_ : Algebra F M),
      ∀ T ≥ T₀, ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra M K),
        A * (1 + T) ^ A ≤ Fintype.card K → p.Works K T := by
  obtain ⟨D, n, v, b, H, θ, hD, hn, hv, hb, hvb, hθ, A, M, _, _, _, hm⟩ :=
    downstream tag law hδ hδ' localDegree (by have := localDegree_large; omega)
  let p : Design δ :=
    ⟨D, n + 1, v, b, 2 * H + D, min θ 4, localDegree_large.trans hD.le, by omega, hv, hb,
      by have := localDegree_large; omega, lt_min hθ (by norm_num), min_le_right _ _, hvb⟩
  obtain ⟨T₀, hcut⟩ := Filter.eventually_atTop.mp hm
  refine ⟨p, A, T₀ + 1, M, inferInstance, inferInstance, inferInstance, ?_⟩
  intro T hT K _ _ _ large
  obtain ⟨R, hR, hr, ok⟩ := hcut T (by omega)
  exact p.step T R H n θ hD (by omega) hR hr (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    rfl (min_le_left _ _) (ok K inferInstance inferInstance inferInstance large)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Terminal family of a stage

The weighted sum represents the whole tensor power exactly. This is
the expansion before the realization of its transcript as one network.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Filter

variable {δ : ℝ} {p : Design δ} {M n T₀ : ℕ} {a b ξ : ℝ}

def Levels.Terminal {K : Type} [Field K] {x y : Wire} (v : Levels p M)
    (k : Val x → Val y → K) (m : ℕ) : Prop :=
  Expansion (power k v.batch) (v.selector m)
    (fun Q : Board K _ _ v.remaining =>
      Q.Ready 5 p.D v.finalWidth (v.finalBudget m) p.floor ∧
        Q.seats ≤ p.overhead ^ v.j * v.allocation m)

theorem Levels.Suits.mass {v : Levels p M} (h : v.Suits n T₀ a b ξ) (m : ℕ) :
    v.finalBudget m ≤ 32 * (m : ℝ) * (v.stack + 1) * v.batch * (Nat.clog 2 n : ℝ) ^ (-a) := by
  obtain ⟨_, hh, _, _, _, _, _, hb, _⟩ := h
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  unfold Levels.finalBudget
  have eq : (v.allocation m : ℝ) * 2 ^ v.stack = 32 * (m : ℝ) * (v.stack + 1) * v.batch := by
    unfold Levels.allocation Levels.batch
    push_cast
    ring
  rw [eq]
  gcongr

private theorem exterior_limit {e D m j : ℕ} {H a : ℝ} (hh : 1 < H)
    (he : (e : ℝ) ≤ m * H ^ (-(2 * a))) (hsize : (D : ℝ) * (2 : ℝ) ^ j ≤ H ^ (2 * a)) :
    e * D * 2 ^ j ≤ m := by
  have bound : (e : ℝ) * D * 2 ^ j ≤ m := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)) ?_
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv] at he
    exact (le_div_iff₀ (by positivity)).mp he
  exact_mod_cast bound

theorem Levels.Suits.run {v : Levels p M} (h : v.Suits n T₀ a b ξ)
    {K : Type} [Field K] (works : ∀ T, T₀ ≤ T → T ≤ (Nat.clog 2 n) ^ 4 → p.Works K T)
    {x y : Wire} (G : Diagram K x y) (m : ℕ) (hm : G.cost ≤ m)
    (arity : ∀ i, (G.arity i : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b)
    (ext : ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a))) :
    v.Terminal G.eval m := by
  obtain ⟨_, hh, _, _, hw, _, hcut, _, hsize, _, hT, _⟩ := h
  apply p.run G v.stack v.j v.remaining v.group m hm _ _
    (exterior_limit hh ext hsize) v.room
  · intro i
    exact_mod_cast (arity i).trans hw
  · intro i hi
    apply works
    · exact hcut.trans (Nat.le_mul_of_pos_left _ (by positivity))
    · refine le_trans ?_ hT
      unfold Design.width Levels.finalWidth
      rw [mul_comm, ← pow_add]
      gcongr; omega

/-- Sections 4 and 5 up to the terminal expansion. The size of the
working field and the replication bound are uniform in the input. -/
theorem terminal {F : Type} [Field F] (tag : Radix.WideTag F) (law : LocalLaw F 10)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ (p : Design δ) (A T₀ : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      ∀ (M : ℕ) (a b ξ : ℝ), 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 0 < ξ →
      ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + (Nat.clog 2 n) ^ 4) ^ A ≤ Fintype.card K →
          ∀ (x y : Wire) (k : Val x → Val y → K) (m s u : ℕ) (labels : Set (Table K)),
            Wide K u labels x y k s → s ≤ m → (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b →
            ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a)) → v.Terminal k m := by
  obtain ⟨p, A, T₀, L, _, _, _, ok⟩ := design tag law hδ hd
  refine ⟨p, A, T₀, L, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M a b ξ ha ha' hb hb' hx
  filter_upwards [p.levels hd T₀ M ha ha' hb hb' hx] with n hn
  obtain ⟨v, hv⟩ := hn
  refine ⟨v, hv, ?_⟩
  intro K _ _ _ size x y k m s u labels net hm hu he
  obtain ⟨G, rfl, hs, hc⟩ := net.diagram
  refine hv.run ?_ G m (hc.le.trans hm) (fun i => (Nat.cast_le.mpr (hs i).1).trans hu) he
  intro T ht hmax
  apply ok T ht K inferInstance inferInstance inferInstance
  refine le_trans ?_ size
  gcongr

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Terminal size estimates

Absorb powers of the logarithm of the height using arbitrary positive
slack. The exponent in the seat estimate does not depend on how many
blocks are reserved at the end.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Filter

variable {δ : ℝ} {p : Design δ} {M n T₀ : ℕ} {a b ξ : ℝ}

private def C₀ := 2 / Real.log 2 + 3

private theorem c_pos : 0 < C₀ := by unfold C₀; positivity

private theorem log_bound {t : ℕ} {h : ℝ} (hh : 1 ≤ Real.log h)
    (ht : (2 : ℝ) ^ t ≤ h ^ 2) : (t : ℝ) + 2 ≤ C₀ * Real.log h := by
  have hb := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hb
  have := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hb
  unfold C₀
  rw [add_mul, div_mul_eq_mul_div]
  linarith

private theorem indices {v : Levels p M} (hv : v.Suits n T₀ a b ξ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hh : 2 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n)) :
    let c := C₀ * Real.log (Nat.clog 2 n)
    (v.stack : ℝ) + 2 ≤ c ∧ (v.j : ℝ) ≤ c := by
  let h : ℝ := Nat.clog 2 n
  have hh' : 1 ≤ h := by linarith
  obtain ⟨_, _, _, _, _, ht, _, _, hj, _⟩ := hv
  constructor
  · apply log_bound hl
    calc
      _ ≤ _ := ht
      _ ≤ h * h := mul_le_mul hh (by simpa using Real.rpow_le_rpow_of_exponent_le hh' hb)
        (by positivity) (by positivity)
      _ = _ := (pow_two h).symm
  · have he : (2 : ℝ) ^ v.j ≤ h ^ 2 := calc
      _ ≤ (2 : ℝ) ^ (p.gain * v.j) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ p.gain_pos)
      _ ≤ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) := le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega))
      _ ≤ h ^ (2 * a) := hj
      _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh' (by linarith)
      _ = _ := Real.rpow_two h
    exact (le_add_of_nonneg_right (by norm_num)).trans (log_bound hl he)

def Levels.Costs (v : Levels p M) (n m : ℕ) (a b τ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  let S := (2 : ℝ) ^ v.blocks
  (v.selector m : ℝ) ≤ m * S * h ^ τ ∧
  ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) ≤ m * S * h ^ (p.groupRate * a + τ) ∧
  v.finalBudget m ≤ m * v.batch * h ^ (-a + τ) ∧
  (p.D : ℝ) * v.finalWidth ≤ h ^ (b + (1 + δ / 3) * a + τ)

theorem Design.costs (p : Design δ) {τ : ℝ} (hτ : 0 < τ) (ha : a ≤ 1) (hb : b ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M), v.Suits n T₀ a b ξ →
      ∀ m, v.Costs n m a b τ := by
  let A : ℝ := 32 * p.overhead * (1 + p.growth) * C₀ ^ 3
  let B : ℝ := 32 * (2 : ℝ) ^ (2 * p.groupRate) * C₀
  have ht := Shaving.tendsto_height
  filter_upwards [ht.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually (Shaving.polylog_le A 3 hτ),
    ht.eventually (Shaving.polylog_le B 1 hτ),
    ht.eventually (Shaving.polylog_le (32 * C₀) 1 hτ),
    ((tendsto_rpow_atTop hτ).comp ht).eventually_ge_atTop ((p.D : ℝ) * (2 : ℝ) ^ (p.growth + 1))]
    with n hh hl hA hB hC hD v hv m
  let h : ℝ := Nat.clog 2 n
  have hpos : 0 < h := by linarith
  let S := (2 : ℝ) ^ v.blocks
  let c := C₀ * Real.log h
  have hc : 0 ≤ c := mul_nonneg c_pos.le (zero_le_one.trans hl)
  obtain ⟨hs, hj⟩ := indices hv ha hb hh hl
  have hs' : (v.stack : ℝ) + 1 ≤ c := by linarith
  have hi : 2 + (v.stack : ℝ) + p.growth * v.j ≤ (1 + p.growth) * c := by
    linarith only [hs, mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) p.growth)]
  have mass := hv.mass m
  obtain ⟨_, _, _, _, _, _, _, _, _, hw, _, hr, _⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ c * (p.overhead * ((1 + p.growth) * c) * (32 * m * c * S)) := by
        unfold Levels.selector Levels.allocation
        push_cast
        gcongr
      _ = m * S * (A * (Real.log h) ^ 3) := by unfold A c; ring
      _ ≤ m * S * h ^ τ := mul_le_mul_of_nonneg_left hA (by unfold S; positivity)
  · have hp : p.overhead ^ v.j ≤ 2 ^ v.group := calc
      _ ≤ p.overhead ^ (v.j + 1) := Nat.pow_le_pow_right (by have := p.overhead_large; omega) (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (by positivity)).trans v.room
    have hp' : (p.overhead : ℝ) ^ v.j ≤ (2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a) :=
      le_trans (by exact_mod_cast hp) hr
    calc
      _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) * (32 * m * c * S) := by
        unfold Levels.allocation
        push_cast
        gcongr
      _ = m * S * h ^ (p.groupRate * a) * (B * (Real.log h) ^ 1) := by unfold B c; ring
      _ ≤ m * S * h ^ (p.groupRate * a) * h ^ τ := mul_le_mul_of_nonneg_left hB (by unfold S; positivity)
      _ = _ := by rw [Real.rpow_add hpos, mul_assoc]
  · calc
      _ ≤ _ := mass
      _ ≤ 32 * (m : ℝ) * c * v.batch * h ^ (-a) := by gcongr
      _ = (m : ℝ) * v.batch * h ^ (-a) * (32 * C₀ * (Real.log h) ^ 1) := by unfold c; ring
      _ ≤ (m : ℝ) * v.batch * h ^ (-a) * h ^ τ := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by rw [Real.rpow_add hpos, mul_assoc]
  · calc
      _ ≤ (p.D : ℝ) * ((2 : ℝ) ^ (p.growth + 1) * h ^ (b + (1 + δ / 3) * a)) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ h ^ τ * h ^ (b + (1 + δ / 3) * a) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by rw [mul_comm, ← Real.rpow_add hpos]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Rounds.Install -/

/-!
# Installing the expansion as one network

An installation consists of an initialization map, a sequence of
weighted transitions and a terminal evaluator. The inequalities
separate the short-control cost per allocated seat from the cost
of handling the terminal payload and the original exterior.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Filter Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ}
variable {K : Type} [Field K] {x y : Wire}

structure Installation (k : Val x → Val y → K) (d : ℕ) where
  u : ℕ
  hu : 3 ≤ u
  labels : Finset (Table K)
  start : Snapshot.{1} K (copies x d) (copies y d)
  stop : Snapshot.{1} K (copies x d) (copies y d)
  first : start.state
  scalar : K
  exactPower : (fun x y => scalar * start.eval first x y) = power k d
  m₁ : ℕ
  m₂ : ℕ
  m₃ : ℕ
  init : Map K u labels (.wire (.pair (copies x d) (copies y d))) start.port
    (fun q => start.encode first q.1 q.2) m₁
  run : Transforms K u labels start stop m₂
  finish : Finishes K u labels stop m₃

def Installation.cost {k : Val x → Val y → K} {d : ℕ} (A : Installation k d) :=
  A.m₁ + (A.m₂ + A.m₃) + 4 * (d * wd y) + 1

theorem Installation.labeled {k : Val x → Val y → K} {d : ℕ} (A : Installation k d)
    {B : ℕ} (h : A.labels.card ≤ B) :
    ∃ s ≤ A.cost, Labeled (power k d) B s A.u := by
  obtain ⟨s, hs, hw⟩ := Finishes.start A.hu A.first A.init (A.run.finish A.finish)
  have sc : Wide K A.u A.labels .unit .unit (fun _ _ => A.scalar) 1 :=
    .table _ _ _ (Nat.zero_le _) (.inl (by decide))
  have net := ((hw.par sc).pre (.unit' _)).post (.unit' _)
  rw [wd_copies] at hs
  refine ⟨s + 1, Nat.add_le_add_right hs _, A.labels, h, ?_⟩
  rw [← A.exactPower]
  simpa only [mul_comm] using net

variable (v : Levels p M)

def Levels.work (m e : ℕ) (h a : ℝ) (c : ℕ) : ℝ :=
  (p.overhead ^ v.j * v.allocation m : ℕ) * h ^ (c * a) + v.finalBudget m + (v.batch * e : ℕ)

/-- Cost and arity required of the explicit implementation. The
logarithmic slack must also pay for reading the input and closing
the output of the sequence of transformations. -/
def Levels.Installed (n m c : ℕ) (a : ℝ) (k : Val x → Val y → K) : Prop :=
  let h : ℝ := Nat.clog 2 n
  let τ := a * δ / 6
  ∃ I : Installation k v.batch, I.labels.card ≤ Shaving.dictionary n ∧
    (I.cost : ℝ) ≤ h ^ τ * v.work m (wd x + wd y) h a c ∧
    (I.u : ℝ) ≤ h ^ τ * (p.D * (v.finalWidth : ℝ))

private theorem costs {n m c T₀ : ℕ} {a b ξ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (small : (p.groupRate + c + 1 : ℕ) * a ≤ b)
    (hv : v.Suits n T₀ a b ξ) (hcost : v.Costs n m a b (a * δ / 6))
    (large : 3 ≤ (Nat.clog 2 n : ℝ) ^ (a * δ / 6))
    {e : ℕ} (he : (e : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a))) :
    let h : ℝ := Nat.clog 2 n
    h ^ (a * δ / 6) * v.work m e h a c ≤ m * (v.batch : ℝ) * h ^ (-((1 - δ) * a)) ∧
      h ^ (a * δ / 6) * (p.D * (v.finalWidth : ℝ)) ≤ h ^ (b + (1 + δ) * a) := by
  let h : ℝ := Nat.clog 2 n
  let τ := a * δ / 6
  have hτ : 0 < τ := by unfold τ; positivity
  have hh : 1 ≤ h := hv.2.1.le
  have hh' : 0 < h := zero_lt_one.trans_le hh
  let X := (m : ℝ) * (v.batch : ℝ) * h ^ (-a + τ)
  have hx : 0 ≤ X := by unfold X; positivity
  have hS : (2 : ℝ) ^ v.blocks * h ^ b ≤ v.batch := by
    unfold Levels.batch
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hv.2.2.2.2.1 (by positivity)
  obtain ⟨_, hctrl, hterm, hwidth⟩ := hcost
  have control : (p.overhead ^ v.j * v.allocation m : ℕ) * h ^ (c * a) ≤ X := calc
    _ ≤ (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (p.groupRate * a + τ) * h ^ (c * a) := by gcongr
    _ = (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (p.groupRate * a + τ + c * a) := by rw [Real.rpow_add hh' _ (c * a)]; ring
    _ ≤ (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (b + (-a + τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hh
      push_cast at small; linarith
    _ = m * ((2 : ℝ) ^ v.blocks * h ^ b) * h ^ (-a + τ) := by rw [Real.rpow_add hh']; ring
    _ ≤ X := by unfold X; gcongr
  have ext : (v.batch * e : ℕ) ≤ X := calc
    _ = (v.batch : ℝ) * e := Nat.cast_mul _ _
    _ ≤ v.batch * ((m : ℝ) * h ^ (-(2 * a))) := by gcongr
    _ = (m : ℝ) * v.batch * h ^ (-(2 * a)) := by ring
    _ ≤ X := by unfold X; gcongr; linarith
  have work : v.work m e h a c ≤ 3 * X := by
    unfold Levels.work
    change v.finalBudget m ≤ X at hterm
    linarith only [control, hterm, ext]
  constructor
  · calc
      _ ≤ h ^ τ * (h ^ τ * X) := mul_le_mul_of_nonneg_left
        (work.trans (mul_le_mul_of_nonneg_right large hx)) (by positivity)
      _ = (m : ℝ) * v.batch * h ^ (τ + (τ + (-a + τ))) := by
        rw [Real.rpow_add hh' τ, Real.rpow_add hh' τ]; unfold X; ring
      _ ≤ _ := by gcongr; dsimp [τ]; nlinarith
  · calc
      _ ≤ h ^ τ * h ^ (b + (1 + δ / 3) * a + τ) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = h ^ (τ + (b + (1 + δ / 3) * a + τ)) := (Real.rpow_add hh' _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh (by unfold τ; nlinarith)

/-- One stage can accept any input dictionary for which installations
are supplied. Its output uses the fixed smaller dictionary bound. -/
theorem Levels.stage_of_installations {n c T₀ S : ℕ} {a b ξ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (small : (p.groupRate + c + 1 : ℕ) * a ≤ b)
    (hv : v.Suits n T₀ a b ξ) (hc : ∀ m, v.Costs n m a b (a * δ / 6))
    (hg : 3 ≤ (Nat.clog 2 n : ℝ) ^ (a * δ / 6))
    (h : ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
      n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) → G.cost ≤ m →
      G.Admits u labels → labels.card ≤ S → (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b →
      ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a)) → v.Installed n m c a G.eval) :
    ArityStep K n S (Shaving.dictionary n) b δ a ξ := by
  intro x y k s u m hnet hu hs hl hm he
  obtain ⟨labels, hlabels, hnet⟩ := hnet
  obtain ⟨G, rfl, had, hsc⟩ := hnet.diagram
  obtain ⟨I, hfew, hsize, hwidth⟩ := h x y G m u labels hl hm (hsc.le.trans hs) had hlabels hu he
  obtain ⟨t, ht, hnet⟩ := I.labeled hfew
  obtain ⟨hc, hw⟩ := costs v ha hδ small hv (hc m) hg he
  have hpos : 1 ≤ v.batch := by unfold Levels.batch; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbatch : (v.batch : ℝ) ≤ (n : ℝ) ^ ξ := by
    rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  exact ⟨v.batch, t, I.u, hpos, hbatch, hnet, (Nat.cast_le.mpr ht).trans (hsize.trans hc), hwidth.trans hw⟩

/-- An encoding must supply *one* diagram after summing all branches.
The bound on short labels is shared with the next compression stage. -/
def Installable (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ (p : Design δ) (A T₀ c : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      ∀ a b ξ : ℝ, 0 < a → (p.groupRate + c + 1 : ℕ) * a < β → β ≤ b → b ≤ 1 / 2 → 0 < ξ →
      ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧
        ∀ (K : Type) [Field K] [Fintype K] [Algebra L K] [Algebra F K] [IsScalarTower F L K],
          let h := Nat.clog 2 n
          A * (1 + h ^ 4) ^ A ≤ Fintype.card K → Fintype.card K ≤ h ^ (5 * A + 2) →
          ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
            n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) → G.cost ≤ m →
            G.Admits u labels → labels.card ≤ Shaving.dictionary n → (u : ℝ) ≤ (h : ℝ) ^ b →
            ((wd x + wd y : ℕ) : ℝ) ≤ m * (h : ℝ) ^ (-(2 * a)) → v.Installed n m c a G.eval

theorem Installable.reduction {F : Type} [Field F] (install : Installable F) : ArityReduction F := by
  apply Shaving.UniformStage.reduction
  intro δ β hδ hδ' hβ hβ'
  obtain ⟨p, A, T₀, c, L, _, _, _, go⟩ := install δ β hδ hδ' hβ hβ'
  let q := p.groupRate + c + 1
  have hq : 1 ≤ (q : ℝ) := by unfold q; push_cast; linarith
  refine ⟨β / q, A, L, inferInstance, inferInstance, inferInstance, by positivity, ?_⟩
  intro a b ξ ha ha' hb hb' hξ
  have small : (q : ℝ) * a < β := by rwa [lt_div_iff₀ (by positivity), mul_comm] at ha'
  have ha1 : a ≤ 1 := by nlinarith
  have hτ : 0 < a * δ / 6 := by positivity
  obtain ⟨M, hm⟩ := go a b ξ ha small hb hb' hξ
  have hc := p.costs (M := M) (T₀ := T₀) (ξ := ξ) (b := b) hτ ha1 (by linarith)
  have grow := (tendsto_rpow_atTop hτ).comp Shaving.tendsto_height
  filter_upwards [hm, hc, grow.eventually_ge_atTop 3] with n hn hc hg K _ _ _ _ _
  dsimp only
  intro hlo hhi x y k s u m hnet hu hs hl hm he
  obtain ⟨v, hv, h⟩ := hn
  exact v.stage_of_installations ha hδ (small.le.trans hb) hv (hc v hv) hg (h K hlo hhi)
    x y k s u m hnet hu hs hl hm he

end OAI.LinearAlgebra.MatrixExponent.Rounds


