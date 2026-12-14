-- Prove2me | Definitions.hex_c4.hex_e5.Def_DSubmissionMultiscalePlannerPoC
-- name    : DSubmissionMultiscalePlannerPoC
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:47:17.568084+00:00
-- url     : https://prove2.me/theorems/c4e5cd49-6aef-582f-be29-f09618b70bf3
-- title:
--   D module Submission.Multiscale.PlannerPoC
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_b3.hex_c3.Def_DSubmissionMultiscalePlanBoundary2
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Planner proof of concept: the chirp phase as a `Can` derivation

Scratch PoC (not imported anywhere). It builds the chirp phase `Shape.chirpPhase m f R`
of the boundary plan with the compositional RAM judgment `Can`
(`Compiler/Judgment.lean`, `Compiler/Layout.lean`). The parameters are explicit numbers
`q = (m, a, f, lb, R)`, with `a = S.auxDim` and `lb = S.labelBits`.

Stages, each a `Bench.caseM` that binds its result into the environment:
1. `powers`: `2^m, 2^(2m+a), 2^(2(m+a)), 2^lb` (`Can.wTwo`).
2. `table`: the one-column table `digitTab m a`, `w ↦ (w, chirp sign of w)` for
   `w < 2^(2(m+a))`. Each sign is a loop over the `a` aux bits (`arrayM`, `repeatM`).
3. `liftM`: `liftColumns (digitTab m a) f`, which is the chart tape of length
   `V = 2^(2(m+a)f)`. It comes from the generic `lift_moves`, which costs
   `O(N^f + f)` for any bounded column table of length `N`.
4. `finalM`: the header, and `2^lb` descriptors `(l, chart)` that share the chart value.

Results:
* `phase_can : Can false size Inp Phase id phaseNum work`, where
  `work q = V + f + 2^(2(m+a))·(a+1) + 2^lb` and `size q = V + 2^(2(m+a)) + 2^lb + f + R`.
* `phaseNum_eq : phaseNum (m, S.auxDim, f, S.labelBits, R) = S.chirpPhase m f R`.
* `chirpPhase_can`: the same derivation for any family of shapes.
* `phase_program`: one fixed program with constants `C, d`, from `Can.unfold_bound`. -/

namespace Multiscale.PlannerPoC
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns liftSpec)
noncomputable section

/-! ## Numeric data -/

/-- Parameters `(m, a, f, lb, R)`. -/
abbrev Par := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Inp : Ty := p w (p w (p w (p w w)))
abbrev Cell : Ty := p w w

/-- Sign bit of the aux chirp on one column word: `Σ_j bit(m+j)·bit(2m+a+j)` mod 2. -/
def chirpSign (m a w : ℕ) : ℕ :=
  (∑ j ∈ range a, (w / 2^m / 2^j % 2) * (w / 2^(m+a+m) / 2^j % 2)) % 2

/-- The one-column table: identity address, chirp sign. -/
def digitTab (m a : ℕ) : Tape (ℕ × ℕ) :=
  Tape.tab (2^(2*(m+a))) fun w => (w, chirpSign m a w)

/-- The chirp phase from numeric parameters. -/
def phaseNum (q : Par) : Multiscale.BoundaryRAM.Phase.T :=
  ((AdaptiveDFT.FreeRectangleEndpointsRAM.config (q.1 + q.2.1) q.1 0 q.2.2.1 1, q.2.2.2.2),
    Tape.tab (2^q.2.2.2.1) fun l => (l, liftColumns (digitTab q.1 q.2.1) q.2.2.1))

/-! ## Bridge to the plan definition -/

section Bridge
open OAI.PowerSaving.Binary Multiscale.Transport

theorem bit_val {k : ℕ} (x : Fin (bits k).n) (j : Fin k) :
    ((bits k).atFin x j).val = x.val / 2^j.val % 2 := by
  rw [← bits_div, Layout.loc_atFin]

theorem mul_bits_lt (u v : ℕ) : u % 2 * (v % 2) < 2 := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one v with h' | h' <;> simp [h, h']

theorem digits_chirp (S : Multiscale.Shape) (m : ℕ) :
    ColumnChart.digits (Equiv.refl _) (S.auxChirpCol m ∘ colSplit) = digitTab m S.auxDim := by
  refine Tape.ext_look rfl (0, 0) fun i hi => ?_
  change i < 2^(2*(m+S.auxDim)) at hi
  rw [ColumnChart.digits, digitTab, Tape.look_tab, Tape.look_tab, if_pos hi, if_pos hi]
  simp only [Equiv.refl_apply, Layout.loc_atFin, Nat.mod_eq_of_lt hi, Function.comp_apply]
  congr 1
  change (∑ j : Fin S.auxDim, (splitFun _).1 (.inr j) * (splitFun _).2 (.inr j)).val = _
  rw [ColumnChart.val_sum, chirpSign]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => (i / 2^m / 2^j % 2) * (i / 2^(m+S.auxDim+m) / 2^j % 2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [splitFun, Function.comp_apply]
  rw [ZMod.val_mul, bit_val, bit_val]
  simp only [pos, Bool.false_eq_true, add_zero, ↓reduceIte]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
    Nat.mod_eq_of_lt (mul_bits_lt _ _)]
  congr 4
  omega

theorem chirpChart_tape (S : Multiscale.Shape) (m f : ℕ) :
    (S.chirpChart m f).tape = liftColumns (digitTab m S.auxDim) f := by
  rw [← digits_chirp]
  exact (ColumnChart.liftColumns_digits (f := f) _ _).symm

theorem phaseNum_eq (S : Multiscale.Shape) (m f R : ℕ) :
    phaseNum (m, S.auxDim, f, S.labelBits, R) = S.chirpPhase m f R := by
  unfold phaseNum Multiscale.Shape.chirpPhase
  rw [chirpChart_tape]

end Bridge

/-! ## Sizes -/

/-- Bits of one column. -/
def nb (q : Par) : ℕ := 2*(q.1+q.2.1)
/-- Chart length `V`. -/
def vol (q : Par) : ℕ := (2^nb q)^q.2.2.1
/-- Word bound (the `Can` ambient size). -/
def size (q : Par) : ℕ := vol q + 2^nb q + 2^q.2.2.2.1 + q.2.2.1 + q.2.2.2.2
/-- Work bound: `V + f + 2^(2(m+a))·(a+1) + 2^lb`. -/
def work (q : Par) : ℕ := vol q + q.2.2.1 + 2^nb q * (q.2.1+1) + 2^q.2.2.2.1

section Bounds
variable (q : Par)

theorem nb_lt : nb q < 2^nb q := Nat.lt_two_pow_self
theorem pos2 : 0 < 2^nb q ∧ 0 < 2^q.2.2.2.1 ∧ 0 < vol q :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, pow_pos (Nat.two_pow_pos _) _⟩
theorem pow_nb_le_size : 2^nb q ≤ size q := by have := pos2 q; unfold size; omega
theorem vol_le_size : vol q ≤ size q := by have := pos2 q; unfold size; omega
theorem m_le_size : q.1 ≤ size q := by
  have := nb_lt q; have := pow_nb_le_size q; unfold nb at *; omega
theorem a_le_size : q.2.1 ≤ size q := by
  have := nb_lt q; have := pow_nb_le_size q; unfold nb at *; omega
theorem f_le_size : q.2.2.1 ≤ size q := by have := pos2 q; unfold size; omega
theorem lb_le_size : q.2.2.2.1 ≤ size q := by
  have : q.2.2.2.1 < 2^q.2.2.2.1 := Nat.lt_two_pow_self
  have := pos2 q; unfold size; omega
theorem pl_le_size : 2^q.2.2.2.1 ≤ size q := by have := pos2 q; unfold size; omega
theorem R_le_size : q.2.2.2.2 ≤ size q := by have := pos2 q; unfold size; omega
theorem pow_nb_le_work : 2^nb q ≤ work q := by
  have : 2^nb q ≤ 2^nb q * (q.2.1+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have := pos2 q; unfold work; omega
theorem p1_le : 2^q.1 ≤ 2^nb q := Nat.pow_le_pow_right (by norm_num) (by unfold nb; omega)
theorem p2_le : 2^(q.1+q.2.1+q.1) ≤ 2^nb q := Nat.pow_le_pow_right (by norm_num) (by unfold nb; omega)

end Bounds

theorem sm {ι : Type} {B F : ι → ℕ} (h : ∀ i, F i ≤ B i) : Small B F := (Small.self B).mono h

/-- Geometric sum of the prefix lengths. -/
theorem geo (N f : ℕ) (hN : 1 ≤ N) : ∑ j ∈ range f, N * N^j ≤ 2*N^f + f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : N^f*1 ≤ N^f*N := Nat.mul_le_mul_left _ hN
    rcases Nat.lt_or_ge N 2 with h | h
    · have : N = 1 := by omega
      subst this; simp
    · have h2 : N^f*2 ≤ N^f*N := Nat.mul_le_mul_left _ h
      have h3 : N * N^f = N^f*N := Nat.mul_comm _ _
      omega

theorem chirpSign_lt (m a w : ℕ) : chirpSign m a w < 2 := Nat.mod_lt _ (by norm_num)

theorem digit_look (m a x : ℕ) :
    (digitTab m a).look x (0,0) = if x < 2^(2*(m+a)) then (x, chirpSign m a x) else (0,0) :=
  Tape.look_tab _ _ _ _

theorem digit_bounded (m a : ℕ) : AdaptiveDFT.AdaptiveSignedRoutingRAM.bounded (digitTab m a) := by
  intro i hi
  change i < 2^(2*(m+a)) at hi
  simp only [digit_look, if_pos hi]
  exact ⟨hi, chirpSign_lt _ _ _⟩

/-! ## The derivation -/

abbrev b0 : Bench false Par := ⟨size, Inp, fun q => q⟩

/-- The powers `2^m, 2^(2m+a), 2^(2(m+a)), 2^lb`. -/
def pw (q : Par) : (p (p w w) (p w w)).T := ((2^q.1, 2^(q.1+q.2.1+q.1)), (2^nb q, 2^q.2.2.2.1))

abbrev b1 : Bench false Par := b0.extend (p (p w w) (p w w)) pw
/-- The digit table. -/
def D (q : Par) : Tape (ℕ × ℕ) := digitTab q.1 q.2.1
abbrev b2 : Bench false Par := b1.extend (a Cell) D
/-- The prefix lifts. -/
def G (q : Par) (j : ℕ) : (a Cell).T := liftColumns (D q) j
abbrev b3 : Bench false Par := b2.extend (a Cell) (fun q => G q q.2.2.1)

section
open Bench

theorem nm : b0.Nick fun q => q.1 := ⟨Moves.fst (envNow b0), sm m_le_size⟩
theorem na : b0.Nick fun q => q.2.1 := ⟨Moves.fst (Moves.snd (envNow b0)), sm a_le_size⟩
theorem nf : b0.Nick fun q => q.2.2.1 := ⟨Moves.fst (Moves.snd (Moves.snd (envNow b0))), sm f_le_size⟩
theorem nl : b0.Nick fun q => q.2.2.2.1 :=
  ⟨Moves.fst (Moves.snd (Moves.snd (Moves.snd (envNow b0)))), sm lb_le_size⟩
theorem nR : b0.Nick fun q => q.2.2.2.2 :=
  ⟨Moves.snd (Moves.snd (Moves.snd (Moves.snd (envNow b0)))), sm R_le_size⟩

theorem powers : b0.Moves work (p (p w w) (p w w)) pw := by
  have hm := nm; have ha := na; have hl := nl
  have h2 := Nick.wc (b := b0) 2
  have hn : b0.Nick nb := (h2.mul (hm.add ha)).congr fun q => rfl
  have hm2 : b0.Nick fun q => q.1+q.2.1+q.1 := (hm.add ha).add hm
  refine Moves.pair (Moves.pair ?_ ?_) (Moves.pair ?_ ?_)
  · exact Can.wTwo (hm.close.ease _) hm.small (sm fun q => (p1_le q).trans (pow_nb_le_size q))
      (Dom.of_le fun q => by have := nb_lt q; have := pow_nb_le_work q; unfold nb at *; omega)
  · exact Can.wTwo (hm2.close.ease _) hm2.small (sm fun q => (p2_le q).trans (pow_nb_le_size q))
      (Dom.of_le fun q => by have := nb_lt q; have := pow_nb_le_work q; unfold nb at *; omega)
  · exact Can.wTwo (hn.close.ease _) hn.small (sm pow_nb_le_size)
      (Dom.of_le fun q => by have := nb_lt q; have := pow_nb_le_work q; omega)
  · exact Can.wTwo (hl.close.ease _) hl.small (sm pl_le_size)
      (Dom.of_le fun q => by
        have : q.2.2.2.1 < 2^q.2.2.2.1 := Nat.lt_two_pow_self
        unfold work; omega)

/-! ### Stage 1: the digit table -/

/-- State of the sign loop after `j` aux bits: both shifted words and the partial sum. -/
def F (d : During (fun q : Par => 2^nb q)) (j : ℕ) : (p w (p w w)).T :=
  (d.j / 2^d.i.1 / 2^j, d.j / 2^(d.i.1+d.i.2.1+d.i.1) / 2^j,
    ∑ j' ∈ range j, (d.j / 2^d.i.1 / 2^j' % 2) * (d.j / 2^(d.i.1+d.i.2.1+d.i.1) / 2^j' % 2))

theorem F_acc_le (d : During (fun q : Par => 2^nb q)) (j : ℕ) : (F d j).2.2 ≤ j := by
  unfold F
  calc _ ≤ ∑ _j' ∈ range j, 1 := Finset.sum_le_sum fun _ _ => Nat.le_of_lt_succ (mul_bits_lt _ _)
    _ = j := by simp

theorem div2 (x P j : ℕ) : x / P / 2^j / 2 = x / P / 2^(j+1) := by
  rw [Nat.div_div_eq_div_mul (x / P), pow_succ]

theorem signM : (b1.scan fun q => 2^nb q).Moves (fun d => d.i.2.1) w
    (fun d => chirpSign d.i.1 d.i.2.1 d.j) := by
  let c1 := b1.scan fun q => 2^nb q
  have i1 := (Instant.scan b1 fun q => 2^nb q).next (Instant.extend b0 pw)
  have hP : b1.Moves (fun _ => 0) (p (p w w) (p w w)) pw := cherry b0 pw
  have nPN : b1.Nick fun q => 2^nb q := ⟨Moves.fst (Moves.snd hP), sm pow_nb_le_size⟩
  have h1 : b1.Nick fun q => 2^q.1 :=
    ⟨Moves.fst (Moves.fst hP), sm fun q => (p1_le q).trans (pow_nb_le_size q)⟩
  have h2 : b1.Nick fun q => 2^(q.1+q.2.1+q.1) :=
    ⟨Moves.snd (Moves.fst hP), sm fun q => (p2_le q).trans (pow_nb_le_size q)⟩
  have nP1 : c1.Nick fun d => 2^d.i.1 :=
    (Nick.transfer h1 (Instant.scan b1 fun q => 2^nb q)).congr fun _ => rfl
  have nP2 : c1.Nick fun d => 2^(d.i.1+d.i.2.1+d.i.1) :=
    (Nick.transfer h2 (Instant.scan b1 fun q => 2^nb q)).congr fun _ => rfl
  have na1 : c1.Nick fun d => d.i.2.1 := (Nick.transfer na i1).congr fun _ => rfl
  have nw : c1.Nick During.j := chop nPN
  have hb : c1.Moves (fun _ => 0) (p w (p w w)) fun d => F d 0 :=
    (((nw.div nP1).close.pair ((nw.div nP2).close.pair (Moves.wc 0)))).congr fun d => by
      simp [F]
  let c2 := c1.climbs (fun d => d.i.2.1) (p w (p w w)) F
  have tok : c2.Moves (fun _ => 0) (p w (p w w)) fun e => F e.i e.j := tokenNow c1 _ F
  have hj : ∀ e : During (fun d : During (fun q : Par => 2^nb q) => d.i.2.1),
      e.i.j < 2^nb e.i.i := fun e => e.i.hj
  have q1 : c2.Nick fun e => (F e.i e.j).1 := ⟨Moves.fst tok, sm fun e =>
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans ((hj e).le.trans (pow_nb_le_size _))⟩
  have q2 : c2.Nick fun e => (F e.i e.j).2.1 := ⟨Moves.fst (Moves.snd tok), sm fun e =>
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans ((hj e).le.trans (pow_nb_le_size _))⟩
  have acc : c2.Nick fun e => (F e.i e.j).2.2 := ⟨Moves.snd (Moves.snd tok), sm fun e =>
    (F_acc_le _ _).trans (e.hj.le.trans (a_le_size _))⟩
  have two := Nick.wc (b := c2) 2
  have hh : c2.Moves (fun _ => 0) (p w (p w w)) fun e => F e.i (e.j+1) :=
    ((q1.div two).close.pair ((q2.div two).close.pair
      (acc.add ((q1.residue two).mul (q2.residue two))).close)).congr fun e => by
        simp only [F, div2, sum_range_succ]
  have hloop := repeatM (u := fun _ _ => 0) na1 F hb hh
  have hs := Can.wmod (Moves.snd (Moves.snd hloop)) (Moves.wc 2)
    ((Small.const _ 2).mono fun d => (Nat.mod_lt _ (by norm_num : 0 < 2)).le)
  exact (Moves.weaken hs (Dom.of_le fun d => by simp)).congr fun d => rfl

theorem table : b1.Moves work (a Cell) D := by
  have hP : b1.Moves (fun _ => 0) (p (p w w) (p w w)) pw := cherry b0 pw
  have nPN : b1.Nick fun q => 2^nb q := ⟨Moves.fst (Moves.snd hP), sm pow_nb_le_size⟩
  have hs : (b1.scan fun q => 2^nb q).Moves (fun d => d.i.2.1) Cell
      (fun d => (d.j, chirpSign d.i.1 d.i.2.1 d.j)) :=
    Moves.pair ((chop nPN).close.ease _) signM
  have ht := arrayM (t := Cell) (u := fun q _ => q.2.1) nPN (fun q x => (x, chirpSign q.1 q.2.1 x)) hs
  exact Moves.weaken ht (Dom.of_le fun q => by
    simp only [sum_const, card_range, smul_eq_mul]
    have : 2^nb q + 2^nb q * q.2.1 = 2^nb q * (q.2.1+1) := by ring
    have := pos2 q; unfold work; omega)

/-! ### Stage 2: the column lift -/

/-- **Generic column lift.** In any bench where a bounded one-column table `Dv`
(of length `N ≥ 1`) is available for free, `liftColumns Dv f` costs `O(N^f + f)`.
Every chart tape of the plan is such a lift (`ColumnChart.liftColumns_digits`). -/
theorem lift_moves {ι : Type} (b : Bench false ι) (Dv : ι → Tape (ℕ × ℕ)) (fv : ι → ℕ)
    (hD : b.Moves (fun _ => 0) (a Cell) Dv) (hN : b.Nick fun i => (Dv i).len) (hf : b.Nick fv)
    (hpos : ∀ i, 0 < (Dv i).len) (hbd : ∀ i, AdaptiveDFT.AdaptiveSignedRoutingRAM.bounded (Dv i))
    (hV : Small b.size fun i => (Dv i).len ^ fv i) :
    b.Moves (fun i => (Dv i).len ^ fv i + fv i) (a Cell) fun i => liftColumns (Dv i) (fv i) := by
  let Gv (i : ι) (j : ℕ) : (a Cell).T := liftColumns (Dv i) j
  have hGlen (i : ι) (j : ℕ) : (Gv i j).len = (Dv i).len ^ j :=
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns_len _ _
  have hGbd (i : ι) (j : ℕ) : AdaptiveDFT.AdaptiveSignedRoutingRAM.bounded (Gv i j) :=
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns_bounded _ (hpos i) (hbd i) j
  have hb : b.Moves (fun _ => 0) (a Cell) fun i => Gv i 0 :=
    (Moves.weaken (arrayNow (Nick.wc 1) (fun _ _ => (0,0)) ((Moves.wc 0).pair (Moves.wc 0)))
      (Dom.const _ 1)).congr fun _ => rfl
  let c3 := b.climbs fv (a Cell) Gv
  have i3 : c3.Instant b fun e => e.i := Instant.climbs b _ Gv
  have prev : c3.Moves (fun _ => 0) (a Cell) fun e => Gv e.i e.j := tokenNow b _ Gv
  have Dt : c3.Moves (fun _ => 0) (a Cell) fun e => Dv e.i := Moves.transfer hD i3
  have hpow : ∀ e : During fv, ∀ k ≤ e.j + 1, (Dv e.i).len ^ k ≤ (Dv e.i).len ^ fv e.i :=
    fun e k hk => Nat.pow_le_pow_right (hpos e.i) (hk.trans e.hj)
  have hV3 : Small c3.size fun e => (Dv e.i).len ^ fv e.i := hV.reindex During.i
  have plen : c3.Nick fun e => (Gv e.i e.j).len :=
    ⟨Moves.len prev (hV3.mono fun e => (hGlen _ _).trans_le (hpow e _ (Nat.le_succ _))),
      hV3.mono fun e => (hGlen _ _).trans_le (hpow e _ (Nat.le_succ _))⟩
  have dlen : c3.Nick fun e => (Dv e.i).len := (Nick.transfer hN i3).congr fun _ => rfl
  have hL : ∀ e : During fv, (Dv e.i).len * (Gv e.i e.j).len ≤ (Dv e.i).len ^ fv e.i :=
    fun e => by rw [hGlen, ← pow_succ']; exact hpow e _ le_rfl
  have nL := dlen.mul plen
  let c4 := c3.scan fun e => (Dv e.i).len * (Gv e.i e.j).len
  have i4 : c4.Instant c3 fun d => d.i := Instant.scan c3 _
  have Dt4 := Moves.transfer Dt i4
  have prev4 := Moves.transfer prev i4
  have plen4 := Nick.transfer plen i4
  have nj := chop nL
  have hV4 : Small c4.size fun d => (Dv d.i.i).len ^ fv d.i.i := hV3.reindex During.i
  have hpos4 : ∀ d : During (fun e : During fv => (Dv e.i).len * (Gv e.i e.j).len),
      0 < (Gv d.i.i d.i.j).len := fun d => by rw [hGlen]; exact pow_pos (hpos _) _
  have hx : ∀ d : During (fun e : During fv => (Dv e.i).len * (Gv e.i e.j).len),
      d.j / (Gv d.i.i d.i.j).len < (Dv d.i.i).len := fun d =>
    (Nat.div_lt_iff_lt_mul (hpos4 d)).2 d.hj
  have dd := Can.look Dt4 (nj.div plen4).close
  have qq := Can.look prev4 (nj.residue plen4).close
  have hq := fun d : During (fun e : During fv => (Dv e.i).len * (Gv e.i e.j).len) =>
    hGbd d.i.i d.i.j _ (Nat.mod_lt d.j (hpos4 d))
  have hd := fun d : During (fun e : During fv => (Dv e.i).len * (Gv e.i e.j).len) =>
    hbd d.i.i _ (hx d)
  have hmul : ∀ d : During (fun e : During fv => (Dv e.i).len * (Gv e.i e.j).len),
      ((Dv d.i.i).look (d.j / (Gv d.i.i d.i.j).len) (0,0)).1 * (Gv d.i.i d.i.j).len ≤
        (Dv d.i.i).len ^ fv d.i.i :=
    fun d => (Nat.mul_le_mul_right _ (hd d).1.le).trans (hL d.i)
  have hq1 : ∀ d : During (fun e : During fv => (Dv e.i).len * (Gv e.i e.j).len),
      ((Gv d.i.i d.i.j).look (d.j % (Gv d.i.i d.i.j).len) (0,0)).1 ≤ (Dv d.i.i).len ^ fv d.i.i :=
    fun d => (hq d).1.le.trans ((Nat.le_mul_of_pos_left _ (hpos _)).trans (hL d.i))
  have addr := Can.wadd (Can.wmul (Moves.fst dd) plen4.close (hV4.mono hmul)) (Moves.fst qq)
    ((hV4.add hV4).mono fun d => Nat.add_le_add (hmul d) (hq1 d))
  have sgn := Can.wmod (Can.wadd (Moves.snd dd) (Moves.snd qq)
      ((Small.const _ 2).mono fun d =>
        (Nat.add_le_add (Nat.le_of_lt_succ (hd d).2) (Nat.le_of_lt_succ (hq d).2) : _ ≤ 2)))
    (Moves.wc 2) ((Small.const _ 2).mono fun d => (Nat.mod_lt _ (by norm_num : 0 < 2)).le)
  have hs : c4.Moves (fun _ => 0) Cell fun d => liftSpec (Dv d.i.i) (Gv d.i.i d.i.j) d.j :=
    (Moves.pair addr sgn).congr fun d => rfl
  have hh : c3.Moves (fun e => (Dv e.i).len * (Gv e.i e.j).len) (a Cell) fun e => Gv e.i (e.j+1) :=
    (arrayNow nL (fun e i => liftSpec (Dv e.i) (Gv e.i e.j) i) hs).congr fun e => rfl
  have hloop := repeatM (u := fun i j => (Dv i).len * (Gv i j).len) hf Gv hb hh
  exact Moves.weaken hloop ⟨3, fun i => by
    have hg := geo (Dv i).len (fv i) (hpos i)
    have he : ∑ j ∈ range (fv i), (Dv i).len * (Gv i j).len =
        ∑ j ∈ range (fv i), (Dv i).len * (Dv i).len ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [hGlen]
    beta_reduce
    rw [he]
    omega⟩

theorem liftM : b2.Moves work (a Cell) fun q => G q q.2.2.1 := by
  have i20 := (Instant.extend (t := a Cell) b1 D).next (Instant.extend b0 pw)
  have nf2 : b2.Nick fun q => q.2.2.1 := (Nick.transfer nf i20).congr fun _ => rfl
  have hD : b2.Moves (fun _ => 0) (a Cell) D := cherry (t := a Cell) b1 D
  have hP : b1.Moves (fun _ => 0) (p (p w w) (p w w)) pw := cherry b0 pw
  have nPN : b1.Nick fun q => 2^nb q := ⟨Moves.fst (Moves.snd hP), sm pow_nb_le_size⟩
  have dlen : b2.Nick fun q => (D q).len :=
    (Nick.transfer nPN (Instant.extend (t := a Cell) b1 D)).congr fun _ => rfl
  have h := lift_moves b2 D (fun q => q.2.2.1) hD dlen nf2 (fun q => Nat.two_pow_pos _)
    (fun q => digit_bounded _ _) (sm fun q => vol_le_size q)
  exact Moves.weaken h (Dom.of_le fun q => by
    change vol q + q.2.2.1 ≤ vol q + q.2.2.1 + 2^nb q * (q.2.1+1) + 2^q.2.2.2.1
    have := pos2 q; omega)

/-! ### Stage 3: the phase -/

theorem finalM : b3.Moves work Multiscale.BoundaryRAM.Phase phaseNum := by
  have i30 :=
    ((Instant.extend (t := a Cell) b2 fun q => G q q.2.2.1).next (Instant.extend (t := a Cell) b1 D)).next (Instant.extend b0 pw)
  have hm : b3.Nick fun q => q.1 := (Nick.transfer nm i30).congr fun _ => rfl
  have ha : b3.Nick fun q => q.2.1 := (Nick.transfer na i30).congr fun _ => rfl
  have hf : b3.Nick fun q => q.2.2.1 := (Nick.transfer nf i30).congr fun _ => rfl
  have hR : b3.Nick fun q => q.2.2.2.2 := (Nick.transfer nR i30).congr fun _ => rfl
  have hP : b1.Moves (fun _ => 0) (p (p w w) (p w w)) pw := cherry b0 pw
  have hPL : b1.Nick fun q => 2^q.2.2.2.1 := ⟨Moves.snd (Moves.snd hP), sm pl_le_size⟩
  have nPL : b3.Nick fun q => 2^q.2.2.2.1 :=
    (Nick.transfer hPL ((Instant.extend (t := a Cell) b2 fun q => G q q.2.2.1).next (Instant.extend (t := a Cell) b1 D))).congr
      fun _ => rfl
  have hC : b3.Moves (fun _ => 0) (a Cell) fun q => G q q.2.2.1 := cherry (t := a Cell) b2 _
  have hT := arrayNow (t := p w (a Cell)) nPL (fun q l => (l, G q q.2.2.1))
    (Moves.pair (chop nPL).close (Moves.transfer hC (Instant.scan b3 _)))
  have hcfg : b3.Moves (fun _ => 0) AdaptiveDFT.FreeRectangleEndpointsRAM.Config
      fun q => AdaptiveDFT.FreeRectangleEndpointsRAM.config (q.1 + q.2.1) q.1 0 q.2.2.1 1 :=
    Moves.pair (Moves.pair ((hm.add ha).close.pair hm.close) ((Moves.wc 0).pair hf.close)) Moves.one
  exact (Moves.pair (Moves.pair (hcfg.ease _) (hR.close.ease _))
    (Moves.weaken hT (Dom.of_le fun q => by unfold work; omega))).congr fun q => rfl

/-- **The chirp phase is `Can`-derivable** from the numeric parameters, with work
`O(V + f + 2^(2(m+a))·(a+1) + 2^lb)` and words bounded by a power of `size`. -/
theorem phase_can : Can false size Inp Multiscale.BoundaryRAM.Phase (fun q => q) phaseNum work :=
  Bench.caseM powers (Bench.caseM table (Bench.caseM liftM finalM))

end

/-- The plan's chirp phase for any family of shapes. -/
theorem chirpPhase_can {κ : Type} (S : κ → Multiscale.Shape) (m f R : κ → ℕ) :
    Can false (fun i => size (m i, (S i).auxDim, f i, (S i).labelBits, R i)) Inp
      Multiscale.BoundaryRAM.Phase (fun i => (m i, (S i).auxDim, f i, (S i).labelBits, R i))
      (fun i => (S i).chirpPhase (m i) (f i) (R i))
      (fun i => work (m i, (S i).auxDim, f i, (S i).labelBits, R i)) :=
  (phase_can.reindex fun i => (m i, (S i).auxDim, f i, (S i).labelBits, R i)).cy fun i =>
    phaseNum_eq (S i) (m i) (f i) (R i)

/-- One fixed program, with explicit constants, from the `Can` witness. -/
theorem phase_program : ∃ (prog : Prog false Inp Multiscale.BoundaryRAM.Phase) (C d : ℕ), ∀ q : Par,
    (run prog q).OK (phaseNum q) (C * (work q + 1)) ((size q + 2)^d) :=
  phase_can.unfold_bound

end
end Multiscale.PlannerPoC


