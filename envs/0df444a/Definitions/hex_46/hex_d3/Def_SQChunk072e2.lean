-- Prove2me | Definitions.hex_46.hex_d3.Def_SQChunk072e2
-- name    : SQChunk072e2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:40:25.295324+00:00
-- url     : https://prove2.me/theorems/46d3f32b-4bc0-54be-9574-536eb42f7959
-- title:
--   SQChunk072e2
-- statement:
--   SQChunk072e2 is a chunk in the square-exponent development, the 072 successor (part 2) importing only the published Def_SQChunk072e1 module. It develops the next stage of the square-exponent assembly, continuing the terminal outer and sweep estimates toward the final exponent bound.

import Definitions.hex_a3.hex_ab.Def_SQChunk072e1

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Rate -/

/-! # Restarting a controlled round with bounded degree and load -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Finset Rounds
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {a b : Wire}
  {N r s u : ℕ} (X : Data A N r s u a b)

structure Feasible (Y : A.Data a b u) (N r s : ℕ) : Prop where
  allocation : Nonempty (Y.G.Restore N r s)
  core : ∀ v, (Y.G.C v).card ≤ 3
  loopless : ∀ i, Y.G.src i ≠ Y.G.dst i

abbrev Feasible.data {Y : A.Data a b u} (ok : Feasible Y N r s) : Data A N r s u a b :=
  ⟨Y.T, Y.a, Y.b, Y.L, Y.G, Y.Z, Y.raw, Y.q, Classical.choice ok.allocation, ok.core, ok.loopless⟩

abbrev Data.board := Restore.board X.q X.e

namespace Data

theorem charge_le (hB : ∀ t, (X.old.arity (.inr t) : ℝ) ≤ X.L.charge t)
    (hc : ∀ i, (u : ℝ) ≤ X.G.parallelBits i) (hf : ∀ i, (u : ℝ) ≤ X.L.charge i) (z : X.Space) :
    X.board.charge z ≤ X.e.charge z :=
  amount_le _ _ ((X.e.board X.border X.q.tether hB).cover z) (X.e.floor _ le_rfl hc hf z)

theorem ready {p : Rounds.Plan} (X : Data A p.full p.slots p.slots u a b)
    (hp : p.Fits) {T : ℕ} {L : ℝ} (hL : 0 ≤ L) (ht : T ≤ u * p.M)
    (hB : ∀ t, (X.old.arity (.inr t) : ℝ) ≤ X.L.charge t)
    (hc : ∀ i, (u : ℝ) ≤ X.G.parallelBits i) (hf : ∀ i, (u : ℝ) ≤ X.L.charge i)
    (bound : X.G.Bounded 3 p.full T)
    (hw : (X.G.X : ℝ) ≤ (p.ρ * p.A * (1 + (p.d : ℝ)) ^ 2 + p.loss * ((p.A + 1) / Real.sqrt p.D)) * L)
    (hZ : X.L.Z ≤ p.A / Real.sqrt p.D * L)
    (hsq : (∑ i, X.L.charge i ^ 2) ≤ (p.A : ℝ) * L * T)
    (hmax : ∀ i, X.L.charge i ≤ (p.A : ℝ) * p.D * T) :
    X.board.Ready 5 p.D (2 ^ p.p * T) (L / (2 : ℝ) ^ p.v) p.floor := by
  obtain ⟨mass, sq, mx⟩ := Rounds.Plan.restored hp X.e hL bound hw hZ hsq hmax
  have he := X.charge_le hB hc hf
  refine ⟨fun v => (Tether.adj_degree _ _ X.core v).trans (by decide : 4 ≤ 5), ?_, ?_, ?_⟩
  · exact (sum_le_sum fun z _ => he z).trans mass
  · refine le_trans ?_ sq
    exact sum_le_sum fun z _ => pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (X.board.cover z)) (he z) 2
  · intro z
    refine ⟨(he z).trans (mx z), ?_⟩
    change amount u _ = 0 ∨ _ ≤ amount u _
    unfold amount
    split
    · exact .inl rfl
    · exact .inr ((p.floor_le T u ht).trans (le_max_right _ _))

end Data

variable {I : Type 1} (xs : I → Data A N r s u a b) (t : ℕ)
    (cap : ∀ i v, (xs i).board.diagram.arity v ≤ 2 ^ t)
local notation "P" => result A N r s u

abbrev rawLayer : Layer F a b where
  template := P
  volume := 2 ^ (P).scheme.m + wd a + wd b
  height := D.scheme.h + t
  State := I
  board i := (xs i).board
  data i := (xs i).frame
  presents i := (xs i).pres
  fits i := (xs i).pres.fits (cap i)

private abbrev swept (Z : Layer F a b) : Layer F a b :=
  { Z with
    template := Z.template.sweep
    board := fun i => (Z.board i).sweep
    presents := fun i => (Z.presents i).sweep }

abbrev layer := swept (rawLayer xs t cap)

theorem ready {g T : ℕ} {L θ : ℝ} (hr : ∀ i, (xs i).board.Ready 5 g T L θ) :
    (layer xs t cap).Ready g T L θ ∧ (layer xs t cap).Loopless := by
  refine ⟨⟨rfl, ?_, hr⟩, ?_⟩
  · intro i v hv z
    exact (xs i).board.diagram.sweep_neutral v hv z
  · intro i e
    exact (xs i).e.route_loopless (xs i).border (xs i).q.tether (xs i).loopless e

private theorem sweep_stage (Z : Layer F a b) {w : ℕ} {K : Set (Table F)} (hw : 3 ≤ w)
    (hfit : 2 * Z.template.scheme.ℓ ≤ w) (ok : Z.encoding.sweepTable ∈ K) :
    Transforms F w K Z.snapshot (swept Z).snapshot Z.encoding.sweepCost :=
  Z.encoding.sweep_stage hw hfit ok

theorem withdraw {w : ℕ} {K : Set (Table F)} (hw : 3 ≤ w) (hfit : 2 * (script A.scheme).width ≤ w)
    (ok : (rawLayer xs t cap).encoding.sweepTable ∈ K) :
    Transforms F w K (rawLayer xs t cap).snapshot (layer xs t cap).snapshot
      (rawLayer xs t cap).encoding.sweepCost :=
  sweep_stage (rawLayer xs t cap) hw hfit ok

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Commands for the exterior spans of a restored board -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "S" => A.scheme
local notation "z" => bits r s (Tether.width N r s)

abbrev lineBits := A.k + (1 + A.e)
abbrev Line := B A.k × B A.e

def code {a b l : ℕ} (h : a + b ≤ l) : B a × B b ↪ B l :=
  (Match.rowIndex a b).symm.toEmbedding.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) h))

def fromLine : Line A ↪ B (lineBits A) := code (by unfold lineBits; omega)

def toLine (x : B A.ℓ) (i : Line A) : B z × B (lineBits A) :=
  (destination A N r s x i.1, code (a := 0) (b := 1 + A.e) (by unfold lineBits; omega)
    (0, Chain.Frame.pair A.e ((A.decode x).direction i.1 i.2, i.2)))

def lineSize (x : B A.ℓ) (i : Line A) :=
  if (A.decode x).peer i.1 i.2 = none then (A.decode x).width i.1 i.2 else 0

def line (t : (S).Span) : Line A := (t.1.2.2, t.2)

def text (raw : A.format.obj) (t : (S).Span) : B A.ℓ := raw.2 t.1.1 t.1.2.1

omit [Field F] in
theorem size_eq (raw : A.format.obj) (t : (S).Span) :
    lineSize A (text A raw t) (line A t) = (S).borderLen (A.rows raw) t := by
  unfold Scheme.borderLen Scheme.peer
  simp only [Option.map_eq_none_iff]
  rfl

abbrev oldRow := (S).row (l := lineBits A) (show A.k + A.e ≤ A.k + (1 + A.e) by omega)

def newRow (u : ℕ) (raw : A.format.obj) :=
  (result A N r s u).scheme.row (l := lineBits A) (show 0 + (1 + A.e) ≤ A.k + (1 + A.e) by omega) ∘
    shift A N r s u raw

theorem unpack (u : ℕ) (raw : A.format.obj) (t : (S).Span) :
    let tag := toLine A N r s (text A raw t) (line A t)
    Match.rowIndex D.scheme.m z (shift A N r s u raw t).1.1 = (t.1.1, tag.1) ∧
      Match.rowIndex D.scheme.h (lineBits A) (oldRow A t) = (t.1.2.1, fromLine A (line A t)) ∧
      Match.rowIndex D.scheme.h (lineBits A) (newRow A N r s u raw t) = (t.1.2.1, tag.2) :=
  ⟨(Match.rowIndex _ _).apply_symm_apply _, (Match.rowIndex _ _).apply_symm_apply _,
    (Match.rowIndex _ _).apply_symm_apply _⟩

def header (w : ℕ) (x : B A.ℓ) (k : B D.scheme.h) (t : Bool) (i : Line A) :
    (SpanPlan.header w z (D.scheme.h + lineBits A)).obj :=
  (if t then 0 else (toLine A N r s x i).1, Fin.ofNat _ (lineSize A x i),
    (Match.rowIndex _ _).symm (k, fromLine A i))

def program (w : ℕ) : SpanProgram (S) z w (lineBits A) := fun x k =>
  (fun q => if h : ∃ i, 0 < lineSize A x i ∧ fromLine A i = q then header A N r s w x k false h.choose
    else (0, 0, 0),
   fun p q => if h : ∃ i, 0 < lineSize A x i ∧ toLine A N r s x i = (p, q) then header A N r s w x k true h.choose
    else (0, 0, 0))

namespace Data
variable {A N r s} {a b : Wire} {u : ℕ} (X : Data A N r s u a b)
local notation "U" => Template.scheme (result A N r s u)
local notation "R" => A.rows X.raw

theorem shift_inj {t t' : (S).Span} (ht : 0 < (S).borderLen R t) (ht' : 0 < (S).borderLen R t')
    (eq : shift A N r s u X.raw t = shift A N r s u X.raw t') : t = t' := by
  have zero (t : (S).Span) (ht : 0 < (S).borderLen R t) :
      ∃ j, (X.p.boundary j).val.1 = t ∧ (X.p.boundary j).val.2.val = 0 := by
    unfold Scheme.borderLen at ht
    split at ht
    · rename_i ha
      obtain ⟨j, hj⟩ := X.p.boundary.surjective ⟨⟨t, ⟨0, ht⟩⟩, ha⟩
      exact ⟨j, by rw [hj], by rw [hj]⟩
    · contradiction
  obtain ⟨i, rfl, hi⟩ := zero t ht
  obtain ⟨j, rfl, hj⟩ := zero t' ht'
  have ha := X.boundary_shift i
  have hb := X.boundary_shift j
  have es := ha.1.trans (eq.trans hb.1.symm)
  have en := ha.2.1.trans (hi.trans (hj.symm.trans hb.2.1.symm))
  have hw := (Fin.heq_ext_iff (congrArg ((U).width X.frame.1) es)).mpr en
  rw [X.pres.pres.boundary.injective (Subtype.ext (Sigma.ext es hw))]

theorem target_inj (v : B D.scheme.m) (k : B D.scheme.h) {i j : Line A}
    (hi : 0 < lineSize A (X.raw.2 v k) i) (hj : 0 < lineSize A (X.raw.2 v k) j)
    (he : toLine A N r s (X.raw.2 v k) i = toLine A N r s (X.raw.2 v k) j) : i = j := by
  let t (x : Line A) : (S).Span := ((v, k, x.1), x.2)
  have pos (x : Line A) (h : 0 < lineSize A (X.raw.2 v k) x) : 0 < (S).borderLen R (t x) :=
    h.trans_eq (size_eq A X.raw (t x))
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have eq : shift A N r s u X.raw (t i) = shift A N r s u X.raw (t j) := by
    have hp := (code (show 0 + (1 + A.e) ≤ lineBits A by unfold lineBits; omega)).injective hb
    have hk := congrArg Prod.snd hp
    exact Prod.ext (Prod.ext (congrArg (combine v) ha) rfl) hk
  exact congrArg (line A) (X.shift_inj (pos i hi) (pos j hj) eq)

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Reading the source and destination headers at every active span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b) (w : ℕ)
local notation "z" => bits r s (Tether.width N r s)
local notation "S" => A.scheme
local notation "R" => A.rows X.raw
local notation "n" => lineBits A
local notation "g" => program A N r s w
local notation "f" => shift A N r s u X.raw

theorem outbound (t : (S).Span) (ht : 0 < (S).borderLen R t) :
    (g).send R t.1.1 (oldRow A t) = header A N r s w (text A X.raw t) t.1.2.1 false (line A t) := by
  have h := (unpack A N r s u X.raw t).2.1
  let q := Match.rowIndex D.scheme.h n (oldRow A t)
  change (g (X.raw.2 t.1.1 q.1) q.1).1 q.2 = _
  unfold q
  rw [h]
  let l := text A X.raw t
  let i := line A t
  have he : ∃ j, 0 < lineSize A l j ∧ fromLine A j = fromLine A i :=
    ⟨i, by rwa [size_eq], rfl⟩
  have eq : he.choose = i := (fromLine A).injective he.choose_spec.2
  exact (dif_pos he).trans (congrArg (header A N r s w l t.1.2.1 false) eq)

theorem inbound (t : (S).Span) (ht : 0 < (S).borderLen R t) :
    (g).take R (f t).1.1 (newRow A N r s u X.raw t) =
      header A N r s w (text A X.raw t) t.1.2.1 true (line A t) := by
  obtain ⟨hp, _, hq⟩ := unpack A N r s u X.raw t
  let p := Match.rowIndex D.scheme.m z (f t).1.1
  let q := Match.rowIndex D.scheme.h n (newRow A N r s u X.raw t)
  change (g (X.raw.2 p.1 q.1) q.1).2 p.2 q.2 = _
  unfold p q
  rw [hp, hq]
  let l := text A X.raw t
  let i := line A t
  have pos : 0 < lineSize A l i := ht.trans_eq (size_eq A X.raw t).symm
  have he : ∃ j, 0 < lineSize A l j ∧ toLine A N r s l j = toLine A N r s l i := ⟨i, pos, rfl⟩
  have eq : he.choose = i := X.target_inj t.1.1 t.1.2.1 he.choose_spec.1 pos he.choose_spec.2
  exact (dif_pos he).trans (congrArg (header A N r s w l t.1.2.1 true) eq)

theorem out_used (v : B D.scheme.m) (i : B (D.scheme.h + n)) (h : 0 < ((g).send R v i).2.1.val) :
    ∃ t, 0 < (S).borderLen R t ∧ t.1.1 = v ∧ oldRow A t = i := by
  let q := Match.rowIndex D.scheme.h n i
  let l := X.raw.2 v q.1
  have hp : ∃ j, 0 < lineSize A l j ∧ fromLine A j = q.2 := by
    by_contra he
    have hz : (g).send R v i = (0, 0, 0) := dif_neg he
    rw [hz] at h
    exact Nat.lt_irrefl 0 h
  obtain ⟨j, hj, he⟩ := hp
  let t : (S).Span := ((v, q.1, j.1), j.2)
  refine ⟨t, hj.trans_eq (size_eq A X.raw t), rfl, (Match.rowIndex _ _).injective ?_⟩
  exact ((unpack A N r s u X.raw t).2.1).trans (Prod.ext rfl he)

theorem in_used (v : B (D.scheme.m + z)) (i : B (D.scheme.h + n)) (h : 0 < ((g).take R v i).2.1.val) :
    ∃ t, 0 < (S).borderLen R t ∧ (f t).1.1 = v ∧ newRow A N r s u X.raw t = i := by
  let p := Match.rowIndex D.scheme.m z v
  let q := Match.rowIndex D.scheme.h n i
  let l := X.raw.2 p.1 q.1
  have hp : ∃ j, 0 < lineSize A l j ∧ toLine A N r s l j = (p.2, q.2) := by
    by_contra he
    have hz : (g).take R v i = (0, 0, 0) := dif_neg he
    rw [hz] at h
    exact Nat.lt_irrefl 0 h
  obtain ⟨j, hj, he⟩ := hp
  let t : (S).Span := ((p.1, q.1, j.1), j.2)
  obtain ⟨ha, _, hb⟩ := unpack A N r s u X.raw t
  obtain ⟨ha', hb'⟩ := Prod.mk.inj he
  exact ⟨t, hj.trans_eq (size_eq A X.raw t),
    (Match.rowIndex _ _).injective (ha.trans (Prod.ext rfl ha')),
    (Match.rowIndex _ _).injective (hb.trans (Prod.ext rfl hb'))⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # The emitted contact rows realize the named exterior bijection -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b)
local notation "z" => bits r s (Tether.width N r s)
local notation "S" => A.scheme
local notation "U" => Template.scheme (result A N r s u)
local notation "R" => A.rows X.raw

theorem certifies {V k w : ℕ} (fit : (S).Fits R V k) (hw : k < w) :
    SpanPlan.Spec X.p X.pres.pres (Match.rowIndex D.scheme.m z) (shift A N r s u X.raw)
      (fun _ => 0) (oldRow A) (newRow A N r s u X.raw)
      ((program A N r s w).send R) ((program A N r s w).take R) := by
  have width (t : (S).Span) (b : Bool) :
      (header A N r s w (text A X.raw t) t.1.2.1 b (line A t)).2.1.val = (S).borderLen R t := by
    change lineSize A (text A X.raw t) (line A t) % 2 ^ w = _
    rw [size_eq, Nat.mod_eq_of_lt]
    exact ((S).border_le _ _).trans_lt ((fit.2 _).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, X.out_used _, X.in_used _⟩
  · intro t _
    exact congrArg Prod.fst (unpack A N r s u X.raw t).1
  · intro i
    obtain ⟨ht, hi, _⟩ := X.boundary_shift i
    exact ⟨ht, hi.trans (zero_add _).symm⟩
  · intro t t' _ _ _ he
    exact ((S).row_less _ _ _).mpr he
  · intro t t' _ _ _ he
    left
    exact ((U).row_less (show 0 + (1 + A.e) ≤ A.k + (1 + A.e) by omega) _ _).mp he
  · intro t ht
    rw [X.outbound _ _ ht]
    exact ⟨(congrArg Prod.snd (unpack A N r s u X.raw t).1).symm, width _ false, rfl⟩
  · intro t ht
    rw [X.inbound _ _ ht]
    exact ⟨rfl, width _ true, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Joint computation of restored records and exterior commands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s w : ℕ)
local notation "p" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h

abbrev Commands := Payload.Script m (m + p) p w (h + lineBits A)

def commands (raw : A.format.obj) : (Commands A N r s w).obj :=
  (program A N r s w).commands (A.rows raw)

def commandSize := SpanProgram.size A.scheme p w (lineBits A)

def commandCost (u v c : ℕ) :=
  20 * A.format.width + (cost A N r s u v c +
    (4 * (A.format.width + 2 * A.scheme.format.width) + SpanProgram.cost A.scheme p w (lineBits A)))

private theorem rows_net :
    Circuit F A.format A.scheme.format A.rows (A.format.width + 2 * A.scheme.format.width) := by
  let tap : A.scheme.format.pins → A.format.pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr j) => .inr (i, j)
  exact Circuit.project tap (by rintro _ ⟨i, j|j⟩ <;> rfl)

variable {A N r s w} {u : ℕ} {a b : Wire}

theorem joint :
    ∃ gate : Table F, ∀ {t v c : ℕ} {L : Set (Table F)}, 3 ≤ t → gate ∈ L →
      (program A N r s w).gate ∈ L → gateWidth A N r s ≤ t → commandSize A N r s w ≤ t →
      Access F t L (m + D.scheme.d) v c → 2 ^ h * (Letters A).width ≤ v →
      Computes F t L A.format ((result A N r s u).format.pair (Commands A N r s w))
        (fun X : Data A N r s u a b => X.raw) (fun X => (X.frame, commands A N r s w X.raw))
        (fun _ => 1) (commandCost A N r s w u v c) := by
  obtain ⟨gate, hg⟩ := control (A := A) (N := N) (r := r) (s := s) (a := a) (b := b) (u := u)
  refine ⟨gate, ?_⟩
  intro t v c L ht ha hb hf hk hw hr
  have step := hg ht ha hf hw hr
  have part := (Map.circuit (L := L) ht (rows_net A)).comp
    ((program A N r s w).action ht hk hb)
  have cmd := Computes.of_map (x := fun X : Data A N r s u a b => X.raw)
    (y := fun X => commands A N r s w X.raw) part (fun _ => rfl)
  have k := Computes.pair ht step cmd
  simp only [one_mul] at k
  exact k

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # The separate costs of long host addresses and short block records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d
local notation "L" => (script A.scheme)
local notation "a" => A.ℓ

def maskWidth (j : ℕ) := 2 ^ radius j * (2 ^ radius j + 2 ^ j * 2)

theorem mask_eq (j : ℕ) : (Preview j).width = maskWidth j := by
  simp only [Preview, Equalities, Group.Flags, Format.width_pair, Format.width_vec]
  rw [Format.width_bit, maskWidth]; ring

theorem hint_eq (i j : ℕ) : (Hint i j).width = 2 + i + j := by
  simp only [Hint, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]; omega

omit [Field F] in
theorem letters_eq : (Letters A).width = 2 ^ radius d * a := by
  rw [Letters, Window.Walks, Format.width_vec, Format.width_addr]

omit [Field F] in
theorem query_eq : (Query A N r s).width = h + l + 1 + maskWidth d + 2 ^ radius d * a := by
  rw [Query, Question, Format.width_pair, Format.width_pair, Format.width_pair, Format.width_pair,
    Format.width_addr, Format.width_addr, Format.width_bit, mask_eq, letters_eq]
  omega

omit [Field F] in
theorem reply_eq : (Reply A N r s).width = (L).width + 1 + 8 * (2 + d + l) := by
  rw [Reply, Output, Format.width_pair, Format.width_pair Format.bit (.vec 3 _),
    Format.width_addr, Format.width_bit, Format.width_vec, hint_eq]
  omega

omit [Field F] in
private theorem source_eq :
    (Source A).width = 2 ^ m * (1 + 2 ^ d * (2 * m + 2) + 2 ^ h * a) := by
  simp only [Source, Raw, Neighborhood.Rows, Group.Flags, Scheme.format, Format.width_pair,
    Format.width_vec, Format.width_addr]
  rw [Format.width_bit]; ring

omit [Field F] in
private theorem gathered_eq :
    (Gathered A).width = 2 ^ m * (1 + maskWidth d + 2 ^ d * m + 2 ^ h * (Letters A).width) := by
  unfold Gathered
  rw [Format.width_pair, Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec, mask_eq,
    Fmt.width_rows]
  ring

omit [Field F] in
private theorem prepare_eq :
    (ReadyQueries A N r s).width = 2 ^ m * (2 ^ d * m) + 2 ^ (m + l) * 2 ^ h * (Query A N r s).width := by
  rw [ReadyQueries, Queries, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_vec,
    Format.width_addr, Format.width_vec, Format.width_vec, mul_assoc]

omit [Field F] in
private theorem answer_eq :
    (RawReply A N r s).width = 2 ^ m * (2 ^ d * m) + 2 ^ (m + l) * 2 ^ h * (Reply A N r s).width := by
  rw [RawReply, Replies, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_vec,
    Format.width_addr, Format.width_vec, Format.width_vec, mul_assoc]

def hostWork (M₀ D₀ z : ℕ) :=
  28 * (2 ^ D₀ * (M₀ + 2) + 2) + 8 * (1 + 2 ^ D₀ * (2 * M₀ + 2)) + 4 + 4 * (100 + (M₀ + 2 ^ radius D₀)) ^ 60 +
    4 * (1 + maskWidth D₀ + 39 * (2 ^ D₀ * M₀)) + 4 * Install.localCost (2 ^ D₀ + (2 + D₀ + z)) * 2 ^ z * (8 * (M₀ + z + 2) + 2)

def blockWork :=
  28 * (D.scheme.ℓ + D.count + a) + 16 * a + 4 * (Letters A).width +
    2 ^ l * (1 + 137 * (Query A N r s).width + 5 * (Reply A N r s).width +
      8 * Install.localCost (2 ^ d + (2 + d + l)) * (L).width)

theorem command_price (u w v c : ℕ) :
    commandCost A N r s w u v c = 2 ^ m * hostWork m d l + 2 ^ (m + h) * blockWork A N r s +
      3 * Window.readCost m d v c + SpanProgram.cost A.scheme l w (lineBits A) := by
  have hu := (result A N r s u).width
  change _ = 2 ^ (m + l) * (8 * (m + l + 2) + 2 + 2 ^ h * ((L).width + (L).width)) at hu
  have hm : (Neighborhood.Rows m d).width = 2 ^ m * (2 ^ d * m) := by
    rw [Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]
  have hs : A.scheme.format.width = 2 ^ m * (2 ^ d * m + 2 ^ h * a) := by
    rw [Scheme.format, Fmt.width_rows, Format.width_addr]
  unfold commandCost cost queryCost hostWork blockWork
  rw [source_eq, gathered_eq, prepare_eq, answer_eq, A.width, D.width, hu, hm, hs, readsBound, hint_eq,
    Format.width_vec, Format.width_bit]
  generalize (100 + (m + 2 ^ radius d)) ^ 60 = M
  simp only [pow_add]
  ring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# The three parts of the restoration cost

Charge the long addresses per host, the label arithmetic per
occurrence, and the actual boundary transfer per exterior bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Rounds.Contraction

def hostRate (m d l W v : ℕ) :=
  hostWork m d l + 3 * (4000 * (1 + W) * 2 ^ d * (1 + v) +
    4 * 2 ^ d * (100 + (m + d + 3 * m + 1)) ^ 200 + 1100 * 2 ^ d * (m + d + 1) + 1000 * 2 ^ d * m) +
    4 * 2 ^ d * m + 136 * 2 ^ l * (m + l + l) + 4 * 2 ^ l * (8 * (m + l + 2) + 2)

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d
local notation "n" => lineBits A

def stageCost (u w : ℕ) (a b : Wire) (k t : ℕ) (W : Prices F) :=
  let v := 2 ^ h * (Letters A).width
  commandCost A N r s w u v (W.fee (m + D.scheme.d) v) +
    W.shipment (result A N r s u).format.width m (Attachment.volume a b m) k (m + l) (Attachment.volume a b (m + l)) (h + t) l w (h + lineBits A)

def blockRate (w W : ℕ) :=
  blockWork A N r s +
    3 * ((4000 * (1 + W) + 2100) * 2 ^ d + 1000) * (Letters A).width +
    (1 + 4 * A.ℓ + 137 * (A.ℓ + h) + 13 * (1 + 2 ^ l) * 2 ^ n * (l + w + (h + n))) +
    4 * (1 + 2 ^ l) * (2 ^ (n + l) * (100 + (2 * (h + n) + l + w)) ^ 140 + 35 * (w + 2 ^ l * w + 2 ^ n * (l + 3 * w))) +
    8 * 2 ^ l * (script A.scheme).width

theorem price (u w : ℕ) (W : Prices F) :
    let v := 2 ^ h * (Letters A).width
    commandCost A N r s w u v (W.fee (m + d) v) + 4 * (result A N r s u).format.width ≤
      2 ^ m * hostRate m d l W.W (W.w ^ W.power) + 2 ^ (m + h) * blockRate A N r s w W.W := by
  dsimp only
  have he := (result A N r s u).width
  change _ = 2 ^ (m + l) * (8 * (m + l + 2) + 2 + 2 ^ h * ((script A.scheme).width + (script A.scheme).width)) at he
  rw [command_price, SpanProgram.price, SpanPlan.emit_price, he]
  unfold hostRate blockRate Window.readCost gatherCost Prices.fee
  simp only [pow_add]
  generalize (100 + (m + d + 3 * m + 1)) ^ 200 = C
  generalize (100 + (2 * (h + n) + l + w)) ^ 140 = R
  have pad : 140 * (2 ^ m + 2 ^ m * 2 ^ l) * (w + 2 ^ l * w) ≤ 2 ^ h * (140 * (2 ^ m + 2 ^ m * 2 ^ l) * (w + 2 ^ l * w)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  ring_nf at pad ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Uniform parameters for the cost of restoring an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Rounds.Contraction

structure Measure where
  F : Type
  [field : Field F]
  D : Template F
  A : Attachment D
  N : ℕ
  r : ℕ
  s : ℕ
  c : Prices F
  w : ℕ
  fst : ℕ
  snd : ℕ

attribute [instance] Measure.field

namespace Measure
open BatchDescent.Phase

variable (i : Measure)
abbrev m := i.D.scheme.m
abbrev d := i.D.scheme.d
abbrev h := i.D.scheme.h
abbrev n := lineBits i.A
abbrev l := bits i.r i.s (Tether.width i.N i.r i.s)

/-- Only the side lengths and the field-independent price multiplier
occur in the coefficient of the number of exterior bits. -/
def outer := 1000 + i.c.W + i.fst + (i.h + i.snd) + i.l + i.w + (i.h + i.n)
def short := i.outer + (i.A.ℓ + i.D.scheme.ℓ + i.D.count) +
  2 ^ i.d + 2 ^ i.n + 2 ^ i.l + Install.localCost (2 ^ i.d + (2 + i.d + i.l))
def long := i.short + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power

theorem two : 2 ≤ i.outer := by unfold outer; omega
theorem small : i.outer ≤ i.short := by
  unfold short
  have h₁ := Nat.zero_le (2 ^ i.d)
  have h₂ := Nat.zero_le (2 ^ i.l)
  have h₃ := Nat.zero_le (2 ^ i.n)
  omega
theorem large : i.short ≤ i.long := by
  unfold long
  have := Nat.zero_le (i.c.w ^ i.c.power)
  omega
theorem short_two : 2 ≤ i.short := i.two.trans i.small
theorem long_two : 2 ≤ i.long := i.short_two.trans i.large

abbrev Fast (f : Measure → ℕ) := Poly short f
abbrev Slow (f : Measure → ℕ) := Poly long f

variable {f : Measure → ℕ}

theorem Fast.slow (h : Fast f) : Slow f := h.grow large
theorem constant (c : ℕ) : Fast (fun _ => c) := OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const short_two c
theorem small_num (h : ∀ i, f i ≤ i.outer) : Fast f := Poly.of_le short_two (fun i => (h i).trans i.small)
theorem priceW : Fast (fun i => i.c.W) := small_num fun i => by unfold outer; omega
theorem codeBits : Fast w := small_num fun i => by unfold outer; omega
theorem height : Fast h := small_num fun i => by unfold outer; omega
theorem names : Fast n := small_num fun i => by unfold outer; omega
theorem seats : Fast (fun i => i.A.k) := names.mono fun i => by unfold n lineBits; omega
theorem spans : Fast (fun i => i.A.e) := names.mono fun i => by unfold n lineBits; omega
theorem hardware : Fast l := small_num fun i => by unfold outer; omega

private theorem terms : 0 ≤ 2 ^ i.d ∧ 0 ≤ 2 ^ i.n ∧ 0 ≤ 2 ^ i.l := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem branches : Fast (fun i => 2 ^ i.d) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem degree : Fast d := branches.of_exp
theorem lines : Fast (fun i => 2 ^ i.n) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem copies : Fast (fun i => 2 ^ i.l) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem control : Fast (fun i => Install.localCost (2 ^ i.d + (2 + i.d + i.l))) :=
  Poly.of_le short_two fun _ => Nat.le_add_left ..
theorem labels : Fast (fun i => i.A.ℓ + i.D.scheme.ℓ + i.D.count) :=
  Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem label : Fast (fun i => i.A.ℓ) := labels.mono fun i => by omega
theorem hosts : Slow m := Poly.of_le long_two fun i => by unfold long; have := Nat.zero_le (i.c.w ^ i.c.power); omega
theorem padding : Slow (fun i => i.c.w ^ i.c.power) := Poly.of_le long_two fun _ => Nat.le_add_left ..

end Measure
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Uniform polynomial overhead of short records and long addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open BatchDescent.Phase
open Coloring

private theorem circle : Fast (fun i => 2 ^ radius i.d) := by
  have h := (Poly.exp_add (g := fun _ => 1) branches (constant 2)).pow 2
  simpa only [radius, pow_mul] using h

private theorem mask : Fast (fun i => maskWidth i.d) := circle.mul (circle.add (branches.mul (constant 2)))

theorem script_size : Fast (fun i => (script i.A.scheme).width) := by
  have w : Fast (fun i => 2 ^ (1 + i.A.e)) := lines.mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have h := (constant 1).add ((label.add seats).add (w.mul
    ((constant 1).add ((constant 1).add ((constant 3).add ((constant 1).add spans))))))
  exact h.mono (fun i => (script_width _).le)

private theorem question : Fast (fun i => (Query i.A i.N i.r i.s).width) :=
  ((((height.add hardware).add (constant 1)).add mask).add (circle.mul label)).mono (fun _ => (query_eq ..).le)

private theorem reply : Fast (fun i => (Reply i.A i.N i.r i.s).width) :=
  ((script_size.add (constant 1)).add ((constant 8).mul (((constant 2).add degree).add hardware))).mono
    (fun _ => (reply_eq ..).le)

private theorem letters : Fast (fun i => (Letters i.A).width) :=
  (circle.mul label).mono fun _ => (letters_eq ..).le

private theorem coordinates : Fast (fun i => i.l + i.w + (i.h + i.n)) := (hardware.add codeBits).add (height.add names)

theorem gates : Fast (fun i => gateWidth i.A i.N i.r i.s + commandSize i.A i.N i.r i.s i.w +
    2 * (script i.A.scheme).width) := by
  have q := (label.add height).add ((((constant 1).add copies).mul lines).mul coordinates)
  have mount : Fast (fun i => commandSize i.A i.N i.r i.s i.w) :=
    q.mono fun _ => (SpanProgram.size_eq ..).le
  exact ((question.add reply).add mount).add ((constant 2).mul script_size)

private theorem work : Fast (fun i => blockWork i.A i.N i.r i.s) := by
  have lp : Fast (fun i => i.D.scheme.ℓ + i.D.count + i.A.ℓ) := labels.mono fun _ => by omega
  have x := (((constant 28).mul lp).add ((constant 16).mul label)).add ((constant 4).mul letters)
  have y := ((constant 1).add ((constant 137).mul question)).add ((constant 5).mul reply)
  exact x.add (copies.mul (y.add (((constant 8).mul control).mul script_size)))

theorem blocks : Fast (fun i => blockRate i.A i.N i.r i.s i.w i.c.W) := by
  have C := constant
  have x := (((C 4000).mul ((C 1).add priceW)).add (C 2100)).mul branches
  have x := ((C 3).mul (x.add (C 1000))).mul letters
  have per := ((C 1).add ((C 4).mul label)).add ((C 137).mul (label.add height))
  have y := per.add ((((C 13).mul ((C 1).add copies)).mul lines).mul coordinates)
  have pow := ((C 100).add ((((C 2).mul (height.add names)).add hardware).add codeBits)).pow 140
  have body := (codeBits.add (copies.mul codeBits)).add (lines.mul (hardware.add ((C 3).mul codeBits)))
  have t := ((C 4).mul ((C 1).add copies)).mul (((lines.exp_add copies).mul pow).add ((C 35).mul body))
  exact (((work.add x).add y).add t).add (((C 8).mul copies).mul script_size)

private theorem skeleton : Slow (fun i => hostWork i.m i.d i.l) := by
  have C n := (constant n).slow
  have D := branches.slow
  have a := (C 28).mul ((D.mul (hosts.add (C 2))).add (C 2))
  have b := (C 8).mul ((C 1).add (D.mul (((C 2).mul hosts).add (C 2))))
  have c := (C 4).mul (((C 100).add (hosts.add circle.slow)).pow 60)
  have d := (C 4).mul (((C 1).add mask.slow).add ((C 39).mul (D.mul hosts)))
  have e := (((C 4).mul control.slow).mul copies.slow).mul
    (((C 8).mul ((hosts.add hardware.slow).add (C 2))).add (C 2))
  exact ((((a.add b).add (C 4)).add c).add d).add e

theorem addresses : Slow (fun i => hostRate i.m i.d i.l i.c.W (i.c.w ^ i.c.power)) := by
  have C n := (constant n).slow
  have D := branches.slow
  have M := hosts.add degree.slow
  have a := (((C 4000).mul ((C 1).add priceW.slow)).mul D).mul ((C 1).add padding)
  have b := ((C 4).mul D).mul (((C 100).add ((M.add ((C 3).mul hosts)).add (C 1))).pow 200)
  have c := ((C 1100).mul D).mul (M.add (C 1))
  have t := (C 3).mul (((a.add b).add c).add (((C 1000).mul D).mul hosts))
  have size := hosts.add hardware.slow
  have s := ((C 136).mul copies.slow).mul (size.add hardware.slow)
  have tail := ((C 4).mul copies.slow).mul (((C 8).mul (size.add (C 2))).add (C 2))
  exact (((skeleton.add t).add (((C 4).mul D).mul hosts)).add s).add tail

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end

/-! # Uniform gate and network bounds for degree restoration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open BatchDescent.Phase Rounds.Contraction

variable (i : Measure)

private def host (j : ℕ) :=
  hostRate i.m i.d i.l i.c.W (i.c.w ^ i.c.power) + (1 + 2 ^ i.l) * 2 ^ i.l * i.long ^ j + (1 + 2 ^ i.l) * i.outer ^ j

private def block (j : ℕ) :=
  blockRate i.A i.N i.r i.s i.w i.c.W + (1 + 2 ^ i.l) * 2 ^ i.l * 2 ^ i.n * i.outer ^ j

private theorem certificate : ∃ j, ∀ (i : Measure) u a b,
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.host j + 2 ^ (i.m + i.h) * i.block j + (wd a + wd b) * (2 * i.outer ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i u a b => ?_⟩
  let n := (result i.A i.N i.r i.s u).format.width
  let B := Attachment.volume a b
  let S := i.outer
  let T := S + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power
  have he := hj i.F i.c n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n)
  let N := (2 ^ i.m + 2 ^ (i.m + i.l)) * 2 ^ i.l
  have h : i.c.shipment n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n) ≤
      4 * n + N * (i.long ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j := by
    refine he.trans ?_
    change 4 * n + N * (T ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j ≤ _
    have : T ≤ i.long := by unfold T S long; gcongr; exact i.small
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.pow_le_pow_left this _) _)) _) _
  have cost := price i.A i.N i.r i.s u i.w i.c
  unfold stageCost
  dsimp only
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← add_assoc, ← add_assoc]
  refine (Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans_eq ?_
  unfold N B S host block Attachment.volume
  simp only [pow_add]
  ring

private theorem bounds (j : ℕ) : Slow (fun i => i.host j) ∧ Fast (fun i => i.block j) := by
  have n := (constant 1).add copies
  have m := n.mul copies
  have f : Fast outer := Poly.of_le short_two small
  have s : Slow long := Poly.of_le long_two fun _ => le_rfl
  have hh : Slow (fun i => i.host j) := by
    have hn : Slow _ := Fast.slow n
    have hm : Slow _ := Fast.slow m
    exact (addresses.add (hm.mul (s.pow j))).add (hn.mul (f.slow.pow j))
  exact ⟨hh, blocks.add ((m.mul lines).mul (f.pow j))⟩

theorem bound : ∃ K : ℕ, ∀ (i : Measure) (u : ℕ) (a b : Wire),
    gateWidth i.A i.N i.r i.s + commandSize i.A i.N i.r i.s i.w + 2 * (script i.A.scheme).width ≤ i.short ^ K ∧
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.long ^ K + 2 ^ (i.m + i.h) * i.short ^ K + (wd a + wd b) * i.outer ^ K := by
  obtain ⟨j, hj⟩ := certificate
  obtain ⟨f, hf⟩ := gates.bound
  obtain ⟨t, ht⟩ := (bounds j).1.bound
  obtain ⟨s, hs⟩ := (bounds j).2.bound
  refine ⟨f + t + s + j + 1, fun i u a b => ?_⟩
  have hl := i.long_two
  have hb := i.short_two
  have he := i.two
  refine ⟨(hf i).trans (Nat.pow_le_pow_right (by omega) (by omega)), (hj i u a b).trans ?_⟩
  gcongr
  · exact (ht i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hs i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · calc
      _ ≤ i.outer ^ (j + 1) := by rw [pow_succ']; gcongr
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end

/-! # Composing the restoration controller and the payload network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Rounds.Contraction

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
  (N r s u w : ℕ) (a b : Wire) (k t : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "vol" => Attachment.volume a b
local notation "O" => result A N r s u

abbrev channels (_ : Attachment D) (N r s : ℕ) (a b : Wire) (k t : ℕ) :=
  let p := bits r s (Tether.width N r s)
  PeerLayout.S D.scheme.m (Attachment.volume a b D.scheme.m) k
    (D.scheme.m + p) (Attachment.volume a b (D.scheme.m + p)) (D.scheme.h + t) (2 ^ p)

theorem Data.moves (X : Data A N r s u a b) (hk : k < w) (ht : h + t < w)
    (hx : A.scheme.Fits (A.rows X.raw) (vol m) k)
    (hy : (O).scheme.Fits X.frame.1 (vol (m + l)) (h + t)) (i : Val a) (j : Val b) (v : (Attachment.payload a b (h + t) (m + l)).obj) :
    (channels A N r s a b k t).Carries (Payload.Script.decode le_rfl (commands A N r s w X.raw))
        (A.scheme.store _ hx (X.p.exterior i j)) v ↔
      (O).scheme.store _ hy (X.pres.pres.exterior i j) = v := by
  have e := (X.certifies hx hk).supplies hx hy hk ht
  simp only [Equiv.symm_apply_apply] at e
  exact e.carries i j v

variable {A N r s u w a b k t}
private theorem Data.fitted (X : Data A N r s u a b) (hi : ∀ z, X.board.diagram.arity z ≤ 2 ^ t) :
    (O).scheme.Fits X.frame.1 (vol (m + l)) (h + t) := X.pres.fits hi

private theorem issue {J : Type 1} (xs : J → Data A N r s u a b)
    (src : J → (Attachment.payload a b k m).obj)
    (dst : J → (Attachment.payload a b (h + t) (m + l)).obj)
    (hok : ∀ z v, (channels A N r s a b k t).Carries
      (Payload.Script.decode le_rfl (commands A N r s w (xs z).raw)) (src z) v ↔ dst z = v)
    (W : Prices F) (hm : 1 ≤ m) (hd : m + D.scheme.d ≤ W.w)
    (hc : 2 ^ l * ((max k (h + t) + 1) * (2 ^ m + 2 ^ (m + l))) < 2 ^ W.w) :
    ∃ gate : Table F, ∀ {U : ℕ} {K : Set (Table F)}, 3 ≤ U →
      gate ∈ K → (program A N r s w).gate ∈ K → gateWidth A N r s ≤ U → commandSize A N r s w ≤ U →
      Computes F U K (A.format.pair (Attachment.payload a b k m))
        ((O).format.pair (Attachment.payload a b (h + t) (m + l))) (fun z => ((xs z).raw, src z))
        (fun z => ((xs z).frame, dst z)) (fun _ => 1) (stageCost A N r s u w a b k t W) := by
  obtain ⟨gate, hg⟩ := joint (A := A) (N := N) (r := r) (s := s) (u := u) (w := w) (a := a) (b := b)
  refine ⟨gate, ?_⟩
  intro U K hu h₁ h₂ hw hw'
  have ha := W.access (L := K) hu (hm.trans (Nat.le_add_right ..)) hd (2 ^ h * (Letters A).width)
  have ctrl := (hg hu h₁ h₂ hw hw' ha le_rfl).restrict xs
  have done := W.ship (X := A.format) (Y := (O).format)
    (y := fun i : J => (xs i).frame) (cmd := fun i : J => commands A N r s w (xs i).raw)
    (f := src) (g := dst) (V := vol m) (V' := vol (m + l)) hu hm (hm.trans (Nat.le_add_right ..)) hc ctrl hok
  exact done

variable (P : A.Data a b u → Prop)
abbrev Input (k : ℕ) := {X : A.Data a b u // P X ∧ X.Fits k}

variable (R : ∀ X : Input P k, Feasible X.val N r s)
  (cap : ∀ (i : Input P k) (v : (R i).data.board.diagram.V), (R i).data.board.diagram.arity v ≤ 2 ^ t)
abbrev unmerged : Rounds.Layer F a b := rawLayer (A := A) (u := u) (fun i : Input P k => Feasible.data (R i)) t cap
local notation "C" => channels A N r s a b k t

theorem stage (W : Prices F) (hm : 1 ≤ m) (hd : m + D.scheme.d ≤ W.w)
    (hc : 2 ^ l * ((max k (h + t) + 1) * (2 ^ m + 2 ^ (m + l))) < 2 ^ W.w)
    (hk : k < w) (ht : h + t < w) :
    ∃ gate : Table F, ∀ {U : ℕ} {K : Set (Table F)}, 3 ≤ U →
      gate ∈ K → (program A N r s w).gate ∈ K → gateWidth A N r s ≤ U → commandSize A N r s w ≤ U →
      Transforms F U K (A.frame a b u k P) (unmerged P R cap).snapshot (stageCost A N r s u w a b k t W) := by
  let J := Input P k × Val a × Val b
  let X (z : J) := (R z.1).data
  have hx (z : J) : A.scheme.Fits (A.rows (X z).raw) (vol m) k := z.1.property.2
  have hy (z : J) : (O).scheme.Fits (X z).frame.1 (vol (m + l)) (h + t) := (X z).fitted (cap z.1)
  let src (z : J) := A.scheme.store _ (hx z) ((X z).p.exterior z.2.1 z.2.2)
  let dst (z : J) := (O).scheme.store _ (hy z) ((X z).pres.pres.exterior z.2.1 z.2.2)
  have hok (z : J) (v : (Attachment.payload a b (h + t) (m + l)).obj) :
      (C).Carries (Payload.Script.decode le_rfl (commands A N r s w (X z).raw)) (src z) v ↔ dst z = v :=
    Data.moves A N r s u w a b k t (X z) hk ht (hx z) (hy z) z.2.1 z.2.2 v
  obtain ⟨gate, hg⟩ := issue X src dst hok W hm hd hc
  refine ⟨gate, fun hu h₁ h₂ hw hw' => ?_⟩
  have run := hg hu h₁ h₂ hw hw'
  exact Transforms.deterministic (X := A.frame a b u k P) (Y := (unmerged P R cap).snapshot) id
    (fun i => (R i).data.route.eval.symm) run

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry -/

/-!
A map on border spans that respects the named bits and their offsets
must be a bijection on positive lengths. Offset zero proves uniqueness.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)

private theorem bit_exists (t : S.Span) (j : ℕ) (hj : j < S.borderLen x t) :
    ∃ i, (p.boundary i).val.1 = t ∧ (p.boundary i).val.2.val = j := by
  unfold borderLen at hj
  split_ifs at hj with he
  · obtain ⟨i, hi⟩ := p.boundary.surjective ⟨⟨t, ⟨j, hj⟩⟩, he⟩
    exact ⟨i, by rw [hi], by rw [hi]⟩
  · omega

private theorem bit_lt (i : slots a ⊕ slots b) :
    (p.boundary i).val.2.val < S.borderLen x (p.boundary i).val.1 := by
  rw [S.len_at]
  exact (p.boundary i).val.2.isLt

structure Pull (f : U.Span → S.Span) : Prop where
  span : ∀ i, f (q.boundary i).val.1 = (p.boundary i).val.1
  bit : ∀ i, (q.boundary i).val.2.val = (p.boundary i).val.2.val

namespace Pull
variable {p q} {f : U.Span → S.Span} (h : p.Pull q f)

include h in
theorem inj {s t : U.Span} (hs : 0 < U.borderLen y s) (ht : 0 < U.borderLen y t) (e : f s = f t) :
    s = t := by
  obtain ⟨i, rfl, hi⟩ := bit_exists q s 0 hs
  obtain ⟨j, rfl, hj⟩ := bit_exists q t 0 ht
  rw [h.span, h.span] at e
  have hb := (h.bit i).symm.trans (hi.trans (hj.symm.trans (h.bit j)))
  have he : p.boundary i = p.boundary j :=
    Subtype.ext (Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).mpr hb))
  rw [p.boundary.injective he]

def shift (_ : p.Pull q f) (t : S.Span) : U.Span :=
  if ht : 0 < S.borderLen x t then (q.boundary ((p.border_pos t).mp ht).choose).val.1 else ((0, 0, 0), 0)

theorem shift_pos (t : S.Span) (ht : 0 < S.borderLen x t) :
    0 < U.borderLen y (h.shift t) := by
  rw [shift, dif_pos ht]
  exact (q.border_pos _).mpr ⟨_, rfl⟩

theorem left_inv (t : S.Span) (ht : 0 < S.borderLen x t) : f (h.shift t) = t := by
  rw [shift, dif_pos ht, h.span]
  exact ((p.border_pos t).mp ht).choose_spec

include h in
theorem pos (s : U.Span) (hs : 0 < U.borderLen y s) : 0 < S.borderLen x (f s) := by
  obtain ⟨i, rfl⟩ := (q.border_pos s).mp hs
  exact (p.border_pos _).mpr ⟨i, (h.span i).symm⟩

theorem right_inv (s : U.Span) (hs : 0 < U.borderLen y s) : h.shift (f s) = s :=
  h.inj (h.shift_pos _ (h.pos s hs)) hs (h.left_inv _ (h.pos s hs))

theorem at_pin (i : slots a ⊕ slots b) :
    h.shift (p.boundary i).val.1 = (q.boundary i).val.1 := by
  rw [← h.span i]
  exact h.right_inv _ ((q.border_pos _).mpr ⟨i, rfl⟩)

theorem length (t : S.Span) (ht : 0 < S.borderLen x t) :
    U.borderLen y (h.shift t) = S.borderLen x t := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro hh
    obtain ⟨i, hi, hj⟩ := bit_exists q _ _ hh
    have hb := p.bit_lt i
    rw [← h.bit i, hj, ← h.span i, hi, h.left_inv t ht] at hb
    exact hb.false
  · intro hh
    obtain ⟨i, hi, hj⟩ := bit_exists p _ _ hh
    have hb := q.bit_lt i
    rw [h.bit i, hj, ← h.at_pin i, hi] at hb
    exact hb.false

end Pull
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! A destination block advertises its exposed spans by their old local addresses. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (Y : Template F)
  (k z height : ℕ)

abbrev carryRows := max (D.scheme.h + (A.k + A.e)) (Y.scheme.h + (k + A.spanBits Y))

namespace Carry

abbrev Ask := Format.pair (.addr (A.transport Y k).ℓ) (.vec k A.pointer)
abbrev Reply := Format.vec k (.vec (A.spanBits Y) (SpanPlan.header (height + 1) z (A.carryRows Y k)))
abbrev Grid (M : Format) := Format.vec Y.scheme.m (.vec Y.scheme.h M)
abbrev Entry := SpanPlan.entries (height + 1) z (A.carryRows Y k)

def left (i : A.scheme.Span) : B (A.carryRows Y k) :=
  (A.scheme.spanOrd i).castLE (Nat.pow_le_pow_right (by decide) (le_max_left ..))

def right (i : (A.transport Y k).scheme.Span) : B (A.carryRows Y k) :=
  ((A.transport Y k).scheme.spanOrd i).castLE (Nat.pow_le_pow_right (by decide) (le_max_right ..))

def source (s : B D.scheme.m) (v : A.pointer.obj) (b : B (A.spanBits Y)) : A.scheme.Span :=
  ((s, v.2), Fin.ofNat _ b.val)

def reply (x : (Ask A Y k).obj) : (Reply A Y k z height).obj := fun j b =>
  let r := (A.transport Y k).decode x.1
  let w := if r.peer j b = none then r.width j b else 0
  (0, Fin.ofNat _ w, left A Y k (source A Y 0 (x.2 j) b))

end Carry
open Carry

def carryWidth := (Ask A Y k).width + (Reply A Y k z height).width

def carryGate := weightTable (A := Ask A Y k) (D := Reply A Y k z height)
  (reply A Y k z height) (fun _ => (1 : F))

theorem carry_arity : wd (A.carryGate Y k z height).1 + wd (A.carryGate Y k z height).2.1 =
    A.carryWidth Y k z height := by
  simp only [carryGate, carryWidth, weightTable, lookup, wd_word]

abbrev carryInput (p : ℕ) := (A.Requests Y k p).pair (A.transport Y k).format

def carryPrep (p : ℕ) :=
  let n := A.carryRows Y k
  1000 * ((A.carryInput Y k p).width + 2 ^ Y.scheme.m * 2 ^ Y.scheme.h * (1 + A.carryWidth Y k z height) +
    (2 ^ Y.scheme.m + 2 ^ D.scheme.m * 2 ^ z) * 2 ^ n * (110 + 4 * (z + n + height)) ^ 200 +
    SpanPlan.emitCost D.scheme.m Y.scheme.m (height + 1) z n)

def carryCost (A : Attachment D) (Y : Template F) (k p z : ℕ)
    (x y : Wire) (height : ℕ) (W : Rounds.Contraction.Prices F) :=
  A.carryPrep Y k z height p +
    W.shipment (A.transport Y k).format.width D.scheme.m (volume x y D.scheme.m) height
      Y.scheme.m (volume x y Y.scheme.m) height z (height + 1) (A.carryRows Y k)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! Exterior span addresses read directly from the relocation tickets. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
local notation "U" => A.transport Y k
local notation "V" => scheme (A.transport Y k)
local notation "n" => A.carryRows Y k

def ask (x : (A.carryInput Y k p).obj) : (Grid Y (Ask A Y k)).obj :=
  fun v b => (x.2.2 v b, (x.1.2.2 v b).2.2)

def list (x : (Grid Y (Reply A Y k z height)).obj) : SpanPlan.Entries Y.scheme.m (height + 1) z n :=
  fun v j => if h : j.val < 2 ^ (Y.scheme.h + (k + A.spanBits Y)) then
    let t := (V).spanItem v ⟨j.val, h⟩
    x v t.1.2.1 t.1.2.2 t.2
  else (0, 0, 0)

def take (z height : ℕ) (x : (A.carryInput Y k p).obj) :=
  list (A := A) (Y := Y) (k := k) (z := z) (height := height)
    (fun v b => reply A Y k z height (ask x v b))

theorem list_at (x : (Grid Y (Reply A Y k z height)).obj) (t : (V).Span) :
    list x t.1.1 (right A Y k t) = x t.1.1 t.1.2.1 t.1.2.2 t.2 := by
  unfold list
  have ht : (right A Y k t).val < 2 ^ (Y.scheme.h + (k + A.spanBits Y)) := ((V).spanOrd t).isLt
  rw [dif_pos ht]
  change (let s := (V).spanItem t.1.1 ((V).spanOrd t); x t.1.1 s.1.2.1 s.1.2.2 s.2) = _
  rw [Scheme.spanItem_spanOrd]

theorem list_cover (x : (Grid Y (Reply A Y k z height)).obj) (v : B Y.scheme.m) (i : B n)
    (hi : 0 < (list x v i).2.1.val) : ∃ t : (V).Span, t.1.1 = v ∧ right A Y k t = i := by
  unfold list at hi
  split at hi
  · rename_i he
    refine ⟨(V).spanItem v ⟨i.val, he⟩, rfl, ?_⟩
    apply Fin.ext
    change ((V).spanOrd _).val = _
    rw [Scheme.spanOrd_spanItem]
  · simp at hi

def pull (R : A.Relocation Y k) (t : (V).Span) : A.scheme.Span :=
  source A Y (R.parent t.1.1) (R.flags t.1.1 t.1.2.1 t.1.2.2) t.2

theorem pull_at (R : A.Relocation Y k) (old : A.format.obj) (t : (V).Span) (s : A.scheme.Span)
    (hk : R.kept old t.1 = some s.1) (hs : t.2 = A.outer Y s.2) : pull R t = s := by
  obtain ⟨v, hv, hp⟩ := Option.map_eq_some_iff.mp (Option.filter_eq_some_iff.mp hk).1
  unfold pull source Relocation.flags
  apply Prod.ext
  · rw [hv]
    exact hp
  · apply Fin.ext
    change t.2.val % 2 ^ A.e = s.2.val
    rw [hs]
    exact Nat.mod_eq_of_lt s.2.isLt

theorem message (Q : A.Query Y k p) (r : (U).format.obj)
    {size : ℕ} (fit : (V).Fits ((U).rows r) size height) (t : (V).Span) :
    let v := take z height (Q.requests, r) t.1.1 (right A Y k t)
    v.1 = 0 ∧ v.2.1.val = (V).borderLen ((U).rows r) t ∧ v.2.2 = left A Y k (pull Q.R t) := by
  have len : (V).borderLen ((U).rows r) t < 2 ^ (height + 1) :=
    (((V).border_le _ t).trans (fit.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  unfold take
  rw [list_at]
  refine ⟨rfl, ?_, rfl⟩
  let label := (U).decode (r.2 t.1.1 t.1.2.1)
  let w := if label.peer t.1.2.2 t.2 = none then label.width t.1.2.2 t.2 else 0
  have eq : (V).borderLen ((U).rows r) t = w := by
    unfold Scheme.borderLen Scheme.peer
    simp only [Option.map_eq_none_iff]
    rfl
  change w % 2 ^ (height + 1) = _
  rw [← eq, Nat.mod_eq_of_lt len]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
end

/-! A destination declaration determines the two lists of span headers. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {m m' w z n : ℕ}

def family (child : B m' ≃ B m × B z) (take : Entries m' w z n) (v : B m) :
    (Scatter.Family w z n).obj := fun c => take (child.symm (v, c))

def returnTo (child : B m' ≃ B m × B z) (take : Entries m' w z n) : Entries m w z n :=
  fun v => Scatter.run (family child take v)

theorem spec_of_pull {f : U.Span → S.Span} (h : p.Pull q f)
    (child : B U.m ≃ B S.m × B z) (left : S.Span → B n) (right : U.Span → B n)
    (take : Entries U.m w z n)
    (hl : ∀ i, (left i).val = (S.spanOrd i).val) (hr : ∀ i, (right i).val = (U.spanOrd i).val)
    (parent : ∀ t, (child t.1.1).1 = (f t).1.1)
    (message : ∀ t, let v := take t.1.1 (right t)
      v.1 = 0 ∧ v.2.1.val = U.borderLen y t ∧ v.2.2 = left (f t))
    (cover : ∀ v i, 0 < (take v i).2.1.val → ∃ t, t.1.1 = v ∧ right t = i) :
    Spec p q child h.shift (fun _ => 0) left (right ∘ h.shift) (returnTo child take) take := by
  have owner (t) (ht : 0 < S.borderLen x t) : (child (h.shift t).1.1).1 = t.1.1 := by
    rw [parent, h.left_inv t ht]
  have incoming (v i) (hi : 0 < (take v i).2.1.val) :
      ∃ t, 0 < S.borderLen x t ∧ (h.shift t).1.1 = v ∧ right (h.shift t) = i := by
    obtain ⟨s, rfl, rfl⟩ := cover v i hi
    rw [(message s).2.1] at hi
    exact ⟨f s, h.pos s hi, by rw [h.right_inv s hi], by rw [h.right_inv s hi]⟩
  have msg (t) (ht : 0 < S.borderLen x t) :
      let v := take (h.shift t).1.1 (right (h.shift t))
      v.1 = 0 ∧ v.2.1.val = S.borderLen x t ∧ v.2.2 = left t := by
    simpa only [h.left_inv t ht, h.length t ht] using message (h.shift t)
  have source (v i) (hi : 0 < (returnTo child take v i).2.1.val) :
      ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i ∧
        returnTo child take v i = ((child (h.shift t).1.1).2, (take (h.shift t).1.1 (right (h.shift t))).2) := by
    obtain ⟨c, j, hj, hk, he⟩ := Scatter.origin (family child take v) i hi
    obtain ⟨t, ht, hv, hj'⟩ := incoming _ _ hj
    have eq : child (h.shift t).1.1 = (v, c) := (congrArg child hv).trans (child.apply_symm_apply _)
    refine ⟨t, ht, (owner t ht).symm.trans (congrArg Prod.fst eq), ?_, ?_⟩
    · rw [← (msg t ht).2.2, hv, hj']
      exact hk
    · rw [eq, hv, hj']
      exact he
  refine ⟨owner, fun i => ⟨(h.at_pin i).symm, by simpa using h.bit i⟩, ?_, ?_, ?_, msg, ?_, incoming⟩
  · intro i j _ _ _ he
    change (left i).val < (left j).val
    rwa [hl, hl]
  · intro i j _ _ _ he
    left
    change (right (h.shift i)).val < (right (h.shift j)).val at he
    rwa [hr, hr] at he
  · intro t ht
    let c := (child (h.shift t).1.1).2
    have he : child.symm (t.1.1, c) = (h.shift t).1.1 := by
      rw [← owner t ht]
      exact child.symm_apply_apply _
    have hm := msg t ht
    have hv : 0 < (returnTo child take t.1.1 (left t)).2.1.val := by
      rw [← hm.2.2, ← he]
      apply Scatter.positive (family child take t.1.1) c (right (h.shift t))
      unfold family
      rw [he, hm.2.1]
      exact ht
    obtain ⟨s, hs, ho, hl', hi⟩ := source _ _ hv
    have eq : s = t := S.ext_span ho (Fin.ext ((hl s).symm.trans ((congrArg Fin.val hl').trans (hl t))))
    subst s
    rw [hi]
    exact ⟨rfl, hm.2⟩
  · intro v i hi
    obtain ⟨t, ht, hv, hj, _⟩ := source v i hi
    exact ⟨t, ht, hv, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Running a single scatter at each parent. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

def returnBudget (m m' w z n : ℕ) :=
  (2 ^ m' + 2 ^ m * 2 ^ z) * 2 ^ n * (110 + 4 * (z + n + w)) ^ 200

variable (F : Type) [Field F] {m m' w z n : ℕ} (child : B m' ≃ B m × B z)
local notation "H" => entries (w + 1) z n
local notation "I" => Format.vec m' H
local notation "P" => Format.vec m (Scatter.Family (w + 1) z n)
local notation "O" => Ports m m' H H
local notation "Bgt" => returnBudget m m' w z n

private theorem cap_header : (header (w + 1) z n).width ≤ (110 + 4 * (z + n + w)) ^ 200 := by
  calc
    _ ≤ 110 + 4 * (z + n + w) := by rw [header, Format.width_pair, Format.width_pair, Format.width_addr z, Format.width_addr (w + 1), Format.width_addr n]; omega
    _ ≤ _ := by exact Nat.le_self_pow (by decide) _

theorem return_width : (I).width ≤ Bgt := by
  simp only [entries, Format.width_vec, returnBudget, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) cap_header

private theorem family_width : (P).width ≤ Bgt := by
  simp only [Scatter.Family, entries, Format.width_vec, returnBudget, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) cap_header

theorem return_net : Circuit F I O (fun x => (returnTo child x, x)) (16 * Bgt) := by
  let budget := 2 ^ (Scatter.depth z n) * (110 + 4 * (z + n + w)) ^ 200
  have one : Circuit F (Scatter.Family (w + 1) z n) H Scatter.run budget := by
    obtain ⟨c, hc, ht⟩ := Scatter.cheap F (w + 1) z n
    apply hc.mono
    calc
      _ ≤ 2 ^ (Scatter.depth z n) * (100 + (4 + 3 * (z + n + (w + 1)))) ^ 200 := (Nat.le_add_left _ _).trans ht
      _ ≤ budget := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have split : Circuit F I P (family child) ((I).width + 2 * (P).width) := by
    exact Circuit.project (fun i => (child.symm (i.1, i.2.1), i.2.2)) (fun _ _ => rfl)
  have move := (split.comp (Circuit.map _ (fun _ : B m => one))).pair (Circuit.id F I)
  have hw : 2 ^ m * budget ≤ 2 * Bgt := by
    simp only [budget, Scatter.depth, returnBudget, pow_add, pow_one]
    rw [show ∀ v : ℕ, 2 ^ m * (2 * (2 ^ z * 2 ^ n) * v) = 2 * ((2 ^ m * 2 ^ z) * 2 ^ n * v) by intro v; ac_rfl]
    gcongr
    exact Nat.le_add_left ..
  have hi : (I).width ≤ Bgt := return_width
  have hp : (P).width ≤ Bgt := family_width
  exact move.mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Correctness of the two fragment orders -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

abbrev skip (q : S.Span) := start S r q.1 q.2

private theorem left_order (t u : S.Span) (h : S.spanOrd t < S.spanOrd u) :
    pos S r false t < pos S r false u := by
  simpa [pos, slot, cat, Scheme.rowIndex_lt, Scheme.spanOrd, Scheme.row] using h

private theorem right_order (t u : S.Span) (ht : 0 < S.borderLen r t) (hu : 0 < S.borderLen r u)
    (he : t.1.1 = u.1.1) (h : pos S r true t < pos S r true u) :
    (scheme S).spanOrd (span S r t) < (scheme S).spanOrd (span S r u) ∨
      (span S r t = span S r u ∧ skip S r t + S.borderLen r t ≤ skip S r u) := by
  obtain ⟨v, i⟩ := t
  obtain ⟨w, j⟩ := u
  simp only [pos, slot, cat, Scheme.rowIndex_lt, ite_true] at h
  have go : v.2.1 < w.2.1 ∨ v.2.1 = w.2.1 ∧
      (v.2.2 < w.2.2 ∨ v.2.2 = w.2.2 ∧ band S r v i < band S r w j) →
      (scheme S).spanOrd (span S r (v, i)) < (scheme S).spanOrd (span S r (w, j)) := by
    intro h
    simpa [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, span] using h
  rcases h with h|⟨a, h|⟨b, h|⟨c, h⟩⟩⟩
  · exact .inl (go (.inl h))
  · exact .inl (go (.inr ⟨a, .inl h⟩))
  · exact .inl (go (.inr ⟨a, .inr ⟨b, h⟩⟩))
  · have he' : v = w := Prod.ext he (Prod.ext a b)
    subst w
    have border (q : S.Span) (hq : 0 < S.borderLen r q) : S.peer r q = none := by
      by_contra hh; simp [Scheme.borderLen, hh] at hq
    refine .inr ⟨Prod.ext rfl c, ?_⟩
    rw [Scheme.borderLen, if_pos (border _ ht)]
    exact ordered S r (border _ ht) (border _ hu) c h

variable [Field F] {x y : Wire} {D : Template F} {data : D.format.obj}
  {P : Rounds.Board F x y D.scheme.h} (p : D.Presents data P)
  (hl : ∀ e, P.diagram.source e ≠ P.diagram.target e) (hk : D.scheme.k = 0)

theorem boundary (i : slots x ⊕ slots y) :
    let a := (p.pres.boundary i).val
    let b := ((present p hl hk).pres.boundary i).val
    b.1 = span D.scheme data.1 a.1 ∧ b.2.val = skip D.scheme data.1 a.1 + a.2.val := by
  cases i with
  | inl i => exact ends p hl hk (.inl (.inl i))
  | inr i => exact ends p hl hk (.inr (.inl i))

include p hl hk in
theorem load (i : B D.scheme.m) :
    (scheme D.scheme).load (rows D.scheme data.1) i = D.scheme.load data.1 i := by
  let e := ((present p hl hk).pres.boundary.symm.trans p.pres.boundary)
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv e
  intro a
  obtain ⟨t, rfl⟩ := (present p hl hk).pres.boundary.surjective a
  have he := congrArg (fun p => p.1.1) (boundary p hl hk t).1
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Iff.of_eq (congrArg (· = i) he)

theorem spec {w K V : ℕ} (fit : D.scheme.Fits data.1 V K) (hw : K < w) :
    SpanPlan.Spec p.pres (present p hl hk).pres (Match.rowIndex D.scheme.m 0)
      (span D.scheme data.1) (skip D.scheme data.1) (pos D.scheme data.1 false) (pos D.scheme data.1 true)
      ((program D.scheme w).send data.1) ((program D.scheme w).take data.1) := by
  let S := D.scheme
  let r := data.1
  have width (q : S.Span) : S.borderLen r q < 2 ^ w := (S.border_le r q).trans_lt
    ((fit.2 _).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  rw [send, take]
  refine ⟨?_, boundary p hl hk, fun t u _ _ _ => left_order _ _ t u, right_order S r, ?_, ?_, ?_, ?_⟩
  · intro t _; rw [no_suffix]; rfl
  · intro t _
    rw [row_entry, no_suffix]
    exact ⟨rfl, Nat.mod_eq_of_lt (width t), rfl⟩
  · intro t _
    change let a := list S r w true t.1.1 (pos S r true t)
      a.1 = 0 ∧ a.2.1.val = S.borderLen r t ∧ a.2.2 = pos S r false t
    rw [row_entry]
    exact ⟨rfl, Nat.mod_eq_of_lt (width t), rfl⟩
  · exact row_cover S r w false
  · exact row_cover S r w true

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Implementing the span merge as an exact layer transformation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (L : Layer F x y)
  (hl : L.Loopless) (hk : L.template.scheme.k = 0)

local notation "D" => L.template
local notation "S" => L.template.scheme
local notation "m" => L.template.scheme.m

/-- The layer changes its presentation and dictionary while preserving
the state, the board and the space allocated for exterior bits. -/
abbrev layer : Layer F x y where
  template := template (D)
  volume := L.volume
  height := L.height
  State := L.State
  board := L.board
  data i := record (D) (L.data i)
  presents i := present (L.presents i) (hl i) hk
  fits i := by
    have he := funext (load (L.presents i) (hl i) hk)
    change (scheme (S)).Fits (rows (S) (L.data i).1) _ _
    unfold Scheme.Fits
    rw [he]
    exact L.fits i

theorem ready {g T : ℕ} {H θ : ℝ} (h : L.Ready g T H θ) :
    (layer L hl hk).Ready g T H θ := h

theorem loopless : (layer L hl hk).Loopless := hl

abbrev script := program (S) (L.height + 1)

theorem supplies (i : L.State) :
    (L.presents i).pres.Supplies ((layer L hl hk).presents i).pres
      (L.fits i) ((layer L hl hk).fits i) ((script L).commands (L.data i).1) := by
  have hd := spec (L.presents i) (hl i) hk (L.fits i) (Nat.lt_succ_self _)
  have h := hd.supplies (L.fits i) ((layer L hl hk).fits i)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  simp only [Equiv.symm_apply_apply] at h
  exact h

variable (W : Contraction.Prices F)

def controlCost := 20 * (D).format.width + (4 * cost (D) +
  (4 * ((D).format.width + 2 * (S).format.width) + SpanProgram.cost (S) 0 (L.height + 1) (dim (S))))

def layerCost := controlCost L + W.shipment (template (D)).format.width
  m L.volume L.height m L.volume L.height 0 (L.height + 1) ((S).h + dim (S))

variable {u : ℕ} {A : Set (Table F)} (hu : 3 ≤ u)
  (size : SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) ≤ u)
  (gate : (script L).gate ∈ A)

include hu size gate in
private theorem controls :
    Computes F u A (D).format
      ((template (D)).format.pair (Payload.Script m m 0 (L.height + 1) ((S).h + dim (S))))
      L.data (fun i => (record (D) (L.data i), (script L).commands (L.data i).1))
      (fun _ => 1) (controlCost L) := by
  have rows : Circuit F (D).format (S).format Prod.fst ((D).format.width + 2 * (S).format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have metaNet := Map.circuit (L := A) hu (record_net (D))
  have cmd := (Map.circuit (L := A) hu rows).comp ((script L).action hu size gate)
  have h := Computes.pair hu (Computes.of_map (x := L.data) (y := record (D) ∘ L.data) metaNet (fun _ => rfl))
    (Computes.of_map (x := L.data) (y := fun i => (script L).commands (L.data i).1) cmd (fun _ => rfl))
  simp only [mul_one] at h
  exact h

include hu size gate in
theorem transforms (hm : 1 ≤ m) (ht : (L.height + 1) * (2 ^ m + 2 ^ m) < 2 ^ W.w) :
    Transforms F u A L.snapshot (layer L hl hk).snapshot (layerCost L W) := by
  let J := L.State × Val x × Val y
  let Q := layer L hl hk
  have hp := (controls L hu size gate).restrict (fun i : J => i.1)
  have hs := W.ship (p := 0) (k := L.height) (k' := L.height)
    (V := L.volume) (V' := L.volume) hu hm hm (by simpa using ht)
    (y := fun i : J => Q.data i.1) (cmd := fun i : J => (script L).commands (L.data i.1).1)
    (f := fun i : J => (L.encoding.frame i.1 i.2.1 i.2.2).2)
    (g := fun i : J => (Q.encoding.frame i.1 i.2.1 i.2.2).2)
    hp (fun i b => (supplies L hl hk i.1).carries i.2.1 i.2.2 b)
  exact Transforms.deterministic id (fun _ => rfl) hs

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! The commands generated by the relocation agree with the named boundaries. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
local notation "U" => A.transport Y k
local notation "n" => A.carryRows Y k

def peer {m m' z : ℕ} (child : B m' ≃ B m × B z) (i : B (m + z)) :=
  (Match.rowIndex m' z).symm (child.symm (Match.rowIndex m z i), 0)

variable (child : B Y.scheme.m ≃ B D.scheme.m × B z)

def commands (height : ℕ) (i : (A.carryInput Y k p).obj) :
    (Payload.Script D.scheme.m Y.scheme.m z (height + 1) n).obj :=
  let t := take z height i
  SpanPlan.emit (peer child) (SpanPlan.returnTo child t, t)

variable {x y : Wire} {v v' : ℕ} (Q : A.Query Y k p) (X : A.Data x y v) (Z : Data (A.transport Y k) x y v')

def Preserved : Prop := ∀ i, let j := (Z.q.pres.boundary i).val; let t := (X.q.pres.boundary i).val
  Q.R.kept Q.old j.1.1 = some t.1.1 ∧ j.1.2 = A.outer Y t.1.2 ∧ j.2.val = t.2.val

theorem supplies (hx : X.Fits height) (hz : Z.Fits height)
    (parent : ∀ i, Q.R.parent i = (child i).1) (ok : Preserved Q X Z) :
    X.q.pres.Supplies Z.q.pres hx hz (commands child height (Q.requests, Z.raw)) := by
  have h : X.q.pres.Pull Z.q.pres (pull Q.R) :=
    ⟨fun i => pull_at Q.R Q.old _ _ (ok i).1 (ok i).2.1, fun i => (ok i).2.2⟩
  have spec := SpanPlan.spec_of_pull h child (left A Y k) (right A Y k)
    (take z height (Q.requests, Z.raw)) (fun _ => rfl) (fun _ => rfl)
    (fun t => (parent t.1.1).symm) (message Q _ hz) (list_cover _)
  exact spec.supplies hx hz (Nat.lt_succ_self _) (Nat.lt_succ_self _)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
end

/-! Wiring the relocation records into a single dictionary and two prefix scans. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
local notation "U" => A.transport Y k
local notation "N" => A.carryRows Y k
local notation "X" => A.carryInput Y k p
local notation "I" => Ask A Y k
local notation "O" => Reply A Y k z height
local notation "T" => Format.vec Y.scheme.m (Entry A Y k z height)
local notation "C" => Payload.Script D.scheme.m Y.scheme.m z (height + 1) N

private theorem ask_net : Circuit F X (Grid Y I) ask ((X).width + 2 * (Grid Y I).width) := by
  let tap : (Grid Y I).pins → (X).pins
    | (v, b, .inl i) => .inr (.inr (v, b, i))
    | (v, b, .inr i) => .inl (.inr (.inr (v, b, .inr (.inr i))))
  exact Circuit.project tap (by rintro _ ⟨v, b, i|i⟩ <;> rfl)

private theorem list_net : Circuit F (Grid Y O) T list ((Grid Y O).width + 34 * (T).width) := by
  let H := SpanPlan.header (height + 1) z N
  apply Window.Tile.project_const
  rintro ⟨v, j, i⟩
  by_cases h : j.val < 2 ^ (Y.scheme.h + (k + A.spanBits Y))
  · let t := (U).scheme.spanItem v ⟨j.val, h⟩
    refine .inl ⟨(v, t.1.2.1, t.1.2.2, t.2, i), ?_⟩
    intro x
    change H.code (list x v j) i = _
    rw [list, dif_pos h]
    rfl
  · refine .inr ⟨H.code (0, 0, 0) i, ?_⟩
    intro x
    change H.code (list x v j) i = _
    rw [list, dif_neg h]

omit [Field F] in
private theorem grid_width (R : Format) : (Grid Y R).width = 2 ^ Y.scheme.m * 2 ^ Y.scheme.h * R.width := by
  rw [Grid, Format.width_vec, Format.width_vec, mul_assoc]

theorem prepare {J : Type*} {u : ℕ} {L : Set (Table F)}
    (child : B Y.scheme.m ≃ B D.scheme.m × B z) (x : J → (X).obj)
    (hu : 3 ≤ u) (hw : A.carryWidth Y k z height ≤ u) (hg : A.carryGate Y k z height ∈ L) :
    Computes F u L X (.pair (U).format C) x (fun i => ((x i).2, commands child height (x i)))
      (fun _ => 1) (A.carryPrep Y k z height p) := by
  let r := SpanPlan.returnBudget D.scheme.m Y.scheme.m height z N
  let e := SpanPlan.emitCost D.scheme.m Y.scheme.m (height + 1) z N
  let a := 2 ^ Y.scheme.m * 2 ^ Y.scheme.h
  have one : Map F u L I O (reply A Y k z height) (1 + (I).width + (O).width) :=
    Kernel.lookup hw hg
  have all := Map.vec _ (fun _ : B Y.scheme.m => Map.vec _ (fun _ : B Y.scheme.h => one))
  have start := Map.circuit (L := L) hu (ask_net (A := A) (Y := Y) (k := k) (p := p))
  have end' := (list_net (A := A) (Y := Y) (k := k) (z := z) (height := height)).comp
    ((SpanPlan.return_net F (w := height) (n := N) child).comp (SpanPlan.emit_net (peer child) F))
  have map' := (start.comp all).comp (Map.circuit hu end')
  have cmd := Computes.of_map (x := x) (y := fun i => commands child height (x i)) map' (fun _ => rfl)
  have back : Circuit F X (U).format Prod.snd ((X).width + 2 * (U).format.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have keep := Computes.of_map (x := x) (L := L) (Map.circuit hu back) (fun _ => rfl)
  have both := keep.pair hu cmd
  simp only [mul_one] at both
  refine both.mono ?_
  have he : (T).width ≤ r := SpanPlan.return_width
  have hy : (U).format.width ≤ (X).width :=
    (Nat.le_add_left _ _).trans_eq (Format.width_pair (A.Requests Y k p) (U).format).symm
  rw [grid_width, grid_width, ← mul_assoc (2 ^ Y.scheme.m)]
  change 20 * (X).width + (4 * ((X).width + 2 * (U).format.width)+
    (4 * ((X).width + 2 * (a * (I).width)) + a * (1 + (I).width + (O).width)+
    4 * (a * (O).width + 34 * (T).width + (16 * r + e)))) ≤
    1000 * ((X).width + a * (1 + ((I).width + (O).width)) + r + e)
  simp only [mul_add, mul_one]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
end

/-! # Transporting exterior bits through a change of attachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
  {x y : Wire} {v v' u : ℕ} {L : Set (Table F)} {W : Rounds.Contraction.Prices F}

theorem carry {I : Type*} (Q : I → A.Query Y k p) (X : I → A.Data x y v)
    (Z : I → Data (A.transport Y k) x y v')
    (hx : ∀ i, (X i).Fits height) (hz : ∀ i, (Z i).Fits height)
    (child : B Y.scheme.m ≃ B D.scheme.m × B z)
    (new : ∀ i, (Z i).raw = (Q i).result)
    (parent : ∀ i t, (Q i).R.parent t = (child t).1)
    (pins : ∀ i, Carry.Preserved (Q i) (X i) (Z i))
    (hu : 3 ≤ u) (hm : 1 ≤ D.scheme.m) (hm' : 1 ≤ Y.scheme.m)
    (ht : 2 ^ z * ((height + 1) * (2 ^ D.scheme.m + 2 ^ Y.scheme.m)) < 2 ^ W.w)
    (hw : A.carryWidth Y k z height ≤ u) (gate : A.carryGate Y k z height ∈ L) :
    Computes F u L ((A.carryInput Y k p).pair (payload x y height D.scheme.m))
      ((A.transport Y k).port x y height)
      (fun i : I × Val x × Val y => (((Q i.1).requests, (Q i.1).result), (X i.1).data (hx i.1) i.2.1 i.2.2))
      (fun i => ((Z i.1).raw, (Z i.1).data (hz i.1) i.2.1 i.2.2))
      (fun _ => 1) (A.carryCost Y k p z x y height W) := by
  let src (i : I × Val x × Val y) : (A.carryInput Y k p).obj := ((Q i.1).requests, (Z i.1).raw)
  let a (i : I × Val x × Val y) := (X i.1).data (hx i.1) i.2.1 i.2.2
  let b (i : I × Val x × Val y) := (Z i.1).data (hz i.1) i.2.1 i.2.2
  have prep := Carry.prepare child src hu hw gate
  have ok (i : I) := Carry.supplies child (Q i) (X i) (Z i) (hx i) (hz i) (parent i) (pins i)
  have run := W.ship (f := a) (g := b) hu hm hm' (by simpa only [max_self] using ht) prep
    (fun i out => (ok i.1).carries i.2.1 i.2.2 out)
  simp only [← new]
  exact run

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# Cost of merging the restored layer

Charge global address comparisons once per host. The block charge
uses only local labels and widths, and the coefficient on exterior
volume is independent of the label alphabet.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Rounds Rounds.Contraction BatchDescent.Phase

variable (i : Restore.Measure)
private abbrev sites := i.m + i.l
private abbrev bits := i.h + i.snd + 1
private abbrev lanes := 5 + (1 + i.A.e)
private abbrev rank := i.h + lanes i
private abbrev label := (Restore.script i.A.scheme).width

private def gateSize := label i + i.h + 2 * 2 ^ (lanes i) * (bits i + rank i)

private def hostCost := 776 * sites i + 1224 + 8 * (100 + sites i + 8) ^ 24 + 560 * bits i

private def blockCost :=
  285 * label i + 289 + 137 * i.h + 26 * 2 ^ (lanes i) * (bits i + rank i) +
    8 * 2 ^ (lanes i) * (100 + (2 * rank i + bits i)) ^ 140 + 840 * 2 ^ (lanes i) * bits i

private theorem costs {x y : Wire} (L : Layer i.F x y) (u : ℕ)
    (ht : L.template = (Restore.result i.A i.N i.r i.s u).sweep) (hh : L.height = i.h + i.snd) :
    SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) = gateSize i ∧
    controlCost L + 4 * (template L.template).format.width =
      2 ^ (sites i) * hostCost i + 2 ^ (sites i + i.h) * blockCost i := by
  have hm : L.template.scheme.m = sites i := by rw [ht]
  have hH : L.template.scheme.h = i.h := by rw [ht]
  have hd : L.template.scheme.d = 3 := by rw [ht]
  have he : dim L.template.scheme = lanes i := by
    rw [ht]; change 0 + (3 + 2 + (1 + i.A.e)) = _; rw [zero_add]
  have hL : L.template.scheme.ℓ = label i := by rw [ht]
  have hc : L.template.count = label i := by rw [ht]
  have hbits : L.height + 1 = bits i := by rw [hh]
  constructor
  · simp only [SpanProgram.size_eq, hL, hbits, he, hH, pow_zero, zero_add, gateSize, rank]; rfl
  have width : (template L.template).format.width =
      2 ^ (sites i) * (8 * (sites i + 2) + 2 + 2 ^ i.h * (label i + 24 + label i)) := by
    rw [Template.width]
    change 2 ^ L.template.scheme.m *
      (2 ^ L.template.scheme.d * (L.template.scheme.m + 2) + 2 +
        2 ^ L.template.scheme.h * ((scheme L.template.scheme).ℓ + L.template.count)) = _
    rw [label_width, hm, hd, hH, hL, hc]
    rfl
  unfold controlCost cost
  rw [width, Template.width, SpanProgram.price, SpanPlan.emit_price]
  have form : L.template.scheme.format.width =
      2 ^ L.template.scheme.m * (2 ^ L.template.scheme.d * L.template.scheme.m +
        2 ^ L.template.scheme.h * L.template.scheme.ℓ) := by
    simp [Scheme.format, Fmt.rows]
  rw [form, he, hL, hc, hbits, hm, hH, hd]
  simp only [hostCost, blockCost, rank, zero_add, add_zero, pow_add, pow_zero,
    show 2 ^ 3 = 8 by decide]
  generalize (100 + sites i + 8) ^ 24 = a, (100 + (2 * (i.h + lanes i) + bits i)) ^ 140 = b
  ring

private def outer := 1000 + i.c.W + (i.h + i.snd) + (i.h + i.snd) + bits i + rank i
private def long := outer i + sites i + sites i + i.c.w + i.c.w ^ i.c.power
private def host (j : ℕ) := 2 ^ i.l * (hostCost i + 2 * (long i) ^ j + 2 * (outer i) ^ j)
private def block (j : ℕ) := 2 ^ i.l * (blockCost i + 2 * 2 ^ (lanes i) * (outer i) ^ j)

private theorem certificate : ∃ j, ∀ (i : Restore.Measure) {x y : Wire} (L : Layer i.F x y) (u : ℕ),
    L.template = (Restore.result i.A i.N i.r i.s u).sweep →
    L.volume = Attachment.volume x y (i.m + i.l) → L.height = i.h + i.snd →
    layerCost L i.c ≤ 2 ^ i.m * host i j + 2 ^ (i.m + i.h) * block i j + (wd x + wd y) * (2 * (outer i) ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i {x y} L u ht hv hh => ?_⟩
  let w := (template L.template).format.width
  have hm : L.template.scheme.m = sites i := by rw [ht]
  have hH : L.template.scheme.h = i.h := by rw [ht]
  have he : dim L.template.scheme = lanes i := by
    rw [ht]; change 0 + (3 + 2 + (1 + i.A.e)) = _; rw [zero_add]
  have hc := (costs i L u ht hh).2
  have h := hj i.F i.c w (sites i) L.volume (i.h + i.snd) (sites i) L.volume (i.h + i.snd)
    0 (bits i) (rank i)
  simp only [add_zero, pow_zero, mul_one] at h
  unfold layerCost
  rw [he, hm, hH, hh]
  refine (Nat.add_le_add_left h _).trans_eq ?_
  rw [←add_assoc, ←add_assoc, hc]
  change 2 ^ (sites i) * hostCost i + 2 ^ (sites i + i.h) * blockCost i +
    (2 ^ (sites i) + 2 ^ (sites i)) * ((long i) ^ j + 2 ^ (rank i) * (outer i) ^ j) +
      (L.volume + L.volume) * (outer i) ^ j = _
  rw [hv]
  unfold host block sites rank Attachment.volume
  simp only [pow_add]
  ring

open Restore.Measure

private theorem sizes : Fast gateSize ∧ Slow hostCost ∧ Fast blockCost ∧ Fast (fun i => 2 ^ (lanes i)) := by
  have a : Fast bits := small_num fun i => by unfold bits Restore.Measure.outer; omega
  have b : Fast (fun i => 2 ^ (lanes i)) := by
    have hh : Fast (fun i => 2 ^ (1 + i.A.e)) := lines.mono fun i =>
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
    exact Poly.exp_add (f := fun _ => 5) (constant 32) hh
  have c : Fast rank := height.add b.of_exp
  have d : Slow sites := hosts.add hardware.slow
  have C := constant
  have L j := (constant j).slow
  refine ⟨(script_size.add height).add (((C 2).mul b).mul (a.add c)), ?_, ?_, b⟩
  · have t := ((L 776).mul d).add (L 1224)
    exact (t.add ((L 8).mul ((((L 100).add d).add (L 8)).pow 24))).add ((L 560).mul a.slow)
  · have t := (((C 285).mul script_size).add (C 289)).add ((C 137).mul height)
    have y := ((C 26).mul b).mul (a.add c)
    have z := ((C 8).mul b).mul (((C 100).add (((C 2).mul c).add a)).pow 140)
    exact ((t.add y).add z).add (((C 840).mul b).mul a)

private theorem bounds (j : ℕ) :
    Slow (fun i => host i j) ∧ Fast (fun i => block i j) ∧ Poly Restore.Measure.outer (fun i => 2 * (outer i) ^ j) := by
  have s : Poly Restore.Measure.outer outer := by
    have t := (OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const two 5).mul (Poly.of_le two (fun _ => le_rfl))
    apply t.mono
    intro i
    unfold outer bits rank lanes Restore.Measure.outer Restore.Measure.n Restore.lineBits
    omega
  have sf : Fast outer := s.grow small
  have r : Slow long := by
    have t := (constant 8).slow.mul (Poly.of_le long_two (fun _ => le_rfl))
    apply t.mono
    intro i
    have h := i.small
    have h' := Nat.zero_le (i.c.w ^ i.c.power)
    unfold long outer bits rank lanes sites Restore.Measure.long
    unfold Restore.Measure.outer Restore.Measure.n Restore.lineBits at h
    omega
  have C := constant 2
  have h := sizes
  exact ⟨Restore.Measure.copies.slow.mul ((h.2.1.add (C.slow.mul (r.pow j))).add (C.slow.mul (sf.slow.pow j))),
    Restore.Measure.copies.mul (h.2.2.1.add ((C.mul h.2.2.2).mul (sf.pow j))), (OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const two 2).mul (s.pow j)⟩

/-- A common polynomial suffices for labeling, control and transport. -/
theorem price : ∃ K, ∀ (i : Restore.Measure) {x y : Wire} (L : Layer i.F x y) (u : ℕ),
    L.template = (Restore.result i.A i.N i.r i.s u).sweep →
    L.volume = Attachment.volume x y (i.m + i.l) → L.height = i.h + i.snd →
    SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) ≤ i.short ^ K ∧
    layerCost L i.c ≤ 2 ^ i.m * i.long ^ K + 2 ^ (i.m + i.h) * i.short ^ K + (wd x + wd y) * i.outer ^ K := by
  obtain ⟨j, hj⟩ := certificate
  obtain ⟨f, hf⟩ := sizes.1.bound
  obtain ⟨t, ht⟩ := (bounds j).1.bound
  obtain ⟨s, hs⟩ := (bounds j).2.1.bound
  obtain ⟨o, ho⟩ := (bounds j).2.2.bound
  refine ⟨f + t + s + o, fun i {x y} L u h hv hh => ?_⟩
  have hl := i.long_two
  have hb := i.short_two
  have he := i.two
  rw [(costs i L u h hh).1]
  refine ⟨(hf i).trans (Nat.pow_le_pow_right (by omega) (by omega)), (hj i L u h hv hh).trans ?_⟩
  gcongr
  · exact (ht i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hs i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (ho i).trans (Nat.pow_le_pow_right (by omega) (by omega))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Repost -/

/-! # Exposed spans after a host reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)

abbrev Face := p.toPresentation.BorderSpan ⊕ (q.Survivors × Bool)

def visibleWidth : Face p q → ℕ := Sum.elim p.toPresentation.borderWidth (fun _ => u)

def whereAt : Face p q → Cell a × q.vertex
  | .inl j => q.owner (G.units.place j.val.1)
  | .inr (e, b) => cond b (q.supply e.val).2 (q.supply e.val).1

def faceBits : (Σ j, Fin (visibleWidth p q j)) ≃ (q.contract G.units).End :=
  let swap : (q.Survivors × Bool) × Fin u ≃ (q.Survivors × Fin u) × Bool :=
    ⟨fun j => ((j.1.1, j.2), j.1.2), fun j => ((j.1.1, j.2), j.1.2), fun _ => rfl, fun _ => rfl⟩
  let cut := ((Equiv.sigmaEquivProd _ _).trans swap).trans
    ((q.remaining G.units).prodCongr (Equiv.refl Bool))
  ((Equiv.sumSigmaDistrib _).trans (p.toPresentation.exteriorBits.sumCongr cut)).trans (Subround.endIndex _)

theorem face_location (j : Σ i, Fin (visibleWidth p q i)) :
    (q.contract G.units).station (faceBits p q j) = whereAt p q j.1 := by
  rcases j with ⟨v|⟨e, b⟩, i⟩
  · let z : p.toPresentation.BorderBit := ⟨v, i⟩
    have he (j : slots x ⊕ slots y) :
        (q.contract G.units).station (boundaryEnd _ j) = q.owner (G.units.place (portEnd G.diagram j)) := by
      cases j <;> rfl
    exact (he (p.toPresentation.exteriorBits z)).trans
      (congrArg (q.owner ∘ G.units.place) (p.toPresentation.border_station z))
  · cases b <;> rfl

abbrev Visible (v : Cell a × q.vertex) := {j : Face p q // whereAt p q j = v}

def visibleBits (v : Cell a × q.vertex) :
    (Σ j : Visible p q v, Fin (visibleWidth p q j.val)) ≃ (q.contract G.units).Port v := by
  let E := q.contract G.units
  let e := faceBits p q
  let f (j : Σ t : Visible p q v, Fin (visibleWidth p q t.val)) :
      {t : E.End // E.station t = v} :=
    ⟨e ⟨j.1.val, j.2⟩, (face_location p q _).trans j.1.property⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans (E.incident v).symm
  · rintro ⟨⟨j, hj⟩, b⟩ ⟨⟨k, hk⟩, c⟩ he
    have h := e.injective (congrArg Subtype.val he)
    cases h
    rfl
  · rintro ⟨j, hj⟩
    obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective j
    exact ⟨⟨⟨k, (face_location p q _).symm.trans hj⟩, b⟩, rfl⟩

theorem visible_pin (v : Cell a × q.vertex) (j : Σ t : Visible p q v, Fin (visibleWidth p q t.val)) :
    named (q.contract G.units) v (visibleBits p q v j) = faceBits p q ⟨j.1.val, j.2⟩ := by
  let E := q.contract G.units
  change ((E.incident v) ((E.incident v).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Assigning surviving and exterior spans to new host records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (U : Scheme F)

structure Allocation where
  host : q.vertex ↪ B U.m
  block : Cell a ↪ B U.h
  index : q.vertex → q.vertex → B U.d
  seat : ∀ v, Visible p q v ↪ B U.e

namespace Allocation
variable {p q U} (A : Allocation p q U)

def vertex : Cell a × q.vertex ↪ U.Vtx where
  toFun v := (A.host v.2, A.block v.1, 0)
  inj' _ _ he := Prod.ext (A.block.injective (Prod.mk.inj (Prod.mk.inj he).2).1)
    (A.host.injective (Prod.mk.inj he).1)

local notation "atSite" => whereAt p q

def slot (j : Face p q) := A.seat (atSite j) ⟨j, rfl⟩

theorem slot_eq (v : Cell a × q.vertex) (j : Visible p q v) :
    A.slot j.val = A.seat v j := by
  obtain ⟨j, rfl⟩ := j
  rfl

def span (j : Face p q) : U.Span := (A.vertex (atSite j), A.slot j)

theorem span_injective : Function.Injective A.span := by
  intro j k he
  have hk := A.vertex.injective (Prod.mk.inj he).1
  let t : Visible p q (atSite k) := ⟨j, hk⟩
  have h : A.seat _ t = A.seat _ ⟨k, rfl⟩ := (A.slot_eq _ t).symm.trans (Prod.mk.inj he).2
  exact congrArg Subtype.val ((A.seat _).injective h)

structure Lengths (out : U.format.obj) : Prop where
  used : ∀ j, U.width out (A.span j) = visibleWidth p q j
  idle : ∀ t ∉ Set.range A.span, U.width out t = 0

variable {out : U.format.obj} (l : A.Lengths out)

include l in
theorem length_at (v : Cell a × q.vertex) (j : Visible p q v) :
    U.width out (A.vertex v, A.seat v j) = visibleWidth p q j.val := by
  obtain ⟨j, rfl⟩ := j
  exact l.used j

def orderPins (v : Cell a × q.vertex) :
    (Σ j : Visible p q v, Fin (visibleWidth p q j.val)) ≃
      U.LocalPin out (A.vertex v) :=
  Equiv.ofBijective (fun t => ⟨A.seat v t.1, t.2.cast (A.length_at l v t.1).symm⟩) ⟨by
    rintro ⟨j, b⟩ ⟨k, c⟩ he
    have hj : j = k := (A.seat v).injective (congrArg Sigma.fst he)
    subst k
    have hi : b.val = c.val := congrArg (fun p => p.2.val) he
    rw [Fin.ext hi], by
    rintro ⟨j, b⟩
    have hs : (A.vertex v, j) ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := b.isLt
      omega
    obtain ⟨k, hk⟩ := hs
    let t : Visible p q v := ⟨k, A.vertex.injective (Prod.mk.inj hk).1⟩
    have he : A.seat v t = j := (A.slot_eq v t).symm.trans (Prod.mk.inj hk).2
    have hl : b.val < visibleWidth p q t.val := by rw [← A.length_at l, he]; exact b.isLt
    refine ⟨⟨t, ⟨b.val, hl⟩⟩, Sigma.ext he ?_⟩
    exact (Fin.heq_ext_iff (congrArg (fun j => U.width out (A.vertex v, j)) he)).mpr rfl⟩

def pin (v : Cell a × q.vertex) :
    (q.contract G.units).Port v ≃ U.LocalPin out (A.vertex v) :=
  (visibleBits p q v).symm.trans (A.orderPins l v)

theorem pin_at (v : Cell a × q.vertex) (j : Visible p q v)
    (k : Fin (visibleWidth p q j.val)) :
    A.pin l v (visibleBits p q v ⟨j, k⟩) =
      ⟨A.seat v j, k.cast (A.length_at l v j).symm⟩ := by
  rw [pin, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Allocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Reposting an ordered host after a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Allocation

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D}
  {U : Scheme F} (A : Allocation p q U) {out : U.format.obj} (l : A.Lengths out)

abbrev unitSeat (e : q.Survivors) (t : Bool) := A.slot (.inr (e, t))

abbrev endHost (e : q.Survivors) (t : Bool) := (cond t (q.supply e.val).2 (q.supply e.val).1).2

theorem site_end (e : q.Survivors) (t : Bool) :
    (A.span (.inr (e, t))).1 =
      (A.host (endHost (q := q) e t), A.block (q.supply e.val).1.1, 0) := by
  cases t
  · rfl
  · rw [(q.support e.val).1]
    rfl

/-- Conditions on decoded local patterns. No names of remote hosts
are needed by a station's tensor table. -/
structure Agrees : Prop where
  sample : ∀ v t, U.table out (A.vertex v) t =
    Transcript.sample ((q.contract G.units).table v) (t ∘ A.pin l v)
  vacant : ∀ v ∉ Set.range A.vertex, ∀ t, U.table out v t = 1
  outside : ∀ j, U.peer out (A.span (.inl j)) = none
  idle : ∀ t ∉ Set.range A.span, U.peer out t = none
  dir : ∀ e t, U.direction out (A.span (.inr (e, t))) = t
  link : ∀ e t, let v := A.span (.inr (e, t))
    (U.pattern out v.1).peer v.1.2.2 v.2 =
      some (A.index (endHost (q := q) e t) (endHost (q := q) e (!t)),
        0, A.unitSeat e (!t))
  nav : ∀ (e : q.Survivors) t, let v := endHost (q := q) e t
    let w := endHost (q := q) e (!t)
    (out (A.host v)).1 (A.index v w) = A.host w

variable (H : A.Agrees l)

def seating : U.Seating out (q.contract G.units) where
  vertex := A.vertex
  pin := A.pin l
  cover v := by
    obtain ⟨j, he⟩ : v.1 ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := v.2.isLt
      omega
    exact ⟨_, congrArg Prod.fst he⟩
  sample := H.sample
  vacant := H.vacant

theorem end_pin (j : Face p q) (b : Fin (visibleWidth p q j)) :
    let y := faceBits p q ⟨j, b⟩
    (A.seating l H).ends y = ⟨A.span j, b.cast (l.used j).symm⟩ := by
  let v := whereAt p q j
  let r : Visible p q v := ⟨j, rfl⟩
  let o := visibleBits p q v ⟨r, b⟩
  have he := visible_pin p q v ⟨r, b⟩
  change (q.contract G.units).portEquiv ⟨v, o⟩ = faceBits p q ⟨j, b⟩ at he
  dsimp only
  rw [← he, Scheme.Seating.ends_at]
  change U.port out (A.vertex v) (A.pin l v o) = _
  rw [show A.pin l v o = _ from A.pin_at l v r b]
  rfl

include H in
theorem peer_end (e : q.Survivors) (t : Bool) :
    U.peer out (A.span (.inr (e, t))) = some (A.span (.inr (e, !t))) := by
  rw [Scheme.peer, H.link, Option.map_some, A.site_end]
  dsimp only
  rw [H.nav]
  apply congrArg some
  exact Prod.ext (A.site_end e (!t)).symm rfl

include H in
theorem proper : U.Proper out := by
  intro a b h
  by_cases he : a ∈ Set.range A.span
  swap
  · rw [H.idle _ he] at h
    cases h
  obtain ⟨j|⟨e, t⟩, rfl⟩ := he
  · rw [H.outside] at h
    cases h
  rw [A.peer_end l H, Option.some.injEq] at h
  subst b
  rw [A.peer_end l H, Bool.not_not, l.used, l.used, H.dir, H.dir]
  exact ⟨rfl, rfl, by cases t <;> decide⟩

theorem exposed_pin (j : p.toPresentation.BorderBit) :
    let G' := q.contract G.units
    (A.seating l H).ends (boundaryEnd G' (p.toPresentation.exteriorBits j)) =
      ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ :=
  A.end_pin l H (.inl j.1) j.2

theorem unit_pin (e : q.Survivors) (b : Bool) (j : Fin u) :
    let e' := q.remaining G.units (e, j)
    (A.seating l H).ends (cond b (.inr (.inr e')) (.inl (.inr e'))) =
      ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ :=
  A.end_pin l H (.inr (e, b)) j

private theorem exposed_none (j : slots x ⊕ slots y) :
    U.peer out ((A.seating l H).ends (boundaryEnd _ j)).1 = none := by
  obtain ⟨t, rfl⟩ := p.toPresentation.exteriorBits.surjective j
  rw [A.exposed_pin]
  exact H.outside t.1

def presentation : U.Presentation out (q.contract G.units) where
  toSeating := A.seating l H
  proper := A.proper l H
  input t := A.exposed_none l H (.inl t)
  output t := A.exposed_none l H (.inr t)
  internal e := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (q.remaining G.units).surjective e
    have hs := A.unit_pin l H a false j
    have ht := A.unit_pin l H a true j
    dsimp only [cond] at hs ht
    rw [hs, ht]
    exact ⟨A.peer_end l H a false, rfl⟩

private theorem unit_span (e : q.Survivors) (b : Bool) :
    U.spanAt (G.afterReset q) A.host A.block A.unitSeat e b = A.span (.inr (e, b)) := by
  refine Prod.ext ?_ rfl
  cases b
  · exact (A.site_end e false).symm
  · exact (A.site_end e true).symm

def posting : U.Posting out (G.afterReset q) where
  toPresentation := A.presentation l H
  host := A.host
  block := A.block
  stub := A.unitSeat
  index := A.index
  vertex_eq _ := rfl
  ordered e b j := by
    change q.Survivors at e
    let s := (A.seating l H).ends (Scheme.endBit (G.afterReset q) e b j)
    have he : s = ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ := A.unit_pin l H e b j
    change s.1 = _ ∧ s.2.val = j.val
    rw [he]
    exact ⟨(A.unit_span e b).symm, rfl⟩
  length e t := (congrArg (U.width out) (A.unit_span e t)).trans (l.used _)
  dir e t := (congrArg (U.direction out) (A.unit_span e t)).trans (H.dir e t)
  link e t := by
    change q.Survivors at e
    rw [unit_span]
    cases t
    · exact H.link e false
    · exact H.link e true

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Allocation
end

/-!
# Internal bundles at a reset

Each old wire contributes two hidden half-wires. Of the new supplies
only loops are hidden. All three kinds have the same unit width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)

abbrev raw := (q.rule.bundle u).reindex G.units.bits
abbrev before := G.diagram.expanded (raw q) ()
abbrev cluster := (before q).partition (Sum.elim (q.assign G.units ()) id)
abbrev Segment := G.E ⊕ G.E ⊕ q.wire

def ends : Segment q → (Cell a × q.vertex) × (Cell a × q.vertex)
  | .inl e => let v := q.owner (G.src e, G.ix e); (v, v)
  | .inr (.inl e) => let v := q.owner (G.dst e, G.ix e); (v, v)
  | .inr (.inr e) => q.supply e

def segmentBits : Segment q × Fin u ≃ (before q).E :=
  (Equiv.sumProdDistrib _ _ _).trans (G.units.bits.symm.sumCongr
    ((Equiv.sumProdDistrib _ _ _).trans (G.units.bits.symm.sumCongr (.refl _))))

theorem endpoints (j : Segment q × Fin u) :
    let e := segmentBits q j
    ((cluster q).owner ((before q).source e), (cluster q).owner ((before q).target e)) =
      ends q j.1 := by
  rcases j with ⟨e|e|e, j⟩
  · let i := G.units.bits.symm (e, j)
    change (q.owner (G.units.place (G.diagram.source i)),
      q.owner (G.src (G.units.bits i).1, G.ix (G.units.bits i).1)) = _
    simp only [G.units.left, i, Equiv.apply_symm_apply, ends]
  · let i := G.units.bits.symm (e, j)
    change (q.owner (G.dst (G.units.bits i).1, G.ix (G.units.bits i).1),
      q.owner (G.units.place (G.diagram.target i))) = _
    simp only [G.units.right, i, Equiv.apply_symm_apply, ends]
  · rfl

abbrev Hidden (v : Cell a × q.vertex) := {j : Segment q // ends q j = (v, v)}

def hiddenBits (v : Cell a × q.vertex) : Hidden q v × Fin u ≃ (cluster q).hidden v := by
  let f (j : Hidden q v × Fin u) := segmentBits q (j.1.val, j.2)
  have he (j : Hidden q v × Fin u) :
      (cluster q).owner ((before q).source (f j)) = v ∧
        (cluster q).owner ((before q).target (f j)) = v :=
    Prod.mk.inj ((endpoints q _).trans j.1.property)
  refine Equiv.ofBijective (fun j => ⟨⟨f j, (he j).1.trans (he j).2.symm⟩, (he j).1⟩) ⟨?_, ?_⟩
  · intro i j h
    have hl := (segmentBits q).injective (congrArg (fun x => x.val.val) h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj hl).1) (Prod.mk.inj hl).2
  · rintro ⟨⟨j, hj⟩, hv⟩
    obtain ⟨⟨k, t⟩, rfl⟩ := (segmentBits q).surjective j
    have ht : ends q k = (v, v) :=
      (endpoints q (k, t)).symm.trans (Prod.ext hv (hj.symm.trans hv))
    exact ⟨(⟨k, ht⟩, t), rfl⟩

def old : G.diagram.End → (before q).End
  | .inl t => .inl (t.map id Sum.inl)
  | .inr t => .inr (t.map id (fun e => .inr (.inl e)))

def left (e : G.diagram.E) : (before q).End := .inr (.inr (.inl e))
def right (e : G.diagram.E) : (before q).End := .inl (.inr (.inr (.inl e)))

def supplyEnd (v : Cell a × q.vertex) (j : q.wire × Fin u) : (before q).End :=
  if (q.supply j.1).1 = v then .inl (.inr (.inr (.inr j))) else .inr (.inr (.inr (.inr j)))

variable (w : Bit (cluster q) → Bool)

abbrev read := w ∘ address (cluster q)

theorem old_factor (v : G.diagram.V) :
    factor (cluster q) (.inl v) w =
      Transcript.sample (G.diagram.table v) (read q w ∘ old q ∘ named G.diagram v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry Diagram.weight Transcript.sample
  apply congrArg₂ (G.diagram.table v).2.2 <;> apply congrArg <;> funext t
  · change Sum.elim _ _ (G.diagram.src ⟨v, t⟩) = read q w (old q (.inl (G.diagram.src ⟨v, t⟩)))
    cases G.diagram.src ⟨v, t⟩ <;> rfl
  · change Sum.elim _ _ (G.diagram.dst ⟨v, t⟩) = read q w (old q (.inr (G.diagram.dst ⟨v, t⟩)))
    cases G.diagram.dst ⟨v, t⟩ <;> rfl

theorem new_factor (v : Cell a × q.vertex) :
    factor (cluster q) (.inr v) w =
      ∏ j : Fin u, q.rule.entry () v
        (fun e => read q w (left q (G.units.bits.symm (e, j))))
        (fun e => read q w (right q (G.units.bits.symm (e, j))))
        (fun e => read q w (supplyEnd q v (e, j))) := by
  change _ = (raw q).entry () v (read q w ∘ left q) (read q w ∘ right q)
    (read q w ∘ supplyEnd q v)
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry
  apply congrArg ((raw q).entry () v (read q w ∘ left q) (read q w ∘ right q))
  funext j
  unfold supplyEnd
  simp only [Function.comp_apply]
  split_ifs <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Addresses of the visible and hidden spans after a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

abbrev Port := Visible p q v ⊕ Hidden q v

def width : Port p q v → ℕ := Sum.elim (fun j => visibleWidth p q j.val) (fun _ => u)

def bit : (j : Port p q v) → Fin (width p q v j) → Bit (cluster q)
  | .inl j, b => .inl (faceBits p q ⟨j.val, b⟩)
  | .inr j, b => .inr ⟨v, hiddenBits q v (j, b)⟩

def exterior (x : p.toPresentation.BorderSpan) (he : q.owner (G.units.place x.val.1) = v) :
    Port p q v := .inl ⟨.inl x, he⟩

theorem width_exterior (x : p.toPresentation.BorderSpan) (he) :
    width p q v (exterior p q v x he) = p.toPresentation.borderWidth x := rfl

abbrev demandSite (e : G.E) (t : Bool) := q.owner (Scheme.side G e t, G.ix e)

def demand (e : G.E) (t : Bool) (he : demandSite q e t = v) : Port p q v :=
  .inr ⟨cond t (.inr (.inl e)) (.inl e), by cases t <;> exact Prod.ext he he⟩

theorem width_demand (e : G.E) (t : Bool) (he) :
    width p q v (demand p q v e t he) = u := rfl

abbrev supplySite (e : q.wire) (t : Bool) := cond t (q.supply e).2 (q.supply e).1

def supply (e : q.wire) (t : Bool) (he : supplySite q e t = v) : Port p q v :=
  if h : (q.supply e).1 = (q.supply e).2 then
    .inr ⟨.inr (.inr e), by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he⟩
  else .inl ⟨.inr (⟨e, h⟩, t), he⟩

theorem width_supply (e : q.wire) (t : Bool) (he) :
    width p q v (supply p q v e t he) = u := by
  unfold supply
  split <;> rfl

theorem address_exterior (x : p.toPresentation.BorderSpan) (he)
    (j : Fin (p.toPresentation.borderWidth x)) :
    address (cluster q) (old q (boundaryEnd G.diagram (p.toPresentation.exteriorBits ⟨x, j⟩))) =
      bit p q v (exterior p q v x he) j := by
  change _ = (Sum.inl (boundaryEnd (q.contract G.units) (p.toPresentation.exteriorBits ⟨x, j⟩)) : Bit (cluster q))
  cases p.toPresentation.exteriorBits ⟨x, j⟩ <;> rfl

private theorem address_internal (e : Hidden q v) (j : Fin u) (t : Bool) :
    let b := segmentBits q (e.val, j)
    address (cluster q) (cond t (.inr (.inr b)) (.inl (.inr b))) =
      .inr ⟨v, hiddenBits q v (e, j)⟩ := by
  have h : (cluster q).edges.symm (segmentBits q (e.val, j)) = .inr ⟨v, hiddenBits q v (e, j)⟩ :=
    (cluster q).edges.symm_apply_eq.mpr rfl
  cases t <;> simp only [cond, address, h, Sum.map_inr, id_eq]

theorem address_demand_old (e : G.E) (t : Bool) (he) (j : Fin u) :
    address (cluster q) (old q (Scheme.endBit G e t j)) = bit p q v (demand p q v e t he) j := by
  cases t
  · exact address_internal q v ⟨.inl e, Prod.ext he he⟩ j false
  · exact address_internal q v ⟨.inr (.inl e), Prod.ext he he⟩ j true

theorem address_demand_new (e : G.E) (t : Bool) (he) (j : Fin u) :
    let b := G.units.bits.symm (e, j)
    address (cluster q) (cond t (right q b) (left q b)) = bit p q v (demand p q v e t he) j := by
  cases t
  · exact address_internal q v ⟨.inl e, Prod.ext he he⟩ j true
  · exact address_internal q v ⟨.inr (.inl e), Prod.ext he he⟩ j false

theorem bit_congr {x y : Port p q v} (h : x = y)
    {i : Fin (width p q v x)} {j : Fin (width p q v y)} (e : i.val = j.val) :
    bit p q v x i = bit p q v y j := by
  subst y
  rw [Fin.ext e]

theorem address_supply (e : q.wire) (t : Bool) (he : supplySite q e t = v) (j : Fin u) :
    address (cluster q) (supplyEnd q v (e, j)) =
      bit p q v (supply p q v e t he) (j.cast (width_supply p q v e t he).symm) := by
  by_cases h : (q.supply e).1 = (q.supply e).2
  · have hh : q.supply e = (v, v) := by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he
    let s : Hidden q v := ⟨.inr (.inr e), hh⟩
    have eq : supply p q v e t he = .inr s := dif_pos h
    refine Eq.trans ?_ (bit_congr p q v eq.symm (i := j) rfl)
    unfold supplyEnd
    rw [if_pos (congrArg Prod.fst hh)]
    exact address_internal q v s j false
  · let f : q.Survivors := ⟨e, h⟩
    let s : Visible p q v := ⟨.inr (f, t), he⟩
    have eq : supply p q v e t he = .inl s := dif_neg h
    refine Eq.trans ?_ (bit_congr p q v eq.symm (i := j) rfl)
    have hx : (cluster q).edges.symm (.inr (.inr (e, j))) = .inl (q.remaining G.units (f, j)) :=
      (cluster q).edges.symm_apply_eq.mpr rfl
    subst v
    cases t <;> simp only [cond, supplySite, supplyEnd, h, ↓reduceIte, address, hx] <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Addressing the old tensors in a reset cluster -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring Packing Scheme
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

abbrev Live := {w : G.diagram.V // 0 < G.diagram.arity w ∧ q.owner (G.units.place w) = v}

/-- Each nonempty argument of a previous tensor reads one full span. -/
structure AtomMap (m : Atom F) (w : (before q).V) where
  slot (j : m.Span) (h : 0 < m.width j) : Port p q v
  size (j) (h) : width p q v (slot j h) = m.width j
  value (b : Bit (cluster q) → Bool) :
    m.weight (fun j t => b (bit p q v (slot j t.pos) (t.cast (size _ _).symm))) =
      factor (cluster q) w b

variable (w : G.diagram.V) (hw : q.owner (G.units.place w) = v)

omit [Fintype T] in
private theorem span_end (j : S.Span) (hj : 0 < S.width r j) (hp : S.peer r j ≠ none) :
    ∃ e t, p.span e t = j := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨j, ⟨0, hj⟩⟩
  have he : (p.toSeating.ends q).1 = j := congrArg Sigma.fst hq
  rcases q with (t|e)|(t|e)
  · exact (hp (he ▸ p.input t)).elim
  · obtain ⟨⟨e, n⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨e, false, (p.ordered e false n).1.symm.trans he⟩
  · exact (hp (he ▸ p.output t)).elim
  · obtain ⟨⟨e, n⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨e, true, (p.ordered e true n).1.symm.trans he⟩

include hw in
private theorem station_location {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    demandSite q e t = v := by
  rw [p.vertex_eq] at he
  have h₁ := p.host.injective (congrArg (fun i : S.Span => i.1.1) he)
  have h₂ := p.block.injective (congrArg (fun i : S.Span => i.1.2.1) he)
  have h : G.units.place w = (side G e t, G.ix e) := Prod.ext h₁.symm h₂.symm
  rw [h] at hw
  exact hw

variable (j : B S.e) (hj : 0 < S.width r (p.vertex w, j))

inductive Origin : Port p q v → Prop
  | outside (f : p.toPresentation.BorderSpan) (hq : f.val = (w, j)) (he) :
    Origin (exterior p q v f he)
  | inside (e : G.E) (t : Bool) (he : p.span e t = (p.vertex w, j)) (hs) :
    Origin (demand p q v e t hs)

include hw hj in
private theorem exists_origin : ∃ f, Origin p q v w j f := by
  by_cases h : S.peer r (p.vertex w, j) = none
  · exact ⟨_, .outside ⟨(w, j), hj, h⟩ rfl hw⟩
  · obtain ⟨e, t, he⟩ := span_end p _ hj h
    exact ⟨_, .inside e t he (station_location p q v w hw he)⟩

def stationPort : Port p q v := (exists_origin p q v w hw j hj).choose

theorem station_origin : Origin p q v w j (stationPort p q v w hw j hj) :=
  (exists_origin p q v w hw j hj).choose_spec

theorem origin_width {s : Port p q v} (hs : Origin p q v w j s) :
    width p q v s = S.width r (p.vertex w, j) := by
  cases hs with
  | outside f hq he =>
    erw [width_exterior p q v f he, Presentation.borderWidth, hq]
  | inside e t he hs =>
    erw [width_demand p q v e t hs, ← he]
    exact (p.length e t).symm

theorem origin_address {s : Port p q v} (hs : Origin p q v w j s)
    (b : Fin (S.width r (p.vertex w, j))) :
    address (cluster q) (old q
      (p.toSeating.ends.symm ⟨(p.vertex w, j), b⟩)) =
      bit p q v s
        (b.cast (origin_width p q v w j hs).symm) := by
  cases hs with
  | outside f hq he =>
    rcases f with ⟨⟨u, l⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    let f : p.toPresentation.BorderSpan := ⟨(u, l), h⟩
    have eq := p.toPresentation.border_pin (⟨f, b⟩ : p.toPresentation.BorderBit)
    have hh : p.toSeating.ends.symm ⟨(p.vertex u, l), b⟩ =
        boundaryEnd _ (p.toPresentation.exteriorBits ⟨f, b⟩) := p.toSeating.ends.symm_apply_eq.mpr eq.symm
    rw [hh]
    exact address_exterior p q v f he b
  | inside e t he hm =>
    let c := b.cast ((congrArg (S.width r) he.symm).trans (p.length e t))
    have hh : p.toSeating.ends (endBit G e t c) = ⟨(p.vertex w, j), b⟩ := by
      have he' := (p.ordered e t c).1.trans he
      exact Sigma.ext he' ((Fin.heq_ext_iff (congrArg (S.width r) he')).mpr (p.ordered e t c).2)
    rw [p.toSeating.ends.symm_apply_eq.mpr hh.symm]
    exact address_demand_old p q v e t hm c

abbrev oldLabel := ((r (p.vertex w).1).2 (p.vertex w).2.1, (p.vertex w).2.2)

def oldMap : AtomMap p q v (History.original S (oldLabel p w)) (.inl w) where
  slot j h := stationPort p q v w hw j h
  size j h := origin_width p q v w j (station_origin p q v w hw j h)
  value b := by
    erw [old_factor q b w]
    change S.table r (p.vertex w) (fun u => b (bit p q v
      (stationPort p q v w hw u.1 u.2.pos) (u.2.cast
        (origin_width p q v w u.1 (station_origin p q v w hw u.1 u.2.pos)).symm))) = _
    rw [p.sample]
    apply congrArg
    funext k
    let u := p.pin w k
    have ht := origin_address p q v w u.1 (station_origin p q v w hw u.1 u.2.pos) u.2
    have he : p.toSeating.ends.symm ⟨(p.vertex w, u.1), u.2⟩ = named G.diagram w k :=
      p.toSeating.ends.symm_apply_eq.mpr (p.toSeating.ends_at w k).symm
    rw [he] at ht
    exact congrArg b ht.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # The contracted station as a local sum of products -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

abbrev Exposed := Σ j : Visible p q v, Fin (visibleWidth p q j.val)
abbrev Inner := Hidden q v × Fin u
abbrev Tape := (j : Port p q v) → Fin (width p q v j) → Bool

def localEval {e : ℕ} (seat : Visible p q v ↪ B e) (x : B e → ℕ → Bool) : F :=
  Transcript.sample ((q.contract G.units).table v)
    (fun j => let y := (visibleBits p q v).symm j; x (seat y.1) y.2.val)

def tape {e : ℕ} (seat : Visible p q v ↪ B e) (x : B e → ℕ → Bool)
    (z : Inner q v → Bool) : Tape p q v
  | .inl j, b => x (seat j) b.val
  | .inr j, b => z (j, b)

def previous (f : Tape p q v) (i : Live q v) : F :=
  let m := oldMap p q v i.val i.property.2
  (History.original S (oldLabel p i.val)).weight
    (fun j t => f (m.slot j t.pos) (t.cast (m.size _ _).symm))

def inBits (f : Tape p q v) (t : Bool) (j : Fin u) (i : G.E) : Bool :=
  if h : demandSite q i t = v then f (demand p q v i t h) j else false

def outBits (f : Tape p q v) (j : Fin u) (i : q.wire) : Bool :=
  if h : supplySite q i false = v then
    f (supply p q v i false h) (j.cast (width_supply p q v i false h).symm)
  else if h : supplySite q i true = v then
    f (supply p q v i true h) (j.cast (width_supply p q v i true h).symm)
  else false

def created (f : Tape p q v) : F :=
  ∏ j : Fin u, q.rule.entry () v (inBits p q v f false j) (inBits p q v f true j) (outBits p q v f j)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # The contracted station as a local sum of products -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

private theorem created_eq (w : Bit (cluster q) → Bool) :
    created p q v (fun i t => w (bit p q v i t)) = factor (cluster q) (.inr v) w := by
  rw [new_factor]
  apply Finset.prod_congr rfl
  intro j _
  apply q.rule.local'
  · intro i hi
    change demandSite q i false = v at hi
    rw [inBits, dif_pos hi]
    exact congrArg w (address_demand_new p q v i false hi j).symm
  · intro i hi
    change demandSite q i true = v at hi
    rw [inBits, dif_pos hi]
    exact congrArg w (address_demand_new p q v i true hi j).symm
  · intro i hi
    by_cases hs : supplySite q i false = v
    · rw [outBits, dif_pos hs]
      exact congrArg w (address_supply p q v i false hs j).symm
    have ht : supplySite q i true = v := hi.resolve_left hs
    rw [outBits, dif_neg hs, dif_pos ht]
    exact congrArg w (address_supply p q v i true ht j).symm

private def coord : (i : Port p q v) → Fin (width p q v i) → Exposed p q v ⊕ Inner q v
  | .inl j, b => .inl ⟨j, b⟩
  | .inr j, b => .inr (j, b)

private def history : History F (Exposed p q v) where
  A := Live q v ⊕ Unit
  E := Inner q v
  I _ := Exposed p q v ⊕ Inner q v
  value i b :=
    let f := fun j t => b (coord p q v j t)
    Sum.elim (previous p q v f) (fun _ => created p q v f) i
  read _ := id

private def atom : Live q v ⊕ Unit ↪ {t // (cluster q).owner t = v} where
  toFun := Sum.elim (fun i => ⟨.inl i.val, i.property.2⟩) (fun _ => ⟨.inr v, rfl⟩)
  inj' := by
    rintro (i|⟨⟩) (j|⟨⟩) e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))
    · cases congrArg Subtype.val e
    · cases congrArg Subtype.val e
    · rfl

variable (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)

set_option maxHeartbeats 1800000
local instance : Fintype ((before q).Between (Sum.elim (q.assign G.units ()) id)) :=
  (q.contract G.units).fe

private def exposed : (cluster q).collapse.Port v ≃ Exposed p q v := (visibleBits p q v).symm

private def traces : Traces (cluster q) (history p q v) v (exposed p q v) where
  atom := atom q v
  hidden := hiddenBits q v
  entry i w := by
    have he : (fun j t => w (embed (cluster q) (history p q v) v
        (exposed p q v) (hiddenBits q v) (coord p q v j t))) =
        (fun j t => w (bit p q v j t)) := by
      funext j t
      cases j with
      | inl j => exact congrArg (w ∘ Sum.inl) (visible_pin p q v ⟨j, t⟩)
      | inr j => rfl
    change Sum.elim (previous p q v _) (fun _ => created p q v _) i = _
    erw [he]
    cases i with
    | inl i => exact (oldMap p q v i.val i.property.2).value w
    | inr i => exact created_eq p q v w
  idle := by
    rintro ⟨i|j, h⟩ hi w
    · have hz : G.diagram.arity i = 0 := Nat.eq_zero_of_not_pos
        (fun hp => hi ⟨.inl ⟨i, hp, h⟩, rfl⟩)
      exact (old_factor q w i).trans (hn i hz _)
    · change j = v at h
      subst j
      exact (hi ⟨.inr (), rfl⟩).elim

include hn in
theorem eval_formula {e : ℕ} (seat : Visible p q v ↪ B e) (x : B e → ℕ → Bool) :
    localEval p q v seat x = ∑ z : Inner q v → Bool,
      (∏ i : Live q v, previous p q v (tape p q v seat x z) i) * created p q v (tape p q v seat x z) := by
  let a (j : Exposed p q v) := x (seat j.1) j.2.val
  refine ((traces p q v hn).correct a).symm.trans ?_
  unfold History.eval
  dsimp only [history]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro z _
  have he : (fun j t => Sum.elim a z (coord p q v j t)) = tape p q v seat x z := by
    funext j t
    cases j <;> rfl
  change (∏ i : Live q v ⊕ Unit, Sum.elim (previous p q v _) (fun _ => created p q v _) i) = _
  erw [he, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Scalar withdrawal and composition of restoration budgets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open Coloring BatchDescent.Phase

variable (i : Measure) (a b : Wire)

def budget (j : ℕ) := 2 ^ i.m * i.long ^ j + 2 ^ (i.m + i.h) * i.short ^ j + (wd a + wd b) * i.outer ^ j

theorem add (k l : ℕ) : i.budget a b k + i.budget a b l ≤ i.budget a b (max k l + 1) := by
  unfold budget
  rw [add_add_add_comm, add_add_add_comm (2 ^ i.m * i.long ^ k), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))) (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..))

def sweep :=
  let k := (script i.A.scheme).width
  2 ^ (i.m + i.l) * (4 * (8 * (i.m + i.l)) + 2 ^ i.h * (1 + k + k)) +
    4 * 2 ^ (i.m + i.l) * (2 + 8 * 2 + 2 ^ i.h * k) + 4 * ((i.h + i.snd + 1) * (2 * (2 ^ (i.m + i.l) + wd a + wd b)))

theorem sweep_estimate (u : ℕ) (Q : Rounds.Layer i.F a b)
    (hq : Q.template = result i.A i.N i.r i.s u)
    (hv : Q.volume = 2 ^ (i.m + i.l) + wd a + wd b) (ht : Q.height = i.h + i.snd) :
    Q.encoding.sweepCost ≤ i.sweep a b := by
  have hw := Fmt.width_payload Q.template.scheme.m Q.volume Q.height
  have hd (D : Template i.F) : D.header.width = 2 + 2 ^ D.scheme.d * 2 + 2 ^ D.scheme.h * D.count := by
    simp only [Template.header, Group.Flags, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]; ring
  have own : Q.encoding.sweepCost =
      2 ^ Q.template.scheme.m * (4 * (2 ^ Q.template.scheme.d * Q.template.scheme.m)+
        2 ^ Q.template.scheme.h * (1 + Q.template.scheme.ℓ + Q.template.scheme.ℓ)) +
      4 * 2 ^ Q.template.scheme.m * (2 + 2 ^ Q.template.scheme.d * 2 + 2 ^ Q.template.scheme.h * Q.template.count)+
      4 * (Fmt.payload Q.template.scheme.m Q.volume Q.height).width := by
    unfold Encoding.sweepCost updateCost
    rw [Format.width_addr]
    have hc : Q.encoding.extra.width = 2 ^ Q.template.scheme.m * Q.template.header.width :=
      Format.width_vec _ _
    rw [hc, hd, mul_assoc 4]
  rw [own]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hw) _).trans_eq ?_
  rw [hq, hv, ht]
  rfl

theorem sweep_bound : ∃ K : ℕ, ∀ (i : Measure) a b, i.sweep a b ≤ i.budget a b K := by
  have cap : Fast (fun i => i.h + i.snd + 1) := small_num fun i => by unfold outer; omega
  have ha := (constant 8).mul cap
  have hb := (constant 32).slow.mul (hosts.add hardware.slow)
  have hc := ((hb.add (constant 72).slow).add (Fast.slow ha)).mul copies.slow
  have hd := ((constant 1).add ((constant 6).mul script_size)).mul copies
  have ho : Poly outer (fun i => 8 * (i.h + i.snd + 1)) :=
    (OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const two 8).mul (Poly.of_le two fun i => by unfold outer; omega)
  obtain ⟨l, hl⟩ := hc.bound
  obtain ⟨s, hs⟩ := hd.bound
  obtain ⟨o, hz⟩ := ho.bound
  refine ⟨l + s + o, fun i a b => ?_⟩
  have u := i.long_two
  have v := i.short_two
  have w := i.two
  have hx := (hl i).trans (Nat.pow_le_pow_right (by omega) (show l ≤ l + s + o by omega))
  have hy := (hs i).trans (Nat.pow_le_pow_right (by omega) (show s ≤ l + s + o by omega))
  have hw := (hz i).trans (Nat.pow_le_pow_right (by omega) (show o ≤ l + s + o by omega))
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.mul_le_mul_left _ hw))
  apply le_of_eq
  simp only [sweep, pow_add]
  ring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end


