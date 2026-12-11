-- Prove2me | Definitions.hex_44.hex_16.Def_SQChunk052
-- name    : SQChunk052
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:56:14.473168+00:00
-- url     : https://prove2.me/theorems/44165417-789d-5841-b864-0da208a32ede
-- title:
--   SQChunk052
-- statement:
--   SQChunk052 following staged handoff handoffs/squareexp/chunk_52.lean. Square-exponent chunk 52 continuing the OAI SpectralBooks MatrixExponent assembly; predecessor SQChunk051 now published (job 1e93b108 PUBLISHED tid a122777a-b809-5903-adbd-db0d3a7f766e, run151 GET-once). Sandbox-validated under Lean v4.33.1 per handoff metadata (STAGED-READY) and gate151 own rebuild EXIT0 (8758 jobs).
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_52.lean (gate run151).

import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_08.hex_7d.Def_SQChunk019
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_2a.hex_0d.Def_SQChunk042
import Definitions.hex_24.hex_db.Def_SQChunk043
import Definitions.hex_f3.hex_ea.Def_SQChunk047
import Definitions.hex_6b.hex_5a.Def_SQChunk050
import Definitions.hex_a1.hex_22.Def_SQChunk051
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Prefix -/

/-! # Eliminating the private join variables of a routed wire -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule

open Classical
variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

/-- If nonzero contributions force a single setting of every local
joining bit, the serial sum is the product at that setting. -/
theorem series_eval {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Rule K (fun e => (b e, c e)) (fun _ : Unit => U))
    (v : S) (x y : E → Bool) (u : X ⊕ Y → Bool) (k : E → Bool)
    (hp : ∀ t, hf.entry () v x t (u ∘ Sum.inl) ≠ 0 → hg.entry () v t y (u ∘ Sum.inr) ≠ 0 →
      ∀ e, b e = v → t e = k e) :
    (hf.series hg).entry () v x y u =
      hf.entry () v x k (u ∘ Sum.inl) * hg.entry () v k y (u ∘ Sum.inr) := by
  let T := {e // b e = v}
  let fill (t : T → Bool) (e : E) := if h : b e = v then t ⟨e, h⟩ else false
  let z (e : T) := k e.1
  change (∑ t, hf.entry () v x (fill t) (u ∘ Sum.inl) * hg.entry () v (fill t) y (u ∘ Sum.inr)) = _
  rw [Fintype.sum_eq_single z]
  · have he (e) (h : b e = v) : fill z e = k e := by simp [fill, h, z]
    apply congrArg₂ (· * ·)
    · exact hf.local' _ _ _ _ _ _ _ _ (fun _ _ => rfl) he (fun _ _ => rfl)
    · exact hg.local' _ _ _ _ _ _ _ _ he (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    by_contra hn
    apply ht
    funext e
    have hh := hp (fill t) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) e.val e.property
    simpa only [fill, dif_pos e.property] using hh

theorem path_entry (D : ℕ → E → S) (n : ℕ) (v : S) (x y : E → Bool) (z : Fin n × E → Bool) :
    (Rule.path K D n).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, D i.val e = v →
        Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
          Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e then 1 else 0 := rfl

theorem path_head (D : ℕ → E → S) {n : ℕ} (v : S) (x y : E → Bool) (z : Fin (n + 1) × E → Bool)
    (hn : (Rule.path K D (n + 1)).entry () v x y z ≠ 0) (e : E) (he : D 0 e = v) :
    x e = z (0, e) := by
  rw [path_entry] at hn
  split at hn
  · rename_i h
    simpa [Fin.snoc] using h 0 e he
  · contradiction

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule
end

/-!
# Products of trivalent tables on named bits

Collect all factors with the same ordered triple of inputs by
pointwise multiplication. Over a finite field the resulting table
of coefficients has a cubic description length.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Classical Finset
variable (F J : Type) [Field F] [Fintype J]

abbrev Triple := Fin 3 → Option J
abbrev Tables := Triple J → (Fin 3 → Bool) → F
def readBit (x : J → Bool) (s : Option J) : Bool := s.elim false x

def evaluate (c : Tables F J) (x : J → Bool) := ∏ j, c j (readBit J x ∘ j)

def simple : Submonoid ((J → Bool) → F) where
  carrier := Set.range (evaluate F J)
  one_mem' := ⟨1, by ext; simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext; simp [evaluate, prod_mul_distrib]⟩

def tripleCost [Fintype F] := (Fintype.card J + 1) ^ 3 * 8 * Nat.clog 2 (Fintype.card F)

omit [Field F] in
theorem triple_bound [Fintype F] : Fintype.card (Tables F J) ≤ 2 ^ tripleCost F J := by
  simp only [Tables, Triple, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  unfold tripleCost
  rw [mul_comm _ (Nat.clog _ _), pow_mul (2 : ℕ), ← pow_mul]
  rw [mul_comm (2 ^ 3)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

variable {F J}

theorem one_table (j : Triple J) (g : (Fin 3 → Bool) → F) :
    (fun x => g (readBit J x ∘ j)) ∈ simple F J := by
  refine ⟨fun k z => if k = j then g z else 1, ?_⟩
  ext x
  simp [evaluate]

theorem local_table {I : Type} [Fintype I] (f : (J → Bool) → F) (a : I → Option J)
    (hb : Fintype.card I ≤ 3)
    (hf : ∀ x y, (∀ j, readBit J x (a j) = readBit J y (a j)) → f x = f y) :
    f ∈ simple F J := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let addr := Function.extend e a (fun _ => none)
  let pull (x : J → Bool) := readBit J x ∘ addr
  have he (x y : J → Bool) (h : pull x = pull y) : f x = f y := by
    apply hf
    intro i
    simpa only [pull, Function.comp_apply, addr, e.injective.extend_apply] using congrFun h (e i)
  let k (t : Fin 3 → Bool) := f (Function.invFun pull t)
  have h := one_table addr k
  convert h using 1
  funext x
  exact he _ _ (Function.invFun_eq ⟨x, rfl⟩).symm

theorem prod_simple {I : Type} (S : Finset I) (f : I → (J → Bool) → F)
    (hf : ∀ i ∈ S, f i ∈ simple F J) :
    (fun x => ∏ i ∈ S, f i x) ∈ simple F J := by
  convert (simple F J).prod_mem hf using 1
  ext
  exact (Finset.prod_apply ..).symm

theorem check_simple (a b : Option J) :
    (fun x => if readBit J x a = readBit J x b then (1 : F) else 0) ∈ simple F J :=
  one_table ![a, b, none] (fun t => if t 0 = t 1 then 1 else 0)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # A local description of a reset station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring
open scoped Classical
variable {F : Type} [Field F]

abbrev Addr (e : ℕ) := B e ⊕ B e
abbrev Control (S : Scheme F) (e : ℕ) := Bool × B S.k × (B S.e → Addr e)
abbrev Shape (S : Scheme F) (e : ℕ) := Fin (2 ^ e + 1) × (B e → Control S e) × Tables F (Addr e)
abbrev Recipe (S : Scheme F) (e : ℕ) := Shape S e × (B e → B S.ℓ)

variable {S : Scheme F} {e : ℕ}

def fetch {n u : ℕ} (x : B e → ℕ → Bool) (y : Fin n × Fin u → Bool) : Addr e → ℕ → Bool
  | .inl i, j => x i j
  | .inr i, j => if h : i.val < n ∧ j < u then y (⟨i, h.1⟩, ⟨j, h.2⟩) else false

def prior (o : B S.ℓ ≃ B S.ℓ) (c : Control S e) (t : B S.ℓ) (f : Addr e → ℕ → Bool) : F :=
  if c.1 then (S.decode (o.symm t)).value c.2.1 (fun i j => f (c.2.2 i) j.val) else 1

def run (o : B S.ℓ ≃ B S.ℓ) (u : ℕ) (r : Recipe S e) (x : B e → ℕ → Bool) : F :=
  ∑ y : Fin r.1.1.val × Fin u → Bool,
    (∏ i : B e, prior o (r.1.2.1 i) (r.2 i) (fetch x y)) *
      ∏ j : Fin u, evaluate F (Addr e) r.1.2.2 (fun i => fetch x y i j.val)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-!
# Canonical labels for reset tables

A recipe stores fixed-size controls and the old labels at their actual
bit lengths. Choosing the least label for a function makes the emitted
record independent of the recipe witnessing its length bound.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring
open scoped Classical

variable {F : Type} [Fintype F] (S : Scheme F) (e : ℕ)

def shapeWidth := e + 1 + 2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1)) + tripleCost F (Addr e)
def overhead := shapeWidth S e + 2 ^ e * Dense.used S.ℓ

private theorem card_addr : Fintype.card (Addr e) = 2 ^ (e + 1) := by
  simp only [Addr, B, Fintype.card_sum, Fintype.card_fin, pow_succ, mul_two]

omit [Fintype F] in
private theorem card_control : Fintype.card (Control S e) = 2 ^ (1 + S.k + 2 ^ S.e * (e + 1)) := by
  simp only [Control, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, card_addr, B, Fintype.card_fin]
  rw [← pow_mul, mul_comm (e + 1), pow_add, pow_add, pow_one, mul_assoc]

omit [Fintype F] in
private theorem card_controls : Fintype.card (B e → Control S e) = 2 ^ (2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1))) := by
  rw [Fintype.card_fun, card_control, ← pow_mul, mul_comm]
  simp only [B, Fintype.card_fin]

private theorem prod_bound (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (a b c : ℕ)
    (ha : Fintype.card A ≤ 2 ^ a) (hb : Fintype.card B ≤ 2 ^ b) (hc : Fintype.card C ≤ 2 ^ c) :
    Fintype.card (A × B × C) ≤ 2 ^ (a + b + c) := by
  rw [Fintype.card_prod, Fintype.card_prod, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)

private theorem tables_bound (J : Type) [Fintype J] (I : Fintype (Tables F J)) :
    @Fintype.card _ I ≤ 2 ^ tripleCost F J := by
  convert! triple_bound F J using 2

theorem shape_bound : Fintype.card (Shape S e) ≤ 2 ^ shapeWidth S e := by
  have hn : Fintype.card (Fin (2 ^ e + 1)) ≤ 2 ^ (e + 1) := by
    rw [Fintype.card_fin, pow_succ, mul_two]
    exact Nat.add_le_add_left (Nat.two_pow_pos _) _
  exact prod_bound _ _ _ _ _ _ hn (card_controls S e).le (tables_bound (Addr e) inferInstance)

private def shapeCode : Shape S e ↪ B (shapeWidth S e) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (shape_bound S e))

variable {S e}

def recipeCode (r : Recipe S e) := Dense.pack (shapeCode S e r.1, r.2)

private theorem recipeCode_inj : Function.Injective (recipeCode (S := S) (e := e)) := by
  intro r s h
  obtain ⟨ha, hb⟩ := Prod.mk.inj (Dense.injective h)
  exact Prod.ext ((shapeCode S e).injective ha) hb

theorem recipe_length (r : Recipe S e) :
    Dense.used (recipeCode r) ≤ overhead S e + Dense.cost r.2 := by
  simpa only [recipeCode, overhead, Dense.header, B, Fintype.card_fin] using
    Dense.length (shapeCode S e r.1, r.2)

variable [Field F] (o : B S.ℓ ≃ B S.ℓ) (u cap : ℕ)

def decoder (c : B cap) : (B e → ℕ → Bool) → F :=
  run o u (Function.invFun (recipeCode (S := S) (e := e)) c.val)

variable (target : (B e → ℕ → Bool) → F)

private def candidates := Finset.univ.filter (fun c : B cap => decoder o u cap c = target)

def canonical : B cap :=
  if h : (candidates o u cap target).Nonempty then (candidates o u cap target).min' h else 0

variable {o u cap target}

theorem canonical_spec (r : Recipe S e) (hr : run o u r = target)
    (hc : overhead S e + Dense.cost r.2 ≤ cap) :
    decoder o u cap (canonical o u cap target) = target ∧
      Dense.used (canonical o u cap target).val ≤ overhead S e + Dense.cost r.2 := by
  let c : B cap := ⟨recipeCode r, Dense.used_le.mp ((recipe_length r).trans hc)⟩
  let t := candidates o u cap target
  have ht : c ∈ t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change run o u (Function.invFun recipeCode (recipeCode r)) = target
    rw [Function.leftInverse_invFun recipeCode_inj r]
    exact hr
  have hn : t.Nonempty := ⟨c, ht⟩
  have he : canonical o u cap target = t.min' hn := dif_pos hn
  rw [he]
  refine ⟨(Finset.mem_filter.mp (t.min'_mem hn)).2, Dense.used_le.mpr ?_⟩
  exact lt_of_le_of_lt (t.min'_le c ht) (Dense.used_le.mp (recipe_length r))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-!
# Short tags for a contracted table

Keep the short pointer rows intact. Only the recursively generated
labels need variable-length packing. Unoccupied slots use the zero
tag and so consume no tag bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring
open scoped Classical
variable {F A T : Type} {m e l s d : ℕ}

namespace Dense

def split (c : (code m e l s d).obj) : B (code m e 0 s d).width × (B m → B l) :=
  ((code m e 0 s d).serial (c.1, fun i => ((c.2 i).1, 0, (c.2 i).2.2)), fun i => (c.2 i).2.1)

private theorem split_inj : Function.Injective (split (m := m) (e := e) (l := l) (s := s) (d := d)) := by
  intro x y h
  obtain ⟨a, b⟩ := Prod.mk.inj h
  obtain ⟨u, v⟩ := Prod.mk.inj ((code m e 0 s d).serial.injective a)
  refine Prod.ext u (funext fun i => ?_)
  have he := congrFun v i
  exact Prod.ext (Prod.mk.inj he).1 (Prod.ext (congrFun b i) (Prod.mk.inj (Prod.mk.inj he).2).2)

def index (c : (code m e l s d).obj) := pack (split c)

theorem index_inj : Function.Injective (index (m := m) (e := e) (l := l) (s := s) (d := d)) :=
  injective.comp split_inj

def overhead (m e l s d : ℕ) := (code m e 0 s d).width + 2 ^ m * used l

theorem index_length (c : (code m e l s d).obj) :
    used (index c) ≤ overhead m e l s d + ∑ i, used ((c.2 i).2.1).val := by
  simpa only [index, overhead, header, cost, split, B, Fintype.card_fin] using length (split c)

/-- Only tags below the chosen limit are requested. On other inputs
the computation may return a dummy value. -/
def encode (q : ℕ) (c : (code m e l s d).obj) : B q :=
  if h : index c < 2 ^ q then ⟨index c, h⟩ else 0

def unpack (q : ℕ) (v : B q) : (code m e l s d).obj :=
  Function.invFun index v.val

theorem encode_val {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    (encode q c).val = index c := by simp [encode, used_le.mp h]

theorem unpack_encode {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    unpack q (encode q c) = c := by
  rw [unpack, encode_val h]
  exact Function.leftInverse_invFun index_inj c

end Dense

namespace Packed
variable [Fintype A] (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

theorem index_length :
    Dense.used (Dense.index (p.encode g f)) ≤
      Dense.overhead m e l s d + ∑ i, Dense.used (p.tag i).val := by
  refine (Dense.index_length _).trans_eq (congrArg _ ?_)
  symm
  refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
  · intro j hj
    simp only [encode, Function.extend_apply' _ _ _ hj]
    exact Dense.used_zero
  · intro i
    rw [store]

theorem unpack_encode {q : ℕ} (h : Dense.overhead m e l s d + (∑ i, Dense.used (p.tag i).val) ≤ q) :
    Dense.unpack q (Dense.encode q (p.encode g f)) = p.encode g f :=
  Dense.unpack_encode ((p.index_length g f).trans h)

end Packed
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-!
# Local records for a wire-saving step

The decoder reads only the block record. Global names appear in the
host's common neighbor array. The vacant record has no arguments
and weight one, including in positive characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Post
open Coloring

/-- Length index, direction, attached flag, neighbor slot, peer slot. -/
abbrev field (d e ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.pair .bit (.pair .bit (.pair (.addr d) (.addr e))))

abbrev record (d e ℓ : ℕ) (Y : Format) : Format :=
  .pair .bit (.pair (.vec e (field d e ℓ)) Y)

theorem width_record (d e ℓ : ℕ) (Y : Format) :
    (record d e ℓ Y).width = 1 + (2 ^ e * (ℓ + (1 + (1 + (d + e)))) + Y.width) := by
  simp [record, field]

variable {F : Type} [Field F] {m d h e l s ℓ a : ℕ} {Y : Format}

abbrev unused : (field d e ℓ).obj := (0, false, false, 0, 0)

def vacant : (record d e ℓ Y).obj := (false, fun _ => unused, Y.serial.symm 0)

def pattern (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (r : (record d e ℓ Y).obj) : Pattern F d 0 e where
  width _ t := M.length (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then M.decode (fun t => M.length (r.2.1 t).1) (unpack r.2.2) (fun i => x i.1 i.2) else 1

abbrev scheme (m d h e : ℕ) (Y : Format) (M : Menu F l s ℓ)
    (unpack : Y.obj → (code a e l s ℓ).obj) : Scheme F :=
  ⟨m, d, h, 0, e, (record d e ℓ Y).width, pattern M unpack ∘ (record d e ℓ Y).serial.symm⟩

def write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj) :
    (scheme m d h e Y M unpack).format.obj :=
  fun v => (nav v, (record d e ℓ Y).serial ∘ R v)

theorem read_write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj)
    (v : (scheme m d h e Y M unpack).Vtx) :
    (scheme m d h e Y M unpack).pattern (write M unpack nav R) v = pattern M unpack (R v.1 v.2.1) :=
  congrArg (pattern M unpack) ((record d e ℓ Y).serial.symm_apply_apply (R v.1 v.2.1))

theorem table_eq (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (out : (scheme m d h e Y M unpack).format.obj)
    (v : (scheme m d h e Y M unpack).Vtx) (r : (record d e ℓ Y).obj)
    (hr : (scheme m d h e Y M unpack).pattern out v = pattern M unpack r)
    (x : (scheme m d h e Y M unpack).LocalPin out v → Bool) :
    (scheme m d h e Y M unpack).table out v x = if r.1 then
      M.decode (fun t => (scheme m d h e Y M unpack).width out (v, t)) (unpack r.2.2) x else 1 := by
  have eq (P : Pattern F d 0 e) (he : P = pattern M unpack r) (j : B 0)
      (x : Positions (P.width j) → Bool) :
      P.value j (fun s i => x ⟨s, i⟩) =
        if r.1 then M.decode (P.width j) (unpack r.2.2) x else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Post
end

/-!
# Putting the long part of an occurrence label at the high end

A fixed bijection translates between the physical serialization and
the ordering used to measure label lengths. The same ordering is
used when an old station becomes an atom at the next stage.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring
open scoped Classical

namespace Dense

def concat (h l : ℕ) : B h × B l ≃ B (h + l) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 h l).symm)

theorem concat_length {h l : ℕ} (a : B h) (b : B l) :
    used (concat h l (a, b)).val ≤ used a.val + l := by
  rw [used_le, pow_add 2 (used a.val) l]
  change b.val + 2 ^ l * a.val < _
  calc
    _ < 2 ^ l + 2 ^ l * a.val := Nat.add_lt_add_right b.isLt _
    _ = (a.val + 1) * 2 ^ l := by rw [add_mul, one_mul, mul_comm a.val, add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (used_le.mp le_rfl)

end Dense

namespace Post

abbrev headerFmt (d e n : ℕ) := Format.pair .bit (.vec e (field d e n))
abbrev width (d e n l : ℕ) := (record d e n (.addr l)).width

private theorem width_eq (d e n l : ℕ) : l + (headerFmt d e n).width = width d e n l := by
  simp only [width, headerFmt, record, Format.width_pair, Format.width_addr]
  omega

def order (d e n l : ℕ) : B (width d e n l) ≃ B (width d e n l) :=
  (record d e n (.addr l)).serial.symm |>.trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr (headerFmt d e n).serial).trans
      ((Dense.concat _ _).trans (finCongr (congrArg (2^·) (width_eq d e n l)))))))

theorem order_length {d e n l : ℕ} (c : (record d e n (.addr l)).obj) :
    Dense.used (order d e n l ((record d e n (.addr l)).serial c)).val ≤
      Dense.used c.2.2.val + (headerFmt d e n).width := by
  simp only [order, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Dense.concat_length c.2.2 ((headerFmt d e n).serial (c.1, c.2.1))

end Post

namespace Kind
variable {F : Type} [Field F] (S : Scheme F) (P : Packing.Gadget F) (c : ℕ)

abbrev Small := B S.k ⊕ Role P ⊕ B c

def width := Dense.used (Fintype.card (Small S P c))

private def tags : Small S P c ↪ B (width S P c) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (le_of_lt (Dense.used_le.mp le_rfl)))

variable (o : B S.ℓ ≃ B S.ℓ)

private def parts : Kind S P c → B S.ℓ × Small S P c
  | .inl x => (o x.1, .inl x.2)
  | .inr x => (0, .inr x)

private theorem parts_inj : Function.Injective (parts S P c o) := by
  rintro (⟨x, i⟩|x) (⟨y, j⟩|y) h <;> simp [parts] at h ⊢ <;> exact h

def names : Kind S P c ↪ B (S.ℓ + width S P c) :=
  (⟨parts S P c o, parts_inj S P c o⟩ : Kind S P c ↪ _).trans
    (((Function.Embedding.refl _).prodMap (tags S P c)).trans (Dense.concat _ _).toEmbedding)

def carried (j : Kind S P c) := Dense.used (parts S P c o j).1.val

theorem names_length (j : Kind S P c) :
    Dense.used (names S P c o j).val ≤ carried S P c o j + width S P c :=
  Dense.concat_length _ _

@[simp] theorem carried_old (x : B S.ℓ) (i : B S.k) :
    carried S P c o (.inl (x, i)) = Dense.used (o x).val := rfl

@[simp] theorem carried_new (i : Role P ⊕ B c) : carried S P c o (.inr i) = 0 :=
  Dense.used_zero

end Kind

namespace Post

variable {F A T : Type} [Field F] [Fintype A]
    {m e d s n c : ℕ} (S : Scheme F) (P : Packing.Gadget F) (o : B S.ℓ ≃ B S.ℓ)
    (p : Packed A T e (S.ℓ + Kind.width S P c) s n)
    (g : A ↪ B m) (f : T ↪ B e)

/-- Header cost includes role names, widths and pointers. It depends
on the previous label bound only through its logarithm. -/
def bookkeeping (m e s n old role : ℕ) :=
  Dense.overhead m e (old + role) s n + 2 ^ m * role

theorem packed_length (t : A → Kind S P c) (ht : p.tag = Kind.names S P c o ∘ t) :
    Dense.used (Dense.index (p.encode g f)) ≤
      bookkeeping m e s n S.ℓ (Kind.width S P c) + ∑ i, Kind.carried S P c o (t i) := by
  refine (p.index_length g f).trans ?_
  have ha : Fintype.card A ≤ 2 ^ m := by simpa using Fintype.card_le_of_injective g g.injective
  have h : (∑ i, Dense.used (p.tag i).val) ≤ ∑ i, (Kind.carried S P c o (t i) + Kind.width S P c) := by
    rw [ht]
    exact Finset.sum_le_sum fun i _ => Kind.names_length S P c o (t i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
  have h' := Nat.mul_le_mul_right (Kind.width S P c) ha
  unfold bookkeeping
  omega

/-- The receipt need only retain the effective lengths of its
ancestors. In particular the maximum old length is not multiplied
by the number of candidate ports or atoms. -/
theorem stored_length {l bound : ℕ} (t : A → Kind S P c)
    (ht : p.tag = Kind.names S P c o ∘ t)
    (hb : (∑ i, Kind.carried S P c o (t i)) ≤ bound)
    (hl : bookkeeping m e s n S.ℓ (Kind.width S P c) + bound ≤ l)
    (v : (record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode g f)) :
    Dense.unpack l v.2.2 = p.encode g f ∧
    Dense.used (order d e n l ((record d e n (.addr l)).serial v)).val ≤
      (headerFmt d e n).width + bookkeeping m e s n S.ℓ (Kind.width S P c) + bound := by
  have h := (packed_length S P o p g f t ht).trans (Nat.add_le_add_left hb _)
  refine ⟨by rw [hv]; exact Dense.unpack_encode (h.trans hl), ?_⟩
  have he := order_length v
  rw [hv, Dense.encode_val (h.trans hl)] at he
  omega

end Post
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-! # Decoding the emitted span records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

local notation "U" => Post.scheme m' d h' e Y M u
local notation "Face'" => Face g m P i p
local notation "Host" => endHost (p := p) (q := q)

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

def header (A : Allocation P G g m i p q U) (size : Face' → B ℓ) : Face' → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) =>
    (size (.inr (b, t)), t, true, A.index (Host b t) (Host b (!t)), A.unitSeat b (!t))

variable {nav : B m' → B d → B m'} {R : B m' → B h' → (Post.record d e ℓ Y).obj}
  {size : Face g m P i p → B ℓ}

local notation "out" => Post.write M u nav R

/-- The active record fields are indexed only by the local seats.
Unused argument seats have zero length and no peer. -/
structure Emitted (A : Allocation P G g m i p q U) (size : Face' → B ℓ) (nav : B m' → B d → B m')
    (R : B m' → B h' → (Post.record d e ℓ Y).obj) : Prop where
  zero : M.length 0 = 0
  length : ∀ j, M.length (size j) = visibleWidth g m P i p z j
  active : ∀ v, (R (A.vertex v).1 (A.vertex v).2.1).1 = true
  vacant : ∀ v : (U).Vtx, v ∉ Set.range A.vertex → (R v.1 v.2.1).1 = false
  used : ∀ j : Face', let t : (U).Span := A.span j
    (R t.1.1 t.1.2.1).2.1 t.2 = A.header size j
  idle : ∀ t : (U).Span, t ∉ Set.range A.span → (R t.1.1 t.1.2.1).2.1 t.2 = Post.unused
  hop : ∀ (b : g.Survivors m P i) t, let v := Host b t
    let w := Host b (!t)
    nav (A.host v) (A.index v w) = A.host w

namespace Emitted
variable {A} (H : A.Emitted size nav R)

include H in
theorem lengths : A.Lengths out where
  used j := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.used j]
    rcases j with j|⟨b, t⟩ <;> exact H.length _
  idle t ht := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.idle t ht]
    exact H.zero

include H in
theorem exposed_direction (j : p.BorderSpan) :
    (U).direction out (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, Post.read_write]
  change ((R _ _).2.1 _).2.1 = _
  rw [H.used]
  rfl

theorem agrees (hz : 0 < z)
    (hs : ∀ v t, M.decode (fun a => (U).width out (A.vertex v, a))
        (u (R (A.vertex v).1 (A.vertex v).2.1).2.2) t =
      Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin H.lengths hz v)) :
    A.Agrees H.lengths hz where
  sample v t := by
    rw [Post.table_eq M u out _ _ (Post.read_write _ _ _ _ _), H.active]
    exact hs v t
  vacant v hv t := by
    rw [Post.table_eq M u out _ _ (Post.read_write _ _ _ _ _), H.vacant v hv]
    rfl
  outside j := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.idle t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, Post.read_write]
    simp only [Post.pattern, H.used, header]
  link b t := by
    dsimp only
    rw [Post.read_write]
    simp only [Post.pattern, H.used, header, ↓reduceIte]
  nav b t := H.hop b t

/-- Every original exterior offset retains its span length and orientation. -/
theorem boundary (hz : 0 < z) (hA : A.Agrees H.lengths hz) (t : slots x ⊕ slots y) :
    let p' := A.presentation H.lengths hz hA
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := p'.toSeating.ends (boundaryEnd _ t)
    (U).width out b'.1 = S.width r b.1 ∧ (U).direction out b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.border_pin, A.exposed_pin]
  exact ⟨H.lengths.used (.inl j.1), H.exposed_direction j.1, rfl⟩

theorem floor (hz : 0 < z) (hA : A.Agrees H.lengths hz) {w : ℕ}
    (hw : ∀ b, w ≤ p.borderWidth b) :
    ∀ b, w ≤ (A.presentation H.lengths hz hA).borderWidth b := by
  let p' := A.presentation H.lengths hz hA
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.exteriorBits.surjective (p'.exteriorBits j)
  have h := (H.boundary hz hA (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.border_pin] at h
  exact (hw _).trans_eq h.symm

end Emitted
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end

/-! # Constructing the visible span records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

local notation "U" => Post.scheme m' d h' e Y M u
local notation "Face'" => Face g m P i p
local notation "Host" => endHost (p := p) (q := q)

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

variable (size : Face g m P i p → B ℓ) (data : Site G.V h → Y.obj)

def fields (v : Site G.V h) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Site G.V h) : (Post.record d e ℓ Y).obj :=
  (true, A.fields size v, data v)

def records (x : B m') (y : B h') : (Post.record d e ℓ Y).obj :=
  Function.extend A.vertex (A.localRecord size data) (fun _ => Post.vacant) (x, y, 0)

theorem record_at (v : Site G.V h) :
    A.records size data (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size data v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : (U).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size data v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

variable (nav : B m' → B d → B m')

theorem emitted (h₀ : M.length 0 = 0) (hsize : ∀ j, M.length (size j) = visibleWidth g m P i p z j)
    (hop : ∀ (b : g.Survivors m P i) t, nav (A.host (Host b t))
      (A.index (Host b t) (Host b (!t))) = A.host (Host b (!t))) :
    A.Emitted size nav (A.records size data) where
  zero := h₀
  length := hsize
  active v := by rw [record_at]; rfl
  vacant v hv := by rw [record_vacant _ _ _ _ hv]; rfl
  used j := by
    let v := whereAt g m P G.units i p j
    change (A.records size data (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
    rw [record_at]
    let e : Visible g m P G.units i p v := ⟨j, rfl⟩
    change A.fields size v (A.seat v e) = A.header size e.val
    rw [fields, (A.seat v).injective.extend_apply]
  idle t ht := by
    rcases t with ⟨v, j⟩
    by_cases hv : v ∈ Set.range A.vertex
    · obtain ⟨w, rfl⟩ := hv
      rw [record_at]
      have hn : j ∉ Set.range (A.seat w) := by
        rintro ⟨e, rfl⟩
        exact ht ⟨e.val, Prod.ext (congrArg A.vertex e.property) (A.slot_eq w e)⟩
      change A.fields size w j = _
      rw [fields, Function.extend_apply' _ _ _ hn]
    · rw [record_vacant _ _ _ _ hv]
      rfl
  hop := hop

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Radius -/

/-! # Bounding the number of hidden spans by earlier incidences -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Finset Packing
open scoped Classical

private theorem loops {E V : Type} [Fintype E] (f : E → V × V) (v : V) :
    Fintype.card {e // f e = (v, v)} ≤ degree f v := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
  apply sum_le_sum
  intro e _
  by_cases he : f e = (v, v) <;> simp [he, arityCost]

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  (v : Site G.V h)

private theorem degree_ends :
    degree (ends g m P i) v = 2 * degree (g.oldContact m (g.layout m P i)) v +
      degree (g.contact (b := P.b) (f := g.profile m i) m (g.layout m P i)) v := by
  let f := g.oldContact m (g.layout m P i)
  rw [degree_sum, degree_sum, degree_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← add_assoc, ← sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  change arityCost v ((f j).1, (f j).1) + arityCost v ((f j).2, (f j).2) = 2 * arityCost v (f j)
  simp only [arityCost]
  omega

theorem hidden_bound (hB : 0 ≤ B) :
    Fintype.card (Hidden g m P i v) * (z : ℝ) ≤ 10 * (near G.C Δ v).card * ((2 : ℝ) ^ k * B) := by
  let col := g.layout m P i
  let n := degree (g.oldContact m col) v
  have hi : Fintype.card (Hidden g m P i v) ≤ 10 * P.b * n := calc
    _ ≤ degree (ends g m P i) v := by convert! loops (ends g m P i) v using 2
    _ = _ := degree_ends P G g m i v
    _ ≤ 2 * n + 8 * P.b * n := Nat.add_le_add_left
      (g.contact_degree m P.b (g.profile m i) (fun e => P.cost _ (i e).2.property) col v) _
    _ ≤ _ := by
      have ht := Nat.le_mul_of_pos_left n P.pos
      rw [mul_assoc 8, mul_assoc 10]
      omega
  let f (p : G.V × Cell h) := g.route m col p.1 p.2
  have hn : (n : ℝ) * (P.b * z : ℕ) ≤ (near G.C Δ v).card * ((2 : ℝ) ^ k * B) := by
    refine le_trans ?_ (g.route_load m G.cs G.sub G.edge G.load_nonneg hB col v)
    change degree (fun e => Prod.map f f (G.pair e)) v * ((P.b * z : ℕ) : ℝ) ≤ _
    rw [degree_map, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro p _
    by_cases he : g.route m col p.1 p.2 = v
    · simp only [f, if_pos he]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    · simp [f, he]
  calc
    _ ≤ ((10 * P.b * n : ℕ) : ℝ) * z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
    _ = 10 * ((n : ℝ) * (P.b * z : ℕ)) := by push_cast; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by norm_num)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-!
# Packing the active factors of a contracted station

Each argument names a whole visible or hidden span. Empty and
unused arguments need no pointer. The arbitrary enumerations of
atoms and hidden spans do not affect the decoded value.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Packing
open scoped Classical

theorem menu_read {F L : Type} [Field F] {s l d : ℕ} (a : L → Atom F)
    (names : L ↪ B l) (index : ∀ i, (a i).Span ↪ B s) (len : B d → ℕ)
    (i : L) (x : Positions ((menu a names index len).width (names i)) → Bool) :
    (menu a names index len).value (names i) x = (a i).weight
      (fun j t => x ⟨index i j, t.cast (menu_width a names index len i j).symm⟩) := by
  let u j k := if h : k < (menu a names index len).width (names i) j then x ⟨j, ⟨k, h⟩⟩ else false
  have h := menu_value a names index len i u
  have he : (fun j => u j.1 j.2.val) = x := by
    funext j
    simp [u, j.2.isLt]
  rw [he] at h
  refine h.trans (congrArg _ (funext fun j => funext fun t => ?_))
  have hu : t.val < (menu a names index len).width (names i) (index i j) := by
    rw [menu_width]
    exact t.isLt
  exact dif_pos hu

namespace Subround

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram) (hz : 0 < z)
  (v : Site G.V h)

abbrev Receipt := ↥(G.receipts g m (g.layout m P i) v)

structure Bundle (c : ℕ) where
  label : Receipt P G g m i v → Kind S P c
  arg (t : Receipt P G g m i v) :
    AtomMap g m P G.units hz i p v (kind S P z hz (label t)) t.val

variable {P G g m i p hz v}
local notation "J" => Receipt P G g m i v
local notation "H" => Hidden g m P i v
local notation "V" => Visible g m P G.units i p v
local notation "W" => PortMap.Port g m P G.units i p v
local notation "Q" => cluster g m P G.units hz i

theorem anchor_eq (t : G.Atom g m) : G.anchor g m (g.layout m P i) t = (Q).owner t := by
  rcases t with a | (b | c) <;> rfl

def includeAtom (hz : 0 < z) : J ↪ {u // (cluster g m P G.units hz i).owner u = v} where
  toFun t := ⟨t.val, (anchor_eq _).symm.trans (Finset.mem_filter.mp t.2).2.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

theorem idle_atoms
    (neutral : ∀ u, G.diagram.arity u = 0 → ∀ x, Transcript.sample (G.diagram.table u) x = 1)
    (t : {u // (Q).owner u = v}) (ht : t ∉ Set.range (includeAtom hz)) (w : Bit Q → Bool) :
    factor Q t.val w = 1 := by
  have hn : ¬ G.live g m t.val := by
    intro h
    have he : t.val ∈ G.receipts g m (g.layout m P i) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (anchor_eq _).trans t.property⟩
    exact ht ⟨⟨_, he⟩, rfl⟩
  rcases t with ⟨u | (e | r), _⟩
  · rw [old_factor]
    exact neutral u (Nat.eq_zero_of_not_pos hn) _
  · exact (hn trivial).elim
  · exact unpaired_idle g m P G.units hz i w r (fun e h => hn ⟨e, .inl h⟩) (fun e h => hn ⟨e, .inr h⟩)

namespace Bundle
variable {c e l s d : ℕ} (b : Bundle P G g m i p hz v c)
  (names : Kind S P c ↪ B l) (index : ∀ a : Kind S P c, (kind S P z hz a).Span ↪ B s)
  (seat : Visible g m P G.units i p v ↪ B e) (size : Hidden g m P i v → B d)

def ptr (t : J) : B s → B e ⊕ H :=
  Function.extend (index (b.label t))
    (fun j => if h : 0 < (kind S P z hz (b.label t)).width j then
      ((b.arg t).slot j h).map seat id else .inl 0) (fun _ => .inl 0)

def packed : Packed J H e l s d where
  tag t := names (b.label t)
  width := size
  ptr t j := (b.ptr index seat t j, 0)

theorem ptr_at (t : J) (j : (kind S P z hz (b.label t)).Span) (h : 0 < (kind S P z hz (b.label t)).width j) :
    b.ptr index seat t (index (b.label t) j) = ((b.arg t).slot j h).map seat id := by
  rw [ptr, (index _).injective.extend_apply, dif_pos h]

variable (len : B d → ℕ) (w : B e → ℕ) (h₀ : len 0 = 0)
    (hi : ∀ q : Hidden g m P i v, len (size q) = segmentWidth g m P i z q.val)
    (ho : ∀ q : Visible g m P G.units i p v, w (seat q) = visibleWidth g m P i p z q.val)
local notation "pack" => b.packed names index seat size
local notation "M" => menu (kind S P z hz) names index len

include hi ho in
theorem capacity (q : W) :
    (pack).cap M w (q.map seat id, 0) = PortMap.width g m P G.units i p v q := by
  cases q with
  | inl q => exact ho q
  | inr q => exact hi q

include h₀ hi ho in
theorem fits : (pack).Fits M w := by
  intro t j a
  have ha := a.isLt
  change a.val < (M).width (names (b.label t)) j at ha
  have hj : j ∈ Set.range (index (b.label t)) := by
    by_contra h
    have h' := menu_empty (kind S P z hz) names index len (b.label t) j h
    omega
  obtain ⟨q, rfl⟩ := hj
  have hq := menu_width (kind S P z hz) names index len (b.label t) q
  have hp : 0 < (kind S P z hz (b.label t)).width q := by omega
  change len 0 + a.val < (pack).cap M w (b.ptr index seat t _, 0)
  rw [h₀, zero_add, ptr_at _ _ _ _ _ hp, capacity _ _ _ _ _ _ _ hi ho, (b.arg t).size]
  exact ha.trans_eq hq

end Bundle
end Subround
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-!
# Accounting for old histories

There is at most one old station at an occurrence. Each next
contraction receives a disjoint set of the old labels, even if
many of its local pointers refer to the same label.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u) {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)
  (col : Bool) (w : Site G.V h)

theorem receipts_live (a : G.Atom g m) (h : a ∈ G.receipts g m col w) : G.live g m a :=
  (mem_filter.mp h).2.1

def previous (cost : G.V × Cell h → ℝ) : G.Atom g m → ℝ :=
  Sum.elim (cost ∘ G.units.place) (fun _ => 0)

theorem carried_size (one : Function.Injective G.units.place)
    (cost : G.V × Cell h → ℝ) (hc : ∀ t, 0 ≤ cost t)
    (sizes : ↥(G.receipts g m col w) → ℕ)
    (hsizes : ∀ i : ↥(G.receipts g m col w), (sizes i : ℝ) ≤ G.previous g m cost i) :
    (∑ i, sizes i : ℕ) ≤ push (fun t => g.route m col t.1 t.2) cost w := by
  let f (t : G.V × Cell h) := if g.route m col t.1 t.2 = w then cost t else 0
  have hf (t) : 0 ≤ f t := by unfold f; split <;> first | exact hc t | exact le_rfl
  have he (i : ↥(G.receipts g m col w)) : G.previous g m cost i = G.previous g m f i := by
    obtain ⟨a, h⟩ := i
    have hw := (mem_filter.mp h).2.2
    cases a with
    | inl v =>
      change cost _ = if _ then cost _ else 0
      exact (if_pos hw).symm
    | inr q => rfl
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i : ↥(G.receipts g m col w), G.previous g m f i :=
      sum_le_sum fun i _ => (hsizes i).trans_eq (he i)
    _ ≤ ∑ i, G.previous g m f i := by
      rw [sum_coe_sort]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      rintro (v|j) _ _
      · exact hf _
      · exact le_rfl
    _ = ∑ i, f (G.units.place i) := by
      rw [Fintype.sum_sum_type]
      simp only [previous, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, sum_const_zero, add_zero]
    _ ≤ _ := by
      let e : G.diagram.V ↪ G.V × Cell h := ⟨_, one⟩
      have hh : push (fun t => g.route m col t.1 t.2) cost w = ∑ t, f t := by
        apply sum_congr rfl
        intro i _
        unfold f; congr
      rw [hh]
      change (∑ i, f (e i)) ≤ ∑ t, f t
      rw [← sum_map univ e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-! # Correctness of the packed local history -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Bundle
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram} {hz : 0 < z}
  {v : Site G.V h}
  {c e l s d : ℕ} (b : Bundle P G g m i p hz v c)
  (names : Kind S P c ↪ B l) (index : ∀ a : Kind S P c, (kind S P z hz a).Span ↪ B s)
  (seat : Visible g m P G.units i p v ↪ B e) (size : Hidden g m P i v → B d)
  (len : B d → ℕ) (w : B e → ℕ) (h₀ : len 0 = 0)
  (hi : ∀ q : Hidden g m P i v, len (size q) = segmentWidth g m P i z q.val)
  (ho : ∀ q : Visible g m P G.units i p v, w (seat q) = visibleWidth g m P i p z q.val)
  (p' : (g.contract m P G.units hz i).Port v ≃ Positions w)
  (hp : ∀ j : Visible g m P G.units i p v, ∀ t : Fin (visibleWidth g m P i p z j.val),
    p' (visibleBits g m P G.units hz i p v ⟨j, t⟩) = ⟨seat j, t.cast (ho j).symm⟩)

local notation "pack" => b.packed names index seat size
local notation "M" => menu (kind S P z hz) names index len
local notation "Q" => cluster g m P G.units hz i

local notation "N" => g.contract m P G.units hz i

private def inner : (pack).Inner M ≃ (Q).hidden v :=
  (Equiv.sigmaCongrRight (fun j => finCongr (hi j))).trans (hiddenBits g m P G.units hz i v)

include hp in
private theorem resolve (q : PortMap.Port g m P G.units i p v)
    (t : Fin (PortMap.width g m P G.units i p v q))
    (r : (B e ⊕ Hidden g m P i v) × B d) (he : r = (q.map seat id, 0))
    (a : Fin ((pack).cap M w r)) (ha : a.val = t.val) :
    Sum.map (fun u => named N v (p'.symm u))
      (fun j => (⟨v, b.inner names index seat size len hi j⟩ : Σ u, (Q).hidden u)) ((pack).resolve M w r a) =
        PortMap.bit g m P G.units i p v hz q t := by
  subst r
  cases q with
  | inl q =>
    have e : p' (visibleBits g m P G.units hz i p v ⟨q, t⟩) = ⟨seat q, a⟩ :=
      (hp q t).trans (congrArg (fun s : Fin (w (seat q)) => (⟨seat q, s⟩ : Positions w)) (Fin.ext ha.symm))
    change Sum.inl (named _ _ (p'.symm ⟨seat q, a⟩)) = _
    rw [← e, Equiv.symm_apply_apply, visible_pin]
    rfl
  | inr q =>
    have eq : (finCongr (hi q)) a = t := Fin.ext ha
    change Sum.inr (⟨v, hiddenBits g m P G.units hz i v ⟨q, (finCongr (hi q)) a⟩⟩ : Σ u, (Q).hidden u) = _
    rw [eq]
    rfl

variable (neutral : ∀ u, G.diagram.arity u = 0 → ∀ x, Transcript.sample (G.diagram.table u) x = 1)

include hp h₀ hi ho neutral in
theorem decode {t : ℕ} (atoms : Receipt P G g m i v ↪ B t) (hidden : Hidden g m P i v ↪ B e)
    (x : Positions w → Bool) :
    (M).decode w ((pack).encode atoms hidden) x =
      Transcript.sample ((g.contract m P G.units hz i).table v) (x ∘ p') := by
  have ht := b.fits names index seat size len w h₀ hi ho
  rw [Packed.decode _ _ _ _ _ h₀ ht]
  let _ : Fintype ((before g m P G.units hz i).Between (Sum.elim (g.assign m P G.units i) (g.locate m (g.layout m P i)))) := (N).fe
  refine Traces.correct (C := Q) (out := p') ?_ x
  refine ⟨includeAtom hz, b.inner names index seat size len hi, ?_, fun t ht w => idle_atoms neutral t ht w⟩
  intro j y
  let Y := (pack).history M w ht
  let e := b.inner names index seat size len hi
  let k := y ∘ embed Q Y v p' e ∘ Y.read j
  change (M).value (names (b.label j)) k = _
  refine (menu_read (kind S P z hz) names index len (b.label j) k).trans ?_
  refine Eq.trans ?_ ((b.arg j).value y)
  refine congrArg _ (funext fun u => funext fun t => ?_)
  let q := (b.arg j).slot u (Nat.zero_lt_of_lt t.isLt)
  let a := index (b.label j) u
  let r := (pack).ptr j a
  have hr : r = (q.map seat id, 0) := by
    change (b.ptr index seat j a, 0) = _
    rw [show a = index (b.label j) u from rfl, b.ptr_at index seat j u (Nat.zero_lt_of_lt t.isLt)]
  let t' : Fin ((M).width (names (b.label j)) a) :=
    t.cast (menu_width _ names index len _ u).symm
  let n : Fin ((pack).cap M w r) := ⟨_, ht j a t'⟩
  have hn : n.val = t.val := by change len 0 + t.val = _; rw [h₀, zero_add]
  exact congrArg y (b.resolve names index seat size len w hi ho p' hp q
    (t.cast ((b.arg j).size u _).symm) r hr n hn)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Bundle
end

/-!
# Compact local numbering for contraction histories

Rank each key within the finite set of keys actually present, using the
fixed order of their encodings. Only the resulting rank is stored. Neither
the enumeration of the objects nor the proof of the size bound affects it.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet History.Subround Finset
open scoped Classical

variable {A A' K : Type} [Fintype A] [Fintype A'] [Encodable K] {H : ℕ}

def index (s : Finset K) (x : K) : ℕ :=
  (s.filter fun y => Encodable.encode y < Encodable.encode x).card

private theorem index_lt (s : Finset K) (x : K) (hx : x ∈ s) : index s x < s.card := by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun he => by
    have := congrArg (x ∈ ·) he
    simp [hx] at this⟩

private theorem index_strict (s : Finset K) (x y : K) (hx : x ∈ s)
    (he : Encodable.encode x < Encodable.encode y) : index s x < index s y := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, h.trans he⟩
  · intro h
    have hh := congrArg (x ∈ ·) h
    simp [hx, he] at hh

def compact (key : A ↪ K) (bound : Fintype.card A ≤ 2 ^ H) : A ↪ B H where
  toFun x := ⟨index (univ.map key) (key x),
    (index_lt _ _ (mem_map_of_mem key (mem_univ x))).trans_le (by simpa using bound)⟩
  inj' x y he := by
    have h := congrArg Fin.val he
    rcases lt_trichotomy (Encodable.encode (key x)) (Encodable.encode (key y)) with hr | hr | hr
    · exact ((index_strict _ _ _ (mem_map_of_mem key (mem_univ x)) hr).ne h).elim
    · exact key.injective (Encodable.encode_injective hr)
    · exact ((index_strict _ _ _ (mem_map_of_mem key (mem_univ y)) hr).ne h.symm).elim

theorem compact_eq {f : A ↪ K} {g : A' ↪ K}
    {hf : Fintype.card A ≤ 2 ^ H} {hg : Fintype.card A' ≤ 2 ^ H}
    (hs : univ.map f = univ.map g) {x : A} {y : A'} (he : f x = g y) :
    compact f hf x = compact g hg y := by
  apply Fin.ext
  exact congrArg₂ index hs he

theorem compact_relabel (e : A ≃ A') {f : A ↪ K} {g : A' ↪ K}
    {hf : Fintype.card A ≤ 2 ^ H} {hg : Fintype.card A' ≤ 2 ^ H}
    (he : ∀ x, f x = g (e x)) (x : A) :
    compact f hf x = compact g hg (e x) := by
  refine compact_eq ?_ (he x)
  ext q
  simp only [mem_map, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, (he i).symm.trans hi⟩,
    fun ⟨i, hi⟩ => ⟨e.symm i, by rw [he, e.apply_symm_apply, hi]⟩⟩

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d w : ℕ}

structure Budget (P : Gadget F) (G : HostNet F L h (P.b * z)) (Δ k : ℕ) (B' : ℝ) (H : ℕ) : Prop where
  pos : 0 < z
  nonneg : 0 ≤ B'
  core : 0 < Δ
  deg : ∀ v, (G.C v).card ≤ Δ
  bound : (10 : ℝ) * (4 * Δ) ^ 300 * 2 ^ k * B' ≤ 2 ^ H * z

variable {P : Gadget F} {G : HostNet F L h (P.b * z)} {Δ D k : ℕ} {B' : ℝ}

omit [Fintype T] in
private theorem Budget.fit (b : Budget P G Δ k B' H) (v : Site G.V h) (n : ℕ) {c : ℝ}
    (hc : c ≤ 10) (hn : n * (z : ℝ) ≤ c * (near G.C Δ v).card * ((2 : ℝ) ^ k * B')) : n ≤ 2 ^ H := by
  have ha : ((near G.C Δ v).card : ℝ) ≤ (4 * Δ) ^ 300 := by
    exact_mod_cast near_card G.C Δ b.core b.deg v
  have hs : n * (z : ℝ) ≤ 2 ^ H * z := calc
    _ ≤ _ := hn
    _ ≤ 10 * (4 * Δ) ^ 300 * ((2 : ℝ) ^ k * B') := mul_le_mul_of_nonneg_right
      (mul_le_mul hc ha (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by positivity) b.nonneg)
    _ ≤ _ := by simpa only [mul_assoc] using b.bound
  exact_mod_cast le_of_mul_le_mul_right hs (Nat.cast_pos.mpr b.pos)

variable (q : Navigation G d w) (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)

def atoms (b : Budget P G Δ k B' H) (contacts : ∀ t, P.b * z ≤ G.tetherLoad (G.far t))
    (v : Site G.V h) : ↥(G.receipts g m (g.layout m P i) v) ↪ B H :=
  compact (q.atomNames g m (g.layout m P i) v) (by
    rw [Fintype.card_coe]
    refine b.fit v _ (by norm_num : (8 : ℝ) ≤ 10) (le_trans ?_
      (G.receipts_bound g m contacts q.one b.nonneg (g.layout m P i) v))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ P.pos))
      (Nat.cast_nonneg _))

def hidden (b : Budget P G Δ k B' H) (v : Site G.V h) : Hidden g m P i v ↪ B H :=
  compact (q.hiddenNames g m P i v) (b.fit v _ le_rfl (hidden_bound P G g m i v b.nonneg))

variable {S : Scheme F} {r : S.format.obj}

def visible (q : Navigation G d S.e) (p : S.Presentation r G.diagram)
    (b : Budget P G Δ k B' H) (floor : ∀ t, z ≤ p.borderWidth t)
    (v : Site G.V h) : Visible g m P G.units i p v ↪ B H :=
  compact (visibleNames P G g m i p v q)
    (b.fit v _ (by norm_num : (9 : ℝ) ≤ 10) (visible_bound P G g m i p v b.pos b.nonneg floor))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

/-! # Span links at a live station of the previous presentation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing History History.Subround
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matching (g.ends (G.regroup a ha).src (G.regroup a ha).ix)
    (g.ends (G.regroup a ha).dst (G.regroup a ha).ix) (G.regroup a ha).ix)
  (i : g.Choice m P) (v : Site (G.V × Cell a) (h - a)) (w : G.diagram.V)
  (hw : g.assign m P (G.regroup a ha).units i w = v)

local notation "H" => G.regroup a ha
local notation "V" => PortMap.Port g m P (HostNet.units H) i p.toPresentation v
local notation "W" => PortMap.width g m P (HostNet.units H) i p.toPresentation v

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

omit [Fintype T] in
theorem station_place {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    (H).units.place w = (side H e t, (H).ix e) := by
  rw [p.vertex_eq] at he
  have h₁ := p.host.injective (congrArg (fun i : S.Span => i.1.1) he)
  have h₂ := p.block.injective (congrArg (fun i : S.Span => i.1.2.1) he)
  have h : G.units.place w = (side G e t, G.ix e) := Prod.ext h₁.symm h₂.symm
  change splitAddr G.V a ha (G.units.place w) = _
  rw [h]
  cases t <;> rfl

include hw in
private theorem station_location {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    g.route m (g.layout m P i) (side H e t) ((H).ix e) = v := by
  unfold Grouping.assign at hw
  rw [p.station_place a ha w he] at hw
  exact hw

variable (j : B S.e) (hj : 0 < S.width r (p.vertex w, j))

inductive Origin : V → Prop
  | outside (q : p.toPresentation.BorderSpan) (hq : q.val = (w, j)) (he) :
    Origin (PortMap.exterior g m P (H).units i p.toPresentation v q he)
  | inside (e : G.E) (t : Bool) (he : p.span e t = (p.vertex w, j)) (hs) :
    Origin (PortMap.demand g m P (H).units i p.toPresentation v e t hs)

include hw hj in
private theorem exists_origin : ∃ q, p.Origin a ha g m i v w j q := by
  by_cases h : S.peer r (p.vertex w, j) = none
  · exact ⟨_, .outside ⟨(w, j), hj, h⟩ rfl hw⟩
  · obtain ⟨e, t, he⟩ := p.span_end _ hj h
    exact ⟨_, .inside e t he (p.station_location a ha g m i v w hw he)⟩

def stationPort : V := (p.exists_origin a ha g m i v w hw j hj).choose

theorem station_origin : p.Origin a ha g m i v w j (p.stationPort a ha g m i v w hw j hj) :=
  (p.exists_origin a ha g m i v w hw j hj).choose_spec

theorem origin_width {s : V} (hs : p.Origin a ha g m i v w j s) :
    W s = S.width r (p.vertex w, j) := by
  cases hs with
  | outside q hq he =>
    erw [PortMap.width_exterior g m P (H).units i p.toPresentation v q he, Presentation.borderWidth, hq]
    rfl
  | inside e t he hs =>
    erw [PortMap.width_demand g m P (H).units i p.toPresentation v e t hs, ← he]
    exact (p.length e t).symm

variable (hz : 0 < z)

theorem origin_address {s : V} (hs : p.Origin a ha g m i v w j s)
    (b : Fin (S.width r (p.vertex w, j))) :
    address (cluster g m P (H).units hz i) (old g m P (H).units hz i
      (p.toSeating.ends.symm ⟨(p.vertex w, j), b⟩)) =
      PortMap.bit g m P (H).units i p.toPresentation v hz s
        (b.cast (p.origin_width a ha g m i v w j hs).symm) := by
  cases hs with
  | outside q hq he =>
    rcases q with ⟨⟨u, l⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    let q : p.toPresentation.BorderSpan := ⟨(u, l), h⟩
    have eq := p.toPresentation.border_pin (⟨q, b⟩ : p.toPresentation.BorderBit)
    have hh : p.toSeating.ends.symm ⟨(p.vertex u, l), b⟩ =
        boundaryEnd _ (p.toPresentation.exteriorBits ⟨q, b⟩) := p.toSeating.ends.symm_apply_eq.mpr eq.symm
    rw [hh]
    exact PortMap.address_exterior g m P (H).units i p.toPresentation v hz q he b
  | inside e t he hm =>
    let c := b.cast ((congrArg (S.width r) he.symm).trans (p.length e t))
    have hh : p.toSeating.ends (endBit G e t c) = ⟨(p.vertex w, j), b⟩ := by
      have he' := (p.ordered e t c).1.trans he
      exact Sigma.ext he' ((Fin.heq_ext_iff (congrArg (S.width r) he')).mpr (p.ordered e t c).2)
    rw [p.toSeating.ends.symm_apply_eq.mpr hh.symm]
    exact PortMap.address_demand_old g m P (H).units i p.toPresentation v hz e t hm c

abbrev oldLabel := ((r (p.vertex w).1).2 (p.vertex w).2.1, (p.vertex w).2.2)

def oldMap : AtomMap g m P (H).units hz i p.toPresentation v (History.original S (p.oldLabel w)) (.inl w) where
  slot j h := p.stationPort a ha g m i v w hw j h
  size j h := p.origin_width a ha g m i v w j (p.station_origin a ha g m i v w hw j h)
  value b := by
    erw [old_factor g m P (H).units hz i b w]
    change S.table r (p.vertex w) (fun u => b (PortMap.bit g m P (H).units i p.toPresentation v hz
      (p.stationPort a ha g m i v w hw u.1 u.2.pos) (u.2.cast
        (p.origin_width a ha g m i v w u.1 (p.station_origin a ha g m i v w hw u.1 u.2.pos)).symm))) = _
    rw [p.sample]
    apply congrArg
    funext k
    let u := p.pin w k
    have ht := p.origin_address a ha g m i v w u.1 hz (p.station_origin a ha g m i v w hw u.1 u.2.pos) u.2
    have he : p.toSeating.ends.symm ⟨(p.vertex w, u.1), u.2⟩ = named G.diagram w k :=
      p.toSeating.ends.symm_apply_eq.mpr (p.toSeating.ends_at w k).symm
    rw [he] at ht
    exact congrArg b ht.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-! # A two-hop bound on the sources of all receipts at a site -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing Finset
open scoped Classical

variable {T F : Type} {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)

def neighborhood (root : G.V) :=
  univ.image fun i : Option (B d) × Option (B d) => p.recover (p.recover root i.1) i.2

theorem neighborhood_card (v : G.V) : (p.neighborhood v).card ≤ (2 ^ d + 1) ^ 2 := by
  unfold neighborhood
  exact card_image_le.trans_eq (by simp [pow_two])

variable [Fintype T] {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

private theorem reachable (v : G.V) (b : Cell h) (j : Option (B d)) :
    p.recover v j ∈ p.neighborhood (g.route m col v b).1 := by
  let z := (g.route m col v b).1
  refine mem_image.mpr ⟨(p.reverse z v, j), mem_univ _, ?_⟩
  exact congrArg (fun u => p.recover u j) (p.recover_reverse g m col v b)

theorem window_move (v : G.V) (b : Cell h) :
    v ∈ p.neighborhood (g.route m col v b).1 :=
  p.reachable g m col v b none

theorem window_end (i : G.E) (b : Bool) :
    G.src i ∈ p.neighborhood (g.route m col (Scheme.side G i b) (G.ix i)).1 := by
  cases b
  · exact p.window_move g m col _ _
  · rw [← p.back i]
    exact p.reachable g m col (G.dst i) (G.ix i) (some _)

theorem window_party (i : m.items) (j : Fin 6) :
    G.src i.val ∈ p.neighborhood (g.party m col i j).1 := by
  let e := G.via g m col j i
  let b := (HostNet.roleCode col j).2
  have hs : G.src e = G.src i.val := by
    have he : G.src (m.mate i) = G.src i.val := congrArg Sigma.fst (m.spec i).2.1
    unfold e HostNet.via Matching.pairEdge
    change G.src (if (HostNet.roleCode col j).1 = 0 then m.mate i else i.val) = _
    split_ifs <;> first | exact he | rfl
  have he : g.rep m col i j = (Scheme.side G e b, G.ix e) := by
    rw [G.role]
    dsimp only [b, e]
    cases (HostNet.roleCode col j).2 <;> rfl
  rw [Grouping.party, he, ←hs]
  exact p.window_end g m col e b

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def issuer : g.Supply m P i → G.V
  | .inl e => G.src e.1.val
  | .inr e => G.src e.1.val

theorem window_supply (e : g.Supply m P i) (b : Bool) :
    issuer g m P i e ∈ p.neighborhood
      (cond b (g.contact m col e).2 (g.contact m col e).1).1 := by
  rcases e with ⟨e, j, t⟩|⟨e, t⟩
  · cases b <;> exact p.window_party g m col e _
  · cases b
    · exact p.window_end g m col e.val false
    · exact p.window_end g m col e.val true

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Mixer.Apply -/

/-!
# Applying a single linear mixer in every host row

Decode the permutation once and broadcast it. Each row then uses
a Batcher gather on its own short records. The output separates
the group index from the within-group address.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing
open scoped Classical

variable (h a : ℕ) (ha : a ≤ h)

def merge (b : B a) (z : B (h - a)) : Cell h :=
  (splitCell a ha).symm ((cellIndex _).symm b, (cellIndex _).symm z)

def original (i : B h) (b : B a) (z : B (h - a)) :=
  (menu h i).symm (merge h a ha b z)

variable (A : Format) (m : ℕ)

abbrev Data := Format.vec m (.vec h A)
abbrev Groups := Format.vec m (.vec a (.vec (h - a) A))

def regroup (x : (Format.pair (.addr h) (Data h A m)).obj) : (Groups h a A m).obj :=
  fun j b z => x.2 j (cellIndex h (original h a ha x.1 b z))

private def perm (i : B h) (z : B h) :=
  cellIndex h ((menu h i).symm ((cellIndex h).symm z))

private def permCost := h + Install.localCost h * (2 ^ h * h)

variable {F : Type} [Field F]

private theorem perm_net : Circuit F (.addr h) (Coloring.Perm h) (perm h) (permCost h) := by
  let A := Format.addr h
  let D := Coloring.Perm h
  have he : Install.Depends (D.code ∘ perm h ∘ A.code.symm) h :=
    fun i => ⟨Finset.univ, by simp [A], fun x y e => by
      rw [funext (fun j => e j (Finset.mem_univ _))]⟩
  have hc : Circuit F A D (perm h) (A.width + Install.localCost h * D.width) := he.bnet F
  simpa only [A, D, Coloring.Perm, permCost, Format.width_addr, Format.width_vec] using hc

private abbrev LocalRow := Format.pair (.vec h A) (Coloring.Perm h)

def applyCost :=
  let w := (Data h A m).width
  permCost h + w + (Coloring.Perm h).width + w + 2 * (Format.vec m (LocalRow h A)).width +
    2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) + 3 * w

theorem apply_mixer :
    Circuit F (.pair (.addr h) (Data h A m)) (Groups h a A m)
      (regroup h a ha A m) (applyCost h A m) := by
  let C := Format.pair (Coloring.Perm h) (Data h A m)
  let D := Format.vec m (LocalRow h A)
  have broadcast : Circuit F C D (fun x j => (x.2 j, x.1)) (C.width + 2 * D.width) :=
    Circuit.project (fun p => p.2.elim (fun q => .inr (p.1, q)) .inl)
      (by rintro x ⟨i, q|q⟩ <;> rfl)
  have copy : Circuit F (Data h A m) (Groups h a A m)
      (fun x j b z => x j (cellIndex h (merge h a ha b z)))
      ((Data h A m).width + 2 * (Groups h a A m).width) :=
    Circuit.project (fun p => (p.1, cellIndex h (merge h a ha p.2.1 p.2.2.1), p.2.2.2))
      (fun _ _ => rfl)
  obtain ⟨s, hs, hb⟩ := Cheap.lookup F h (h + A.width) A (by omega) (by omega)
  have row := Circuit.map (A := LocalRow h A) (D := .vec h A) _ (fun _ : B m => hs)
  have start := (perm_net (F := F) h).par (Circuit.id F (Data h A m))
  have all := ((start.comp broadcast).comp row).comp copy
  have he : (Groups h a A m).width = (Data h A m).width := by
    simp only [Groups, Data, Format.width_vec]
    rw [← mul_assoc (2 ^ a), ← pow_add, Nat.add_sub_of_le ha]
  have limit : 2 ^ m * s ≤ 2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) := Nat.mul_le_mul_left _ (by omega)
  rw [show C.width = (Coloring.Perm h).width + (Data h A m).width from Format.width_pair _ _,
    he] at all
  convert all.mono (n := applyCost h A m) (by dsimp only [applyCost, D]; omega) using 1
  funext x j b z
  simp only [regroup, original, Function.comp_apply, perm, Prod.map_fst, Prod.map_snd, id_eq,
    Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-! # Reading a butterfly in an indexed record format -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Mixer

variable {a : Wire}

private def slot : (h : ℕ) → Cell h → slots a → slots (tree h a)
  | 0, _, i => i
  | h + 1, z, i =>
    if z 0 = 0 then .inl (slot h (Fin.tail z) i) else .inr (slot h (Fin.tail z) i)

private theorem read_bit (h : ℕ) (z : Cell h) (x : Val (tree h a)) (i : slots a) :
    bits a (Mixer.read h x z) i = bits (tree h a) x (slot h z i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Mixer.read, slot]
    split_ifs
    · exact ih _ x.1
    · exact ih _ x.2

private def coords (a : Wire) (h : ℕ) : Cell h × slots a ≃ slots (tree h a) :=
  Equiv.ofBijective (Function.uncurry (slot h)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Fintype.card_prod, wd_tree]⟩
    intro p q eq
    let r z := (bits a).symm (fun j => decide (p = (z, j)))
    have test := congrArg (bits (tree h a) (write h r)) eq
    change bits (tree h a) _ (slot h p.1 p.2) = bits (tree h a) _ (slot h q.1 q.2) at test
    simpa only [← read_bit, read_write, r, Equiv.apply_symm_apply, Prod.mk.eta, decide_true,
      eq_comm (a := true), decide_eq_true_eq] using test)

private def layout (a : Wire) (h : ℕ) : (Format.vec h (.wire a)).pins ≃ slots (tree h a) :=
  ((cellIndex h).symm.prodCongr (.refl _)).trans (coords a h)

private theorem layout_read (h : ℕ) (x : Val (tree h a)) :
    Assembly.view _ (layout a h) x = Mixer.read h x ∘ (cellIndex h).symm := by
  apply (Format.vec h (.wire a)).code.injective
  rw [view_apply, Equiv.apply_symm_apply]
  funext ⟨i, j⟩
  exact (read_bit _ _ _ _).symm

def packed (h : ℕ) (f : Val (tree h a) → Val (tree h a)) (x : B h → Val a) :=
  Mixer.read h (f (write h (x ∘ cellIndex h))) ∘ (cellIndex h).symm

theorem packed_map {F : Type} [Field F] {u m h : ℕ} {L : Set (Table F)}
    {f : Val (tree h a) → Val (tree h a)}
    (hf : DWide F u L (tree h a) (tree h a) f m) :
    Map F u L (.vec h (.wire a)) (.vec h (.wire a)) (packed h f) m := by
  apply Map.of_layout (layout a h) (layout a h) hf
  intro x
  have he : write h (Assembly.view _ (layout a h) x ∘ cellIndex h) = x := by
    apply (Assembly.view _ (layout a h)).injective
    rw [layout_read, read_write]
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact (layout_read h _).trans (by unfold packed; rw [he])

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-! # Autocorrelations of binary load words -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Mixer Finset
open scoped Classical

def graph (F : Type) [Field F] (A B : Format) (f : A.obj → B.obj) : Table F :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem gate {A B : Format} {f : A.obj → B.obj} (hu : A.width + B.width ≤ u)
    (h : graph F A B f ∈ L) : Map F u L A B f (1 + A.width + B.width) :=
  Kernel.lookup hu h

def precision (h d : ℕ) := 2 * (h + d) + 1

def start (d n : ℕ) (q : B d) : Val (word n) := (wordCode n).symm (q.val : ZMod (2 ^ n))

def finish (h n : ℕ) (x : Val (word n)) : B n :=
  ⟨(wordCode n x).val / 2 ^ h, (Nat.div_le_self _ _).trans_lt (ZMod.val_lt _)⟩

def correlate (h d : ℕ) (x : B h → B d) : B h → B (precision h d) :=
  let n := precision h d
  finish h n ∘ packed h (correlation (wordCode n) h) (start d n ∘ x)

theorem correlate_eq (h d : ℕ) (x : B h → B d) (z : Cell h) :
    (correlate h d x (cellIndex h z)).val =
      ∑ i, (x (cellIndex h i)).val * (x (cellIndex h (i + z))).val := by
  let f := fun i => (x (cellIndex h i)).val
  have hb := exact_correlation h d f (fun i => (x _).isLt.le) z
  unfold correlate finish packed
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change (Mixer.view (wordCode (2 * (h + d) + 1)) h (correlation (wordCode (2 * (h + d) + 1)) h (encode h (2 * (h + d) + 1) f)) z).val / 2 ^ h = _
  rw [hb]
  exact Nat.mul_div_cancel_left _ (by positivity)

def corrKeys (F : Type) [Field F] (h d : ℕ) : Finset (Table F) :=
  let n := precision h d
  insert (graph F (.addr d) (.wire (word n)) (start d n)) <|
    insert (graph F (.wire (word n)) (.addr n) (finish h n)) (dictionary (wordCode n) F)

theorem size_keys (h d : ℕ) : (corrKeys F h d).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (dictionary_size _) 1)) 1)

def corrCost (h d : ℕ) :=
  let n := precision h d
  2 ^ h * ((1 + d + n) + (2 * h + 3) * (1 + 4 * n) + (1 + n + n))

theorem corr_map (h d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (corrKeys F h d : Set _) ⊆ L) :
    Map F u L (.vec h (.addr d)) (.vec h (.addr (precision h d))) (correlate h d) (corrCost h d) := by
  let n := precision h d
  change 4 * n ≤ u at hu
  have hn : 1 ≤ n ∧ d ≤ n := by unfold n precision; omega
  have hw : (Format.wire (word n)).width = n := by simp [Format.width]
  have lead : Map F u L (.addr d) (.wire (word n)) (start d n) (1 + d + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr, hw]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr, hw]
  have last : Map F u L (.wire (word n)) (.addr n) (finish h n) (1 + n + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr]
  have net := correlation_net (wordCode n) h (F := F) (u := u) (by omega) (by rwa [wd_word])
  have hh : (dictionary (wordCode n) F : Set _) ⊆ L :=
    fun k hk => hl (mem_insert_of_mem (mem_insert_of_mem hk))
  have mid := Kernel.widen (packed_map net) le_rfl hh
  rw [wd_word] at mid
  have before := Map.vec (t := h) _ (fun _ => lead)
  have after := Map.vec (t := h) _ (fun _ => last)
  exact ((before.comp mid).comp after).mono (by unfold corrCost; exact le_of_eq (by ring))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-! # Weighted autocorrelation tables for one processor -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Finset
open scoped Classical

abbrev Num (h d : ℕ) := Format.vec h (.addr d)
abbrev Input (h k d : ℕ) := Format.pair (Num h d) (Num k d)
abbrev Both (n d : ℕ) := Format.pair (.addr n) (.addr d)
abbrev wordLength (h d : ℕ) := precision h d + d

def times (n d : ℕ) (v : (Both n d).obj) : B (n + d) :=
  ⟨v.1.val * v.2.val, by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt v.1.isLt v.2.isLt⟩

def pairs (h k n d : ℕ) (v : ((Num h n).pair (Num k d)).obj)
    (i : B (k + h)) : (Both n d).obj :=
  (v.1 (Match.rowIndex k h i).2, v.2 (Match.rowIndex k h i).1)

def products (h k d : ℕ) (x : (Input h k d).obj) (i : B (k + h)) :=
  times (precision h d) d (pairs h k _ _ (correlate h d x.1, x.2) i)

variable {F : Type} [Field F] {L : Set (Table F)} {u : ℕ}

def keys (F : Type) [Field F] (h d : ℕ) :=
  insert (graph F (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)) (corrKeys F h d)

theorem card_keys (h d : ℕ) : (keys F h d).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (size_keys h d) 1)

theorem arity_keys {h d : ℕ} {t : Table F} (ht : t ∈ keys F h d) :
    wd t.1 + wd t.2.1 ≤ 4 * precision h d := by
  have hw : (Format.wire (word (precision h d))).width = precision h d := by
    exact (card_slots _).trans (wd_word _)
  simp only [keys, corrKeys, mem_insert] at ht
  rcases ht with rfl | rfl | rfl | hd
  · simp only [graph, lookup, wd_word, Both, Format.width_pair, Format.width_addr, wordLength]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, Format.width_addr, hw]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, hw]
    unfold precision
    omega
  · simpa only [wd_word] using Mixer.dictionary_arity _ hd

def pairCost (h k n d : ℕ) := 2 ^ h * n + 2 ^ k * d + 2 * (2 ^ (k + h) * (n + d))

private theorem pairs_net (h k n d : ℕ) :
    Circuit F ((Num h n).pair (Num k d)) (.vec (k + h) (Both n d)) (pairs h k n d)
      (pairCost h k n d) := by
  let A := (Num h n).pair (Num k d)
  let C := Format.vec (k + h) (Both n d)
  have hp : Circuit F A C (pairs h k n d) (A.width + 2 * C.width) :=
    Circuit.project (fun p => Sum.elim
      (fun j => .inl ((Match.rowIndex k h p.1).2, j))
      (fun j => .inr ((Match.rowIndex k h p.1).1, j)) p.2) (by rintro x ⟨i, j|j⟩ <;> rfl)
  simpa only [A, C, pairCost, Num, Both, Format.width_vec, Format.width_pair, Format.width_addr] using hp

def rowCost (h k d : ℕ) := corrCost h d + 4 * (2 ^ k * d) + 4 * pairCost h k (precision h d) d +
  2 ^ (k + h) * (1 + wordLength h d + wordLength h d)

theorem products_map (h k d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Input h k d) (Num (k + h) (wordLength h d)) (products h k d) (rowCost h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have ht : Map F u L (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)
      (1 + wordLength h d + wordLength h d) := by
    apply Kernel.mono (gate ?_ (hl (mem_insert_self _ _)))
    · simp [Both]
    · simp only [Both, Format.width_pair, Format.width_addr, wordLength]
      unfold precision at *
      omega
  have hp := Map.circuit (L := L) h₃ (pairs_net (F := F) h k (precision h d) d)
  have hi := Map.circuit (L := L) h₃ (Circuit.id F (Num k d))
  have hc := corr_map h d hu (fun _ hi => hl (mem_insert_of_mem hi))
  have mult := Map.vec (t := k + h) _ (fun _ => ht)
  refine (((hc.par hi).comp hp).comp mult).mono ?_
  simp only [rowCost, Num, Format.width_vec, Format.width_addr, le_refl]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-!
# Accumulating coefficients before testing mixers

Sum each column over hosts first. The quadratic-size candidate test
on the resulting single table is paid just once. Only the column
sums and the comparisons use long words.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m k d z : ℕ} (F : Type) [Field F]

abbrev Matrix (m k d : ℕ) := Format.vec m (Num k d)

def collect (x : B m → B k → B d) (i : B k) := total m d (fun j => x j i)

def collectCost (m k d : ℕ) := 2 ^ k * 2 ^ m * (3 * d + (100 + d) ^ 5)

theorem collect_net (m k d : ℕ) :
    Circuit F (Matrix m k d) (Num k (d + m)) collect (collectCost m k d) := by
  let A := Matrix m k d
  let D := Matrix k m d
  have hp : Circuit F A D (fun x i j => x j i) (A.width + 2 * D.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) (fun _ _ => rfl)
  obtain ⟨c, hc, hh⟩ := cheap_total F m d
  have hs := Circuit.map (A := Num m d) (D := .addr (d + m)) (fun _ : B k => total m d)
    (fun _ => hc)
  refine (hp.comp hs).mono ?_
  have ho : c ≤ 2 ^ m * (100 + d) ^ 5 := by omega
  simp only [A, D, Matrix, Num, Format.width_vec, Format.width_addr, collectCost]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ ho) _).trans_eq (by ring)

variable (p : B z → B k → Prop)

def mask (x : B k → B d) (i : B z) (j : B k) : B d := if p i j then x j else 0

def maskCost (k z d : ℕ) := 2 ^ k * d + Install.localCost 1 * (2 ^ z * (2 ^ k * d))

private theorem mask_net (d : ℕ) :
    Circuit F (Num k d) (Matrix z k d) (mask p) (maskCost k z d) := by
  let A := Num k d
  let D := Matrix z k d
  have hm : Install.Depends (D.code ∘ mask p ∘ A.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    refine ⟨{(j, t)}, by simp, fun x y he => ?_⟩
    change (Format.addr d).code (mask p (A.code.symm x) i j) t =
      (Format.addr d).code (mask p (A.code.symm y) i j) t
    unfold mask
    split_ifs
    · change A.code (A.code.symm x) (j, t) = A.code (A.code.symm y) (j, t)
      simpa using he (j, t) (mem_singleton_self _)
    · rfl
  have h : Circuit F A D (mask p) (A.width + Install.localCost 1 * D.width) := hm.bnet F
  simpa only [A, D, Num, Matrix, Format.width_vec, Format.width_addr, maskCost] using h

def minimize (x : B m → B k → B d) := elect ⊥ (mask p (collect x))

def test (x : B m → B k → B d) (i : B z) :=
  ∑ j, if p i j then ∑ v, (x v j).val else 0

theorem minimize_spec (x : B m → B k → B d) (i : B z) :
    test p x (minimize p x) ≤ test p x i := by
  have he q j : (mask p (collect x) q j).val = if p q j then ∑ v, (x v j).val else 0 := by
    unfold mask
    split_ifs <;> rfl
  have hp q : (∑ j, (mask p (collect x) q j).val) = test p x q := sum_congr rfl (fun j _ => he q j)
  rw [← hp, ← hp]
  exact elect_min (mask p (collect x)) i

def testCost (m k d z : ℕ) := collectCost m k d + maskCost k z (d + m) +
  2 ^ z * (2 ^ k * (100 + (d + m)) ^ 5 + (100 + (z + (d + m + k))) ^ 42)

theorem minimize_net (m d : ℕ) :
    Circuit F (Matrix m k d) (.addr z) (minimize p) (testCost m k d z) :=
  ((collect_net F m k d).comp (mask_net F p _)).comp (election F k z (d + m) ⊥)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-!
# Computing the least-cost mixer

Each row carries a nonnegative integer load at each block and an
integer weight for each depth. Zero weights disable unused depths.
The circuit returns a single common choice, breaking ties by index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ}

def location (hk : h < 2 ^ k) : Fin (h + 1) × Cell h ↪ B (k + h) :=
  ((Fin.castLEEmb hk).prodMap (cellIndex h).toEmbedding).trans (Match.rowIndex k h).symm.toEmbedding

def keep (hk : h < 2 ^ k) (i : B h) (u : B (k + h)) : Prop :=
  ∃ z, location hk z = u ∧ ancestor z.1.is_le (menu h i z.2) = 0

abbrev Rows (m h k d : ℕ) := Format.vec m (Input h k d)

def choose (hk : h < 2 ^ k) (x : (Rows m h k d).obj) :=
  minimize (keep hk) (fun j => products h k d (x j))

def coefficients (hk : h < 2 ^ k) (x : (Rows m h k d).obj) : Mixer.Coeff h :=
  fun i z => ∑ j, ((products h k d (x j) (location hk (i, z))).val : ℝ)

theorem product_eq (hk : h < 2 ^ k) (x : (Input h k d).obj) (i : Fin (h + 1)) (z : Cell h) :
    (products h k d x (location hk (i, z))).val = (x.2 (Fin.castLE hk i)).val *
      ∑ j, (x.1 (cellIndex h j)).val * (x.1 (cellIndex h (j + z))).val := by
  have hl : Match.rowIndex k h (location hk (i, z)) = (Fin.castLE hk i, cellIndex h z) :=
    (Match.rowIndex k h).apply_symm_apply _
  simp only [products, pairs, hl, times, correlate_eq, mul_comm]

theorem test_eq (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    (test (keep hk) (fun j => products h k d (x j)) i : ℝ) =
      Mixer.eval (menu h i) (coefficients hk x) := by
  unfold test
  rw [← sum_subset (subset_univ (univ.map (location hk))), sum_map, Fintype.sum_prod_type]
  · have eq (u : Fin (h + 1)) z :
        keep hk i (location hk (u, z)) ↔ ancestor u.is_le (menu h i z) = 0 := by
      simp [keep]
    push_cast
    simp only [eq]
    rfl
  · intro v _ hv
    apply if_neg
    rintro ⟨z, he, _⟩
    exact hv (mem_map.mpr ⟨z, mem_univ _, he⟩)

theorem choose_le (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    Mixer.eval (menu h (choose hk x)) (coefficients hk x) ≤
      Mixer.eval (menu h i) (coefficients hk x) := by
  rw [← test_eq, ← test_eq, Nat.cast_le]
  exact minimize_spec _ _ _

def cost (m h k d : ℕ) :=
  2 ^ m * rowCost h k d + 4 * testCost m (k + h) (wordLength h d) h

/-- The input-scale work is linear in the number of hosts; the exhaustive
search on the block addresses is done only on the aggregated table. -/
theorem compute {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hk : h < 2 ^ k) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Rows m h k d) (.addr h) (choose hk) (cost m h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have r := Map.vec (t := m) _ (fun _ => products_map h k d hu hl)
  exact r.comp (Map.circuit h₃ (minimize_net F (keep hk) m (wordLength h d)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-!
# Recovering the reset estimate from integer records

All loads may carry a common positive scale. Each position or
contact contributes one record, and unused records carry zero weight.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ} {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (q : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def weight (i : Fin (h + 1)) : V ⊕ A → ℝ
  | .inl v => if base v ≤ i.val then 6 * resetWeight (i.val - base v) else 0
  | .inr c => if i.val = q c then 4 * g ^ 2 else 0

def signal := Sum.elim l y

private theorem contribution (i : Fin (h + 1)) (z : Cell h) :
    Mixer.coefficients base q l y g i z =
      ∑ t, weight base q g i t * Mixer.conv (signal l y t) (signal l y t) z := by
  rw [Fintype.sum_sum_type]
  simp only [Mixer.coefficients, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
    Nat.cast_ofNat, smul_eq_mul, mul_sum, Mixer.atDepth, weight, signal, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · apply sum_congr rfl
    intro v _
    by_cases hi : base v ≤ i.val
    · rw [if_pos hi, sum_eq_single (i.val - base v)]
      · rw [if_pos (by omega)]
        ring
      · intro j _ hj
        rw [if_neg (by omega), mul_zero, mul_zero]
      · have := i.isLt
        simp only [mem_range]
        omega
    · rw [if_neg hi, zero_mul]
      exact sum_eq_zero (fun j _ => by rw [if_neg (by omega), mul_zero, mul_zero])
  · apply sum_congr rfl
    intro c _
    split_ifs <;> ring

structure Encodes (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    (pos : V ⊕ A ↪ B m) (scale : ℝ) : Prop where
  loads : ∀ t z, signal l y t z = scale * ((x (pos t)).1 (cellIndex h z)).val
  weights : ∀ (i : Fin (h + 1)) t,
    weight base q g i t = ((x (pos t)).2 (Fin.castLE hk i)).val
  vacant : ∀ (i : Fin (h + 1)) j, j ∉ Set.range pos → ((x j).2 (Fin.castLE hk i)).val = 0 ∨
    ∀ z, ((x j).1 (cellIndex h z)).val = 0

variable {base q l y g} {hk : h < 2 ^ k} {x : (Rows m h k d).obj}
  {pos : V ⊕ A ↪ B m} {scale : ℝ}

theorem Encodes.coefficients_eq (e : Encodes base q l y g hk x pos scale) :
    Mixer.coefficients base q l y g = scale ^ 2 • coefficients hk x := by
  funext i z
  rw [contribution]
  simp only [coefficients, Pi.smul_apply, smul_eq_mul]
  rw [← sum_subset (subset_univ (univ.map pos)), sum_map, mul_sum]
  · refine sum_congr rfl (fun t _ => ?_)
    rw [product_eq, e.weights]
    simp only [Mixer.conv, e.loads, Nat.cast_mul, Nat.cast_sum, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  · intro j _ hj
    rw [product_eq]
    rcases e.vacant i j (by simpa using hj) with h | h <;> simp [h]

theorem Encodes.optimal (e : Encodes base q l y g hk x pos scale)
    (hq : ∀ c, q c ≤ h) (t : ℕ) (i : B h) :
    score base q l y g (menu h (choose hk x)).toEquiv t ≤
      score base q l y g (menu h i).toEquiv t := by
  apply sub_nonpos.mp
  rw [Mixer.score_diff _ _ _ _ _ _ _ hq, e.coefficients_eq,
    map_smul, smul_eq_mul, LinearMap.sub_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) (sub_nonpos.mpr (choose_le hk x i))

/-- Computing the winner from short control words gives the same bound
as averaging over nonzero field multipliers. -/
theorem Encodes.bad (e : Encodes base q l y g hk x pos scale)
    (E : V → Finset V) (delay : V → V → ℕ)
    (ends : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v)) (t : ℕ)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (delay v u) else 0) ≤ 1 / 2)
    (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (hy : ∀ c z, 0 ≤ y c z ∧ y c z ≤ 1 / (2 : ℝ) ^ t)
    (hb : ∀ v, ∑ z, l v z ≤ (2 : ℝ) ^ (base v))
    (hq : ∀ c, q c ≤ h) (hg : 0 < g) :
    badLoad E delay base q ends l y g (menu h (choose hk x)).toEquiv ≤
      144 * resetWeight t / (2 : ℝ) ^ t * (∑ v, ∑ z, l v z) +
        4 * g ^ 2 / (2 : ℝ) ^ t * (∑ c, ∑ z, y c z) := by
  obtain ⟨i, hi⟩ := exists_score base q l y g hl hy hb hq
  exact (bad_le_score E delay base q ends l y g _ drop budget hl hb hg).trans
    ((e.optimal hq t i).trans hi)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-!
# From short records to the reset election

A host row carries one header per possible contact and one for its
own load. A header contains a live bit, a contact bit and a depth.
One local record per block suffices to recover all of the loads at
that position. Global host names do not enter the two lookup tables.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

abbrev Header (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev Local (e h k s : ℕ) := Format.pair (.vec e (Header k)) (Num h s)
abbrev Records (m e h k s : ℕ) := Format.vec m (Local e h k s)

variable {m e h k s d : ℕ}

def multiplier (g d : ℕ) (r : (Header k).obj) (j : B k) : B d :=
  let i := r.2.2.val
  Fin.ofNat _ (if r.1 then
    if r.2.1 then if j.val = i then 4 * g ^ 2 else 0
    else if i ≤ j.val then 6 * 2 ^ ((j.val - i + 7) / 8) else 0
  else 0)

def header (x : (Records m e h k s).obj) (t : B (m + e)) :=
  (x (Match.rowIndex m e t).1).1 (Match.rowIndex m e t).2

def digit (get : B s → B e → B d) (x : (Records m e h k s).obj) (t : B (m + e)) (z : B h) :=
  get ((x (Match.rowIndex m e t).1).2 z) (Match.rowIndex m e t).2

def rows (g : ℕ) (get : B s → B e → B d) (x : (Records m e h k s).obj) : (Rows (m + e) h k d).obj :=
  fun t => (digit get x t, multiplier g d (header x t))

variable {V A : Type} [Fintype V] [Fintype A] (base : V → ℕ) (q : A → ℕ)
  (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℕ) (hk : h < 2 ^ k)
  (get : B s → B e → B d) (x : (Records m e h k s).obj) (pos : V ⊕ A ↪ B (m + e)) (scale : ℝ)

omit [Fintype V] [Fintype A] in
theorem encodes (hb : ∀ v, base v ≤ h) (hq : ∀ c, q c ≤ h)
    (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ h < 2 ^ d)
    (heads : ∀ v, header x (pos (.inl v)) = (true, false, ⟨base v, (hb v).trans_lt hk⟩))
    (edges : ∀ c, header x (pos (.inr c)) = (true, true, ⟨q c, (hq c).trans_lt hk⟩))
    (idle : ∀ j, j ∉ Set.range pos → (header x j).1 = false ∨
      ∀ z, (digit get x j (cellIndex h z)).val = 0)
    (loads : ∀ t z, signal l y t z = scale * (digit get x (pos t) (cellIndex h z)).val) :
    Encodes base q l y g hk (rows g get x) pos scale := by
  refine ⟨loads, ?_, ?_⟩
  · intro i t
    rcases t with v | c
    · have ht : 6 * 2 ^ ((i.val - base v + 7) / 8) < 2 ^ d :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (show (i.val - base v + 7) / 8 ≤ h by have := i.isLt; omega))).trans_lt hw
      by_cases hi : base v ≤ i.val <;> simp [rows, multiplier, heads, weight, hi, resetWeight, Nat.mod_eq_of_lt ht]
    · by_cases hi : i.val = q c <;> simp [rows, multiplier, edges, weight, hi, Nat.mod_eq_of_lt hg]
  · intro i j hj
    rcases idle j hj with h | h
    · left; simp [rows, multiplier, h]
    · exact .inr h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-! # The load- and weight-extraction network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m e h k s d : ℕ} (g : ℕ) (get : B s → B e → B d)

private abbrev Temp (e h k d : ℕ) := Format.pair (Matrix e k d) (Matrix h e d)

private def transpose (x : (Format.vec m (Temp e h k d)).obj) : (Rows (m + e) h k d).obj :=
  fun i => let z := Match.rowIndex m e i
    (fun u => (x z.1).2 u z.2, (x z.1).1 z.2)

def rowKeys (F : Type) [Field F] (h k : ℕ) :=
  insert (graph F (.addr s) (Num e d) get)
    (insert (graph F (Header k) (Num k d) (multiplier g d)) (keys F h d))

theorem rowKeys_size (F : Type) [Field F] (h k : ℕ) : (rowKeys g get F h k).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_keys h d) 1)) 1)

def arity (e h k s d : ℕ) := max (4 * precision h d) (max (s + 2 ^ e * d) (2 + k + 2 ^ k * d))

def extractionCost (m e h k s d : ℕ) :=
  2 ^ m * ((2 ^ e + 2 ^ h) * (1 + arity e h k s d)) +
    4 * ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem rowKeys_arity {T : Table F} (ht : T ∈ rowKeys g get F h k) :
    wd T.1 + wd T.2.1 ≤ arity e h k s d := by
  unfold arity
  simp only [rowKeys, mem_insert] at ht
  rcases ht with rfl | rfl | ht
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr]
    omega
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr, Header, Format.width_pair]
    rw [Format.width_bit]
    omega
  · exact (arity_keys ht).trans (le_max_left _ _)

private theorem transpose_net :
    Circuit F (.vec m (Temp e h k d)) (Rows (m + e) h k d) transpose
      ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width) := by
  refine Circuit.project (fun p =>
    ((Match.rowIndex m e p.1).1, p.2.elim
      (fun t => .inr (t.1, (Match.rowIndex m e p.1).2, t.2))
      (fun t => .inl ((Match.rowIndex m e p.1).2, t)))) ?_
  rintro x ⟨i, t|t⟩ <;> rfl

theorem extract (ha : arity e h k s d ≤ u) (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (Rows (m + e) h k d) (rows g get) (extractionCost m e h k s d) := by
  let a := arity e h k s d
  have hu : 3 ≤ u := by unfold arity precision at ha; omega
  have ht (A D : Format) (f : A.obj → D.obj) (hf : graph F A D f ∈ rowKeys g get F h k) :
      Map F u L A D f (1 + a) := by
    have hb : A.width + D.width ≤ a := by
      simpa only [graph, lookup, wd_word] using rowKeys_arity g get hf
    exact (gate (hb.trans ha) (hl hf)).mono (by omega)
  have hd := Map.vec (t := h) _
    (fun _ => ht (.addr s) (Num e d) get (by simp [rowKeys]))
  have hw := Map.vec (t := e) _
    (fun _ => ht (Header k) (Num k d) (multiplier g d) (by simp [rowKeys]))
  have ht' := Map.vec (t := m) _ (fun _ => hw.par hd)
  exact (ht'.comp (Map.circuit hu transpose_net)).mono (by unfold extractionCost; rw [add_mul])

/-- Only the scalar decoder and width parameters enter the seven labels. -/
theorem elect_records (hk : h < 2 ^ k) (ha : arity e h k s d ≤ u)
    (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (.addr h) (choose hk ∘ rows g get)
      (extractionCost m e h k s d + cost (m + e) h k d) :=
  (extract g get ha hl).comp (compute hk ((le_max_left _ _).trans ha)
    (fun _ ht => hl (mem_insert_of_mem (mem_insert_of_mem ht))))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-!
# Constructing the reset schedule from finite control words

The linear permutation and all base depths are determined from
loads, contact totals and the fixed parameters. No minimization over
completed diagrams is required.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {V A U : Type} [Fintype V] [Fintype A] [Fintype U] {h : ℕ}

def depths (E : V → Finset V) (delay : V → V → ℕ) (a k : ℕ) (l : V → Cell h → ℝ) :=
  baseDepths E delay a (h - k) (fun v => ∑ x, l v x)

theorem depths_spec {E : V → Finset V} {delay : V → V → ℕ} {a t : ℕ}
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (l : V → Cell h → ℝ) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t) :
    let base := depths E delay a t l
    (∀ v, a ≤ base v ∧ base v ≤ h - t ∧ (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)) ∧
    (∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u) ∧
    (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x) := by
  apply baseDepths_spec E delay budget a (h - t) (by omega)
  intro v
  refine ⟨sum_nonneg (fun x _ => (hl v x).1), ?_⟩
  calc
    _ ≤ ∑ _x : Cell h, 1 / (2 : ℝ) ^ t := sum_le_sum (fun x _ => (hl v x).2)
    _ = _ := by simp only [sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div, div_eq_iff (by positivity : (2 : ℝ) ^ t ≠ 0), ← pow_add, Nat.sub_add_cancel (by omega : t ≤ h)]

/-- Any sufficiently large dyadic parameter with the given error margin
works. Both data fields are explicit. The remaining fields certify them. -/
def schedule (T : Demands V A U h) (E : V → Finset V) (delay : V → V → ℕ)
    (a t : ℕ) (l : V → Cell h → ℝ) (u g ε : ℝ)
    {m k d : ℕ} (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    {pos : V ⊕ A ↪ B m} {scale : ℝ}
    (correct : Encodes (depths E delay a t l) (contactDepth (depths E delay a t l) T.ends)
      l (T.amounts u) g hk x pos scale)
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (inc : ∀ v z, T.incident u v z ≤ l v z) (hu : 0 < u) (hg : 0 < g)
    (small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * g ^ 2 / (2 : ℝ) ^ t ≤ ε) :
    Schedule T E delay a t l u g ε := by
  let base := depths E delay a t l
  have props := depths_spec budget gap l hl
  refine ⟨base, menu h (choose hk x), fun v => (props.1 v).1, fun v => (props.1 v).2.1,
    fun v => (props.1 v).2.2, props.2.1, props.2.2, ?_, hl, inc, gap, hu, hg⟩
  have hy c z : 0 ≤ T.amounts u c z ∧ T.amounts u c z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨push_nonneg _ _ (fun _ => hu.le) _,
      ((T.amount_le u hu.le c false z).trans (inc _ z)).trans (hl _ z).2⟩
  have hq := T.contact_le base (fun v => ((props.1 v).2.1).trans (Nat.sub_le _ _))
  refine (correct.bad E delay (contactEnd base T.ends) t props.2.1 budget hl hy
    (fun v => (props.1 v).2.2) hq hg).trans ?_
  have mass : 0 ≤ ∑ v, ∑ z, l v z := sum_nonneg (fun v _ => sum_nonneg fun z _ => (hl v z).1)
  have hs : (∑ c, ∑ z, T.amounts u c z) ≤ ∑ v, ∑ z, l v z := by
    refine le_trans ?_ (sum_le_sum fun v _ => sum_le_sum fun z _ => inc v z)
    unfold Demands.amounts Demands.incident
    rw [← Fintype.sum_prod_type (push T.edge _), ← Fintype.sum_prod_type (push _ _),
      sum_push, sum_push]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    gcongr
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small mass)
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Routes -/

/-!
# A reset route determined by the names at one base

The search space is independent of the ambient types of occurrences
and contacts. Relabelling those types without changing the local data
preserves the entire chosen schedule.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Classical
variable {P Q A B O : Type} [Fintype P] [Fintype Q] [Fintype A] [Fintype B]
  {Y w : ℕ}

structure Route (Y w : ℕ) where
  terminal : ℕ → Fin Y
  layers : ℕ
  config : ℕ → Equiv.Perm (Fin Y)
  lane : ℕ → ℕ × Fin w

structure Site (P A : Type) (Y : ℕ) where
  occurrence : P → ℕ
  contact : A → ℕ
  load : P → ℝ
  input : A → ℕ
  output : A → Fin Y

structure RouteOK (D : Site P A Y) (u : ℝ) (s : Route Y w) : Prop where
  load : ∀ i, (∑ t, if s.terminal (D.occurrence t) = i then D.load t else 0) * Y ≤ 3
  cost : (s.layers : ℝ) * Y * w * u ≤ 10
  empty : IsEmpty A → s.layers = 0
  bound : ∀ a, (s.lane (D.contact a)).1 < s.layers
  route : ∀ a, s.config (s.lane (D.contact a)).1 (s.terminal (D.input a)) = D.output a
  input : Function.Injective (fun a => (s.terminal (D.input a), s.lane (D.contact a)))
  output : Function.Injective (fun a => (D.output a, s.lane (D.contact a)))

variable [NeZero Y] [NeZero w]

instance : Nonempty (Route Y w) := ⟨⟨fun _ => 0, 0, fun _ => .refl _, fun _ => (0, 0)⟩⟩

def route (D : Site P A Y) (w : ℕ) [NeZero w] (u : ℝ) : Route Y w :=
  epsilon (RouteOK D u)

structure Match (D : Site P A Y) (D' : Site Q B Y) (e : P ≃ Q) (f : A ≃ B) : Prop where
  occurrence : ∀ t, D'.occurrence (e t) = D.occurrence t
  contact : ∀ a, D'.contact (f a) = D.contact a
  load : ∀ t, D'.load (e t) = D.load t
  input : ∀ a, D'.input (f a) = D.input a
  output : ∀ a, D'.output (f a) = D.output a

omit [Fintype P] [Fintype Q] [Fintype A] [Fintype B] [NeZero Y] in
theorem Match.symm {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) : Match D' D e.symm f.symm := by
  constructor
  · intro t; rw [← h.occurrence, Equiv.apply_symm_apply]
  · intro t; rw [← h.contact, Equiv.apply_symm_apply]
  · intro t; rw [← h.load, Equiv.apply_symm_apply]
  · intro t; rw [← h.input, Equiv.apply_symm_apply]
  · intro t; rw [← h.output, Equiv.apply_symm_apply]

omit [NeZero Y] [NeZero w] [Fintype A] [Fintype B] in
private theorem Match.map {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) {u : ℝ} {s : Route Y w} (hs : RouteOK D' u s) : RouteOK D u s := by
  refine ⟨?_, hs.cost, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hs.load i
    rw [← e.sum_comp] at this
    simpa only [h.occurrence, h.load] using this
  · intro he
    exact hs.empty ⟨fun b => he.false (f.symm b)⟩
  · intro a
    simpa only [h.contact] using hs.bound (f a)
  · intro a
    simpa only [h.contact, h.input, h.output] using hs.route (f a)
  · simpa only [Function.comp_def, h.contact, h.input] using hs.input.comp f.injective
  · simpa only [Function.comp_def, h.contact, h.output] using hs.output.comp f.injective

omit [Fintype A] [Fintype B] in
theorem route_eq {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) (u : ℝ) : route D w u = route D' w u := by
  unfold route
  congr 1
  exact funext fun _ => propext ⟨h.symm.map, h.map⟩

theorem route_ok (src : A → P) (dst : A → O) (out : O ↪ Fin Y) (l : P → ℝ)
    (on : P → ℕ) (en : A → ℕ) (hp : Function.Injective on) (ha : Function.Injective en)
    (u : ℝ) (hu : 0 < u) (ho : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (ht : ∑ t, l t ≤ 2) (hi : ∀ t, 0 ≤ l t ∧ l t * Y ≤ 1)
    (hs : ∀ t, (∑ a, if src a = t then u else 0) ≤ l t)
    (hd : ∀ o, (∑ a, if dst a = o then u else 0) * Y ≤ 9) :
    let D := Site.mk on en l (on ∘ src) (out ∘ dst)
    RouteOK D u (route D w u) := by
  intro D
  apply epsilon_spec
  obtain ⟨p, k, σ, t, hp', hk, hσ, hin, hout⟩ :=
    route_good_base (NeZero.pos Y) (NeZero.pos w) u hu ho src dst out l ht hi hs hd
  let lane (v : Fin k × Fin w) := (v.1.val, v.2)
  have hlane : Function.Injective lane := fun _ _ h =>
    Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  let z : Route Y w := {
    terminal := Function.extend on p (fun _ => 0)
    layers := if Nonempty A then k else 0
    config := fun j => if hj : j < k then σ ⟨j, hj⟩ else .refl _
    lane := Function.extend en (lane ∘ t) (fun _ => (0, 0))
  }
  have pt v : z.terminal (on v) = p v := hp.extend_apply p (fun _ => 0) v
  have lt a : z.lane (en a) = lane (t a) := ha.extend_apply (lane ∘ t) (fun _ => (0, 0)) a
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [D, pt] using hp'
  · by_cases h : Nonempty A <;> simp [z, h, hk]
  · intro h; simp [z, not_nonempty_iff.mpr h]
  · intro a
    rw [show D.contact a = en a from rfl, lt]
    simp [z, lane, show Nonempty A from ⟨a⟩]
  · intro a
    simp only [D, Function.comp_apply, pt, lt]
    simpa [z, lane] using hσ a
  · intro a b h
    apply hin
    simpa only [D, Function.comp_apply, pt, lt, Prod.mk.injEq, hlane.eq_iff] using h
  · intro a b h
    apply hout
    simpa only [D, Function.comp_apply, lt, Prod.mk.injEq, hlane.eq_iff] using h

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

/-!
# Assigning reserved link slots by local names

Choose a function on natural numbers. Its feasibility predicate depends
only on the named units of one link and that link's capacity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Finset Classical
variable {A A' U W : Type} [Fintype A] [Fintype A']

def SlotOK (name : A → ℕ) (c : ℝ) (Y : ℕ) (u : ℝ) (slots : ℕ → ℕ) : Prop :=
  (∀ a, slots (name a) < ⌈c * Y / 8⌉₊) ∧
    ∀ k, (∑ a, if slots (name a) = k then u else 0) * Y ≤ 9

def slotCode (name : A → ℕ) (c : ℝ) (Y : ℕ) (u : ℝ) : ℕ → ℕ :=
  epsilon (SlotOK name c Y u)

theorem slotCode_eq (name : A → ℕ) (name' : A' → ℕ) (c c' : ℝ) (Y : ℕ) (u : ℝ)
    (e : A ≃ A') (he : ∀ a, name' (e a) = name a) (hc : c' = c) :
    slotCode name' c' Y u = slotCode name c Y u := by
  subst c'
  unfold slotCode
  congr 1
  funext f
  apply propext
  unfold SlotOK
  rw [e.surjective.forall (p := fun a => f (name' a) < ⌈c * Y / 8⌉₊)]
  have hs (k : ℕ) : (∑ a, if f (name' a) = k then u else 0) =
      ∑ a, if f (name a) = k then u else 0 := by
    rw [← e.sum_comp]
    simp only [he]
  simp only [he, hs]

theorem slotCode_ok (name : A → ℕ) (hinj : Function.Injective name)
    {c u : ℝ} {Y : ℕ} (hY : 0 < Y) (hu : 0 < u) (he : u * Y ≤ 1)
    (h : ∑ _ : A, u ≤ c) : SlotOK name c Y u (slotCode name c Y u) := by
  apply epsilon_spec
  obtain ⟨s, hs, ht⟩ := delivery_slots (fun _ : A => ()) (fun _ => c) Y hY u hu he
    (fun _ => by simpa using h)
  refine ⟨Function.extend name s (fun _ => 0), ?_⟩
  simp only [SlotOK, hinj.extend_apply]
  exact ⟨hs, fun k => by simpa using ht () k⟩

abbrev LinkFiber (good : U → Prop) (edge : U → W) (i : W) := {a : {a // good a} // edge a.val = i}

variable [Fintype U] (good : U → Prop) (edge : U → W) (cap : W → ℝ) (Y : ℕ) (u : ℝ) (ln : U → ℕ)

def slotsAt (i : W) :=
  slotCode (fun a : LinkFiber good edge i => ln a.val.val) (cap i) Y u

theorem assign_slots (hY : 0 < Y) (hu : 0 < u) (he : u * Y ≤ 1)
    (hi : ∀ i, Function.Injective (fun a : LinkFiber good edge i => ln a.val.val))
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i) :
    ∃ slot : ∀ a : {a // good a}, Fin ⌈cap (edge a.val) * Y / 8⌉₊,
      (∀ a, (slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val)) ∧
      (∀ i k, (∑ a : {a // good a}, if edge a.val = i ∧ (slot a).val = k then u else 0) * Y ≤ 9) := by
  have ht (i : W) : ∑ _ : LinkFiber good edge i, u ≤ cap i := by
    apply le_trans _ (hd i)
    rw [sub_sum (fun a : {a // good a} => edge a.val = i) (fun _ => u),
      sub_sum good (fun a => if edge a = i then u else 0)]
    unfold push
    apply sum_le_sum
    intro a _
    dsimp only
    split_ifs <;> rfl
  have hs (i : W) := slotCode_ok _ (hi i) hY hu he (ht i)
  let f := slotsAt good edge cap Y u ln
  let s (a : {a // good a}) : Fin ⌈cap (edge a.val) * Y / 8⌉₊ :=
    ⟨f (edge a.val) (ln a.val), (hs (edge a.val)).1 ⟨a, rfl⟩⟩
  refine ⟨s, fun _ => rfl, fun i k => ?_⟩
  have hb := (hs i).2 k
  change (∑ a : LinkFiber good edge i, if f i (ln a.val.val) = k then u else 0) * Y ≤ 9 at hb
  rw [sub_sum (fun a : {a // good a} => edge a.val = i)
    (fun a => if f i (ln a.val) = k then u else 0)] at hb
  convert hb using 2
  apply sum_congr rfl
  intro a _
  by_cases ha : edge a.val = i <;> simp [ha, s]

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

/-! # A reset delivery determined entirely by named local data -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Classical Finset
variable {P U X W : Type} [Fintype P] [Fintype U] {Y w : ℕ}
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}

abbrev Base (leaf : P → X) (x : X) := {p // leaf p = x}

private def siteData
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Site (Base leaf x) (GoodEnd leaf point good x) Y :=
  ⟨fun t => on t.val, fun q => en q.val.1.val q.val.2, fun t => l t.val,
   fun q => on (point q.val.1.val q.val.2),
   fun q => out x (portOf leaf point good edge outLeaf cap Y agree slot q)⟩

def site (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Site (Base leaf x) (GoodEnd leaf point good x) Y :=
  siteData m.agree m.slot out l on en x

variable [NeZero Y] [NeZero w]

def schedule (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Route Y w :=
  route (site m on en x) w u

structure Local (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ) : Prop where
  slot_eq : ∀ a, (m.slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val)
  terminal_eq : ∀ x (t : Base leaf x), m.terminal t.val = (schedule m on en x).terminal (on t.val)
  layers_eq : ∀ x, m.layers x = (schedule m on en x).layers
  config_eq : ∀ x i, m.config x i = (schedule m on en x).config i.val
  lane_eq : ∀ x q, ((m.lane x q).1.val, (m.lane x q).2) =
    (schedule m on en x).lane (en q.val.1.val q.val.2)

private theorem assemble (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ)
    (hslot : ∀ a, (slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val))
    (hs : ∀ x,
      let T := siteData agree slot out l on en x
      RouteOK T u (route T w u)) :
    ∃ m : Delivery leaf point good edge outLeaf cap Y w out l u, Local m ln on en := by
  let T := siteData agree slot out l on en
  let v x := route (T x) w u
  have hv (x) : RouteOK (T x) u (v x) := hs x
  let t (p : P) := (v (leaf p)).terminal (on p)
  let E := GoodEnd leaf point good
  let raw x (q : E x) := (v x).lane ((T x).contact q)
  let j (x : X) (q : E x) : Fin (v x).layers × Fin w :=
    (⟨(raw x q).1, (hv x).bound q⟩, (raw x q).2)
  have ht x (a : Base leaf x) : t a.val = (v x).terminal (on a.val) := by
    unfold t; rw [a.property]
  have he x (q : E x) : t (point q.val.1.val q.val.2) = (v x).terminal ((T x).input q) :=
    ht x ⟨_, q.property⟩
  let m : Delivery leaf point good edge outLeaf cap Y w out l u := {
    agree := agree
    slot := slot
    terminal := t
    layers := fun x => (v x).layers
    config := fun x i => (v x).config i.val
    lane := j
    load := by
      intro x i
      have h := (hv x).load i
      change (∑ a : Base leaf x, if (v x).terminal (on a.val) = i then l a.val else 0) * Y ≤ 3 at h
      simp_rw [← ht x] at h
      rw [sub_sum (fun p => leaf p = x) (fun p => if t p = i then l p else 0)] at h
      simpa only [push, Prod.mk.injEq, ite_and] using h
    cost := fun x => (hv x).cost
    empty := fun x => (hv x).empty
    routes := fun x q => by rw [he]; exact (hv x).route q
    input := fun x => by
      intro a b h
      apply (hv x).input
      simp only [he, Prod.mk.injEq] at h
      exact Prod.ext h.1 (congrArg (fun p : Fin (v x).layers × Fin w => (p.1.val, p.2)) h.2)
    output := fun x => by
      intro a b h
      apply (hv x).output
      obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext ha (congrArg (fun p : Fin (v x).layers × Fin w => (p.1.val, p.2)) hb)
  }
  exact ⟨m, hslot, ht, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The locations of every slot, terminal and layer are selected from
the local names and data alone. -/
theorem deliver (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
    (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y w : ℕ) [NeZero Y] [NeZero w]
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ) (u : ℝ)
    (hY : 0 < Y) (hw : 0 < w) (hu : 0 < u) (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (total : ∀ x, push leaf l x ≤ 2) (item : ∀ p, 0 ≤ l p ∧ l p * Y ≤ 1)
    (hs : ∀ p, push (Function.uncurry point) (fun _ => u) p ≤ l p)
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ)
    (hl : ∀ i, Function.Injective (fun a : LinkFiber good edge i => ln a.val.val))
    (ho : ∀ x, Function.Injective (fun t : Base leaf x => on t.val))
    (he : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x => en q.val.1.val q.val.2)) :
    ∃ m : Delivery leaf point good edge outLeaf cap Y w out l u, Local m ln on en := by
  have hunit : u * Y ≤ 1 := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ hu.le).trans overhead
    exact_mod_cast (Nat.le_pow (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right (Y ^ 2) hw)
  obtain ⟨slot, hslot, hb⟩ := assign_slots good edge cap Y u ln hY hu hunit hl hd
  refine assemble agree slot ln on en hslot (fun x => ?_)
  let src (q : GoodEnd leaf point good x) : Base leaf x := ⟨point q.val.1.val q.val.2, q.property⟩
  let dst := portOf leaf point good edge outLeaf cap Y agree slot (x := x)
  have hbound := delivery_bound leaf point good edge outLeaf cap Y l u hu agree slot hs hb x
  exact route_ok src dst (out x) (fun t => l t.val) _ _ (ho x) (he x) u hu overhead
    ((sub_sum _ _).le.trans (total x)) (fun t => item t.val) hbound.1 hbound.2

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

/-! # Comparing the chosen slots and routes of two local deliveries -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Classical
variable {P U X W Q V Z K : Type} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  {Y w : ℕ} [NeZero Y] [NeZero w] {u : ℝ}
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ}
  {leaf' : Q → Z} {point' : V → Bool → Q} {good' : V → Prop}
  {edge' : V → K} {outLeaf' : K → Bool → Z} {cap' : K → ℝ}
  {out' : ∀ x, Port outLeaf' cap' Y x ↪ Fin Y} {l' : Q → ℝ}
  {m : Delivery leaf point good edge outLeaf cap Y w out l u}
  {m' : Delivery leaf' point' good' edge' outLeaf' cap' Y w out' l' u}
  {ln : U → ℕ} {on : P → ℕ} {en : U → Bool → ℕ}
  {ln' : V → ℕ} {on' : Q → ℕ} {en' : V → Bool → ℕ}
  (hm : Local m ln on en) (hm' : Local m' ln' on' en')

include hm hm' in
theorem Local.slot_congr {i : W} {j : K} (e : LinkFiber good edge i ≃ LinkFiber good' edge' j)
    (h : ∀ a, ln' (e a).val.val = ln a.val.val) (hc : cap i = cap' j)
    (a : LinkFiber good edge i) : (m.slot a.val).val = (m'.slot (e a).val).val := by
  have he : slotsAt good' edge' cap' Y u ln' j = slotsAt good edge cap Y u ln i :=
    slotCode_eq _ _ _ _ _ _ e h hc.symm
  rw [hm.slot_eq, hm'.slot_eq, a.property, (e a).property, he, h]

variable {x : X} {y : Z} {e : Base leaf x ≃ Base leaf' y}
  {f : GoodEnd leaf point good x ≃ GoodEnd leaf' point' good' y}

structure Aligned (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (m' : Delivery leaf' point' good' edge' outLeaf' cap' Y w out' l' u)
    (e : Base leaf x ≃ Base leaf' y) (f : GoodEnd leaf point good x ≃ GoodEnd leaf' point' good' y) :
    Prop where
  terminal : ∀ p : Base leaf x, m.terminal p.val = m'.terminal (e p).val
  layers : m.layers x = m'.layers y
  config : ∀ (i : Fin (m.layers x)) (j : Fin (m'.layers y)), i.val = j.val → m.config x i = m'.config y j
  lane : ∀ q, ((m.lane x q).1.val, (m.lane x q).2) = ((m'.lane y (f q)).1.val, (m'.lane y (f q)).2)

omit [Fintype U] [Fintype V] in
theorem schedule_eq (h : Match (site m on en x) (site m' on' en' y) e f) :
    schedule m on en x = schedule m' on' en' y := route_eq h u

include hm hm' in
theorem Local.compare (h : Match (site m on en x) (site m' on' en' y) e f) :
    Aligned m m' e f := by
  have hh := schedule_eq h
  constructor
  · intro p
    have he : on' (e p).val = on p.val := h.occurrence p
    rw [hm.terminal_eq x p, hm'.terminal_eq y (e p), hh, he]
  · rw [hm.layers_eq, hm'.layers_eq, hh]
  · intro i j he
    rw [hm.config_eq, hm'.config_eq, hh, he]
  · intro q
    have he : en' (f q).val.1.val (f q).val.2 = en q.val.1.val q.val.2 := h.contact q
    rw [hm.lane_eq, hm'.lane_eq, hh, he]

/-- Identify two sets of objects by common injective keys. -/
theorem equivalent {I J T : Type} (k : I → T) (l : J → T)
    (hk : Function.Injective k) (hl : Function.Injective l)
    (fwd : ∀ i, ∃ j, k i = l j) (bwd : ∀ j, ∃ i, l j = k i) :
    ∃ e : I ≃ J, ∀ i, l (e i) = k i := by
  choose e he using fwd
  have hi : Function.Injective e := fun i j h => hk (by rw [he, he, h])
  have hs : Function.Surjective e := by
    intro j
    obtain ⟨i, h⟩ := bwd j
    exact ⟨i, hl ((he i).symm.trans h.symm)⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, fun i => (he i).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

/-!
# Local identifiers for the reset election

Within a single leaf the old block and stub determine the incident
unit. A reserved link can therefore use the outgoing stub to choose
the same lane at both of its endpoints.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h u a k Δ D : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj}
  (p : S.Posting r G) (hu : 0 < u)
  {l : G.V → Cell h → ℝ} {v g ε : ℝ}

abbrev demands (G : HostNet F L h u) := coreDemands G.ix G.edge

variable (Z : Schedule (demands G) G.N (resetDelay G.C Δ D) a k l v g ε)

def occName (p : G.V × Cell h) : ℕ := (cellIndex h p.2).val

def endName (i : G.E) (t : Bool) := Encodable.encode (cellIndex h (G.ix i), p.stub i t, t)

def linkName (i : G.E) := endName p i false

omit [Field F] in
theorem occName_inj (x : Site G.V h) :
    Function.Injective (fun z : {q // Z.leaf q = x} => occName (G := G) z.val) := by
  intro t r he
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : Site G.V h => z.1) (t.property.trans r.property.symm))
    ((cellIndex h).injective (Fin.ext he))

omit [Field F] in
theorem point_side (i : G.E) (t : Bool) : ((demands G).point i t).1 = Scheme.side G i t := by
  cases t <;> rfl

include hu

theorem endName_inj (x : Site G.V h) :
    Function.Injective (fun z : GoodEnd Z.leaf (demands G).point Z.good x =>
      endName p z.val.1.val z.val.2) := by
  rintro ⟨⟨⟨i, hi⟩, t⟩, h₁⟩ ⟨⟨⟨j, hj⟩, t'⟩, h₂⟩ he
  obtain ⟨hb, hs⟩ := Prod.mk.inj (Encodable.encode_injective he)
  obtain ⟨hs, rfl⟩ := Prod.mk.inj hs
  have hh : ((demands G).point i t).1 = ((demands G).point j t).1 :=
    congrArg (fun z : Site G.V h => z.1) (h₁.trans h₂.symm)
  rw [point_side, point_side] at hh
  have := p.stub_unique hu i j t hh ((cellIndex h).injective hb) hs
  subst j
  rfl

theorem linkName_inj (z : Link Z.base (demands G).ends) :
    Function.Injective (fun i : {q : {e // Z.good e} // Z.link q.val = z} => linkName p i.val.val) := by
  intro i j he
  obtain ⟨hb, hs⟩ := Prod.mk.inj (Encodable.encode_injective he)
  have hh : G.src i.val.val = G.src j.val.val :=
    congrArg (fun q => q.1.val.1) (i.property.trans j.property.symm)
  exact Subtype.ext (Subtype.ext (p.stub_unique hu _ _ false hh
    ((cellIndex h).injective hb) (Prod.mk.inj hs).1))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # A normalized schedule and its deterministic reset delivery -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

structure Setup {F : Type} [Field F] (S : Scheme F) (h u a Δ D Y w : ℕ) (B' : ℝ) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L h u
  r : S.format.obj
  post : S.Posting r G
  chart : Chart G.C S.d
  k : ℕ
  g : ℝ
  ε : ℝ
  Z : Schedule (demands G) G.N (resetDelay G.C Δ D) a k
    (fun v i => G.load v i / B') ((u : ℝ) / B') g ε
  bound : ∀ x, Nonempty (Chart.Ports (relHi a Z.depth) Z.capacity Y x ↪ Fin Y)
  hu : 0 < u
  hB : 0 < B'
  hΔ : 0 < Δ
  deg : ∀ v, (G.C v).card ≤ Δ
  space : Y ^ 2 * w ≤ 2 ^ k
  unit : (u : ℝ) / B' ≤ 1 / (2 : ℝ) ^ k

attribute [instance] Setup.finite

namespace Setup
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B')

def plugs : U.Z.Plugs Y := U.chart.plugs U.G.cs (relHi a U.Z.depth) U.Z.capacity U.bound

def pins (x : Site U.G.V (h - a) × Fin Y) := U.chart.treePin U.hΔ U.deg x

variable [NeZero Y] [NeZero w]

private theorem exists_local :
    ∃ v : U.Z.Dispatch U.plugs w, Dispatch.Local v (linkName U.post) (occName (G := U.G))
      (endName U.post) := by
  have hspace : (Y : ℝ) ^ 2 * w ≤ (2 : ℝ) ^ U.k := by exact_mod_cast U.space
  have hY : (Y : ℝ) ≤ (2 : ℝ) ^ U.k := hspace.trans' (by
    exact_mod_cast (Nat.le_pow (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right (Y ^ 2) (NeZero.pos w)))
  have ho : (Y : ℝ) ^ 2 * w * ((u : ℝ) / B') ≤ 1 :=
    (mul_le_mul_of_nonneg_right hspace U.Z.width.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp U.unit)
  apply Dispatch.deliver _ _ _ _ _ _ _ _ _ _ _ (NeZero.pos Y) (NeZero.pos w) U.Z.width ho
    U.Z.routes U.Z.at_leaf
  · rintro ⟨v, x⟩
    obtain ⟨hl, hh⟩ := U.Z.sizes v x
    exact ⟨hl, (mul_le_mul_of_nonneg_left hY hl).trans ((le_div_iff₀ (by positivity)).mp hh)⟩
  · exact fun p => U.Z.mass p.1 p.2
  · exact U.Z.at_link
  · exact linkName_inj U.post U.hu U.Z
  · exact occName_inj U.Z
  · exact endName_inj U.post U.hu U.Z

def delivery : U.Z.Dispatch U.plugs w := U.exists_local.choose

theorem local_delivery : Dispatch.Local U.delivery (linkName U.post)
    (occName (G := U.G)) (endName U.post) := U.exists_local.choose_spec

end Setup
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Agreement of reset inputs at two hosts within one mixer group -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (σ : Cell a) (v : U.G.V) (z : V.G.V)

abbrev contact (e : U.G.E) : CoreContact U.G.C := (demands U.G).contact e

theorem ends (e : U.G.E) (t : Bool) : unitEnds (U.contact e) t = Scheme.side U.G e t :=
  point_side e t

structure Related (t : Bool) (e : U.G.E) (f : V.G.E) : Prop where
  ix : U.G.ix e = V.G.ix f
  stub : ∀ b, U.post.stub e b = V.post.stub f b
  label : U.chart.label v (Scheme.side U.G e (!t)) = V.chart.label z (Scheme.side V.G f (!t))

def Maps := ∀ e t, U.Z.good e → U.Z.group (U.G.ix e) = σ → Scheme.side U.G e t = v →
  ∃ f, V.Z.good f ∧ Scheme.side V.G f t = z ∧ Related U V v z t e f

structure Agree : Prop where
  mix : U.Z.π = V.Z.π
  leaf : ∀ j, U.Z.group j = σ → (U.Z.leaf (v, j)).2 = (V.Z.leaf (z, j)).2
  load : ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j
  reserves : U.chart.Reserves U.Z.capacity V.chart V.Z.capacity U.Z.base V.Z.base v z
  reserves' : V.chart.Reserves V.Z.capacity U.chart U.Z.capacity V.Z.base U.Z.base z v
  fwd : Maps U V σ v z
  bwd : Maps V U σ z v

variable {U V σ v z} {t : Bool} {e : U.G.E} {f : V.G.E}

theorem Related.symm (r : Related U V v z t e f) : Related V U z v t f e :=
  ⟨r.ix.symm, fun b => (r.stub b).symm, r.label.symm⟩

theorem Related.name (r : Related U V v z t e f) (b : Bool) :
    endName U.post e b = endName V.post f b := by rw [endName, endName, r.ix, r.stub]

theorem Agree.group (c : Agree U V σ v z) (j : Cell h) : U.Z.group j = V.Z.group j := by
  unfold Schedule.group
  rw [c.mix]

theorem Agree.symm (c : Agree U V σ v z) : Agree V U σ z v :=
  ⟨c.mix.symm, fun j hj => (c.leaf j ((c.group j).trans hj)).symm,
   fun j hj => (c.load j ((c.group j).trans hj)).symm, c.reserves', c.reserves, c.bwd, c.fwd⟩

theorem Agree.relative (c : Agree U V σ v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity (relBase a U.Z.base) (relBase a V.Z.base) v z := by
  intro q t ht
  obtain ⟨q', h₁, h₂, h₃, h₄⟩ := c.reserves q t ht
  exact ⟨q', h₁, h₂, fun i => congrArg (· - a) (h₃ i), h₄⟩

theorem unique_contact {x y : CoreContact U.G.C} (hx : unitEnds x t = v) (hy : unitEnds y t = v)
    (he : U.chart.label v (unitEnds x (!t)) = U.chart.label v (unitEnds y (!t))) : x = y := by
  apply Chart.contact_ext _ _ t (hx.trans hy.symm)
  exact U.chart.inj _ (Finset.mem_insert_of_mem (hx ▸ Chart.partner_mem U.G.cs x t))
    (Finset.mem_insert_of_mem (hy ▸ Chart.partner_mem U.G.cs y t)) he

theorem Agree.contact (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.Matches U.Z.base V.Z.base (U.contact e) (V.contact f) ∧
      U.Z.capacity (U.contact e) = V.Z.capacity (V.contact f) := by
  obtain ⟨q, hq, hn, hd, hc⟩ := c.reserves (U.contact e) t ((U.ends e t).trans he)
  have h : q = V.contact f := by
    apply unique_contact hq ((V.ends f t).trans hf)
    rw [← hn, U.ends, V.ends]
    exact r.label
  subst q
  exact ⟨hd, hc⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The scheduled reset uses the local pin and delivery elections -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (c : ℝ)

structure Fits : Prop where
  upper : Δ ≤ D
  full : ∀ v, (U.G.N v).card ≤ D
  nonneg : 0 ≤ c
  cost : (Fintype.card R.E : ℝ) ≤ c * Y * w
  small : Detour.steps (terminalWidth Δ Y) * U.ε ≤ 1

variable [NeZero Y] [NeZero w] {c}

def result (fits : U.Fits R c) :
    ResetResult F a U.G.N U.G.src U.G.dst U.G.ix U.G.load u B' (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y) :=
  (U.Z.result U.delivery R (NeZero.pos Y) (NeZero.pos w) U.hΔ fits.upper U.G.ns U.G.cs U.G.sub
    fits.full U.pins c fits.nonneg fits.cost fits.small).unscale U.hB

abbrev graph (fits : U.Fits R c) := U.G.afterReset (U.result R fits)

theorem bounds (fits : U.Fits R c) {σ : ℝ} (slack : B' * (Fintype.card U.G.V * 2 ^ a : ℕ) ≤ σ) :
    let Q := U.graph R fits
    (∀ x y, Q.diagram.eval x y = U.G.diagram.eval x y) ∧
    Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card U.G.V ∧
    Q.Bounded 3 (3 + terminalWidth D Y) (89 * B') ∧
    Q.X ≤ resetWidth c w * (σ + 2 * U.G.X + 2 * U.L.Z) ∧ U.G.Preserves Q ∧
    Q.mass = U.G.mass + 2 * U.G.X ∧ U.G.Tracks Q (resetPositions R Δ + 1) := by
  let q := U.result R fits
  exact ⟨q.eval_contract _, q.positions, U.G.afterReset_spec q
    (by unfold resetWidth; have := fits.nonneg; positivity) slack⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-!
# Agreement through a bounded reset neighborhood

Neighbor names and capacities are shared across groups. Occurrence
labels and unit counts are needed only inside the current group.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev Relation := ℕ → U.G.V → V.G.V → Prop

abbrev flip {U V : Setup S h u a Δ D Y w B'} (R : Relation U V) : Relation V U := fun k x y => R k y x

abbrev amount := (demands U.G).amounts ((u : ℝ) / B')
abbrev score (x : U.G.V) (j : Cell h) := U.G.load x j / B'
abbrev delay := resetDelay U.G.C Δ D

include U in
theorem groups : a ≤ h := (Nat.le_add_right _ _).trans U.Z.block

variable (σ : Cell a) (R : Relation U V)

def Siblings (k : ℕ) (v : U.G.V) (z : V.G.V) : Prop :=
  ∀ (c : CoreContact U.G.C) t, unitEnds c t = v → ∃ c' : CoreContact V.G.C,
    unitEnds c' t = z ∧ R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t)) ∧
    U.chart.label v (unitEnds c (!t)) = V.chart.label z (unitEnds c' (!t)) ∧
    U.Z.capacity c = V.Z.capacity c' ∧
    ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j

structure SurveySide (n : ℕ) : Prop where
  mix : U.Z.π = V.Z.π
  base : ∀ k v z, R k v z → k ≤ n → U.Z.base v = V.Z.base z
  data : ∀ k v z, R k v z → k ≤ n → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j
  edges : ∀ k v z, R k v z → k < n → ∀ t ∈ U.G.N v, 16 * U.delay v t < h - a →
    0 < U.delay v t ∧ ∃ t' ∈ V.G.N z, U.delay v t = V.delay z t' ∧ R (k + 1) t t'
  siblings : ∀ k v z, R k v z → k < n → U.Siblings V σ R k v z
  hits : ∀ k v z, R k v z → k < n → ∀ e t, U.Z.group (U.G.ix e) = σ → Scheme.side U.G e t = v →
    ∃ f, Scheme.side V.G f t = z ∧ Related U V v z t e f ∧
      R (k + 1) (Scheme.side U.G e (!t)) (Scheme.side V.G f (!t))

structure Survey (n : ℕ) : Prop where
  fwd : SurveySide U V σ R n
  bwd : SurveySide V U σ (flip R) n

variable {U V σ R} {n k : ℕ} {v : U.G.V} {z : V.G.V}

theorem Survey.symm (p : Survey U V σ R n) : Survey V U σ (flip R) n := ⟨p.bwd, p.fwd⟩

namespace SurveySide
variable (p : SurveySide U V σ R n)
include p

theorem group (j : Cell h) : U.Z.group j = V.Z.group j := by unfold Schedule.group; rw [p.mix]

theorem spread (hk : k + (h - a) ≤ n) :
    Forward U.groups U.Z.π.toEquiv σ (fun i => R (k + i))
      U.G.N V.G.N (fun v w => 8 * U.delay v w) (fun v w => 8 * V.delay v w) U.score V.score := by
  constructor
  · intro v x
    exact (U.Z.sizes v x).2.trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [one_mul]
      exact one_le_pow₀ (by norm_num))
  · intro i v z hR hi x hx
    exact congrArg (·/B') (p.data (k + i) v z hR (by omega) x hx)
  · intro i v z hR hi t ht hd
    obtain ⟨hq, t', ht', he, hr⟩ := p.edges (k + i) v z hR (by omega) t ht (by omega)
    exact ⟨by omega, t', ht', congrArg (8*·) he, hr⟩

theorem matchBase (hk : k < n) (hR : R k v z) {c : CoreContact U.G.C} {c' : CoreContact V.G.C}
    {t : Bool} (he : unitEnds c t = v) (he' : unitEnds c' t = z)
    (hp : R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t))) : Chart.Matches U.Z.base V.Z.base c c' := by
  intro b
  by_cases hb : b = t
  · rw [hb, he, he']
    exact p.base _ _ _ hR hk.le
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact p.base _ _ _ hp hk

theorem reserves (hk : k < n) (hR : R k v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity U.Z.base V.Z.base v z := by
  intro c t hc
  obtain ⟨c', hc', hp, he, hw, _⟩ := p.siblings _ _ _ hR hk c t hc
  exact ⟨c', hc', he, p.matchBase hk hR hc hc' hp, hw⟩

theorem contacts (hk : k < n) (hR : R k v z) :
    Contacts U.groups U.Z.π.toEquiv σ U.Z.base unitEnds U.amount U.Z.capacity
      V.Z.base unitEnds V.amount V.Z.capacity v z := by
  intro c t hc
  obtain ⟨c', hc', hp, _, hw, hs⟩ := p.siblings _ _ _ hR hk c t hc
  exact ⟨c', hc', (p.matchBase hk hR hc hc' hp).depth, hw, hs⟩

theorem failed (hk : k + (h - a) + 1 ≤ n) (hR : R k v z) {x : Cell h} (hx : U.Z.group x = σ) :
    U.Z.failed (U.Z.baseOf (v, x)) → V.Z.failed (V.Z.baseOf (z, x)) := by
  have hf := (p.spread (k := k) (by omega)).failed hR (U.Z.lo v) (p.base k v z hR (by omega))
    U.Z.depth V.Z.depth (p.contacts (by omega) hR) hx
  unfold Schedule.failed Schedule.baseOf
  rw [← p.mix]
  exact hf

end SurveySide

private theorem ancestor_pack {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (e : i = j) (x : Cell h) :
    (⟨⟨i, by omega⟩, ancestor hi x⟩ : Schedule.Address h) = ⟨⟨j, by omega⟩, ancestor hj x⟩ := by cases e; rfl

namespace Survey
variable (p : Survey U V σ R n)
include p

theorem leaf (hk : k + (h - a) ≤ n) (hR : R k v z) {x : Cell h} (hx : U.Z.group x = σ) :
    (U.Z.leaf (v, x)).2 = (V.Z.leaf (z, x)).2 := by
  have hf := p.fwd.spread hk
  have hg := p.bwd.spread hk
  rw [← p.fwd.mix] at hg
  have hs := split_eq hf hg hR hR (U.Z.lo v) (p.fwd.base k v z hR (by omega)) x hx
  unfold Schedule.leaf leafSite Schedule.mark
  rw [← p.fwd.mix]
  exact ancestor_pack _ _ (depth_eq (U.Z.π x) hs) _

theorem good (hk : k + (h - a) + 2 ≤ n) {e : U.G.E} {f : V.G.E} {t : Bool} (he : U.G.ix e = V.G.ix f)
    (hR : R k (Scheme.side U.G e t) (Scheme.side V.G f t))
    (hh : R (k + 1) (Scheme.side U.G e (!t)) (Scheme.side V.G f (!t)))
    (hx : U.Z.group (U.G.ix e) = σ) : U.Z.good e ↔ V.Z.good f := by
  have hx' : V.Z.group (U.G.ix e) = σ := (p.fwd.group _).symm.trans hx
  have eq (b : Bool) : U.Z.failed (U.Z.baseOf ((demands U.G).point e b)) ↔
      V.Z.failed (V.Z.baseOf ((demands V.G).point f b)) := by
    have hm : ∃ m ≤ k + 1, R m (Scheme.side U.G e b) (Scheme.side V.G f b) := by
      by_cases hb : b = t
      · exact ⟨k, by omega, hb ▸ hR⟩
      have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
      exact ⟨k + 1, le_rfl, this ▸ hh⟩
    obtain ⟨m, hm, hr⟩ := hm
    have hh' := p.fwd.failed (k := m) (by omega) hr hx
    have hh'' := p.bwd.failed (k := m) (by omega) hr hx'
    have key {U : Setup S h u a Δ D Y w B'} (e : U.G.E) :
        (demands U.G).point e b = (Scheme.side U.G e b, U.G.ix e) := Prod.ext (point_side e b) rfl
    rw [key, key, ← he]
    exact ⟨hh', hh''⟩
  exact forall_congr' fun t => not_congr (eq t)

theorem units (hk : k + (h - a) + 2 ≤ n) (hR : R k v z) : Maps U V σ v z := by
  intro e t good hx hv
  obtain ⟨f, hz, r, hr⟩ := p.fwd.hits _ _ _ hR (by omega) e t hx hv
  refine ⟨f, ?_, hz, r⟩
  apply (p.good hk r.ix _ hr hx).mp good
  rw [hv, hz]
  exact hR

theorem agree (hk : k + (h - a) + 2 ≤ n) (hR : R k v z) : Agree U V σ v z :=
  ⟨p.fwd.mix, fun _ hx => p.leaf (by omega) hR hx, p.fwd.data _ _ _ hR (by omega),
    p.fwd.reserves (by omega) hR, p.bwd.reserves (by omega) hR, p.units hk hR, p.symm.units hk hR⟩

end Survey
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # A common system of local host names for two reset regions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Region : Prop extends Survey U V σ R n where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  labels : ∀ {k v z v' z'}, k < n → R k v z → R n v' z' →
    U.chart.label v v' = V.chart.label z z'

variable {U V σ R n}

theorem Region.symm (p : Region U V σ R n) : Region V U σ (flip R) n :=
  ⟨p.toSurvey.symm, fun h r => p.widen h r, fun r s => (p.same r s).symm,
    fun h r s => (p.labels h r s).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Spans -/

/-!
# Replacing directed wires by chains of equality tests

An old table and arbitrarily many equality tests may occupy a
station simultaneously. Testing consecutive bits on every chain
gives exactly one extension of each original assignment.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Finset
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (V : Type)

structure Chain where
  owner : G.V → V
  turns : G.E → ℕ
  node : G.E → ℕ → V
  start : ∀ e, node e 0 = owner (G.source e)
  finish : ∀ e, node e (turns e + 1) = owner (G.target e)

namespace Chain
variable {G V} (C : Chain G V)

abbrev Edge := Σ e, Fin (C.turns e + 1)
abbrev Turn := Σ e, Fin (C.turns e)

def before (t : C.Turn) : C.Edge := ⟨t.1, t.2.castSucc⟩
def after (t : C.Turn) : C.Edge := ⟨t.1, t.2.succ⟩
def joint (t : C.Turn) := C.node t.1 (t.2.val + 1)
def first (e : G.E) : C.Edge := ⟨e, 0⟩
def last (e : G.E) : C.Edge := ⟨e, Fin.last _⟩

def src : slots x ⊕ C.Edge → V
  | .inl i => C.owner (G.src.symm (.inl i)).1
  | .inr e => C.node e.1 e.2.val

def dst : slots y ⊕ C.Edge → V
  | .inl i => C.owner (G.dst.symm (.inl i)).1
  | .inr e => C.node e.1 (e.2.val + 1)

def left (p : slots x ⊕ G.E) := p.map id C.first
def right (p : slots y ⊕ G.E) := p.map id C.last

theorem src_left (p : slots x ⊕ G.E) : C.src (C.left p) = C.owner (G.src.symm p).1 := by
  cases p <;> first | rfl | exact C.start _

theorem dst_right (p : slots y ⊕ G.E) : C.dst (C.right p) = C.owner (G.dst.symm p).1 := by
  cases p <;> first | rfl | exact C.finish _

variable [Field F]

def factor (v : V) (a : slots x ⊕ C.Edge → Bool) (b : slots y ⊕ C.Edge → Bool) :=
  (∏ w : {w // C.owner w = v}, G.weight w (a ∘ C.left) (b ∘ C.right)) *
  (∏ t : {t // C.joint t = v}, if b (.inr (C.before t)) = a (.inr (C.after t)) then (1 : F) else 0)

theorem local_factor : Diagram.Local C.src C.dst C.factor := by
  intro v a b a' b' ha hb
  unfold factor
  refine congrArg₂ (· * ·) (prod_congr rfl fun w _ => ?_) (prod_congr rfl fun t _ => ?_)
  · exact G.local_weight _ _ _ _ _
      (fun p hp => ha _ ((C.src_left p).trans ((congrArg C.owner hp).trans w.property)))
      (fun p hp => hb _ ((C.dst_right p).trans ((congrArg C.owner hp).trans w.property)))
  · rw [hb (.inr (C.before t)) t.property, ha (.inr (C.after t)) t.property]

variable [Fintype V]
abbrev graph := Diagram.ofLocal C.src C.dst C.factor

def original : G.End → C.graph.End := Sum.map C.left C.right

theorem station_original (i : G.End) : C.graph.station (C.original i) = C.owner (G.station i) := by
  cases i <;> first | exact C.src_left _ | exact C.dst_right _

private def consistent (z : C.Edge → Bool) := ∀ t, z (C.before t) = z (C.after t)

omit [Fintype V] [Field F] in
private theorem constant (z : C.Edge → Bool) (hz : C.consistent z) (e : C.Edge) :
    z e = z (C.first e.1) := by
  obtain ⟨e, k⟩ := e
  induction k using Fin.induction with
  | zero => rfl
  | succ i hi => exact (hz ⟨e, i⟩).symm.trans hi

private def repeatBits : (G.E → Bool) ≃ {z : C.Edge → Bool // C.consistent z} where
  toFun z := ⟨fun e => z e.1, fun _ => rfl⟩
  invFun z := z.val ∘ C.first
  left_inv _ := rfl
  right_inv z := Subtype.ext (funext fun e => (C.constant z.val z.property e).symm)

private theorem product (a : Val x) (b : Val y) (z : C.Edge → Bool) :
    (∏ v, C.graph.vertex a b z v) =
      if C.consistent z then ∏ v, G.vertex a b (z ∘ C.first) v else 0 := by
  have he (v : V) : C.graph.vertex a b z v =
      C.factor v (Sum.elim (bits x a) z) (Sum.elim (bits y b) z) :=
    Diagram.vertex_ofLocal _ _ _ C.local_factor a b z v
  simp only [he, factor, prod_mul_distrib]
  change (_ * ∏ v, ∏ t : {t // C.joint t = v}, if z (C.before t) = z (C.after t) then (1 : F) else 0) = _
  rw [Fintype.prod_fiberwise C.owner (fun v => G.weight v _ _),
    Fintype.prod_fiberwise C.joint (fun t => if z (C.before t) = z (C.after t) then (1 : F) else 0)]
  by_cases h : C.consistent z
  · rw [if_pos h]
    have hl : Sum.elim (bits x a) z ∘ C.left = Sum.elim (bits x a) (z ∘ C.first) := by
      funext p; cases p <;> rfl
    have hr : Sum.elim (bits y b) z ∘ C.right = Sum.elim (bits y b) (z ∘ C.first) := by
      funext p; cases p with
      | inl _ => rfl
      | inr e => exact C.constant z h (C.last e)
    simp only [show ∀ t, z (C.before t) = z (C.after t) from h, ite_true, prod_const_one, mul_one, hl, hr]
    rfl
  · rw [if_neg h]
    obtain ⟨t, ht⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ t) (if_neg ht), mul_zero]

theorem eval : C.graph.eval = G.eval := by
  let : DecidableEq C.Edge := Classical.typeDecidableEq _
  funext a b
  unfold Diagram.eval
  simp only [C.product]
  rw [← sum_filter]
  refine (sum_subtype (p := C.consistent) (F := inferInstance) _ mem_filter_univ (fun z => ∏ v, G.vertex a b (z ∘ C.first) v)).trans ?_
  exact (Fintype.sum_equiv C.repeatBits _ _ (fun _ => rfl)).symm

end Chain
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Original and relay ports on a network of chains -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]

def tip (G : Diagram F x y) (e : G.E) (b : Bool) : G.End :=
  cond b (.inr (.inr e)) (.inl (.inr e))

def endpoint (G : Diagram F x y) (e : G.E) (b : Bool) := cond b (G.target e) (G.source e)

omit [Field F] in
theorem station_tip (e : G.E) (b : Bool) : G.station (tip G e b) = endpoint G e b := by cases b <;> rfl

omit [Field F] in
theorem side_tip (e : G.E) (b : Bool) : (tip G e b).isRight = b := by cases b <;> rfl

omit [Field F] in
theorem tip_inj {e e' : G.E} {b b' : Bool} (h : tip G e b = tip G e' b') : e = e' ∧ b = b' := by
  cases b <;> cases b' <;> cases h <;> exact ⟨rfl, rfl⟩

namespace Chain
variable (C : Chain G V)
local notation "H" => C.graph

def relay (t : C.Turn) (b : Bool) : (H).End :=
  cond b (.inr (.inr (C.before t))) (.inl (.inr (C.after t)))

theorem station_relay (t : C.Turn) (b : Bool) : (H).station (C.relay t b) = C.joint t := by
  cases b <;> rfl

theorem side_relay (t : C.Turn) (b : Bool) : (C.relay t b).isRight = b := by cases b <;> rfl

theorem side_original (e : G.End) : (C.original e).isRight = e.isRight := by cases e <;> rfl

abbrev Place := G.End ⊕ C.Turn × Bool

def use : C.Place → (H).End := Sum.elim C.original (Function.uncurry C.relay)

def parse : (H).End → C.Place
  | .inl (.inl i) => .inl (.inl (.inl i))
  | .inr (.inl i) => .inl (.inr (.inl i))
  | .inl (.inr ⟨e, k⟩) => Fin.cases (.inl (tip G e false)) (fun j => .inr (⟨e, j⟩, false)) k
  | .inr (.inr ⟨e, k⟩) => Fin.lastCases (.inl (tip G e true)) (fun j => .inr (⟨e, j⟩, true)) k

theorem parse_original (e : G.End) : C.parse (C.original e) = .inl e := by
  rcases e with (i|e)|(j|e) <;> first | rfl | simp [original, right, last, parse, tip]

theorem parse_relay (t : C.Turn) (b : Bool) : C.parse (C.relay t b) = .inr (t, b) := by
  cases b
  · exact Fin.cases_succ _
  · simp [relay, before, parse]

def positions : C.Place ≃ (H).End where
  toFun := C.use
  invFun := C.parse
  left_inv
    | .inl e => C.parse_original e
    | .inr (t, b) => C.parse_relay t b
  right_inv := by
    rintro ((i|⟨e, k⟩)|(j|⟨e, k⟩))
    · rfl
    · induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        change C.use (C.parse (C.relay ⟨e, k⟩ false)) = _
        rw [parse_relay]; rfl
    · rfl
    · induction k using Fin.lastCases with
      | last =>
        change C.use (C.parse (C.original (tip G e true))) = _
        rw [parse_original]; rfl
      | cast k =>
        change C.use (C.parse (C.relay ⟨e, k⟩ true)) = _
        rw [parse_relay]; rfl

theorem cases_end (e : (H).End) :
    (∃ q, e = C.original q) ∨ (∃ t b, e = C.relay t b) := by
  obtain ⟨q | ⟨t, b⟩, rfl⟩ := C.positions.surjective e
  · exact .inl ⟨q, rfl⟩
  · exact .inr ⟨t, b, rfl⟩

def value (G : Diagram F x y) (v : G.V) (z : G.End → Bool) :=
  Transcript.sample (G.table v) (fun i => z (G.portEquiv ⟨v, i⟩))

theorem test (v : V) (z : (H).End → Bool) :
    value H v z = (∏ w : {w // C.owner w = v}, value G w (z ∘ C.original)) *
      if ∀ t, C.joint t = v → z (C.relay t true) = z (C.relay t false) then 1 else 0 := by
  change (H).weight v (z ∘ Sum.inl) (z ∘ Sum.inr) = _
  rw [Diagram.weight_ofLocal _ _ _ C.local_factor]
  apply congrArg₂ (· * ·)
  · rfl
  · change (∏ t : {t // C.joint t = v}, if z (C.relay t true) = z (C.relay t false) then (1 : F) else 0) = _
    split
    · rename_i h
      exact prod_eq_one (fun t _ => if_pos (h _ t.property))
    · rename_i h
      push Not at h
      obtain ⟨t, hv, ht⟩ := h
      exact prod_eq_zero (mem_univ ⟨t, hv⟩) (if_neg ht)

end Chain
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Anchors for reading labels at relay sites

All routes joining the same ordered pair follow the same simple
path. Each intermediate site belongs to the tree of just one old
station, whose span numbers therefore identify every passing wire.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  (C : Chain G V)

structure Frame where
  root : V → V
  one : Function.Injective C.owner
  fix : ∀ v, root (C.owner v) = C.owner v
  agrees : ∀ e e', G.source e = G.source e' → G.target e = G.target e' →
    C.turns e = C.turns e' ∧ C.node e = C.node e'
  simple : ∀ e i j, i ≤ C.turns e + 1 → j ≤ C.turns e + 1 → C.node e i = C.node e j → i = j
  atJoint : ∀ t, root (C.joint t) = C.owner (G.source t.1) ∨ root (C.joint t) = C.owner (G.target t.1)

namespace Frame
variable {C} (f : C.Frame)

def side (t : C.Turn) := decide (f.root (C.joint t) = C.owner (G.target t.1))

omit [Field F] [Fintype V] in
theorem side_eq (t : C.Turn) : f.root (C.joint t) = C.owner (endpoint G t.1 (f.side t)) := by
  unfold side endpoint
  by_cases h : f.root (C.joint t) = C.owner (G.target t.1)
  · simp [h]
  · simp only [decide_eq_false h, Bool.cond_false]
    exact (f.atJoint t).resolve_right h

omit [Field F] [Fintype V] in
theorem away (t : C.Turn) : f.root (C.joint t) ≠ C.joint t := by
  intro e
  have h := t.2.isLt
  rcases f.atJoint t with hp|hp
  · have := f.simple t.1 (t.2.val + 1) 0 (by omega) (by omega) (e.symm.trans (hp.trans (C.start _).symm))
    omega
  · have := f.simple t.1 (t.2.val + 1) (C.turns t.1 + 1) (by omega) le_rfl
      (e.symm.trans (hp.trans (C.finish _).symm))
    omega

omit [Field F] [Fintype V] in
include f in
theorem joints {t t' : C.Turn} (e : t.1 = t'.1) (h : C.joint t = C.joint t') : t = t' := by
  obtain ⟨i, j⟩ := t
  obtain ⟨k, l⟩ := t'
  change i = k at e
  subst k
  have eq := f.simple i (j.val + 1) (l.val + 1) (by omega) (by omega) h
  rw [show j = l by apply Fin.ext; omega]

def fromTurn (t : C.Turn) := tip G t.1 (f.side t)

def ref (p : C.graph.End) := (C.parse p).elim id (fun t => f.fromTurn t.1)

theorem orig (p : G.End) : f.ref (C.original p) = p := by rw [ref, parse_original]; rfl

theorem pass (t : C.Turn) (b : Bool) : f.ref (C.relay t b) = f.fromTurn t := by
  rw [ref, parse_relay]; rfl

theorem anchor (p : C.graph.End) : f.root (C.graph.station p) = C.owner (G.station (f.ref p)) := by
  rcases C.cases_end p with ⟨q, rfl⟩|⟨t, b, rfl⟩
  · rw [orig, station_original, f.fix]
  · rw [pass, station_relay, fromTurn, station_tip]; exact f.side_eq t

theorem unique {p q : C.graph.End} (hv : C.graph.station p = C.graph.station q)
    (hd : p.isRight = q.isRight) (hr : f.ref p = f.ref q) : p = q := by
  rcases C.cases_end p with ⟨p, rfl⟩|⟨t, b, rfl⟩ <;> rcases C.cases_end q with ⟨q, rfl⟩|⟨t', b', rfl⟩
  · rw [orig, orig] at hr
    rw [hr]
  · rw [station_original, station_relay] at hv
    exact (f.away t' (hv ▸ f.fix _)).elim
  · rw [station_relay, station_original] at hv
    exact (f.away t (hv.symm ▸ f.fix _)).elim
  · rw [station_relay, station_relay] at hv
    rw [side_relay, side_relay] at hd
    rw [pass, pass] at hr
    rw [f.joints (tip_inj hr).1 hv, hd]

end Frame
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain
end

/-! # The old port controlling a directed segment of a path -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame)
local notation "H" => C.graph

def point (i : C.Edge) (b : Bool) := cond b (i.2.val + 1) i.2.val

omit [Field F] [Fintype V] in
theorem point_le (i : C.Edge) (b : Bool) : point i b ≤ C.turns i.1 + 1 := by
  cases b <;> first | exact i.2.isLt.le | exact i.2.isLt

theorem endpoint_node (i : C.Edge) (b : Bool) : endpoint H i b = C.node i.1 (point i b) := by
  cases b <;> rfl

def leg (i : C.Edge) (b : Bool) := decide (f.root (C.node i.1 (point i b)) = C.owner (G.target i.1))

omit [Field F] [Fintype V] in
include f in
theorem separate (e : G.E) : C.owner (G.source e) ≠ C.owner (G.target e) := by
  intro h
  have := f.simple e 0 (C.turns e + 1) (by omega) le_rfl ((C.start _).trans (h.trans (C.finish _).symm))
  omega

theorem ref_tip (i : C.Edge) (b : Bool) : f.ref (tip H i b) = tip G i.1 (f.leg i b) := by
  obtain ⟨e, k⟩ := i
  cases b
  · induction k using Fin.cases with
    | zero =>
      change f.ref (C.original (tip G e false)) = tip G e (decide (f.root (C.node e 0) = C.owner (G.target e)))
      rw [orig, C.start, f.fix, decide_eq_false (f.separate e)]
    | succ k => exact f.pass ⟨e, k⟩ false
  · induction k using Fin.lastCases with
    | last =>
      change f.ref (C.original (tip G e true)) =
        tip G e (decide (f.root (C.node e (C.turns e + 1)) = C.owner (G.target e)))
      simp only [orig, C.finish, f.fix, decide_true]
    | cast k => exact f.pass ⟨e, k⟩ true

variable {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

def old (z : (H).End) := p.toSeating.ends (f.ref z)

theorem old_tip (i : C.Edge) (b : Bool) : f.old p (tip H i b) = p.wirePin i.1 (f.leg i b) := by
  unfold old
  rw [ref_tip]; rfl

theorem old_here {q q' : (H).End} (h : (H).station q = (H).station q') :
    (f.old p q).1.1 = (f.old p q').1.1 := by
  have hv (e : G.End) : (p.toSeating.ends e).1.1 = p.vertex (G.station e) := by
    obtain ⟨⟨u, i⟩, rfl⟩ := G.portEquiv.surjective e
    rw [Scheme.Seating.ends_at, G.station_port]; rfl
  have e := f.one ((f.anchor q).symm.trans ((congrArg f.root h).trans (f.anchor q')))
  rw [old, old, hv, hv, e]

theorem parallel {e e' : G.E} {t t' : Bool} (hd : p.Directed)
    (h : (p.wirePin e t).1 = (p.wirePin e' t').1) :
    G.source e = G.source e' ∧ G.target e = G.target e' ∧
      ∀ b, (p.wirePin e b).1 = (p.wirePin e' b).1 := by
  have he : t = t' := (p.wirePin_dir hd _ _).symm.trans ((congrArg (S.direction r) h).trans (p.wirePin_dir hd _ _))
  subst t'
  have ht : (p.wirePin e (!t)).1 = (p.wirePin e' (!t)).1 :=
    Option.some.inj ((p.wirePin_peer _ _).symm.trans ((congrArg (S.peer r) h).trans (p.wirePin_peer _ _)))
  have pair (b : Bool) : (p.wirePin e b).1 = (p.wirePin e' b).1 := by cases t <;> cases b <;> assumption
  have eq (b : Bool) := p.vertex.injective ((p.wirePin_at _ _).symm.trans
    ((congrArg Prod.fst (pair b)).trans (p.wirePin_at _ _)))
  exact ⟨eq false, eq true, pair⟩

theorem align {i j : C.Edge} (hu : G.source i.1 = G.source j.1) (hv : G.target i.1 = G.target j.1)
    (hk : i.2.val = j.2.val) (b : Bool) :
    endpoint H i b = endpoint H j b ∧ f.leg i b = f.leg j b := by
  have hp : point i b = point j b := by unfold point; rw [hk]
  have he : C.node i.1 (point i b) = C.node j.1 (point j b) := by rw [(f.agrees _ _ hu hv).2, hp]
  rw [endpoint_node, endpoint_node]
  exact ⟨he, by simp only [leg, he, hv]⟩

theorem other {i j : C.Edge} (b : Bool) (hd : p.Directed)
    (hv : endpoint H i b = endpoint H j b)
    (hs : (f.old p (tip H i b)).1 = (f.old p (tip H j b)).1) :
    endpoint H i (!b) = endpoint H j (!b) ∧
      (f.old p (tip H i (!b))).1 = (f.old p (tip H j (!b))).1 := by
  rw [old_tip, old_tip] at hs
  obtain ⟨hc, ht, hp⟩ := parallel p hd hs
  obtain ⟨hn, he⟩ := f.agrees _ _ hc ht
  rw [endpoint_node, endpoint_node, he] at hv
  have hh := f.simple j.1 _ _ ((point_le i b).trans_eq (congrArg (·+1) hn)) (point_le j b) hv
  have hi : i.2.val = j.2.val := by cases b <;> simpa [point] using hh
  obtain ⟨hz, hl⟩ := f.align hc ht hi (!b)
  rw [old_tip, old_tip, hl]
  exact ⟨hz, hp _⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
end

/-! # Parallel bits follow a common relay span in order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
local notation "H" => C.graph

def pair (e : ℕ) : Bool × B e ≃ B (1 + e) := Fintype.equivOfCardEq (by simp [pow_add])

def lane (q : (H).End) := pair S.e (q.isRight, (f.old p q).1.2)

def mark (q : (H).End) := ((H).station q, f.lane p q)

def offset (q : (H).End) := (f.old p q).2.val

theorem equal_mark {q q' : (H).End} (h : f.mark p q = f.mark p q') :
    (H).station q = (H).station q' ∧ q.isRight = q'.isRight ∧ (f.old p q).1 = (f.old p q').1 := by
  obtain ⟨hv, he⟩ := Prod.mk.inj h
  obtain ⟨hs, ht⟩ := Prod.mk.inj ((pair _).injective he)
  exact ⟨hv, hs, Prod.ext (f.old_here p hv) ht⟩

theorem mark_inj {q q' : (H).End} (h : f.mark p q = f.mark p q')
    (hn : f.offset p q = f.offset p q') : q = q' := by
  obtain ⟨hv, hd, hs⟩ := f.equal_mark p h
  exact f.unique hv hd (p.toSeating.ends.injective (Sigma.ext hs ((Fin.heq_ext_iff (congrArg (S.width r) hs)).mpr hn)))

private theorem parallel_bit (hd : p.Directed) (e : G.E) (b : Bool)
    (a : Fin (S.width r (p.wirePin e b).1)) :
    ∃ k, (p.wirePin k b).1 = (p.wirePin e b).1 ∧ (p.wirePin k b).2.val = a.val := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨(p.wirePin e b).1, a⟩
  have hv : (p.toSeating.ends q).1 = (p.wirePin e b).1 := by rw [hq]
  have dir : q.isRight = b := (hd q).symm.trans ((congrArg (S.direction r) hv).trans (p.wirePin_dir hd e b))
  have inside : S.peer r (p.toSeating.ends q).1 ≠ none := by rw [hv, p.wirePin_peer]; simp
  have hw := congrArg (fun t => t.2.val) hq
  rcases q with (i|k)|(i|k)
  · exact (inside (p.input i)).elim
  · subst b; exact ⟨k, hv, hw⟩
  · exact (inside (p.output i)).elim
  · subst b; exact ⟨k, hv, hw⟩

theorem covers (hd : p.Directed) (q : (H).End) (k : ℕ) (hk : k < S.width r (f.old p q).1) :
    ∃ z, f.mark p z = f.mark p q ∧ f.offset p z = k := by
  rcases C.cases_end q with ⟨e, rfl⟩|⟨t, b, rfl⟩
  · rw [old, orig] at hk
    obtain ⟨j, hj⟩ := p.toSeating.ends.surjective ⟨(p.toSeating.ends e).1, ⟨k, hk⟩⟩
    have hs : (p.toSeating.ends j).1 = (p.toSeating.ends e).1 := by rw [hj]
    have hv : G.station j = G.station e := by
      obtain ⟨⟨a, i⟩, rfl⟩ := G.portEquiv.surjective j
      obtain ⟨⟨b, l⟩, rfl⟩ := G.portEquiv.surjective e
      rw [G.station_port, G.station_port]
      rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at] at hs
      exact p.vertex.injective (congrArg Prod.fst hs)
    have hb : j.isRight = e.isRight := (hd j).symm.trans ((congrArg (S.direction r) hs).trans (hd e))
    refine ⟨C.original j, ?_, ?_⟩
    · simp only [mark, lane, station_original, hv, C.side_original j, C.side_original e, hb, old, orig, hs]
    · rw [offset, old, orig, hj]
  · rw [old, pass] at hk
    obtain ⟨e, hs, hk⟩ := parallel_bit p hd t.1 (f.side t) ⟨k, hk⟩
    obtain ⟨hc, ht, hp⟩ := parallel p hd hs
    obtain ⟨hn, he⟩ := f.agrees e t.1 hc ht
    let u : C.Turn := ⟨e, t.2.cast hn.symm⟩
    have hv : C.joint u = C.joint t := congrFun he (t.2.val + 1)
    have hb : f.side u = f.side t := by unfold side; rw [hv, show G.target u.1 = _ from ht]
    have hu : f.old p (C.relay u b) = p.wirePin e (f.side t) := by rw [old, pass, fromTurn, hb]; rfl
    have hq : f.old p (C.relay t b) = p.wirePin t.1 (f.side t) := by rw [old, pass]; rfl
    refine ⟨C.relay u b, ?_, ?_⟩
    · simp only [mark, lane, station_relay, hv, C.side_relay u b, C.side_relay t b, hu, hq, hs]
    · rw [offset, hu]; exact hk

def opposite (G : Diagram F x y) : G.End → Option G.End
  | .inl (.inr e) => some (tip G e true)
  | .inr (.inr e) => some (tip G e false)
  | _ => none

omit [Field F] in
theorem opposite_tip (e : G.E) (b : Bool) : opposite G (tip G e b) = some (tip G e (!b)) := by cases b <;> rfl

theorem old_boundary (i : slots x ⊕ slots y) :
    f.old p (boundaryEnd H i) = p.toSeating.ends (boundaryEnd G i) := by
  have hi : boundaryEnd H i = C.original (boundaryEnd G i) := by cases i <;> rfl
  rw [hi, old, orig]

omit [Field F] in
theorem either (j : G.End) : (∃ i, j = boundaryEnd G i) ∨ (∃ e b, j = tip G e b) := by
  rcases j with (i|e)|(i|e)
  · exact .inl ⟨.inl i, rfl⟩
  · exact .inr ⟨e, false, rfl⟩
  · exact .inl ⟨.inr i, rfl⟩
  · exact .inr ⟨e, true, rfl⟩

theorem contacts (hd : p.Directed) {q q' : (H).End} (h : f.mark p q = f.mark p q') :
    (opposite H q).map (f.mark p) = (opposite H q').map (f.mark p) := by
  obtain ⟨hv, hb, hs⟩ := f.equal_mark p h
  have ne (i : slots x ⊕ slots y) (e : C.Edge) (b : Bool) :
      (f.old p (boundaryEnd H i)).1 ≠ (f.old p (tip H e b)).1 := by
    rw [old_boundary, old_tip]
    intro he
    have hh := (p.no_peer _).mpr ⟨i, rfl⟩
    rw [he, p.wirePin_peer] at hh
    cases hh
  rcases either q with ⟨i, rfl⟩ | ⟨e, b, rfl⟩ <;> rcases either q' with ⟨j, rfl⟩ | ⟨d, c, rfl⟩
  · cases i <;> cases j <;> rfl
  · exact (ne _ _ _ hs).elim
  · exact (ne _ _ _ hs.symm).elim
  · rw [side_tip, side_tip] at hb
    subst c
    rw [station_tip, station_tip] at hv
    obtain ⟨hx, hy⟩ := f.other p b hd hv hs
    simp only [opposite_tip, Option.map_some, mark, lane, station_tip, side_tip e (!b), side_tip d (!b), hx, hy]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
end

/-!
# Merging stations in different suffix blocks

No edge joins different blocks. When the original board has no loops
every wire therefore survives the merge, including each newly attached
boundary wire. Pruning a neutral scalar needs no correction.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset
open scoped Classical

variable {F X : Type} [Field F] [Fintype X] {a b : Wire}
    {G : Diagram F a b} {f : G.V → X}

def Separated (G : Diagram F a b) (f : G.V → X) :=
  ∀ i, f (G.source i) ≠ f (G.target i)

namespace Separated
variable (h : G.Separated f)

abbrev edges : G.E ≃ G.Between f where
  toFun i := ⟨i, h i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

abbrev ends : G.End ≃ (G.coarsen f).End :=
  ((Equiv.refl _).sumCongr h.edges).sumCongr ((Equiv.refl _).sumCongr h.edges)

theorem station (t : G.End) : (G.coarsen f).station (h.ends t) = f (G.station t) := by
  rcases t with (_|_)|(_|_) <;> rfl

omit [Field F] [Fintype X] in
private theorem lift {Y : Type} (t : Y ⊕ G.Between f → Bool) (w : (G.partition f).Inside) :
    (G.partition f).lift t w = t ∘ Sum.map id h.edges := by
  funext i
  rcases i with i|i
  · rfl
  have he : (G.partition f).edges.symm i = .inl (h.edges i) :=
    (G.partition f).edges.symm_apply_eq.mpr rfl
  change Sum.elim (t ∘ .inr) _ ((G.partition f).edges.symm i) = _
  rw [he]
  rfl

theorem weight (q : X) (w : (G.coarsen f).End → Bool) :
    (G.coarsen f).weight q (w ∘ .inl) (w ∘ .inr) =
      ∏ v : {v // f v = q}, G.weight v (w ∘ h.ends ∘ .inl) (w ∘ h.ends ∘ .inr) := by
  let _ : IsEmpty ((G.partition f).hidden q) := ⟨fun i => h i.val.val i.val.property⟩
  rw [Clustering.weight_collapse, Fintype.sum_unique]
  simp only [h.lift]
  rfl

include h in
theorem zero (v : G.V) (hv : (G.coarsen f).arity (f v) = 0) : G.arity v = 0 := by
  by_contra! hn
  have hdeg : 0 < Fintype.card {q : G.End // G.station q = v} := by rw [G.degree v]; omega
  obtain ⟨q, hq⟩ := Classical.choice (Fintype.card_pos_iff.mp hdeg)
  have hc : 0 < Fintype.card {z // (G.coarsen f).station z = f v} :=
    Fintype.card_pos_iff.mpr ⟨⟨h.ends q, by rw [h.station, hq]⟩⟩
  rw [(G.coarsen f).degree (f v), hv] at hc
  exact lt_irrefl _ hc

include h in
theorem prune_eval (neutral : ∀ v, G.arity v = 0 → ∀ t, Transcript.sample (G.table v) t = 1) :
    (G.coarsen f).prune.eval = G.eval := by
  let K := G.coarsen f
  have hz (q : X) (hq : ¬ 0 < K.arity q) (u : Val a) (v : Val b) (z : K.E → Bool) :
      K.vertex u v z q = 1 := by
    let w : K.End → Bool := Sum.elim (Sum.elim (bits a u) z) (Sum.elim (bits b v) z)
    change (G.coarsen f).weight q (w ∘ .inl) (w ∘ .inr) = 1
    rw [h.weight]
    refine prod_eq_one fun i _ => ?_
    have he : G.arity i = 0 := h.zero i (i.2.symm ▸ Nat.eq_zero_of_not_pos hq)
    exact neutral i he (fun j => w (h.ends (G.portEquiv ⟨i.val, j⟩)))
  refine Eq.trans ?_ (G.eval_coarsen f)
  funext u v
  change K.prune.eval u v = K.eval u v
  unfold eval
  apply sum_congr rfl
  intro z _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < K.arity v) (K.vertex u v z)]
  rw [show (∏ q : {q // ¬0 < K.arity q}, K.vertex u v z q) = 1 from
    prod_eq_one fun q _ => hz _ q.2 _ _ _, mul_one]
  rfl

end Separated
end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-!
# Local choice of bins

Each colony uses only its own suffix-indexed charge vector.
Padding empty suffixes by zero preserves the quadratic estimate.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
open Finset Packing
open scoped Classical

variable {D T : ℕ} {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]

private theorem per_cell (l : U → ℝ) (hD : 0 < D) (hl : ∀ u, 0 ≤ l u)
    (hm : ∑ u, l u ≤ (D : ℝ) * T) :
    ∃ b : U → Fin D, ∑ i, (push b l i) ^ 2 ≤ (∑ u, (l u) ^ 2) + 2 * T*∑ u, l u := by
  obtain ⟨b, hb⟩ := bins (fun _ : U => ()) l D T hD hl (by simpa [push] using hm)
  refine ⟨b, ?_⟩
  have eq (i : Fin D) : push (fun x => ((), b x)) l ((), i) = push b l i := by
    apply sum_congr rfl
    intro j _
    by_cases h : b j = i <;> simp [h]
  rw [Fintype.sum_prod_type] at hb
  simpa only [Fintype.sum_unique, eq] using hb

def chooseBin (D T : ℕ) (hD : 0 < D) (l : U → ℝ) : U → Fin D :=
  if h : (∀ u, 0 ≤ l u) ∧ (∑ u, l u) ≤ (D : ℝ) * T
  then (per_cell l hD h.1 h.2).choose else fun _ => ⟨0, hD⟩

omit [Fintype Y] in
private theorem push_column (b : X → U → Y) (l : X × U → ℝ) (x : X) (i : Y) :
    push (fun p : X × U => (p.1, b p.1 p.2)) l (x, i) = push (b x) (fun u => l (x, u)) i := by
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

private theorem squares (f : X → Y) (l : X → ℝ) (hf : Function.Injective f) :
    (∑ y, (push f l y) ^ 2) = ∑ x, (l x) ^ 2 := by
  rw [← sum_push f (fun x => (l x) ^ 2)]
  apply sum_congr rfl
  intro y _
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    simp [push, hf.eq_iff]
  · have hn : ∀ x, f x ≠ y := fun x he => h ⟨x, he⟩
    simp [push, hn]

variable {F : Type} {x y : Wire} {h a g : ℕ} {L θ : ℝ} {P : Board F x y h}
    (C : Cells P a g D T L) (row : P.diagram.V → U)

def column (c : C.A) (u : U) := push (fun i => (C.cell i, row i)) P.charge (c, u)
def bin (hD : 0 < D) (v : P.diagram.V) := chooseBin D T hD (C.column row (C.cell v)) (row v)

theorem bin_sq (hD : 0 < D) (hr : Function.Injective (fun i => (C.cell i, row i)))
    (h₁ : ∑ v, P.charge v ≤ L) (h₂ : ∑ v, P.charge v ^ 2 ≤ L * T) :
    ∑ z, (push (C.pack (C.bin row hD)) P.charge z) ^ 2 ≤ 3 * L * T := by
  let f := fun v => (C.cell v, row v)
  let l := push f P.charge
  let b := fun c => chooseBin D T hD (C.column row c)
  have hb (c : C.A) : ∑ i, (push (b c) (C.column row c) i) ^ 2 ≤
      (∑ u, (l (c, u)) ^ 2) + 2 * T*∑ u, l (c, u) := by
    have hp u := push_nonneg f P.charge P.charge_nonneg (c, u)
    have hm : (∑ u, l (c, u)) ≤ (D : ℝ) * T := by
      rw [← push_fst, show l = push f P.charge from rfl, push_comp]
      exact C.mass c
    have h : (∀ u, 0 ≤ C.column row c u) ∧ (∑ u, C.column row c u) ≤ (D : ℝ) * T := ⟨hp, hm⟩
    simp only [b, chooseBin, dif_pos h]
    exact (per_cell _ hD h.1 h.2).choose_spec
  let merge := fun p : C.A × U => (p.1, b p.1 p.2)
  change (∑ z, (push (merge ∘ f) P.charge z) ^ 2) ≤ _
  simp only [← push_comp, Fintype.sum_prod_type, merge, push_column]
  refine (sum_le_sum (fun c _ => hb c)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [← Fintype.sum_prod_type (fun p => (l p) ^ 2), ← Fintype.sum_prod_type l]
  unfold l
  rw [squares f P.charge hr, sum_push]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) T)]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.Serial -/

/-!
# Freezing hosts

A retained station keeps all its arguments in order. A span
previously paired to a removed host becomes exterior. The only
additional data per block are one status bit per neighbor and
one for the host itself.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {d k e : ℕ}

def Pattern.cut (p : Pattern F d k e) (live : Bool) (nbr : B d → Bool) : Pattern F d k e :=
  if live then { p with peer := fun v i => (p.peer v i).filter (fun j => nbr j.1) }
  else ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩

namespace Scheme
variable (S : Scheme F)

abbrev cutCode := Format.pair (.addr S.ℓ) (.pair .bit (.vec S.d .bit))

abbrev cut : Scheme F :=
  { S with ℓ := S.cutCode.width,
           decode := fun c => let v := S.cutCode.serial.symm c
             (S.decode v.1).cut v.2.1 v.2.2 }

theorem cut_length : S.cut.ℓ = S.ℓ + 1 + 2 ^ S.d := by simp [cutCode, add_assoc]

variable (r : S.format.obj) (live : B S.m → Bool)

def remove : S.cut.format.obj :=
  fun v => ((r v).1, fun i => S.cutCode.serial ((r v).2 i, live v, live ∘ (r v).1))

local notation "cutR" => S.remove r live

theorem pattern_cut (v : S.Vtx) :
    S.cut.pattern cutR v = (S.pattern r v).cut (live v.1) (live ∘ (r v.1).1) := by
  simp only [pattern, remove, cut, Equiv.symm_apply_apply]

theorem width_cut (a : S.Span) : S.cut.width cutR a = if live a.1.1 then S.width r a else 0 := by
  unfold width
  rw [pattern_cut]
  unfold Pattern.cut
  split <;> rfl

theorem dir_cut (a : S.Span) (h : live a.1.1 = true) :
    S.cut.direction cutR a = S.direction r a := by
  unfold direction
  rw [pattern_cut, Pattern.cut, if_pos h]

theorem peer_cut (a : S.Span) :
    S.cut.peer cutR a = if live a.1.1 then (S.peer r a).filter (fun v => live v.1.1) else none := by
  unfold peer
  rw [pattern_cut, Pattern.cut]
  split
  · cases h : (S.pattern r a.1).peer a.1.2.2 a.2 with
    | none => simp only [h]; rfl
    | some z =>
      simp only [h, Option.map_some, Option.filter, Function.comp_apply]
      split <;> rfl
  · rfl

theorem proper_cut (h : S.Proper r) : S.cut.Proper cutR := by
  intro a b he
  rw [peer_cut] at he
  split at he
  swap
  · contradiction
  rename_i ha
  have hb : live b.1.1 = true ∧ S.peer r a = some b := by
    cases e : S.peer r a with
    | none => simp [e] at he
    | some t =>
      simp only [e, Option.filter] at he
      split at he
      · cases Option.some.inj he; exact ⟨by assumption, rfl⟩
      · contradiction
  obtain ⟨hk, hl, hd⟩ := h _ _ hb.2
  rw [peer_cut, if_pos hb.1, hk, width_cut, width_cut, if_pos ha, if_pos hb.1,
    S.dir_cut r live a ha, S.dir_cut r live b hb.1]
  exact ⟨by simp [Option.filter, ha], hl, hd⟩

def cutPin (v : S.Vtx) (h : live v.1 = true) : S.LocalPin r v ≃ S.cut.LocalPin cutR v :=
  Equiv.sigmaCongrRight fun i => finCongr ((S.width_cut r live (v, i)).trans (if_pos h)).symm

omit [Field F] in
private theorem preserved (p q : Pattern F d k e) (j : B k) (links : B k → B e → Option (B d × B k × B e))
    (h : q = {p with peer := links})
    (he : ∀ i, p.width j i = q.width j i) (x : ∀ i, Fin (q.width j i) → Bool) :
    q.value j x = p.value j (fun i u => x i (u.cast (he i))) := by
  subst q
  rfl

theorem table_cut (v : S.Vtx) (h : live v.1 = true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = S.table r v (x ∘ S.cutPin r live v h) := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, if_pos h] at he
  exact preserved _ _ v.2.2 _ he (fun i => ((S.width_cut r live (v, i)).trans (if_pos h)).symm)
    (fun j t => x ⟨j, t⟩)

theorem table_removed (v : S.Vtx) (h : live v.1 ≠ true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = 1 := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, if_neg h] at he
  have hh (q : Pattern F S.d S.k S.e)
      (hq : q = ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩)
      (x : ∀ i, Fin (q.width v.2.2 i) → Bool) : q.value v.2.2 x = 1 := by cases hq; rfl
  exact hh _ he _

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Retaining all bit ordinals in the core of a frozen diagram
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

local notation "R" => S.remove r live

def seats : S.cut.Seating R Z.core where
  vertex := (Function.Embedding.subtype _).trans p.vertex
  pin v := (p.pin v.val).trans (S.cutPin r live (p.vertex v.val) ((hl _).mpr v.property))
  cover q := by
    have h : 0 < S.cut.width R q.1 := Nat.zero_lt_of_lt q.2.isLt
    rw [S.width_cut] at h
    split at h
    next hn =>
      obtain ⟨v, hv⟩ := p.cover ⟨q.1, ⟨0, h⟩⟩
      change p.vertex v = q.1.1 at hv
      exact ⟨⟨v, (hl v).mp (by rw [hv]; exact hn)⟩, hv⟩
    next => omega
  sample v t := by
    exact (S.table_cut r live _ ((hl v.val).mpr v.property) t).trans (p.sample _ _)
  vacant v hv t := by
    by_cases h : live v.1 = true
    · refine (S.table_cut r live _ h t).trans (p.vacant _ ?_ _)
      rintro ⟨i, rfl⟩
      exact hv ⟨⟨i, (hl _).mp h⟩, rfl⟩
    · exact S.table_removed r live _ h t

def fullEnd : Z.core.End → G.End
  | .inl (.inl i) => .inl (.inr (Z.input i).val)
  | .inl (.inr e) => .inl (.inr e.val)
  | .inr (.inl i) => .inr (.inr (Z.output i).val)
  | .inr (.inr e) => .inr (.inr e.val)

local notation "q" => p.seats Z live hl

theorem span_full (t : Z.core.End) : ((q).ends t).1 = (p.toSeating.ends (fullEnd Z t)).1 := by
  rcases t with (i|e)|(i|e) <;> rfl

theorem ordinal_full (t : Z.core.End) : ((q).ends t).2.val = (p.toSeating.ends (fullEnd Z t)).2.val := by
  rcases t with (i|e)|(i|e) <;> rfl

include hl in
theorem live_wire (e : G.E) (b : Bool) :
    live (p.wirePin e b).1.1.1 = true ↔ ¬Z.frozen (cond b (G.target e) (G.source e)) := by
  rw [wirePin_at]
  exact hl _

def freeze : S.cut.Presentation R Z.core where
  toSeating := q
  proper := S.proper_cut r live p.proper
  internal e := by
    change Z.Internal at e
    have hs := (p.live_wire Z live hl e.val false).mpr e.property.1
    have ht := (p.live_wire Z live hl e.val true).mpr e.property.2
    refine ⟨?_, (p.internal e.val).2⟩
    change S.cut.peer R (p.wirePin e.val false).1 = some (p.wirePin e.val true).1
    rw [S.peer_cut, if_pos hs, wirePin_peer]
    simp [Option.filter, ht]
  input i := by
    let e := (Z.input i).val
    have hs := (p.live_wire Z live hl e false).mpr (fun h => Z.separate e ⟨h, (Z.input i).property⟩)
    have ht : live (p.wirePin e true).1.1.1 ≠ true :=
      fun h => (p.live_wire Z live hl e true).mp h (Z.input i).property
    rw [span_full]
    change S.cut.peer R (p.wirePin e false).1 = none
    rw [S.peer_cut, if_pos hs, wirePin_peer]
    simp [Option.filter, ht]
  output i := by
    let e := (Z.output i).val
    have ht := (p.live_wire Z live hl e true).mpr (fun h => Z.separate e ⟨(Z.output i).property, h⟩)
    have hs : live (p.wirePin e false).1.1.1 ≠ true :=
      fun h => (p.live_wire Z live hl e false).mp h (Z.output i).property
    rw [span_full]
    change S.cut.peer R (p.wirePin e true).1 = none
    rw [S.peer_cut, if_pos ht, wirePin_peer]
    simp [Option.filter, hs]

theorem freeze_span (e : Z.Internal) (t : Bool) :
    ((p.freeze Z live hl).wirePin e t).1 = (p.wirePin e.val t).1 := by cases t <;> rfl

theorem freeze_directed (hd : p.Directed) : (p.freeze Z live hl).Directed := by
  intro t
  have ha : live ((q).ends t).1.1.1 = true := by
    have h : 0 < S.cut.width R ((q).ends t).1 := Nat.zero_lt_of_lt ((q).ends t).2.isLt
    rw [S.width_cut] at h
    split at h <;> first | assumption | omega
  change S.cut.direction R ((q).ends t).1 = _
  rw [S.dir_cut _ _ _ ha, span_full, hd]
  rcases t with (i|e)|(i|e) <;> rfl

theorem freeze_uniform {u : ℕ} (h : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u) :
    (p.freeze Z live hl).Uniform u := by
  intro e
  rw [freeze_span, S.width_cut, if_pos ((p.live_wire Z live hl _ false).mpr e.property.1)]
  exact h e

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Starting wire-saving subrounds with ordered core packets
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F V : Type} [Field F] [Fintype V] {S : Scheme F} {r : S.format.obj} {x y : Wire}
    {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
    (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)
    {u h : ℕ} (hd : p.Directed) (hw : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u)
    (H : Z.Frame V h) (hu : 0 < u) (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

local notation "q" => p.freeze Z live hl
local notation "dir" => p.freeze_directed Z live hl hd
local notation "size" => p.freeze_uniform Z live hl hw

abbrev coreHost : HostNet F L h u := H.hostOf hu L hL ((q).packets dir size)

local notation "Q" => p.coreHost Z live hl hd hw H hu L hL
local notation "R" => S.remove r live

def freezePosting (host : V ↪ B S.m) (block : Cell h ↪ B S.h) (idx : V → V → B S.d)
    (hv : ∀ v, p.vertex v = (host (H.place v).1, block (H.place v).2, 0))
    (hi : ∀ v w i j, S.peer r (p.vertex v, i) = some (p.vertex w, j) →
      (S.pattern r (p.vertex v)).peer 0 i = some (idx (H.place v).1 (H.place w).1, 0, j)) :
    S.cut.Posting R Q := by
  let P := (q).packets dir size
  let root : (Q).E → Z.Internal := (q).root
  let v (i : (Q).E) (t : Bool) := cond t (G.target (root i).val) (G.source (root i).val)
  let stub (i : (Q).E) (t : Bool) := (p.wirePin (root i).val t).1.2
  have near (i : (Q).E) (t : Bool) : Scheme.side Q i t = (H.place (v i t)).1 := by
    cases t <;> rfl
  have here (i : (Q).E) (t : Bool) :
      S.cut.spanAt Q host block stub i t = (p.vertex (v i t), stub i t) := by
    unfold spanAt
    erw [near, hv]
    cases t
    · rfl
    · rw [show (H.place (v i true)).2 = _ from (H.group (root i).val).symm]
      rfl
  have full (i : (Q).E) (t : Bool) :
      (p.wirePin (root i).val t).1 = (p.vertex (v i t), stub i t) :=
    Prod.ext (p.wirePin_at _ _) rfl
  have tag (i : (Q).E) (t : Bool) :
      S.cut.spanAt Q host block stub i t = ((q).wirePin (root i) t).1 :=
    (here i t).trans ((full i t).symm.trans (p.freeze_span _ _ _ _ t).symm)
  have kept (i : (Q).E) (t : Bool) : live (p.vertex (v i t)).1 = true := by
    apply (hl _).mpr
    cases t
    · exact (root i).property.1
    · exact (root i).property.2
  refine ⟨q, host, block, stub, idx, fun v => hv v.val, ?_, ?_, ?_, ?_⟩
  · intro i t j
    let e := P.bits.symm (i, j)
    have he : (q).locate size e = (i, j) := P.bits.apply_symm_apply (i, j)
    have hs := (q).located size e t
    rw [he] at hs
    rw [tag]
    exact hs
  · intro i t
    rw [tag]
    exact (q).wirePin_width size _ _
  · intro i t
    rw [tag]
    exact (q).wirePin_dir dir _ _
  · intro i t
    have he := p.wirePin_peer (root i).val t
    rw [full, full] at he
    have hh := hi _ _ _ _ he
    have hd' : (p.vertex (v i t)).2.2 = 0 := by rw [hv]
    have hk : (r (p.vertex (v i t)).1).1 (idx (H.place (v i t)).1 (H.place (v i (!t))).1) =
        (p.vertex (v i (!t))).1 := by
      unfold Scheme.peer at he
      simp only [hd', hh, Option.map_some, Option.some.injEq] at he
      exact congrArg (fun p => p.1.1) he
    rw [here, near, near]
    dsimp only
    rw [hd', S.pattern_cut, Pattern.cut, if_pos (kept i t)]
    simp [hh, Option.filter, hk, kept]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Looking up short movement records at the other end of each stub -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring

abbrev Inbox (d h e k ℓ : ℕ) :=
  Format.pair (Directed d h e k ℓ) (.vec d (.vec h (Move d ℓ)))

abbrev PairPath (d ℓ : ℕ) := Format.pair (Path d ℓ) (Path d ℓ)

variable {d h e k ℓ t : ℕ}

def hereEnds (x : (Inbox d h e k ℓ).obj) := ends x.1.2 (action x.1.1 x.1.2) x.2

theorem pairPath_width (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) :
    (PairPath d ℓ).width ≤ t := by
  rw [Rows.overhead, width_labels] at ht
  simp only [PairPath, Path, Move, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  omega

theorem inbox_bound (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t)
    (hd : 2 ^ d ≤ t) : (Inbox d h e k ℓ).width ≤ 2 ^ (h + e) * (100 + t) ^ 4 := by
  rw [Rows.overhead, width_labels] at ht
  have ha := input_bound (h := h) (e := e) t (show d ≤ t by omega) hw (show ℓ ≤ t by omega) hd
  have hm : (Move d ℓ).width ≤ t := by
    rw [Format.width_pair, Format.width_bit, Format.width_pair, Format.width_addr, Format.width_addr]
    omega
  have hs := Nat.mul_le_mul hd (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right h e)) hm)
  rw [Format.width_pair, Format.width_pair, Format.width_bit, Format.width_vec, Format.width_vec]
  have hp := Nat.two_pow_pos (h + e)
  ring_nf at hs ha hp ⊢
  omega

theorem cheap_ends (F : Type) [Field F] (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Inbox d h e k ℓ) (.vec (h + e) (PairPath d ℓ)) hereEnds 200 := by
  let A := Inbox d h e k ℓ
  let U := Move d ℓ
  let b i := (rowIndex h e i).1
  let j i := (rowIndex h e i).2
  have hi := ht
  rw [Rows.overhead, width_labels] at hi
  have ha := inbox_bound ht hw hd
  have hm : U.width ≤ t := by
    rw [Format.width_pair, Format.width_bit, Format.width_pair, Format.width_addr, Format.width_addr]
    omega
  have small (X : Format) (hx : X.width ≤ (100 + t) ^ 2) :
      (Format.vec (h + e) X).width ≤ 2 ^ (h + e) * (100 + t) ^ 4 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hmove := small U (by nlinarith only [hm])
  have hremote := small (.vec d U) (by
    rw [Format.width_vec]; nlinarith only [Nat.mul_le_mul hd hm])
  have haddr := small (.addr d) (by rw [Format.width_addr]; nlinarith only [hi])
  have hhop := small (.pair .bit (.addr d)) (by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]; nlinarith only [hi])
  have hbit := small .bit (by rw [Format.width_bit]; exact Nat.one_le_pow _ _ (by omega))
  have near : Cheap F (h + e) t A (.vec (h + e) (.addr d)) (fun x i => ((x.1.2.2.1 (b i)).2 (j i)).2.1) 5 :=
    Cheap.project F ha haddr
      (fun z => .inl (.inr (.inr (.inl (b z.1, .inr (j z.1, .inr (.inl z.2))))))) (fun _ _ => rfl)
  have seats : Cheap F (h + e) t A (.vec (h + e) (.vec d U)) (fun x i w => x.2 w (b i)) 5 :=
    Cheap.project F ha hremote (fun z => .inr (z.2.1, b z.1, z.2.2)) (fun _ _ => rfl)
  have get := (near.pair seats).zip.comp
    (Cheap.map (fun _ => _) (fun _ : B (h + e) => read_one F U (by omega) hm hd))
  have act := (Cheap.id F ha).fst.comp (cheap_action F d h e k ℓ t ht hw hd)
  have lift : Cheap F (h + e) t (.vec h U) (.vec (h + e) U) (fun x i => x (b i)) 5 := by
    apply Cheap.project F _ hmove (fun z => (b z.1, z.2)) (fun _ _ => rfl)
    apply le_trans _ hmove
    rw [Format.width_vec, Format.width_vec]
    gcongr <;> omega
  have own := (Cheap.const F ha hhop (fun _ => (false, 0))).pair (act.comp lift)
  have other := ((Cheap.const F ha hbit (fun _ => true)).pair near).zip.pair get
  exact (own.zip.pair other.zip).zip.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Selecting six party addresses from the two paired endpoint records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring
open scoped Classical

def partyIndex (j : B 3) : Fin 6 := ⟨j.val % 6, by omega⟩

private abbrev Both (A : Format) := Format.pair .bit (.pair (.pair A A) (.pair A A))

private def bankParties (A : Format) (p : (Both A).obj) (j : B 3) :=
  parties p.1 p.2.1 p.2.2 (partyIndex j)

private def choice (A : Format) (c : Bool) (j : Fin 6) (i : A.pins) : (Both A).pins :=
  Sum.inr (parties c (.inl (.inl i), .inl (.inr i)) (.inr (.inl i), .inr (.inr i)) j)

private theorem choice_spec (A : Format) (x : (Both A).obj) (j : Fin 6) (i : A.pins) :
    A.code (parties x.1 x.2.1 x.2.2 j) i = (Both A).code x (choice A x.1 j i) := by
  obtain ⟨c, a, b⟩ := x
  cases c <;> fin_cases j <;> rfl

theorem cheap_parties (F : Type) [Field F] (A : Format) {t : ℕ} (hw : A.width ≤ t) :
    Cheap F 0 t (Both A) (.vec 3 A) (fun x i => parties x.1 x.2.1 x.2.2 (partyIndex i)) 3 := by
  let f := (Format.vec 3 A).code ∘ bankParties A ∘ (Both A).code.symm
  have rule (x : (Both A).pins → Bool) (j : B 3) (i : A.pins) :
      f x (j, i) = x (choice A (x (.inl ())) (partyIndex j) i) := by
    let y := (Both A).code.symm x
    change A.code (parties y.1 y.2.1 y.2.2 (partyIndex j)) i = _
    rw [choice_spec, show (Both A).code y = x from Equiv.apply_symm_apply _ _]
    rfl
  have H : Install.Depends f 3 := by
    rintro ⟨j, i⟩
    let a c := choice A c (partyIndex j) i
    refine ⟨{.inl (), a true, a false}, ?_, ?_⟩
    · exact Finset.card_le_three
    · intro x y he
      have b := he (.inl ()) (by simp)
      rw [rule, rule, b]
      apply he
      cases y (.inl ()) <;> simp [a]
  refine ⟨_, H.bnet F, ?_⟩
  change (Both A).width + (Format.vec 3 A).width + ((Both A).width + 134 * (Format.vec 3 A).width) ≤ _
  simp only [Both, Format.width_pair, Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

abbrev Report (d ℓ : ℕ) :=
  Format.pair .bit (.pair .bit (.pair (PairPath d ℓ) (.vec 3 (Path d ℓ))))

variable {d h e k ℓ : ℕ}

def report (x : (Inbox d h e k ℓ).obj) (i : B (h + e)) : (Report d ℓ).obj :=
  let y := rows x.1.2
  let ptr := y.control.2 i
  (y.control.1 i, y.active i && !(y.control.1 i) && !(y.control.1 ptr),
    hereEnds x i, fun j => parties x.1.1 (hereEnds x ptr) (hereEnds x i) (partyIndex j))

private theorem cheap_free (F : Type) [Field F] (t : ℕ) :
    Cheap F 0 t (.pair (.pair .bit .bit) .bit) .bit
      (fun x => x.1.1 && !x.1.2 && !x.2) 2 := by
  refine ⟨_, Coloring.small (A := .pair (.pair .bit .bit) .bit) (by simp) _, ?_⟩
  change 3 + 1 + 200 ≤ _
  ring_nf; omega

theorem cheap_report (F : Type) [Field F] (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Inbox d h e k ℓ) (.vec (h + e) (Report d ℓ)) report 220 := by
  let A := Inbox d h e k ℓ
  have ha := inbox_bound ht hw hd
  have hi := ht
  unfold Rows.overhead at hi
  have hp := pairPath_width ht
  have hp' : (Path d ℓ).width ≤ t := (Nat.le_add_right _ _).trans
    (by simpa only [PairPath, Format.width_pair] using hp)
  have hbit : (Format.vec (h + e) .bit).width ≤ 2 ^ (h + e) * (100 + t) ^ 4 := by
    rw [Format.width_vec, Format.width_bit]
    exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  have col : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x _ => x.1.1) 5 :=
    Cheap.project F ha hbit (fun i => .inl (.inl i.2)) (fun _ _ => rfl)
  have data := (Cheap.id F ha).fst.snd
  have ctl := data.comp (cheap_match F d h e k ℓ t ht hw hd)
  have active := (data.comp (cheap_rows F d h e k ℓ t ht hw hd)).fst
  have mask := ctl.fst
  have back := ctl.comp (Cheap.lookup F (h + e) t .bit (by omega) (by simp; omega))
  have free := ((active.pair mask).zip.pair back).zip.comp
    (Cheap.map _ (fun _ : B (h + e) => cheap_free F t))
  have here := cheap_ends F d h e k ℓ t ht hw hd
  have there := (here.pair ctl.snd).comp (Cheap.lookup F (h + e) t (PairPath d ℓ) (by omega) hp)
  have six := (col.pair (there.pair here).zip).zip.comp
    (Cheap.map _ (fun _ : B (h + e) => cheap_parties F (Path d ℓ) hp'))
  exact (mask.pair (free.pair (here.pair six).zip).zip).zip.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Lexicographic rank of a span at a host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) {l : ℕ}

def row (hl : S.k + S.e ≤ l) (t : S.Span) : B (S.h + l) :=
  (Match.rowIndex S.h l).symm (t.1.2.1, ((Match.rowIndex S.k S.e).symm
    (t.1.2.2, t.2)).castLE (Nat.pow_le_pow_right (by decide) hl))

abbrev spanOrd := S.row le_rfl

def spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) : S.Span :=
  let p := Match.rowIndex S.h (S.k + S.e) j
  let q := Match.rowIndex S.k S.e p.2
  ((v, p.1, q.1), q.2)

def borderLen (r : S.format.obj) (t : S.Span) :=
  if S.peer r t = none then S.width r t else 0

def borderStart (r : S.format.obj) (t : S.Span) :=
  ∑ i with i < S.spanOrd t, S.borderLen r (S.spanItem t.1.1 i)

@[simp] theorem spanItem_spanOrd (t : S.Span) : S.spanItem t.1.1 (S.spanOrd t) = t := by
  simp [spanItem, spanOrd, row]

@[simp] theorem spanOrd_spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) :
    S.spanOrd (S.spanItem v j) = j := by
  simp [spanItem, spanOrd, row]

theorem ext_span {t v : S.Span} (hh : t.1.1 = v.1.1) (he : S.spanOrd t = S.spanOrd v) : t = v := by
  rw [← S.spanItem_spanOrd t, hh, he, S.spanItem_spanOrd]

theorem rowIndex_lt {h e : ℕ} (i j : B h × B e) :
    (Match.rowIndex h e).symm i < (Match.rowIndex h e).symm j ↔
      i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2 := by
  have hlt (x y : B h × B e) (hxy : x.1 < y.1) :
      (Match.rowIndex h e).symm x < (Match.rowIndex h e).symm y := by
    change x.2.val + 2 ^ e * x.1.val < y.2.val + 2 ^ e * y.1.val
    have := Nat.mul_le_mul_left (2 ^ e) (show x.1.val + 1 ≤ y.1.val from hxy)
    rw [mul_add, mul_one] at this
    have := x.2.isLt
    omega
  rcases lt_trichotomy i.1 j.1 with hh|hh|hh
  · exact iff_of_true (hlt _ _ hh) (.inl hh)
  · change i.2.val + 2 ^ e * i.1.val < j.2.val + 2 ^ e * j.1.val ↔ _
    simp [hh]
  · exact iff_of_false (hlt _ _ hh).not_gt (fun h => h.elim hh.not_gt (fun e => hh.ne e.1.symm))

theorem row_less (hl : S.k + S.e ≤ l) (t u : S.Span) :
    S.row hl t < S.row hl u ↔ S.spanOrd t < S.spanOrd u := by
  simp [spanOrd, row, rowIndex_lt]

variable (r : S.format.obj)

theorem len_at (q : S.exposed r) : S.borderLen r q.val.1 = S.width r q.val.1 :=
  if_pos q.property

theorem border_le (t : S.Span) : S.borderLen r t ≤ S.load r t.1.1 := by
  unfold borderLen
  split_ifs with ht
  · let f (i : Fin (S.width r t)) : S.fiber r t.1.1 := ⟨⟨⟨t, i⟩, ht⟩, rfl⟩
    have hi : Function.Injective f := fun _ _ h =>
      Fin.ext (congrArg (fun q : S.fiber r t.1.1 => q.val.val.2.val) h)
    simpa only [load, Fintype.card_fin] using Fintype.card_le_of_injective f hi
  · exact Nat.zero_le _

variable {S r} [Field F] {a b : Wire} {G : Diagram F a b}

theorem Presentation.border_pos (p : S.Presentation r G) (t : S.Span) :
    0 < S.borderLen r t ↔ ∃ i, (p.boundary i).val.1 = t := by
  constructor
  · intro h
    unfold borderLen at h
    split_ifs at h with he
    · obtain ⟨i, hi⟩ := p.boundary.surjective ⟨⟨t, ⟨0, h⟩⟩, he⟩
      exact ⟨i, congrArg (fun z : S.exposed r => z.val.1) hi⟩
    · omega
  · rintro ⟨i, rfl⟩
    rw [S.len_at]
    exact Nat.zero_lt_of_lt (p.boundary i).val.2.isLt

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# A stage boundary with exposed bits

The data are a short record per occurrence, any auxiliary state
needed by the next step, and a dyadic bank for the actual payload.
At initialization the records are constants and each position of the
bank reads at most one exterior bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v}

structure Encoding (G : I → Diagram F x y) where
  scheme : Scheme F
  volume : ℕ
  height : ℕ
  extra : Format
  data : I → extra.obj
  rows : I → scheme.format.obj
  presents : ∀ i, scheme.Presentation (rows i) (G i)
  fits : ∀ i, scheme.Fits (rows i) volume height

namespace Encoding

variable {G : I → Diagram F x y} (E : Encoding G)

abbrev control := Format.pair E.scheme.format E.extra
abbrev payload := Fmt.payload E.scheme.m E.volume E.height
abbrev port := E.control.pair E.payload

def frame (i : I) (a : Val x) (b : Val y) : E.port.obj :=
  ((E.rows i, E.data i), E.scheme.store (E.rows i) (E.fits i) ((E.presents i).exterior a b))

def snapshot : Snapshot.{v} F x y :=
  ⟨I, fun i => (G i).eval, E.port, E.frame⟩

theorem width : E.port.width ≤ 2 ^ E.scheme.m * (2 ^ E.scheme.d * E.scheme.m + 2 ^ E.scheme.h * E.scheme.ℓ)
    + E.extra.width + (E.height + 1) * (2 * E.volume) := by
  rw [port, Format.width_pair, control, Format.width_pair, Scheme.format, Fmt.width_rows, Format.width_addr]
  exact Nat.add_le_add_left (Fmt.width_payload _ _ _) _

private theorem projected (i : I) :
    Install.Depends (E.port.code ∘ (fun p => E.frame i p.1 p.2) ∘ (bits (.pair x y)).symm) 1 := by
  let S := E.scheme
  let r := E.rows i
  let h := E.fits i
  let p := E.presents i
  rintro (u|u)
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  by_cases he : u ∈ Set.range (S.payload r h).wire
  · obtain ⟨j, rfl⟩ := he
    let z := p.boundary.symm ((S.index r h).symm j)
    have hz (t : slots (.pair x y) → Bool) :
        E.port.code (E.frame i ((bits (.pair x y)).symm t).1 ((bits (.pair x y)).symm t).2)
          (.inr ((S.payload r h).wire j)) = t z := by
      change (S.payload r h).store _ ((S.payload r h).wire j) = _
      rw [Payload.read_store, Function.comp_apply, ← p.boundary.apply_symm_apply ((S.index r h).symm j),
        p.exterior_boundary]
      exact congrFun ((bits (.pair x y)).apply_symm_apply t) z
    exact ⟨{z}, by simp, fun a b hab => (hz a).trans ((hab z (by simp)).trans (hz b).symm)⟩
  · refine ⟨∅, by simp, fun a b _ => ?_⟩
    exact ((S.payload r h).padding _ _ he).trans ((S.payload r h).padding _ _ he).symm

theorem start {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (i : I) :
    Map F u L (.wire (.pair x y)) E.port (fun p => E.frame i p.1 p.2)
      (4 * (wd x + wd y + 34 * E.port.width)) := by
  apply Map.circuit hu
  have h := (E.projected i).bnet F
  rw [card_slots] at h
  exact h

theorem finishes {u m : ℕ} {L : Set (Table F)} {k : E.port.obj → F}
    (hk : Kernel F u L E.port (.wire .unit) (fun x _ => k x) m)
    (he : ∀ i t, k ((E.rows i, E.data i), E.scheme.store (E.rows i) (E.fits i) t) =
      E.scheme.eval (E.rows i) t) : Finishes F u L E.snapshot m :=
  ⟨k, hk, fun i a b => (he i _).trans ((E.presents i).eval a b)⟩

end Encoding

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Grouped announcements

Groups sharing a neighbor list exchange their messages in one record.
Processing within each group uses its own map, so assembling the record
does not require a lookup table spanning the whole processor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u v n m d a s t : ℕ} {L : Set (Table F)}
  {I : Type*} {A H O : Format}

abbrev Fmt.groups (m d a : ℕ) (A : Format) := Fmt.bank m d (.vec a A)

def announce (msg : A.obj → H.obj) (reply : A.obj × (B d → H.obj) → O.obj)
    (x : (Fmt.groups m d a A).obj) : (Fmt.groups m d a O).obj :=
  fun i => ((x i).1, fun j => reply ((x i).2 j, fun w => msg ((x ((x i).1 w)).2 j)))

def announceCost (m d a v n : ℕ) (A H : Format) (s t : ℕ) :=
  gatherCost m d v n + 60 * (Fmt.groups m d a A).width +
    20 * (Format.vec m (.vec d (.vec a H))).width + 2 ^ m * 2 ^ a * (s + t)

private theorem process (hu : 3 ≤ u) {f : A.obj → H.obj} (hf : Map F u L A H f s) :
    Map F u L (Fmt.groups m d a A) (Fmt.groups m d a H)
      (fun x i => ((x i).1, fun j => f ((x i).2 j)))
      (2 ^ m * (4 * (Format.vec d (.addr m)).width + 2 ^ a * s)) := by
  have keep := Map.circuit (L := L) hu (Circuit.id F (.vec d (.addr m)))
  exact Map.vec _ (fun _ => keep.par (Map.vec _ (fun _ : B a => hf)))

theorem computes_announce (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a H).width ≤ v)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    {msg : A.obj → H.obj} {reply : A.obj × (B d → H.obj) → O.obj}
    (send : Map F u L A H msg s) (recv : Map F u L (.pair A (.vec d H)) O reply t) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a O) X
      (fun i => announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => 1)
      (announceCost m d a v n A H s t) := by
  let B₀ := Fmt.groups m d a A
  let R := Format.vec m (.vec d (.vec a H))
  let Z := Fmt.groups m d a (.pair A (.vec d H))
  let Y (j : I) : (Fmt.groups m d a H).obj :=
    fun i => ((X j i).1, fun k => msg ((X j i).2 k))
  have first := Computes.of_map (x := X) (y := Y) (process hu send) (fun _ => rfl)
  have relay := gather_neighbors (L := L) (.vec a H) hu ht hh Y hx
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F B₀))
    (fun _ => rfl)
  let zip (x : (Format.pair B₀ R).obj) : Z.obj :=
    fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, fun w => x.2 i w j))
  have stage : Circuit F (.pair B₀ R) Z zip ((Format.pair B₀ R).width + 2 * Z.width) := by
    let pins : Z.pins → (Format.pair B₀ R).pins
      | (i, .inl q) => .inl (i, .inl q)
      | (i, .inr (j, .inl q)) => .inl (i, .inr (j, q))
      | (i, .inr (j, .inr (w, q))) => .inr (i, w, j, q)
    apply Circuit.project pins
    rintro x ⟨i, q | ⟨j, q | ⟨w, q⟩⟩⟩ <;> rfl
  have post := (Map.circuit hu stage).comp (process (m := m) (a := a) (d := d) hu recv)
  have mid := keep.pair hu (first.comp relay)
  have h := mid.comp (Computes.of_map post (y := fun i =>
    announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  simp only [announceCost, B₀, R, Z, Fmt.groups, Fmt.bank, Format.width_pair, Format.width_vec]
  ring_nf
  omega

namespace Match
variable {h e k ℓ : ℕ}

abbrev Initial (d h e k ℓ : ℕ) :=
  Format.pair .bit (.pair (.vec h .bit) (.vec h (Fmt.occ d h e k ℓ)))

abbrev Tags (h ℓ : ℕ) := Format.vec h (.addr ℓ)

def tags (x : (Initial d h e k ℓ).obj) : (Tags h ℓ).obj := fun i => (x.2.2 i).1

def prepare (x : (Initial d h e k ℓ).obj × (B d → (Tags h ℓ).obj)) :
    (Format.pair .bit (Input d h e k ℓ)).obj :=
  (x.1.1, x.1.2.1, x.1.2.2, fun i j => x.2 j i)

def prepared (x : (Fmt.groups m d a (Initial d h e k ℓ)).obj) :=
  announce (A := Initial d h e k ℓ) (H := Tags h ℓ) (O := .pair .bit (Input d h e k ℓ))
    tags prepare x

def prepareCost (m d a h e k ℓ v n : ℕ) :=
  let A := Initial d h e k ℓ
  let H := Tags h ℓ
  let O := Format.pair .bit (Input d h e k ℓ)
  announceCost m d a v n A H (4 * (A.width + 2 * H.width))
    (4 * ((Format.pair A (.vec d H)).width + 2 * O.width))

theorem computes_prepared (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a (Tags h ℓ)).width ≤ v)
    (X : I → (Fmt.groups m d a (Initial d h e k ℓ)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec a (Initial d h e k ℓ)) (X i)) :
    Computes F u L (Fmt.groups m d a (Initial d h e k ℓ))
      (Fmt.groups m d a (.pair .bit (Input d h e k ℓ))) X (prepared ∘ X) (fun _ => 1)
      (prepareCost m d a h e k ℓ v n) := by
  let A := Initial d h e k ℓ
  let H := Tags h ℓ
  let D := Format.pair A (.vec d H)
  let O := Format.pair .bit (Input d h e k ℓ)
  have send : Circuit F A H tags (A.width + 2 * H.width) :=
    Circuit.project (fun i => .inr (.inr (i.1, .inl i.2))) (fun _ _ => rfl)
  have recv : Circuit F D O prepare (D.width + 2 * O.width) := by
    let idx : O.pins → D.pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
      | .inr (.inr (.inr (j, l, i))) => .inr (l, j, i)
    apply Circuit.project idx
    rintro x (i | i | i | ⟨j, l, i⟩) <;> rfl
  exact computes_announce hu ht hh X hx (Map.circuit hu send) (Map.circuit hu recv)

abbrev Messages (d h ℓ : ℕ) := Format.vec h (Move d ℓ)
abbrev Reports (d h e ℓ : ℕ) := Format.vec (h + e) (Report d ℓ)

def announced (x : (Fmt.groups m d a (Directed d h e k ℓ)).obj) :=
  announce (A := Directed d h e k ℓ) (H := Messages d h ℓ) (O := Reports d h e ℓ)
    (fun y => action y.1 y.2) report x

def reportCost (m d a h e k ℓ v n t : ℕ) :=
  announceCost m d a v n (Directed d h e k ℓ) (Messages d h ℓ)
    (4 * (2 ^ (h + e) * (100 + t) ^ 180)) (4 * (2 ^ (h + e) * (100 + t) ^ 220))

private theorem of_cheap {s t c : ℕ} {f : A.obj → H.obj} (hu : 3 ≤ u)
    (hc : Cheap F s t A H f c) : Map F u L A H f (4 * (2 ^ s * (100 + t) ^ c)) := by
  obtain ⟨q, hq, hb⟩ := hc
  exact (Map.circuit hu hq).mono (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans hb))

theorem computes_announced (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a (Messages d h ℓ)).width ≤ v)
    (ho : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t)
    (X : I → (Fmt.groups m d a (Directed d h e k ℓ)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec a (Directed d h e k ℓ)) (X i)) :
    Computes F u L (Fmt.groups m d a (Directed d h e k ℓ)) (Fmt.groups m d a (Reports d h e ℓ))
      X (announced ∘ X) (fun _ => 1) (reportCost m d a h e k ℓ v n t) :=
  computes_announce hu ht hh X hx (of_cheap hu (cheap_action F d h e k ℓ t ho hw hd))
    (of_cheap hu (cheap_report F d h e k ℓ t ho hw hd))

/-- Agreement on the layout bit within a group suffices. The output
contains the forward and untouched masks, both old ends and all parties. -/
theorem announced_eq (x : (Fmt.groups m d a (Directed d h e k ℓ)).obj) (j : B a)
    (col : Bool) (hc : ∀ v, ((x v).2 j).1 = col) (v : B m) (i : B (h + e)) :
    let nav := fun w => (x w).1
    let data := fun w => ((x w).2 j).2
    let q := rows (data v)
    (announced x v).2 j i =
      (q.control.1 i, q.active i && !(q.control.1 i) && !(q.control.1 (q.control.2 i)),
        localEnds nav data col v i, fun z => localParties nav data col v i (partyIndex z)) := by
  simp only [announced, announce, report, hereEnds, hc, localParties, localEnds]

/-- Two whole-record transfers suffice for all groups at once. The
processing between transfers is trivalent. -/
theorem computes_reports (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a (Messages d h ℓ)).width ≤ v)
    (ho : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t)
    (X : I → (Fmt.groups m d a (Initial d h e k ℓ)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec a (Initial d h e k ℓ)) (X i)) :
    Computes F u L (Fmt.groups m d a (Initial d h e k ℓ)) (Fmt.groups m d a (Reports d h e ℓ))
      X (announced ∘ prepared ∘ X) (fun _ => 1)
      (prepareCost m d a h e k ℓ v n + reportCost m d a h e k ℓ v n t) := by
  have htags : (Format.vec a (Tags h ℓ)).width ≤ v := by
    refine le_trans ?_ hh
    simp only [Tags, Messages, Format.width_vec, Move, Format.width_pair, Format.width_addr]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have labels := computes_prepared (L := L) hu ht htags X hx
  have result := computes_announced (L := L) hu ht hh ho hw hd (prepared ∘ X) hx
  simpa only [mul_one] using labels.comp result

end Match
end OAI.LinearAlgebra.MatrixExponent.Assembly
end


