-- Prove2me | Definitions.hex_a1.hex_22.Def_SQChunk051
-- name    : SQChunk051
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:48:24.479255+00:00
-- url     : https://prove2.me/theorems/a122777a-b809-5903-adbd-db0d3a7f766e
-- title:
--   SQChunk051
-- statement:
--   SQChunk051 following staged handoff handoffs/squareexp/chunk_51.lean. Square-exponent chunk 51 continuing the OAI SpectralBooks MatrixExponent assembly; predecessor SQChunk050 now published (job 56f291f9 PUBLISHED tid 6b5ae795-c435-595e-af57-11c75db3d530, run149 GET-once). Sandbox-validated under Lean v4.33.1 per handoff metadata (STAGED-READY, 8754 jobs) and gate149 own rebuild EXIT0.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_51.lean (gate run149).

import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_08.hex_7d.Def_SQChunk019
import Definitions.hex_2a.hex_0d.Def_SQChunk042
import Definitions.hex_24.hex_db.Def_SQChunk043
import Definitions.hex_dc.hex_08.Def_SQChunk044
import Definitions.hex_6b.hex_5a.Def_SQChunk050
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Dense -/

/-!
# Decoding the weight of a contracted station

Atom arguments refer either to exposed arguments of the new station
or to wires summed out inside it. Neither the decoder nor the atom
values need the absolute names of any exterior or internal wires.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Classical

structure History (F X : Type) where
  A : Type
  E : Type
  [atoms : Fintype A]
  [internal : Fintype E]
  I : A → Type
  value : ∀ a, (I a → Bool) → F
  read : ∀ a, I a → X ⊕ E

attribute [instance] History.atoms History.internal

namespace History
variable {F X V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}

def eval (H : History F X) (x : X → Bool) :=
  ∑ z : H.E → Bool, ∏ t, H.value t (Sum.elim x z ∘ H.read t)

variable {G : Diagram F a b} (C : G.Clustering V E)

/-- Track a port all the way through a cluster. Both ends of a hidden
wire give the very same address. -/
def address : G.End → C.collapse.End ⊕ (Σ v, C.hidden v)
  | .inl (.inl x) => .inl (.inl (.inl x))
  | .inr (.inl y) => .inl (.inr (.inl y))
  | .inl (.inr e) => (C.edges.symm e).map (fun i => .inl (.inr i)) id
  | .inr (.inr e) => (C.edges.symm e).map (fun i => .inr (.inr i)) id

def named (G : Diagram F a b) (v : G.V) : G.Port v ↪ G.End where
  toFun i := G.portEquiv ⟨v, i⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp (G.portEquiv.injective h)).2

omit [Field F] in
private theorem sample (G : Diagram F a b) (v : G.V) (x y) :
    Transcript.sample (G.table v) (Sum.elim x y ∘ named G v) = G.weight v x y := rfl

private theorem read_address (w : C.collapse.End → Bool) (z : C.Inside) (p : G.End) :
    Sum.elim w (fun e => z e.1 e.2) (address C p) =
      Sum.elim (C.lift (w ∘ Sum.inl) z) (C.lift (w ∘ Sum.inr) z) p := by
  rcases p with (i|e)|(j|e)
  · rfl
  · change Sum.elim _ _ ((C.edges.symm e).map _ _) = Sum.elim _ _ (C.edges.symm e)
    cases C.edges.symm e <;> rfl
  · rfl
  · change Sum.elim _ _ ((C.edges.symm e).map _ _) = Sum.elim _ _ (C.edges.symm e)
    cases C.edges.symm e <;> rfl

variable (H : History F X) (v : V) (out : C.collapse.Port v ≃ X)

/-- A certificate checked pointwise on the atom and bit names. -/
structure Presents where
  atom : H.A ≃ {t // C.owner t = v}
  hidden : H.E ≃ C.hidden v
  arg : ∀ i, G.Port (atom i).val → H.I i
  localValue : ∀ i w, H.value i w = Transcript.sample (G.table (atom i).val) (w ∘ arg i)
  links : ∀ i j, address C (named G (atom i).val j) =
    (H.read i (arg i j)).map (fun p => named C.collapse v (out.symm p)) (fun e => ⟨v, hidden e⟩)

abbrev Bit := C.collapse.End ⊕ (Σ u, C.hidden u)

def embed (hidden : H.E ≃ C.hidden v) : X ⊕ H.E → Bit C :=
  Sum.map (fun p => named C.collapse v (out.symm p)) (fun e => ⟨v, hidden e⟩)

def factor (t : G.V) (w : Bit C → Bool) : F :=
  G.weight t (w ∘ address C ∘ Sum.inl) (w ∘ address C ∘ Sum.inr)

/-- A local correspondence may omit idle factors. Its tests need no
choice of an ordering of the old atom arguments. -/
structure Traces where
  atom : H.A ↪ {t // C.owner t = v}
  hidden : H.E ≃ C.hidden v
  entry : ∀ i w, H.value i (w ∘ embed C H v out hidden ∘ H.read i) = factor C (atom i) w
  idle : ∀ t ∉ Set.range atom, ∀ w, factor C t.val w = 1

variable {C H v out}

def Presents.traces (p : Presents C H v out) : Traces C H v out where
  atom := p.atom.toEmbedding
  hidden := p.hidden
  idle j hj := (hj (p.atom.surjective j)).elim
  entry i w := by
    rw [p.localValue, factor, ← sample]
    apply congrArg
    funext t
    change w (embed C H v out p.hidden (H.read i (p.arg i t))) = _
    unfold embed
    rw [← p.links]
    simp only [Function.comp_apply]
    cases named G (p.atom i).val t <;> rfl

theorem Traces.correct (p : Traces C H v out) (x : X → Bool) :
    H.eval x = Transcript.sample (C.collapse.table v) (x ∘ out) := by
  let f := named C.collapse v
  let w := Function.extend f (x ∘ out) (fun _ => false)
  have hw (t : C.collapse.Port v) : w (named C.collapse v t) = x (out t) :=
    f.injective.extend_apply _ _ _
  have eqn : x ∘ out = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∘ f := by
    funext t; rw [Function.comp_apply, ← hw]
    change w (f t) = Sum.elim _ _ (f t)
    cases f t <;> rfl
  rw [eqn, sample, C.weight_collapse]
  unfold eval
  refine Fintype.sum_equiv (p.hidden.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro z
  let Z : C.Inside := Function.update (fun _ _ => false) v (z ∘ p.hidden.symm)
  let tape : Bit C → Bool := Sum.elim w (fun e => Z e.1 e.2)
  have hread : Sum.elim x z = tape ∘ embed C H v out p.hidden := by
    funext t
    cases t with
    | inl t => simp [tape, embed, hw]
    | inr e => simp [tape, embed, Z]
  have ha : tape ∘ address C = Sum.elim (C.lift (w ∘ Sum.inl) Z) (C.lift (w ∘ Sum.inr) Z) :=
    funext (read_address C w Z)
  have hf (i : G.V) :
      G.weight i (C.lift (w ∘ Sum.inl) Z) (C.lift (w ∘ Sum.inr) Z) = factor C i tape := by
    unfold factor
    simp only [← Function.comp_assoc, ha]
    rfl
  change _ = ∏ t : {t // C.owner t = v}, G.weight t (C.lift _ Z) (C.lift _ Z)
  simp only [hf, hread, Function.comp_assoc, p.entry]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image p.atom))]
  · rw [Finset.prod_image p.atom.injective.injOn]
  · intro j _ hj
    exact p.idle j (by simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hj) tape

theorem Presents.correct (p : Presents C H v out) (x : X → Bool) :
    H.eval x = Transcript.sample (C.collapse.table v) (x ∘ out) :=
  p.traces.correct x

end History
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Local contraction codes

A port reference describes an entire contiguous fragment. The bit
width of a bundle may exceed the size of the code. A common length
table can, for example, give lengths and offsets in bundle units.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Classical

abbrev Positions {e : ℕ} (w : B e → ℕ) := Σ i, Fin (w i)

/-- The dictionary and the length scale are fixed across all sites. -/
structure Menu (F : Type) (l s d : ℕ) where
  width : B l → B s → ℕ
  value : (i : B l) → (Positions (width i) → Bool) → F
  length : B d → ℕ

/-- The flag is set for a hidden span. -/
abbrev pointer (e d : ℕ) : Format := .pair .bit (.pair (.addr e) (.addr d))

abbrev code (m e l s d : ℕ) : Format :=
  .pair (.vec e (.addr d)) (.vec m (.pair .bit (.pair (.addr l) (.vec s (pointer e d)))))

theorem width_code (m e l s d : ℕ) :
    (code m e l s d).width = 2 ^ e * d + 2 ^ m * (1 + (l + 2 ^ s * (1 + (e + d)))) := by
  simp [code, pointer]

namespace Menu
variable {F : Type} {m e l s d : ℕ} (M : Menu F l s d)
variable (w : B e → ℕ) (c : (code m e l s d).obj)

abbrev Atom := {i : B m // (c.2 i).1 = true}
abbrev label (i : Atom c) := (c.2 i).2.1
abbrev ref (i : Atom c) (j : B s) := (c.2 i).2.2 j
abbrev hidden (j : B e) := M.length (c.1 j)

def capacity (p : (pointer e d).obj) :=
  if p.1 then M.hidden c p.2.1 else w p.2.1

def Fits : Prop :=
  ∀ (i : Atom c) (j : B s) (t : Fin (M.width (label c i) j)),
    M.length (ref c i j).2.2 + t.val < M.capacity w c (ref c i j)

def resolve (p : (pointer e d).obj) (t : Fin (M.capacity w c p)) :
    Positions w ⊕ Positions (M.hidden c) :=
  if h : p.1 then .inr ⟨p.2.1, ⟨t.val, by simpa [capacity, h] using t.isLt⟩⟩
  else .inl ⟨p.2.1, ⟨t.val, by simpa [capacity, h] using t.isLt⟩⟩

def history (h : M.Fits w c) : History F (Positions w) where
  A := Atom c
  E := Positions (M.hidden c)
  I i := Positions (M.width (label c i))
  value i := M.value (label c i)
  read i p := M.resolve w c (ref c i p.1) ⟨_, h i p.1 p.2⟩

/-- A table is decoded without access to its global station number. -/
def decode [Field F] (x : Positions w → Bool) : F :=
  if h : M.Fits w c then (M.history w c h).eval x else 0

theorem decode_eq [Field F] {V E : Type} [Fintype V] [Fintype E] {a b : Wire}
    {G : Diagram F a b} (C : G.Clustering V E) (v : V)
    (p : C.collapse.Port v ≃ Positions w) (h : M.Fits w c)
    (trace : Traces C (M.history w c h) v p) (x : Positions w → Bool) :
    M.decode w c x = Transcript.sample (C.collapse.table v) (x ∘ p) := by
  rw [decode, dif_pos h]
  exact trace.correct x

end Menu
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-!
# Packing local histories at their actual widths

Every tag is a nonnegative integer. Its length is the number of bits
needed to represent it, with zero using no bits. Store a short length
at every slot and enumerate the truncated tags in the corresponding
product space. The long part of the new tag is bounded by the *sum*
of the occupied lengths, with coefficient one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Dense
open Coloring
open scoped Classical

def used (n : ℕ) := Nat.clog 2 (n + 1)

theorem used_le {n d : ℕ} : used n ≤ d ↔ n < 2 ^ d := by
  exact Nat.clog_le_iff_le_pow (by decide)

@[simp] theorem used_zero : used 0 = 0 := by simp [used]

variable {I : Type} [Fintype I] [DecidableEq I] {l k : ℕ}

def cost (x : I → B l) := ∑ i, used (x i).val

def widths (x : I → B l) (i : I) : B (used l) :=
  ⟨used (x i).val, (used_le.mpr (x i).isLt).trans_lt (used_le.mp le_rfl)⟩

abbrev values (b : I → B (used l)) := (i : I) → B (b i).val

def trim (x : I → B l) : values (widths x) :=
  fun i => ⟨(x i).val, used_le.mp le_rfl⟩

def header (I : Type) [Fintype I] (k l : ℕ) := k + Fintype.card I * used l

private def heads : B k × (I → B (used l)) ≃ B (header I k l) :=
  Fintype.equivOfCardEq (by simp [B, ← pow_mul, mul_comm]; rw [header, pow_add])

private def number {b : I → B (used l)} (v : values b) : ℕ :=
  (Fintype.equivFin (values b) v).val

def pack (z : B k × (I → B l)) : ℕ :=
  (heads (z.1, widths z.2)).val + 2 ^ (header I k l) * number (trim z.2)

theorem length (z : B k × (I → B l)) : used (pack z) ≤ header I k l + cost z.2 := by
  have hn : number (trim z.2) < 2 ^ cost z.2 := by
    have h := (Fintype.equivFin (values (widths z.2)) (trim z.2)).isLt
    change number (trim z.2) < Fintype.card (values (widths z.2)) at h
    change number (trim z.2) < Fintype.card ((i : I) → B ((widths z.2) i).val) at h
    rw [Fintype.card_pi] at h
    simp only [B, Fintype.card_fin, Finset.prod_pow_eq_pow_sum] at h
    exact h
  rw [used_le, pow_add]
  unfold pack
  calc
    _ < 2 ^ (header I k l) + 2 ^ (header I k l) * number (trim z.2) :=
      Nat.add_lt_add_right (heads (z.1, widths z.2)).isLt _
    _ = 2 ^ (header I k l) * (number (trim z.2) + 1) := by rw [mul_add, mul_one, add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hn

private theorem number_eq {a b : I → B (used l)} {v : values a} {w : values b}
    (h : a = b) (e : number v = number w) : ∀ i, (v i).val = (w i).val := by
  subst b
  have hh : v = w := (Fintype.equivFin _).injective (Fin.ext e)
  simp only [hh, implies_true]

theorem injective : Function.Injective (pack (I := I) (k := k) (l := l)) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have he := congrArg (· % 2 ^ (header I k l)) h
  simp only [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at he
  have hh := heads.injective (Fin.ext he)
  obtain ⟨rfl, hw⟩ := Prod.mk.inj hh
  have he' : number (trim x) = number (trim y) := by
    unfold pack at h
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)
  have hxy : x = y := funext fun i => Fin.ext (number_eq hw he' i)
  rw [hxy]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Dense
end

/-!
# Interpreting the local stub arrays

A colony label is unique only inside its host. A neighbor index is
local to the source host. Neither field needs global address bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring Packing

variable {V E P : Type} {r d h e k ℓ : ℕ}

/-- Common indexing of all local arrays. Source and destination use
the same convention for colony labels. -/
structure Stubs (src dst : E → P) (ix : E → Cell r) (owner : P → V) (d h e ℓ : ℕ) where
  block : Cell r ↪ B h
  tag : P → B ℓ
  separate : ∀ p q, owner p = owner q → tag p = tag q → p = q
  stub : E → B e
  unique : ∀ i j, src i = src j → ix i = ix j → stub i = stub j → i = j
  near : E → B d
  neighbor : ∀ i j, src i = src j → (near i = near j ↔ owner (dst i) = owner (dst j))

namespace Stubs
variable {src dst : E → P} {ix : E → Cell r} {owner : P → V}
  (f : Stubs src dst ix owner d h e ℓ)

def pos (i : E) := (rowIndex h e).symm (f.block (ix i), f.stub i)
def key (p : P) := (Labels h ℓ d).serial (0, f.tag p, 0)

variable (x : V → (Input d h e k ℓ).obj) (c : Color r)

/-- The active records enumerate exactly the outgoing units. Only the
local and remote colony keys on those units must be correct. -/
structure Records : Prop where
  active : ∀ v b j, (((x v).2.1 b).2 j).1 = true ↔
    ∃ i, owner (src i) = v ∧ f.block (ix i) = b ∧ f.stub i = j
  color : ∀ i, (x (owner (src i))).1 (f.block (ix i)) = true ↔ thick c (ix i)
  label : ∀ i, ((x (owner (src i))).2.1 (f.block (ix i))).1 = f.tag (src i)
  slot : ∀ i, (((x (owner (src i))).2.1 (f.block (ix i))).2 (f.stub i)).2.1 = f.near i
  remote : ∀ i, (x (owner (src i))).2.2 (f.block (ix i)) (f.near i) = f.tag (dst i)

theorem represents (rec : f.Records x c) (p : P) :
    (rows (x (owner p))).Represents src dst ix c p f.pos (f.key p) := by
  have addr (i : E) : rowIndex h e (f.pos i) = (f.block (ix i), f.stub i) :=
    (rowIndex h e).apply_symm_apply _
  have source (i : E) : (rows (x (owner (src i)))).src (f.pos i) = f.key (src i) := by
    simp only [Rows.src, rows, addr, rec.label, key]
  have dest (i : E) : (rows (x (owner (src i)))).dest (f.pos i) =
      (Labels h ℓ d).serial (0, f.tag (dst i), f.near i) := by
    simp only [Rows.dest, rows, addr, rec.slot, rec.remote]
  constructor
  · intro i j hi hj eq
    have hr := congrArg (rowIndex h e) eq
    rw [addr, addr] at hr
    exact f.unique i j (hi.trans hj.symm) (f.block.injective (Prod.mk.inj hr).1) (Prod.mk.inj hr).2
  · intro i hi
    simp only [Rows.active, rows, addr]
    exact (rec.active _ _ _).mpr ⟨i, congrArg owner hi, rfl, rfl⟩
  · intro j hj ht
    obtain ⟨i, ho, hb, hs⟩ := (rec.active (owner p) _ _).mp hj
    have hp : f.pos i = j := (rowIndex h e).injective ((addr i).trans (Prod.ext hb hs))
    rw [← ho, ← hp, source] at ht
    have he := (Labels h ℓ d).serial.injective ht
    exact ⟨i, f.separate _ _ ho (congrArg (fun z => z.2.1) he), hp⟩
  · intro i hi
    simpa only [hi] using source i
  · intro i hi
    subst p
    simpa only [Rows.thick, rows, addr] using rec.color i
  · intro i j hi hj
    have ht := dest i
    have hu := dest j
    rw [hi] at ht
    rw [hj] at hu
    rw [ht, hu, Equiv.apply_eq_iff_eq]
    have hn := f.neighbor i j (hi.trans hj.symm)
    constructor
    · intro eq
      exact f.separate _ _ (hn.mp (congrArg (fun z => z.2.2) eq)) (congrArg (fun z => z.2.1) eq)
    · intro eq
      rw [eq, hn.mpr (congrArg owner eq)]
  · intro i j _ _
    simp only [Rows.item, rows, addr, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true,
      f.block.injective.eq_iff]

end Stubs
end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Entry -/

/-!
# Encoding the active atoms and local wire spans

Unused atom slots are turned off. Unused hidden slots have zero
width. Counting them as unused but positive-width wires would
multiply a contraction by an unwanted power of two.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Classical Coloring

structure Packed (A T : Type) (e l s d : ℕ) where
  tag : A → B l
  width : T → B d
  ptr : A → B s → (B e ⊕ T) × B d

namespace Packed
variable {A T F : Type} {m e l s d : ℕ}
  (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

def link (r : (B e ⊕ T) × B d) : (pointer e d).obj :=
  (r.1.isRight, Sum.elim id f r.1, r.2)

def encode : (code m e l s d).obj :=
  (Function.extend f p.width (fun _ => 0),
   Function.extend g (fun i => (true, p.tag i, link f ∘ p.ptr i))
     (fun _ => (false, 0, fun _ => (false, 0, 0))))

theorem store (i : A) :
    ((p.encode g f).2 (g i)) = (true, p.tag i, link f ∘ p.ptr i) :=
  by simp only [encode, g.injective.extend_apply]

def atoms : A ≃ Menu.Atom (p.encode g f) := Equiv.ofBijective
  (fun i => ⟨g i, by rw [store]⟩) ⟨fun _ _ h => g.injective (congrArg Subtype.val h), by
    rintro ⟨j, hj⟩
    by_cases he : j ∈ Set.range g
    · obtain ⟨i, rfl⟩ := he
      exact ⟨i, rfl⟩
    · simp only [encode] at hj
      rw [Function.extend_apply' _ _ _ he] at hj
      cases hj⟩

@[simp] theorem tag_eq (i : A) : Menu.label (p.encode g f) (p.atoms g f i) = p.tag i :=
  congrArg (fun a => a.2.1) (p.store g f i)

@[simp] theorem ref_eq (i : A) (j : B s) :
    Menu.ref (p.encode g f) (p.atoms g f i) j = link f (p.ptr i j) :=
  congrArg (fun a => a.2.2 j) (p.store g f i)

variable (M : Menu F l s d) (w : B e → ℕ)

abbrev Inner := Σ t : T, Fin (M.length (p.width t))

@[simp] theorem hidden_eq (t : T) :
    M.hidden (p.encode g f) (f t) = M.length (p.width t) :=
  by simp only [Menu.hidden, encode, f.injective.extend_apply]

def inner (h₀ : M.length 0 = 0) : p.Inner M ≃ Positions (M.hidden (p.encode g f)) :=
  Equiv.ofBijective (fun t => ⟨f t.1, (t.2.cast (p.hidden_eq g f M t.1).symm)⟩) ⟨by
    rintro ⟨i, n⟩ ⟨j, r⟩ h
    have hi : i = j := f.injective (congrArg Sigma.fst h)
    subst j
    have hr : n.val = r.val := congrArg (fun x => x.2.val) h
    rw [Fin.ext hr], by
    rintro ⟨j, r⟩
    by_cases he : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := he
      exact ⟨⟨i, r.cast (p.hidden_eq g f M i)⟩, rfl⟩
    · have ht : M.hidden (p.encode g f) j = 0 := by
        simp only [Menu.hidden, encode]
        rw [Function.extend_apply' _ _ _ he, h₀]
      exact (Fin.elim0 (r.cast ht))⟩

def cap (r : (B e ⊕ T) × B d) := Sum.elim w (M.length ∘ p.width) r.1

theorem cap_eq (r : (B e ⊕ T) × B d) :
    M.capacity w (p.encode g f) (link f r) = p.cap M w r := by
  rcases r with ⟨i|t, x⟩
  · rfl
  · exact p.hidden_eq g f M t

def Fits := ∀ i j (t : Fin (M.width (p.tag i) j)),
  M.length (p.ptr i j).2 + t.val < p.cap M w (p.ptr i j)

theorem fits_code (h : p.Fits M w) : M.Fits w (p.encode g f) := by
  intro i
  obtain ⟨t, rfl⟩ := (p.atoms g f).surjective i
  intro j
  rw [tag_eq, ref_eq, cap_eq]
  exact h t j

def resolve (r : (B e ⊕ T) × B d) (i : Fin (p.cap M w r)) : Positions w ⊕ p.Inner M :=
  match r with
  | (.inl b, _) => .inl ⟨b, i⟩
  | (.inr t, _) => .inr ⟨t, i⟩

theorem resolve_eq (h₀ : M.length 0 = 0) (r : (B e ⊕ T) × B d)
    (i : Fin (p.cap M w r)) :
    M.resolve w (p.encode g f) (link f r) (i.cast (p.cap_eq g f M w r).symm) =
      (p.resolve M w r i).map id (p.inner g f M h₀) := by
  rcases r with ⟨b|t, x⟩ <;> rfl

variable [Fintype A] [Fintype T]

def history (h : p.Fits M w) : History F (Positions w) where
  A := A
  E := p.Inner M
  I i := Positions (M.width (p.tag i))
  value i := M.value (p.tag i)
  read i t := p.resolve M w (p.ptr i t.1) ⟨_, h i t.1 t.2⟩

private theorem value_congr {a b : B l} (he : a = b)
    {x : Positions (M.width a) → Bool} {y : Positions (M.width b) → Bool}
    (h : ∀ j t, x ⟨j, t⟩ = y ⟨j, t.cast (congrArg (fun a => M.width a j) he)⟩) :
    M.value a x = M.value b y := by
  subst b
  exact congrArg _ (funext (fun ⟨j, t⟩ => h j t))

omit [Fintype A] [Fintype T] in
private theorem resolve_congr {i j : (pointer e d).obj} (he : i = j)
    {v : Fin (M.capacity w (p.encode g f) i)} {u : Fin (M.capacity w (p.encode g f) j)}
    (hv : v.val = u.val) :
    M.resolve w (p.encode g f) i v = M.resolve w (p.encode g f) j u := by
  subst j
  rw [Fin.ext hv]

private theorem eval_equiv [Field F] {X : Type} (U V : History F X)
    (a : U.A ≃ V.A) (t : U.E ≃ V.E) (x : X → Bool)
    (h : ∀ z i, U.value i (Sum.elim x z ∘ U.read i) =
      V.value (a i) (Sum.elim x (z ∘ t.symm) ∘ V.read (a i))) :
    U.eval x = V.eval x := by
  unfold eval
  apply Fintype.sum_equiv (t.arrowCongr (Equiv.refl Bool))
  intro z
  exact Fintype.prod_equiv a _ _ (h z)

theorem decode [Field F] (h₀ : M.length 0 = 0) (h : p.Fits M w) (x : Positions w → Bool) :
    M.decode w (p.encode g f) x = (p.history M w h).eval x := by
  let c := p.encode g f
  let e := p.inner g f M h₀
  let hc := p.fits_code g f M w h
  rw [Menu.decode, dif_pos hc]
  symm
  refine eval_equiv (p.history M w h) (M.history w c hc) (p.atoms g f) e x ?_
  intro z i
  apply value_congr M (p.tag_eq g f i).symm
  intro j t
  let r := p.ptr i j
  let q : Fin (p.cap M w r) := ⟨_, h i j t⟩
  let u := Menu.ref c (p.atoms g f i) j
  have hu : u = link f r := p.ref_eq g f i j
  let k := t.cast (congrArg (fun a => M.width a j) (p.tag_eq g f i).symm)
  let o : Fin (M.capacity w c u) := ⟨_, hc (p.atoms g f i) j k⟩
  have ho : M.resolve w c u o = (p.resolve M w r q).map id e := by
    rw [← p.resolve_eq g f M w h₀]
    apply p.resolve_congr g f M w hu
    change M.length u.2.2 + t.val = M.length r.2 + t.val
    rw [hu]; rfl
  change Sum.elim x z (p.resolve M w r q) =
    Sum.elim x (z ∘ e.symm) (M.resolve w c u o)
  rw [ho]
  cases p.resolve M w r q with
  | inl a => rfl
  | inr a => exact (congrArg z (e.symm_apply_apply a)).symm

end Packed
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-!
# A common menu for heterogeneous atomic factors

Spans of different types share one address space. The description
contains no array of scalar coefficients. A label fixes both the
span widths and the function of their bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Classical

structure Atom (F : Type) where
  Span : Type
  width : Span → ℕ
  weight : ((j : Span) → Fin (width j) → Bool) → F

variable {F : Type} {s l d : ℕ}

structure Entry (F : Type) (s : ℕ) where
  width : B s → ℕ
  weight : (Positions width → Bool) → F

def Atom.pack (a : Atom F) (index : a.Span ↪ B s) : Entry F s where
  width := Function.extend index a.width (fun _ => 0)
  weight x := a.weight fun j t => x ⟨index j, t.cast (index.injective.extend_apply _ _ _).symm⟩

def Entry.eval (e : Entry F s) (x : B s → ℕ → Bool) := e.weight fun j => x j.1 j.2.val

theorem Atom.eval_pack (a : Atom F) (index : a.Span ↪ B s) (x : B s → ℕ → Bool) :
    (a.pack index).eval x = a.weight (fun j t => x (index j) t.val) := rfl

variable {L : Type} [Field F] (a : L → Atom F)
    (names : L ↪ B l) (index : ∀ i, (a i).Span ↪ B s) (len : B d → ℕ)

private def entries := Function.extend names (fun i => (a i).pack (index i))
  (fun _ => (⟨fun _ => 0, fun _ => 1⟩ : Entry F s))

def menu : Menu F l s d where
  width i := (entries a names index i).width
  value i := (entries a names index i).weight
  length := len

theorem menu_width (i : L) (j : (a i).Span) :
    (menu a names index len).width (names i) (index i j) = (a i).width j := by
  simp only [menu, entries, names.injective.extend_apply, Atom.pack, (index i).injective.extend_apply]

theorem menu_empty (i : L) (j : B s) (hj : j ∉ Set.range (index i)) :
    (menu a names index len).width (names i) j = 0 := by
  simp only [menu, entries, names.injective.extend_apply, Atom.pack]
  exact Function.extend_apply' _ _ _ hj

theorem menu_value (i : L) (x : B s → ℕ → Bool) :
    (menu a names index len).value (names i) (fun j => x j.1 j.2.val) =
      (a i).weight (fun j t => x (index i j) t.val) := by
  change (entries a names index (names i)).eval x = _
  rw [entries, names.injective.extend_apply, Atom.eval_pack]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Matching -/

/-!
# Local movement of thin occurrences

The column contraction moves a whole occurrence to its matched
destination if any of its outgoing rows is selected. Select one
such row from the padded array and recover the destination from
the thick mate. The row contraction leaves all occurrences in place.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match

open Coloring Packing

variable {d h e k ℓ : ℕ} (x : (Input d h e k ℓ).obj)

def motion (b : B h) : Bool × B (Labels h ℓ d).width :=
  let y := rows x
  let i := sampleRow y.control.1 b
  (y.control.1 i, y.dest (y.control.2 i))

theorem cheap_motion (F : Type) [Field F] (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ)
      (.vec h (.pair .bit (.addr (Labels h ℓ d).width))) motion 160 := by
  have hi := ht
  unfold Rows.overhead at hi
  let A := Format.addr (Labels h ℓ d).width
  have ha : (Format.pair .bit A).width ≤ t := by
    unfold A; rw [Format.width_pair, Format.width_bit, Format.width_addr]; omega
  have ctl := cheap_match F d h e k ℓ t ht hw hd
  have remote := (cheap_rows F d h e k ℓ t ht hw hd).snd.snd.snd.snd
  have get := Cheap.lookup F (h + e) t A (by omega) (by rw [Format.width_pair] at ha; omega)
  have addr := (remote.pair ctl.snd).comp get
  have sample := cheap_sample (h := h) (e := e) F (by omega) (.pair .bit A) ha
  exact ((ctl.fst.pair (ctl.fst.pair addr).zip).comp sample).mono (by decide)

private theorem mask_active {h k : ℕ} (x : Rows h k) {i : B h} (hi : x.control.1 i = true) :
    x.active i = true := by
  have := ((x.gather x.perm).mask_iff (x.perm.symm i)).mp hi
  simpa only [Rows.gather, Rows.active, Function.comp_apply, Equiv.apply_symm_apply] using this.1.1

namespace Stubs
variable {P V E : Type} {r : ℕ} {src dst : E → P} {ix : E → Cell r} {owner : P → V}
  (f : Stubs src dst ix owner d h e ℓ)
  (data : V → (Input d h e k ℓ).obj) (m : Matching src dst ix)
  (enc : f.Records data m.color)
  (ctl : Rows.Controls (fun p => rows (data (owner p))) f.pos m)

include enc ctl

/-- The read address is the neighbor slot and colony key of the
specific thick mate. Inactive rows need no dummy destination. -/
theorem motion_spec (p : P) (b : Cell r) (key : ((data (owner p)).2.1 (f.block b)).1 = f.tag p) :
    let y := motion (data (owner p)) (f.block b)
    y.1 = (m.plan p b).isSome ∧
      (y.1 = true → ∃ i, src i = p ∧ m.plan p b = some (dst i) ∧
        y.2 = (Labels h ℓ d).serial (0, f.tag (dst i), f.near i)) := by
  let X := rows (data (owner p))
  let i := sampleRow X.control.1 (f.block b)
  let y := motion (data (owner p)) (f.block b)
  have hr : (rowIndex h e i).1 = f.block b := sampleRow_block _ _
  have hc : X.src i = f.key p := by simp only [X, Rows.src, rows, hr, key, Stubs.key]
  have ok := f.represents data m.color enc p
  have spec (hi : y.1 = true) :
      ∃ j, src j = p ∧ m.plan p b = some (dst j) ∧
        y.2 = (Labels h ℓ d).serial (0, f.tag (dst j), f.near j) := by
    change X.control.1 i = true at hi
    obtain ⟨j, hj, hp⟩ := ok.onto i (mask_active X hi) hc
    have hb : ix j = b := by
      apply f.block.injective
      simpa [← hp, pos] using hr
    have hh : (m.plan (src j) (ix j)).isSome := by rw [ctl.mask, hj, hp]; exact hi
    let t := m.mate ⟨j, hh⟩
    obtain ⟨_, ht, hd⟩ := m.spec ⟨j, hh⟩
    have hs : src t = p := ht.trans hj
    have ha : f.pos t = X.control.2 i := by simpa only [hj, hp] using ctl.mate ⟨j, hh⟩
    refine ⟨t, hs, by simpa only [hj, hb] using hd, ?_⟩
    change X.dest (X.control.2 i) = _
    rw [← ha]
    simp only [X, Rows.dest, rows, pos, Equiv.apply_symm_apply, ← hs, enc.slot, enc.remote]
  refine ⟨Bool.eq_iff_iff.mpr ⟨?_, ?_⟩, spec⟩
  · intro hi
    obtain ⟨_, _, ht, _⟩ := spec hi
    simp [ht]
  · intro hp
    obtain ⟨j, hj, hb⟩ := m.used p b hp
    have hh : X.control.1 (f.pos j) = true := by
      have := ctl.mask j
      rw [hj, hb] at this
      exact this.symm.trans hp
    change X.control.1 i = true
    simpa [i, pos, hb] using sampleRow_marked _ hh

end Stubs
end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-!
# Short addresses for contracted sites

A moved station specifies a neighbor index and a colony label. From the
source of an original edge, both of its new endpoint addresses are at
most two local hops away. All six gadget parties use these same addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring Packing
variable {d h e k ℓ : ℕ}

abbrev Move (d ℓ : ℕ) := Format.pair .bit (.pair (.addr ℓ) (.addr d))

/-- After the motion query, only the local label and one decision bit
are needed to determine the destination of the occurrence. -/
def step (col : Bool) (own : B ℓ) (q : Bool × B (Labels h ℓ d).width) : (Move d ℓ).obj :=
  if col && q.1 then (true, ((Labels h ℓ d).serial.symm q.2).2) else (false, own, 0)

def action (col : Bool) (x : (Input d h e k ℓ).obj) (b : B h) :=
  step (h := h) col (x.2.1 b).1 (motion x b)

variable {V : Type} (nav : V → B d → V)

def follow (v : V) (a : (Move d ℓ).obj) : V × B ℓ :=
  (if a.1 then nav v a.2.2 else v, a.2.1)

namespace Stubs
variable {P E : Type} {r : ℕ} {src dst : E → P} {ix : E → Cell r} {owner : P → V}
  (f : Stubs src dst ix owner d h e ℓ)
  (data : V → (Input d h e k ℓ).obj) (m : Matching src dst ix)
  (enc : f.Records data m.color)
  (ctl : Rows.Controls (fun p => rows (data (owner p))) f.pos m)
  (contacts : ∀ i, nav (owner (src i)) (f.near i) = owner (dst i))

include enc ctl contacts

theorem action_spec (p : P) (b : Cell r) (col : Bool)
    (own : ((data (owner p)).2.1 (f.block b)).1 = f.tag p) :
    let q := if col then (m.plan p b).getD p else p
    follow nav (owner p) (action col (data (owner p)) (f.block b)) = (owner q, f.tag q) := by
  obtain ⟨hm, he⟩ := f.motion_spec data m enc ctl p b own
  cases col
  · simp [action, step, follow, own]
  cases h : m.plan p b with
  | none => simp [action, step, follow, own, hm, h]
  | some q =>
    have ha : (motion (data (owner p)) (f.block b)).1 = true := by rw [hm, h]; rfl
    obtain ⟨i, hs, ht, hp⟩ := he ha
    have eq : dst i = q := Option.some.inj (ht.symm.trans h)
    have hv : nav (owner p) (f.near i) = owner q := by rw [← hs, contacts, eq]
    simp [action, step, follow, ha, hp, hv, eq]
end Stubs

/-- The first hop is optional. It precedes the movement of the endpoint. -/
abbrev Path (d ℓ : ℕ) := Format.pair (.pair .bit (.addr d)) (Move d ℓ)

def readPath (v : V) (q : (Path d ℓ).obj) :=
  follow nav (if q.1.1 then nav v q.1.2 else v) q.2

def ends (x : (Input d h e k ℓ).obj) (localMove : B h → (Move d ℓ).obj)
    (remote : B d → B h → (Move d ℓ).obj) (i : B (h + e)) : (Path d ℓ).obj × (Path d ℓ).obj :=
  let b := (rowIndex h e i).1
  let j := (rowIndex h e i).2
  let w := ((x.2.1 b).2 j).2.1
  (((false, 0), localMove b), ((true, w), remote w b))

def parties (col : Bool) {A : Type} (a b : A × A) : Fin 6 → A :=
  ![a.1, a.2, b.1, b.2, if col then b.2 else a.1, if col then a.2 else b.2]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Computing the local movement record without long addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring

variable (F : Type) [Field F] {d h e k ℓ t : ℕ}

private theorem unpack (A : Format) (ha : A.width ≤ t) :
    Cheap F 0 t (.addr A.width) A A.serial.symm 2 := by
  have aux (f : slots (word A.width) ≃ A.pins) :
      Cheap F 0 t (.addr A.width) A
        ((A.code.trans (f.symm.arrowCongr (.refl _))).trans (Format.addr _).code.symm).symm 2 := by
    have hw : A.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have hd : (Format.addr A.width).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by rwa [Format.width_addr]
    apply Cheap.project F hd hw f.symm
    intro x i
    rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  exact aux _

private abbrev Step (d h ℓ : ℕ) :=
  Format.pair .bit (.pair (.addr ℓ) (.pair .bit (.addr (Labels h ℓ d).width)))

private theorem cheap_step (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) :
    Cheap F 0 t (Step d h ℓ) (Move d ℓ) (fun x => step x.1 x.2.1 x.2.2) 20 := by
  have hw : (Step d h ℓ).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    simp only [Step, Format.width_pair, Format.width_addr, pow_zero, one_mul, pow_one]
    rw [Format.width_bit]
    rw [Rows.overhead, width_labels] at ht
    omega
  have hi := ht
  rw [Rows.overhead, width_labels] at hi
  have key := unpack F (Labels h ℓ d) (t := t) (by rw [width_labels]; omega)
  have gate : Cheap F 0 t (.pair .bit .bit) .bit (fun x => x.1 && x.2) 2 := by
    refine ⟨_, Coloring.small (A := .pair .bit .bit) (by simp) _, ?_⟩
    change 2 + 1 + 200 ≤ _
    ring_nf; omega
  have x := Cheap.id F hw
  have take := (x.fst.pair x.snd.snd.fst).comp gate
  have data := (x.snd.snd.snd.comp key).snd
  have zero := Cheap.const F hw (D := .addr d) (by simp; omega) (0 : B d)
  have own := ((data.fst.pair x.snd.fst).pair take).comp ((cheap_select F ℓ).widen (l := t) (by omega))
  have idx := ((data.snd.pair zero).pair take).comp ((cheap_select F d).widen (l := t) (by omega))
  convert (take.pair (own.pair idx)).mono (d := 20) (by decide) using 1
  funext x
  simp only [step, Function.comp_apply, id_eq]
  cases x.1 && x.2.2.1 <;> simp

theorem cheap_lift {n p t c : ℕ} {A D : Format} {f : A.obj → D.obj}
    (hf : Cheap F n t A D f c) (hn : n ≤ p) : Cheap F p t A D f c := by
  obtain ⟨m, hf, hb⟩ := hf
  exact ⟨m, hf, hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn))⟩

private theorem zip {n c : ℕ} {A D E : Format}
    {f : A.obj → (B h → D.obj) × (B h → E.obj)}
    (hf : Cheap F n t A (.pair (.vec h D) (.vec h E)) f c) :
    Cheap F n t A (.vec h (.pair D E)) (fun x i => ((f x).1 i, (f x).2 i)) (c + 1) := by
  let x := Format.pair (.vec h D) (.vec h E)
  let y := Format.vec h (.pair D E)
  have hz : Circuit F x y (fun p i => (p.1 i, p.2 i)) (x.width + 2 * y.width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro p ⟨i, j | j⟩ <;> rfl)
  obtain ⟨m, hm, hb⟩ := hf
  refine ⟨_, hm.comp hz, ?_⟩
  have he : x.width = y.width := by simp [x, y, mul_add]
  have hg : 5 * (2 ^ n * (100 + t) ^ c) ≤ 2 ^ n * (100 + t) ^ (c + 1) := by
    rw [mul_comm 5, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  change A.width + x.width + m ≤ _ at hb
  change A.width + y.width + (m + (x.width + 2 * y.width)) ≤ _
  omega

abbrev Directed (d h e k ℓ : ℕ) := Format.pair .bit (Input d h e k ℓ)

theorem cheap_action (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Directed d h e k ℓ) (.vec h (Move d ℓ)) (fun x => action x.1 x.2) 180 := by
  have hi := ht
  rw [Rows.overhead, width_labels] at hi
  let A := Directed d h e k ℓ
  have ha : A.width ≤ 2 ^ (h + e) * (100 + t) ^ 31 := by
    obtain ⟨m, _, hm⟩ := cheap_rows F d h e k ℓ t ht hw hd
    rw [Format.width_pair, Format.width_bit, pow_succ (100 + t) 30, ← mul_assoc]
    have := lt_mul_of_one_lt_right (by positivity : 0 < 2 ^ (h + e) * (100 + t) ^ 30)
      (by omega : 1 < 100 + t)
    omega
  have small (U : Format) (hs : U.width ≤ t) :
      (Format.vec h U).width ≤ 2 ^ (h + e) * (100 + t) ^ 31 := by
    rw [Format.width_vec]
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    exact (show U.width ≤ (100 + t) ^ 1 by simp; omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have col : Cheap F (h + e) t A (.vec h .bit) (fun x _ => x.1) 32 :=
    Cheap.project F ha (small .bit (by simp; omega)) (fun i => .inl i.2) (fun _ _ => rfl)
  have label : Cheap F (h + e) t A (.vec h (.addr ℓ)) (fun x i => (x.2.2.1 i).1) 32 :=
    Cheap.project F ha (small (.addr ℓ) (by simp; omega))
      (fun i => .inr (.inr (.inl (i.1, .inl i.2)))) (fun _ _ => rfl)
  have moved := (Cheap.id F ha).snd.comp (cheap_motion F d h e k ℓ t ht hw hd)
  have send := cheap_lift F (Cheap.map (A := Step d h ℓ) (D := Move d ℓ) (fun _ => _) (fun _ : B h => cheap_step F ht)) (Nat.le_add_right h e)
  have inp := zip F (col.pair (zip F (label.pair moved)))
  exact (inp.comp send).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Recovering the physical replacement endpoints from local records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring Packing
variable {d h e k ℓ : ℕ} {V : Type}
  (nav : V → B d → V) (data : V → (Input d h e k ℓ).obj)

def localEnds (col : Bool) (v : V) :=
  ends (data v) (action col (data v)) (fun j => action col (data (nav v j)))

def localParties (col : Bool) (v : V) (i : B (h + e)) :=
  let f := localEnds nav data col v
  parties col (f ((rows (data v)).control.2 i)) (f i)

variable [Fintype V] {E : Type} {N C : V → Finset V} {Δ D u r : ℕ}
  {L : ℝ} {l : V → Cell r → ℝ} (g : Grouping N C Δ D u L l)
  {src dst : E → V} {ix : E → Cell r}

/-- The encoded site name stores a host position and a local interval key. -/
structure Chart (m : Matching (g.ends src ix) (g.ends dst ix) ix) where
  stubs : Stubs (g.ends src ix) (g.ends dst ix) ix (fun p => p.1) d h e ℓ
  records : stubs.Records data m.color
  controls : Rows.Controls (fun p => rows (data p.1)) stubs.pos m
  contacts : ∀ i, nav (src i) (stubs.near i) = dst i
  labels : ∀ v j, ((data v).2.1 (stubs.block j)).1 = stubs.tag (g.loc v j)
  site : Site V r ↪ V × B ℓ
  key : ∀ p, site (g.site p) = (p.1, stubs.tag p)

namespace Chart

variable {g nav data} {m : Matching (g.ends src ix) (g.ends dst ix) ix}
  (p : Chart nav data g m)

theorem moved (col : Bool) (v : V) (j : Cell r) :
    follow nav v (action col (data v) (p.stubs.block j)) = p.site (g.route m col v j) := by
  have h := p.stubs.action_spec nav data m p.records p.controls p.contacts (g.loc v j) j col
    (p.labels v j)
  cases col <;> exact h.trans (p.key _).symm

theorem endpoints (col : Bool) (i : E) :
    let f := readPath nav (src i)
    Prod.map f f (localEnds nav data col (src i) (p.stubs.pos i)) =
      (p.site (g.route m col (src i) (ix i)), p.site (g.route m col (dst i) (ix i))) := by
  have hs : (((data (src i)).2.1 (p.stubs.block (ix i))).2 (p.stubs.stub i)).2.1 =
      p.stubs.near i := p.records.slot i
  simp only [localEnds, ends, Stubs.pos, Equiv.apply_symm_apply, Prod.map, readPath,
    Bool.false_eq_true, ite_false, ite_true, hs, p.contacts]
  exact Prod.ext (p.moved col _ _) (p.moved col _ _)

theorem gadget (col : Bool) (i : m.items) (j : Fin 6) :
    readPath nav (src i.val) (localParties nav data col (src i.val) (p.stubs.pos i.val) j) =
      p.site (g.party m col i j) := by
  have ptr : (rows (data (src i.val))).control.2 (p.stubs.pos i.val) = p.stubs.pos (m.mate i) :=
    (p.controls.mate i).symm
  have origin : src (m.mate i) = src i.val := congrArg Sigma.fst (m.spec i).2.1
  let a := localEnds nav data col (src i.val) (p.stubs.pos (m.mate i))
  let b := localEnds nav data col (src i.val) (p.stubs.pos i.val)
  let f := readPath (ℓ := ℓ) nav (src i.val)
  have ha : Prod.map f f a =
      (p.site (g.party m col i 0), p.site (g.party m col i 1)) := by
    unfold f a
    rw [← origin]
    exact p.endpoints col _
  have hb : Prod.map f f b =
      (p.site (g.party m col i 2), p.site (g.party m col i 3)) := p.endpoints col _
  unfold localParties
  rw [ptr]
  change f (parties col a b j) = _
  have h₀ := congrArg Prod.fst ha
  have h₁ := congrArg Prod.snd ha
  have h₂ := congrArg Prod.fst hb
  have h₃ := congrArg Prod.snd hb
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · cases col
    · exact h₀
    · exact h₃
  · cases col
    · exact h₃
    · exact h₁

end Chart
end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Stub and colony numbering for grouped host positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {V : Type} {h : ℕ}

def cellIndex (h : ℕ) : Cell h ≃ B h := Fintype.equivOfCardEq (by simp [Cell])

def intervalCode (h : ℕ) : (Σ d : Fin (h + 1), Cell d.val) ↪ B (h + 1) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    have ht := Site.card Unit h
    simpa only [Site, Fintype.card_prod, Fintype.card_unit, one_mul, mul_one, B,
      Fintype.card_fin, pow_succ'] using ht))

def siteCode (V : Type) (h : ℕ) : Site V h ↪ V × B (h + 1) :=
  (Function.Embedding.refl V).prodMap (intervalCode h)

namespace Scheme.Posting

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

/-- Follow a short neighbor index, defaulting to home for an empty seat. -/
def nav (v : G.V) (i : B S.d) : G.V :=
  if h : ∃ w, p.host w = (r (p.host v)).1 i then h.choose else v

include hu in
theorem nav_target (i : G.E) : p.nav (G.src i) (p.index (G.src i) (G.dst i)) = G.dst i := by
  have h : ∃ w, p.host w = (r (p.host (G.src i))).1 (p.index (G.src i) (G.dst i)) :=
    ⟨G.dst i, (p.target hu i).symm⟩
  rw [nav, dif_pos h]
  exact p.host.injective (h.choose_spec.trans (p.target hu i))

variable (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  {l : G.V × Cell a → Cell (h - a) → ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' l)

abbrev gSrc := g.ends (G.regroup a ha).src (G.regroup a ha).ix
abbrev gDst := g.ends (G.regroup a ha).dst (G.regroup a ha).ix

def groupNav (v : G.V × Cell a) (i : B S.d) := (p.nav v.1 i, v.2)

def stubs : Match.Stubs (gSrc a ha g) (gDst a ha g) (G.regroup a ha).ix
    (fun v => v.1) S.d (h - a) S.e (h - a + 1) where
  block := (cellIndex _).toEmbedding
  tag q := intervalCode _ (g.site q).2
  separate _ _ hv hi := g.site_injective (Prod.ext hv ((intervalCode _).injective hi))
  stub i := p.stub i false
  unique i j he hb hi := by
    have hs : (G.src i, ancestor ha (G.ix i)) = (G.src j, ancestor ha (G.ix j)) :=
      congrArg Sigma.fst he
    obtain ⟨hv, hx⟩ := Prod.mk.inj hs
    have hl : G.ix i = G.ix j := (splitCell a ha).injective (Prod.ext hx hb)
    apply p.distinct hu
    change ((p.host (G.src i), p.block (G.ix i), 0), p.stub i false) =
      ((p.host (G.src j), p.block (G.ix j), 0), p.stub j false)
    rw [hv, hl, hi]
  near i := p.index (G.src i) (G.dst i)
  neighbor i j he := by
    have hs : (G.src i, ancestor ha (G.ix i)) = (G.src j, ancestor ha (G.ix j)) :=
      congrArg Sigma.fst he
    obtain ⟨hv, hx⟩ := Prod.mk.inj hs
    change _ ↔ (G.dst i, ancestor ha (G.ix i)) = (G.dst j, ancestor ha (G.ix j))
    constructor
    · intro hi
      have ht : G.dst i = G.dst j := by rw [← p.nav_target hu i, hi, hv, p.nav_target hu j]
      exact Prod.ext ht hx
    · intro ht
      rw [hv, (Prod.mk.inj ht).1]

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Extracting the outgoing records from local station patterns -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Packing
open scoped Classical

variable {F : Type} {d k e : ℕ}

def Pattern.outgoing (P : Pattern F d k e) (j : B e) : Bool × B d × B e :=
  let q := P.peer 0 j
  let active := decide (0 < P.width 0 j ∧ P.direction 0 j = false ∧ q.isSome)
  (active, (q.getD (0, 0, 0)).1, (q.getD (0, 0, 0)).2.2)

namespace Scheme.Posting

variable [Field F] {T : Type} {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

def localStub (v : G.V) (t : Cell h) :=
  (S.decode ((r (p.host v)).2 (p.block t))).outgoing

include hu in
theorem active (v : G.V) (t : Cell h) (i : B S.e) :
    (p.localStub v t i).1 = true ↔ ∃ q, G.src q = v ∧ G.ix q = t ∧ p.stub q false = i := by
  trans S.outgoing r ((p.host v, p.block t, 0), i)
  · simp [localStub, Pattern.outgoing, outgoing, width, direction, peer, pattern]
  rw [p.enumerates hu]
  simp [span, spanAt, side, p.host.injective.eq_iff, p.block.injective.eq_iff, and_assoc]

theorem local_slot (i : G.E) :
    (p.localStub (G.src i) (G.ix i) (p.stub i false)).2 =
      (p.index (G.src i) (G.dst i), p.stub i true) := by
  have ht := p.link i false
  change (S.decode ((r (p.host (G.src i))).2 (p.block (G.ix i)))).peer 0 (p.stub i false) =
    some (p.index (G.src i) (G.dst i), 0, p.stub i true) at ht
  simp [localStub, Pattern.outgoing, ht]

variable (a : ℕ) (ha : a ≤ h) {Δ D j : ℕ} {B' : ℝ}
  {l : G.V × Cell a → Cell (h - a) → ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D j B' l)

def label (v : G.V × Cell a) (i : Cell (h - a)) := intervalCode _ (g.here v i).2

def records (c : Color (h - a)) (v : G.V × Cell a) :
    (Match.Input S.d (h - a) S.e S.e (h - a + 1)).obj :=
  let old i := (cellIndex (h - a)).symm i
  (fun i => decide (thick c (old i)),
   fun i => (label a g v (old i), p.localStub v.1 ((splitCell a ha).symm (v.2, old i))),
   fun i t => label a g (p.groupNav a v t) (old i))

theorem record_label (c : Color (h - a)) (v : G.V × Cell a) (i : Cell (h - a)) :
    ((p.records a ha g c v).2.1 ((p.stubs hu a ha g).block i)).1 =
      (p.stubs hu a ha g).tag (g.loc v i) := by
  change label a g v ((cellIndex _).symm (cellIndex _ i)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem records_correct (c : Color (h - a)) :
    (p.stubs hu a ha g).Records (p.records a ha g c) c := by
  constructor
  · intro v i j
    change (p.localStub v.1 ((splitCell a ha).symm (v.2, (cellIndex _).symm i)) j).1 = true ↔
      ∃ q : G.E, (G.src q, ancestor ha (G.ix q)) = v ∧ cellIndex _ (suffix a (G.ix q)) = i ∧
        p.stub q false = j
    rw [p.active hu]
    apply exists_congr
    intro q
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
    change (G.src q = v.1 ∧ (ancestor ha (G.ix q) = v.2 ∧
      suffix a (G.ix q) = (cellIndex _).symm i) ∧ _) ↔ _
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
    tauto
  · intro i
    change G.E at i
    change decide (thick c ((cellIndex _).symm (cellIndex _ (suffix a (G.ix i))))) = true ↔ _
    rw [decide_eq_true_eq, Equiv.symm_apply_apply]
    rfl
  · intro i
    change G.E at i
    exact p.record_label hu a ha g c _ _
  · intro i
    change G.E at i
    let q := G.ix i
    change (p.localStub (G.src i) ((splitCell a ha).symm
      (ancestor ha q, (cellIndex _).symm (cellIndex _ (suffix a q)))) (p.stub i false)).2.1 = _
    rw [Equiv.symm_apply_apply, show (ancestor ha q, suffix a q) = splitCell a ha q from rfl,
      Equiv.symm_apply_apply]
    exact congrArg Prod.fst (p.local_slot i)
  · intro i
    change G.E at i
    change label a g (p.nav (G.src i) (p.index (G.src i) (G.dst i)), ancestor ha (G.ix i))
      ((cellIndex _).symm (cellIndex _ (suffix a (G.ix i)))) = _
    rw [Equiv.symm_apply_apply, p.nav_target hu]
    rfl

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Counting selector seats by the local mask bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match.Chart
open Coloring Packing
open scoped Classical

variable {d h e k ℓ : ℕ} {V E : Type} [Fintype V]
  {nav : V → B d → V} {data : V → (Input d h e k ℓ).obj}
  {N C : V → Finset V} {Δ D u r : ℕ}
  {L : ℝ} {l : V → Cell r → ℝ} {g : Grouping N C Δ D u L l}
  {src dst : E → V} {ix : E → Cell r}
  {m : Matching (g.ends src ix) (g.ends dst ix) ix}
  (p : Chart nav data g m)

def row : E ↪ V × B (h + e) where
  toFun i := (src i, p.stubs.pos i)
  inj' := by
    intro i j he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    have he := (rowIndex h e).symm.injective hb
    have hi := p.stubs.block.injective (Prod.mk.inj he).1
    exact p.stubs.unique i j (by unfold Grouping.ends; rw [ha, hi]) hi (Prod.mk.inj he).2

def marked : m.items ↪ V × B (h + e) :=
  (Function.Embedding.subtype _).trans p.row

theorem active (j : V × B (h + e)) :
    (rows (data j.1)).active j.2 = true ↔ j ∈ Set.range p.row := by
  constructor
  · intro hj
    obtain ⟨i, hs, hb, he⟩ := (p.records.active _ _ _).mp hj
    exact ⟨i, Prod.ext hs ((rowIndex h e).symm_apply_eq.mpr (Prod.ext hb he))⟩
  · rintro ⟨i, rfl⟩
    exact (p.stubs.represents data _ p.records _).active i rfl

theorem marks (j : V × B (h + e)) :
    (rows (data j.1)).control.1 j.2 = true ↔ j ∈ Set.range p.marked := by
  constructor
  · intro hj
    let x := rows (data j.1)
    have hh := ((x.gather x.perm).mask_iff (x.perm.symm j.2)).mp hj
    have he : x.active j.2 = true := by
      simpa only [Rows.gather, Rows.active, Function.comp_apply, Equiv.apply_symm_apply] using hh.1.1
    obtain ⟨i, rfl⟩ := (p.active j).mp he
    exact ⟨⟨i, (p.controls.mask i).trans hj⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (p.controls.mask i.val).symm.trans i.property

include p in
theorem mark_count [Fintype E] :
    (∑ v, (Finset.univ.filter fun i => (rows (data v)).control.1 i).card) = m.count := by
  let s := Finset.univ.filter fun j : V × B (h + e) => (rows (data j.1)).control.1 j.2
  have hs : s = Finset.univ.map p.marked := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, p.marks, Finset.mem_map, Set.mem_range]
  have he : s.card = m.count := by rw [hs, Finset.card_map, Finset.card_univ, m.card_items]
  rw [← he]
  simp only [s, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match.Chart
end

/-!
# Candidate wires for an entire subround

A fixed bank of slots accompanies each possible old row. The forward
and reciprocal mask bits distinguish the two members of a matched
pair from an untouched unit. Test for loops after reading the addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring Packing Spectral.Tensor
open scoped Classical

abbrev Kind (b : ℕ) := (Fin 8 × Fin (4 * b)) ⊕ Fin b
abbrev Candidate (V : Type) (n b : ℕ) := (V × B n) × Kind b

variable {V : Type} {d h e k ℓ b : ℕ}
  (nav : V → B d → V) (data : V → (Input d h e k ℓ).obj)

def untouched (j : V × B (h + e)) :=
  let x := rows (data j.1)
  x.active j.2 && !(x.control.1 j.2) && !(x.control.1 (x.control.2 j.2))

def enabled (shape : V × B (h + e) → Fin 8 → ℕ) (q : Candidate V (h + e) b) : Bool :=
  match q.2 with
  | .inl (j, t) => (rows (data q.1.1)).control.1 q.1.2 && decide (t.val < shape q.1 j)
  | .inr _ => untouched data q.1

def paths (col : Bool) (q : Candidate V (h + e) b) : (Path d ℓ).obj × (Path d ℓ).obj :=
  let (v, i) := q.1
  match q.2 with
  | .inl (j, _) => Prod.map (localParties nav data col v i) (localParties nav data col v i) (sixPair j)
  | .inr _ => localEnds nav data col v i

namespace Chart
variable {nav data} {E F : Type} [Field F] [Fintype V] {N C : V → Finset V} {Δ D u r : ℕ}
  {L : ℝ} {l : V → Cell r → ℝ} {g : Grouping N C Δ D u L l}
  {src dst : E → V} {ix : E → Cell r}
  {m : Matching (g.ends src ix) (g.ends dst ix) ix}
  (p : Chart nav data g m)

private theorem paired (i : E) : i ∈ Set.range m.pairEdge ↔
    (m.plan (g.ends src ix i) (ix i)).isSome ∨ ∃ t, m.mate t = i := by
  constructor
  · rintro ⟨⟨t, j⟩, rfl⟩
    fin_cases j
    · exact .inr ⟨t, rfl⟩
    · exact .inl t.property
  · rintro (hi | ⟨t, rfl⟩)
    · exact ⟨(⟨i, hi⟩, 1), rfl⟩
    · exact ⟨(t, 0), rfl⟩

theorem untouched_iff (j : V × B (h + e)) :
    untouched data j = true ↔ ∃ i : m.unpaired, p.row i.val = j := by
  have onRow (i : E) : untouched data (p.row i) = true ↔ i ∉ Set.range m.pairEdge := by
    have ha := (p.active (p.row i)).mpr ⟨i, rfl⟩
    have hm := p.controls.mask i
    have ht := p.controls.used_iff (p.stubs.represents data _ p.records) i
    change (m.plan _ _).isSome = (rows (data (p.row i).1)).control.1 (p.row i).2 at hm
    change (rows (data (p.row i).1)).control.1
      ((rows (data (p.row i).1)).control.2 (p.row i).2) = true ↔ _ at ht
    simp only [untouched, Bool.and_eq_true, Bool.not_eq_true', ha, true_and, ← hm,
      paired, not_or, ← ht, Bool.not_eq_true]
  constructor
  · intro hj
    have ha := hj
    simp only [untouched, Bool.and_eq_true] at ha
    obtain ⟨i, rfl⟩ := (p.active j).mp ha.1.1
    exact ⟨⟨i, (onRow i).mp hj⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (onRow _).mpr i.property

variable (P : Gadget F) (i : g.Choice m P)

private theorem profile_le (t : m.items) (j : Fin 8) : g.profile m i t j ≤ 4 * P.b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (P.cost _ (i t).2.property).le

def event : g.Supply m P i ↪ Candidate V (h + e) P.b where
  toFun
    | .inl ⟨t, j, k⟩ => (p.marked t, .inl (j, Fin.castLE (profile_le P i t j) k))
    | .inr (t, k) => (p.row t.val, .inr k)
  inj' := by
    rintro (⟨t, j, k⟩ | ⟨t, k⟩) (⟨a, z, w⟩ | ⟨a, w⟩) he
    · obtain ⟨hr, hj⟩ := Prod.mk.inj he
      cases p.marked.injective hr
      obtain ⟨rfl, hk⟩ := Prod.mk.inj (Sum.inl.inj hj)
      have hk' : k = w := Fin.castLE_injective _ hk
      rw [hk']
    · cases (Prod.mk.inj he).2
    · cases (Prod.mk.inj he).2
    · obtain ⟨hr, hw⟩ := Prod.mk.inj he
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (p.row.injective hr)) (Sum.inr.inj hw))

variable (shape : V × B (h + e) → Fin 8 → ℕ)
  (code : ∀ t, shape (p.marked t) = g.profile m i t)

include code in
theorem enabled_iff (q : Candidate V (h + e) P.b) :
    enabled data shape q = true ↔ q ∈ Set.range (p.event P i) := by
  constructor
  · rcases q with ⟨x, ⟨j, k⟩ | k⟩
    · simp only [enabled, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨hx, hk⟩
      obtain ⟨t, rfl⟩ := (p.marks x).mp hx
      rw [code] at hk
      exact ⟨.inl ⟨t, j, ⟨k.val, hk⟩⟩, rfl⟩
    · intro h
      obtain ⟨t, rfl⟩ := (p.untouched_iff x).mp h
      exact ⟨.inr (t, k), rfl⟩
  · rintro ⟨⟨t, j, k⟩ | ⟨t, k⟩, rfl⟩
    · change ((rows (data (p.marked t).1)).control.1 (p.marked t).2 &&
        decide (k.val < shape (p.marked t) j)) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq, code]
      exact ⟨(p.marks _).mpr ⟨t, rfl⟩, k.isLt⟩
    · exact (p.untouched_iff _).mpr ⟨t, rfl⟩

theorem read_event (col : Bool) (s : g.Supply m P i) :
    let q := p.event P i s
    let f := readPath nav q.1.1
    Prod.map f f (paths nav data col q) = Prod.map p.site p.site (g.contact m col s) := by
  rcases s with ⟨t, j, k⟩ | ⟨t, k⟩
  · exact Prod.ext (p.gadget col t (sixPair j).1) (p.gadget col t (sixPair j).2)
  · exact p.endpoints col t.val

variable [Fintype E]

def survivor : g.Survivors m P i ↪ Candidate V (h + e) P.b :=
  (Function.Embedding.subtype _).trans (p.event P i)

include code in
theorem survives_iff (collision : V → (Path d ℓ).obj → (Path d ℓ).obj → Bool)
    (test : ∀ v a b, collision v a b = true ↔ readPath nav v a = readPath nav v b)
    (q : Candidate V (h + e) P.b) :
    let z := paths nav data (g.layout m P i) q
    (enabled data shape q && !(collision q.1.1 z.1 z.2)) = true ↔
      q ∈ Set.range (p.survivor P i) := by
  have cross (s : g.Supply m P i) :
      let q := p.event P i s
      let z := paths nav data (g.layout m P i) q
      collision q.1.1 z.1 z.2 = false ↔
        (g.contact m (g.layout m P i) s).1 ≠ (g.contact m (g.layout m P i) s).2 := by
    have he := p.read_event P i (g.layout m P i) s
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [Prod.map_fst, Prod.map_snd] at h₁ h₂
    simp only [← Bool.not_eq_true, test, h₁, h₂, p.site.injective.eq_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', p.enabled_iff P i shape code]
  constructor
  · rintro ⟨⟨s, rfl⟩, hs⟩
    exact ⟨⟨s, (cross s).mp hs⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨⟨s.val, rfl⟩, (cross s.val).mpr s.property⟩

theorem pick_layout {n a : ℕ} (index : B n ≃ V × B (h + e))
    (profile : B a → Fin 8 → ℕ) (x : (Side.Input n a).obj)
    (active : ∀ j, (x j).1 = (rows (data (index j).1)).control.1 (index j).2)
    (value : ∀ t, profile (x (index.symm (p.marked t))).2 = g.profile m i t) :
    Side.pick profile x = g.layout m P i := by
  apply Side.pick_eq_side profile (g.profile m i) x (p.marked.trans index.symm.toEmbedding) _ value
  intro j
  rw [active, p.marks]
  exact exists_congr fun t => index.symm_apply_eq.symm

/-- This version allows the host index set itself to be padded. -/
theorem extract_layout {n a : ℕ} (host : V ↪ B n) (profile : B a → Fin 8 → ℕ)
    (x : B n → (Side.Tagged d h e k ℓ a).obj)
    (read : ∀ v, (x (host v)).1 = data v)
    (pad : ∀ v, v ∉ Set.range host → ∀ j, (rows (x v).1).control.1 j = false)
    (value : ∀ t, profile ((x (host (p.marked t).1)).2 (p.marked t).2) = g.profile m i t) :
    Side.pick profile (Side.extract x) = g.layout m P i := by
  let places := rowIndex n (h + e)
  let addr := (host.prodMap (.refl (B (h + e)))).trans places.symm.toEmbedding
  have hread (j : V × B (h + e)) : Side.extract x (addr j) =
      Side.clean ((rows (data j.1)).control.1 j.2, (x (host j.1)).2 j.2) := by
    change Side.collect (x (places (places.symm (host j.1, j.2))).1)
      (places (places.symm (host j.1, j.2))).2 = _
    simp only [Equiv.apply_symm_apply, Side.collect, read]
  apply Side.pick_eq_side profile (g.profile m i) _ (p.marked.trans addr)
  · intro j
    constructor
    · intro hj
      have hv : (places j).1 ∈ Set.range host := by
        by_contra hn
        exact Bool.noConfusion ((pad _ hn (places j).2).symm.trans hj)
      obtain ⟨v, hv⟩ := hv
      have he : addr (v, (places j).2) = j := places.symm_apply_eq.mpr (Prod.ext hv rfl)
      rw [← he, hread] at hj
      obtain ⟨t, ht⟩ := (p.marks _).mp hj
      exact ⟨t, (congrArg addr ht).trans he⟩
    · rintro ⟨t, rfl⟩
      rw [Function.Embedding.trans_apply, hread]
      exact (p.marks _).mpr ⟨t, rfl⟩
  · intro t
    rw [Function.Embedding.trans_apply, hread]
    simp only [Side.clean, (p.marks _).mpr ⟨t, rfl⟩, ite_true, value]

end Chart
end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # A subround matching determined by fixed-width arrays -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Finset Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

abbrev rowData (c : Color (h - a)) (q : g.Colony) := Match.rows (p.records a ha g c q.1)

abbrev Matchings := Matching (gSrc a ha g) (gDst a ha g) (G.regroup a ha).ix

def Controls (m : Matchings a ha g) :=
  Rows.Controls (p.rowData a ha g m.color) (p.stubs hu a ha g).pos m

def chart (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) :
    Match.Chart (p.groupNav a) (p.records a ha g m.color) g m where
  stubs := p.stubs hu a ha g
  records := p.records_correct hu a ha g m.color
  controls := ctl
  contacts e := Prod.ext (p.nav_target hu e) rfl
  labels := p.record_label hu a ha g m.color
  site := siteCode _ _
  key _ := rfl

theorem all_colors (c : Color (h - a)) :
    ∃ m : Matchings a ha g, m.color = c ∧ p.Controls hu a ha g m := by
  let r := p.rowData a ha g c
  let b := p.stubs hu a ha g
  obtain ⟨m, hc, hh, _⟩ := Rows.controlled_matching r b.pos
    (b.represents _ _ (p.records_correct hu a ha g c)) (Fintype.card G.E) (coreBins Δ)
    (fun _ _ => card_le_univ _) (g.destinations _ _ _ (G.regroup a ha).edge)
  exact ⟨m, hc, by unfold Controls; rw [hc]; exact hh⟩

theorem matching (σ : ℝ) (hB : 0 < B') (bounds : G.Bounded Δ D B')
    (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B' * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ m : Matchings a ha g, p.Controls hu a ha g m ∧
      (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (m.count : ℝ) := by
  let H := G.regroup a ha
  let b := p.stubs hu a ha g
  have hb := G.regroup_bounded a ha bounds
  obtain ⟨m, hc, hm⟩ := Rows.controlled_subround (gSrc a ha g) (gDst a ha g) H.ix
    (p.rowData a ha g) (fun _ => b.pos) (fun _ => b.key)
    (fun c => b.represents _ _ (p.records_correct hu a ha g c)) u B' (coreBins Δ)
    (Nat.cast_pos.mpr hu) hB.le
    (fun q t => (g.outgoing H.src H.ix u (Nat.cast_nonneg _) H.outgoing q t).trans (hb.2.2 _ _))
    (g.destinations _ _ _ H.edge)
  have hs : (2 : ℝ) ^ k * B' * Fintype.card (G.V × Cell a) ≤ σ := by
    rwa [Fintype.card_prod, card_cell]
  have hl : (∑ v, ∑ i, H.load v i) ≤ 2 * ((G.X : ℝ) + L.Z) := by
    rw [mul_add]; exact H.sum_load
  have hk : (256 : ℝ) * (coreBins Δ + 1) ≤ 2 ^ k := by exact_mod_cast hbins
  have hσ : 0 ≤ σ := (show 0 ≤ (2 : ℝ) ^ k * B' * Fintype.card (G.V × Cell a) by positivity).trans hs
  have h := bin_charge hB (by positivity) (Nat.cast_nonneg _) L.total_nonneg hσ hk hs hl g.card_bound
  have he : (u : ℝ) * Fintype.card H.E = G.X := by
    change (u : ℝ) * Fintype.card G.E = ↑(Fintype.card G.E * u)
    rw [Nat.cast_mul, mul_comm]
  refine ⟨m, hc, ?_⟩
  rw [he] at hm
  linarith only [h, hm]

def score (c : Color (h - a)) :=
  ∑ v : G.V × Cell a, (univ.filter fun i => (Match.rows (p.records a ha g c v)).control.1 i).card

theorem match_score (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) :
    p.score a ha g m.color = m.count :=
  (p.chart hu a ha g m ctl).mark_count

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Group.Model -/

section
/-! # Locality of dyadic marks -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Packing

variable {V U : Type} (E : V → Finset V) (d : V → V → ℕ)

/-- The index records the accumulated change of depth. -/
inductive Walk (v : V) : ℕ → V → Prop
  | root : Walk v 0 v
  | edge {i a b} : Walk v i a → b ∈ E a → Walk v (i + 2 * d a b) b

variable (A : U → Finset U) (c : U → U → ℕ) (p : U → V) (v : U) (h : ℕ)

/-- Slots may repeat a host. Edges that can only act above the height
budget need not be stored. -/
structure Window : Prop where
  edge : ∀ i j, j ∈ A i → p j ∈ E (p i) ∧ c i j = d (p i) (p j)
  full : ∀ i j k, Walk E d (p v) k (p i) → j ∈ E (p i) → k + 2 * d (p i) j < h →
    ∃ t ∈ A i, p t = j

variable {E d A c p v h} {M : V → (i : ℕ) → Cell i → Prop}

private theorem shift {x y : V} {i k : ℕ} (he : y ∈ E x) (hk : k = d x y)
    (j : Cell (i + 2 * k)) (hj : Spread E d M y _ j) :
    Spread E d M x i (ancestor (by omega) j) := by
  subst k
  exact .move he j hj

variable (w : Window E d A c p v h)
include w

private theorem push {u i z} (m : Spread A c (fun a => M (p a)) u i z) :
    Spread E d M (p u) i z := by
  induction m with
  | start m => exact .start m
  | @move x y i e z _ ih =>
    obtain ⟨he, hd⟩ := w.edge _ _ e
    exact shift he hd z ih

private theorem pull (hb : ∀ t i z, M t i z → i < h) {x i z} (m : Spread E d M x i z) :
    ∀ {a k}, p a = x → Walk E d (p v) k x → k ≤ i → Spread A c (fun a => M (p a)) a i z := by
  induction m with
  | start m => rintro a k rfl _ _; exact .start m
  | @move x y i e z hm ih =>
    rintro a k rfl hpath hk
    obtain ⟨b, he, hy⟩ := w.full a y k hpath e (lt_of_le_of_lt (Nat.add_le_add_right hk _) (hm.depth hb))
    have hs := ih hy (hpath.edge e) (Nat.add_le_add_right hk _)
    have hd : d (p a) y = c a b := by rw [← hy, (w.edge a b he).2]
    exact shift he hd z hs

theorem Window.spread (hb : ∀ t i z, M t i z → i < h) :
    Spread A c (fun a => M (p a)) v = Spread E d M (p v) := by
  funext i z
  exact propext ⟨push w, fun m => pull w hb m rfl .root (Nat.zero_le _)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

section
/-! # Bounded records for local grouping decisions -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

/-- Live bit, the two neighbor masks, then loads of all group members
at the visible hosts. Position zero is the center. -/
abbrev Patch (q h b : ℕ) := Format.pair .bit (.pair
  (.vec q (.vec q (.pair .bit .bit))) (.vec q (.vec h (.addr b))))

abbrev Labels (h : ℕ) := Format.vec h (.addr (h + 1))

/-- Split counts and all candidate labelings. -/
abbrev Summary (h : ℕ) := Format.pair (.vec h (.addr h)) (.vec h (Labels h))

theorem width_patch (q h b : ℕ) : (Patch q h b).width = 1 + 2 ^ q * (2 ^ q * 2 + 2 ^ h * b) := by
  simp [Patch, mul_add]

theorem width_summary (h : ℕ) : (Summary h).width = 2 ^ h * (h + 2 ^ h * (h + 1)) := by
  simp only [Summary, Labels, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
  rw [Format.width_addr (h + 1), mul_add, mul_add]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-!
# Electing the common mixer and recovering dyadic leaf labels

Only local load and incidence records index the table of candidates.
The common mixer is elected by summing the split counts over live hosts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring Finset Packing
open scoped Classical

variable {V : Type} {q h b m : ℕ}

def graph (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).1

def core (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).2

def load (f : B b → ℝ) (x : (Patch q h b).obj) (i : B q) (u : Cell h) :=
  f (x.2.2 i (cellIndex h u))

def atLeaf (M : (i : ℕ) → Cell i → Prop) (x : Cell h) : B (h + 1) :=
  intervalCode h ⟨⟨leafDepth M x, Nat.lt_succ_of_le (leafDepth_le M x)⟩,
    ancestor (leafDepth_le M x) x⟩

def summarize (Δ D : ℕ) (f : B b → ℝ) (x : (Patch q h b).obj) : (Summary h).obj :=
  let E := graph x
  let d := delay (core x) Δ D
  let l := load f x
  (fun t => if x.1 then ⟨splits E d l t 0, splits_le E d l t 0⟩ else 0,
   fun t i => atLeaf (marks E d l t 0) (menu h t ((cellIndex h).symm i)))

def winner (x : B m → (Summary h).obj) : B h :=
  elect ⊥ (fun t i => (x i).1 t)

def decideAll (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) :
    B m → (Labels h).obj :=
  let y := summarize Δ D f ∘ x
  fun i => (y i).2 (winner y)

variable (E : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
  (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) (host : V ↪ B m)

structure Represents : Prop where
  live : ∀ i, (x i).1 = true ↔ i ∈ Set.range host
  patch : ∀ v, ∃ p : B q → V, p 0 = v ∧
    Window E d (graph (x (host v))) (delay (core (x (host v))) Δ D) p 0 h ∧
    load f (x (host v)) = l ∘ p

variable {E d l Δ D f x host}
  (H : Represents E d l Δ D f x host) (hb : ∀ v u, l v u ≤ 1)
include H hb

theorem Represents.marks (v : V) (t : B h) :
    Packing.marks (graph (x (host v))) (delay (core (x (host v))) Δ D)
      (load f (x (host v))) t 0 = Packing.marks E d l t v := by
  obtain ⟨p, hp, w, he⟩ := H.patch v
  rw [he]
  let M i := heavy (l i) (menu h t).toEquiv
  have ht := w.spread (M := M) (fun v _ _ z => heavy.lt (hb v) z)
  rw [hp] at ht
  exact ht

theorem Represents.best [Fintype V] : best E d l (winner (summarize Δ D f ∘ x)) := by
  let y := summarize Δ D f ∘ x
  have eq (t : B h) : ∑ i, ((y i).1 t).val = ∑ v, splits E d l t v := by
    rw [← sum_subset (subset_univ (univ.map host))]
    · rw [sum_map]
      apply sum_congr rfl
      intro v _
      have he := (H.live (host v)).mpr ⟨v, rfl⟩
      simp only [y, Function.comp_apply, summarize, he, ↓reduceIte, splits, H.marks hb]
    · intro i _ hi
      have he : (x i).1 ≠ true := fun e => by
        obtain ⟨v, rfl⟩ := (H.live _).mp e
        exact hi (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
      simp [y, summarize, he]
  intro t
  rw [← eq, ← eq]
  exact elect_min (fun t i => (y i).1 t) t

theorem Represents.label (v : V) (u : Cell h) :
    let pick := winner (summarize Δ D f ∘ x)
    decideAll Δ D f x (host v) (cellIndex h u) =
      atLeaf (Packing.marks E d l pick v) (menu h pick u) := by
  simp only [decideAll, Function.comp_apply, summarize, Equiv.symm_apply_apply, H.marks hb]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-!
# Uniform grouping network

There are two table labels. Their arities are independent of the number
of hosts and the number of groups. The only long-range operation is
the election on columns of short split counts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring
open scoped Classical

def electionCost (m h : ℕ) :=
  2 ^ h * (2 ^ m * (100 + h) ^ 5 + (100 + (h + (h + m))) ^ 42)

abbrev Query (h : ℕ) := Format.pair (.addr h) (Summary h)

def result (h : ℕ) (x : (Query h).obj) : (Labels h).obj := x.2.2 x.1

variable (F : Type) [Field F]

private theorem query_net (m h : ℕ) :
    Circuit F (.vec m (Summary h)) (.vec m (Query h)) (fun x i => (winner x, x i))
      (16 * (2 ^ m * (h + (Summary h).width)) + electionCost m h) := by
  let R := Format.vec m (Summary h)
  let D := Format.vec h (.vec m (.addr h))
  have pr : Circuit F R D (fun x t i => (x i).1 t) (R.width + 2 * D.width) := by
    apply Circuit.project (A := R) (D := D) (fun i => (i.2.1, .inl (i.1, i.2.2)))
    exact fun _ _ => rfl
  have hd : D.width ≤ R.width := by
    simp only [R, D, Format.width_vec, Format.width_addr]
    rw [width_summary h, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  let A := Format.pair (.addr h) R
  let B := Format.vec m (Query h)
  have post : Circuit F A B (fun y i => (y.1, y.2 i)) (A.width + 2 * B.width) := by
    apply Circuit.project (A := A) (D := B) (fun i => Sum.elim Sum.inl (fun t => Sum.inr (i.1, t)) i.2)
    rintro x ⟨i, t | t⟩ <;> rfl
  have hn := ((pr.comp (election F m h h ⊥)).pair (Circuit.id F R)).comp post
  refine hn.mono ?_
  change 5 * R.width + (R.width + 2 * D.width + electionCost m h) + R.width +
    (A.width + 2 * B.width) ≤ _
  have hpos : h ≤ 2 ^ m * h := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show A.width = h + R.width by simp [A],
    show B.width = 2 ^ m * (h + (Summary h).width) by simp only [B, Query, Format.width_vec,
      Format.width_pair, Format.width_addr]]
  rw [show R.width = 2 ^ m * (Summary h).width from Format.width_vec _ _] at hd ⊢
  rw [mul_add]
  omega

def keys (q h b Δ D : ℕ) (f : B b → ℝ) : Finset (Table F) :=
  {lookup F (Patch q h b) (Summary h) (fun x y => @ite F (summarize Δ D f x = y) (Classical.propDecidable _) 1 0),
   lookup F (Query h) (Labels h) (fun x y => @ite F (result h x = y) (Classical.propDecidable _) 1 0)}

def arity (q h b : ℕ) := (Patch q h b).width + (Summary h).width + h + (Labels h).width

def cost (m q h b : ℕ) := 100 * (2 ^ m * (1 + arity q h b)) + 4 * electionCost m h

variable {q h b Δ D : ℕ} {f : B b → ℝ}

theorem card_keys : (keys F q h b Δ D f).card ≤ 2 := Finset.card_le_two

theorem arity_keys {T : Table F} (ht : T ∈ keys F q h b Δ D f) :
    Processor.arity T ≤ arity q h b := by
  simp only [keys, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    simp only [Processor.arity, lookup, wd_word, arity, Query, Format.width_pair,
      Format.width_addr] <;> omega

theorem compute {u : ℕ} {L : Set (Table F)} (m : ℕ) (hu : 3 ≤ u)
    (hb : arity q h b ≤ u) (hL : (keys F q h b Δ D f : Set _) ⊆ L) :
    Map F u L (.vec m (Patch q h b)) (.vec m (Labels h)) (decideAll Δ D f) (cost m q h b) := by
  have ht : Map F u L (Patch q h b) (Summary h) (summarize Δ D f) (1 + arity q h b) := by
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have hr : Map F u L (Query h) (Labels h) (result h) (1 + arity q h b) := by
    have he : (Query h).width = h + (Summary h).width := by simp only [Query,
      Format.width_pair, Format.width_addr]
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have first := Map.vec (t := m) _ (fun _ => ht)
  have last := Map.vec (t := m) _ (fun _ => hr)
  refine ((first.comp (Map.circuit hu (query_net F m h))).comp last).mono ?_
  unfold cost
  have ha := Nat.mul_le_mul_left (2 ^ m) (show h + (Summary h).width ≤ 1 + arity q h b by
    unfold arity; omega)
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-! # The computed labels certify a balanced partition -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group

open Coloring Packing

variable {V : Type} [Fintype V] {q h b m k Δ D : ℕ} {E C : V → Finset V}
  {l : V → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ} {x : B m → (Patch q h b).obj} {host : V ↪ B m}

theorem Represents.grouping
    (H : Represents E (delay C Δ D) (relative k B' l) Δ D f x host)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping E C Δ D k B' l, ∀ v i,
      decideAll Δ D f x (host v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have hb (v : V) (i : Cell h) : relative k B' l v i ≤ 1 := by
    apply (div_le_one (mul_pos (by positivity) hB)).mpr
    exact (hl v i).2.trans (le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num)))
  let pick := winner (summarize Δ D f ∘ x)
  let g := groupBy E C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B' hB l hl pick (H.best hb)
  exact ⟨g, fun v i => H.label hb v i⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-!
# Names and neighbors of child hosts

An address consists of a parent host and a dyadic interval. Only
intersecting intervals at nearby depths need neighbor slots. Their
enumeration is fixed by the height and degree, independently of the
parent graph. A third neighborhood gives the post-contraction graph.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child
open Packing Coloring
open scoped Classical
variable {V : Type} {m h D d : ℕ}

abbrev Interval (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def host (p : V ↪ B m) (h : ℕ) : Site V h ↪ B (m + (h + 1)) :=
  (p.prodMap (intervalCode h)).trans (Match.rowIndex m (h + 1)).symm.toEmbedding

@[simp] theorem host_parts (p : V ↪ B m) (v : Site V h) :
    Match.rowIndex m (h + 1) (host p h v) = (p v.1, intervalCode h v.2) :=
  (Match.rowIndex m (h + 1)).apply_symm_apply _

def close (D : ℕ) (x : Interval h) : Finset (Site Unit h) :=
  near (fun _ => {()}) D ((), x)

private theorem interval_contains (x : Interval h) : ∃ i, Site.contains ((), x) i := by
  let f (i : Fin h) := if e : i.val < x.1 then x.2 ⟨i.val, e⟩ else 0
  refine ⟨f, funext fun i => ?_⟩
  simp [ancestor, f, show i.val < x.1.val from i.isLt]
  rfl

theorem near_iff [Fintype V] (N : V → Finset V) (D : ℕ) (x y : Site V h) :
    y ∈ near N D x ↔ y = x ∨ y.1 ∈ N x.1 ∧ ((), y.2) ∈ close D x.2 := by
  rw [mem_near, close, mem_near]
  constructor
  · rintro (rfl | ⟨ha, hb, hc, hd⟩)
    · exact .inl rfl
    · exact .inr ⟨ha, .inr ⟨by simp, hb, hc, hd⟩⟩
  · rintro (rfl | ⟨ha, he | ⟨_, hb, hc, hd⟩⟩)
    · exact .inl rfl
    · have hj : y.2 = x.2 := congrArg (fun p : Site Unit h => p.2) he
      rcases x with ⟨v, j⟩
      rcases y with ⟨w, k⟩
      change k = j at hj
      subst k
      obtain ⟨i, hi⟩ := interval_contains j
      exact .inr ⟨ha, ⟨i, hi, hi⟩, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · exact .inr ⟨ha, hb, hc, hd⟩

def width (h D : ℕ) := min (h + 1) (Nat.clog 2 ((4 * D) ^ 300))

private theorem close_card (hD : 0 < D) (x : Interval h) :
    (close D x).card ≤ 2 ^ width h D := by
  unfold width
  rcases min_choice (h + 1) (Nat.clog 2 ((4 * D) ^ 300)) with e | e <;> rw [e]
  · refine (Finset.card_le_univ _).trans ?_
    simpa [pow_succ'] using Site.card Unit h
  · exact (near_card _ _ hD (by simp; omega) _).trans (Nat.le_pow_clog (by decide) _)

def seat (h D : ℕ) (x : B (h + 1)) (j : B (width h D)) : Option (B (h + 1)) :=
  if hx : x ∈ Set.range (intervalCode h) then
    let S := close D hx.choose
    if hj : j.val < S.card then some (intervalCode h (S.equivFin.symm ⟨j.val, hj⟩).val.2)
    else none
  else none

private theorem seat_at (x : Interval h) (j : B (width h D)) :
    seat h D (intervalCode h x) j =
      if e : j.val < (close D x).card then
        some (intervalCode h ((close D x).equivFin.symm ⟨j.val, e⟩).val.2) else none := by
  have hx : intervalCode h x ∈ Set.range (intervalCode h) := ⟨x, rfl⟩
  have eq := (intervalCode h).injective hx.choose_spec
  rw [seat, dif_pos hx, eq]

theorem hits (hD : 0 < D) (x : Interval h) (y : B (h + 1)) :
    (∃ j, seat h D (intervalCode h x) j = some y) ↔
      ∃ w : Interval h, ((), w) ∈ close D x ∧ intervalCode h w = y := by
  let S := close D x
  constructor
  · rintro ⟨j, hj⟩
    rw [seat_at] at hj
    split at hj
    next h =>
      let p := S.equivFin.symm ⟨j.val, h⟩
      exact ⟨p.val.2, p.property, Option.some.inj hj⟩
    next => contradiction
  · rintro ⟨w, hw, rfl⟩
    let j := S.equivFin ⟨((), w), hw⟩
    refine ⟨Fin.castLE (close_card hD x) j, ?_⟩
    rw [seat_at, dif_pos (show (Fin.castLE (close_card hD x) j).val < (close D x).card from j.isLt)]
    change some (intervalCode h (S.equivFin.symm j).val.2) = _
    rw [show S.equivFin.symm j = _ from S.equivFin.symm_apply_apply _]

abbrev Input (m d : ℕ) := Format.vec m (.vec d (.pair .bit (.addr m)))
abbrev nextWidth (h D d : ℕ) := (d + width h D + 1) * 3

def step (h D : ℕ) (x : (Input m d).obj) (i : B (m + (h + 1))) (j : B (d + width h D)) :=
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let r := x p.1 q.1
  if r.1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm (r.2, z)) else i

def neighbors (h D : ℕ) (x : (Input m d).obj) : (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)).obj :=
  Neighborhood.expand 3 (step h D x)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

/-! # Exact support of the child host dictionary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child
open Packing Coloring Neighborhood
open scoped Classical
variable {V : Type} {m d h D : ℕ} {N : V → Finset V} {p : V ↪ B m} {X : (Input m d).obj}

structure Presents (N : V → Finset V) (p : V ↪ B m) (X : (Input m d).obj) : Prop where
  live : ∀ v u, (∃ i, X (p v) i = (true, u)) ↔ ∃ w ∈ N v, p w = u
  idle : ∀ v ∉ Set.range p, ∀ i, (X v i).1 = false

theorem Presents.step_idle (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (d + width h D)) : step h D X x i = x := by
  let y := Match.rowIndex m (h + 1) x
  by_cases hp : y.1 ∈ Set.range p
  · obtain ⟨v, hv⟩ := hp
    have hi : y.2 ∉ Set.range (intervalCode h) := by
      rintro ⟨k, hk⟩
      refine hx ⟨(v, k), (Match.rowIndex m (h + 1)).injective ?_⟩
      rw [host_parts]
      exact Prod.ext hv hk
    have hs (j) : seat h D y.2 j = none := dif_neg hi
    unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, hs, Option.elim_none, ite_self]
  · unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, H.idle _ hp, Bool.false_eq_true,
      ↓reduceIte]

theorem Presents.idle_neighbors (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (nextWidth h D d)) : neighbors h D X x i = x := by
  have go {k y} (hy : Reach (step h D X) k x y) : y = x := by
    induction k with
    | zero => exact Eq.symm hy
    | succ k ih =>
      obtain ⟨z, hz, he⟩ := hy
      have eq : z = x := hz.elim id (fun ⟨j, hj⟩ => hj.symm.trans (H.step_idle hx j))
      exact ih (eq ▸ he)
  exact go (k := 3) (Neighborhood.mem.mp ⟨i, rfl⟩)

variable [Fintype V] (H : Presents N p X) (hD : 0 < D)
include H hD

theorem Presents.step_mem (v : Site V h) (y : B (m + (h + 1))) :
    (y = host p h v ∨ ∃ i, step h D X (host p h v) i = y) ↔
      ∃ u ∈ near N D v, host p h u = y := by
  have idle : ∃ u ∈ near N D v, host p h u = host p h v := ⟨v, near_self .., rfl⟩
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact idle
    let t := Match.rowIndex d (width h D) i
    simp only [step, host_parts]
    change ∃ u ∈ _, host p h u = if (X (p v.1) t.1).1 then
      (seat h D (intervalCode h v.2) t.2).elim _ _ else _
    cases he : X (p v.1) t.1 with
    | mk b z =>
      cases b
      · exact idle
      cases hz : seat h D (intervalCode h v.2) t.2 with
      | none => exact idle
      | some w =>
        obtain ⟨a, ha, rfl⟩ := (H.live v.1 z).mp ⟨t.1, he⟩
        obtain ⟨b, hb, rfl⟩ := (hits hD v.2 w).mp ⟨t.2, hz⟩
        exact ⟨(a, b), (near_iff _ _ _ _).mpr (.inr ⟨ha, hb⟩), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases (near_iff _ _ _ _).mp hu with rfl | ⟨ha, hb⟩
    · exact .inl rfl
    obtain ⟨i, hi⟩ := (H.live _ _).mpr ⟨_, ha, rfl⟩
    obtain ⟨j, hj⟩ := (hits hD _ _).mpr ⟨_, hb, rfl⟩
    refine .inr ⟨(Match.rowIndex d (width h D)).symm (i, j), ?_⟩
    simp only [step, host_parts, Equiv.apply_symm_apply, hi, hj, ↓reduceIte, Option.elim_some]
    rfl

theorem Presents.mem (v : Site V h) (y : B (m + (h + 1))) :
    (∃ i, neighbors h D X (host p h v) i = y) ↔ ∃ u ∈ cube (near N D) v, host p h u = y := by
  unfold neighbors
  rw [Neighborhood.mem]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    obtain ⟨a, hva, rfl⟩ := (H.step_mem hD _ _).mp ha
    obtain ⟨b, hab, rfl⟩ := (H.step_mem hD _ _).mp hb
    obtain ⟨c, hbc, rfl⟩ := (H.step_mem hD _ _).mp hc
    exact ⟨c, (mem_cube ..).mpr ⟨a, hva, b, hab, hbc⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := (mem_cube ..).mp hu
    exact ⟨_, (H.step_mem hD _ _).mpr ⟨a, ha, rfl⟩, _, (H.step_mem hD _ _).mpr ⟨b, hb, rfl⟩,
      _, (H.step_mem hD _ _).mpr ⟨u, he, rfl⟩, rfl⟩

theorem Presents.reciprocal (hs : ∀ v u, u ∈ N v → v ∈ N u)
    (A : Format) (f : B (m + (h + 1)) → A.obj) :
    Fmt.Reciprocal A (fun i => (neighbors h D X i, f i)) := by
  intro x j hj
  by_cases hx : x ∈ Set.range (host p h)
  · obtain ⟨v, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := (H.mem hD v _).mp ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (H.mem hD u _).mpr ⟨v, cube_symm _ (near_symm hs D) _ _ hu, rfl⟩
    rw [he] at hi
    exact ⟨i, hi, fun _ hk => Neighborhood.unique hk hi hj.symm⟩
  · exact (hj (H.idle_neighbors hx j)).elim

omit H hD

def select (test : B d → Bool) : B d :=
  if test 0 then 0 else if h : ∃ i, test i = true then h.choose else 0

theorem select_spec (test : B d → Bool) (h : ∃ i, test i = true) : test (select test) = true := by
  unfold select
  split
  · assumption
  · exact h.choose_spec

def index (g : B m → B d → B m) (x y : B m) : B d :=
  select (fun i => decide (g x i = y))

include H hD in
theorem Presents.nav (x y : Site V h) (hy : y ∈ cube (near N D) x) :
    let g := neighbors h D X
    g (host p h x) (index g (host p h x) (host p h y)) = host p h y := by
  obtain ⟨i, hi⟩ := (H.mem hD x _).mpr ⟨y, hy, rfl⟩
  exact of_decide_eq_true (select_spec (fun i => decide (neighbors h D X (host p h x) i = host p h y)) ⟨i, decide_eq_true hi⟩)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

/-! # The grouping record at a host and group index -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

abbrev Flags (d : ℕ) := Format.vec d (.pair .bit .bit)
abbrev Parcel (d a h b : ℕ) := Format.pair .bit (.pair (Flags d) (.vec a (.vec h (.addr b))))
abbrev Input (m d a h b : ℕ) := Fmt.bank m d (Parcel d a h b)
abbrev Patches (m d a h b : ℕ) := Format.vec (m + a) (Patch ((d + 1) * h) h b)

variable {m d a h b : ℕ} (X : (Input m d a h b).obj)

def hosts := Neighborhood.expand h (fun j => (X j).1)

def links (y z : B m) : Bool × Bool :=
  (decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).1 = true),
   decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).2 = true))

def patches : (Patches m d a h b).obj := fun t =>
  let i := Match.rowIndex m a t
  let p := hosts X i.1
  ((X i.1).2.1, fun j k => links X (p j) (p k), fun j => (X (p j)).2.2.2 i.2)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-! # Interpreting the live rows of a grouping controller -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group

open Coloring Packing Neighborhood
open scoped Classical

variable {V : Type} {m d a h b Δ D : ℕ}

def embed (g : V ↪ B m) (a : ℕ) : V × Cell a ↪ B (m + a) :=
  (g.prodMap (cellIndex a).toEmbedding).trans (Match.rowIndex m a).symm.toEmbedding

@[simp] theorem row_embed (g : V ↪ B m) (x : V × Cell a) :
    Match.rowIndex m a (embed g a x) = (g x.1, cellIndex a x.2) :=
  (Match.rowIndex m a).apply_symm_apply _

private theorem pad_reach {q : B m → B d → B m} {x y : B m} {r t : ℕ}
    (hp : Reach q r x y) (h : r ≤ t) : Reach q t x y := by
  induction t, h using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ih.tail (.inl rfl)

private theorem delay_pos (C : V → Finset V) (hΔ : 0 < Δ) (hD : 0 < D) (x y : V) :
    0 < delay C Δ D x y := by
  apply Nat.mul_pos (by decide : 0 < 32)
  apply Nat.clog_pos (by decide)
  split_ifs <;> omega

variable (X : (Input m d a h b).obj) (g : V ↪ B m)
  (E C : V → Finset V) (l : V × Cell a → Cell h → ℝ) (f : B b → ℝ)

/-- The two masks distinguish graph edges and core edges from padding.
The address of every neighbor of a live host is itself live. -/
structure Presents : Prop where
  live : ∀ i, (X i).2.1 = true ↔ i ∈ Set.range g
  closed : ∀ v j, (X (g v)).1 j ∈ Set.range g
  edge : ∀ v y, y ∈ E v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).1 = true
  core : ∀ v y, y ∈ C v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).2 = true
  load : ∀ v i j, f ((X (g v)).2.2.2 (cellIndex a i) (cellIndex h j)) = l (v, i) j

variable {X g E C l f} (H : Presents X g E C l f)
include H

private theorem live_reach {k : ℕ} {x y : B m}
    (hw : Reach (fun i => (X i).1) k x y) (hx : x ∈ Set.range g) : y ∈ Set.range g := by
  induction k generalizing x with
  | zero => exact hw ▸ hx
  | succ k ih =>
    obtain ⟨z, hz, hw⟩ := hw
    refine ih hw ?_
    rcases hz with rfl | ⟨i, rfl⟩
    · exact hx
    · obtain ⟨v, rfl⟩ := hx
      exact H.closed v i

private theorem walk_reach (hΔ : 0 < Δ) (hD : 0 < D) {v y : V × Cell a} {k : ℕ}
    (hw : Walk (inGroup a E) (delay (inGroup a C) Δ D) v k y) :
    Reach (fun i => (X i).1) k (g v.1) (g y.1) := by
  induction hw with
  | root => rfl
  | @edge k p q _ he ih =>
    obtain ⟨j, hj, _⟩ := (H.edge _ _).mp ((mem_inGroup ..).mp he).1
    have := delay_pos (inGroup a C) hΔ hD p q
    exact pad_reach (ih.tail (.inr ⟨j, hj⟩)) (by omega)

theorem Presents.represents (hΔ : 0 < Δ) (hD : 0 < D) :
    Represents (inGroup a E) (delay (inGroup a C) Δ D) l Δ D f (patches X) (embed g a) := by
  constructor
  · intro i
    change (X (Match.rowIndex m a i).1).2.1 = true ↔ _
    rw [H.live]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨(v, (cellIndex a).symm (Match.rowIndex m a i).2), (Match.rowIndex m a).injective ?_⟩
      simp [hv]
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, by rw [row_embed]⟩
  intro v
  have hs (i) : hosts X (g v.1) i ∈ Set.range g :=
    live_reach H (Neighborhood.mem.mp ⟨i, rfl⟩) ⟨v.1, rfl⟩
  choose y hy using hs
  let p i := (y i, v.2)
  have hp : p 0 = v := Prod.ext (g.injective ((hy 0).trans Neighborhood.origin)) rfl
  let q := patches X (embed g a v)
  have ha (i j) : j ∈ graph q i ↔ p j ∈ inGroup a E (p i) := by
    simp only [graph, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.edge _ _).symm
  have hc (i j) : j ∈ Group.core q i ↔ p j ∈ inGroup a C (p i) := by
    simp only [Group.core, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.core _ _).symm
  refine ⟨p, hp, ⟨?_, ?_⟩, ?_⟩
  · intro i j hj
    refine ⟨(ha i j).mp hj, ?_⟩
    change delay (Group.core q) Δ D i j = _
    simp only [delay, hc]
    split <;> rfl
  · intro i j k hw he hk
    have hr := pad_reach (walk_reach H hΔ hD (hw.edge he)) hk.le
    rw [hp] at hr
    obtain ⟨t, ht⟩ := Neighborhood.mem.mpr hr
    have eq : p t = j :=
      Prod.ext (g.injective ((hy t).trans ht)) ((mem_inGroup ..).mp he).2.symm
    exact ⟨t, (ha i t).mpr (eq ▸ he), eq⟩
  · funext i j
    simp only [Group.load, patches, row_embed, ← hy, H.load, Function.comp_apply, p]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-! # Computing the child contact lists -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child

open Coloring Install
open scoped Classical

variable {m d h D : ℕ}

/-- The seat of a candidate is fixed by the output index. Each output
bit reads an activity flag and at most one parent-address bit. -/
theorem step_depends :
    Depends ((Neighborhood.Rows (m + (h + 1)) (d + width h D)).code ∘
      step h D ∘ (Input m d).code.symm) 2 := by
  rintro ⟨i, j, b⟩
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let T := Input m d
  let r (x : T.pins → Bool) := T.code.symm x p.1 q.1
  let flag : T.pins := (p.1, q.1, .inl ())
  obtain ⟨k, hk⟩ := Match.append_pin m (h + 1) b
  let bit : T.pins := k.elim (fun z => (p.1, q.1, .inr z)) (fun _ => flag)
  refine ⟨{flag, bit}, Finset.card_le_two, fun x y he => ?_⟩
  have flags (v : T.pins → Bool) : (r v).1 = v flag :=
    congrFun (T.code.apply_symm_apply v) flag
  have parent (v : T.pins → Bool) (z : slots (word m)) :
      (Format.addr m).code (r v).2 z = v (p.1, q.1, .inr z) :=
    congrFun (T.code.apply_symm_apply v) (p.1, q.1, .inr z)
  have selected : (r x).1 = (r y).1 := by rw [flags, flags, he flag (by simp)]
  let out (v : T.pins → Bool) :=
    if (r v).1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm ((r v).2, z))
    else i
  change (Format.addr _).code (out x) b = (Format.addr _).code (out y) b
  unfold out
  rw [selected]
  split
  · cases seat h D p.2 q.2 with
    | none => rfl
    | some z =>
      simp only [Option.elim_some, hk]
      have hbit := he bit (by simp)
      cases k with
      | inl k => simpa only [Sum.elim_inl, parent, bit] using hbit
      | inr k => rfl
  · rfl

variable (F : Type) [Field F]

/-- Construct the one-step graph and then enumerate the third neighborhood. -/
theorem cheap (m d h D : ℕ) :
    Cheap F (m + (h + 1)) (m + (h + 1) + 2 ^ nextWidth h D d)
      (Input m d) (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)) (neighbors h D) 201 := by
  let M := m + (h + 1)
  let n := d + width h D
  let t := M + 2 ^ nextWidth h D d
  have hn : 2 ^ n ≤ 100 + t := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n ≤ nextWidth h D d by unfold n nextWidth; omega)
    unfold t
    omega
  have hd : 2 ^ d ≤ 100 + t :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d _)).trans hn
  have hM : M ≤ 100 + t := (Nat.le_add_right M _).trans (Nat.le_add_left _ _)
  have hm : 1 + m ≤ 100 + t := (show 1 + m ≤ M by unfold M; omega).trans hM
  have hm' : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hi : (Input m d).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr,
      pow_two]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul hd hm)
  have ho : (Neighborhood.Rows M n).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hM)
  have stepCheap : Cheap F M t (Input m d) (Neighborhood.Rows M n) (step h D) 3 := by
    refine ⟨_, step_depends.bnet F, ?_⟩
    change (Input m d).width + (Neighborhood.Rows M n).width +
      ((Input m d).width + 68 * (Neighborhood.Rows M n).width) ≤ _
    calc
      _ ≤ 100 * (2 ^ M * (100 + t) ^ 2) := by omega
      _ ≤ _ := by
        rw [mul_comm 100, pow_succ (100 + t) 2, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)
  exact stepCheap.comp (Neighborhood.cheap F M n 3 (by decide))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.History.FaceNames -/

/-! # Retaining the original ordering of exposed spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

def boundaryEnd (G : Diagram F x y) : slots x ⊕ slots y ↪ G.End where
  toFun := Sum.map Sum.inl Sum.inl
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl

omit [Field F] in
theorem station_boundary (G : Diagram F x y) (i : slots x ⊕ slots y) :
    G.station (boundaryEnd G i) = portEnd G i := by cases i <;> rfl

namespace Scheme.Presentation
variable {S : Scheme F} {r : S.format.obj} {G : Diagram F x y} (p : S.Presentation r G)

abbrev BorderSpan := {q : G.V × B S.e //
  0 < S.width r (p.vertex q.1, q.2) ∧ S.peer r (p.vertex q.1, q.2) = none}

def borderWidth (q : p.BorderSpan) := S.width r (p.vertex q.val.1, q.val.2)

abbrev BorderBit := Σ q : p.BorderSpan, Fin (p.borderWidth q)

def borderPin (b : p.BorderBit) : S.Pin r := ⟨(p.vertex b.1.val.1, b.1.val.2), b.2⟩

private theorem injective : Function.Injective p.borderPin := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  obtain ⟨hs, ht⟩ := Sigma.mk.inj he
  obtain ⟨hv, hi⟩ := Prod.mk.inj hs
  have h : i = j := Subtype.ext (Prod.ext (p.vertex.injective hv) hi)
  subst j
  exact Sigma.ext rfl ht

theorem no_peer (e : G.End) :
    S.peer r (p.toSeating.ends e).1 = none ↔ e ∈ Set.range (boundaryEnd G) := by
  rcases e with (i|j)|(i|j)
  · exact iff_of_true (p.input i) ⟨.inl i, rfl⟩
  · refine iff_of_false (by rw [(p.internal j).1]; simp) ?_
    rintro ⟨_|_, h⟩ <;> cases h
  · exact iff_of_true (p.output i) ⟨.inr i, rfl⟩
  · refine iff_of_false (by rw [(p.proper _ _ (p.internal j).1).1]; simp) ?_
    rintro ⟨_|_, h⟩ <;> cases h

private theorem side_bijection :
    ∃ e : p.BorderBit ≃ slots x ⊕ slots y, ∀ b,
      p.toSeating.ends (boundaryEnd G (e b)) = p.borderPin b := by
  have ex (b : p.BorderBit) : ∃ t, p.toSeating.ends (boundaryEnd G t) = p.borderPin b := by
    let i := p.toSeating.ends.symm (p.borderPin b)
    have hp : S.peer r (p.toSeating.ends i).1 = none := by
      rw [show p.toSeating.ends i = p.borderPin b from p.toSeating.ends.apply_symm_apply _]
      exact b.1.property.2
    obtain ⟨t, ht⟩ := (p.no_peer i).mp hp
    exact ⟨t, p.toSeating.ends.eq_symm_apply.mp ht⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      apply p.injective
      rw [← hf, ← hf, he]
    · intro i
      have cover (a : S.Pin r) (ha : S.peer r a.1 = none) : ∃ b, p.borderPin b = a := by
        obtain ⟨⟨v, n⟩, j⟩ := a
        obtain ⟨w, rfl⟩ := p.cover ⟨(v, n), j⟩
        exact ⟨⟨⟨(w, n), j.pos, ha⟩, j⟩, rfl⟩
      obtain ⟨b, hb⟩ := cover _ ((p.no_peer _).mpr ⟨i, rfl⟩)
      exact ⟨b, (boundaryEnd G).injective (p.toSeating.ends.injective ((hf b).trans hb))⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

def exteriorBits : p.BorderBit ≃ slots x ⊕ slots y := p.side_bijection.choose

theorem border_pin (b : p.BorderBit) :
    p.toSeating.ends (boundaryEnd G (p.exteriorBits b)) = p.borderPin b :=
  p.side_bijection.choose_spec b

theorem border_station (b : p.BorderBit) : portEnd G (p.exteriorBits b) = b.1.val.1 := by
  have he (i : G.End) : p.vertex (G.station i) = (p.toSeating.ends i).1.1 := by
    obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
    rw [G.station_port, p.toSeating.ends_at]
    rfl
  apply p.vertex.injective
  rw [← station_boundary, he, p.border_pin]
  rfl

end Scheme.Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Anchors for a local history

Slots of an old table, a matched gadget or an unmatched equality
constraint are identified before the contraction. This lets a
short description name slots by bundle and offset.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Packing Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)

abbrev before := G.expanded (g.expansion m P s hz) i

abbrev cluster :=
  (before g m P s hz i).partition (Sum.elim (g.assign m P s i) (g.locate m (g.layout m P i)))

def old : G.End → (before g m P s hz i).End
  | .inl t => .inl (t.map id Sum.inl)
  | .inr t => .inr (t.map id (fun e => .inr (.inl e)))

def left (e : G.E) : (before g m P s hz i).End := .inr (.inr (.inl e))
def right (e : G.E) : (before g m P s hz i).End := .inl (.inr (.inr (.inl e)))

def supply (v : g.Parties m) (j : g.Supply m P i × Fin z) : (before g m P s hz i).End :=
  if (g.supplies m j.1).1 = v then .inl (.inr (.inr (.inr j))) else .inr (.inr (.inr (.inr j)))

variable (w : Bit (cluster g m P s hz i) → Bool)

abbrev read := w ∘ address (cluster g m P s hz i)

theorem old_factor (v : G.V) :
    factor (cluster g m P s hz i) (.inl v) w =
      Transcript.sample (G.table v) (read g m P s hz i w ∘ old g m P s hz i ∘ named G v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry Diagram.weight Transcript.sample
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · change Sum.elim _ _ (G.src ⟨v, t⟩) = read g m P s hz i w (old g m P s hz i (.inl (G.src ⟨v, t⟩)))
    cases G.src ⟨v, t⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨v, t⟩) = read g m P s hz i w (old g m P s hz i (.inr (G.dst ⟨v, t⟩)))
    cases G.dst ⟨v, t⟩ <;> rfl

theorem new_factor (v : g.Parties m) :
    factor (cluster g m P s hz i) (.inr v) w =
      (g.expansion m P s hz).entry i v (read g m P s hz i w ∘ left g m P s hz i)
        (read g m P s hz i w ∘ right g m P s hz i) (read g m P s hz i w ∘ supply g m P s hz i v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry
  apply congrArg ((g.expansion m P s hz).entry i v (read g m P s hz i w ∘ left g m P s hz i)
    (read g m P s hz i w ∘ right g m P s hz i))
  funext j
  unfold supply
  simp only [Function.comp_apply]
  split_ifs <;> rfl

def original (e : m.items) (q : Fin 2 × Fin (P.b * z)) :=
  s.bits.symm (m.pairEdge (e, q.1), q.2)

def inserted (e : m.items) (r : Σ j : Fin 8, Fin ((i e).2.1 j * z)) : g.Supply m P i × Fin z :=
  (.inl ⟨e, r.1, (finProdFinEquiv.symm r.2).1⟩, (finProdFinEquiv.symm r.2).2)

theorem paired_factor (e : m.items) (j : Fin 6) :
    factor (cluster g m P s hz i) (.inr (.inl ⟨e, j⟩)) w =
      (P.packet z hz).rule.entry (i e) j
        (read g m P s hz i w ∘ left g m P s hz i ∘ original g m P s e)
        (read g m P s hz i w ∘ right g m P s hz i ∘ original g m P s e)
        (read g m P s hz i w ∘ supply g m P s hz i (.inl ⟨e, j⟩) ∘ inserted g m P i e) := by
  rw [new_factor, g.expansion_pair]
  rfl

def carry (r : m.unpaired × Fin (P.b * z)) : g.Supply m P i × Fin z :=
  (.inr (r.1, (finProdFinEquiv.symm r.2).1), (finProdFinEquiv.symm r.2).2)

theorem unpaired_factor (v : V × Cell h) :
    factor (cluster g m P s hz i) (.inr (.inr v)) w =
      Spectral.Packet.checkAt F (fun r : m.unpaired × Fin (P.b * z) => (src r.1, ix r.1)) v
        (fun r => read g m P s hz i w (left g m P s hz i (s.bits.symm (r.1, r.2))))
        (read g m P s hz i w ∘ supply g m P s hz i (.inr v) ∘ carry g m P i) *
      Spectral.Packet.checkAt F (fun r : m.unpaired × Fin (P.b * z) => (dst r.1, ix r.1)) v
        (fun r => read g m P s hz i w (right g m P s hz i (s.bits.symm (r.1, r.2))))
        (read g m P s hz i w ∘ supply g m P s hz i (.inr v) ∘ carry g m P i) := by
  rw [new_factor, g.expansion_single]
  rfl

theorem unpaired_idle (v : V × Cell h) (hs : ∀ e : m.unpaired, (src e, ix e) ≠ v)
    (ht : ∀ e : m.unpaired, (dst e, ix e) ≠ v) :
    factor (cluster g m P s hz i) (.inr (.inr v)) w = 1 := by
  rw [unpaired_factor]
  simp [Spectral.Packet.checkAt, hs, ht]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-!
# Hidden spans of a wire-saving subround

The two halves of each old bundle are internal at their own station.
A supply bundle is internal only if its two parties have merged.
Both kinds retain their original offset ordering.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround

open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)

abbrev Segment := E ⊕ E ⊕ g.Supply m P i

def segmentWidth (z : ℕ) : Segment g m P i → ℕ
  | .inl _ | .inr (.inl _) => P.b * z
  | .inr (.inr _) => z

def ends : Segment g m P i → Site V h × Site V h
  | .inl e => let v := g.route m (g.layout m P i) (src e) (ix e); (v, v)
  | .inr (.inl e) => let v := g.route m (g.layout m P i) (dst e) (ix e); (v, v)
  | .inr (.inr e) => g.contact m (g.layout m P i) e

def segmentBits : (Σ j, Fin (segmentWidth g m P i z j)) ≃ (before g m P s hz i).E :=
  let e := (Equiv.sigmaEquivProd E (Fin (P.b * z))).trans s.bits.symm
  (Equiv.sumSigmaDistrib _).trans (e.sumCongr
    ((Equiv.sumSigmaDistrib _).trans (e.sumCongr (Equiv.sigmaEquivProd _ (Fin z)))))

theorem endpoints (j : Σ q, Fin (segmentWidth g m P i z q)) :
    let D := before g m P s hz i
    let H := cluster g m P s hz i
    let e := segmentBits g m P s hz i j
    (H.owner (D.source e), H.owner (D.target e)) = ends g m P i j.1 := by
  let col := g.layout m P i
  have old (e : E × Fin (P.b * z)) :
      g.assign m P s i (G.source (s.bits.symm e)) = g.route m col (src e.1) (ix e.1) ∧
      g.assign m P s i (G.target (s.bits.symm e)) = g.route m col (dst e.1) (ix e.1) := by
    simp only [Grouping.assign, s.left, s.right, Equiv.apply_symm_apply, col, and_self]
  rcases j with ⟨j|j|j, t⟩
  · let e : E × Fin (P.b * z) := (j, t)
    change (g.assign m P s i (G.source (s.bits.symm e)),
      g.locate m col (g.demand m (s.bits (s.bits.symm e))).1) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (old e).1 (congrArg Prod.fst (g.locate_demand m col e))
  · let e : E × Fin (P.b * z) := (j, t)
    change (g.locate m col (g.demand m (s.bits (s.bits.symm e))).2,
      g.assign m P s i (G.target (s.bits.symm e))) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (congrArg Prod.snd (g.locate_demand m col e)) (old e).2
  · exact g.locate_supply m col j

abbrev Hidden (v : Site V h) := {q : Segment g m P i // ends g m P i q = (v, v)}

def hiddenBits (v : Site V h) :
    (Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) ≃
      (cluster g m P s hz i).hidden v := by
  let D := before g m P s hz i
  let H := cluster g m P s hz i
  let E := segmentBits g m P s hz i
  let f (j : Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) := E ⟨j.1.val, j.2⟩
  have he (j : Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) :
      H.owner (D.source (f j)) = v ∧ H.owner (D.target (f j)) = v :=
    Prod.mk.inj ((endpoints g m P s hz i _).trans j.1.property)
  refine Equiv.ofBijective (fun j => ⟨⟨f j, (he j).1.trans (he j).2.symm⟩, (he j).1⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨r, hr⟩, u⟩ hh
    have eq := E.injective (congrArg (fun x => x.val.val) hh)
    cases eq
    rfl
  · rintro ⟨⟨j, hj⟩, hv⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := E.surjective j
    have ht : ends g m P i q = (v, v) :=
      (endpoints g m P s hz i ⟨q, t⟩).symm.trans (Prod.ext hv (hj.symm.trans hv))
    exact ⟨⟨⟨q, ht⟩, t⟩, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-!
# Exposed spans of a contracted station

A surviving unit supplies one new span at each end. The old exterior
spans keep all their own offsets. These are exactly the arguments of
the new station, up to reordering.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround

open Packing
open scoped Classical

def endIndex {F : Type} {a b : Wire} (G : Diagram F a b) :
    (slots a ⊕ slots b) ⊕ (G.E × Bool) ≃ G.End where
  toFun
    | .inl p => boundaryEnd G p
    | .inr (e, t) => cond t (.inr (.inr e)) (.inl (.inr e))
  invFun
    | .inl (.inl p) => .inl (.inl p)
    | .inr (.inl p) => .inl (.inr p)
    | .inl (.inr e) => .inr (e, false)
    | .inr (.inr e) => .inr (e, true)
  left_inv := by rintro ((_|_)|⟨_, _|_⟩) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

abbrev Face := p.BorderSpan ⊕ (g.Survivors m P i × Bool)

def visibleWidth (z : ℕ) : Face g m P i p → ℕ := Sum.elim p.borderWidth (fun _ => z)

def whereAt : Face g m P i p → Site V h
  | .inl q => g.assign m P s i q.val.1
  | .inr (e, t) => cond t (g.ends' m P i e).2 (g.ends' m P i e).1

def faceBits : (Σ q, Fin (visibleWidth g m P i p z q)) ≃ (g.contract m P s hz i).End :=
  let swap : (g.Survivors m P i × Bool) × Fin z ≃ (g.Survivors m P i × Fin z) × Bool :=
    ⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩
  let cut := ((Equiv.sigmaEquivProd _ _).trans swap).trans
    ((g.remaining m P s hz i).prodCongr (Equiv.refl Bool))
  ((Equiv.sumSigmaDistrib _).trans (p.exteriorBits.sumCongr cut)).trans (endIndex _)

theorem face_location (q : Σ j, Fin (visibleWidth g m P i p z j)) :
    (g.contract m P s hz i).station (faceBits g m P s hz i p q) = whereAt g m P s i p q.1 := by
  rcases q with ⟨q|⟨e, t⟩, j⟩
  · let b : p.BorderBit := ⟨q, j⟩
    have he (b : slots a ⊕ slots _) :
        (g.contract m P s hz i).station (boundaryEnd _ b) = g.assign m P s i (portEnd G b) := by
      cases b <;> rfl
    exact (he (p.exteriorBits b)).trans (congrArg _ (p.border_station b))
  · have he := g.contact_contract m P s hz i (e, j)
    cases t
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

abbrev Visible (v : Site V h) := {q : Face g m P i p // whereAt g m P s i p q = v}

def visibleBits (v : Site V h) :
    (Σ q : Visible g m P s i p v, Fin (visibleWidth g m P i p z q.val)) ≃
      (g.contract m P s hz i).Port v := by
  let D := g.contract m P s hz i
  let e := faceBits g m P s hz i p
  let f (j : Σ q : Visible g m P s i p v, Fin (visibleWidth g m P i p z q.val)) :
      {q : D.End // D.station q = v} :=
    ⟨e ⟨j.1.val, j.2⟩, (face_location g m P s hz i p _).trans j.1.property⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans (D.incident v).symm
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨r, hr⟩, u⟩ hh
    have eq := e.injective (congrArg Subtype.val hh)
    cases eq
    rfl
  · rintro ⟨j, hj⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := e.surjective j
    have hq := (face_location g m P s hz i p ⟨q, t⟩).symm.trans hj
    exact ⟨⟨⟨q, hq⟩, t⟩, rfl⟩

theorem visible_pin (v : Site V h) (j : Σ q : Visible g m P s i p v,
    Fin (visibleWidth g m P i p z q.val)) :
    named (g.contract m P s hz i) v (visibleBits g m P s hz i p v j) =
      faceBits g m P s hz i p ⟨j.1.val, j.2⟩ := by
  let D := g.contract m P s hz i
  change ((D.incident v) ((D.incident v).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-! # Positive occurrences contain a whole unit or a full tether span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {T F : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)

theorem parallel_le_tether (i : slots x ⊕ slots y) : G.parallelBits i ≤ G.tetherLoad (G.far i) := by
  let _ : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  apply (Nat.cast_le (α := ℝ)).mp
  rw [tetherLoad, port_load]
  change (G.parallelBits i : ℝ) ≤ push G.far (fun _ => 1) (G.far i)
  simp only [parallelBits, Fintype.card_subtype, push, sum_boole, Nat.cast_le]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.2

theorem incident_floor [Fintype T] (p : G.V × Cell h) (i : G.E)
    (hi : (G.pair i).1 = p ∨ (G.pair i).2 = p) : (u : ℝ) ≤ G.load p.1 p.2 := by
  have hd : 1 ≤ degree G.pair p := by
    rw [degree_sum]
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    rcases hi with hi|hi <;> simp [arityCost, hi]
  have hh : (u : ℝ) ≤ (degree G.pair p : ℝ) * u :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd)
  exact hh.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _))

theorem station_floor [Fintype T] (contacts : ∀ i, u ≤ G.tetherLoad (G.far i))
    (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    (u : ℝ) ≤ G.load (G.units.place v).1 (G.units.place v).2 := by
  let p := G.units.place v
  have port (i : slots x ⊕ slots y) (hi : portEnd G.diagram i = v) :
      (u : ℝ) ≤ G.load p.1 p.2 := by
    have hs : G.far i = p := congrArg G.units.place hi
    have hh := contacts i
    rw [hs] at hh
    exact (Nat.cast_le.mpr hh).trans
      ((le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _))
  rw [← G.diagram.degree] at hv
  obtain ⟨⟨q, hq⟩⟩ := Fintype.card_pos_iff.mp hv
  rcases q with (i|e)|(i|e)
  · exact port (.inl i) hq
  · exact G.incident_floor p _ (.inl ((G.units.left e).symm.trans (congrArg G.units.place hq)))
  · exact port (.inr i) hq
  · exact G.incident_floor p _ (.inr ((G.units.right e).symm.trans (congrArg G.units.place hq)))

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Counting the active atoms at a contracted station

A nonempty old station and an unmatched equality constraint each
consume at least one unit of the old load. Each role of a matched
gadget charges to a distinct wire incidence. Scalar stations may
instead be evaluated when their last port is removed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

private theorem sum_embedding {A B : Type} [Fintype A] [Fintype B]
    (e : A ↪ B) (f : B → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ i, f i := by
  rw [← sum_map univ e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)
  {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)

abbrev Atom := G.diagram.V ⊕ g.Parties m

def live : G.Atom g m → Prop
  | .inl v => 0 < G.diagram.arity v
  | .inr (.inl _) => True
  | .inr (.inr p) => ∃ i : m.unpaired, (G.pair i.val).1 = p ∨ (G.pair i.val).2 = p

def receipt (col : Bool) : G.Atom g m → G.V × Cell h
  | .inl v => G.units.place v
  | .inr (.inl q) => g.rep m col q.1 q.2
  | .inr (.inr p) => p

def anchor (col : Bool) (i : G.Atom g m) :=
  let p := G.receipt g m col i
  g.route m col p.1 p.2

def roleCode (col : Bool) : Fin 6 → Fin 2 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true),
    if col then (1, true) else (0, false), if col then (0, true) else (1, true)]

def via (col : Bool) (j : Fin 6) : m.items ↪ G.E where
  toFun i := m.pairEdge (i, (roleCode col j).1)
  inj' _ _ h := (Prod.mk.inj (m.pairEdge.injective h)).1

theorem role (col : Bool) (j : Fin 6) (i : m.items) :
    g.rep m col i j = cond (roleCode col j).2 (G.pair (G.via g m col j i)).2
      (G.pair (G.via g m col j i)).1 := by
  fin_cases j <;> cases col <;> rfl

def receipts (col : Bool) (z : Site G.V h) :=
  univ.filter fun i => G.live g m i ∧ G.anchor g m col i = z

theorem receipts_bound (contacts : ∀ i, u ≤ G.tetherLoad (G.far i))
    (one : Function.Injective G.units.place) (hB : 0 ≤ B) (col : Bool) (z : Site G.V h) :
    (G.receipts g m col z).card * (u : ℝ) ≤ 8 * (near G.C Δ z).card * ((2 : ℝ) ^ k * B) := by
  let f (t : G.V × Cell h) := g.route m col t.1 t.2
  let load t := if f t = z then G.load t.1 t.2 else 0
  let hit t := if f t = z then (u : ℝ) else 0
  let value (i : G.Atom g m) := if G.live g m i then hit (G.receipt g m col i) else 0
  have h₀ t : 0 ≤ load t := by unfold load; split_ifs <;> first | exact G.load_nonneg _ _ | rfl
  have h₁ t : 0 ≤ hit t := by unfold hit; split_ifs <;> positivity
  have hl t (ht : (u : ℝ) ≤ G.load t.1 t.2) : hit t ≤ load t := by
    unfold hit load; split_ifs <;> first | exact ht | rfl
  have old : ∑ v, value (.inl v) ≤ ∑ t, load t := by
    refine le_trans ?_ (sum_embedding ⟨G.units.place, one⟩ load h₀)
    apply sum_le_sum
    intro v _
    unfold value
    split_ifs with hv
    · exact hl _ (G.station_floor contacts v hv)
    · exact h₀ _
  have check : ∑ t, value (.inr (.inr t)) ≤ ∑ t, load t := by
    apply sum_le_sum
    intro t _
    unfold value
    split_ifs with ht
    · obtain ⟨e, he⟩ := ht
      exact hl _ (G.incident_floor _ _ he)
    · exact h₀ _
  let endpt (p : G.E × Bool) := cond p.2 (G.pair p.1).2 (G.pair p.1).1
  have all : ∑ i, hit (endpt i) ≤ ∑ t, load t := by
    have hb t : push endpt (fun _ => (u : ℝ)) t ≤ G.load t.1 t.2 := by
      rw [show push endpt _ t = degree G.pair t * (u : ℝ) from
        (degree_push (fun i s => endpt (i, s)) u t).symm]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    unfold hit load
    rw [← test_push endpt (fun _ => (u : ℝ)) (fun t => f t = z)]
    exact sum_le_sum fun t _ => by split_ifs <;> first | exact hb t | rfl
  have gadget (j : Fin 6) : ∑ i, value (.inr (.inl ⟨i, j⟩)) ≤ ∑ t, load t := by
    let e := G.via g m col j
    let s := (roleCode col j).2
    have he := G.role g m col j
    let q : m.items ↪ G.E × Bool := ⟨fun i => (e i, s), fun _ _ eq => e.injective (Prod.mk.inj eq).1⟩
    refine le_trans ?_ ((sum_embedding q (fun i => hit (endpt i)) (fun i => h₁ _)).trans all)
    exact sum_le_sum fun i _ => by simp only [value, live, ite_true, receipt, he]; exact le_rfl
  have hsum : (∑ i, value i) ≤ 8 * (∑ t, load t) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, sum_comm]
    have hh := sum_le_sum (s := univ) (fun j _ => gadget j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
    linarith only [old, check, hh]
  have eq : (G.receipts g m col z).card * (u : ℝ) = ∑ i, value i := by
    simp only [receipts, ← nsmul_eq_mul, ← sum_const, sum_filter, ite_and]
    rfl
  rw [eq, mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_left (g.route_load m G.cs G.sub G.edge G.load_nonneg hB col z)
    (by norm_num))

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-! # Short names for wire ends across adjacent host positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}

/-- The short names at a core occurrence need not be unique elsewhere. -/
structure Navigation (G : HostNet F L h u) (d w : ℕ) where
  one : Function.Injective G.units.place
  stub : G.E → Bool → B w
  separate : ∀ i j b, Scheme.side G i b = Scheme.side G j b → G.ix i = G.ix j →
    stub i b = stub j b → i = j
  slot : G.V → G.V → B d
  nav : G.V → B d → G.V
  back : ∀ i, nav (G.dst i) (slot (G.dst i) (G.src i)) = G.src i

namespace Scheme.Posting
variable [Field F] {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

include hu

theorem return_target (i : G.E) :
    (r (p.host (G.dst i))).1 (p.index (G.dst i) (G.src i)) = p.host (G.src i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
  have ht := (p.proper _ _ he).1
  rw [peer, p.link] at ht
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj ht)

theorem return_nav (i : G.E) : p.nav (G.dst i) (p.index (G.dst i) (G.src i)) = G.src i := by
  have hh : ∃ w, p.host w = (r (p.host (G.dst i))).1 (p.index (G.dst i) (G.src i)) :=
    ⟨G.src i, (p.return_target hu i).symm⟩
  rw [nav, dif_pos hh]
  exact p.host.injective (hh.choose_spec.trans (p.return_target hu i))

theorem stub_unique (i j : G.E) (b : Bool) (hs : side G i b = side G j b)
    (hb : G.ix i = G.ix j) (he : p.stub i b = p.stub j b) : i = j := by
  have eq : p.span i b = p.span j b := by simp only [span, spanAt, hs, hb, he]
  cases b
  · exact p.distinct hu eq
  · let t : Fin u := ⟨0, hu⟩
    have peer (i : G.E) : S.peer r (p.span i true) = some (p.span i false) := by
      have he := (p.internal (G.units.bits.symm (i, t))).1
      change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
        some (p.toSeating.ends (endBit G i true t)).1 at he
      rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
      exact (p.proper _ _ he).1
    exact p.distinct hu (Option.some.inj ((peer i).symm.trans ((congrArg _ eq).trans (peer j))))

def navigation (a : ℕ) (ha : a ≤ h) : Navigation (G.regroup a ha) S.d S.e where
  one v w eq := by
    have ht := (splitAddr G.V a ha).injective eq
    apply p.vertex.injective
    change G.diagram.V at v w
    rw [p.vertex_eq, p.vertex_eq, ht]
  stub := p.stub
  separate i j b hv hx he := by
    have ht : (side G i b, ancestor ha (G.ix i)) = (side G j b, ancestor ha (G.ix j)) := by
      cases b <;> exact hv
    exact p.stub_unique hu _ _ b (Prod.mk.inj ht).1
      ((splitCell a ha).injective (Prod.ext (Prod.mk.inj ht).2 hx)) he
  slot v w := p.index v.1 w.1
  nav := p.groupNav a
  back i := Prod.ext (p.return_nav hu i) rfl

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Local identifiers inside a contracted cell

An atom is specified by a reverse hop to the occurrence that paid for
it, its block, and either a station tag, a gadget role and stub, or
an equality tag. The same short names can be reused at other cells.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet
open scoped Classical

abbrev Role (w : ℕ) := Unit ⊕ (B w × Fin 6) ⊕ Unit
abbrev AtomKey (d w h : ℕ) := (Option (B d) × B h) × Role w

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def reverse (v v' : G.V) : Option (B d) :=
  if v = v' then none else some (p.slot v v')

def recover (v : G.V) (i : Option (B d)) := i.elim v (p.nav v)

theorem recover_reverse (v : G.V) (b : Cell h) :
    let z := (g.route m col v b).1
    p.recover z (p.reverse z v) = v := by
  rcases g.route_cases m col v b with he | ⟨i, hi, _, hs, ht⟩
  · rw [he]
    change p.recover v (p.reverse v v) = v
    simp [reverse, recover]
  · have hh : G.src (m.mate i) = v := congrArg Prod.fst hs
    rw [ht, ← hh]
    change p.recover (G.dst (m.mate i)) (p.reverse (G.dst (m.mate i)) (G.src (m.mate i))) = _
    unfold reverse
    split_ifs with eq
    · exact eq
    · exact p.back _

def role : G.Atom g m → Role w
  | .inl _ => .inl ()
  | .inr (.inl i) => .inr (.inl (p.stub (G.via g m col i.2 i.1) (roleCode col i.2).2, i.2))
  | .inr (.inr _) => .inr (.inr ())

def atomKey (i : G.Atom g m) : AtomKey d w h :=
  let origin := G.receipt g m col i
  let toSite := G.anchor g m col i
  ((p.reverse toSite.1 origin.1, cellIndex h origin.2), p.role g m col i)

theorem atom_unique {i j : G.Atom g m} (ha : G.anchor g m col i = G.anchor g m col j)
    (hk : p.atomKey g m col i = p.atomKey g m col j) : i = j := by
  obtain ⟨hc, hr⟩ := Prod.mk.inj hk
  obtain ⟨hv, hb⟩ := Prod.mk.inj hc
  have hrec (i : G.Atom g m) : p.recover (G.anchor g m col i).1
      (p.reverse (G.anchor g m col i).1 (G.receipt g m col i).1) = (G.receipt g m col i).1 :=
    p.recover_reverse g m col _ _
  have hs : G.receipt g m col i = G.receipt g m col j := by
    refine Prod.ext ?_ ((cellIndex h).injective hb)
    rw [← hrec i, ← hrec j, hv, ha]
  rcases i with i|⟨i, a⟩|i <;> rcases j with j|⟨j, b⟩|j <;>
    simp only [role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (p.one hs)
  · obtain ⟨ht, rfl⟩ := hr
    have hd (t : m.items) : g.rep m col t a =
        (Scheme.side G (G.via g m col a t) (roleCode col a).2, G.ix (G.via g m col a t)) := by
      rw [G.role]
      cases (roleCode col a).2 <;> rfl
    change g.rep m col i a = g.rep m col j a at hs
    rw [hd, hd] at hs
    have he := p.separate _ _ _ (Prod.mk.inj hs).1 (Prod.mk.inj hs).2 ht
    rw [(G.via g m col a).injective he]
  · exact congrArg (fun v => Sum.inr (Sum.inr v)) hs

def atomNames (z : Site G.V h) : ↥(G.receipts g m col z) ↪ AtomKey d w h where
  toFun i := p.atomKey g m col i.val
  inj' i j he := Subtype.ext (p.atom_unique g m col
    ((Finset.mem_filter.mp i.property).2.2.trans (Finset.mem_filter.mp j.property).2.2.symm) he)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

/-! # Short local names for incident and hidden spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor

abbrev StubKey (d w h : ℕ) := (AtomKey d w h × Bool) × B w
abbrev SupplyKey (d w h b : ℕ) :=
  Bool × ((AtomKey d w h × Fin 8 × Fin (4 * b)) ⊕ (StubKey d w h × Fin b))
abbrev SpanKey (d w h b : ℕ) := StubKey d w h ⊕ SupplyKey d w h b

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stubAtom (e : G.E) (b : Bool) : G.Atom g m := .inr (.inr (Scheme.side G e b, G.ix e))

def stubKey (e : G.E) (b : Bool) : StubKey d w h :=
  ((p.atomKey g m col (stubAtom g m e b), b), p.stub e b)

theorem stub_unique {e f : G.E} {a b : Bool}
    (hs : G.anchor g m col (stubAtom g m e a) = G.anchor g m col (stubAtom g m f b))
    (he : p.stubKey g m col e a = p.stubKey g m col f b) : (e, a) = (f, b) := by
  obtain ⟨he, ht⟩ := Prod.mk.inj he
  obtain ⟨he, rfl⟩ := Prod.mk.inj he
  have hv := p.atom_unique g m col hs he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hv))
  rw [p.separate e f _ h₁ h₂ ht]

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def supplyAtom (e : g.Supply m P i) (b : Bool) : G.Atom g m :=
  .inr (cond b (g.supplies m e).2 (g.supplies m e).1)

theorem supply_anchor (e : g.Supply m P i) (b : Bool) :
    G.anchor g m col (supplyAtom g m P i e b) =
      cond b (g.contact m col e).2 (g.contact m col e).1 := by
  cases b <;> rcases e with ⟨t, j, k⟩ | ⟨z, k⟩ <;> rfl

private theorem profile_bound (e : m.items) (j : Fin 8) : g.profile m i e j ≤ 4 * P.b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (P.cost _ (i e).2.property).le

def supplyKey (e : g.Supply m P i) (b : Bool) : SupplyKey d w h P.b :=
  (b, match e with
    | .inl ⟨t, j, k⟩ => .inl (p.atomKey g m col (supplyAtom g m P i (.inl ⟨t, j, k⟩) b),
        j, k.castLE (profile_bound g m P i t j))
    | .inr (e, k) => .inr (p.stubKey g m col e.val b, k))

theorem supply_unique {e f : g.Supply m P i} {a b : Bool}
    (hs : G.anchor g m col (supplyAtom g m P i e a) =
      G.anchor g m col (supplyAtom g m P i f b))
    (he : p.supplyKey g m col P i e a = p.supplyKey g m col P i f b) : (e, a) = (f, b) := by
  obtain ⟨rfl, he⟩ := Prod.mk.inj he
  rcases e with ⟨r, j, k⟩ | ⟨r, k⟩ <;> rcases f with ⟨t, j', k'⟩ | ⟨t, k'⟩
  · obtain ⟨ha, hj⟩ := Prod.mk.inj (Sum.inl.inj he)
    have ht := p.atom_unique g m col hs ha
    have hrt : r = t := by
      cases a <;> exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj ht))
    subst t
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hj
    have hkk : k = k' := Fin.ext (congrArg (fun j : Fin (4 * P.b) => j.val) hk)
    subst k'
    rfl
  · cases he
  · cases he
  · obtain ⟨ha, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
    have hh : G.anchor g m col (stubAtom g m r.val a) =
        G.anchor g m col (stubAtom g m t.val a) := by cases a <;> exact hs
    have hrt : r = t := Subtype.ext (Prod.mk.inj (p.stub_unique g m col hh ha)).1
    subst t
    rfl

def hiddenKey : Segment g m P i → SpanKey d w h P.b
  | .inl e => .inl (p.stubKey g m (g.layout m P i) e false)
  | .inr (.inl e) => .inl (p.stubKey g m (g.layout m P i) e true)
  | .inr (.inr e) => .inr (p.supplyKey g m (g.layout m P i) P i e false)

def hiddenNames (v : Site G.V h) : Hidden g m P i v ↪ SpanKey d w h P.b where
  toFun e := p.hiddenKey g m P i e.val
  inj' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hk
    have hs := congrArg Prod.fst (he.trans hf.symm)
    apply Subtype.ext
    change e = f
    let col := g.layout m P i
    rcases e with e|e|e <;> rcases f with f|f|f
    · rw [(Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := false) (b := false) hs
        (Sum.inl.inj hk))).1]
    · have h := (Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := false) (b := true) hs
        (Sum.inl.inj hk))).2
      cases h
    · cases hk
    · have h := (Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := true) (b := false) hs
        (Sum.inl.inj hk))).2
      cases h
    · rw [(Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := true) (b := true) hs
        (Sum.inl.inj hk))).1]
    · cases hk
    · cases hk
    · cases hk
    · have hr : G.anchor g m col (supplyAtom g m P i e false) =
          G.anchor g m col (supplyAtom g m P i f false) := by
        rw [supply_anchor, supply_anchor]
        exact hs
      rw [(Prod.mk.inj (p.supply_unique g m col P i hr (Sum.inr.inj hk))).1]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

/-! # Naming and counting output spans in a local record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing HostNet History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (v : Site G.V h)

namespace Navigation

variable (q : Navigation G d S.e)

def faceKey : Face g m P i p → SpanKey d S.e h P.b
  | .inl e => .inl ((q.atomKey g m (g.layout m P i) (.inl e.val.1), false), e.val.2)
  | .inr (e, t) => .inr (q.supplyKey g m (g.layout m P i) P i e.val t)

def visibleNames : Visible g m P G.units i p v ↪ SpanKey d S.e h P.b where
  toFun e := faceKey P G g m i p q e.val
  inj' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hkey
    apply Subtype.ext
    change e = f
    let col := g.layout m P i
    rcases e with e|⟨e, a⟩ <;> rcases f with f|⟨f, b⟩
    · obtain ⟨hk, hl⟩ := Prod.mk.inj (Sum.inl.inj hkey)
      have ha : G.anchor g m col (.inl e.val.1) = G.anchor g m col (.inl f.val.1) := he.trans hf.symm
      have h := q.atom_unique g m col ha (Prod.mk.inj hk).1
      exact congrArg Sum.inl (Subtype.ext (Prod.ext (Sum.inl.inj h) hl))
    · cases hkey
    · cases hkey
    · have ha : G.anchor g m col (supplyAtom g m P i e.val a) =
          G.anchor g m col (supplyAtom g m P i f.val b) := by
        rw [supply_anchor, supply_anchor]
        exact he.trans hf.symm
      obtain ⟨hh, rfl⟩ := Prod.mk.inj (q.supply_unique g m col P i ha (Sum.inr.inj hkey))
      rw [Subtype.ext hh]

end Navigation

namespace History.Subround

theorem visible_bound (hz : 0 < z) (hB : 0 ≤ B') (hw : ∀ q, z ≤ p.borderWidth q) :
    Fintype.card (Visible g m P G.units i p v) * (z : ℝ) ≤ 9 * (near G.C Δ v).card * ((2 : ℝ) ^ k * B') := by
  let A := Visible g m P G.units i p v
  let C := g.contract m P G.units hz i
  have hlen (q : A) : z ≤ visibleWidth g m P i p z q.val := by
    rcases q with ⟨q|q, _⟩
    · exact hw q
    · exact le_rfl
  have he : Fintype.card A * z ≤ C.arity v := by
    have eq := Fintype.card_congr (visibleBits g m P G.units hz i p v)
    simp only [Fintype.card_sigma, Fintype.card_fin, Diagram.Port, Fintype.card_sum, card_slots] at eq
    have := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hlen q)
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at this
    exact this.trans_eq eq
  have hi (t : G.V × Cell h) : (P.b * z : ℕ) * (degree G.pair t : ℝ) ≤ G.load t.1 t.2 := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
  have ho (t : G.V × Cell h) : (exterior G.diagram G.units.place t : ℝ) ≤ G.load t.1 t.2 :=
    (le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _)
  refine le_trans ?_ (g.load_contract m P G.units hz G.cs G.sub G.edge G.load_nonneg hB hi ho i v)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr he

end History.Subround
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Checks -/

/-!
# Standardized factors of a wire-saving step

An old station is named by its pattern and its station index. A
six-party role is named by one selector and a site number. A product
of untouched wire checks only needs its number of incidences.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Packing Classical Spectral.Tensor

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev Role := (Fin P.copies × ↥P.shapes) × Fin 6
abbrev Kind (c : ℕ) := (B S.ℓ × B S.k) ⊕ Role P ⊕ B c

def original (p : B S.ℓ × B S.k) : Atom F where
  Span := B S.e
  width := (S.decode p.1).width p.2
  weight := (S.decode p.1).value p.2

namespace Role
variable {P} (r : Role P)

abbrev Demand := {q : Fin 2 × Bool //
  (if q.2 then (sixDemandPair q.1).2 else (sixDemandPair q.1).1) = r.2}

abbrev Supply := {q : Σ j : Fin 8, Fin (r.1.2.val j) //
  (sixPair q.1).1 = r.2 ∨ (sixPair q.1).2 = r.2}

abbrev Port := r.Demand ⊕ r.Supply
def width : r.Port → ℕ := Sum.elim (fun _ => P.b * z) (fun _ => z)

variable {z}

private def demands (x : ∀ j : r.Port, Fin (width z r j) → Bool) (s : Bool)
    (q : Fin 2 × Fin (P.b * z)) : Bool :=
  if h : (if s then (sixDemandPair q.1).2 else (sixDemandPair q.1).1) = r.2
    then x (.inl ⟨(q.1, s), h⟩) q.2 else false

private def supplies (x : ∀ j : r.Port, Fin (width z r j) → Bool)
    (q : Σ j : Fin 8, Fin (r.1.2.val j * z)) : Bool :=
  if h : (sixPair q.1).1 = r.2 ∨ (sixPair q.1).2 = r.2
    then x (.inr ⟨⟨q.1, (finProdFinEquiv.symm q.2).1⟩, h⟩) (finProdFinEquiv.symm q.2).2
    else false

def atom (hz : 0 < z) : Atom F where
  Span := r.Port
  width := width z r
  weight x := (P.packet z hz).rule.entry r.1 r.2 (r.demands x false) (r.demands x true) (r.supplies x)

theorem eval (hz : 0 < z) (x : ∀ j : r.Port, Fin (width z r j) → Bool)
    (L R : Fin 2 × Fin (P.b * z) → Bool) (U : (Σ j : Fin 8, Fin (r.1.2.val j * z)) → Bool)
    (hd : ∀ (p : r.Demand) t, x (.inl p) t = (if p.1.2 then R else L) (p.1.1, t))
    (hs : ∀ (p : r.Supply) t, x (.inr p) t = U ⟨p.1.1, finProdFinEquiv (p.1.2, t)⟩) :
    (r.atom hz).weight x = (P.packet z hz).rule.entry r.1 r.2 L R U := by
  apply (P.packet z hz).rule.local'
  · rintro ⟨j, t⟩ h
    simp only [demands, Bool.false_eq_true, ite_false, dif_pos h]
    exact hd ⟨(j, false), h⟩ t
  · rintro ⟨j, t⟩ h
    simp only [demands, ite_true, dif_pos h]
    exact hd ⟨(j, true), h⟩ t
  · rintro ⟨j, t⟩ h
    simp only [supplies, dif_pos h]
    refine (hs ⟨⟨j, (finProdFinEquiv.symm t).1⟩, h⟩ (finProdFinEquiv.symm t).2).trans ?_
    exact congrArg (fun t => U ⟨j, t⟩) (finProdFinEquiv.apply_symm_apply t)

end Role

def checks (n : ℕ) : Atom F where
  Span := Fin n × Option (Fin P.b)
  width j := j.2.elim (P.b * z) (fun _ => z)
  weight x := if ∀ (j : Fin n) (b : Fin P.b) (t : Fin z),
    x (j, none) (finProdFinEquiv (b, t)) = x (j, some b) t then 1 else 0

def kind {c : ℕ} : Kind S P c → Atom F
  | .inl p => original S p
  | .inr (.inl r) => r.atom hz
  | .inr (.inr q) => checks P z q.val

end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-! # A live tether carries at least one complete exterior span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Packing
open scoped Classical
variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T}
  {h u : ℕ} {H : HostNet F L h u} {S : Scheme F} {r : S.format.obj}
  (p : S.Presentation r H.diagram)

theorem contacts {n : ℕ} (h : ∀ j, n ≤ p.borderWidth j) (i : slots x ⊕ slots y) :
    n ≤ H.tetherLoad (H.far i) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := p.exteriorBits.surjective i
  have eqn (t) : H.far (p.exteriorBits ⟨j, t⟩) = H.units.place j.val.1 :=
    congrArg H.units.place (p.border_station _)
  rw [eqn]
  let w := H.units.place j.val.1
  let e (t : Fin (p.borderWidth j)) : {q // H.far q = w} := ⟨p.exteriorBits ⟨j, t⟩, eqn t⟩
  have he : Function.Injective e := by
    intro l k hh
    exact eq_of_heq (Sigma.mk.inj (p.exteriorBits.injective (congrArg Subtype.val hh))).2
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin] at hc
  refine ((h j).trans hc).trans_eq ?_
  apply Nat.cast_injective (R := ℝ)
  rw [HostNet.tetherLoad, port_load]
  change _ = push H.far (fun _ => 1) w
  simp only [push, Finset.sum_boole, Fintype.card_subtype]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Assigning the exposed spans and arguments to a new record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
  (q : G.Projection Δ D a) (U : Scheme F)

/-- Outgoing and incoming spans share one local address list. -/
structure Allocation where
  host : q.W ↪ B U.m
  block : Cell a ↪ B U.h
  index : q.W → q.W → B U.d
  seat : ∀ v, Visible g m P G.units i p v ↪ B U.e

namespace Allocation
variable {P G g m i p q U} (A : Allocation P G g m i p q U)

def vertex : Site G.V h ↪ U.Vtx where
  toFun v := (A.host (q.place v).1, A.block (q.place v).2, 0)
  inj' _ _ he := q.place.injective (Prod.ext (A.host.injective (Prod.mk.inj he).1)
    (A.block.injective (Prod.mk.inj (Prod.mk.inj he).2).1))

local notation "atSite" => whereAt g m P G.units i p

def slot (j : Face g m P i p) := A.seat (atSite j) ⟨j, rfl⟩

theorem slot_eq (v : Site G.V h) (j : Visible g m P G.units i p v) :
    A.slot j.val = A.seat v j := by
  obtain ⟨j, rfl⟩ := j
  rfl

def span (j : Face g m P i p) : U.Span := (A.vertex (atSite j), A.slot j)

theorem span_injective : Function.Injective A.span := by
  intro j k he
  have hk := A.vertex.injective (Prod.mk.inj he).1
  let t : Visible g m P G.units i p (atSite k) := ⟨j, hk⟩
  have h : A.seat _ t = A.seat _ ⟨k, rfl⟩ := (A.slot_eq _ t).symm.trans (Prod.mk.inj he).2
  exact congrArg Subtype.val ((A.seat _).injective h)

structure Lengths (out : U.format.obj) : Prop where
  used : ∀ j, U.width out (A.span j) = visibleWidth g m P i p z j
  idle : ∀ t ∉ Set.range A.span, U.width out t = 0

variable {out : U.format.obj} (l : A.Lengths out)

include l in
theorem length_at (v : Site G.V h) (j : Visible g m P G.units i p v) :
    U.width out (A.vertex v, A.seat v j) = visibleWidth g m P i p z j.val := by
  obtain ⟨j, rfl⟩ := j
  exact l.used j

def orderPins (v : Site G.V h) :
    (Σ j : Visible g m P G.units i p v, Fin (visibleWidth g m P i p z j.val)) ≃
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
    let t : Visible g m P G.units i p v := ⟨k, A.vertex.injective (Prod.mk.inj hk).1⟩
    have he : A.seat v t = j := (A.slot_eq v t).symm.trans (Prod.mk.inj hk).2
    have hl : b.val < visibleWidth g m P i p z t.val := by rw [← A.length_at l, he]; exact b.isLt
    refine ⟨⟨t, ⟨b.val, hl⟩⟩, Sigma.ext he ?_⟩
    exact (Fin.heq_ext_iff (congrArg (fun j => U.width out (A.vertex v, j)) he)).mpr rfl⟩

def pin (hz : 0 < z) (v : Site G.V h) :
    (g.contract m P G.units hz i).Port v ≃ U.LocalPin out (A.vertex v) :=
  (visibleBits g m P G.units hz i p v).symm.trans (A.orderPins l v)

theorem pin_at (hz : 0 < z) (v : Site G.V h) (j : Visible g m P G.units i p v)
    (k : Fin (visibleWidth g m P i p z j.val)) :
    A.pin l hz v (visibleBits g m P G.units hz i p v ⟨j, k⟩) =
      ⟨A.seat v j, k.cast (A.length_at l v j).symm⟩ := by
  rw [pin, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Allocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-!
# Span addresses in a matched subround

Demands and merged supplies have the same hidden address at both
ends. A surviving supply and an exterior span keep their visible
offsets. These statements also cover wires whose ends coincide.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.PortMap

open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

abbrev Port := Visible g m P s i p v ⊕ Hidden g m P i v

def width : Port g m P s i p v → ℕ :=
  Sum.elim (fun j => visibleWidth g m P i p z j.val) (fun j => segmentWidth g m P i z j.val)

def bit (hz : 0 < z) : (j : Port g m P s i p v) → Fin (width g m P s i p v j) →
    Bit (cluster g m P s hz i)
  | .inl q, b => .inl (faceBits g m P s hz i p ⟨q.val, b⟩)
  | .inr q, b => .inr ⟨v, hiddenBits g m P s hz i v ⟨q, b⟩⟩

def exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v) : Port g m P s i p v :=
  .inl ⟨.inl x, he⟩

theorem width_exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v) :
    width g m P s i p v (exterior g m P s i p v x he) = p.borderWidth x := rfl

def demand (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) : Port g m P s i p v :=
  .inr ⟨cond t (.inr (.inl e)) (.inl e), by cases t <;> exact Prod.ext he he⟩

theorem width_demand (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) :
    width g m P s i p v (demand g m P s i p v e t he) = P.b * z := by cases t <;> rfl

abbrev supplySite (e : g.Supply m P i) (t : Bool) :=
  cond t (g.contact m (g.layout m P i) e).2 (g.contact m (g.layout m P i) e).1

def supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) :
    Port g m P s i p v :=
  if h : (g.contact m (g.layout m P i) e).1 = (g.contact m (g.layout m P i) e).2
  then .inr ⟨.inr (.inr e), by
    cases t
    · exact Prod.ext he (h.symm.trans he)
    · exact Prod.ext (h.trans he) he⟩
  else .inl ⟨.inr (⟨e, h⟩, t), he⟩

theorem width_supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) :
    width g m P s i p v (supply g m P s i p v e t he) = z := by
  unfold supply
  split <;> rfl

variable (hz : 0 < z)
local notation "H" => cluster g m P s hz i

theorem address_exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v)
    (j : Fin (p.borderWidth x)) :
    address H (old g m P s hz i (boundaryEnd G (p.exteriorBits ⟨x, j⟩))) =
      bit g m P s i p v hz (exterior g m P s i p v x he) (j.cast (width_exterior g m P s i p v x he).symm) := by
  change _ = (Sum.inl (boundaryEnd (g.contract m P s hz i) (p.exteriorBits ⟨x, j⟩)) : Bit H)
  cases p.exteriorBits ⟨x, j⟩ <;> rfl

private theorem address_internal (q : Hidden g m P i v) (j : Fin (segmentWidth g m P i z q.val))
    (t : Bool) :
    let b := segmentBits g m P s hz i ⟨q.val, j⟩
    address H (cond t (.inr (.inr b)) (.inl (.inr b))) =
      .inr ⟨v, hiddenBits g m P s hz i v ⟨q, j⟩⟩ := by
  have e : (H).edges.symm (segmentBits g m P s hz i ⟨q.val, j⟩) =
      .inr ⟨v, hiddenBits g m P s hz i v ⟨q, j⟩⟩ :=
    (H).edges.symm_apply_eq.mpr rfl
  cases t <;> simp only [cond, address, e, Sum.map_inr, id_eq]

theorem address_demand_old (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) (j : Fin (P.b * z)) :
    let b := s.bits.symm (e, j)
    address H (old g m P s hz i (cond t (.inr (.inr b)) (.inl (.inr b)))) =
      bit g m P s i p v hz (demand g m P s i p v e t he) (j.cast (width_demand g m P s i p v e t he).symm) := by
  cases t
  · exact address_internal g m P s i v hz ⟨.inl e, Prod.ext he he⟩ j false
  · exact address_internal g m P s i v hz ⟨.inr (.inl e), Prod.ext he he⟩ j true

theorem address_demand_new (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) (j : Fin (P.b * z)) :
    let b := s.bits.symm (e, j)
    address H (cond t (right g m P s hz i b) (left g m P s hz i b)) =
      bit g m P s i p v hz (demand g m P s i p v e t he) (j.cast (width_demand g m P s i p v e t he).symm) := by
  cases t
  · exact address_internal g m P s i v hz ⟨.inl e, Prod.ext he he⟩ j true
  · exact address_internal g m P s i v hz ⟨.inr (.inl e), Prod.ext he he⟩ j false

theorem bit_congr {x y : Port g m P s i p v} (h : x = y)
    {u : Fin (width g m P s i p v x)} {w : Fin (width g m P s i p v y)} (e : u.val = w.val) :
    bit g m P s i p v hz x u = bit g m P s i p v hz y w := by
  subst y
  rw [Fin.ext e]

theorem address_supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) (j : Fin z) :
    address H (Subround.supply g m P s hz i (cond t (g.supplies m e).2 (g.supplies m e).1) (e, j)) =
      bit g m P s i p v hz (supply g m P s i p v e t he) (j.cast (width_supply g m P s i p v e t he).symm) := by
  let c := g.layout m P i
  by_cases h : (g.contact m c e).1 = (g.contact m c e).2
  · have hh : g.contact m c e = (v, v) := by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he
    let q : Hidden g m P i v := ⟨.inr (.inr e), hh⟩
    have eq : supply g m P s i p v e t he = .inr q := dif_pos h
    refine Eq.trans ?_ (bit_congr g m P s i p v hz eq.symm (u := j) rfl)
    unfold Subround.supply
    split
    · exact address_internal g m P s i v hz q j false
    · exact address_internal g m P s i v hz q j true
  · let r : g.Survivors m P i := ⟨e, h⟩
    let q : Visible g m P s i p v := ⟨.inr (r, t), he⟩
    have eq : supply g m P s i p v e t he = .inl q := dif_neg h
    refine Eq.trans ?_ (bit_congr g m P s i p v hz eq.symm (u := j) rfl)
    have hn : (g.supplies m e).1 ≠ (g.supplies m e).2 := by
      rw [← g.locate_supply m c e] at h
      exact fun hh => h (congrArg (g.locate m c) hh)
    have hx : (H).edges.symm (.inr (.inr (e, j))) = .inl (g.remaining m P s hz i (r, j)) :=
      (H).edges.symm_apply_eq.mpr rfl
    cases t <;> simp only [cond, Subround.supply, hn, ↓reduceIte, address, hx] <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.PortMap
end

/-! # Local argument maps for a contraction code -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {x y : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F x y} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

/-- Every nonempty span of the atom reads one full span in the new
station, either visible or summed over internally. -/
structure AtomMap (a : History.Atom F) (u : (before g m P s hz i).V) where
  slot (j : a.Span) (h : 0 < a.width j) : PortMap.Port g m P s i p v
  size (j) (h) : PortMap.width g m P s i p v (slot j h) = a.width j
  value (w : Bit (cluster g m P s hz i) → Bool) :
    a.weight (fun j t => w (PortMap.bit g m P s i p v hz
      (slot j (Nat.zero_lt_of_lt t.isLt)) (t.cast (size _ _).symm))) =
      factor (cluster g m P s hz i) u w

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-! # Span links for an actual six-party gadget -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Packing Spectral.Tensor Classical

variable {F : Type} [Field F] {P : Gadget F}

def Role.side (r : Role P) (p : r.Supply) : Bool :=
  decide ((sixPair p.val.1).2 = r.2)

theorem Role.end_eq (r : Role P) (p : r.Supply) :
    cond (r.side p) (sixPair p.val.1).2 (sixPair p.val.1).1 = r.2 := by
  by_cases h : (sixPair p.val.1).2 = r.2
  · simp [side, h]
  · simpa [side, h] using p.property.resolve_right h

namespace Subround

variable {V E : Type} [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

local notation "col" => g.layout m P i

theorem supply_at (e : g.Supply m P i) (t : Bool) :
    PortMap.supplySite g m P i e t =
      g.locate m col (cond t (g.supplies m e).2 (g.supplies m e).1) := by
  have he := g.locate_supply m col e
  cases t
  · exact congrArg Prod.fst he.symm
  · exact congrArg Prod.snd he.symm

variable (e : m.items) (j : Fin 6) (hv : g.party m (g.layout m P i) e j = v)

abbrev role : Role P := (i e, j)
local notation "R" => role g m P i e j

def roleEdge (u : (R).Supply) : g.Supply m P i := .inl ⟨e, u.val⟩

theorem match_demand (q : (R).Demand) :
    let f := m.pairEdge (e, q.val.1)
    g.route m col (cond q.val.2 (dst f) (src f)) (ix f) = g.party m col e j := by
  rcases q with ⟨⟨q, d⟩, hq⟩
  have he := g.rep_demand m col e q
  cases d
  · change (sixDemandPair q).1 = j at hq
    subst j
    exact congrArg (fun p => g.route m col p.1 p.2) (congrArg Prod.fst he.symm)
  · change (sixDemandPair q).2 = j at hq
    subst j
    exact congrArg (fun p => g.route m col p.1 p.2) (congrArg Prod.snd he.symm)

omit [Fintype E] in
theorem match_supply (u : (R).Supply) :
    let f := g.supplies m (roleEdge g m P i e j u)
    cond ((R).side u) f.2 f.1 = .inl ⟨e, j⟩ := by
  have he := (R).end_eq u
  cases h : (R).side u <;> rw [h] at he <;>
    exact congrArg (fun j : Fin 6 => (.inl ⟨e, j⟩ : g.Parties m)) he

include hv in
theorem match_site (u : (R).Supply) :
    PortMap.supplySite g m P i (roleEdge g m P i e j u) ((R).side u) = v := by
  rw [supply_at, match_supply]
  exact hv

def matchLinks : (R).Port → PortMap.Port g m P s i p v
  | .inl q => PortMap.demand g m P s i p v (m.pairEdge (e, q.val.1)) q.val.2
      ((match_demand g m P i e j q).trans hv)
  | .inr u => PortMap.supply g m P s i p v (roleEdge g m P i e j u) ((R).side u)
      (match_site g m P i v e j hv u)

theorem match_width (q : (R).Port) :
    PortMap.width g m P s i p v (matchLinks g m P s i p v e j hv q) = Role.width z (R) q := by
  rcases q with q | u
  · exact PortMap.width_demand g m P s i p v _ _ ((match_demand g m P i e j q).trans hv)
  · exact PortMap.width_supply g m P s i p v _ _ (match_site g m P i v e j hv u)

theorem match_weight (hz : 0 < z) (w : Bit (cluster g m P s hz i) → Bool) :
    ((R).atom hz).weight (fun q t => w (PortMap.bit g m P s i p v hz
      (matchLinks g m P s i p v e j hv q) (t.cast (match_width g m P s i p v e j hv q).symm))) =
      factor (cluster g m P s hz i) (.inr (.inl ⟨e, j⟩)) w := by
  rw [paired_factor]
  refine Role.eval (R) hz _ _ _ _ ?_ ?_
  · intro q t
    have he := PortMap.address_demand_new g m P s i p v hz (m.pairEdge (e, q.val.1)) q.val.2
      ((match_demand g m P i e j q).trans hv) t
    rcases q with ⟨⟨q, d⟩, hq⟩
    cases d <;> exact congrArg w he.symm
  · intro u t
    let f := roleEdge g m P i e j u
    have he := PortMap.address_supply g m P s i p v hz f ((R).side u) (match_site g m P i v e j hv u) t
    rw [match_supply] at he
    have eb : inserted g m P i e ⟨u.val.1, finProdFinEquiv (u.val.2, t)⟩ = (f, t) := by
      simp only [inserted, Equiv.symm_apply_apply]
      rfl
    exact (congrArg w he.symm).trans
      (congrArg (read g m P s hz i w ∘ supply g m P s hz i (.inl ⟨e, j⟩)) eb.symm)

def matchMap (hz : 0 < z) :
    AtomMap g m P s hz i p v ((R).atom hz) (.inr (.inl ⟨e, j⟩)) where
  slot q _ := matchLinks g m P s i p v e j hv q
  size q _ := match_width g m P s i p v e j hv q
  value := match_weight g m P s i p v e j hv hz

end Subround
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

/-! # One checker row per incidence of an untouched wire -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Packing Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)

abbrev CheckRow (v : V × Cell h) :=
  {q : m.unpaired × Bool // (cond q.2 (dst q.1.val) (src q.1.val), ix q.1.val) = v}

theorem checks_eval {v : V × Cell h} {n : ℕ} (e : Fin n ≃ CheckRow g m v)
    (x : ∀ j : Fin n × Option (Fin P.b), Fin ((checks P z n).width j) → Bool)
    (L R U : m.unpaired × Fin (P.b * z) → Bool)
    (hd : ∀ j (t : Fin (P.b * z)), x (j, none) t = cond (e j).val.2 (R ((e j).val.1, t)) (L ((e j).val.1, t)))
    (hs : ∀ j b (t : Fin z), x (j, some b) t = U ((e j).val.1, finProdFinEquiv (b, t))) :
    (checks P z n).weight x =
      Spectral.Packet.checkAt F (fun r => (src r.1, ix r.1)) v L U *
      Spectral.Packet.checkAt F (fun r => (dst r.1, ix r.1)) v R U := by
  have he : (∀ (j : Fin n) (b : Fin P.b) (t : Fin z),
      x (j, none) (finProdFinEquiv (b, t)) = x (j, some b) t) ↔
      (∀ q : m.unpaired × Fin (P.b * z), (src q.1, ix q.1) = v → L q = U q) ∧
      (∀ q : m.unpaired × Fin (P.b * z), (dst q.1, ix q.1) = v → R q = U q) := by
    simp only [hd, hs]
    constructor
    · intro H
      have hall (j : CheckRow g m v) (t : Fin (P.b * z)) :
          cond j.val.2 (R (j.val.1, t)) (L (j.val.1, t)) = U (j.val.1, t) := by
        obtain ⟨j, rfl⟩ := e.surjective j
        obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective t
        exact H j b t
      exact ⟨fun q h => hall ⟨(q.1, false), h⟩ q.2, fun q h => hall ⟨(q.1, true), h⟩ q.2⟩
    · rintro ⟨hl, hr⟩ j b t
      obtain ⟨⟨q, s⟩, hq⟩ := e j
      cases s
      · exact hl _ hq
      · exact hr _ hq
  simp only [checks, Spectral.Packet.checkAt, he, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

variable {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)
  (o : V × Cell h) (hv : g.route m (g.layout m P i) o.1 o.2 = v)
  {n : ℕ} (e : Fin n ≃ CheckRow g m o)

def checkEdge (q : CheckRow g m o) (b : Fin P.b) : g.Supply m P i := .inr (q.val.1, b)

omit [Fintype E] in
theorem check_supply (q : CheckRow g m o) (b : Fin P.b) :
    let f := g.supplies m (checkEdge g m P i o q b)
    cond q.val.2 f.2 f.1 = .inr o := by
  rcases q with ⟨⟨q, _|_⟩, h⟩ <;> exact congrArg Sum.inr h

include hv in
theorem check_site (q : CheckRow g m o) (b : Fin P.b) :
    PortMap.supplySite g m P i (checkEdge g m P i o q b) q.val.2 = v := by
  rw [supply_at, check_supply]
  exact hv

include hv in
theorem check_demand (q : CheckRow g m o) :
    g.route m (g.layout m P i) (cond q.val.2 (dst q.val.1) (src q.val.1)) (ix q.val.1) = v :=
  (congrArg (fun t => g.route m (g.layout m P i) t.1 t.2) q.property).trans hv

def checkLinks : Fin n × Option (Fin P.b) → PortMap.Port g m P s i p v
  | (j, none) => PortMap.demand g m P s i p v (e j).val.1 (e j).val.2
      (check_demand g m P i v o hv (e j))
  | (j, some b) => PortMap.supply g m P s i p v (checkEdge g m P i o (e j) b) (e j).val.2
      (check_site g m P i v o hv (e j) b)

theorem check_width (q : Fin n × Option (Fin P.b)) :
    PortMap.width g m P s i p v (checkLinks g m P s i p v o hv e q) = (checks P z n).width q := by
  rcases q with ⟨j, _|b⟩
  · exact PortMap.width_demand g m P s i p v _ _ (check_demand g m P i v o hv (e j))
  · exact PortMap.width_supply g m P s i p v _ _ (check_site g m P i v o hv (e j) b)

theorem check_weight (hz : 0 < z) (w : Bit (cluster g m P s hz i) → Bool) :
    (checks P z n).weight (fun q t => w (PortMap.bit g m P s i p v hz
      (checkLinks g m P s i p v o hv e q) (t.cast (check_width g m P s i p v o hv e q).symm))) =
      factor (cluster g m P s hz i) (.inr (.inr o)) w := by
  rw [unpaired_factor]
  refine checks_eval g m P e _ _ _ _ ?_ ?_
  · intro j t
    have he := PortMap.address_demand_new g m P s i p v hz (e j).val.1 (e j).val.2
      (check_demand g m P i v o hv (e j)) t
    refine (congrArg w he.symm).trans ?_
    cases (e j).val.2 <;> rfl
  · intro j b t
    let f := checkEdge g m P i o (e j) b
    have he := PortMap.address_supply g m P s i p v hz f (e j).val.2
      (check_site g m P i v o hv (e j) b) t
    rw [check_supply] at he
    have eb : carry g m P i ((e j).val.1, finProdFinEquiv (b, t)) = (f, t) := by
      simp only [carry, Equiv.symm_apply_apply]
      rfl
    exact (congrArg w he.symm).trans
      (congrArg (read g m P s hz i w ∘ supply g m P s hz i (.inr o)) eb.symm)

def checkMap (hz : 0 < z) :
    AtomMap g m P s hz i p v (checks P z n) (.inr (.inr o)) where
  slot q _ := checkLinks g m P s i p v o hv e q
  size q _ := check_width g m P s i p v o hv e q
  value := check_weight g m P s i p v o hv e hz

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

/-! # Certifying a posting from its local records and visible span names -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a} {U : Scheme F}
  (A : Allocation P G g m i p q U) {out : U.format.obj} (l : A.Lengths out) (hz : 0 < z)

abbrev unitSeat (e : g.Survivors m P i) (t : Bool) := A.slot (.inr (e, t))

abbrev endHost (e : g.Survivors m P i) (t : Bool) :=
  (q.place (whereAt g m P G.units i p (.inr (e, t)))).1

private theorem site_end (e : g.Survivors m P i) (t : Bool) :
    (A.span (.inr (e, t))).1 =
      (A.host (endHost (p := p) (q := q) e t), A.block (q.place (g.ends' m P i e).1).2, 0) := by
  cases t
  · rfl
  · have eq := (q.core _ _ (g.contact_mem m G.cs G.sub G.edge (g.layout m P i) e.val)).1
    change (q.place (g.ends' m P i e).1).2 = (q.place (g.ends' m P i e).2).2 at eq
    rw [eq]
    rfl

/-- Conditions on decoded local patterns. No names of remote hosts
are needed by a station's tensor table. -/
structure Agrees : Prop where
  sample : ∀ v t, U.table out (A.vertex v) t =
    Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin l hz v)
  vacant : ∀ v ∉ Set.range A.vertex, ∀ t, U.table out v t = 1
  outside : ∀ j, U.peer out (A.span (.inl j)) = none
  idle : ∀ t ∉ Set.range A.span, U.peer out t = none
  dir : ∀ e t, U.direction out (A.span (.inr (e, t))) = t
  link : ∀ e t, let v := A.span (.inr (e, t))
    (U.pattern out v.1).peer v.1.2.2 v.2 =
      some (A.index (endHost (p := p) (q := q) e t) (endHost (p := p) (q := q) e (!t)),
        0, A.unitSeat e (!t))
  nav : ∀ (e : g.Survivors m P i) t, let v := endHost (p := p) (q := q) e t
    let w := endHost (p := p) (q := q) e (!t)
    (out (A.host v)).1 (A.index v w) = A.host w

variable (H : A.Agrees l hz)

def seating : U.Seating out (g.contract m P G.units hz i) where
  vertex := A.vertex
  pin := A.pin l hz
  cover v := by
    obtain ⟨j, he⟩ : v.1 ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := v.2.isLt
      omega
    exact ⟨_, congrArg Prod.fst he⟩
  sample := H.sample
  vacant := H.vacant

theorem end_pin (j : Face g m P i p) (b : Fin (visibleWidth g m P i p z j)) :
    let y := faceBits g m P G.units hz i p ⟨j, b⟩
    (A.seating l hz H).ends y = ⟨A.span j, b.cast (l.used j).symm⟩ := by
  let v := whereAt g m P G.units i p j
  let r : Visible g m P G.units i p v := ⟨j, rfl⟩
  let o := visibleBits g m P G.units hz i p v ⟨r, b⟩
  have he := visible_pin g m P G.units hz i p v ⟨r, b⟩
  change (g.contract m P G.units hz i).portEquiv ⟨v, o⟩ = faceBits g m P G.units hz i p ⟨j, b⟩ at he
  dsimp only
  rw [← he, Scheme.Seating.ends_at]
  change U.port out (A.vertex v) (A.pin l hz v o) = _
  rw [show A.pin l hz v o = _ from A.pin_at l hz v r b]
  rfl

include H in
theorem peer_end (e : g.Survivors m P i) (t : Bool) :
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
  rw [A.peer_end l hz H, Option.some.injEq] at h
  subst b
  rw [A.peer_end l hz H, Bool.not_not, l.used, l.used, H.dir, H.dir]
  exact ⟨rfl, rfl, by cases t <;> decide⟩

theorem exposed_pin (j : p.BorderBit) :
    let G' := g.contract m P G.units hz i
    (A.seating l hz H).ends (boundaryEnd G' (p.exteriorBits j)) =
      ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ :=
  A.end_pin l hz H (.inl j.1) j.2

theorem unit_pin (e : g.Survivors m P i) (b : Bool) (j : Fin z) :
    let e' := g.remaining m P G.units hz i (e, j)
    (A.seating l hz H).ends (cond b (.inr (.inr e')) (.inl (.inr e'))) =
      ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ :=
  A.end_pin l hz H (.inr (e, b)) j

private theorem exposed_none (j : slots x ⊕ slots y) :
    U.peer out ((A.seating l hz H).ends (boundaryEnd _ j)).1 = none := by
  obtain ⟨t, rfl⟩ := p.exteriorBits.surjective j
  rw [A.exposed_pin]
  exact H.outside t.1

def presentation : U.Presentation out (g.contract m P G.units hz i) where
  toSeating := A.seating l hz H
  proper := A.proper l hz H
  input t := A.exposed_none l hz H (.inl t)
  output t := A.exposed_none l hz H (.inr t)
  internal e := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (g.remaining m P G.units hz i).surjective e
    have hs := A.unit_pin l hz H a false j
    have ht := A.unit_pin l hz H a true j
    dsimp only [cond] at hs ht
    rw [hs, ht]
    exact ⟨A.peer_end l hz H a false, rfl⟩

variable (hle : Δ ≤ D)

private theorem unit_span (e : g.Survivors m P i) (b : Bool) :
    U.spanAt (HostNet.contracted q g m hz hle i) A.host A.block A.unitSeat e b = A.span (.inr (e, b)) := by
  refine Prod.ext ?_ rfl
  cases b
  · exact (A.site_end e false).symm
  · exact (A.site_end e true).symm

def posting : U.Posting out (HostNet.contracted q g m hz hle i) where
  toPresentation := A.presentation l hz H
  host := A.host
  block := A.block
  stub := A.unitSeat
  index := A.index
  vertex_eq _ := rfl
  ordered e b j := by
    change g.Survivors m P i at e
    let s := (A.seating l hz H).ends (Scheme.endBit (HostNet.contracted q g m hz hle i) e b j)
    have he : s = ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ := A.unit_pin l hz H e b j
    change s.1 = _ ∧ s.2.val = j.val
    rw [he]
    exact ⟨(A.unit_span hz hle e b).symm, rfl⟩
  length e t := (congrArg (U.width out) (A.unit_span hz hle e t)).trans (l.used _)
  dir e t := (congrArg (U.direction out) (A.unit_span hz hle e t)).trans (H.dir e t)
  link e t := by
    change g.Survivors m P i at e
    rw [unit_span]
    cases t
    · exact H.link e false
    · exact H.link e true

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end

/-! # Projected endpoints are covered by the common host lists -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)} {Δ D k : ℕ} {B' : ℝ}
  {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram} {q : G.Projection Δ D a}

theorem end_contact (e : g.Survivors m P i) (t : Bool) :
    endHost (p := p) (q := q) e (!t) ∈ q.C (endHost (p := p) (q := q) e t) := by
  have h := (q.core _ _ (g.contact_mem m G.cs G.sub G.edge (g.layout m P i) e.val)).2
  cases t
  · exact h
  · exact q.cs _ _ h

theorem end_nav {U : Scheme F} (A : Allocation P G g m i p q U) (nav : B U.m → B U.d → B U.m)
    (cover : ∀ v w, w ∈ q.C v → nav (A.host v) (A.index v w) = A.host w)
    (e : g.Survivors m P i) (t : Bool) :
    let v := endHost (p := p) (q := q) e t
    let w := endHost (p := p) (q := q) e (!t)
    nav (A.host v) (A.index v w) = A.host w :=
  cover _ _ (end_contact e t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end


