-- Prove2me | Definitions.hex_64.hex_dd.Def_SQChunk064b
-- name    : SQChunk064b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:56:29.483893+00:00
-- url     : https://prove2.me/theorems/64dde3ee-967a-573b-a395-f08b81f2ff45
-- title:
--   SQChunk064b
-- statement:
--   SQChunk064b is the next chunk in the square-exponent development, following the published SQChunk063b chunk. It continues the argument, importing only the published predecessor chunk.

import Definitions.hex_96.hex_c0.Def_SQChunk063b
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Routing.Control.Rig -/

/-!
# Fixed slots for core transports

A slot records the entire chart, a directed local edge, an end, a
copy number and a hop generator. Its chart word recovers the center
from the endpoint. This makes placement injective without using the
ambient size as part of the slot alphabet.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I]

abbrev Address (H : Finset G) (r : ℕ) := Σ b : Board H r, ↥b.1.2.edges
abbrev Socket (H : Finset G) (r R : ℕ) := Address H r × Bool × Fin R × ↥H

namespace Address
variable {H : Finset G} {r : ℕ} (e : Address H r)

def point (b : Bool) : e.1.Site := if b then e.2.val.2 else e.2.val.1

def word (b : Bool) : G := e.1.word (e.point b)

def test (x : Root G) (u : ↥H) : Prop :=
  x.see (u.val⁻¹ * e.word false) (e.word true) = true ∨
    x.see (u.val⁻¹ * e.word true) (e.word false) = true

def generator (hH : 1 ∈ H) (x : Root G) : ↥H :=
  if h : ∃ u, e.test x u then h.choose else ⟨1, hH⟩

theorem local_generator (hH : 1 ∈ H) : Root.Local (e.generator hH) := by
  have h (u : ↥H) : Root.Local (fun x => e.test x u) :=
    ((Root.local_see (u.val⁻¹ * e.word false) (e.word true)).pair
      (Root.local_see (u.val⁻¹ * e.word true) (e.word false))).map
        (fun p => p.1 = true ∨ p.2 = true)
  apply (Root.local_pi h).of_eq
  intro x y he
  unfold generator
  rw [he]

end Address

namespace Socket
variable {H : Finset G} {r R : ℕ}

def peer (a : Socket H r R) : Socket H r R := (a.1, !a.2.1, a.2.2)
def word (a : Socket H r R) : G := a.1.word a.2.1
def hop (a : Socket H r R) := a.peer.word * a.word⁻¹

@[simp] theorem peer_peer (a : Socket H r R) : a.peer.peer = a := by simp [peer]

end Socket

variable (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r) {R : ℕ}

def address (e : (market (I := I) H hH r g hg).Edge) : Address H r :=
  ⟨board H hH r g hg e.1, e.2⟩

def attach (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R) :
    I × Socket H r R :=
  let a := address H hH r g hg e
  (a.word b • e.1, a, b, j, a.generator hH ⟨I, e.1⟩)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Injectivity and range of the core slot placement -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I]
    (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r) {R : ℕ}
    (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R)

theorem attach_owner :
    (attach H hH r g hg e b j).1 =
      if b then (market H hH r g hg).name e.1 e.2.val.2
      else (market H hH r g hg).name e.1 e.2.val.1 := by
  cases b <;> rfl

theorem attach_center :
    ((attach H hH r g hg e b j).2.word)⁻¹ • (attach H hH r g hg e b j).1 = e.1 :=
  inv_smul_smul _ _

theorem attach_peer :
    let t := attach H hH r g hg e b j
    attach H hH r g hg e (!b) j = (t.2.hop • t.1, t.2.peer) := by
  simp only [attach, Socket.hop, Socket.word, Socket.peer, mul_smul, inv_smul_smul]

theorem attach_inj (f : (market (I := I) H hH r g hg).Edge) (c : Bool) (k : Fin R)
    (he : attach H hH r g hg e b j = attach H hH r g hg f c k) :
    e = f ∧ b = c ∧ j = k := by
  have hc := attach_center H hH r g hg e b j
  rw [he, attach_center] at hc
  have ha := congrArg (fun i => i.2.1) he
  refine ⟨?_, congrArg (fun i => i.2.2.1) he, congrArg (fun i => i.2.2.2.1) he⟩
  rcases e with ⟨a, u⟩
  rcases f with ⟨a', u'⟩
  change a' = a at hc
  subst a'
  exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj ha).2)

theorem attach_link :
    let x := attach H hH r g hg e b j
    let y := attach H hH r g hg e (!b) j
    (x.2.2.2.2 : G) • x.1 = y.1 ∨ (x.2.2.2.2 : G) • y.1 = x.1 := by
  let q := address H hH r g hg e
  let c : Root G := ⟨I, e.1⟩
  have he : ∃ u, q.test c u :=
    ((Board.valid_choose H r hH g hg c).2.2.2.2 _ _).mp e.2.property
  have hu : q.test c (q.generator hH c) := by
    unfold Address.generator
    rw [dif_pos he]
    exact he.choose_spec
  simp only [Address.test, Root.see, Root.label, decide_eq_true_eq, mul_smul, inv_smul_eq_iff] at hu
  cases b
  · exact hu.symm.imp Eq.symm Eq.symm
  · exact hu.imp Eq.symm Eq.symm

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Programming a fixed socket by inspecting its center -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Socket
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I] {H : Finset G} {r R q : ℕ}
  (s : Socket H r R) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)
  (cnt : Decor G q → Address H r → ℕ)

def enabled (x : Decor G q) : Bool :=
  let y := x.shift s.word⁻¹
  decide (Board.choose H r hH g hg y.toRoot = s.1.1 ∧
    s.1.generator hH y.toRoot = s.2.2.2 ∧ s.2.2.1.val < cnt y s.1)

theorem local_enabled (hc : Decor.Local cnt) : Decor.Local (s.enabled hH g hg cnt) := by
  have hd := (Board.local_choose H r hH g hg).pair (s.1.local_generator hH)
  have hl := ((Decor.local_root hd).pair hc).map
    (fun p => decide (p.1.1 = s.1.1 ∧ p.1.2 = s.2.2.2 ∧ s.2.2.1.val < p.2 s.1))
  exact hl.shift s.word⁻¹

variable (mark : I → Fin (2 ^ q))

theorem enabled_at (i : I) :
    s.enabled hH g hg cnt ⟨⟨I, i⟩, mark⟩ = true ↔
      let c := s.word⁻¹ • i
      board H hH r g hg c = s.1.1 ∧ s.1.generator hH ⟨I, c⟩ = s.2.2.2 ∧
        s.2.2.1.val < cnt ⟨⟨I, c⟩, mark⟩ s.1 := by
  simp only [enabled, decide_eq_true_eq]
  rfl

theorem enabled_attach (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R) :
    let a := attach H hH r g hg e b j
    a.2.enabled hH g hg cnt ⟨⟨I, a.1⟩, mark⟩ = true ↔
      j.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e) := by
  dsimp only
  rw [enabled_at, attach_center]
  simp only [attach, address, true_and]

private theorem exists_edge (c : I) (hb : board H hH r g hg c = s.1.1) :
    ∃ e : (market (I := I) H hH r g hg).Edge, e.1 = c ∧ address H hH r g hg e = s.1 := by
  rcases s with ⟨⟨a, e⟩, b, j, u⟩
  change board H hH r g hg c = a at hb
  subst a
  exact ⟨⟨c, e⟩, rfl, rfl⟩

theorem of_enabled {i : I} (he : s.enabled hH g hg cnt ⟨⟨I, i⟩, mark⟩ = true) :
    ∃ e : (market (I := I) H hH r g hg).Edge,
      attach H hH r g hg e s.2.1 s.2.2.1 = (i, s) ∧
        s.2.2.1.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e) := by
  obtain ⟨hb, hgen, hcount⟩ := (s.enabled_at hH g hg cnt mark i).mp he
  obtain ⟨e, hc, ha⟩ := exists_edge s hH g hg _ hb
  refine ⟨e, ?_, by rwa [hc, ha]⟩
  simp only [attach, ha, hc, hgen]
  exact Prod.ext (smul_inv_smul _ i) rfl

end OAI.LinearAlgebra.MatrixExponent.Routing.Socket
end

/-!
# Encoding sockets by a fixed number of bits

The command names the generator word by the physical index of its
own slot. A separate finite list of actions resolves these words into
the addresses of the opposite endpoints.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise
open Coloring

variable {G I : Type} [Group G] [MulAction G I] {H : Finset G} {r R p q : ℕ}

abbrev Bank (H : Finset G) (r R p : ℕ) := Socket H r R ↪ B p

namespace Bank
variable (bank : Bank H r R p)

def read (i : B p) : Option (Socket H r R) :=
  if h : ∃ s, bank s = i then some h.choose else none

@[simp] theorem read_slot (s : Socket H r R) : bank.read (bank s) = some s := by
  have h : ∃ t, bank t = bank s := ⟨s, rfl⟩
  rw [read, dif_pos h, bank.injective h.choose_spec]

theorem of_read {i : B p} {s : Socket H r R} (he : bank.read i = some s) : bank s = i := by
  unfold read at he
  split at he
  · rename_i h
    rw [← Option.some.inj he]
    exact h.choose_spec
  · cases he

def hop (j : B p) : G := (bank.read j).elim 1 Socket.hop

def generator (hH : 1 ∈ H) (j : B p) : ↥H :=
  (bank.read j).elim ⟨1, hH⟩ (fun s => s.2.2.2)

variable (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r) (cnt : Decor G q → Address H r → ℕ)

def program (x : Decor G q) (j : B p) : Bool × Bool × B p × B p :=
  match bank.read j with
  | none => (false, false, j, j)
  | some s => (s.enabled hH g hg cnt x, s.2.1, j, bank s.peer)

theorem program_local (hc : Decor.Local cnt) : Decor.Local (bank.program hH g hg cnt) := by
  apply Decor.local_pi
  intro j
  unfold program
  cases bank.read j with
  | none => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | some s =>
    exact (s.local_enabled hH g hg cnt hc).map (fun b => (b, s.2.1, j, bank s.peer))

def orders (mark : I → B q) (a : I × B p) : Bool × Bool × I × B p :=
  let k := bank.program hH g hg cnt ⟨⟨I, a.1⟩, mark⟩ a.2
  (k.1, k.2.1, bank.hop k.2.2.1 • a.1, k.2.2.2)

def pin (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R) : I × B p :=
  Prod.map id bank (attach H hH r g hg e b j)

theorem orders_pin (mark : I → B q) (e : (market (I := I) H hH r g hg).Edge)
    (b : Bool) (j : Fin R) (hj : j.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e)) :
    bank.orders hH g hg cnt mark (bank.pin hH g hg e b j) =
      (true, b, bank.pin hH g hg e (!b) j) := by
  have he := (Socket.enabled_attach hH g hg cnt mark e b j).mpr hj
  simp only [orders, pin, Prod.map, id_eq, program, read_slot, hop, Option.elim_some, he]
  rw [attach_peer H hH r g hg e b j]
  rfl

theorem covered (mark : I → B q) (i : I × B p)
    (hi : (bank.orders hH g hg cnt mark i).1 = true) :
    ∃ (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R),
      bank.pin hH g hg e b j = i ∧ j.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e) := by
  rcases i with ⟨i, k⟩
  simp only [orders, program] at hi
  cases hr : bank.read k with
  | none => simp [hr] at hi
  | some s =>
    simp only [hr] at hi
    obtain ⟨e, he, hj⟩ := s.of_enabled hH g hg cnt mark hi
    exact ⟨e, s.2.1, s.2.2.1, by simp [pin, he, bank.of_read hr], hj⟩

end Bank
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# From counted edges to transport commands

Every copy has its own two slots. The two chart words give opposite
orders even for a loop or parallel copies. Only a hop generator of the
fixed menu is needed to prove the two slots share a transport group.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Bank
open Coloring Transport
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I] {H : Finset G} {r R p q h : ℕ}
  (bank : Bank H r R p) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)

def endpoints (m : (market (I := I) H hH r g hg).Edge → ℕ) (hr : ∀ e, m e ≤ R) :
    Protocol.End m ↪ I × B p where
  toFun a := bank.pin hH g hg a.1.1 a.2 (a.1.2.castLE (hr _))
  inj' := by
    rintro ⟨⟨e, j⟩, b⟩ ⟨⟨f, k⟩, c⟩ he
    have hx := congrArg Prod.fst he
    have hh : attach H hH r g hg e b (j.castLE (hr e)) =
        attach H hH r g hg f c (k.castLE (hr f)) :=
      Prod.ext hx (bank.injective (congrArg Prod.snd he))
    obtain ⟨rfl, rfl, eq⟩ := attach_inj H hH r g hg e b _ f c _ hh
    have hk : j = k := Fin.ext (congrArg (fun x : Fin R => x.val) eq)
    subst k
    rfl

variable [MulAction G (Site h)] (cnt : Decor G q → Address H r → ℕ)
    (mark : Site h → B q) (m : (market (I := Site h) H hH r g hg).Edge → ℕ)

def placement (hr : ∀ e, m e ≤ R)
    (hc : ∀ e, cnt ⟨⟨Site h, e.1⟩, mark⟩ (address H hH r g hg e) = m e)
    (group : Port h p → ℕ)
    (same : ∀ x y i j, bank.generator hH i = bank.generator hH j →
      (bank.generator hH i).val • x = y → group (x, i) = group (y, j))
    (a : Orders h p) (ha : a = bank.orders hH g hg cnt mark) :
    Protocol.Placement
      (fun e => (market H hH r g hg).name e.1 e.2.val.1)
      (fun e => (market H hH r g hg).name e.1 e.2.val.2) m group a where
  embed := bank.endpoints hH g hg m hr
  owner i := attach_owner H hH r g hg _ _ (i.1.2.castLE (hr _))
  cmd i := by
    rw [ha]
    apply bank.orders_pin
    rw [hc]
    exact i.1.2.isLt
  cover i hi := by
    rw [ha] at hi
    obtain ⟨e, b, j, he, hj⟩ := bank.covered hH g hg cnt mark i (Finset.mem_filter.mp hi).2
    rw [hc] at hj
    exact ⟨⟨⟨e, ⟨j.val, hj⟩⟩, b⟩, he⟩
  group i := by
    let j := i.1.2.castLE (hr i.1.1)
    let x := attach H hH r g hg i.1.1 i.2 j
    let y := attach H hH r g hg i.1.1 (!i.2) j
    have hgen (k : Socket H r R) : bank.generator hH (bank k) = k.2.2.2 := by
      simp [generator]
    have he : bank.generator hH (bank x.2) = bank.generator hH (bank y.2) := by
      rw [hgen, hgen]; rfl
    change group (y.1, bank y.2) = group (x.1, bank x.2)
    rcases attach_link H hH r g hg i.1.1 i.2 j with h | h
    · exact (same _ _ _ _ he (by rw [hgen]; exact h)).symm
    · exact same _ _ _ _ he.symm (by rw [hgen]; exact h)

end OAI.LinearAlgebra.MatrixExponent.Routing.Bank
end

/-!
# Finite selectors and local verification

A selector contains one bounded transcript per center. A local test
checks all rounds at once using the neighbor transcripts. As the
encoding is injective, inactive and spare symbols have no multiplicity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (a : Atlas N A M ρ) (m R : ℕ)

namespace Atlas

abbrev Film (k : ℕ) := Σ s : Shape N, a.Timeline m R s k

instance (k : ℕ) : Fintype (a.Film m R k) := Fintype.ofFinite _

def frame {k : ℕ} (x : a.Film m R (k + 1)) : Σ s : Shape N, a.Cell m R s :=
  ⟨x.1, x.2.1, x.2.2.1, a.start m R _ _ x.2.2.2⟩

def tail {k : ℕ} (x : a.Film m R (k + 1)) : a.Film m R k := ⟨x.1, x.2.2.2⟩

def Watch (t μ d : ℕ) (v : Mask N t A) :
    (k : ℕ) → a.Film m R k → (Fin (2 ^ t) → a.Film m R k) → Prop
  | 0, _, _ => True
  | k + 1, x, y =>
    a.test m t R μ d (a.frame m R x, v) (fun j => (a.frame m R (y j), v)) ∧
      Watch t μ d v k (a.tail m R x) (fun j => a.tail m R (y j))

abbrev bits (k : ℕ) := Fintype.card (a.Film m R k)
abbrev Symbol (k : ℕ) := Fin (2 ^ a.bits m R k)

def write {k : ℕ} : a.Film m R k ↪ a.Symbol m R k := Coloring.encode _

def Accept (t μ d k : ℕ) (s : Shape N) (v : Mask N t A)
    (x : a.Symbol m R k) (y : Fin (2 ^ t) → a.Symbol m R k) : Prop :=
  ∃ (u : a.Timeline m R s k) (w : Fin (2 ^ t) → a.Film m R k),
    a.write m R ⟨s, u⟩ = x ∧ (∀ j, a.write m R (w j) = y j) ∧
      (∀ j, (a.start m R s k u j).val = 0) ∧ a.Watch m R t μ d v k ⟨s, u⟩ w

end Atlas

namespace Market
variable (b : Market I N) {t : ℕ} (g : b.Ports t) (μ d : ℕ)

def film {k : ℕ} (x : b.Logset a m R k) (i : I) : a.Film m R k := ⟨_, x i⟩

theorem watch_iff (k : ℕ) (x : b.Logset a m R k) :
    (∀ i, a.Watch m R t μ d (b.mask A g i) k (b.film a m R x i)
      (fun j => b.film a m R x (g.addr j i))) ↔ b.checkedLog a μ d m R k x := by
  induction k with
  | zero => simp [Atlas.Watch, checkedLog]
  | succ k ih =>
    let y (i : I) := (x i).2.2
    let c (i : I) : a.Cell m R (b.code i) := ((x i).1, (x i).2.1, a.start m R _ _ (y i))
    simp only [Atlas.Watch, checkedLog, forall_and]
    exact and_congr (b.checked a g c μ d) (ih y)

def selector (k : ℕ) (u : b.Path a μ d m k 0) : I → a.Symbol m R k :=
  a.write m R ∘ b.film a m R (b.encodeLog a μ d m R k 0 u)

theorem selector_injective (k : ℕ) : Function.Injective (b.selector a m R μ d k) := by
  intro u v h
  apply b.encodeLog_injective a μ d m R k 0
  exact funext fun i => eq_of_heq (Sigma.mk.inj ((a.write m R).injective (congrFun h i))).2

def Legal (k : ℕ) (z : I → a.Symbol m R k) :=
  ∀ i, a.Accept m R t μ d k (b.code i) (b.mask A g i) (z i) (fun j => z (g.addr j i))

variable [Nonempty S] (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M) (k : ℕ)
  (hk : k * rateBound a m ≤ R)

include room hm hd hk in
theorem legal_iff (z : I → a.Symbol m R k) :
    b.Legal a m R g μ d k z ↔ ∃ u, b.selector a m R μ d k u = z := by
  have hbound : ∀ i : b.Request A, (0 : ℕ) + k * rateBound a m ≤ R := fun _ => by
    rw [zero_add]
    exact hk
  have h := b.encodeLog_spec a μ d m R room hm hd k 0 hbound
  constructor
  · intro hz
    choose x y hx hy h₀ hvalid using hz
    have he (i) : y i = fun j => b.film a m R x (g.addr j i) :=
      funext fun j => (a.write m R).injective ((hy i j).trans (hx _).symm)
    have hv : b.checkedLog a μ d m R k x := (b.watch_iff a m R g μ d k x).mp fun i => by
      rw [← he]
      exact hvalid i
    obtain ⟨u, hu⟩ := (h x).mp ⟨funext fun i => funext (h₀ i), hv⟩
    exact ⟨u, by unfold selector; rw [hu]; exact funext hx⟩
  · rintro ⟨u, rfl⟩
    let x := b.encodeLog a μ d m R k 0 u
    obtain ⟨h₀, hv⟩ := (h x).mpr ⟨u, rfl⟩
    exact fun i => ⟨x i, fun j => b.film a m R x (g.addr j i), rfl, fun _ => rfl,
      fun j => congrFun (congrFun h₀ i) j, (b.watch_iff a m R g μ d k x).mpr hv i⟩

def branches : b.Path a μ d m k 0 ≃ {z // b.Legal a m R g μ d k z} := by
  have h := b.legal_iff a m R g μ d room hm hd k hk
  exact Equiv.ofBijective (fun u => ⟨_, (h _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ e => b.selector_injective a m R μ d k (congrArg Subtype.val e),
      fun z => let ⟨u, hu⟩ := (h _).mp z.property; ⟨u, Subtype.ext hu⟩⟩

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local replay of the number of wires at an edge

The edge belongs to a single center. At termination only requests
whose designated depot is there can contribute to its width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N t M : ℕ} {ρ : ℝ} (A : Finset (Tensor K S))

namespace Market
variable (b : Market I N) (g : b.Ports t) (d M : ℕ)

def here (i : I) (x : (b.code i).Req A) : Bool :=
  decide (b.depot A g (b.request A i x) = ⟨i, x⟩)

omit [Nonempty S] [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_inj (i : I) : Function.Injective (b.request A i) :=
  fun x y h => Sum.inl.inj (b.assign_injective A i (a₁ := .inl x) (a₂ := .inl y) (congrArg Sum.inl h))

theorem tally_here (i : I) (x : (b.code i).Req A) (e : (b.shape i).edges) :
    b.tally A d M g (b.request A i x) ⟨i, e⟩ =
      if b.here A g i x then (b.code i).route A d M x e else 0 := by
  by_cases h : b.depot A g (b.request A i x) = ⟨i, x⟩
  · rw [tally, h, if_pos (show b.here A g i x = true from decide_eq_true h)]
    exact Stock.collect_inj (g := fun e => (⟨i, e⟩ : b.Edge))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) _ _
  · rw [if_neg (show b.here A g i x ≠ true from fun he => h (of_decide_eq_true he))]
    by_contra! hz
    have hi := Protocol.tally_origin A d M b g _ _ hz
    have hu := (b.depot_spec A g (b.request A i x)).1
    generalize b.depot A g (b.request A i x) = u at hi hu h
    rcases u with ⟨j, y⟩
    change j = i at hi
    subst j
    exact h (congrArg (fun v => (⟨i, v⟩ : b.Source A)) (b.request_inj A i hu))

theorem tally_at (z : b.Request A → ℕ) (i : I) (e : (b.shape i).edges) :
    (∑ x, b.tally A d M g x ⟨i, e⟩ * z x) =
      ∑ x, (if b.here A g i x then (b.code i).route A d M x e else 0) * b.localStock A z i x := by
  let U := univ.image (b.request A i)
  have zero (x : b.Request A) (hx : x ∉ U) : b.tally A d M g x ⟨i, e⟩ = 0 := by
    by_contra hz
    have hi := Protocol.tally_origin A d M b g _ _ hz
    have hu := (b.depot_spec A g x).1
    generalize b.depot A g x = u at hi hu
    rcases u with ⟨j, v⟩
    change j = i at hi
    subst j
    exact hx (mem_image.mpr ⟨v, mem_univ _, hu⟩)
  rw [← sum_subset (subset_univ U) (fun x _ hx => by rw [zero x hx, zero_mul])]
  rw [show U = univ.image (b.request A i) from rfl, sum_image (b.request_inj A i).injOn]
  exact sum_congr rfl fun x _ => congrArg (· * z (b.request A i x)) (b.tally_here A g d M i x e)

end Market
variable {A} (a : Atlas N A M ρ) (μ d m R : ℕ)

def Atlas.edgeCount (s : Shape N) (owner : s.Req A → Bool) (e : s.2.edges) :
    (k : ℕ) → a.Timeline m R s k → ℕ
  | 0, x => ∑ j, (if owner j then s.route A d M j e else 0) * (x.down j).val
  | k + 1, x => a.changeAt s m x.2.1 true (.inr e) + edgeCount s owner e k x.2.2

namespace Market
variable (b : Market I N) (g : b.Ports t)

omit [Fintype I] [Nonempty S] [DecidableEq S] in
private theorem read_core {E J : Type} [Fintype J] [DecidableEq J] [DecidableEq E]
    {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (f : J → I ⊕ E) (hf : Function.Injective f) (U : Finset J) (j : J) (e : E)
    (he : f j = .inr e) (u : (q.flex f U m).choice) :
    (q.flex f U m).core u e =
      q.output U (m + Fintype.card q.move.letter) u.val j := by
  change Stock.collect f _ (.inr e) = _
  rw [← he, Stock.collect_inj hf]

omit [Nonempty S] in
theorem step_count (p : b.Request A → ℝ) (i : I) (e : (b.shape i).edges)
    (u : (b.policy a p m).choice) :
    (b.policy a p m).core u ⟨i, e⟩ = a.changeAt (b.code i) m (b.record a p m u i) true (.inr e) := by
  let F (j : b.active a p) := (b.localMove a p m j).core (u j) ⟨i, e⟩
  change (∑ j, F j) = _
  have he (j : b.active a p) (hj : j.val ≠ i) : F j = 0 := by
    by_contra hn
    exact hj (b.core_owner a p m j (u j) _ hn)
  by_cases hi : i ∈ b.active a p
  · let j : b.active a p := ⟨i, hi⟩
    rw [Fintype.sum_eq_single j (fun k hk => he k fun h => hk (Subtype.ext h))]
    have hh := b.record_active a p m u j
    change b.record a p m u i = _ at hh
    rw [hh]
    let q := b.moveAt a p j
    refine (read_core m q (b.assign A i) (b.assign_injective A i) ((b.shape i).links A)
      (.inr e) ⟨i, e⟩ rfl (u j)).trans ?_
    congr
  · rw [sum_eq_zero (fun j _ => he j fun h => hi (h ▸ j.property))]
    rw [show b.record a p m u i = none from dif_neg hi]
    rfl

theorem edge_count (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (k : ℕ) (z : b.Request A → ℕ) (hz : ∀ i, z i + k * rateBound a m ≤ R)
    (u : b.Path a μ d m k z) (i : I) (e : (b.shape i).edges) :
    Protocol.edges (b.payload A) (b.decision a μ d m) (b.tally A d M g) k z u ⟨i, e⟩ =
      a.edgeCount d m R (b.code i) (b.here A g i) e k (b.encodeLog a μ d m R k z u i) := by
  induction k generalizing z with
  | zero =>
    refine (b.tally_at A g d M z i e).trans ?_
    refine sum_congr rfl fun j _ => congrArg _ (min_eq_left ?_).symm
    exact (Nat.le_add_right _ _).trans (hz (b.request A i j))
  | succ k ih =>
    have hb (x) : b.after a μ d m z u.1 x + k * rateBound a m ≤ R := by
      have h := b.after_bound a μ d m room hm hd z u.1 x
      have hh := hz x
      rw [Nat.succ_mul] at hh
      unfold rateBound at hh ⊢
      omega
    exact congrArg₂ (· + ·) (b.step_count a m (b.stockPrice (M := M) μ d z) i e u.1)
      (ih _ hb u.2)

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A local guard for each selector

On a group action, all these guards pass precisely for those
selectors representing a branch of the scheduled protocol.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open scoped Classical Pointwise

variable {K G J : Type} [Field K] [Group G] {U : J → Subgroup G} {g : G}
  (p : Parameters K U g)

/-- Positive scale and bounded stock fit every branch simultaneously. -/
structure Clock where
  height : ℕ
  μ : ℕ
  width : ℕ
  room : p.offers.Room (2 ^ height)
  wide : 4 ≤ width
  runs : ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
    let b := p.balls I
    Runs (b.payload p.table) (b.cap p.table p.path p.limit)
      (b.decision p.offers μ p.path (2 ^ height)) (1203 * Fintype.card I * width) width 0 0

theorem has_clock : Nonempty p.Clock := by
  let _ : Nonempty p.sites := ⟨⟨1, p.start⟩⟩
  obtain ⟨h, μ, W, hm, _, hw, h⟩ := p.offers.schedule (p.path_pos.trans_le p.pay) p.pos
  exact ⟨⟨_, μ, W, hm, hw, fun I _ _ _ => h I (p.balls I) _ p.pay (p.frequent I)⟩⟩

variable {p} (c : p.Clock)
namespace Clock

abbrev batch := 2 ^ c.height
abbrev bound := c.width * Market.rateBound p.offers c.batch
abbrev bits := p.offers.bits c.batch c.bound c.width
abbrev Input := Decor G c.bits

variable {t : ℕ} (w : Fin (2 ^ t) → G)

def guard (x : c.Input) : Bool :=
  decide (p.offers.Accept c.batch c.bound t c.μ p.path c.width
    (Board.choose p.core p.radius p.unit g p.reach x.toRoot).1
    (observations p.table p.core p.radius p.unit g p.reach w x.toRoot)
    (x.mark (x.label 1)) (fun j => x.mark (x.label (w j))))

theorem guard_local : Decor.Local (c.guard w) := by
  have ha := Board.local_choose p.core p.radius p.unit g p.reach
  have hb := local_observations p.table p.core p.radius p.unit g p.reach w
  have hm : Decor.Local (fun x : c.Input => fun j => x.mark (x.label (w j))) :=
    Decor.local_pi fun j => Decor.local_mark _
  exact ((Decor.local_root (ha.pair hb)).pair ((Decor.local_mark 1).pair hm)).map fun y =>
    decide (p.offers.Accept c.batch c.bound t c.μ p.path c.width y.1.1.1 y.1.2 y.2.1 y.2.2)

variable (hw : Set.range w = offsets p.core p.radius)
  {I : Type} [Fintype I] [MulAction G I] (z : I → Fin (2 ^ c.bits))

abbrev path (I : Type) [Fintype I] [MulAction G I] :=
  (p.balls I).Path p.offers c.μ p.path c.batch c.width 0

def selector (u : c.path I) : I → Fin (2 ^ c.bits) :=
  (p.balls I).selector p.offers c.batch c.bound c.μ p.path c.width u

include hw in
theorem guard_iff :
    (∀ i, c.guard w ⟨⟨I, i⟩, z⟩ = true) ↔ ∃! u : c.path I, c.selector u = z := by
  let _ : Nonempty p.sites := ⟨⟨1, p.start⟩⟩
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  have he (i) := observations_eq p.table p.core p.radius p.unit g p.reach w hw (i : I)
  have h : (∀ i, c.guard w ⟨⟨I, i⟩, z⟩ = true) ↔
      b.Legal p.offers c.batch c.bound a c.μ p.path c.width z := by
    unfold guard
    simp only [decide_eq_true_eq, he, Root.label, one_smul]
    rfl
  rw [h, b.legal_iff p.offers c.batch c.bound a c.μ p.path c.room
    (p.path_pos.trans_le p.pay) p.pay _ le_rfl]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu, fun _ he =>
    b.selector_injective p.offers c.batch c.bound c.μ p.path c.width (he.trans hu.symm)⟩,
    fun h => h.exists⟩

end Clock
end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

/-! # A finite local test for the designated depot -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {G K S : Type} [Group G] [Field K] [Fintype S] [Nonempty S]
  (A : Finset (Tensor K S)) (H : Finset G) (r : ℕ) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)
  {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))

def owns (x : Root G) (u : Key (H ^ r).card A) : Bool :=
  decide (∀ j v, observations A H r hH g hg w x j u v = true →
    keys H r w A hH g hg x j₀ u ≤ keys H r w A hH g hg x j u)

theorem owns_local : Root.Local (owns A H r hH g hg w j₀) :=
  ((local_observations A H r hH g hg w).pair (local_keys H r w A hH g hg)).map
    fun p u => decide (∀ j v, p.1 j u v = true → p.2 j₀ u ≤ p.2 j u)

variable {I : Type} [MulAction G I] [Fintype I] [DecidableEq I]
  (hw : Set.range w = offsets H r) (h₀ : w j₀ = 1)

include h₀ in
theorem owns_here (i : I) (u : ((market H hH r g hg).code i).Req A) :
    let b := market H hH r g hg
    owns A H r hH g hg w j₀ ⟨I, i⟩ ⟨b.code i, u⟩ =
      b.here A (marketPorts H r hH g hg w hw) i u := by
  let b := market (I := I) H hH r g hg
  let P := marketPorts (I := I) H r hH g hg w hw
  let x := b.home A (b.request A i u)
  apply Bool.eq_iff_iff.mpr
  simp only [owns, Market.here, decide_eq_true_eq]
  rw [observations_eq A H r hH g hg w hw i]
  simp only [keys_eq H r w A hH g hg hw, h₀, one_smul]
  change (∀ j v, b.mask A P i j ⟨_, u⟩ v = true → P.key x i ≤ P.key x (P.addr j i)) ↔
    b.depot A P (b.requestOf A ⟨i, u⟩) = ⟨i, u⟩
  rw [b.depot_iff]
  constructor
  · intro h j hj v hv
    change j ∈ b.neighbors i at hj
    rw [← P.image] at hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    exact h _ ⟨_, v⟩ ((b.mask_test A P i l u v).mpr ⟨hl, hv.symm⟩)
  · intro h j v hv
    rw [Market.mask, decide_eq_true_eq] at hv
    obtain ⟨hj, a, c, he, _, hreq⟩ := hv
    have he' : u = a := eq_of_heq (Sigma.mk.inj he).2
    subst a
    exact h _ (b.overlap_neighbor A _ _ _ _ hreq) c hreq.symm

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Programming edge widths from the bounded transcript
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open scoped Classical Pointwise

variable {K G J : Type} [Field K] [Group G] {U : J → Subgroup G} {g : G}
  {p : Parameters K U g}

instance inhabitedSites : Nonempty p.sites := ⟨⟨1, p.start⟩⟩

namespace Clock

variable (c : p.Clock)
abbrev Spot := Address p.core p.radius
abbrev Index := Key (p.core ^ p.radius).card p.table

def read (v : Fin (2 ^ c.bits)) (here : Index (p := p) → Bool) (e : Spot (p := p)) : ℕ :=
  if h : ∃ x, p.offers.write c.batch c.bound ⟨e.1.1, x⟩ = v then
    p.offers.edgeCount p.path c.batch c.bound e.1.1 (fun u => here ⟨_, u⟩) e.2 c.width h.choose
  else 0

theorem read_eq (here : Index (p := p) → Bool) (e : Spot (p := p))
    (u : p.offers.Timeline c.batch c.bound e.1.1 c.width) :
    c.read (p.offers.write c.batch c.bound ⟨e.1.1, u⟩) here e =
      p.offers.edgeCount p.path c.batch c.bound e.1.1 (fun j => here ⟨_, j⟩) e.2 c.width u := by
  have h : ∃ x, p.offers.write c.batch c.bound ⟨e.1.1, x⟩ = p.offers.write c.batch c.bound ⟨e.1.1, u⟩ :=
    ⟨u, rfl⟩
  have he := (p.offers.write c.batch c.bound).injective h.choose_spec
  rw [read, dif_pos h, eq_of_heq (Sigma.mk.inj he).2]

variable {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))

def count (x : c.Input) := c.read (x.mark (x.label 1))
  (owns p.table p.core p.radius p.unit g p.reach w j₀ x.toRoot)

theorem count_local : Decor.Local (c.count w j₀) :=
  ((Decor.local_mark 1).pair (Decor.local_root
    (owns_local p.table p.core p.radius p.unit g p.reach w j₀))).map (fun x => c.read x.1 x.2)

theorem count_bound : ∃ B : ℕ, ∀ x e, c.count w j₀ x e ≤ B := by
  let T := Fin (2 ^ c.bits) × (Index (p := p) → Bool) × Spot (p := p)
  let _ : Fintype T := Fintype.ofFinite _
  let f (v : T) := c.read v.1 v.2.1 v.2.2
  refine ⟨Finset.univ.sup f, fun x e => ?_⟩
  exact Finset.le_sup (f := f) (Finset.mem_univ (x.mark (x.label 1),
    owns p.table p.core p.radius p.unit g p.reach w j₀ x.toRoot, e))

variable (hw : Set.range w = offsets p.core p.radius) (h₀ : w j₀ = 1)
  {I : Type} [Fintype I] [MulAction G I]

def widthAt (u : c.path I) : (p.balls I).Edge → ℕ :=
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  Protocol.edges (b.payload p.table) (b.decision p.offers c.μ p.path c.batch)
    (b.tally p.table p.path p.limit a) c.width 0 u

include h₀ in
theorem count_branch (u : c.path I) (e : (p.balls I).Edge) :
    c.count w j₀ ⟨⟨I, e.1⟩, c.selector u⟩ (address p.core p.unit p.radius g p.reach e) =
      c.widthAt w hw u e := by
  rcases e with ⟨i, e⟩
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  let v := b.encodeLog p.offers c.μ p.path c.batch c.bound c.width 0 u i
  let here := owns p.table p.core p.radius p.unit g p.reach w j₀ ⟨I, i⟩
  let o := address p.core p.unit p.radius g p.reach (⟨i, e⟩ : b.Edge)
  have he : (fun j => here ⟨b.code i, j⟩) = b.here p.table a i :=
    funext fun j => owns_here _ _ _ _ _ _ w j₀ hw h₀ i j
  simp only [count, Root.label, one_smul]
  refine (c.read_eq here o v).trans ?_
  change p.offers.edgeCount _ _ _ (b.code i) (fun j => here ⟨b.code i, j⟩) e _ v = _
  rw [he]
  exact (b.edge_count p.offers c.μ p.path c.batch c.bound a c.room
    (p.path_pos.trans_le p.pay) p.pay _ _ (fun _ => by simp [bound]) u i e).symm

theorem width_total [Nonempty I] (u : c.path I) :
    (∑ e, c.widthAt w hw u e) ≤ 1203 * Fintype.card I * c.width := by
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  have h := Protocol.edges_cost (b.payload p.table) (b.decision p.offers c.μ p.path c.batch)
    (b.tally p.table p.path p.limit a) (b.tally_cost _ _ _ _ (p.ready I) p.local_supply) (c.runs I) u
  rw [zero_add] at h
  change (↑(∑ e, c.widthAt w hw u e) : ℝ) ≤ _ at h
  exact_mod_cast h

end Clock
end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

/-!
# Fixed choices for a transport program

The clock, offset list, and bank of physical slots are fixed across
actions, input permutations and scales.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Coloring Transport
open scoped Classical Pointwise

variable {F G J : Type} [Field F] [Group G] {U : J → Subgroup G} {g : G}
    (a : Parameters F U g)

structure Rig where
  clock : a.Clock
  t : ℕ
  w : B t → G
  hw : Set.range w = offsets a.core a.radius
  j₀ : B t
  h₀ : w j₀ = 1
  R : ℕ
  bound : ∀ x e, clock.count w j₀ x e ≤ R
  p : ℕ
  bank : Bank a.core a.radius R p

theorem Parameters.rig : Nonempty (Rig a) := by
  obtain ⟨c⟩ := a.has_clock
  obtain ⟨t, w, hw⟩ := exists_offsets a.core a.radius a.unit
  have hx : (1 : G) ∈ Set.range w := by
    rw [hw]
    have h := Finset.one_mem_pow (n := a.radius) a.unit
    change 1 ∈ a.core ^ a.radius * (a.core ^ a.radius)⁻¹
    simpa only [inv_one, mul_one] using Finset.mul_mem_mul h (Finset.inv_mem_inv h)
  obtain ⟨j, hj⟩ := hx
  obtain ⟨R, hR⟩ := c.count_bound w j
  let V := Socket a.core a.radius R
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨⟨c, t, w, hw, j, hj, R, hR, _, Coloring.encode V⟩⟩

namespace Rig
variable {a} (s : Rig a) {I : Type} [Fintype I] [MulAction G I]

abbrev count := s.clock.count s.w s.j₀
abbrev widthAt (u : s.clock.path I) := s.clock.widthAt s.w s.hw u

theorem bounded (u : s.clock.path I) (e : (a.balls I).Edge) : s.widthAt u e ≤ s.R := by
  rw [widthAt, ← s.clock.count_branch s.w s.j₀ s.hw s.h₀]
  exact s.bound _ _

def endpoints (u : s.clock.path I) : Protocol.End (s.widthAt u) ↪ I × B s.p :=
  s.bank.endpoints a.unit g a.reach (s.widthAt u) (s.bounded u)

def program {l : ℕ} (f : s.clock.Input → B l) (x : s.clock.Input) : Decor.Plan l s.p s.p :=
  (f x, s.bank.program a.unit g a.reach s.count x)

theorem program_local {l : ℕ} {f : s.clock.Input → B l} (hf : Decor.Local f) :
    Decor.Local (s.program f) :=
  hf.pair (s.bank.program_local a.unit g a.reach s.count (s.clock.count_local s.w s.j₀))

end Rig
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Protocol.Replay -/

/-!
# Local enumeration of terminal supplies

A request may be visible in several charts. Only its depot contributes
copies, including when the depot has no pins for that request at this site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {N t t' : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {g : b.Ports t} {g' : c.Ports t'} {z : b.Request A → ℕ} {z' : c.Request A → ℕ}

def Match.Stocks (r : Match A b c s v) (z : b.Request A → ℕ) (z' : c.Request A → ℕ) : Prop :=
  ∀ (j : Near b s) (x : (b.code j.1).Req A) (x' : (c.code (r.near j).1).Req A),
    HEq x x' → z (b.request A j.1 x) = z' (c.request A (r.near j).1 x')

def assigned (g : b.Ports t) (z : b.Request A → ℕ) (j : Near b s) (x : (b.code j.1).Req A) :=
  if (b.depot A g (b.request A j.1 x)).1 = j.1 then z (b.request A j.1 x) else 0

abbrev SupplyUnit (g : b.Ports t) (z : b.Request A → ℕ) (s : I) :=
  Σ j : Near b s, Σ x : (b.code j.1).Req A, Fin (assigned g z j x)

namespace SupplyUnit

variable (u : SupplyUnit g z s)

def req := b.request A u.1.1 u.2.1

theorem depot : b.depot A g u.req = ⟨u.1.1, u.2.1⟩ := by
  have ha := u.2.2.pos
  unfold assigned at ha
  split at ha
  · rename_i he
    have hh := (b.depot_spec A g u.req).1
    change (b.depot A g u.req).1 = _ at he
    generalize b.depot A g u.req = w at *
    rcases w with ⟨i, x⟩
    change i = _ at he
    subst i
    have h : b.assign A _ (.inl x) = b.assign A _ (.inl u.2.1) := congrArg Sum.inl hh
    rw [Sum.inl.inj (b.assign_injective A _ h)]
  · exact (Nat.lt_irrefl _ ha).elim

def copy : Fin (z u.req) :=
  Fin.cast (if_pos (congrArg Sigma.fst (depot u))) u.2.2

def unit : Units A b z := ⟨u.req, u.copy⟩

theorem injective : Function.Injective (unit : SupplyUnit g z s → Units A b z) := by
  rintro ⟨⟨i, a⟩, x, k⟩ ⟨⟨i', a'⟩, x', k'⟩ h
  have he := congrArg (fun p : Units A b z => b.depot A g p.1) h
  simp only [unit, depot] at he
  have hi : i = i' := congrArg Sigma.fst he
  subst i'
  have ha : a = a' := Subtype.ext ((b.name i).injective (a.property.trans a'.property.symm))
  subst a'
  have hx : x = x' := eq_of_heq (Sigma.mk.inj he).2
  subst x'
  have hk : k = k' := Fin.ext (congrArg (fun p : Units A b z => p.2.val) h)
  rw [hk]

theorem exists_unit (w : Units A b z) (h : ∃ i, b.name (b.depot A g w.1).1 i = s) :
    ∃ u : SupplyUnit g z s, u.unit = w := by
  have he := (b.depot_spec A g w.1).1
  generalize hd : b.depot A g w.1 = j at h he
  rcases j with ⟨j, x⟩
  rcases w with ⟨w, k⟩
  change b.request A j x = w at he
  subst w
  obtain ⟨i, hi⟩ := h
  let l : Near b s := ⟨j, ⟨i, hi⟩⟩
  have hk : assigned g z l x = z (b.request A j x) := if_pos (congrArg Sigma.fst hd)
  exact ⟨⟨l, x, Fin.cast hk.symm k⟩, rfl⟩

@[to_additive sum_units]
theorem prod_units {P : Type} [CommMonoid P] (f : Units A b z → P)
    (hf : ∀ w, (∀ i, b.name (b.depot A g w.1).1 i ≠ s) → f w = 1) :
    ∏ w, f w = ∏ u : SupplyUnit g z s, f u.unit := by
  let e : SupplyUnit g z s ↪ Units A b z := ⟨unit, injective⟩
  change _ = ∏ u, f (e u)
  rw [← prod_map]
  symm
  refine prod_subset (subset_univ _) fun w _ hw => hf w fun i hi => ?_
  obtain ⟨u, rfl⟩ := exists_unit w ⟨i, hi⟩
  exact hw (mem_map_of_mem e (mem_univ u))

end SupplyUnit

variable (r : Match A b c s v) (hd : r.depots g g') (hz : r.Stocks z z')

include hd hz in
theorem Match.assigned_eq (j : Near b s)
    (x : (b.code j.1).Req A) (x' : (c.code (r.near j).1).Req A) (he : HEq x x') :
    assigned g z j x = assigned g' z' (r.near j) x' := by
  simp only [assigned, hd j x x' he, hz j x x' he]

include hd hz in
def Match.supplyUnits : SupplyUnit g z s ≃ SupplyUnit g' z' v :=
  Equiv.sigmaCongr r.near fun j =>
    Equiv.sigmaCongr (Equiv.cast (congrArg (fun i : Shape N => i.Req A) (r.same j))) fun x =>
      finCongr (r.assigned_eq hd hz j x _ (cast_heq _ _).symm)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Local dependence of supply counts and copy positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {N t t' : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {g : b.Ports t} {g' : c.Ports t'} {z : b.Request A → ℕ} {z' : c.Request A → ℕ}

abbrev SourceSpot (A : Finset (Tensor K S)) (N : ℕ) := Σ j : Spot N, j.1.Req A

def SupplyUnit.spot (u : SupplyUnit g z s) : SourceSpot A N := ⟨Protocol.spot u.1, u.2.1⟩

variable (r : Match A b c s v) (hd : r.depots g g') (hz : r.Stocks z z')
  (d M : ℕ)

theorem Match.supply_spot (u : SupplyUnit g z s) :
    u.spot = (r.supplyUnits hd hz u).spot :=
  Sigma.ext (r.spot_eq u.1) (cast_heq _ _).symm

private def indexSpot (a : SourceSpot A N) := (Fintype.equivFin (a.1.1.Req A) a.2).val

private theorem SupplyUnit.key_eq (u : SupplyUnit g z s) :
    supplyKey A b g z u.unit = Encodable.encode (indexSpot u.spot, u.copy.val) := by
  unfold supplyKey SupplyUnit.unit
  rw [u.depot]
  rfl

theorem Match.key_supply (u : SupplyUnit g z s) :
    supplyKey A b g z u.unit = supplyKey A c g' z' (r.supplyUnits hd hz u).unit := by
  rw [SupplyUnit.key_eq, SupplyUnit.key_eq, r.supply_spot hd hz u]
  rfl

abbrev Spot.edgePins (p : Spot N) (K : Type) [Field K] := Pin (localEdge K p.1) p.2

theorem SupplyUnit.tally_at (u : SupplyUnit g z s) (x : (Protocol.spot u.1).edgePins K) :
    b.tally A d M g u.req (placeEdge K u.1 x).1 = (b.code u.1.1).route A d M u.2.1 x.1 := by
  unfold Market.tally
  rw [u.depot]
  let i := u.1.1
  let f (v : (b.shape i).edges) : b.Edge := ⟨i, v⟩
  exact Stock.collect_inj (g := f) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    ((b.code i).route A d M u.2.1) x.1

theorem SupplyUnit.tally_away (u : SupplyUnit g z s) (j : Near b s)
    (hne : u.1 ≠ j) (x : (Protocol.spot j).edgePins K) :
    b.tally A d M g u.req (placeEdge K j x).1 = 0 := by
  by_contra h
  have e := tally_origin A d M b g u.req _ h
  rw [u.depot] at e
  change u.1.1 = j.1 at e
  rcases u with ⟨⟨i, p⟩, u⟩
  rcases j with ⟨j, q⟩
  change i = j at e
  subst j
  exact hne (congrArg (Sigma.mk i) (Subtype.ext ((b.name i).injective (p.property.trans q.property.symm))))

theorem Match.tally_unit (u : SupplyUnit g z s) :
    Pin.Same r.core (b.tally A d M g u.req) (c.tally A d M g' (r.supplyUnits hd hz u).req) := by
  intro p
  have hex : ∃ (j : Near b s) (x : (spot j).edgePins K), placeEdge K j x = p := by
    obtain ⟨a, l, h⟩ := placeEdge_surj p p.1.1 p.1.2 rfl
    exact ⟨⟨p.1.1, a⟩, ⟨p.1.2, l⟩, h⟩
  obtain ⟨j, x, rfl⟩ := hex
  let y := cast (congrArg (fun i : Spot N => i.edgePins K) (r.spot_eq j)) x
  rw [r.core_eq j x y (cast_heq _ _).symm]
  by_cases h : u.1 = j
  · subst j
    let w := r.supplyUnits hd hz u
    have he : (⟨u.spot, x⟩ : Σ p : SourceSpot A N, p.1.edgePins K) = ⟨w.spot, y⟩ :=
      Sigma.ext (r.supply_spot hd hz u) (cast_heq _ _).symm
    exact (u.tally_at d M x).trans ((congrArg (fun p : Σ a : SourceSpot A N, a.1.edgePins K =>
      p.1.1.1.route A d M p.1.2 p.2.1) he).trans (w.tally_at d M y).symm)
  · exact (u.tally_away d M j h x).trans ((r.supplyUnits hd hz u).tally_away d M (r.near j)
      (r.near.injective.ne h) y).symm

theorem tally_absent (u : Units A b z) (h : ∀ i, b.name (b.depot A g u.1).1 i ≠ s)
    (p : Pin (edge K b) s) : b.tally A d M g u.1 p.1 = 0 := by
  by_contra hn
  have he := tally_origin A d M b g _ _ hn
  obtain ⟨i, _, _⟩ := placeEdge_surj p p.1.1 p.1.2 rfl
  rw [he] at h
  exact h i i.property

theorem Match.count_supply (p : Pin (edge K b) s) (P : ℕ → Prop) [DecidablePred P]
    (hd : r.depots g g') (hz : r.Stocks z z') :
    (∑ i : Units A b z, if P (supplyKey A b g z i) then b.tally A d M g i.1 p.1 else 0) =
      ∑ i : Units A c z', if P (supplyKey A c g' z' i) then c.tally A d M g' i.1 (r.core p).1 else 0 := by
  rw [SupplyUnit.sum_units (g := g) (s := s) _ (by
    intro i hi; rw [tally_absent d M i hi p, ite_self]),
    SupplyUnit.sum_units (g := g') (s := v) _ (by
    intro i hi; rw [tally_absent d M i hi (r.core p), ite_self]),
    ← (r.supplyUnits hd hz).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [r.key_supply hd hz]
  exact congrArg (fun n => if P _ then n else 0) (r.tally_unit hd hz d M i p)

theorem Match.total_supply (hd : r.depots g g') (hz : r.Stocks z z') :
    Pin.Same r.core (fun e => ∑ i, b.tally A d M g i e * z i)
      (fun e => ∑ i, c.tally A d M g' i e * z' i) := by
  intro p
  have h := r.count_supply d M p (fun _ => True) hd hz
  simp only [ite_true, Units, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.trans (sum_congr rfl (fun _ _ => mul_comm _ _)))

theorem Match.offset_supply (u : SupplyUnit g z s) (p : Pin (edge K b) s) :
    offset (fun i => b.tally A d M g i.1 p.1) (supplyKey A b g z) u.unit =
      offset (fun i => c.tally A d M g' i.1 (r.core p).1) (supplyKey A c g' z')
        (r.supplyUnits hd hz u).unit := by
  simp only [offset, sum_filter, ← r.key_supply hd hz u]
  exact r.count_supply d M p (· < supplyKey A b g z u.unit) hd hz

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Individual terminal factors and their port numbers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical Board

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N t : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {s : I}
  {g : b.Ports t} {z : b.Request A → ℕ} (d M : ℕ)

abbrev totalTally (g : b.Ports t) (z : b.Request A → ℕ) (e : b.Edge) :=
  ∑ i, b.tally A d M g i e * z i

private theorem tally_sum (g : b.Ports t) (z : b.Request A → ℕ) :
    (fun e => ∑ j : Units A b z, b.tally A d M g j.1 e) = totalTally d M g z := by
  funext e
  simp [Units, totalTally, Fintype.sum_sigma, mul_comm]

def supplyPort (g : b.Ports t) (w : Units A b z) (s : I) :
    (orders (edge K b) (b.tally A d M g w.1)).localPort s →
      (orders (edge K b) (totalTally d M g z)).localPort s :=
  (orders_eq (edge K b) (tally_sum d M g z)).local s ∘
    Pin.assign (edge K b) (fun e => (pack _ _ (supplyOrdered A d M b g z e)).symm) w s

def supplyNumber (g : b.Ports t) (w : Units A b z) (e : b.Edge)
    (j : Fin (b.tally A d M g w.1 e)) : Fin (totalTally d M g z e) :=
  Fin.cast (congrFun (tally_sum d M g z) e) ((pack _ _ (supplyOrdered A d M b g z e)) ⟨w, j⟩)

theorem supplyPort_copy (g : b.Ports t) (w : Units A b z) (i : Pin (edge K b) s)
    (j : Fin (b.tally A d M g w.1 i.1)) :
    supplyPort d M g w s (Pin.atCopy i j) = Pin.atCopy i (supplyNumber d M g w i.1 j) := by
  unfold supplyPort
  rw [Function.comp_apply, Pin.assign_atCopy]
  rfl

variable (hr : b.ready A d) (hc : UniformCap N A M)

theorem supply_absent (x : b.Request A) (h : ∀ i, b.name (b.depot A g x).1 i ≠ s) :
    (supplyAt A d M b g hr hc x).kernel () s = fun _ _ _ => 1 := by
  simp only [supplyAt, supplyFrom, Expansion.rename, Expansion.absent _ _ h ()]
  rfl

def supplyFactor (g : b.Ports t) (w : Units A b z) (s : I) :
    Frame K ((orders (request b A) z).localPort s)
      ((orders (edge K b) (totalTally d M g z)).localPort s) :=
  Frame.pull ((supplyAt A d M b g hr hc w.1).kernel () s)
    (fun j => Pin.atCopy ⟨w.1, j⟩ w.2) (supplyPort d M g w s)

theorem terminal_factors (g : b.Ports t) (z : b.Request A → ℕ) (s : I) :
    (terminal A d M b g z hr hc).kernel () s =
      Frame.product (fun u : SupplyUnit g z s => supplyFactor d M hr hc g u.unit s) := by
  funext h x y
  apply SupplyUnit.prod_units (g := g) (s := s) (fun w => supplyFactor d M hr hc g w s h x y)
  intro w hw
  rw [supplyFactor, supply_absent d M hr hc _ hw]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # A terminal factor reads only the pins and ordinals of its own local route -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical Board

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N t : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {s : I}
  {g : b.Ports t} {z : b.Request A → ℕ} (d M : ℕ)

abbrev Spot.reqPins (p : Spot N) (A : Finset (Tensor K S)) := Pin (localRequest p.1 A) p.2

/-- Feed a pin and copy number to a local program without any global names. -/
def SourceSpot.run (p : SourceSpot A N) (h : ℕ)
    (X : Lines h (p.1.reqPins A)) (Y : Lines h (p.1.edgePins K × ℕ)) : K :=
  if he : p.1.1.2.Direct K (p.1.1.2.tensor A (.inl p.2)) (p.1.1.priceCap A d M p.2) then
    (localSupply A d M p.1.1 p.2 he).kernel () p.1.2 h (fun i => X ⟨p.2, i⟩)
      (fun o => Y (⟨o.1.1.1, ⟨o.1.2, o.2⟩⟩, o.1.1.2.val))
  else 0

variable (hr : b.ready A d) (hc : UniformCap N A M) (u : SupplyUnit g z s)

theorem SupplyUnit.local_value (h : ℕ) (X : Lines h (Pin (request b A) s))
    (Y : Lines h (Pin (edge K b) s × ℕ)) :
    (supplyAt A d M b g hr hc u.req).kernel () s h (fun i => X ⟨u.req, i⟩)
        (fun o => Y (⟨o.1.1.1, ⟨o.1.2, o.2⟩⟩, o.1.1.2.val)) =
      u.spot.run d M h (fun l => X (placeReq A u.1 l))
        (fun p => Y (placeEdge K u.1 p.1, p.2)) := by
  let F (w : b.Source A) (hw : b.request A w.1 w.2 = u.req) :=
    (supplyFrom A d M b hr hc u.req w hw).kernel () s h (fun i => X ⟨u.req, i⟩)
      (fun o => Y (⟨o.1.1.1, ⟨o.1.2, o.2⟩⟩, o.1.1.2.val))
  change F (b.depot A g u.req) (b.depot_spec A g u.req).1 = _
  have key : F (b.depot A g u.req) (b.depot_spec A g u.req).1 = F ⟨u.1.1, u.2.1⟩ rfl := by
    simp only [u.depot]
  rw [key]
  let v := localSupply A d M (b.code u.1.1) u.2.1 (b.local_route A d M hr hc _ _)
  have he : u.spot.1.1.2.Direct K (u.spot.1.1.2.tensor A (.inl u.spot.2))
      (u.spot.1.1.priceCap A d M u.spot.2) := b.local_route A d M hr hc _ _
  rw [SourceSpot.run, dif_pos he]
  unfold F supplyFrom Expansion.rename
  dsimp only
  rw [v.placed (b.name u.1.1) u.1.2 ()]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Matched charts give identical terminal kernels on corresponding pins -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset Classical Board

namespace Pin

variable {K S S' I I' : Type} [Field K] [Fintype I] [Fintype I']
  {T : I → Board K S} {T' : I' → Board K S'} {s : S} {s' : S'}
  {z : I → ℕ} {z' : I' → ℕ} {h : ℕ}

def read (x : Lines h ((orders T z).localPort s)) (p : Pin T s) (k : ℕ) : Fin (2 ^ h) → Bool :=
  if hk : k < z p.1 then x (atCopy p ⟨k, hk⟩) else fun _ => false

theorem read_copy (x : Lines h ((orders T z).localPort s)) (p : Pin T s) (k : Fin (z p.1)) :
    read x p k = x (atCopy p k) := dif_pos k.isLt

theorem read_lift (e : Pin T s ≃ Pin T' s') (hz : Same e z z')
    (x : Lines h ((orders T' z').localPort s')) (p : Pin T s) (k : ℕ) :
    read (x ∘ lift e hz) p k = read x (e p) k := by
  by_cases hk : k < z p.1
  · rw [read, read, dif_pos hk, dif_pos (lt_of_lt_of_eq hk (hz p))]
    rfl
  · have hk' : ¬ k < z' (e p).1 := by rw [← hz p]; exact hk
    rw [read, read, dif_neg hk, dif_neg hk']

end Pin

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {N t t' : ℕ}
  {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {g : b.Ports t} {g' : c.Ports t'} {z : b.Request A → ℕ} {z' : c.Request A → ℕ}
  (d M : ℕ)

private def baseOffset (u : SupplyUnit g z s) (p : Pin (edge K b) s) :=
  offset (fun i => b.tally A d M g i.1 p.1) (supplyKey A b g z) u.unit

private theorem packed_factor (hr : b.ready A d) (hc : UniformCap N A M)
    (u : SupplyUnit g z s) (h : ℕ) (x : Lines h ((orders (request b A) z).localPort s))
    (y : Lines h ((orders (edge K b) (totalTally d M g z)).localPort s)) :
    supplyFactor d M hr hc g u.unit s h x y =
      u.spot.run d M h (fun p => Pin.read x (placeReq A u.1 p) u.copy.val)
        (fun q => let p := placeEdge K u.1 q.1; Pin.read y p (baseOffset d M u p + q.2)) := by
  let X := fun p => Pin.read x p u.copy.val
  let Y := fun q : Pin (edge K b) s × ℕ => Pin.read y q.1 (baseOffset d M u q.1 + q.2)
  refine Eq.trans ?_ (u.local_value d M hr hc h X Y)
  apply congrArg₂ ((supplyAt A d M b g hr hc u.req).kernel () s h)
  · exact funext fun j => (Pin.read_copy x ⟨u.req, j⟩ u.copy).symm
  · funext o
    obtain ⟨p, l, rfl⟩ := Pin.exists_atCopy o
    change y (supplyPort d M g u.unit s (Pin.atCopy p l)) = _
    rw [supplyPort_copy]
    exact (Pin.read_copy y p (supplyNumber d M g u.unit p.1 l)).symm

private theorem SourceSpot.run_eq {p q : SourceSpot A N} (he : p = q) (h : ℕ)
    {x : Lines h (p.1.reqPins A)} {x' : Lines h (q.1.reqPins A)}
    {y : Lines h (p.1.edgePins K × ℕ)} {y' : Lines h (q.1.edgePins K × ℕ)}
    (hx : ∀ i j, HEq i j → x i = x' j) (hy : ∀ i j k, HEq i j → y (i, k) = y' (j, k)) :
    p.run d M h x y = q.run d M h x' y' := by
  subst q
  exact congrArg₂ (p.run d M h) (funext fun i => hx i i .rfl)
    (funext fun i => hy i.1 i.1 i.2 .rfl)

theorem Match.terminal_rel (r : Match A b c s v) (hd : r.depots g g') (hz : r.Stocks z z')
    (d M : ℕ) (hr : b.ready A d) (hr' : c.ready A d) (hc : UniformCap N A M) :
    ∃ hw : Pin.Same r.core (totalTally d M g z) (totalTally d M g' z'),
      ∀ he : Pin.Same r.req z z', Frame.Rel (Pin.lift r.req he) (Pin.lift r.core hw)
        ((terminal A d M b g z hr hc).kernel () s) ((terminal A d M c g' z' hr' hc).kernel () v) := by
  refine ⟨r.total_supply d M hd hz, fun he => ?_⟩
  rw [terminal_factors, terminal_factors]
  apply Frame.Rel.product (r.supplyUnits hd hz)
  intro u h x y
  rw [packed_factor, packed_factor]
  apply SourceSpot.run_eq d M (r.supply_spot hd hz u)
  · intro i j hij
    rw [Pin.read_lift, r.req_eq u.1 i j hij]
    rfl
  · intro i j k hij
    dsimp only
    rw [Pin.read_lift]
    unfold baseOffset
    rw [r.offset_supply hd hz d M u (placeEdge K u.1 i), r.core_eq u.1 i j hij]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Matching local schedules
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Match
open Routing Spectral
open scoped Classical

variable {K S I I' : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N}
  {s : I} {t : I'} (f : Match A b c s t) (a : Atlas N A M ρ) (μ d m : ℕ)

def Replay : (k : ℕ) → (z : b.Request A → ℕ) → (y : c.Request A → ℕ) →
    b.Path a μ d m k z → c.Path a μ d m k y → Prop
  | 0, z, y, _, _ => f.Stocks z y
  | k + 1, z, y, u, v =>
    f.Stocks z y ∧
    (∀ j : Near b s, HEq (b.record a (b.stockPrice (M := M) μ d z) m u.1 j.1)
      (c.record a (c.stockPrice (M := M) μ d y) m v.1 (f.near j).1)) ∧
    Replay k (b.after a μ d m z u.1) (c.after a μ d m y v.1) u.2 v.2

end OAI.LinearAlgebra.MatrixExponent.Protocol.Match
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Protocol.ReplayRel -/

/-! # Commuting local reindexings of inventories -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

variable {K S T : Type} {s : S} {t : T} {D D' D'' : Board K S} {V V' V'' : Board K T}

def Square (a : Rename D D') (b : Rename V V')
    (e : D.localPort s ≃ V.localPort t) (f : D'.localPort s ≃ V'.localPort t) : Prop :=
  ∀ u, f (a.local s u) = b.local t (e u)

namespace Square

variable {a : Rename D D'} {b : Rename V V'}
  {e : D.localPort s ≃ V.localPort t} {f : D'.localPort s ≃ V'.localPort t}

theorem refl (e : D.localPort s ≃ V.localPort t) : Square (.refl D) (.refl V) e e :=
  fun _ => rfl

theorem trans {a' : Rename D' D''} {b' : Rename V' V''} {g : D''.localPort s ≃ V''.localPort t}
    (h : Square a b e f) (k : Square a' b' f g) : Square (a.trans a') (b.trans b') e g :=
  fun i => (k (a.local s i)).trans (congrArg (b'.local t) (h i))

theorem symm (h : Square a b e f) : Square a.symm b.symm f e := by
  intro i
  have he : a.local s (a.symm.local s i) = i := Subtype.ext (a.eqv.apply_symm_apply _)
  have hh := h (a.symm.local s i)
  rw [he] at hh
  exact Subtype.ext (b.eqv.eq_symm_apply.mpr (congrArg Subtype.val hh.symm))

variable [Field K]

theorem join {A A' : Board K S} {B B' : Board K T}
    {c : Rename A A'} {d : Rename B B'}
    {g : A.localPort s ≃ B.localPort t} {l : A'.localPort s ≃ B'.localPort t}
    (h : Square a b e f) (k : Square c d g l) :
    Square (a.join c) (b.join d) (joinPorts e g) (joinPorts f l) := by
  rintro ⟨i | i, hi⟩
  · exact congrArg (V'.joinLeft B' t) (h ⟨i, hi⟩)
  · exact congrArg (V'.joinRight B' t) (k ⟨i, hi⟩)

theorem swap (e : D.localPort s ≃ V.localPort t) (f : D'.localPort s ≃ V'.localPort t) :
    Square (D.swap D') (V.swap V') (joinPorts e f) (joinPorts f e) := by
  rintro ⟨i | i, hi⟩ <;> rfl

theorem rotate (e : D.localPort s ≃ V.localPort t) (f : D'.localPort s ≃ V'.localPort t)
    (g : D''.localPort s ≃ V''.localPort t) :
    Square (D.rotate D' D'') (V.rotate V' V'') (joinPorts (joinPorts e f) g)
      (joinPorts (joinPorts g e) f) := by
  rintro ⟨(i|i)|i, hi⟩ <;> rfl

variable {I J : Type} [Fintype I] [Fintype J] {U : I → Board K S} {W : J → Board K T}
  {z y : I → ℕ} {z' y' : J → ℕ} (p : Pin U s ≃ Pin W t)

theorem orders_eq (h : z = y) (k : z' = y') (hz : Pin.Same p z z') (hy : Pin.Same p y y') :
    Square (Board.orders_eq U h) (Board.orders_eq W k) (Pin.lift p hz) (Pin.lift p hy) := by
  subst y
  subst y'
  rintro i
  obtain ⟨j, a, rfl⟩ := Pin.exists_atCopy i
  rfl

private theorem add_left (i : Pin U s) (v : Fin (z i.1)) :
    (Board.orders_add U z y).symm.local s ((orders U z).joinLeft (orders U y) s (i.atCopy v)) =
      i.atCopy (z := z + y) (Fin.castAdd (y i.1) v) := by
  apply Subtype.ext
  exact orders_add_left U z y _ _ _

private theorem add_right (i : Pin U s) (v : Fin (y i.1)) :
    (Board.orders_add U z y).symm.local s ((orders U z).joinRight (orders U y) s (i.atCopy v)) =
      i.atCopy (z := z + y) (Fin.natAdd (z i.1) v) := by
  apply Subtype.ext
  exact orders_add_right U z y _ _ _

theorem orders_add (hz : Pin.Same p z z') (hy : Pin.Same p y y') :
    Square (Board.orders_add U z y).symm (Board.orders_add W z' y').symm
      (joinPorts (Pin.lift p hz) (Pin.lift p hy))
      (Pin.lift p (fun i => congrArg₂ (· + ·) (hz i) (hy i))) := by
  intro u
  have cases' : (∃ v, (orders U z).joinLeft (orders U y) s v = u) ∨
      (∃ v, (orders U z).joinRight (orders U y) s v = u) := by
    obtain ⟨i | i, hi⟩ := u
    · exact .inl ⟨⟨i, hi⟩, rfl⟩
    · exact .inr ⟨⟨i, hi⟩, rfl⟩
  rcases cases' with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> obtain ⟨j, a, rfl⟩ := Pin.exists_atCopy v
  · rw [joinPorts_left, Pin.lift_atCopy, add_left, add_left]
    rfl
  · rw [joinPorts_right, Pin.lift_atCopy, add_right, add_right]
    change Pin.atCopy (z := z' + y') (p j) (Fin.cast (congrArg₂ (· + ·) (hz j) (hy j)) (Fin.natAdd (z j.1) a)) = _
    apply congrArg (Pin.atCopy (z := z' + y') (p j))
    exact Fin.ext (congrArg (· + a.val) (hz j))

end Square
end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-! # Corresponding branches of two inventory schedules at one site -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing

variable {K S S' I I' E E' : Type} [Field K]
  [Fintype S] [Fintype S'] [Fintype I] [Fintype I'] [Fintype E] [Fintype E']
  {T : I → Board K S} {T' : I' → Board K S'} {V : E → Board K S} {V' : E' → Board K S'}
  {s : S} {s' : S'}

structure MoveRel (e : Pin T s ≃ Pin T' s') (f : Pin V s ≃ Pin V' s')
    {q : Intervention I E} {q' : Intervention I' E'}
    (r : Executes T V q) (r' : Executes T' V' q') (j : q.choice) (j' : q'.choice) : Prop where
  take : Pin.Same e q.take q'.take
  put : Pin.Same e (q.put j) (q'.put j')
  core : Pin.Same f (q.core j) (q'.core j')
  rel : Frame.Rel (Pin.lift e take) (Board.joinPorts (Pin.lift e put) (Pin.lift f core))
    (r.kernel j s) (r'.kernel j' s')

variable [DecidableEq I] [DecidableEq I']
  {Q : (I → ℕ) → Intervention I E} {Q' : (I' → ℕ) → Intervention I' E'}
  {Y : I → E → ℕ} {Y' : I' → E' → ℕ}

def RunRel (e : Pin T s ≃ Pin T' s') (f : Pin V s ≃ Pin V' s')
    (close : Settlement T V Y) (close' : Settlement T' V' Y')
    (run : ∀ z, Executes T V (Q z)) (run' : ∀ z, Executes T' V' (Q' z))
    {L : Finset I} {L' : Finset I'} :
    (k : ℕ) → {z : I → ℕ} → {z' : I' → ℕ} → Branch L Q k z → Branch L' Q' k z' → Prop
  | 0, z, z', p, p' =>
    ∃ hw : Pin.Same f (edges L Q Y 0 z p) (edges L' Q' Y' 0 z' p'),
      ∀ hz : Pin.Same e z z', Frame.Rel (Pin.lift e hz) (Pin.lift f hw)
        ((close z).kernel () s) ((close' z').kernel () s')
  | k + 1, z, z', p, p' =>
    MoveRel e f (run z) (run' z') p.1 p'.1 ∧
      RunRel e f close close' run run' (L := L) (L' := L') k p.2 p'.2

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Transporting an execution between corresponding local coordinates

The unchanged inventory and the newly installed links are reindexed
separately. Every local ordinal is preserved, even when the global
sets of labels, sites and possible branches differ.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Board

variable {K S S' I I' E E' : Type} [Field K]
  [Fintype S] [Fintype S'] [Fintype I] [Fintype I'] [Fintype E] [Fintype E']
  {T : I → Board K S} {T' : I' → Board K S'} {V : E → Board K S} {V' : E' → Board K S'}
  {s : S} {s' : S'} {e : Pin T s ≃ Pin T' s'} {f : Pin V s ≃ Pin V' s'}
  {q : Intervention I E} {q' : Intervention I' E'}
  {r : Executes T V q} {r' : Executes T' V' q'} {j : q.choice} {j' : q'.choice}
  {z : I → ℕ} {z' : I' → ℕ}

omit [Field K] [Fintype S] [Fintype S'] [Fintype I] [Fintype I'] in
theorem Pin.Same.add {u : I → ℕ} {u' : I' → ℕ}
    (h : Pin.Same e z z') (k : Pin.Same e u u') : Pin.Same e (z + u) (z' + u') :=
  fun i => congrArg₂ (· + ·) (h i) (k i)

theorem MoveRel.next (h : MoveRel e f r r' j j') (hz : Pin.Same e z z') :
    Pin.Same e (q.next z j) (q'.next z' j') :=
  fun i => congrArg₂ (· + ·) (congrArg₂ (· - ·) (hz i) (h.take i)) (h.put i)

theorem MoveRel.takeStep (h : MoveRel e f r r' j j') (hz : Pin.Same e z z')
    (ht : q.take ≤ z) (ht' : q'.take ≤ z') :
    Frame.Rel (Pin.lift e hz) (joinPorts (Pin.lift e (h.next hz)) (Pin.lift f h.core))
      ((r.takeStep z ht).kernel j s) ((r'.takeStep z' ht').kernel j' s') := by
  let w := z - q.take
  let w' := z' - q'.take
  have hw : Pin.Same e w w' := fun i => congrArg₂ (· - ·) (hz i) (h.take i)
  have h₁ : q.take + w = z := funext fun i => Nat.add_sub_of_le (ht i)
  have h₂ : q'.take + w' = z' := funext fun i => Nat.add_sub_of_le (ht' i)
  have inp := (Square.orders_add e h.take hw).trans (Square.orders_eq e h₁ h₂ (h.take.add hw) hz)
  have out := (Square.rotate (Pin.lift e h.put) (Pin.lift f h.core) (Pin.lift e hw)).trans
    ((Square.orders_add e hw h.put).join (Square.refl (Pin.lift f h.core)))
  exact (Kernel.keep_rel h.rel (Pin.lift e hw)).pull inp out

variable [DecidableEq I] [DecidableEq I']
  {Q : (I → ℕ) → Intervention I E} {Q' : (I' → ℕ) → Intervention I' E'}
  {Y : I → E → ℕ} {Y' : I' → E' → ℕ}
  {L : Finset I} {L' : Finset I'}
  {close : Settlement T V Y} {close' : Settlement T' V' Y'}
  {run : ∀ z, Executes T V (Q z)} {run' : ∀ z, Executes T' V' (Q' z)}
  {a : I → ℝ} {a' : I' → ℝ} {w w' v v' : ℝ} {k : ℕ}

omit [Fintype I] [Fintype E] in
private theorem carry (q : Intervention I E) (ht : q.take ≤ z) (j : q.choice) (L : Finset I) (k : ℕ) :
    q.next z j + Stock.copies L 1 + Stock.copies L k = q.next (z + Stock.copies L (k + 1)) j := by
  funext i
  have hh : q.take i ≤ z i := ht i
  by_cases h : i ∈ L <;> simp [Intervention.next, Stock.copies, h]
  omega

theorem execute_rel (h : Runs L a Q w k z v) (h' : Runs L' a' Q' w' k z' v')
    (hL : ∀ n, Pin.Same e (Stock.copies L n) (Stock.copies L' n)) (hz : Pin.Same e z z')
    {p : Branch L Q k z} {p' : Branch L' Q' k z'}
    (hr : RunRel e f close close' run run' k p p') :
    ∃ hw : Pin.Same f (edges L Q Y k z p) (edges L' Q' Y' k z' p'),
      Frame.Rel (Pin.lift e (hz.add (hL k))) (Pin.lift f hw)
        ((execute T V L Q Y close run k z v h).kernel p s)
        ((execute T' V' L' Q' Y' close' run' k z' v' h').kernel p' s') := by
  induction k generalizing z z' v v' with
  | zero =>
    obtain ⟨hw, hk⟩ := hr
    have ha : z = z + Stock.copies L 0 := by ext; simp [Stock.copies]
    have hb : z' = z' + Stock.copies L' 0 := by ext; simp [Stock.copies]
    refine ⟨hw, ?_⟩
    rw [execute, execute]
    exact (hk hz).pull (Square.orders_eq e ha hb hz (hz.add (hL 0))) (Square.refl (Pin.lift f hw))
  | succ k ih =>
    obtain ⟨hs, hrest⟩ := hr
    have hn := (hs.next hz).add (hL 1)
    obtain ⟨hw, hk⟩ := ih (h.2 p.1) (h'.2 p'.1) hn hrest
    have first := hs.takeStep (hz.add (hL (k + 1)))
      (fun i => (h.1 i).trans (Nat.le_add_right ..))
      (fun i => (h'.1 i).trans (Nat.le_add_right ..))
    have hkeep := Kernel.keep_rel hk (Pin.lift f hs.core)
    have inp := (Square.orders_eq e (carry _ h.1 p.1 L k) (carry _ h'.1 p'.1 L' k)
      (hn.add (hL k)) (hs.next (hz.add (hL (k + 1))))).join (Square.refl (Pin.lift f hs.core))
    have out := (Square.swap (Pin.lift f hw) (Pin.lift f hs.core)).trans
      (Square.orders_add f hs.core hw)
    refine ⟨hs.core.add hw, ?_⟩
    classical
    rw [execute, execute]
    exact first.compose (hkeep.pull inp out)

theorem execute_start_rel (h : Runs L a Q w k 0 0) (h' : Runs L' a' Q' w' k 0 0)
    (hL : ∀ n, Pin.Same e (Stock.copies L n) (Stock.copies L' n))
    {p : Branch L Q k 0} {p' : Branch L' Q' k 0}
    (hr : RunRel e f close close' run run' k p p') :
    ∃ hw : Pin.Same f (edges L Q Y k 0 p) (edges L' Q' Y' k 0 p'),
      Frame.Rel (Pin.lift e (hL k)) (Pin.lift f hw)
        ((execute_start T V L Q Y close run h).kernel p s)
        ((execute_start T' V' L' Q' Y' close' run' h').kernel p' s') := by
  have hz : Pin.Same e 0 0 := fun _ => rfl
  obtain ⟨hw, hk⟩ := execute_rel h h' hL hz hr
  exact ⟨hw, hk.pull (Square.orders_eq e (zero_add _) (zero_add _) (hz.add (hL k)) (hL k))
    (Square.refl (Pin.lift f hw))⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Locality of simultaneous inventory moves

Only the participants incident at the chosen site need to correspond.
Inactive participants add no stock and contribute the scalar one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing Board Finset

variable {K S S' I I' E E' J J' : Type} [Field K]
  [Fintype I] [Fintype I'] [Fintype E] [Fintype E'] [Fintype J] [Fintype J']
  {s : S} {s' : S'} {u : Finset J} {u' : Finset J'}

@[to_additive]
theorem prod_match {M : Type} [CommMonoid M] {v : J → M} {w : J' → M}
    (g : ↥u ≃ ↥u') (he : ∀ j : ↥u, v j = w (g j))
    (hv : ∀ j ∉ u, v j = 1) (hw : ∀ j ∉ u', w j = 1) : ∏ j, v j = ∏ j, w j := by
  rw [← prod_subset (subset_univ u) (fun j _ hj => hv j hj),
    ← prod_subset (subset_univ u') (fun j _ hj => hw j hj),
    ← prod_coe_sort u v, ← prod_coe_sort u' w, ← g.prod_comp]
  exact prod_congr rfl fun j _ => he j

private def outputSlot (T : I → Board K S) (V : E → Board K S)
    {p : J → I → ℕ} {c : J → E → ℕ} (a : Pin.Assignment p) (b : Pin.Assignment c)
    (j : J) (s : S) :
    ((orders T (p j)).join (orders V (c j))).localPort s →
      ((orders T (fun i => ∑ j, p j i)).join (orders V (fun i => ∑ j, c j i))).localPort s :=
  ((union_join _ _).trans ((orders_sum T p a).symm.join (orders_sum V c b).symm)).local s ∘
    component (fun i => (orders T (p i)).join (orders V (c i))) s j

variable {T : I → Board K S} {T' : I' → Board K S'} {V : E → Board K S} {V' : E' → Board K S'}
  {e : Pin T s ≃ Pin T' s'} {f : Pin V s ≃ Pin V' s'}

private theorem output_match {g : ↥u ≃ ↥u'} {p : J → I → ℕ} {c : J → E → ℕ}
    {p' : J' → I' → ℕ} {c' : J' → E' → ℕ}
    {a : Pin.Assignment p} {b : Pin.Assignment c} {a' : Pin.Assignment p'} {b' : Pin.Assignment c'}
    (ha : Pin.Align e g a a') (hb : Pin.Align f g b b')
    (hp : Pin.Same e (fun i => ∑ j, p j i) (fun i => ∑ j, p' j i))
    (hc : Pin.Same f (fun i => ∑ j, c j i) (fun i => ∑ j, c' j i))
    (j : ↥u) (hpj : Pin.Same e (p j) (p' (g j))) (hcj : Pin.Same f (c j) (c' (g j)))
    (x : ((orders T (p j)).join (orders V (c j))).localPort s) :
    joinPorts (Pin.lift e hp) (Pin.lift f hc) (outputSlot T V a b j s x) =
      outputSlot T' V' a' b' (g j) s' (joinPorts (Pin.lift e hpj) (Pin.lift f hcj) x) := by
  rcases x with ⟨x|x, hx⟩
  · exact congrArg (joinLeft _ (orders V' (fun i => ∑ j, c' j i)) s') (ha.assign hp j hpj ⟨x, hx⟩)
  · exact congrArg (joinRight (orders T' (fun i => ∑ j, p' j i)) _ s') (hb.assign hc j hcj ⟨x, hx⟩)

variable [Fintype S] [Fintype S'] [DecidableEq J] [DecidableEq J']
  {q : J → Intervention I E} {q' : J' → Intervention I' E'}
  {r : ∀ j, Executes T V (q j)} {r' : ∀ j, Executes T' V' (q' j)}
  {t : ∀ j, (q j).choice} {t' : ∀ j, (q' j).choice}

theorem MoveRel.parallel (a : Allocation q) (b : Allocation q') (g : ↥u ≃ ↥u')
    (hr : ∀ j : ↥u, MoveRel e f (r j) (r' (g j)) (t j) (t' (g j)))
    (hs : ∀ j ∉ u, Silent s (r j) (t j)) (hs' : ∀ j ∉ u', Silent s' (r' j) (t' j))
    (h₁ : Pin.Align e g a.take b.take) (h₂ : Pin.Align e g (a.put t) (b.put t'))
    (h₃ : Pin.Align f g (a.core t) (b.core t')) :
    MoveRel e f (Executes.parallel a r) (Executes.parallel b r') t t' := by
  have ht : Pin.Same e (Intervention.parallel q).take (Intervention.parallel q').take :=
    fun i => sum_match g (fun j => (hr j).take i)
      (fun j h => (hs j h).take i) (fun j h => (hs' j h).take (e i))
  have hp : Pin.Same e ((Intervention.parallel q).put t) ((Intervention.parallel q').put t') :=
    fun i => sum_match g (fun j => (hr j).put i)
      (fun j h => (hs j h).put i) (fun j h => (hs' j h).put (e i))
  have hc : Pin.Same f ((Intervention.parallel q).core t) ((Intervention.parallel q').core t') :=
    fun i => sum_match g (fun j => (hr j).core i)
      (fun j h => (hs j h).core i) (fun j h => (hs' j h).core (f i))
  refine ⟨ht, hp, hc, fun h x y => ?_⟩
  apply prod_match g
  · intro j
    exact ((hr j).rel.pull (h₁.assign ht j (hr j).take)
      (output_match h₂ h₃ hp hc j (hr j).put (hr j).core)) h x y
  · exact fun j hj => (hs j hj).one _ _ _
  · exact fun j hj => (hs' j hj).one _ _ _

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Naming the visible pins of a chart -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral

variable {K S I J : Type}

theorem Pin.eq_iff {T : J → Board K I} {v : I} (p q : Pin T v) :
    p = q ↔ p.1 = q.1 ∧ HEq p.2.val q.2.val := by
  constructor
  · rintro rfl; exact ⟨rfl, HEq.rfl⟩
  · obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk _) (Subtype.ext (eq_of_heq h))

variable [Field K] [Fintype S] [Nonempty S] {N : ℕ} {b : Market I N} {s : I}
  (A : Finset (Tensor K S))

theorem Near.eq_of_fst_eq {i j : Near b s} (h : i.1 = j.1) : i = j := by
  obtain ⟨i, u⟩ := i
  obtain ⟨j, v⟩ := j
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext ((b.name i).injective (u.property.trans v.property.symm)))

theorem placeReq_slot (j : Near b s) (l : Pin (localRequest (b.code j.1) A) j.2.1) :
    HEq (placeReq A j l).2.val l.2.val := by
  obtain ⟨k, x⟩ := l
  cases k <;> exact HEq.rfl

theorem placeReq_eq_iff (i j : Near b s)
    (l : Pin (localRequest (b.code i.1) A) i.2.1)
    (r : Pin (localRequest (b.code j.1) A) j.2.1) :
    placeReq A i l = placeReq A j r ↔
      b.request A i.1 l.1 = b.request A j.1 r.1 ∧ HEq l.2.val r.2.val := by
  rw [Pin.eq_iff]
  exact and_congr Iff.rfl ⟨fun h => (placeReq_slot A i l).symm.trans (h.trans (placeReq_slot A j r)),
    fun h => (placeReq_slot A i l).trans (h.trans (placeReq_slot A j r).symm)⟩

theorem placeEdge_injective :
    Function.Injective (fun p : Σ j : Near b s, Pin (localEdge K (b.code j.1)) j.2.1 =>
      placeEdge K p.1 p.2) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have he : i = j := Near.eq_of_fst_eq (congrArg (fun p => p.1.1) h)
  subst j
  have hg := congrArg (fun p => p.1) h
  have hl : x.1 = y.1 := eq_of_heq (Sigma.mk.inj hg).2
  have hv : (x.2.val : Bool) = (y.2.val : Bool) :=
    congrArg (fun p : Pin (edge K b) s => (p.2.val : Bool)) h
  exact congrArg (Sigma.mk i) ((Pin.eq_iff _ _).mpr ⟨hl, heq_of_eq hv⟩)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Moving a count from a local chart to an incident global pin -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [DecidableEq I] [DecidableEq I'] {N : ℕ} (A : Finset (Tensor K S))
  {b : Market I N} {c : Market I' N} {s : I} {v : I'}

abbrev Inputs (u : Spot N) := Pin (localRequest u.1 A) u.2
abbrev LinksAt (K : Type) [Field K] (u : Spot N) := Pin (localEdge K u.1) u.2

local instance : DecidableEq (b.Good A) := @instDecidableEqSum (b.Request A) b.Edge inferInstance inferInstance

def counts (b : Market I N) (i : I) (z : (b.shape i).Goods A → ℕ) : b.Request A ⊕ b.Edge → ℕ :=
  @Stock.collect _ _ _ (@instDecidableEqSum (b.Request A) b.Edge inferInstance inferInstance)
    (b.assign A i) z

theorem counts_req (j : Near b s) (z : (b.shape j.1).Goods A → ℕ) (p : Inputs A (spot j)) :
    counts A b j.1 z (.inl (placeReq A j p).1) = z (.inl p.1) :=
  Stock.collect_inj (b.assign_injective A j.1) z (.inl p.1)

omit [Nonempty S] in
theorem counts_edge (j : Near b s) (z : (b.shape j.1).Goods A → ℕ) (p : LinksAt K (spot j)) :
    counts A b j.1 z (.inr (placeEdge K j p).1) = z (.inr p.1) :=
  Stock.collect_inj (b.assign_injective A j.1) z (.inr p.1)

theorem req_source (i : I) {z : (b.shape i).Goods A → ℕ} (p : Pin (request b A) s)
    (h : counts A b i z (.inl p.1) ≠ 0) :
    ∃ (u : {u // b.name i u = s}) (l : Inputs A (spot (⟨i, u⟩ : Near b s))),
      placeReq A ⟨i, u⟩ l = p := by
  obtain ⟨k, hk, _⟩ := Stock.collect_nonzero h
  rcases k with k | k
  · obtain ⟨u, x, hx⟩ := placeReq_surj p i k (Sum.inl.inj hk)
    exact ⟨u, ⟨k, x⟩, hx⟩
  · contradiction

omit [Nonempty S] in
theorem edge_source (i : I) {z : (b.shape i).Goods A → ℕ} (p : Pin (edge K b) s)
    (h : counts A b i z (.inr p.1) ≠ 0) :
    ∃ (u : {u // b.name i u = s}) (l : LinksAt K (spot (⟨i, u⟩ : Near b s))),
      placeEdge K ⟨i, u⟩ l = p := by
  obtain ⟨k, hk, _⟩ := Stock.collect_nonzero h
  rcases k with k | k
  · contradiction
  · obtain ⟨u, x, hx⟩ := placeEdge_surj p i k (Sum.inr.inj hk)
    exact ⟨u, ⟨k, x⟩, hx⟩

private theorem values {P : Type*} {Z Y : P → Type} {a b : P} (h : a = b)
    (f : ∀ u, Z u → Y u → ℕ) {z : Z a} {z' : Z b} (hz : HEq z z')
    {x : Y a} {y : Y b} (hx : HEq x y) : f a z x = f b z' y := by
  subst b
  rw [eq_of_heq hz, eq_of_heq hx]

variable {A} (r : Match A b c s v) (j : Near b s)
  {z : (b.shape j.1).Goods A → ℕ} {y : (c.shape (r.near j).1).Goods A → ℕ}

private theorem along {X Y U V : Type} (e : X ≃ Y) (f : U ≃ V)
    (a : U → X) (b : V → Y) (x : X → ℕ) (y : Y → ℕ)
    (h : ∀ i, e (a i) = b (f i)) (he : ∀ i, x (a i) = y (b (f i)))
    (hx : ∀ i, x i ≠ 0 → ∃ j, a j = i) (hy : ∀ i, y i ≠ 0 → ∃ j, b j = i) :
    ∀ i, x i = y (e i) := by
  intro i
  by_cases hi : ∃ j, a j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [he, h]
  have zero : x i = 0 := Classical.byContradiction (fun h => hi (hx _ h))
  rw [zero]
  by_contra! hn
  obtain ⟨u, hu⟩ := hy _ hn.symm
  exact hi ⟨f.symm u, e.injective (by rw [h, f.apply_symm_apply, hu])⟩

theorem Match.same_req (hz : HEq z y) :
    Pin.Same r.req (counts A b j.1 z ∘ Sum.inl) (counts A c (r.near j).1 y ∘ Sum.inl) := by
  let g := Equiv.cast (congrArg (Inputs A) (r.spot_eq j))
  refine along r.req g (placeReq A j) (placeReq A (r.near j)) (fun p => counts A b j.1 z (.inl p.1))
    (fun p => counts A c (r.near j).1 y (.inl p.1)) ?_ ?_ ?_ ?_
  · exact fun i => r.req_eq j i (g i) (cast_heq _ _).symm
  · intro i
    rw [counts_req, counts_req]
    exact values (r.spot_eq j)
      (fun u (z : u.1.2.Goods A → ℕ) (i : Inputs A u) => z (.inl i.1)) hz (cast_heq _ _).symm
  · intro i hi
    obtain ⟨u, l, hl⟩ := req_source A _ i hi
    have he : u = j.2 := Subtype.ext ((b.name _).injective (u.property.trans j.2.property.symm))
    subst u
    exact ⟨l, hl⟩
  · intro i hi
    obtain ⟨u, l, hl⟩ := req_source A _ i hi
    have he : u = (r.near j).2 :=
      Subtype.ext ((c.name _).injective (u.property.trans (r.near j).2.property.symm))
    subst u
    exact ⟨l, hl⟩

theorem Match.same_core (hz : HEq z y) :
    Pin.Same r.core (counts A b j.1 z ∘ Sum.inr) (counts A c (r.near j).1 y ∘ Sum.inr) := by
  let g := Equiv.cast (congrArg (LinksAt K) (r.spot_eq j))
  refine along r.core g (placeEdge K j) (placeEdge K (r.near j)) (fun p => counts A b j.1 z (.inr p.1))
    (fun p => counts A c (r.near j).1 y (.inr p.1)) ?_ ?_ ?_ ?_
  · exact fun i => r.core_eq j i (g i) (cast_heq _ _).symm
  · intro i
    rw [counts_edge, counts_edge]
    exact values (r.spot_eq j)
      (fun u (z : u.1.2.Goods A → ℕ) (i : LinksAt K u) => z (.inr i.1)) hz (cast_heq _ _).symm
  · intro i hi
    obtain ⟨u, l, hl⟩ := edge_source A _ i hi
    have he : u = j.2 := Subtype.ext ((b.name _).injective (u.property.trans j.2.property.symm))
    subst u
    exact ⟨l, hl⟩
  · intro i hi
    obtain ⟨u, l, hl⟩ := edge_source A _ i hi
    have he : u = (r.near j).2 :=
      Subtype.ext ((c.name _).injective (u.property.trans (r.near j).2.property.symm))
    subst u
    exact ⟨l, hl⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # The local factor of a market move in canonical coordinates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Classical Board

variable {K S I G : Type} [Field K] {n : ℕ}

def feed [Fintype G] {T : G → Board K I} {s : I} {z : G → ℕ}
    (x : Lines n (Pin T s × ℕ)) (p : (orders T z).localPort s) : Fin (2 ^ n) → Bool :=
  x (⟨p.1.1.1, ⟨p.1.2, p.2⟩⟩, p.1.1.2.val)

def both {D V : Board K I} {s : I} (x : Lines n (D.localPort s)) (y : Lines n (V.localPort s)) :
    Lines n ((D.join V).localPort s)
  | ⟨.inl i, h⟩ => x ⟨i, h⟩
  | ⟨.inr i, h⟩ => y ⟨i, h⟩

private theorem placed_value [Fintype G] [Fintype S] [Fintype I]
    {D : Board K S} {V : G → Board K S} {D' : Board K I} {V' : G → Board K I}
    (v : Expansion D V) (f : S ↪ I) (e : Rename (D.move f) D')
    (g : ∀ i, Rename ((V i).move f) (V' i)) {s : I} (j : {u // f u = s}) (t : G)
    (x : Lines n (D'.localPort s)) (y : Lines n ((V' t).localPort s)) :
    ((v.place f).rename e g).kernel t s n x y = v.kernel t j.val n
      ((x ∘ e.local s) ∘ D.movePort f j) ((y ∘ (g t).local s) ∘ (V t).movePort f j) := by
  unfold Expansion.rename
  dsimp only
  rw [v.placed f j t]
  rfl

variable [Fintype S] [Nonempty S] [DecidableEq S] {N h : ℕ} {A : Finset (Tensor K S)}

abbrev Ticket (A : Finset (Tensor K S)) (N h : ℕ) :=
  Σ p : Spot N, Σ q : p.1.Move A, ↥(histograms q.move.letter (2 ^ h + Fintype.card q.move.letter))

def gather (p : Spot N) (x : Lines n (Inputs A p × ℕ)) (y : Lines n (LinksAt K p × ℕ)) :
    Lines n (Pin (goods p.1 A) p.2 × ℕ)
  | (⟨.inl i, j⟩, k) => x (⟨i, j⟩, k)
  | (⟨.inr i, j⟩, k) => y (⟨i, j⟩, k)

def Ticket.run (p : Ticket A N h) (ha : 0 ∉ A)
    (x y : Lines n (Inputs A p.1 × ℕ)) (z : Lines n (LinksAt K p.1 × ℕ)) : K :=
  if hb : Fintype.card p.2.1.move.letter ≤ 2 ^ h then
    (localAction p.1.1 A p.2.1 h ha hb).kernel p.2.2 p.1.2 n
      (feed (gather p.1 x (fun _ _ => false))) (feed (gather p.1 y z))
  else 0

variable [Fintype I] [DecidableEq I] {b : Market I N} {s : I} (j : Near b s)
  (q : (b.code j.1).Move A) (ha : 0 ∉ A) (hb : Fintype.card q.move.letter ≤ 2 ^ h)
  (hd : ∀ u ∈ q.demand, ∃ i, b.assign A j.1 u = .inl i)
  (u : ↥(histograms q.move.letter (2 ^ h + Fintype.card q.move.letter)))

def ticket : Ticket A N h := ⟨spot j, q, u⟩

private theorem post_read (d : (b.shape j.1).Goods A → ℕ)
    (y : Lines n (Pin (request b A) s × ℕ)) (z : Lines n (Pin (edge K b) s × ℕ)) :
    (both (feed y) (feed z) ∘ (post A b j.1 d).local s) ∘
        movePort (orders (goods (b.code j.1) A) d) (b.name j.1) j.2 =
      feed (gather (spot j) (fun p => y (placeReq A j p.1, p.2)) (fun p => z (placeEdge K j p.1, p.2))) := by
  funext ⟨⟨⟨i, k⟩, l⟩, hl⟩
  cases i <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem drop_feed {E : Type} [Fintype E] (D : Board K I) (V : E → Board K I)
    (z : E → ℕ) (hz : ∀ e, z e = 0) (x : Lines n (D.localPort s)) :
    x ∘ (dropEmpty D V z hz).local s = both x (feed (fun _ _ => false)) := by
  funext o
  rcases o with ⟨i|⟨⟨i, k⟩, l⟩, hl⟩
  · rfl
  · exact Fin.elim0 (Fin.cast (hz i) k)

theorem applyMove_value (x y : Lines n (Pin (request b A) s × ℕ))
    (z : Lines n (Pin (edge K b) s × ℕ)) :
    (applyMove A b j.1 q h ha hb hd).kernel u s n (feed x) (both (feed y) (feed z)) =
      (ticket j q u).run ha (fun p => x (placeReq A j p.1, p.2))
        (fun p => y (placeReq A j p.1, p.2)) (fun p => z (placeEdge K j p.1, p.2)) := by
  let v := localAction (b.code j.1) A q h ha hb
  unfold Ticket.run ticket
  dsimp only
  rw [dif_pos hb]
  let d := Stock.copies q.demand (q.move.block * 2 ^ h)
  let e := (post A b j.1 d).trans (dropEmpty _ _ _ (q.take_core (b.assign A j.1) (2 ^ h) hd))
  let g := fun t : ↥(histograms q.move.letter (2 ^ h + Fintype.card q.move.letter)) =>
    post A b j.1 (q.output ((b.shape j.1).links A) (2 ^ h + Fintype.card q.move.letter) t.val)
  refine (placed_value v (b.name j.1) e g j.2 u (feed x) (both (feed y) (feed z))).trans ?_
  refine congrArg₂ (v.kernel u j.2.val n) ?_ (post_read j _ y z)
  refine Eq.trans ?_ (post_read j d x (fun _ _ => false))
  have hx := drop_feed (orders (request b A) (counts A b j.1 d ∘ Sum.inl))
    (edge K b) (counts A b j.1 d ∘ Sum.inr) (q.take_core (b.assign A j.1) (2 ^ h) hd) (feed x)
  exact congrArg (fun f => (f ∘ (post A b j.1 d).local s) ∘
    movePort (orders (goods (b.code j.1) A) d) (b.name j.1) j.2) hx

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Interventions outside the marked site's neighborhood -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Classical Board

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I]
  [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} (b : Market I N)
  (a : Atlas N A M ρ) (h : ℕ) (ha : 0 ∉ A) (hh : a.Room (2 ^ h)) (p : b.Request A → ℝ)

abbrev worker (i : b.active a p) : Executes (request b A) (edge K b) (b.localMove a p (2 ^ h) i) :=
  applyMove A b i (b.moveAt a p i) h ha (hh _ _ (b.moving a p i).1).1 (b.demand_slot a p i)

theorem silent_move (u : (b.policy a p (2 ^ h)).choice) (j : b.active a p)
    {s : I} (hoff : ∀ l, b.name j l ≠ s) : Silent s (worker b a h ha hh p j) (u j) := by
  let q := b.moveAt a p j
  let d := Stock.copies q.demand (q.move.block * 2 ^ h)
  let r := q.output ((b.shape j).links A) (2 ^ h + Fintype.card q.move.letter) (u j).val
  have req (z : (b.shape j).Goods A → ℕ) (x : Pin (request b A) s) :
      counts A b j z (.inl x.1) = 0 := by
    by_contra he
    obtain ⟨t, _⟩ := req_source A _ x he
    exact hoff _ t.property
  have core (x : Pin (edge K b) s) : counts A b j r (.inr x.1) = 0 := by
    by_contra he
    obtain ⟨t, _⟩ := edge_source A _ x he
    exact hoff _ t.property
  refine ⟨req d, req r, core, fun t x y => ?_⟩
  let v := localAction (b.code j) A q h ha (hh _ _ (b.moving a p j).1).1
  unfold worker applyMove Expansion.rename
  dsimp only
  rw [v.absent (b.name j) hoff (u j)]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Matched moves have identical local maps -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing Classical Board

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  {N M h : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

private theorem Ticket.run_congr {a b : Ticket A N h} (hab : a = b) (ha : 0 ∉ A) {n : ℕ}
    {x y : Lines n (Inputs A a.1 × ℕ)} {z : Lines n (LinksAt K a.1 × ℕ)}
    {x' y' : Lines n (Inputs A b.1 × ℕ)} {z' : Lines n (LinksAt K b.1 × ℕ)}
    (hx : ∀ i j k, HEq i j → x (i, k) = x' (j, k))
    (hy : ∀ i j k, HEq i j → y (i, k) = y' (j, k))
    (hz : ∀ i j k, HEq i j → z (i, k) = z' (j, k)) :
    a.run ha x y z = b.run ha x' y' z' := by
  subst b
  have he : x = x' := funext fun i => hx i.1 i.1 i.2 .rfl
  have hf : y = y' := funext fun i => hy i.1 i.1 i.2 .rfl
  have hg : z = z' := funext fun i => hz i.1 i.1 i.2 .rfl
  rw [he, hf, hg]

private def Ticket.amount (q : Ticket A N h) (put : Bool) : q.1.1.2.Goods A → ℕ :=
  if put then q.2.1.output (q.1.1.2.links A) (2 ^ h + Fintype.card q.2.1.move.letter) q.2.2.val
  else Stock.copies q.2.1.demand (q.2.1.move.block * 2 ^ h)

omit [Nonempty S] in
private theorem Ticket.amount_congr {a b : Ticket A N h} (hab : a = b) (put : Bool) :
    HEq (a.amount put) (b.amount put) := by subst b; rfl

omit [Nonempty S] in
private theorem recorded {a : Atlas N A M ρ} {s t : Spot N} (he : s = t)
    (q : a.menu s.1) (r : a.menu t.1) (u : a.Branch s.1 (2 ^ h) q) (v : a.Branch t.1 (2 ^ h) r)
    (hu : HEq (some ⟨q, u⟩ : a.Record s.1 (2 ^ h)) (some ⟨r, v⟩ : a.Record t.1 (2 ^ h))) :
    (⟨s, q.val, u⟩ : Ticket A N h) = ⟨t, r.val, v⟩ := by
  subst t
  have he := Option.some.inj (eq_of_heq hu)
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj he
  rw [eq_of_heq hv]

variable [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  (r : Match A b c s v) (a : Atlas N A M ρ) (h : ℕ) (ha : 0 ∉ A) (hh : a.Room (2 ^ h))
  (p : b.Request A → ℝ) (p' : c.Request A → ℝ)
  (u : (b.policy a p (2 ^ h)).choice) (u' : (c.policy a p' (2 ^ h)).choice)
  (j : Near b s) (hj : j.1 ∈ b.active a p) (hj' : (r.near j).1 ∈ c.active a p')

private theorem packed (n : ℕ) :
    let i : b.active a p := ⟨j.1, hj⟩
    let q := b.localMove a p (2 ^ h) i
    let Y := orders (request b A) (q.put (u i))
    let Z := orders (edge K b) (q.core (u i))
    ∀ x y, (worker b a h ha hh p i).kernel (u i) s n x y =
      (ticket j (b.moveAt a p i) (u i)).run ha
        (fun t => Pin.read x (placeReq A j t.1) t.2)
        (fun t => Pin.read (y ∘ Y.joinLeft Z s) (placeReq A j t.1) t.2)
        (fun t => Pin.read (y ∘ Y.joinRight Z s) (placeEdge K j t.1) t.2) := by
  intro i q Y Z x y
  let X := fun t : Pin (request b A) s × ℕ => Pin.read x t.1 t.2
  let U := fun t : Pin (request b A) s × ℕ => Pin.read (y ∘ Y.joinLeft Z s) t.1 t.2
  let V := fun t : Pin (edge K b) s × ℕ => Pin.read (y ∘ Y.joinRight Z s) t.1 t.2
  refine Eq.trans ?_ (applyMove_value j _ ha (hh _ _ (b.moving a p i).1).1 (b.demand_slot a p i) (u i) X U V)
  apply congrArg₂ ((worker b a h ha hh p i).kernel (u i) s n)
  · funext l
    obtain ⟨l, k, rfl⟩ := Pin.exists_atCopy l
    exact (Pin.read_copy x l k).symm
  · funext l
    rcases l with ⟨l|l, hl⟩
    · exact (Pin.read_copy (y ∘ Y.joinLeft Z s) ⟨l.1.1, ⟨l.2, hl⟩⟩ l.1.2).symm
    · exact (Pin.read_copy (y ∘ Y.joinRight Z s) ⟨l.1.1, ⟨l.2, hl⟩⟩ l.1.2).symm

theorem Match.local_rel
    (hrec : HEq (b.record a p (2 ^ h) u j.1) (c.record a p' (2 ^ h) u' (r.near j).1)) :
    MoveRel r.req r.core (worker b a h ha hh p ⟨j.1, hj⟩)
      (worker c a h ha hh p' ⟨(r.near j).1, hj'⟩) (u ⟨j.1, hj⟩) (u' ⟨(r.near j).1, hj'⟩) := by
  let i : b.active a p := ⟨j.1, hj⟩
  let i' : c.active a p' := ⟨(r.near j).1, hj'⟩
  have ht : ticket j (b.moveAt a p i) (u i) = ticket (r.near j) (c.moveAt a p' i') (u' i') := by
    change HEq (b.record a p (2 ^ h) u i) (c.record a p' (2 ^ h) u' i') at hrec
    rw [b.record_active, c.record_active] at hrec
    exact recorded (r.spot_eq j) (b.live a p i) (c.live a p' i') _ _ hrec
  let q := b.localMove a p (2 ^ h) i
  let q' := c.localMove a p' (2 ^ h) i'
  have htake : Pin.Same r.req q.take q'.take := r.same_req j (Ticket.amount_congr ht false)
  have hput : Pin.Same r.req (q.put (u i)) (q'.put (u' i')) :=
    r.same_req j (Ticket.amount_congr ht true)
  have hcore : Pin.Same r.core (q.core (u i)) (q'.core (u' i')) :=
    r.same_core j (Ticket.amount_congr ht true)
  refine ⟨htake, hput, hcore, fun n x y => ?_⟩
  rw [packed a h ha hh p u j hj n, packed a h ha hh p' u' (r.near j) hj' n]
  let Y := orders (request c A) (q'.put (u' i'))
  let Z := orders (edge K c) (q'.core (u' i'))
  apply Ticket.run_congr ht
  · intro l l' k he
    rw [Pin.read_lift, r.req_eq j l l' he]
  · intro l l' k he
    change Pin.read ((y ∘ Y.joinLeft Z v) ∘ Pin.lift r.req hput) (placeReq A j l) k = _
    rw [Pin.read_lift, r.req_eq j l l' he]
  · intro l l' k he
    change Pin.read ((y ∘ Y.joinRight Z v) ∘ Pin.lift r.core hcore) (placeEdge K j l) k = _
    rw [Pin.read_lift, r.core_eq j l l' he]

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Assembling corresponding interventions at a site

Match only the active centers meeting this site. All other centers
are silent there. Local ordering keys give equal offsets to matching
copies, independently of the order of the other centers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Finset
open scoped Classical

variable {K S I I' : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {N M t t' : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N}
  {s : I} {v : I'}

private def onSite (b : Market I N) (s : I) (U : Finset I) : Finset U :=
  univ.filter (fun i : U => ∃ j, b.name i.val j = s)

private def incident (b : Market I N) (s : I) (U : Finset I) :
    ↥(onSite b s U) ≃ {j : Near b s // j.1 ∈ U} where
  toFun i :=
    let h := (mem_filter.mp i.property).2
    ⟨⟨i.val.val, ⟨h.choose, h.choose_spec⟩⟩, i.val.property⟩
  invFun j := ⟨⟨j.val.1, j.property⟩,
    mem_filter.mpr ⟨mem_univ _, ⟨j.val.2.val, j.val.2.property⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Near.eq_of_fst_eq rfl)

omit [Fintype I] in
private theorem offSite {U : Finset I} {j : U} (hj : j ∉ onSite b s U) :
    ∀ l, b.name j l ≠ s := fun l hl => hj (mem_filter.mpr ⟨mem_univ _, l, hl⟩)

omit [Nonempty S] in
private theorem record_live (b : Market I N) (a : Atlas N A M ρ) (p : b.Request A → ℝ)
    (n : ℕ) (u : (b.policy a p n).choice) (i : I) :
    (b.record a p n u i).isSome = true ↔ i ∈ b.active a p := by
  unfold Market.record
  split <;> simp_all

private theorem Match.live_iff (r : Match A b c s v) (a : Atlas N A M ρ)
    (p : b.Request A → ℝ) (p' : c.Request A → ℝ) (n : ℕ)
    (u : (b.policy a p n).choice) (u' : (c.policy a p' n).choice)
    (j : Near b s) (hr : HEq (b.record a p n u j.1) (c.record a p' n u' (r.near j).1)) :
    j.1 ∈ b.active a p ↔ (r.near j).1 ∈ c.active a p' := by
  have h : (⟨_, b.record a p n u j.1⟩ : Σ i, a.Record i n) =
      ⟨_, c.record a p' n u' (r.near j).1⟩ := Sigma.ext (r.same j) hr
  have he := congrArg (fun x : Σ i, a.Record i n => x.2.isSome) h
  rw [← record_live b a p n u, ← record_live c a p' n u', he]

private theorem pack_agree {J J' : Type} [Fintype J] [Fintype J'] {U : Finset J} {U' : Finset J'}
    (e : ↥U ≃ ↥U') {z key : J → ℕ} {z' key' : J' → ℕ}
    (hkey : ∀ j : ↥U, key j = key' (e j)) (heq : ∀ j : ↥U, z j = z' (e j))
    (h₀ : ∀ j ∉ U, z j = 0) (h₀' : ∀ j ∉ U', z' j = 0)
    (i : ↥U) (k : Fin (z i)) (l : Fin (z' (e i))) (h : k.val = l.val) :
    offset z key i + k.val = offset z' key' (e i) + l.val := by
  rw [h]
  unfold offset
  simp only [sum_filter]
  apply congrArg (· + l.val)
  apply sum_match e
  · intro j
    rw [hkey i, hkey j, heq]
  · intro j hj; rw [h₀ j hj, ite_self]
  · intro j hj; rw [h₀' j hj, ite_self]

theorem Match.perform_rel (r : Match A b c s v) (a : Atlas N A M ρ)
    (g : b.Ports t) (g' : c.Ports t') (hkeys : r.keys g g')
    (h : ℕ) (ha : 0 ∉ A) (hh : a.Room (2 ^ h))
    (p : b.Request A → ℝ) (p' : c.Request A → ℝ)
    (u : (b.policy a p (2 ^ h)).choice) (u' : (c.policy a p' (2 ^ h)).choice)
    (hrec : ∀ j : Near b s, HEq (b.record a p (2 ^ h) u j.1) (c.record a p' (2 ^ h) u' (r.near j).1)) :
    MoveRel r.req r.core (perform b a g h ha hh p) (perform c a g' h ha hh p') u u' := by
  let U := onSite b s (b.active a p)
  let U' := onSite c v (c.active a p')
  let l := incident b s (b.active a p)
  let l' := incident c v (c.active a p')
  have eq (j) := r.live_iff a p p' (2 ^ h) u u' j (hrec j)
  let e : ↥U ≃ ↥U' := l.trans ((r.near.subtypeEquiv eq).trans l'.symm)
  have yes (i : ↥U) : MoveRel r.req r.core (worker b a h ha hh p i.val)
      (worker c a h ha hh p' (e i).val) (u i.val) (u' (e i).val) :=
    r.local_rel a h ha hh p p' u u' (l i).val (l i).property ((eq _).mp (l i).property) (hrec _)
  have no (i) (hi : i ∉ U) := silent_move b a h ha hh p u i (offSite hi)
  have no' (i) (hi : i ∉ U') := silent_move c a h ha hh p' u' i (offSite hi)
  have key (x : Pin (request b A) s) (i : ↥U) :
      b.position a p g x.1 i.val = c.position a p' g' (r.req x).1 (e i).val := hkeys (l i).val x
  refine MoveRel.parallel (b.allocation a p (2 ^ h) g) (c.allocation a p' (2 ^ h) g') e yes no no' ?_ ?_ ?_
  · intro j i k k' he
    exact pack_agree e (key i) (fun w => (yes w).take i) (fun w hw => (no w hw).take i)
      (fun w hw => (no' w hw).take (r.req i)) j k k' he
  · intro j i k k' he
    exact pack_agree e (key i) (fun w => (yes w).put i) (fun w hw => (no w hw).put i)
      (fun w hw => (no' w hw).put (r.req i)) j k k' he
  · intro j i k k' he
    exact pack_agree e (key := fun _ => 0) (key' := fun _ => 0) (fun _ => rfl) (fun w => (yes w).core i) (fun w hw => (no w hw).core i)
      (fun w hw => (no' w hw).core (r.core i)) j k k' he

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# A matched replay identifies the local operator at every scale
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Match

open Spectral Routing
open scoped Classical

variable {K S I I' : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {N M t t' : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} {b : Market I N} {c : Market I' N}
  {s : I} {v : I'} (f : Match A b c s v) (a : Atlas N A M ρ)
  (g : b.Ports t) (g' : c.Ports t') (h : ℕ) (ha : 0 ∉ A) (hh : a.Room (2 ^ h)) (μ d : ℕ)

theorem replay_rel (hs : f.keys g g')
    (hd : f.depots g g') (hr : b.ready A d) (hr' : c.ready A d) (hc : UniformCap N A M)
    {k : ℕ} {z : b.Request A → ℕ} {y : c.Request A → ℕ}
    {u : b.Path a μ d (2 ^ h) k z} {w : c.Path a μ d (2 ^ h) k y}
    (he : f.Replay a μ d (2 ^ h) k z y u w) :
    RunRel f.req f.core (fun z => terminal A d M b g z hr hc)
      (fun z => terminal A d M c g' z hr' hc)
      (Q := b.decision a μ d (2 ^ h)) (Q' := c.decision a μ d (2 ^ h))
      (fun z => perform b a g h ha hh (b.stockPrice (M := M) μ d z))
      (fun z => perform c a g' h ha hh (c.stockPrice (M := M) μ d z))
      (L := b.payload A) (L' := c.payload A) k u w := by
  induction k generalizing z y with
  | zero => exact f.terminal_rel hd he d M hr hr' hc
  | succ k ih => exact ⟨f.perform_rel a g g' hs h ha hh _ _ u.1 w.1 he.2.1, ih he.2.2⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol.Match
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Routing.PartitionsPlane -/

section
/-! A motion along a subspace may freely permute the auxiliary labels. -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {k V J : Type} [Field k] [AddCommGroup V] [Module k V]

abbrev Labels (V : Type) (I A : J → Type) (j : J) := (I j → V) × A j

def motion (I A : J → Type) (S : Submodule k V) :
    Subgroup (∀ j, Equiv.Perm (Labels V I A j)) where
  carrier := {g | ∀ j x i, (g j x).1 i - x.1 i ∈ S}
  one_mem' := by simp
  mul_mem' {g h} hg hh j x i := by
    simpa using S.add_mem (hg j (h j x) i) (hh j x i)
  inv_mem' {g} hg j x i := by
    simpa using S.neg_mem (hg j ((g j).symm x) i)

theorem motion_mono (I A : J → Type) {S T : Submodule k V} (h : S ≤ T) :
    motion I A S ≤ motion I A T :=
  fun _ hg j x i => h (hg j x i)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Flags of projective points and lines

An ordered basis in each vector plane identifies its directions with the
same slope parameters used by the affine graph.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

abbrev Flat (d : ℕ) := { S : Submodule K V // Module.finrank K S = d }
abbrev VPoint := Flat K V 1
abbrev VPlane := Flat K V 2
abbrev VFlag := VPlane K V × Option K

instance [Finite V] (d : ℕ) : Fintype (Flat K V d) := by
  haveI : Finite (Submodule K V) :=
    Finite.of_injective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
  exact Fintype.ofFinite _

variable {K V}

theorem flat_nonempty {d : ℕ} (h : d ≤ Module.finrank K V) : Nonempty (Flat K V d) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨⟨_, (finrank_span_eq_card hf).trans (Fintype.card_fin _)⟩⟩

variable [Finite V]

def planeChart (P : VPlane K V) : (Fin 2 → K) ≃ₗ[K] P.1 :=
  LinearEquiv.ofFinrankEq _ _ (by simp [P.2])

private def ray : Option K → Fin 2 → K
  | none => ![0, 1]
  | some t => ![1, t]

private theorem ray_ne_zero (d : Option K) : ray d ≠ 0 := by
  intro h
  cases d with
  | none => simpa [ray] using congrFun h 1
  | some t => simpa [ray] using congrFun h 0

def dir (P : VPlane K V) (d : Option K) : VPoint K V :=
  ⟨Submodule.span K {((planeChart P (ray d) : P.1) : V)}, finrank_span_singleton (by
    simpa using (planeChart P).map_ne_zero_iff.mpr (ray_ne_zero d))⟩

def flagPoint (i : VFlag K V) : VPoint K V := dir i.1 i.2

theorem dir_le (P : VPlane K V) (d : Option K) : (dir P d).1 ≤ P.1 :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (planeChart P (ray d)).2

theorem mem_dir (P : VPlane K V) (d : Option K) (w : Fin 2 → K) :
    (planeChart P w : V) ∈ (dir P d).1 ↔ projection w d = 0 := by
  change (planeChart P w : V) ∈ Submodule.span K {(planeChart P (ray d) : V)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have eq : c • ray d = w := (planeChart P).injective (by
      rw [map_smul]
      exact Subtype.ext hc)
    rw [← eq]
    cases d <;> simp [projection, ray, mul_comm]
  · intro h
    suffices ∃ c : K, c • ray d = w by
      obtain ⟨c, rfl⟩ := this
      exact ⟨c, by simp⟩
    cases d with
    | none =>
      refine ⟨w 1, ?_⟩
      funext i
      fin_cases i <;> simp [ray, show w 0 = 0 from h]
    | some s =>
      refine ⟨w 0, ?_⟩
      funext i
      have hh : w 1 = s * w 0 := sub_eq_zero.mp h
      fin_cases i <;> simp [ray, hh, mul_comm]

theorem dir_injective (P : VPlane K V) : Function.Injective (dir P) := by
  intro d e he
  have h := (mem_dir P e (ray d)).mp (he ▸ Submodule.mem_span_singleton_self _)
  cases d <;> cases e <;> simp [projection, ray, sub_eq_zero] at *
  assumption

theorem exists_dir (P : VPlane K V) (p : VPoint K V) (h : p.1 ≤ P.1) :
    ∃ d, dir P d = p := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank K p.1 by rw [p.2]; decide)
  let w := (planeChart P).symm ⟨v, h v.2⟩
  have hw : (planeChart P w : V) = v := by simp [w]
  have zero_proj : ∃ d : Option K, projection w d = 0 := by
    by_cases h0 : w 0 = 0
    · exact ⟨none, h0⟩
    · exact ⟨some (w 1 / w 0), by simp [projection, h0]⟩
  obtain ⟨d, hd⟩ := zero_proj
  have hdir : (v : V) ∈ (dir P d).1 := hw ▸ (mem_dir P d w).mpr hd
  have hv' : (v : V) ≠ 0 := fun he => hv (Subtype.ext he)
  have unique (q : VPoint K V) (hq : (v : V) ∈ q.1) : Submodule.span K {(v : V)} = q.1 :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hq)
      ((finrank_span_singleton hv').trans q.2.symm)
  exact ⟨d, Subtype.ext ((unique _ hdir).symm.trans (unique p v.2))⟩

private def planesAt (p : VPoint K V) :
    {i : VFlag K V // flagPoint i = p} ≃
      {S : Submodule K V // Module.finrank K S = 2 ∧ p.1 ≤ S} := by
  let f (i : {i : VFlag K V // flagPoint i = p}) :
      {S : Submodule K V // Module.finrank K S = 2 ∧ p.1 ≤ S} :=
    ⟨i.1.1.1, i.1.1.2, (congrArg Subtype.val i.2).symm.le.trans (dir_le i.1.1 i.1.2)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨P, d⟩, hd⟩ ⟨⟨Q, e⟩, he⟩ h
    have hpq := congrArg Subtype.val h
    have hPQ : P = Q := Subtype.ext hpq
    subst Q
    have hde : d = e := dir_injective P (hd.trans he.symm)
    subst e
    rfl
  · rintro ⟨S, hs, h⟩
    obtain ⟨d, hd⟩ := exists_dir ⟨S, hs⟩ p h
    exact ⟨⟨(⟨S, hs⟩, d), hd⟩, rfl⟩

private theorem same_degree (p q : VPoint K V) :
    Nonempty ({i : VFlag K V // flagPoint i = p} ≃ {i : VFlag K V // flagPoint i = q}) := by
  let f := LinearEquiv.ofFinrankEq p.1 q.1 (p.2.trans q.2.symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  let e := Submodule.orderIsoMapComap g
  have he (S : Submodule K V) : Module.finrank K (e S) = Module.finrank K S :=
    g.finrank_map_eq S
  have hm : e p.1 = q.1 := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((he _).trans (p.2.trans q.2.symm))
    rintro _ ⟨x, hx, rfl⟩
    change g x ∈ q.1
    rw [← hg ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).2
  refine ⟨(planesAt p).trans ((e.toEquiv.subtypeEquiv ?_).trans (planesAt q).symm)⟩
  intro S
  change (_ ∧ _) ↔ Module.finrank K (e S) = 2 ∧ q.1 ≤ e S
  rw [he, ← hm, e.le_iff_le]

theorem surjective_flagPoint (h : 2 ≤ Module.finrank K V) :
    Function.Surjective (flagPoint (K := K) (V := V)) := by
  intro p
  obtain ⟨P⟩ := flat_nonempty h
  let i : VFlag K V := (P, none)
  obtain ⟨e⟩ := same_degree (flagPoint i) p
  exact ⟨_, (e ⟨i, rfl⟩).2⟩

variable (K V)

def projectiveDegree := Nat.card (VFlag K V) / Nat.card (VPoint K V)

variable {K V} [Fintype K]

theorem projective_point_degree [DecidableEq (VPoint K V)] (p : VPoint K V) :
    #{i : VFlag K V | flagPoint i = p} = projectiveDegree K V := by
  have eqn (q : VPoint K V) : #{i : VFlag K V | flagPoint i = q} =
      #{i : VFlag K V | flagPoint i = p} := by
    obtain ⟨e⟩ := same_degree q p
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  have h := sum_fiberwise univ (flagPoint (K := K) (V := V)) (fun _ => 1 : VFlag K V → ℕ)
  simp only [card_univ, eqn, sum_const, smul_eq_mul, mul_one] at h
  have : Nonempty (VPoint K V) := ⟨p⟩
  rw [projectiveDegree, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h,
    Nat.mul_div_cancel_left _ Fintype.card_pos]

theorem projective_plane_degree [DecidableEq (VPlane K V)] (P : VPlane K V) :
    #{i : VFlag K V | i.1 = P} = Fintype.card K + 1 := by
  rw [← Fintype.card_subtype, ← Fintype.card_option]
  apply Fintype.card_congr
  exact { toFun := fun i => i.1.2
          invFun := fun d => ⟨(P, d), rfl⟩
          left_inv := fun i => Subtype.ext (Prod.ext i.2.symm rfl)
          right_inv := fun _ => rfl }

theorem projective_incidence [DecidableEq (VPlane K V)] {Y : Type*} [MetricSpace Y]
    (C : Comparison Y) (x : VPoint K V → Y) (y : VPlane K V → Y) (o : Y)
    (hq : 100 ≤ Fintype.card K)
    (h : SecantBound flagPoint Prod.fst x o (projectiveDegree K V - 1)) :
    9 * (∑ i, (dist o (x (flagPoint i)) ^ 2 + dist o (y i.1) ^ 2)) ≤
      10 * ∑ i, dist (x (flagPoint i)) (y i.1) ^ 2 := by
  classical
  refine incidence_bound C flagPoint Prod.fst x y o (Nat.succ_pos _)
    projective_point_degree projective_plane_degree ?_ h
  rw [Nat.mul_comm 100]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (le_trans hq (Nat.le_succ _))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Affine partitions from independent evaluations

The linear map is an auxiliary address coordinate and varies independently
in every fiber. Independence of the parameters makes the joint name map
surjective. Its kernel supplies the residual product coordinate.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical

variable {J : Type} (k V : Type) (X C U R : J → Type)
  [Field k] [AddCommGroup V] [Module k V]
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

private abbrev Point (V : Type) := Fin 2 → V

private abbrev AddressFromPartitionsAffine (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] := Point W × (V →ₗ[k] W)

/-- Coordinates for a plane, with base, plane position, linear map and spare label. -/
abbrev PlaneChart := ∀ i, X i ≃ C i × (AddressFromPartitionsAffine k V (U i) × R i)

namespace PlaneChart

variable {k V X C U R} (s : PlaneChart k V X C U R)

def base (i : J) (x : X i) := (s i x).1

def origin (i : J) (x : X i) : C i × (Fin 2 → U i) := (s.base i x, (s i x).2.1.1)

/-- The inverse shear evaluates the affine name at a given address. -/
def shear (p : Fin 2 → V) (i : J) : Equiv.Perm (X i) :=
  (s i).symm.permCongr ((Equiv.refl _).prodCongr
    ((Equiv.prodCongrLeft (fun u : V →ₗ[k] U i => Equiv.subRight (fun j => u (p j)))).prodCongr
      (Equiv.refl _)))

theorem shear_mem (p : Fin 2 → V) : s.shear p ∈ preserving s.base := by
  intro i x
  simp [shear, base]

private theorem origin_shear (p : Point V) (i : J) (x : X i) :
    s.origin i ((s.shear p i).symm x) =
      (s.base i x, fun j => (s i x).2.1.1 j + (s i x).2.1.2 (p j)) := by
  let y := s i x
  change s.origin i ((s i).symm
    (y.1, ((fun j => y.2.1.1 j + y.2.1.2 (p j)), y.2.1.2), y.2.2)) = _
  simp only [origin, base, Equiv.apply_symm_apply, y]

def projected (t : Option k) (i : J) (x : X i) :=
  (s.base i x, projection (s i x).2.1.1 t)

theorem shear_line (p q : Fin 2 → V) (t : Option k) (h : projection p t = projection q t) :
    (s.shear p)⁻¹ * s.shear q ∈ preserving (s.projected t) := by
  intro i x
  have aux (r : Point V) (y : X i) :
      s.projected t i ((s.shear r i).symm y) =
        (s.base i y, projection (s i y).2.1.1 t + (s i y).2.1.2 (projection r t)) := by
    change ((s.origin i _).1, projection (s.origin i _).2 t) = _
    rw [origin_shear]
    cases t with
    | none => rfl
    | some t =>
      simp only [projection, smul_add, map_sub, map_smul]
      congr 1
      abel
  change s.projected t i ((s.shear p i).symm (s.shear q i x)) = _
  rw [aux, h, ← aux, Equiv.symm_apply_apply]

private abbrev Draw (d : ℕ) (W : Type) := Fin d → Point W
private abbrev Sample (d : ℕ) := (Fin d ⊕ Fin d) × Fin 2

variable {d : ℕ}

private def coordinates : Draw d V × Draw d V ≃ (Sample d → V) :=
  (Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => Point V)).symm.trans
    (Equiv.curry _ _ _).symm

variable {W : Type} [AddCommGroup W] [Module k W]

private def names (p : Draw d V) : AddressFromPartitionsAffine k V W →+ Draw d W where
  toFun x i j := x.1 j + x.2 (p i j)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_add_add_comm]

private def joint (p : Draw d V × Draw d V) : AddressFromPartitionsAffine k V W →+ Draw d W × Draw d W :=
  (names p.1).prod (names p.2)

private theorem joint_surj (p : Draw d V × Draw d V)
    (h : LinearIndependent k (coordinates p)) :
    Function.Surjective (joint (k := k) (W := W) p) := by
  intro y
  let b := Module.Basis.span h
  obtain ⟨f, hf⟩ := (b.constr k (coordinates y)).exists_extend
  have he (i : Sample d) : f (coordinates p i) = coordinates y i := by
    have hi := DFunLike.congr_fun hf (b i)
    rw [b.constr_basis] at hi
    simpa [b] using hi
  refine ⟨(0, f), Prod.ext ?_ ?_⟩
  · funext i j
    change 0 + f (p.1 i j) = y.1 i j
    rw [zero_add]
    exact he (.inl i, j)
  · funext i j
    change 0 + f (p.2 i j) = y.2 i j
    rw [zero_add]
    exact he (.inr i, j)

private noncomputable def split {A B : Type} [AddGroup A] [AddGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : A ≃ B × f.ker :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (AddMonoidHom.fiberEquivKerOfSurjective hf))

variable [Fintype V] [∀ i, Fintype (U i)] [∀ i, Fintype (R i)]

variable {G : Type} [Group G] (M : PermSystem X G)

private theorem independent_bridges (p : Draw d V × Draw d V)
    (h : LinearIndependent k (coordinates p)) :
    Bridges (M.pull (preserving s.origin)) (M.pull (preserving s.base)) (M.fixed ∘ s.shear ∘ p.1) (M.fixed ∘ s.shear ∘ p.2) := by
  let A i := Draw d (U i)
  let B i := A i × ((joint (k := k) (W := U i) p).ker × R i)
  have (i : J) : Finite (V →ₗ[k] U i) :=
    Finite.of_injective (fun f : V →ₗ[k] U i => (f : V → U i)) DFunLike.coe_injective
  let (i : J) : Fintype (B i) := Fintype.ofFinite _
  let e (i : J) : X i ≃ C i × (A i × B i) := (s i).trans ((Equiv.refl _).prodCongr
    ((((split _ (joint_surj (W := U i) p h)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)).trans (Equiv.prodAssoc _ _ _)))
  apply M.bridges_of_product s.base s.origin _ _ e (fun _ _ => rfl)
  · intro j i x y hb ha
    simp only [Function.comp_apply, origin_shear]
    exact Prod.ext hb (congrFun ha j)
  · intro j i x y hb ha
    simp only [Function.comp_apply, origin_shear]
    exact Prod.ext hb (congrFun (congrArg Prod.fst ha) j)

/-- At least half of all pairs of lists can be matched with a third list.
The same affine parameters work for every instance and every base fiber. -/
theorem half_bridges [Fintype k] (hd : 4 * d < Module.finrank k V) :
    Fintype.card ((Fin d → Fin 2 → V) × (Fin d → Fin 2 → V)) ≤
      2 * (Finset.univ.filter fun p : (Fin d → Fin 2 → V) × (Fin d → Fin 2 → V) =>
        Bridges (M.pull (preserving s.origin)) (M.pull (preserving s.base)) (M.fixed ∘ s.shear ∘ p.1) (M.fixed ∘ s.shear ∘ p.2)).card := by
  have hdim : Fintype.card (Sample d) < Module.finrank k V := by
    simp only [Sample, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [Fintype.card_congr (coordinates (d := d) (V := V))]
  refine (half_independent k V _ hdim).trans (Nat.mul_le_mul_left 2 ?_)
  apply Finset.card_le_card_of_injOn (coordinates (d := d) (V := V)).symm
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact independent_bridges s M _ (by simpa using hv)
  · exact (coordinates (d := d) (V := V)).symm.injective.injOn

theorem half_bridges_one [Fintype k] (hd : 4 < Module.finrank k V) :
    Fintype.card ((Fin 2 → V) × (Fin 2 → V)) ≤
      2 * (Finset.univ.filter fun p : (Fin 2 → V) × (Fin 2 → V) =>
        Bridges (M.pull (preserving s.origin)) (M.pull (preserving s.base))
          (fun _ : Fin 1 => M.fixed (s.shear p.1)) (fun _ => M.fixed (s.shear p.2))).card := by
  let u := Equiv.funUnique (Fin 1) (Fin 2 → V)
  rw [← Fintype.card_congr (u.prodCongr u)]
  refine (s.half_bridges M (d := 1) hd).trans (Nat.mul_le_mul_left 2 ?_)
  apply Finset.card_le_card_of_injOn (u.prodCongr u)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have he (x : Fin 1 → Fin 2 → V) : M.fixed ∘ s.shear ∘ x = fun _ => M.fixed (s.shear (u x)) := by
      funext i
      rw [Subsingleton.elim i default]
      rfl
    rw [he, he] at hp
    exact hp
  · exact (u.prodCongr u).injective.injOn

end PlaneChart
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A secant-preserving affine chart of finite projective space

Choose three linear functionals successively, avoiding finitely many
hyperplanes at each step. The first does not vanish on representatives,
the second separates their normalized first coordinates, and the third
rules out spurious incidences.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

private theorem point_le_point {p q : VPoint K V} (h : p.1 ≤ q.1) : p = q :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (p.2.trans q.2.symm))

private theorem sup_rank (p q : VPoint K V) (h : p ≠ q) :
    Module.finrank K ↥(p.1 ⊔ q.1) = 2 := by
  have hlt : p.1 ⊓ q.1 < p.1 :=
    lt_of_le_of_ne inf_le_left (fun e => h (point_le_point (e.symm.le.trans inf_le_right)))
  have hint := Submodule.finrank_lt_finrank_of_lt hlt
  have he := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
  rw [p.2] at hint he
  rw [q.2] at he
  omega

theorem joining_plane (p q : VPoint K V) (h : p ≠ q) :
    ∃! P : VPlane K V, p.1 ≤ P.1 ∧ q.1 ≤ P.1 := by
  have hr := sup_rank p q h
  refine ⟨⟨_, hr⟩, ⟨le_sup_left, le_sup_right⟩, fun P hP => ?_⟩
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (sup_le hP.1 hP.2) (hr.trans P.2.symm)).symm

private theorem exists_rep (p : VPoint K V) :
    ∃ v : V, v ≠ 0 ∧ Submodule.span K {v} = p.1 := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank K p.1 by rw [p.2]; decide)
  have hv' : (v : V) ≠ 0 := fun e => hv (Subtype.ext e)
  exact ⟨v, hv', Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr v.2) ((finrank_span_singleton hv').trans p.2.symm)⟩

private def rep (p : VPoint K V) : V := (exists_rep p).choose

private theorem rep_mem (p : VPoint K V) (S : Submodule K V) :
    rep p ∈ S ↔ p.1 ≤ S := by
  rw [← (exists_rep p).choose_spec.2, Submodule.span_singleton_le_iff_mem]
  rfl

variable (F : Type*) [Field F] [Algebra K F]

private def evalRep (p : VPoint K V) : Module.Dual F (V →ₗ[K] F) where
  toFun f := f (rep p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem separate (p : VPoint K V) (S : Submodule K V) (h : ¬ p.1 ≤ S) :
    ∃ f : V →ₗ[K] F, evalRep F p f ≠ 0 ∧ S ≤ f.ker := by
  have hn := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S (rep p)).mp
    (mt (rep_mem p S).mp h)
  push Not at hn
  obtain ⟨f, hf, hne⟩ := hn
  refine ⟨(Algebra.linearMap K F).comp f, ?_, ?_⟩
  · exact (map_ne_zero (algebraMap K F)).mpr hne
  · intro v hv
    change algebraMap K F (f v) = 0
    rw [(Submodule.mem_dualAnnihilator f).mp hf v hv, map_zero]

variable [Infinite F]

private theorem chart_abscissa :
    ∃ f g : V →ₗ[K] F, (∀ p : VPoint K V, f (rep p) ≠ 0) ∧
      Function.Injective (fun p : VPoint K V => g (rep p) / f (rep p)) := by
  have hn (p : VPoint K V) : ∃ f, evalRep F p f ≠ 0 := by
    obtain ⟨f, hf, _⟩ := separate F p ⊥ (fun h =>
      (exists_rep p).choose_spec.1 ((rep_mem p ⊥).mpr h))
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (evalRep F) hn
  let u (p : VPoint K V) := (f (rep p))⁻¹ • evalRep F p
  have hu (p : VPoint K V) (a : V →ₗ[K] F) : u p a = a (rep p) / f (rep p) := by
    simp [u, evalRep, div_eq_inv_mul]
  let D := {pq : VPoint K V × VPoint K V // pq.1 ≠ pq.2}
  let m (i : D) := u i.1.1 - u i.1.2
  have hm (i : D) : ∃ a, m i a ≠ 0 := by
    obtain ⟨⟨p, q⟩, hpq⟩ := i
    obtain ⟨a, ha, hz⟩ := separate F p q.1 (fun h => hpq (point_le_point h))
    have hz' : a (rep q) = 0 := hz ((rep_mem q _).mpr le_rfl)
    refine ⟨a, ?_⟩
    change u p a - u q a ≠ 0
    rw [hu, hu, hz', zero_div, sub_zero]
    exact div_ne_zero ha (hf p)
  obtain ⟨g, hg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists m hm
  refine ⟨f, g, hf, fun p q h => ?_⟩
  by_contra hn
  apply hg ⟨(p, q), hn⟩
  exact sub_eq_zero.mpr ((hu p g).trans (h.trans (hu q g).symm))

/-- A generic affine chart containing all the marked points. -/
theorem projective_chart :
    ∃ (a : VPoint K V → Fin 2 → F) (l : VPlane K V → Option F × F),
      Function.Injective a ∧ Function.Injective l ∧
      ∀ p P, projection (a p) (l P).1 = (l P).2 ↔ p.1 ≤ P.1 := by
  obtain ⟨f, g, hf, hg⟩ := chart_abscissa (K := K) (V := V) F
  let u (p : VPoint K V) := g (rep p) / f (rep p)
  let v (p : VPoint K V) := (f (rep p))⁻¹ • evalRep F p
  have hv (p : VPoint K V) (h : V →ₗ[K] F) : v p h = h (rep p) / f (rep p) := by
    simp [v, evalRep, div_eq_inv_mul]
  let p₀ (P : VPlane K V) := dir P none
  let p₁ (P : VPlane K V) := dir P (some 0)
  have ne (P : VPlane K V) : p₀ P ≠ p₁ P := (dir_injective P).ne (by simp)
  let s (P : VPlane K V) := (u (p₀ P) - u (p₁ P))⁻¹ • (v (p₀ P) - v (p₁ P))
  let b (P : VPlane K V) := v (p₀ P) - u (p₀ P) • s P
  let test (p : VPoint K V) (P : VPlane K V) := v p - u p • s P - b P
  let D := {i : VPoint K V × VPlane K V // ¬ i.1.1 ≤ i.2.1}
  have ht (i : D) : ∃ h, test i.1.1 i.1.2 h ≠ 0 := by
    obtain ⟨⟨p, P⟩, hn⟩ := i
    obtain ⟨h, hp, hP⟩ := separate F p P.1 hn
    have h₀ : h (rep (p₀ P)) = 0 := hP ((rep_mem _ _).mpr (dir_le P none))
    have h₁ : h (rep (p₁ P)) = 0 := hP ((rep_mem _ _).mpr (dir_le P (some 0)))
    refine ⟨h, ?_⟩
    simpa [test, b, s, hv, h₀, h₁] using div_ne_zero (show h (rep p) ≠ 0 from hp) (hf p)
  obtain ⟨h, hh⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : D => test i.1.1 i.1.2) ht
  have eqn (p : VPoint K V) (P : VPlane K V) :
      v p h - s P h * u p = b P h ↔ p.1 ≤ P.1 := by
    constructor
    · intro he
      by_contra hn
      apply hh ⟨(p, P), hn⟩
      change v p h - u p * s P h - b P h = 0
      rw [mul_comm (u p), he, sub_self]
    · intro hp
      let k := h - s P h • g - b P h • f
      have iff_ker (q : VPoint K V) :
          v q h - s P h * u q = b P h ↔ q.1 ≤ k.ker := by
        rw [← rep_mem, hv]
        change h (rep q) / f (rep q) - s P h * (g (rep q) / f (rep q)) = b P h ↔
          h (rep q) - s P h * g (rep q) - b P h * f (rep q) = 0
        rw [← mul_div_assoc, ← sub_div, div_eq_iff (hf q), sub_eq_zero]
      have h₀ : (p₀ P).1 ≤ k.ker := (iff_ker _).mp (by simp [b, mul_comm])
      have h₁ : (p₁ P).1 ≤ k.ker := by
        apply (iff_ker _).mp
        have he : (u (p₀ P) - u (p₁ P)) * s P h = v (p₀ P) h - v (p₁ P) h := by
          have hn : u (p₀ P) - u (p₁ P) ≠ 0 := sub_ne_zero.mpr (hg.ne (ne P))
          simp [s, hn]
        change v (p₁ P) h - s P h * u (p₁ P) = v (p₀ P) h - u (p₀ P) * s P h
        linear_combination he
      apply (iff_ker _).mpr
      have hs : (p₀ P).1 ⊔ (p₁ P).1 = P.1 :=
        Submodule.eq_of_le_of_finrank_eq (sup_le (dir_le P none) (dir_le P (some 0)))
          ((sup_rank _ _ (ne P)).trans P.2.symm)
      rw [← hs] at hp
      exact hp.trans (sup_le h₀ h₁)
  let a (p : VPoint K V) := ![u p, v p h]
  let l (P : VPlane K V) := (some (s P h), b P h)
  have iff_mem (p : VPoint K V) (P : VPlane K V) :
      projection (a p) (l P).1 = (l P).2 ↔ p.1 ≤ P.1 := eqn p P
  refine ⟨a, l, fun _ _ he => hg (congrFun he 0), ?_, iff_mem⟩
  intro P Q he
  have hm (d : Option K) : (dir P d).1 ≤ Q.1 := by
    rw [← iff_mem, ← he, iff_mem]
    exact dir_le P d
  exact (joining_plane _ _ (ne P)).unique ⟨dir_le P none, dir_le P (some 0)⟩
    ⟨hm none, hm (some 0)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Plane actions on address families

Write ordinary addresses as lists of vectors. For each vector plane,
choose a complement and express every vector in the associated coordinates.
The partition names then recover the motion subgroups for the plane,
the zero subspace, and its individual directions.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {J : Type} (k W : Type) [Field k] [AddCommGroup W] [Module k W]
  (I R : J → Type)

abbrev Aux (j : J) := (W →ₗ[k] I j → k) × R j

instance auxFintype [Fintype k] [Fintype W] [∀ j, Fintype (I j)]
    [∀ j, Fintype (R j)] (j : J) : Fintype (Aux k W I R j) := by
  haveI : Finite (W →ₗ[k] I j → k) :=
    Finite.of_injective (fun f : W →ₗ[k] I j → k => (f : W → I j → k)) DFunLike.coe_injective
  exact Fintype.ofFinite _

variable {k W} {V : Type} [AddCommGroup V] [Module k V] [Fintype V]

private def planeCoords (P : VPlane k V) (T : Submodule k V) (hT : IsCompl T P.1) :
    V ≃ₗ[k] T × (Fin 2 → k) :=
  (T.prodEquivOfIsCompl P.1 hT).symm.trans
    ((LinearEquiv.refl k T).prodCongr (planeChart P).symm)

private theorem plane_mem (P : VPlane k V) (T : Submodule k V) (hT : IsCompl T P.1)
    (x y : V) : (planeCoords P T hT x).1 = (planeCoords P T hT y).1 ↔ x - y ∈ P.1 := by
  rw [← sub_eq_zero, ← Prod.fst_sub, ← map_sub]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero T P.1 hT

private def chartLabels {T : Type} (c : V ≃ T × (Fin 2 → k)) :
    PlaneChart k W (Labels V I (Aux k W I R)) (fun j => I j → T) (fun j => I j → k) R :=
  fun j =>
    { toFun := fun x => (fun i => (c (x.1 i)).1, ((fun t i => (c (x.1 i)).2 t), x.2.1), x.2.2)
      invFun := fun y => (fun i => c.symm (y.1 i, fun t => y.2.1.1 t i), y.2.1.2, y.2.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }

theorem PermSystem.motion_plane_action [Fintype k] [Fintype W] [∀ j, Fintype (I j)]
    [∀ j, Fintype (R j)] {G : Type} [Group G]
    (M : PermSystem (Labels V I (Aux k W I R)) G) (P : VPlane k V) (hW : 4 < Module.finrank k W) :
    ∃ σ, PlaneAction (M.pull (motion I (Aux k W I R) (⊥ : Submodule k V)))
      (M.pull (motion I (Aux k W I R) P.1)) (fun t => M.pull (motion I (Aux k W I R) (dir P t).1))
      (affineGraph (K := k) (V := W)) σ := by
  classical
  obtain ⟨T, hT⟩ := P.1.exists_isCompl
  let c := planeCoords P T hT.symm
  let s := chartLabels (W := W) I R c.toEquiv
  have hP : preserving s.base = motion I (Aux k W I R) P.1 := by
    ext g
    constructor
    · intro hg j x i
      exact (plane_mem P T hT.symm _ _).mp (congrFun (hg j x) i)
    · intro hg j x
      funext i
      exact (plane_mem P T hT.symm _ _).mpr (hg j x i)
  have h0 : preserving s.origin = motion I (Aux k W I R) (⊥ : Submodule k V) := by
    ext g
    constructor
    · intro hg j x i
      rw [Submodule.mem_bot, sub_eq_zero]
      apply c.injective
      exact Prod.ext (congrFun (congrArg Prod.fst (hg j x)) i)
        (funext fun t => congrFun (congrFun (congrArg Prod.snd (hg j x)) t) i)
    · intro hg j x
      have hx : (g j x).1 = x.1 := funext fun i => sub_eq_zero.mp (hg j x i)
      exact congrArg (fun y => (fun i => (c (y i)).1, fun t i => (c (y i)).2 t)) hx
  have hL (t : Option k) : preserving (s.projected t) ≤ motion I (Aux k W I R) (dir P t).1 := by
    intro g hg j x i
    let u := (g j x).1 i
    let v := x.1 i
    have hm := (plane_mem P T hT.symm u v).mp (congrFun (congrArg Prod.fst (hg j x)) i)
    let z : P.1 := ⟨u - v, hm⟩
    have hz : (c (u - v)).2 = (planeChart P).symm z := by
      change (planeChart P).symm ((T.prodEquivOfIsCompl P.1 hT.symm).symm (z : V)).2 = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
    have hp : projection (c u).2 t = projection (c v).2 t := by
      have hp := congrFun (congrArg Prod.snd (hg j x)) i
      cases t <;> exact hp
    have h : projection ((planeChart P).symm z) t = 0 := by
      rw [← hz, map_sub, Prod.snd_sub]
      cases t <;> simp only [projection, Pi.sub_apply, smul_sub] at hp ⊢
      · exact sub_eq_zero.mpr hp
      · linear_combination hp
    simpa only [LinearEquiv.apply_symm_apply] using (mem_dir P t _).mpr h
  refine ⟨M.fixed ∘ s.shear, ?_, ?_, ?_⟩
  · intro a t
    rw [Function.comp_apply, M.read_fixed, ← hP]
    exact s.shear_mem a
  · intro a a' d d' h
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    refine ⟨rfl, fun t => ?_⟩
    simp only [map_mul, map_inv, Function.comp_apply, M.read_fixed]
    exact hL d (s.shear_line a a' d hp)
  · rw [← h0, ← hP]
    exact s.half_bridges_one M hW

theorem motion_plane_action [Fintype k] [Fintype W] [∀ j, Fintype (I j)]
    [∀ j, Fintype (R j)] (P : VPlane k V) (hW : 4 < Module.finrank k W) :
    ∃ σ, PlaneAction (motion I (Aux k W I R) (⊥ : Submodule k V))
      (motion I (Aux k W I R) P.1) (fun t => motion I (Aux k W I R) (dir P t).1)
      (affineGraph (K := k) (V := W)) σ := by
  simpa only [PermSystem.full_pull] using
    PermSystem.motion_plane_action I R (PermSystem.full (Labels V I (Aux k W I R))) P hW

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-! Incidence of affine points with lines in the base-field directions. -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def affineParam (k : Option K × V) (v : V) : Fin 2 → V :=
  match k.1 with
  | none => ![k.2, v]
  | some s => ![v, k.2 + s • v]

private def affineCoord (a : Fin 2 → V) : Option K → V
  | none => a 1
  | some _ => a 0

private def affineFiber (k : Option K × V) :
    V ≃ {i : (Fin 2 → V) × Option K // affineGraph i = k} where
  toFun v := ⟨(affineParam k v, k.1), by
    rcases k with ⟨_ | s, b⟩ <;> simp [affineGraph, projection, affineParam]⟩
  invFun i := affineCoord i.1.1 i.1.2
  left_inv v := by rcases k with ⟨_ | s, b⟩ <;> rfl
  right_inv i := by
    rcases i with ⟨⟨a, d⟩, rfl⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    funext j
    cases d <;> fin_cases j <;> simp [affineParam, affineGraph, projection, affineCoord]

variable [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]

theorem affine_line_degree (k : Option K × V) :
    #{i | affineGraph i = k} = Fintype.card V := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (affineFiber k).symm

omit [Field K] [AddCommGroup V] [Module K V] [DecidableEq K] in
theorem affine_point_degree (a : Fin 2 → V) :
    #{i : (Fin 2 → V) × Option K | i.1 = a} = Fintype.card K + 1 := by
  rw [← Fintype.card_subtype, ← Fintype.card_option]
  apply Fintype.card_congr
  exact { toFun := fun i => i.1.2
          invFun := fun d => ⟨(a, d), rfl⟩
          left_inv := fun i => Subtype.ext (Prod.ext i.2.symm rfl)
          right_inv := fun _ => rfl }

theorem affine_incidence {Y : Type*} [MetricSpace Y] (C : Comparison Y)
    (x : (Fin 2 → V) → Y) (y : Option K × V → Y) (o : Y)
    (hq : 100 ≤ Fintype.card K)
    (h : SecantBound Prod.fst (affineGraph (K := K)) x o (Fintype.card V)) :
    9 * (∑ i, (dist o (x i.1) ^ 2 + dist o (y (affineGraph i)) ^ 2)) ≤
      10 * ∑ i, dist (x i.1) (y (affineGraph i)) ^ 2 := by
  refine incidence_bound C Prod.fst affineGraph x y o Fintype.card_pos
    affine_point_degree affine_line_degree ?_ h
  exact Nat.mul_le_mul_right _ (le_trans hq (Nat.le_add_right _ _))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! Both incidence estimates follow from the same secant bound. -/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]
variable {F Y : Type*} [Field F] [MetricSpace Y]

theorem Secants.projective_widths {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    [Infinite F] [Algebra K F] (S : Secants F Y) (x : VPoint K V → Y) (o : Y)
    (ho : Bary x o) : SecantBound flagPoint Prod.fst x o (projectiveDegree K V - 1) := by
  obtain ⟨a, k, ha, hk, hc⟩ := projective_chart (K := K) (V := V) F
  have hmem (P : VPlane K V) : k P ∈ secantLines a := by
    apply (mem_secantLines ha _).mpr
    exact ⟨dir P none, dir P (some 0), (dir_injective P).ne (by simp),
      (hc _ _).mpr (dir_le _ _), (hc _ _).mpr (dir_le _ _)⟩
  have hfull (b : Option F × F) (hb : b ∈ secantLines a) : ∃ P, k P = b := by
    obtain ⟨i, j, hij, hi, hj⟩ := (mem_secantLines ha b).mp hb
    obtain ⟨P, ⟨hiP, hjP⟩, _⟩ := joining_plane i j hij
    refine ⟨P, ?_⟩
    rw [eq_through (ha.ne hij) hi hj]
    exact eq_through (ha.ne hij) ((hc _ _).mpr hiP) ((hc _ _).mpr hjP)
  have hi (p : VPoint K V) (P : VPlane K V) :
      projection (a p) (k P).1 = (k P).2 ↔ ∃ i, flagPoint i = p ∧ i.1 = P := by
    rw [hc]
    constructor
    · intro h
      obtain ⟨d, hd⟩ := exists_dir P p h
      exact ⟨(P, d), hd, rfl⟩
    · rintro ⟨⟨P, d⟩, rfl, rfl⟩
      exact dir_le _ _
  have hn (p : VPoint K V) : (pointSecants a p).card ≤ projectiveDegree K V - 1 + 1 := by
    let T := ({i : VFlag K V | flagPoint i = p} : Finset _)
    have hT : pointSecants a p ⊆ T.image (fun i => k i.1) := by
      intro b hb
      obtain ⟨hb, hp⟩ := mem_filter.mp hb
      obtain ⟨P, rfl⟩ := hfull b hb
      obtain ⟨i, hip, rfl⟩ := (hi p P).mp hp
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hip⟩, rfl⟩
    have ht := (card_le_card hT).trans card_image_le
    rw [show T.card = _ from projective_point_degree p] at ht
    omega
  have he : Function.Injective (fun i : VFlag K V => (flagPoint i, i.1)) := by
    rintro ⟨P, d⟩ ⟨Q, e⟩ h
    have hPQ : P = Q := congrArg Prod.snd h
    subst Q
    have hde : d = e := dir_injective P (congrArg Prod.fst h)
    exact Prod.ext rfl hde
  exact S.widths a k ha hk hn hmem flagPoint Prod.fst he hi x o ho

theorem Secants.projective {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    [Infinite F] [Algebra K F] (S : Secants F Y) (C : Comparison Y)
    (hq : 100 ≤ Fintype.card K) : Incidence Y (flagPoint (K := K) (V := V)) Prod.fst := by
  exact fun x y o ho => projective_incidence C x y o hq (S.projective_widths x o ho)

theorem Secants.affine_widths {W : Type} [Field W] [Fintype W] [Algebra K W] [Algebra W F]
    (S : Secants F Y) (x : (Fin 2 → W) → Y) (o : Y) (ho : Bary x o) :
    SecantBound Prod.fst (affineGraph (K := K)) x o (Fintype.card W) := by
  let f := algebraMap W F
  let g := algebraMap K W
  let a (w : Fin 2 → W) (i : Fin 2) := f (w i)
  let k (l : Option K × W) := (l.1.map (f ∘ g), f l.2)
  have ha : Function.Injective a := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have hk : Function.Injective k := by
    intro i j h
    have hd : i.1.map (f ∘ g) = j.1.map (f ∘ g) := congrArg Prod.fst h
    have hi : f i.2 = f j.2 := congrArg Prod.snd h
    exact Prod.ext (Option.map_injective (f.injective.comp g.injective) hd) (f.injective hi)
  have hc (w : Fin 2 → W) (d : Option K) :
      projection (a w) (d.map (f ∘ g)) = f (projection w d) := by
    cases d <;> simp [a, g, projection, Algebra.smul_def]
  have hi (p : Fin 2 → W) (l : Option K × W) :
      projection (a p) (k l).1 = (k l).2 ↔
        ∃ i, i.1 = p ∧ affineGraph i = l := by
    change projection (a p) (l.1.map (f ∘ g)) = f l.2 ↔ _
    rw [hc, f.injective.eq_iff]
    constructor
    · exact fun h => ⟨(p, l.1), rfl, Prod.ext rfl h⟩
    · rintro ⟨⟨p, d⟩, rfl, rfl⟩
      rfl
  have he : Function.Injective (fun i : (Fin 2 → W) × Option K => (i.1, affineGraph i)) := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun v => v.2.1) h
    exact Prod.ext h₁ h₂
  have hmem (l : Option K × W) : k l ∈ secantLines a := by
    have hm : 1 < #{i | affineGraph i = l} := by
      rw [affine_line_degree]
      exact Fintype.one_lt_card
    obtain ⟨i, hi', j, hj, hij⟩ := one_lt_card.mp hm
    replace hi' := (mem_filter.mp hi').2
    replace hj := (mem_filter.mp hj).2
    exact (mem_secantLines ha _).mpr ⟨i.1, j.1,
      fun h => hij (he (Prod.ext h (hi'.trans hj.symm))),
      (hi _ _).mpr ⟨i, rfl, hi'⟩, (hi _ _).mpr ⟨j, rfl, hj⟩⟩
  have hd (u v : Fin 2 → W) : (through (a u) (a v)).1 = (through u v).1.map f := by
    by_cases h : u 0 = v 0
    · simp [through, a, h]
    · simp [through, a, h, f.injective.ne h]
  have hn (p : Fin 2 → W) : (pointSecants a p).card ≤ Fintype.card W + 1 := by
    let line (d : Option W) := (d.map f, projection (a p) (d.map f))
    have hs : pointSecants a p ⊆ univ.image line := by
      intro l hl
      obtain ⟨hl, hp⟩ := mem_filter.mp hl
      obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hl
      refine mem_image.mpr ⟨(through i j).1, mem_univ _, ?_⟩
      dsimp only [line]
      rw [← hd, hp]
    simpa using (card_le_card hs).trans card_image_le
  exact S.widths a k ha hk hn hmem Prod.fst affineGraph he hi x o ho

theorem Secants.affine {W : Type} [Field W] [Fintype W] [Algebra K W] [Algebra W F]
    (S : Secants F Y) (C : Comparison Y) (hq : 100 ≤ Fintype.card K) :
    Incidence Y Prod.fst (affineGraph (K := K) (V := W)) := by
  exact fun x y o ho => affine_incidence C x y o hq (S.affine_widths x o ho)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.Private.Install -/

/-! # Splitting a homogeneous state into consecutive groups of species -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Chunk

open Finset Plant
variable {M d e : ℕ}

abbrev Shape (M e : ℕ) := {b : Fin M → Fin (e + 1) // ∑ i, (b i).val = e}

abbrev Cells (d : ℕ) (b : Shape M e) := ∀ i, Level d (b.val i).val

def join (u : Fin M → Wedge d) : Wedge (M * d) :=
  pack (fun i => slice (u (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)

def split (u : Wedge (M * d)) (i : Fin M) : Wedge d :=
  pack (fun j => slice u (finProdFinEquiv (i, j)))

@[simp] theorem split_join (u : Fin M → Wedge d) (i : Fin M) : split (join u) i = u i := by
  simp only [split, join, slice_pack, Equiv.symm_apply_apply, pack_slice]

@[simp] theorem join_split (u : Wedge (M * d)) : join (split u) = u := by
  simp only [join, split, slice_pack, Prod.mk.eta, Equiv.apply_symm_apply, pack_slice]

theorem energy_join (u : Fin M → Wedge d) : energy (join u).val = ∑ i, energy (u i).val := by
  rw [join, energy_pack, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, ← energy_pack, pack_slice]

def put (v : Σ b : Shape M e, Cells d b) : Level (M * d) e :=
  ⟨join (fun i => (v.2 i).val), by
    rw [energy_join]
    exact (sum_congr rfl fun i _ => (v.2 i).property).trans v.1.property⟩

def states (M d e : ℕ) : (Σ b : Shape M e, Cells d b) ≃ Level (M * d) e := by
  refine Equiv.ofBijective put ⟨?_, ?_⟩
  · rintro ⟨b, x⟩ ⟨c, y⟩ h
    have he (i) : (x i).val = (y i).val := by
      simpa only [put, split_join] using congrArg (fun u => split u.val i) h
    have : b = c := Subtype.ext (funext fun i => Fin.ext <|
      (x i).property.symm.trans ((congrArg (fun t => energy t.val) (he i)).trans (y i).property))
    subst c
    rw [show x = y from funext fun i => Subtype.ext (he i)]
  · intro u
    have he : ∑ i, energy (split u.val i).val = e := by rw [← energy_join, join_split, u.property]
    let b : Shape M e := ⟨fun i => ⟨energy (split u.val i).val, Nat.lt_succ_of_le (by
      exact (single_le_sum (fun i _ => Nat.zero_le (energy (split u.val i).val)) (mem_univ i)).trans_eq he)⟩, he⟩
    exact ⟨⟨b, fun i => ⟨split u.val i, rfl⟩⟩, Subtype.ext (join_split _)⟩

theorem states_val (b : Shape M e) (x : Cells d b) :
    (states M d e ⟨b, x⟩).val = join (fun i => (x i).val) := rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Chunk
end

section
/-! # Splitting a sphere into smaller spheres at prescribed chunk energies -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Chunk

open Finset Plant
variable {A F : Type*} [Field F] {M d : ℕ}

private theorem expand (z : A → F) (xs : A → Wedge d) (l : List A) :
    wick fieldKernel (bundle z xs l) =
      (-1 : F) ^ shuffle (fun i j => energy (slice (xs i) j).val) (List.finRange d) l *
        ∏ j, wick fieldKernel (bundle z (fun i => slice (xs i) j) l) := by
  have h := wick_species z (fun i j => slice (xs i) j) (fun i j => energy (slice (xs i) j).val)
    (fun i j => (energy_mod_two _).symm) l
  simp only [pack_slice] at h
  exact h

private theorem energy_slices (x : Wedge d) : ∑ j, energy (slice x j).val = energy x.val := by
  rw [← energy_pack, pack_slice]

/-- The sign is determined by the outer index of chunk energies. -/
theorem wick_chunks (z : A → F) (e : A → ℕ) (b : ∀ i, Shape M (e i))
    (u : ∀ i, Cells d (b i)) (l : List A) :
    wick fieldKernel (bundle z (fun i => (states M d (e i) ⟨b i, u i⟩).val) l) =
      (-1 : F) ^ shuffle (fun i j => ((b i).val j).val) (List.finRange M) l *
        ∏ j, wick fieldKernel (bundle z (fun i => (u i j).val) l) := by
  let xs (i : A) := join (fun j => (u i j).val)
  have he (i j k) : slice (xs i) (finProdFinEquiv (j, k)) = slice (u i j).val k := by
    simp only [xs, join, slice_pack, Equiv.symm_apply_apply]
    exact congrArg (fun j => slice (u i j).val k) (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k)))
  simp only [states_val]
  change wick fieldKernel (bundle z xs l) = _
  rw [expand, shuffle_blocks, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [he, energy_slices, show ∀ i j, energy (u i j).val.val = ((b i).val j).val
    from fun i j => (u i j).property, pow_add, ← prod_pow_eq_pow_sum, mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j _ => (expand z (fun i => (u i j).val) l).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Chunk
end

/-! # Binary widths of a homogeneous leg and its chunks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Chunk

open Finset Real

def width (d e : ℕ) := ⌈4 * sqrt ((d : ℝ) * e)⌉₊

theorem width_le (d e : ℕ) : (width d e : ℝ) ≤ 4 * sqrt ((d : ℝ) * e) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem card_le (d e : ℕ) : Fintype.card (Level d e) ≤ 2 ^ width d e := by
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have hcost : 2 * sqrt ((d : ℝ) * e) ≤ width d e * log 2 := by
    have h := mul_le_mul (Nat.le_ceil (4 * sqrt ((d : ℝ) * e))) hlog (by norm_num) (by positivity)
    unfold width
    linarith
  have h := (card_level d e).trans (exp_le_exp.mpr hcost)
  rw [exp_nat_mul, exp_log (by norm_num)] at h
  exact_mod_cast h

theorem total_width {M e : ℕ} (d : ℕ) (b : Shape M e) :
    (∑ i, (width d (b.val i).val : ℝ)) ≤ 4 * sqrt ((M : ℝ) * d * e) + M := by
  let f i := sqrt ((d : ℝ) * (b.val i).val)
  have hs : ∑ i, f i ≤ sqrt ((M : ℝ) * d * e) := by
    apply (le_sqrt (by unfold f; positivity) (by positivity)).mpr
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    have h (i) : f i ^ 2 = (d : ℝ) * (b.val i).val := sq_sqrt (by positivity)
    rw [card_univ, Fintype.card_fin]
    simp only [h, ← mul_sum, ← Nat.cast_sum, b.2, mul_assoc]
  calc
    _ ≤ ∑ i, (4 * f i + 1) := sum_le_sum fun i _ => width_le d _
    _ = 4 * (∑ i, f i) + M := by simp [sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith

end OAI.LinearAlgebra.MatrixExponent.Sphere.Chunk
end

/-!
# Private spheres as universal tensors

Give each leg twice the target width. A spectral point can transmit
the target from the same auxiliary position used in the sphere lower
bound. The cost of transmitting a binary common label shows that the
extra width supplies a strict margin, uniform in the spectral point.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Sphere Spectral Finset Filter

variable {F K A : Type} [Field F] [Field K] [Algebra F K]
  [Fintype A] [DecidableEq A] [Nonempty A]

theorem map_kernel {r : ℕ} (x y : Site F r) :
    algebraMap F K (fieldKernel x y) =
      fieldKernel (algebraMap F K x.1, x.2) (algebraMap F K y.1, y.2) := by
  simp [fieldKernel, Sphere.coeff, apply_ite (algebraMap F K)]

omit [DecidableEq A] in
theorem map_sphere (z : A → F) (e : A → ℕ) :
    Tensor.map (algebraMap F K) (sphereTensor z e) =
      sphereTensor (algebraMap F K ∘ z) e := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [Raw.coeff_map, Raw.coeff_ofTable, Raw.coeff_ofTable]
  change algebraMap F K (sphereForm z e x) = sphereForm (algebraMap F K ∘ z) e x
  change States 1 e at x
  unfold sphereForm
  rw [wick_hom]
  simp only [map_kernel, Function.comp_apply]

/-- The largest doubled energy of a leg at the given width cap. -/
def cap (t : ℝ) : ℕ := ⌊(t / entropy) ^ 2⌋₊

theorem cap_iff {t : ℝ} (ht : 0 ≤ t) (e : ℕ) : e ≤ cap t ↔ width e ≤ t := by
  unfold cap width
  rw [Nat.le_floor_iff (sq_nonneg _), mul_comm, ← le_div_iff₀ entropy_pos,
    Real.sqrt_le_iff, and_iff_right (div_nonneg ht entropy_pos.le)]

abbrev Bounds (a : A → ℝ) := (i : A) → Fin (cap (a i) + 1)

/-- The direct sum over the allowed energy profiles. -/
def universalSphere (z : A → F) (a : A → ℝ) : Tensor F A :=
  ∑ e : Bounds a, sphereTensor z (fun i => (e i).val)

private theorem universal_contains (z : A → F) (a : A → ℝ) (e : A → ℕ)
    (h : ∀ i, e i ≤ cap (a i)) : sphereTensor z e ≤ universalSphere z a := by
  classical
  let j : Bounds a := fun i => ⟨e i, Nat.lt_succ_of_le (h i)⟩
  unfold universalSphere
  rw [← sum_erase_add _ _ (mem_univ j)]
  have he := Tensor.add_le_add_right 0
    (∑ t ∈ univ.erase j, sphereTensor z (fun i => (t i).val)) (sphereTensor z e) (Tensor.zero_le _)
  rwa [zero_add] at he

private theorem universal_nonzero (z : A → F) (a : A → ℝ) : universalSphere z a ≠ 0 := by
  intro hz
  have he := universal_contains z a (fun _ => 0) (fun _ => Nat.zero_le _)
  rw [hz] at he
  have hv := le_antisymm he (Tensor.zero_le _)
  apply sphereForm_vacuum z
  funext x
  exact (Raw.coeff_ofTable _ _ x).symm.trans ((Tensor.ofRaw_eq_zero _).mp hv x)

theorem of_prices (z : A → F) (n : ℕ) (hn : 0 < n) (a : A → ℝ) (ε : ℝ)
    (hε : 0 < ε) (ha : ∀ i, 2 * ε ≤ a i)
    (price : ∀ f : Tensor K A →+* ℝ, Monotone f →
      ∃ g : Tensor K (A ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∃ e : A → ℕ, (∀ i, width (e i) ≤ n * (2 * a i)) ∧
          n * ((∑ i, 2 * a i * Tensor.dist g (.inl i) (.inr ())) - ε) ≤
            Real.log (f (sphereTensor (algebraMap F K ∘ z) e)))
    (U : Raw F A) (hU : ∀ i, Real.log (Fintype.card (U.leg i)) ≤ n * a i) :
    ∃ C : ℕ, ∀ d : ℕ, (Tensor.ofRaw U) ^ d ≤
      (C : Tensor F A) * (universalSphere z (fun i => n * (2 * a i))) ^ d := by
  classical
  let V := universalSphere z (fun i => n * (2 * a i))
  have hv : V ≠ 0 := universal_nonzero _ _
  apply Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hv
  intro f hf
  let p := NNReal.toRealHom.comp f
  have hp : Monotone p := fun _ _ h => hf h
  change p (Tensor.ofRaw U) < p V
  have hv' : 0 < p V := zero_lt_one.trans_le (Tensor.value_one_le hp hv)
  by_cases hz : Tensor.ofRaw U = 0
  · simpa [hz] using hv'
  have hu' : 0 < p (Tensor.ofRaw U) := zero_lt_one.trans_le (Tensor.value_one_le hp hz)
  obtain ⟨p', hp', he⟩ := Tensor.extend_field_real (L := K) p hp
  obtain ⟨g, hg, he', e, hw, hl⟩ := price p' hp'
  let v i := Tensor.dist g (.inl i) (.inr ())
  have hb (i) : 0 ≤ v i := Tensor.dist_nonneg g hg _ _
  let E := ∑ i, a i * v i
  have energy_low : 2 * ε ≤ E := calc
    _ ≤ 2 * ε * ∑ i, v i :=
      le_mul_of_one_le_right (by positivity) (Tensor.preparation_lower hg he')
    _ = ∑ i, 2 * ε * v i := mul_sum _ _ _
    _ ≤ E := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hb i)
  have hprep := Tensor.preparation hg (U.map (algebraMap F K))
  rw [he', ← Tensor.map_ofRaw, he] at hprep
  have upper : Real.log (p (Tensor.ofRaw U)) ≤ n * E := hprep.trans (by
    unfold E
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    change v i * Real.log (Fintype.card (U.leg i)) ≤ _
    calc
      _ ≤ v i * (n * a i) := mul_le_mul_of_nonneg_left (hU i) (hb i)
      _ = _ := by ring)
  have hmul : (∑ i, 2 * a i * v i) = 2 * E := by simp only [E, mul_sum, mul_assoc]
  change (n : ℝ) * ((∑ i, 2 * a i * v i) - ε) ≤ _ at hl
  rw [hmul, ← map_sphere, he] at hl
  have hgap : (n : ℝ) * E < Real.log (p (sphereTensor z e)) :=
    (mul_lt_mul_of_pos_left (by linarith) (Nat.cast_pos.mpr hn)).trans_le hl
  have hcap : sphereTensor z e ≤ V := universal_contains _ _ e fun i =>
    (cap_iff ((width_nonneg (e i)).trans (hw i)) _).mpr (hw i)
  have hpos : 0 < p (sphereTensor z e) := by
    by_cases h : sphereTensor z e = 0
    · simp only [h, map_zero, Real.log_zero] at hgap
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg n) (by linarith)) hgap).elim
    · exact zero_lt_one.trans_le (Tensor.value_one_le hp h)
  exact (Real.log_lt_log_iff hu' hv').mp
    ((upper.trans_lt hgap).trans_le (Real.log_le_log hpos (hp hcap)))

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! # Local matrices implementing a private state on each chosen profile -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Spectral Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

abbrev Selector (widths : A → ℝ) (C d : ℕ) := Fin C × (Fin d → Bounds widths)

abbrev leg {widths : A → ℝ} {C d : ℕ} (v : Selector widths C d) (i : A) :=
  ∀ j, Level 1 (v.2 j i).val

def sources (z : A → F) {widths : A → ℝ} {C d : ℕ} (v : Selector widths C d)
    (x : ∀ i, leg v i) : F :=
  ∏ j, sphereForm z (fun i => (v.2 j i).val) (fun i => x i j)

private theorem expand_source (z : A → F) (widths : A → ℝ) (C d : ℕ) :
    (C : Tensor F A) * universalSphere z widths ^ d =
      ∑ v : Selector widths C d, Tensor.ofRaw (Raw.ofTable (leg v) (sources z v)) := by
  classical
  let T (e : Bounds widths) := sphereTensor z (fun i => (e i).val)
  have hd : universalSphere z widths ^ d = ∑ w : Fin d → Bounds widths, ∏ j, T (w j) := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) (w : Bounds widths) => T w)]
    simp [T, universalSphere]
  rw [hd, Fintype.sum_prod_type]
  have he (i : Fin C) (v : Fin d → Bounds widths) :
      Tensor.ofRaw (Raw.ofTable (leg (i, v)) (sources z (i, v))) = ∏ j, T (v j) :=
    (Tensor.product_tables (fun j a => Level 1 (v j a).val)
      (fun j => sphereForm z (fun a => (v j a).val))).symm
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The common selector is internal. Once it is fixed, each map can
read only the state at its own site across the selected blocks. -/
theorem local_matrices (z : A → F) (widths : A → ℝ) (C d : ℕ)
    (X : A → Type) [∀ i, Fintype (X i)] (J : (∀ i, X i) → F)
    (h : (Tensor.ofRaw (Raw.ofTable X J)) ^ d ≤ (C : Tensor F A) * universalSphere z widths ^ d) :
    ∃ L : (v : Selector widths C d) → (i : A) → (Fin d → X i) → leg v i → F,
      ∀ x : (i : A) → Fin d → X i, (∏ j, J (fun i => x i j)) =
        ∑ v, ∑ y : ∀ i, leg v i, (∏ i, L v i (x i) (y i)) * sources z v y := by
  classical
  have target := Tensor.product_tables (fun _ : Fin d => X) (fun _ => J)
  simp only [prod_const, card_univ, Fintype.card_fin] at target
  rw [target, expand_source] at h
  obtain ⟨L, hL⟩ := (Raw.restriction_sum_iff _ _ _).mp h
  refine ⟨L, fun x => ?_⟩
  have e := hL x
  erw [Raw.coeff_ofTable] at e
  rw [e]
  refine sum_congr rfl fun v _ => ?_
  unfold Raw.applyLocal
  rw [Raw.expand]
  refine sum_congr rfl fun y _ => ?_
  erw [Raw.coeff_ofTable]

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! # Uniform comparison with the direct sum of bounded sphere levels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Sphere Spectral Filter

variable {F K A : Type} [Field F] [Field K] [Algebra F K] [Infinite K]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- Under shared-parameter pricing over an infinite extension, all the
restrictions are over the original field. Their multiplicative overhead
can depend on the target, but not on the tensor power. -/
theorem universal (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z)
    (a : A → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Raw F A, (∀ i, Real.log (Fintype.card (U.leg i)) ≤ n * a i) →
      ∃ C : ℕ, ∀ d : ℕ, (Tensor.ofRaw U) ^ d ≤
        (C : Tensor F A) * (universalSphere z (fun i => n * (2 * a i))) ^ d := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  have he := (bounded_forms K).weighted sync
  have hz' : Function.Injective (algebraMap F K ∘ z) := (algebraMap F K).injective.comp hz
  have hw := prescribed_widths he (wireProbe K) _ hz' (fun j => 2 * a j)
    (fun j => mul_pos (by norm_num) (ha j)) (half_pos (ha i))
  filter_upwards [hw, eventually_gt_atTop 0] with n hn hpos
  exact of_prices z n hpos a _ (half_pos (ha i))
    (fun j => by linarith [hi j (Finset.mem_univ j)]) hn

/-- The same width at every mark suffices for a block of binary rows. -/
theorem binary_matrices (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z) :
    ∀ᶠ b : ℕ in atTop, ∀ J : (A → Fin b → Bool) → F,
      ∃ C : ℕ, ∀ d : ℕ, ∃ L : (v : Selector (fun _ : A => 2 * (b : ℝ)) C d) →
          (i : A) → (Fin d → Fin b → Bool) → leg v i → F,
        ∀ x : A → Fin d → Fin b → Bool, (∏ j, J (fun i => x i j)) =
          ∑ v, ∑ y : ∀ i, leg v i, (∏ i, L v i (x i) (y i)) * sources z v y := by
  filter_upwards [universal sync z hz (fun _ => 1) (by simp)] with b h
  intro J
  obtain ⟨C, hC⟩ := h (Raw.ofTable (fun _ => Fin b → Bool) J) (by
    intro i
    change Real.log (Fintype.card (Fin b → Bool)) ≤ (b : ℝ) * 1
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  refine ⟨C, fun d => local_matrices z _ C d _ J ?_⟩
  simpa only [mul_one, mul_comm (b : ℝ)] using hC d

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! # A private sphere on the packed species -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Sphere Plant
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A] [Field F]

/-- Push independent finite sums forward along site maps. Different
preimages of one local label contribute additively. -/
theorem local_push {X Y : A → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (f : ∀ i, X i → Y i) (w : ∀ i, X i → F) (T : (∀ i, Y i) → F) :
    (∑ y : ∀ i, Y i, (∏ i, ∑ x, if f i x = y i then w i x else 0) * T y) =
      ∑ x : ∀ i, X i, (∏ i, w i (x i)) * T (fun i => f i (x i)) := by
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single (fun i => f i (x i))]
  · simp
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi)), zero_mul]

variable {a : A → ℝ} {C d : ℕ}

def profile (v : Selector a C d) (i : A) : ℕ := ∑ j, (v.2 j i).val

def packed (v : Selector a C d) (i : A) (x : leg v i) : Level d (profile v i) :=
  ⟨Plant.pack (fun j => (x j).val), by rw [Plant.energy_pack]; exact sum_congr rfl (fun j _ => (x j).2)⟩

def value {r : ℕ} (z : A → F) {e : A → ℕ} (x : States r e) : F :=
  wick fieldKernel (bundle z (fun i => (x i).val) univ.toList)

omit [DecidableEq A] in
private theorem one_species (z : A → F) (e : A → ℕ) (x : States 1 e) :
    value z x = sphereForm z e x := by
  unfold sphereForm
  rw [← wick_map fieldKernel (fun i : A × Mode 1 => (z i.1, i.2))]
  simp [value, bundle, inputs, marksAt, List.map_flatMap, Function.comp_def]

def parity (v : Selector a C d) : ℕ :=
  shuffle (fun i j => (v.2 j i).val) (List.finRange d) univ.toList

omit [DecidableEq A] in
theorem packed_value (z : A → F) (v : Selector a C d) (x : ∀ i, leg v i) :
    sources z v x = (-1 : F) ^ parity v * value z (fun i => packed v i (x i)) := by
  have hp (i j) : (x i j).val.val.length % 2 = (v.2 j i).val % 2 :=
    (energy_mod_two _).symm.trans (congrArg (· % 2) (x i j).2)
  have h := wick_species z (fun i j => (x i j).val) (fun i j => (v.2 j i).val) hp univ.toList
  change value z (fun i => packed v i (x i)) = (-1 : F) ^ parity v *
    ∏ j, value z (fun i => x i j) at h
  rw [h, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, sources, one_species]

/-- Pack the product of selected one-species spaces into prescribed
levels of a single private sphere. The order sign is fixed by the selector. -/
theorem local_packed (z : A → F) (v : Selector a C d) (L : ∀ i, leg v i → F) :
    (∑ y : ∀ i, leg v i, (∏ i, L i (y i)) * sources z v y) =
      (-1 : F) ^ parity v * ∑ y : States d (profile v),
        (∏ i, ∑ x, if packed v i x = y i then L i x else 0) * value z y := by
  refine Eq.trans ?_ (congrArg ((-1 : F) ^ parity v * ·) (local_push (packed v) L (value z)).symm)
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [packed_value, mul_left_comm]

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-!
# Realizing the signed joint state

The signature exchanging blocks depends only on their occupancy counts
at each mark. Include these counts in the common selector and check
them locally. The signature within a block is part of its input table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical
variable {F K A : Type} [Field F] [Fintype A] [DecidableEq A] {n d b C : ℕ}

/-- The coefficient across all species after ordering by marks. -/
def signed (rows : List A) (J : (A → Bool) → F) (x : A → Fin n → Bool) :=
  (-1 : F) ^ shuffle (fun i j => (x i j).toNat) (List.finRange n) rows *
    ∏ j, J (fun i => x i j)

def blocks (x : Fin (d * b) → Bool) (j : Fin d) (k : Fin b) := x (finProdFinEquiv (j, k))

def counts (x : Fin (d * b) → Bool) (j : Fin d) : Fin (b + 1) :=
  ⟨∑ k, (blocks x j k).toNat, Nat.lt_succ_of_le (calc
    _ ≤ ∑ _ : Fin b, 1 := sum_le_sum fun k _ => by cases blocks x j k <;> decide
    _ = b := by simp)⟩

theorem sum_counts (x : Fin (d * b) → Bool) :
    ∑ j, (counts x j).val = energy (occupancy x).val := by
  rw [energy_occupancy, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

abbrev Counts (A : Type) (b d : ℕ) := A → Fin d → Fin (b + 1)

def inter (rows : List A) (m : Counts A b d) :=
  shuffle (fun i j => (m i j).val) (List.finRange d) rows

omit [Fintype A] [DecidableEq A] in
theorem signed_blocks (rows : List A) (J : (A → Bool) → F) (x : A → Fin (d * b) → Bool) :
    signed rows J x = (-1 : F) ^ inter rows (fun i => counts (x i)) *
      ∏ j, signed rows J (fun i => blocks (x i) j) := by
  rw [signed, shuffle_blocks, pow_add, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [signed, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc, inter, counts, blocks]

abbrev Selection (A : Type) (b C d : ℕ) :=
  Counts A b d × Selector (fun _ : A => 2 * (b : ℝ)) C d

def energyA (v : Selection A b C d) (i : A) := ∑ j, (v.1 i j).val

abbrev energyB (v : Selection A b C d) := profile v.2

def sign (rows : List A) (v : Selection A b C d) := inter rows v.1 + parity v.2

/-- The only coupling between distinct marks, beyond the private sphere
itself, is the common selection. Both energies are known from it. -/
theorem private_joint [Field K] [Infinite K] [Algebra F K] [Nonempty A]
    (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z) :
    ∀ᶠ b : ℕ in atTop, ∀ (rows : List A) (J : (A → Bool) → F),
      ∃ C : ℕ, ∀ d : ℕ,
        ∃ L : (v : Selection A b C d) → (i : A) → (Fin (d * b) → Bool) → Level d (energyB v i) → F,
          (∀ v i x y, L v i x y ≠ 0 → energy (occupancy x).val = energyA v i) ∧
          ∀ x : A → Fin (d * b) → Bool, signed rows J x =
            ∑ v, (-1 : F) ^ sign rows v *
              ∑ y : States d (energyB v), (∏ i, L v i (x i) (y i)) * value z y := by
  filter_upwards [binary_matrices sync z hz] with b hb
  intro rows J
  obtain ⟨C, hC⟩ := hb (signed rows J)
  refine ⟨C, fun d => ?_⟩
  obtain ⟨L, hL⟩ := hC d
  let W (v : Selection A b C d) (i : A) (x : Fin (d * b) → Bool) (y : Level d (energyB v i)) : F :=
    if v.1 i = counts x then ∑ k, if packed v.2 i k = y then L v.2 i (blocks x) k else 0 else 0
  refine ⟨W, ?_, ?_⟩
  · intro v i x y h
    have e : v.1 i = counts x := by by_contra! h'; simp [W, h'] at h
    rw [energyA, e, sum_counts]
  intro x
  let m i := counts (x i)
  rw [signed_blocks, hL, mul_sum, Fintype.sum_prod_type (α₁ := Counts A b d), Fintype.sum_eq_single m]
  · refine sum_congr rfl fun v _ => ?_
    rw [local_packed z v (fun i => L v i (blocks (x i)))]
    simp only [sign, m, W, ↓reduceIte, pow_add, mul_assoc]
  · intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    apply sum_eq_zero
    intro v _
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro y _
    rw [prod_eq_zero (mem_univ i) (by simp [W, m] at hi ⊢; exact fun he => (hi he).elim), zero_mul]

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! # Energy and selector costs of the private sphere -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Sphere Filter
variable {A : Type} {b C d : ℕ}

/-- Absolute constant for the private energy bound. -/
def energyConstant := ⌈(2 / entropy) ^ 2⌉₊

theorem cap_le (b : ℕ) : cap (2 * (b : ℝ)) ≤ energyConstant * b ^ 2 := by
  have ht := Nat.floor_le (sq_nonneg (2 * (b : ℝ) / entropy))
  change (cap (2 * (b : ℝ)) : ℝ) ≤ _ at ht
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  refine ht.trans ?_
  rw [mul_div_right_comm, mul_pow]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)

theorem energyA_le (v : Selection A b C d) (i : A) : energyA v i ≤ d * b := by
  unfold energyA
  calc
    _ ≤ ∑ _ : Fin d, b := sum_le_sum fun j _ => Nat.le_of_lt_succ (v.1 i j).isLt
    _ = _ := by simp

theorem energyB_le (v : Selection A b C d) (i : A) :
    energyB v i ≤ d * (energyConstant * b ^ 2) := by
  unfold energyB profile
  calc
    _ ≤ ∑ _ : Fin d, energyConstant * b ^ 2 := sum_le_sum fun j _ =>
      (Nat.le_of_lt_succ (v.2.2 j i).isLt).trans (cap_le b)
    _ = _ := by simp

variable (A) [Fintype A] [DecidableEq A]

private theorem card_selection (b C d : ℕ) :
    Fintype.card (Selection A b C d) =
      C * (((b + 1) * (cap (2 * (b : ℝ)) + 1)) ^ Fintype.card A) ^ d := by
  simp only [Selection, Selector, Counts, Bounds, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, mul_pow, ← pow_mul]
  ac_rfl

omit [DecidableEq A] in
private theorem selector_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      (((b + 1) * (cap (2 * (b : ℝ)) + 1) : ℕ) : ℝ) ^ Fintype.card A ≤ Real.exp (ε * b) := by
  let m := Fintype.card A
  let t := 2 * ((energyConstant : ℝ) + 1)
  have ht : 0 ≤ t := by unfold t; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop (3 * m) hε).const_mul_left (t ^ m)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (h.bound zero_lt_one)]
    with b hb h
  have hb' : 1 ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hcap : (cap (2 * (b : ℝ)) : ℝ) ≤ energyConstant * (b : ℝ) ^ 2 := by exact_mod_cast cap_le b
  have h' : t ^ m * (b : ℝ) ^ (3 * m) ≤ Real.exp (ε * b) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using h
  push_cast
  calc
    _ ≤ ((2 * (b : ℝ)) * (((energyConstant : ℝ) + 1) * b ^ 2)) ^ m := by
      gcongr
      · linarith
      · nlinarith
    _ = t ^ m * (b : ℝ) ^ (3 * m) := by rw [pow_mul, ← mul_pow]; congr 1; unfold t; ring
    _ ≤ _ := h'

/-- Any prescribed selector rate is available by choosing the block
size first and then the number of blocks. -/
theorem selector_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ C : ℕ, ∀ᶠ d : ℕ in atTop,
      (Fintype.card (Selection A b C d) : ℝ) ≤ Real.exp (ε * d * b) := by
  filter_upwards [selector_rate A (half_pos hε), eventually_gt_atTop 0] with b h hb
  intro C
  let v := ε / 2 * (b : ℝ)
  have hv : 0 < v := mul_pos (half_pos hε) (Nat.cast_pos.mpr hb)
  have hd := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hv)
  filter_upwards [hd.eventually_ge_atTop (C : ℝ)] with d hd
  rw [card_selection, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc
    _ ≤ Real.exp (v * d) * (Real.exp v) ^ d :=
      mul_le_mul hd (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; unfold v; ring

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! # Both spheres have prescribed total energies at every auxiliary mark -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical

variable {F K A : Type} [Field F] [Fintype A] [DecidableEq A] {r b C d : ℕ}

/-- Push the supported occupancy assignments onto the prescribed energy
level. The equality check is on the full ordered wedge. -/
private theorem push_level (e : A → ℕ) (c : A → (Fin r → Bool) → F)
    (hc : ∀ i x, c i x ≠ 0 → energy (occupancy x).val = e i) (T : (A → Wedge r) → F) :
    (∑ y : States r e, (∏ i, ∑ x, if occupancy x = (y i).val then c i x else 0) *
      T (fun i => (y i).val)) =
      ∑ x : A → Fin r → Bool, (∏ i, c i (x i)) * T (fun i => occupancy (x i)) := by
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i, c i (x i) ≠ 0
  · let y : States r e := fun i => ⟨occupancy (x i), hc i _ (h i)⟩
    rw [Fintype.sum_eq_single y]
    · simp [y]
    · intro z hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have ne : occupancy (x i) ≠ (z i).val := fun eq => hi (Subtype.ext eq.symm)
      rw [prod_eq_zero (mem_univ i) (if_neg ne), zero_mul]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) hi, zero_mul]
    apply sum_eq_zero
    intro y _
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

/-- One local coupling matrix per auxiliary mark. -/
abbrev Coupling (F : Type) (v : Selection A b C d) :=
  ∀ i, Level (d * b) (energyA v i) → Level d (energyB v i) → F

def couple (z : A → F) (v : Selection A b C d) (L : Coupling F v)
    (T : (A → Wedge (d * b)) → F) :=
  ∑ y : States d (energyB v), ∑ x : States (d * b) (energyA v),
    (∏ i, L i (x i) (y i)) * T (fun i => (x i).val) * value z y

theorem private_levels [Field K] [Infinite K] [Algebra F K] [Nonempty A]
    (sync : Prices.SharedPrice K) (z : A → F) (hz : Function.Injective z) :
    ∀ᶠ b : ℕ in atTop, ∀ (rows : List A) (J : (A → Bool) → F),
      ∃ C : ℕ, ∀ d : ℕ,
        ∃ L : (v : Selection A b C d) → Coupling F v,
          ∀ T : (A → Wedge (d * b)) → F,
            (∑ x : A → Fin (d * b) → Bool, signed rows J x * T (fun i => occupancy (x i))) =
              ∑ v, (-1 : F) ^ sign rows v * couple z v (L v) T := by
  filter_upwards [private_joint sync z hz] with b hb
  intro rows J
  obtain ⟨C, hC⟩ := hb rows J
  refine ⟨C, fun d => ?_⟩
  obtain ⟨L, hL, he⟩ := hC d
  let W (v : Selection A b C d) : Coupling F v :=
    fun i a b => ∑ x, if occupancy x = a.val then L v i x b else 0
  refine ⟨W, fun T => ?_⟩
  simp_rw [he, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  unfold couple
  apply sum_congr rfl
  intro y _
  have h := push_level (energyA v) (fun i x => L v i x (y i)) (fun i x => hL v i x _) T
  rw [← sum_mul]
  rw [show (∑ x : States (d * b) (energyA v), (∏ i, W v i (x i) (y i)) *
    T (fun i => (x i).val)) = _ from h, sum_mul]
  exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-!
# Public energies and a private selector

The outer index records just the total energy at each auxiliary mark
of each sphere. Its size is polynomial in the number of species.
The short private selector is summed internally.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical

variable {F K : Type} [Field F] {n b d : ℕ}

/-- The two total doubled energies at each auxiliary mark. -/
abbrev Shape (n b d : ℕ) :=
  (Fin n → Fin (d * b + 1)) × (Fin n → Fin (d * (energyConstant * b ^ 2) + 1))

def shape {C : ℕ} (v : Selection (Fin n) b C d) : Shape n b d :=
  (fun i => ⟨energyA v i, Nat.lt_succ_of_le (energyA_le v i)⟩,
    fun i => ⟨energyB v i, Nat.lt_succ_of_le (energyB_le v i)⟩)

theorem card_shape (n b d : ℕ) : Fintype.card (Shape n b d) =
    ((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ n := by
  simp only [Shape, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]

abbrev Tables (F : Type) (p : Shape n b d) :=
  ∀ i : Fin n, Level (d * b) (p.1 i).val → Level d (p.2 i).val → F

def term (z : Fin n → F) (p : Shape n b d) (U : Tables F p)
    (T : (Fin n → Wedge (d * b)) → F) :=
  ∑ y : States d (fun i => (p.2 i).val), ∑ x : States (d * b) (fun i => (p.1 i).val),
    (∏ i, U i (x i) (y i)) * T (fun i => (x i).val) *
      wick fieldKernel (bundle z (fun i => (y i).val) (List.finRange n))

private theorem ordered (z : Fin n → F) (e : Fin n → ℕ) :
    ∃ k : F, ∀ y : States d e,
      value z y = k * wick fieldKernel (bundle z (fun i => (y i).val) (List.finRange n)) := by
  have perm : (univ : Finset (Fin n)).toList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_finRange _)).mpr (by simp)
  obtain ⟨q, hq⟩ := wick_perm_sites (R := F) (r := d) e perm
  let f (i : Fin n × Mode d) := (z i.1, i.2)
  refine ⟨(-1) ^ q, fun y => ?_⟩
  have h := hq (fun i j => fieldKernel (f i) (f j)) (fun i j => fieldKernel_skew _ _) y []
  simp only [List.nil_append, ← wick_map] at h
  simpa [value, bundle, List.map_flatMap, marksAt, Function.comp_def, f] using h

private theorem move_sign {C : ℕ} (z : Fin n → F) (v : Selection (Fin n) b C d) (L : Coupling F v) :
    ∃ k : F, ∀ T, couple z v L T = k * term z (shape v) L T := by
  obtain ⟨k, hk⟩ := ordered (d := d) z (energyB v)
  refine ⟨k, fun T => ?_⟩
  unfold couple term
  simp only [shape, hk, mul_sum, mul_left_comm _ k, mul_assoc]
  rfl

/-- One selector and one family of local tables per public shape.
The scalar weight can enforce consistency of the private choice. -/
structure Program (F : Type) (n b d : ℕ) where
  labels : ℕ
  scalar : Shape n b d → Fin labels → F
  table : (p : Shape n b d) → Fin labels → Tables F p

def Program.eval (p : Program F n b d) (z : Fin n → F) (T : (Fin n → Wedge (d * b)) → F) : F :=
  ∑ e, ∑ i, p.scalar e i * term z e (p.table e i) T

private theorem compile (z : Fin n → F) {C : ℕ} (L : (v : Selection (Fin n) b C d) → Coupling F v) :
    ∃ p : Program F n b d, p.labels = Fintype.card (Selection (Fin n) b C d) ∧ ∀ T,
      p.eval z T = ∑ v, (-1 : F) ^ sign (List.finRange n) v * couple z v (L v) T := by
  choose k hk using fun v => move_sign z v (L v)
  let e := (Fintype.equivFin (Selection (Fin n) b C d)).symm
  let W (v : Selection (Fin n) b C d) (s : Shape n b d) : Tables F s :=
    if h : shape v = s then h ▸ (show Tables F (shape v) from L v) else fun _ _ _ => 0
  let g (v : Selection (Fin n) b C d) (s : Shape n b d) : F :=
    if s = shape v then (-1 : F) ^ sign (List.finRange n) v * k v else 0
  refine ⟨⟨_, fun s j => g (e j) s, fun s j => W (e j) s⟩, rfl, fun T => ?_⟩
  rw [Program.eval, sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  simp only [g, W, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ↓reduceDIte, hk, mul_assoc]

theorem private_program [Field K] [Algebra F K] [Infinite K] [NeZero n]
    (sync : Prices.SharedPrice K) (z : Fin n ↪ F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ J : (Fin n → Bool) → F, ∀ᶠ d : ℕ in atTop,
      ∃ p : Program F n b d, (p.labels : ℝ) ≤ Real.exp (ε * d * b) ∧
        ∀ T, p.eval z T = ∑ x, signed (List.finRange n) J x * T (fun i => occupancy (x i)) := by
  filter_upwards [private_levels sync z z.injective, selector_small (Fin n) hε] with b hb hs
  intro J
  obtain ⟨C, hC⟩ := hb (List.finRange n) J
  filter_upwards [hs C] with d hd
  obtain ⟨L, h⟩ := hC d
  obtain ⟨p, he, hp⟩ := compile z L
  exact ⟨p, he ▸ hd, fun T => (hp T).trans (h T).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-!
# Implanting a wiring table using two spheres

The original marks carry fixed-energy codes, independently for each
species. This includes seam labels. Only the total energy is checked
there, so the rule applies to an arbitrary summation over seam states.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Finset Sphere Plant Filter
open scoped Classical
variable {F K : Type} [Field F] {m n r b d : ℕ}

abbrev Marks (w : Fin m → ℕ) (r : ℕ) := ∀ i, Level r (r * (8 * w i ^ 2))

def demand (w : Fin m → ℕ) (L : Bits w → F) (X : Marks w r) : F :=
  ∑ σ : (i : Fin m) → bitsAt (w i) r,
    if ∀ i, markCode (w i) r (σ i) = X i then ∏ j, L (fun i => σ i j) else 0

def marked (z : Fin m → F) (y : Fin n → F) {w : Fin m → ℕ}
    (X : Marks w r) (Y : Fin n → Wedge r) : F :=
  wick fieldKernel (bundle y Y (List.finRange n) ++ bundle z (fun i => (X i).val) (List.finRange m))

/-- The thresholds for the block size and number of blocks are uniform
in all three sets of positions, the individual widths and the wiring table. -/
theorem install [Finite F] [Field K] [Algebra F K] [Infinite K] [NeZero n]
    (sync : Prices.SharedPrice K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ) (z : Fin m ↪ F) (y q : Fin n ↪ F), (∀ i j, y j ≠ z i) →
        ∀ w : Fin m → ℕ, (∑ i, 4 * w i) ≤ n → ∀ L : Bits w → F,
          ∃ p : Program F n b d, (p.labels : ℝ) ≤ Real.exp (ε * d * b) ∧
            ∀ X : Marks w (d * b), p.eval q (marked z y X) = demand w L X := by
  have hm := Filter.eventually_all.mpr (fun q : Fin n ↪ F => private_program sync q hε)
  filter_upwards [hm] with b hb
  have hd := Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr (hb q)
  filter_upwards [hd] with d hp
  intro m z y q he w hn L
  obtain ⟨J, _, hJ⟩ := joint_decoded z y he w hn L
  obtain ⟨p, hy, h⟩ := hp q J
  exact ⟨p, hy, fun X => (h (marked z y X)).trans (hJ _ X)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Pull -/

/-!
# Sewn pairs of sphere forms

An ordinary assignment is a parameter of the insertion tables. Only
the shared sphere states are summed here. The label can record which
ordinary bits a station reads and its role in the movement procedure.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset
open scoped Classical

variable {F T X E V : Type} [Field F] {r t : ℕ}

structure Station (F : Type) (r t : ℕ) (T X : Type) where
  pos : F
  a : ℕ
  b : ℕ
  label : T
  table : X → Level r a → Level t b → F

structure Cell (F : Type) (r t : ℕ) (T E X : Type) where
  ports : List (E × F)
  stations : List (Station F r t T X)

def modes (z : F) (w : Wedge r) : List (Site F r) := w.val.map (z, ·)

def ends (P : ℕ) (h : E → Wedge r) (l : List (E × F)) : List (Site F r) :=
  l.flatMap (fun j => modes (j.2 ^ P) (h j.1))

abbrev Test (F : Type) (r t : ℕ) := List (Site F r) → List (Site F t) → F

def forms : Test F r t := fun a b => wick fieldKernel a * wick fieldKernel b

/-- Expand all insertion tables, passing the ordered sites to a test. -/
def batch (P : ℕ) (x : X) : List (Station F r t T X) → Test F r t → F
  | [], f => f [] []
  | u :: us, f => ∑ a, ∑ b, u.table x a b * batch P x us
      (fun l m => f (modes (u.pos ^ P) a.val ++ l) (modes u.pos b.val ++ m))

def Cell.eval (P : ℕ) (c : Cell F r t T E X) (x : X) (h : E → Wedge r) : F :=
  batch P x c.stations fun l m => forms (l ++ ends P h c.ports) m

/-- Contract every seam at a fixed energy by ordinary basis equality. -/
def eval [Fintype E] [Fintype V] (P : ℕ) (C : V → Cell F r t T E X)
    (d : E → ℕ) (x : X) : F :=
  ∑ a : ∀ e, Level r (d e), ∏ v, Cell.eval P (C v) x (fun e => (a e).val)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Linear operations on insertion tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset
open scoped Classical
variable {F T X E : Type} [Field F] {r t : ℕ} (P : ℕ) (x : X)
variable (u : List (Station F r t T X))

theorem batch_mul_left (c : F) (f : Test F r t) :
    batch P x u (fun p q => c * f p q) = c * batch P x u f := by
  induction u generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [batch, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [ih, mul_left_comm]

theorem batch_mul_right (c : F) (f : Test F r t) :
    batch P x u (fun p q => f p q * c) = batch P x u f * c := by
  simpa only [mul_comm c] using batch_mul_left P x u c f

theorem batch_sum {I : Type*} (s : Finset I) (f : I → Test F r t) :
    batch P x u (fun p q => ∑ i ∈ s, f i p q) = ∑ i ∈ s, batch P x u (f i) := by
  induction u generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [batch]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun k _ => ?_
    rw [ih, mul_sum]

@[simp] theorem batch_zero : batch P x u (fun _ _ => 0) = 0 := by
  simpa only [zero_mul] using batch_mul_left P x u 0 (fun _ _ => 1)

def sumA := (u.map Station.a).sum
def sumB := (u.map Station.b).sum

omit [Field F] in
@[simp] theorem weight_modes (z : F) (a : Wedge r) : weight (modes z a) = energy a.val := by
  simp [weight, modes, Function.comp_def]

omit [Field F] in
@[simp] theorem weight_append (p q : List (Site F r)) :
    weight (p ++ q) = weight p + weight q := by simp [weight, energy]

/-- Only these pairs of words can occur in the given batch. -/
structure Within (p : List (Site F r)) (q : List (Site F t)) : Prop where
  left : ∀ y ∈ p, ∃ s ∈ u, y.1 = s.pos ^ P
  right : ∀ y ∈ q, ∃ s ∈ u, y.1 = s.pos
  wa : weight p = sumA u
  wb : weight q = sumB u

theorem batch_congr {f g : Test F r t} (h : ∀ p q, Within P u p q → f p q = g p q) :
    batch P x u f = batch P x u g := by
  induction u generalizing f g with
  | nil => exact h [] [] ⟨by simp, by simp, rfl, rfl⟩
  | cons s u ih =>
    simp only [batch]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (s.table x a b * ·) ?_
    apply ih
    intro p q hw
    apply h
    constructor
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact ⟨s, by simp, rfl⟩
      · obtain ⟨v, hv, he⟩ := hw.left y hy
        exact ⟨v, .tail _ hv, he⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact ⟨s, by simp, rfl⟩
      · obtain ⟨v, hv, he⟩ := hw.right y hy
        exact ⟨v, .tail _ hv, he⟩
    · simp only [weight_append, weight_modes, a.property, hw.wa, sumA, List.map_cons, List.sum_cons]
    · simp only [weight_append, weight_modes, b.property, hw.wb, sumB, List.map_cons, List.sum_cons]

def portWeight (d : E → ℕ) (l : List (E × F)) := (l.map fun p => d p.1).sum

theorem weight_ends (d : E → ℕ) (h : E → Wedge r) (l : List (E × F))
    (hh : ∀ i ∈ l, energy (h i.1).val = d i.1) : weight (ends P h l) = portWeight d l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change weight (modes (i.2 ^ P) (h i.1) ++ ends P h l) = d i.1 + portWeight d l
    rw [weight_append, weight_modes, hh i (by simp), ih (fun j hj => hh j (.tail _ hj))]

theorem mem_ends (h : E → Wedge r) (l : List (E × F)) (y : Site F r)
    (hy : y ∈ ends P h l) : ∃ j ∈ l, y.1 = j.2 ^ P := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact ⟨j, hj, rfl⟩

def Cell.test (c : Cell F r t T E X) (h : E → Wedge r) (f : Test F r t) : F :=
  batch P x c.stations fun l m => f (l ++ ends P h c.ports) m

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Ordered sums of insertion tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset
variable {F X T : Type} [Field F] {r t : ℕ} (P : ℕ) (x : X)

theorem batch_append (us vs : List (Station F r t T X)) (test : Test F r t) :
    batch P x (us ++ vs) test = batch P x us (fun a b =>
      batch P x vs (fun a' b' => test (a ++ a') (b ++ b'))) := by
  induction us generalizing test with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append, batch, ih, List.append_assoc]

private theorem sum_tail {n : ℕ} (Y : Fin (n + 1) → Type) [∀ i, Fintype (Y i)]
    (g : (∀ i, Y i) → F) :
    ∑ x, g x = ∑ y : Y 0, ∑ z : (i : Fin n) → Y i.succ, g (Fin.cons y z) := by
  rw [← (Fin.consEquiv Y).sum_comp, Fintype.sum_prod_type]
  rfl

theorem batch_ofFn {n : ℕ} (s : Fin n → Station F r t T X) (test : Test F r t) :
    batch P x (List.ofFn s) test =
      ∑ a : (i : Fin n) → Level r (s i).a, ∑ b : (i : Fin n) → Level t (s i).b,
        (∏ i, (s i).table x (a i) (b i)) *
          test ((List.finRange n).flatMap fun i => modes ((s i).pos ^ P) (a i).val)
            ((List.finRange n).flatMap fun i => modes (s i).pos (b i).val) := by
  induction n generalizing test with
  | zero => simp [batch]
  | succ n ih =>
    rw [List.ofFn_succ, batch, sum_tail]
    apply sum_congr rfl
    intro a _
    simp_rw [sum_tail (fun i => Level t (s i).b)]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [ih, mul_sum]
    simp only [mul_sum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map, mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-!
# Replacing local forms in a closed contraction

Sum over all assignments away from the chosen seam first. The energy
of that seam may change in each summand of the local identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Finset Function
open scoped Classical

variable {V E I F : Type} [Field F] [Fintype V] [Fintype E] [Fintype I] {r : ℕ}

def contractGraph (f : V → (E → Wedge r) → F) (d : E → ℕ) : F :=
  ∑ a : ∀ e, Level r (d e), ∏ v, f v (fun e => (a e).val)

theorem contractGraph_replace (f : V → (E → Wedge r) → F) (d : E → ℕ)
    (v : V) (W : I → F) (g : I → (E → Wedge r) → F)
    (step : ∀ h, (∀ e, energy (h e).val = d e) → f v h = ∑ i, W i * g i h) :
    contractGraph f d = ∑ i, W i * contractGraph (update f v (g i)) d := by
  unfold contractGraph
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  let h := fun e => (a e).val
  change (∏ k, f k h) = ∑ i, W i * ∏ k, update f v (g i) k h
  rw [← mul_prod_erase _ _ (mem_univ v), step h (fun e => (a e).property), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ v), update_self, mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]

private abbrev Rest (r : ℕ) (d : E → ℕ) (e : E) :=
  (j : {j // j ≠ e}) → Level r (d j.val)

private def emptyState (r : ℕ) : Wedge r := ⟨[], by simp⟩

private def fill {d : E → ℕ} {e : E} (a : Rest r d e) (j : E) : Wedge r :=
  if hj : j = e then emptyState r else (a ⟨j, hj⟩).val

omit [Fintype E] in
private theorem fill_energy {d : E → ℕ} {e : E} (a : Rest r d e) (j : E) (hj : j ≠ e) :
    energy (fill a j).val = d j := by
  simpa only [fill, dif_neg hj] using (a ⟨j, hj⟩).property

private def assemble (d : E → ℕ) (e : E) (n : ℕ) :
    Rest r d e × Level r n ≃ ((j : E) → Level r (update d e n j)) where
  toFun a j := ⟨update (fill a.1) e a.2.val j, by
    by_cases he : j = e
    · subst j; simpa only [update_self] using a.2.property
    · rw [update_of_ne he, update_of_ne he]; exact fill_energy a.1 j he⟩
  invFun a := (fun j => ⟨(a j.val).val, by simpa [j.property] using (a j.val).property⟩,
    ⟨(a e).val, by simpa using (a e).property⟩)
  left_inv a := by
    apply Prod.ext
    · funext j
      apply Subtype.ext
      simp [fill, j.property]
    · apply Subtype.ext; simp
  right_inv a := by
    funext j
    apply Subtype.ext
    by_cases he : j = e
    · subst j; simp
    · simp [fill, he]

/-- Local identities on an internal edge can be inserted into the full
contraction. All other vertices must ignore that edge. -/
theorem contractGraph_seam (f : V → (E → Wedge r) → F) (d : E → ℕ)
    (u v : V) (huv : u ≠ v) (e : E)
    (other : ∀ z, z ≠ u → z ≠ v → ∀ h a, f z (update h e a) = f z h)
    (W : I → F) (d' : I → ℕ) (g k : I → (E → Wedge r) → F)
    (step : ∀ h, (∀ j, j ≠ e → energy (h j).val = d j) →
      (∑ a : Level r (d e), f u (update h e a.val) * f v (update h e a.val)) =
        ∑ i, W i * ∑ b : Level r (d' i), g i (update h e b.val) * k i (update h e b.val)) :
    contractGraph f d =
      ∑ i, W i * contractGraph (update (update f u (g i)) v (k i)) (update d e (d' i)) := by
  let rem (h : E → Wedge r) := ∏ z ∈ (univ.erase u).erase v, f z h
  have expand (p q : (E → Wedge r) → F) (n : ℕ) :
      contractGraph (update (update f u p) v q) (update d e n) =
        ∑ t : Rest r d e, rem (fill t) *
          ∑ a : Level r n, p (update (fill t) e a.val) * q (update (fill t) e a.val) := by
    rw [contractGraph, ← (assemble (r := r) d e n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    let h := update (fill t) e a.val
    change (∏ z, update (update f u p) v q z h) = rem (fill t) * (p h * q h)
    rw [← prod_erase_mul _ _ (mem_univ u), ← prod_erase_mul _ _ (mem_erase.mpr ⟨huv.symm, mem_univ _⟩),
      update_of_ne huv, update_self, update_self, mul_assoc, mul_comm (q h)]
    congr 1
    refine prod_congr rfl fun z hz => ?_
    have hv := ne_of_mem_erase hz
    have hu := ne_of_mem_erase (mem_of_mem_erase hz)
    rw [update_of_ne hv, update_of_ne hu]
    exact other z hu hv _ _
  have first := expand (f u) (f v) (d e)
  simp only [update_eq_self] at first
  rw [first]
  simp_rw [expand, step _ (fill_energy _), mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

section
/-! # Renaming stations and pulling back their ordinary parameters -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

variable {F T L X Y E : Type} [Field F] {r t P : ℕ}

def Station.pull (u : Station F r t T X) (π : Y → X) (tag : T → L) : Station F r t L Y :=
  ⟨u.pos, u.a, u.b, tag u.label, fun y => u.table (π y)⟩

def Cell.pull (c : Cell F r t T E X) (π : Y → X) (tag : T → L) : Cell F r t L E Y :=
  ⟨c.ports, c.stations.map (Station.pull · π tag)⟩

theorem batch_pull (x : Y) (u : List (Station F r t T X)) (π : Y → X) (f : Test F r t)
    (tag : T → L) :
    batch P x (u.map (Station.pull · π tag)) f = batch P (π x) u f := by
  induction u generalizing f with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, batch, ih]; rfl

theorem Cell.test_pull (x : Y) (c : Cell F r t T E X) (h : E → Wedge r)
    (π : Y → X) (f : Test F r t) (tag : T → L) :
    (c.pull π tag).test P x h f = c.test P (π x) h f := batch_pull _ _ _ _ _

theorem Cell.eval_pull (x : Y) (c : Cell F r t T E X) (h : E → Wedge r)
    (π : Y → X) (tag : T → L) :
    (c.pull π tag).eval P x h = c.eval P (π x) h := batch_pull _ _ _ _ _

omit [Field F] in
theorem Cell.pull_id (c : Cell F r t T E X) : c.pull id id = c := by
  unfold pull
  rw [show (fun s : Station F r t T X => s.pull id id) = id from rfl, List.map_id]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-!
# Making all insertion states explicit

First-sphere labels include seams as well as station legs. Seam ends
can occur at different positions, but always read the same wedge.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Surface Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {r t : ℕ}
  (C : V → Surface.Cell F r t T E X)

abbrev Place := Σ v, Fin (C v).stations.length

def item (i : Place C) := (C i.1).stations.get i.2

abbrev First := E ⊕ Place C
abbrev Marked := (E × F) ⊕ Place C

def source : Marked C → First C := Sum.elim (.inl ∘ Prod.fst) .inr

def firstEnergy (d : E → ℕ) : First C → ℕ := Sum.elim d (fun i => (item C i).a)
def secondEnergy (i : Place C) := (item C i).b

def secondPoint (i : Place C) := (item C i).pos
def firstPoint (P : ℕ) (i : Marked C) := Sum.elim Prod.snd (secondPoint C) i ^ P

def secondList (v : V) : List (Place C) :=
  (List.finRange (C v).stations.length).map (fun i => ⟨v, i⟩)
def firstList (v : V) : List (Marked C) :=
  (secondList C v).map .inr ++ (C v).ports.map .inl

abbrev Family (r : ℕ) {I : Type} (e : I → ℕ) := ∀ i, Level r (e i)

def read {I : Type} {r : ℕ} (z : I → F) (s : I → Wedge r) (l : List I) : F :=
  wick fieldKernel (l.flatMap fun i => modes (z i) (s i))

def factors (P : ℕ) (d : E → ℕ) (x : X)
    (a : Family r (firstEnergy C d)) (b : Family t (secondEnergy C)) : F :=
  (∏ i, (item C i).table x (a (.inr i)) (b i)) *
    (∏ v, read (firstPoint C P) (fun i => (a (source C i)).val) (firstList C v)) *
      ∏ v, read (secondPoint C) (fun i => (b i).val) (secondList C v)

private abbrev SA (v : V) := ∀ i, Level r ((C v).stations.get i).a
private abbrev SB (v : V) := ∀ i, Level t ((C v).stations.get i).b

private def term (P : ℕ) (x : X) (h : E → Wedge r) (v : V) (a : SA C v) (b : SB C v) :=
  (∏ i, ((C v).stations.get i).table x (a i) (b i)) *
    forms (((List.finRange _).flatMap fun i => modes (((C v).stations.get i).pos ^ P) (a i).val) ++
        ends P h (C v).ports)
      ((List.finRange _).flatMap fun i => modes ((C v).stations.get i).pos (b i).val)

omit [Fintype E] [Fintype V] in
private theorem expand_cell (P : ℕ) (x : X) (h : E → Wedge r) (v : V) :
    (C v).eval P x h = ∑ a : SA C v, ∑ b : SB C v, term C P x h v a b := by
  have he := batch_ofFn P x (C v).stations.get
    (fun l m => forms (l ++ ends P h (C v).ports) m)
  rw [List.ofFn_get] at he
  exact he

private def splitFirst (d : E → ℕ) : Family r (firstEnergy C d) ≃ Family r d × (∀ v, SA C v) :=
  (Equiv.sumPiEquivProdPi _).trans ((Equiv.refl _).prodCongr
    (Equiv.piCurry fun v i => Level r ((C v).stations.get i).a))

private def splitSecond : Family t (secondEnergy C) ≃ (∀ v, SB C v) :=
  Equiv.piCurry fun v i => Level t ((C v).stations.get i).b

omit [Fintype E] in
private theorem factors_eq (P : ℕ) (d : E → ℕ) (x : X)
    (a : Family r (firstEnergy C d)) (b : Family t (secondEnergy C)) :
    factors C P d x a b = ∏ v, term C P x (fun e => (a (.inl e)).val) v
      (fun i => a (.inr ⟨v, i⟩)) (fun i => b ⟨v, i⟩) := by
  unfold factors
  rw [Fintype.prod_sigma, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  simp [term, read, firstPoint, firstList, secondPoint, secondList, source, item,
    Surface.ends, forms, List.flatMap_map, Function.comp_def]

theorem eval_factors (P : ℕ) (d : E → ℕ) (x : X) :
    Surface.eval P C d x = ∑ a, ∑ b, factors C P d x a b := by
  let f (p : Family r d × (∀ v, SA C v)) (b : ∀ v, SB C v) :=
    ∏ v, term C P x (fun e => (p.1 e).val) v (p.2 v) (b v)
  have he (a b) : factors C P d x a b = f (splitFirst C d a) (splitSecond C b) :=
    factors_eq C P d x a b
  simp only [he, (splitSecond C).sum_comp]
  rw [(splitFirst C d).sum_comp (fun p => ∑ b, f p b), Fintype.sum_prod_type]
  unfold Surface.eval f
  simp only [expand_cell, Fintype.prod_sum]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! Outer branching on the energy of each chunk of every leg. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

abbrev Shapes (M : ℕ) {I : Type} (e : I → ℕ) := ∀ i, Chunk.Shape M (e i)
abbrev Block (d : ℕ) {I : Type} {M : ℕ} {e : I → ℕ} (p : Shapes M e) := ∀ i, Chunk.Cells d (p i)

def families {I : Type} (M d : ℕ) (e : I → ℕ) :
    (Σ p : Shapes M e, Block d p) ≃ Family (M * d) e :=
  (show (Σ p : Shapes M e, Block d p) ≃ (∀ i, Σ b : Chunk.Shape M (e i), Chunk.Cells d b) from
    { toFun := fun a i => ⟨a.1 i, a.2 i⟩
      invFun := fun x => ⟨fun i => (x i).1, fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Equiv.piCongrRight fun i => Chunk.states M d (e i))

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ)

abbrev Profile := Shapes M (firstEnergy C d) × Shapes M (secondEnergy C)

namespace Profile
variable {C d} (p : Profile C d)

abbrev AState := Block r p.1
abbrev BState := Block t p.2

def joinA (s : p.AState) : Family (M * r) (firstEnergy C d) := families M r _ ⟨p.1, s⟩
def joinB (s : p.BState) : Family (M * t) (secondEnergy C) := families M t _ ⟨p.2, s⟩

def value (P : ℕ) (x : X) :=
  ∑ s : p.AState, ∑ t : p.BState, factors C P d x (p.joinA s) (p.joinB t)

end Profile

theorem eval_shapes (P : ℕ) (x : X) : Surface.eval P C d x = ∑ p : Profile C d, p.value P x := by
  rw [eval_factors, Fintype.sum_prod_type, ← (families M r (firstEnergy C d)).sum_comp,
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  simp_rw [← (families M t (secondEnergy C)).sum_comp, Fintype.sum_sigma]
  rw [sum_comm]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! # Number of public chunk-energy choices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

private theorem card_shapes {I : Type} [Fintype I] [DecidableEq I] (M L : ℕ)
    (e : I → ℕ) (he : ∀ i, e i ≤ L) :
    Fintype.card (Shapes M e) ≤ (L + 1) ^ (M * Fintype.card I) := by
  let f (p : Shapes M e) (i : I) (j : Fin M) : Fin (L + 1) :=
    Fin.castLE (Nat.succ_le_succ (he i)) ((p i).val j)
  have hinj : Function.Injective f := by
    intro p q h
    funext i
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact congrArg (fun a => (a i j).val) h
  simpa [Fintype.card_fun, pow_mul] using Fintype.card_le_of_injective f hinj

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ)

omit [Field F] in
theorem card_profile (L : ℕ) (hd : ∀ i, d i ≤ L)
    (ha : ∀ i, (item C i).a ≤ L) (hb : ∀ i, (item C i).b ≤ L) :
    Fintype.card (Profile C d) ≤ (L + 1) ^ (M * (Fintype.card E + 2 * Fintype.card (Place C))) := by
  have h₁ := card_shapes M L (firstEnergy C d) (by rintro (i|i); exact hd i; exact ha i)
  have h₂ := card_shapes M L (secondEnergy C) hb
  have he := Nat.mul_le_mul h₁ h₂
  rw [← pow_add, Fintype.card_sum] at he
  rw [Fintype.card_prod]
  convert he using 1
  congr 1
  ring

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end


