-- Prove2me | Definitions.hex_08.hex_7d.Def_SQChunk019
-- name    : SQChunk019
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:55:51.160246+00:00
-- url     : https://prove2.me/theorems/087d9cea-60e7-5848-b8dd-362109156650
-- title:
--   Square exponentiation chunk 19
-- statement:
--   Chunk 19 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk018.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_19.metadata.json.

import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Select -/
section
/-!
# Long host names and short block records

A host's list of neighbor names is shared between blocks. An
occurrence sees only indices in this list and indices of remote
ports. This avoids charging a global address at every occurrence.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Fmt

open Coloring

abbrev rows (m d h : ℕ) (A : Format) : Format :=
  .vec m (.pair (.vec d (.addr m)) (.vec h A))

/-- Candidate outgoing stubs at one occurrence. The extra field can
carry a colony key. The block is implicit in the enclosing row. -/
abbrev occ (d _h e k ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.vec e (.pair .bit (.pair (.addr d) (.addr k))))

theorem width_rows (m d h : ℕ) (A : Format) :
    (rows m d h A).width = 2 ^ m * (2 ^ d * m + 2 ^ h * A.width) := by
  simp [rows]

theorem width_occ (d h e k ℓ : ℕ) :
    (occ d h e k ℓ).width = ℓ + 2 ^ e * (1 + (d + k)) := by
  simp [occ]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Fmt
end

/-!
# Networks between typed records

Sequential composition contracts the *entire* intermediate record.
Its two layouts may differ by arbitrary renaming of bit positions.
The gate budget is additive.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

variable {F : Type} [Field F] {A B C D : Format} {u m n : ℕ} {L : Set (Table F)}

instance finiteObj (A : Format) : Finite A.obj := Finite.of_injective A.code A.code.injective

def names (A : Format) : A.pins ≃ slots (word A.width) := Fintype.equivOfCardEq (by simp [Format.width])

def view (A : Format) {a : Wire} (i : A.pins ≃ slots a) : Val a ≃ A.obj :=
  (bits a).trans ((i.symm.arrowCongr (.refl Bool)).trans A.code.symm)

theorem view_apply (A : Format) {a : Wire} (i : A.pins ≃ slots a) (x : Val a) :
    view A i x = A.code.symm (bits a x ∘ i) := rfl

def Kernel (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj → F) (m : ℕ) : Prop :=
  ∀ (a b : Wire) (i : A.pins ≃ slots a) (j : B.pins ≃ slots b),
    ∃ s ≤ m, Wide F u L a b (fun x y => f (view A i x) (view B j y)) s

def Map (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then 1 else 0) m

namespace Kernel
variable {f : A.obj → B.obj → F}

theorem mono (h : Kernel F u L A B f m) (hm : m ≤ n) : Kernel F u L A B f n := by
  intro a b i j
  obtain ⟨s, hs, h⟩ := h a b i j
  exact ⟨s, hs.trans hm, h⟩

theorem widen {v : ℕ} {L' : Set (Table F)} (h : Kernel F u L A B f m)
    (hu : u ≤ v) (hl : L ⊆ L') : Kernel F v L' A B f m := by
  intro a b i j
  obtain ⟨s, hs, h⟩ := h a b i j
  exact ⟨s, hs, h.mono hu hl⟩

theorem of_layout {a b : Wire} (i : A.pins ≃ slots a) (j : B.pins ≃ slots b)
    (h : ∃ s ≤ m, Wide F u L a b (fun x y => f (view A i x) (view B j y)) s) :
    Kernel F u L A B f m := by
  intro c d k l
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨s, hs, ?_⟩
  have hp := (hw.pre (rewire_reindex (i.symm.trans k))).post (rewire_reindex (j.symm.trans l))
  simpa [view_apply, reindex, Function.comp_def] using hp

theorem comp [Fintype B.obj] {g : B.obj → C.obj → F}
    (h : Kernel F u L A B f m) (k : Kernel F u L B C g n) :
    Kernel F u L A C (fun x z => ∑ y, f x y * g y z) (m + n) := by
  intro a c i l
  obtain ⟨s, hs, h⟩ := h a _ i (names B)
  obtain ⟨t, ht, k⟩ := k _ c (names B) l
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  have he (x : Val a) (z : Val c) :=
    (view B (names B)).sum_comp (fun y => f (view A i x) y * g y (view C l z))
  simpa only [he] using h.comp k

theorem par {g : C.obj → D.obj → F} (h : Kernel F u L A B f m) (k : Kernel F u L C D g n) :
    Kernel F u L (.pair A C) (.pair B D) (fun x y => f x.1 y.1 * g x.2 y.2) (m + n) := by
  obtain ⟨s, hs, h⟩ := h _ _ (names A) (names B)
  obtain ⟨t, ht, k⟩ := k _ _ (names C) (names D)
  exact of_layout (a := .pair _ _) (b := .pair _ _)
    ((names A).sumCongr (names C)) ((names B).sumCongr (names D))
    ⟨_, Nat.add_le_add hs ht, h.par k⟩

end Kernel

namespace Map
variable {f : A.obj → B.obj}

theorem mono (h : Map F u L A B f m) (hm : m ≤ n) : Map F u L A B f n := Kernel.mono h hm

theorem then_kernel {g : B.obj → C.obj → F} (h : Map F u L A B f m)
    (k : Kernel F u L B C g n) : Kernel F u L A C (fun x y => g (f x) y) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using Kernel.comp h k

theorem comp {g : B.obj → C.obj} (h : Map F u L A B f m) (k : Map F u L B C g n) :
    Map F u L A C (g ∘ f) (m + n) := h.then_kernel k

theorem par {g : C.obj → D.obj} (h : Map F u L A B f m) (k : Map F u L C D g n) :
    Map F u L (.pair A C) (.pair B D) (Prod.map f g) (m + n) := by
  unfold Map
  simpa only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, ite_mul, one_mul, zero_mul]
    using Kernel.par h k

theorem of_layout {a b : Wire} (i : A.pins ≃ slots a) (j : B.pins ≃ slots b)
    {g : Val a → Val b} (h : DWide F u L a b g m) (he : ∀ x, view B j (g x) = f (view A i x)) :
    Map F u L A B f m := by
  apply Kernel.of_layout i j
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨s, hs, ?_⟩
  simpa only [← he, Equiv.apply_eq_iff_eq] using hw

theorem circuit (hu : 3 ≤ u) (h : Circuit F A B f m) : Map F u L A B f (4 * m) := by
  apply of_layout (names A) (names B) (DWide.of_dnet hu (h _ _ (names A) (names B)))
  intro x
  exact (view B (names B)).apply_symm_apply _

end Map
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Composing encoded expansions

A state can carry its host, allocation and proof invariants. Only
the bit record crosses a stage boundary. It may contain payloads
in the stage's own ordering. Distinct terms with the same record
retain their field multiplicities.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

universe v

structure Snapshot (F : Type) (x y : Wire) where
  state : Type v
  eval : state → Val x → Val y → F
  port : Format
  encode : state → Val x → Val y → port.obj

variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y Z : Snapshot.{v} F x y}

def Expands (X Y : Snapshot.{v} F x y) (f : X.port.obj → Y.port.obj → F) : Prop :=
  ∀ s : X.state, ∃ (I : Type) (_ : Fintype I) (q : I → Y.state) (c : I → F),
    (∀ a b, X.eval s a b = ∑ i, c i * Y.eval (q i) a b) ∧
    ∀ a b r, f (X.encode s a b) r = ∑ i, if Y.encode (q i) a b = r then c i else 0

def Transforms (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (X Y : Snapshot.{v} F x y) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L X.port Y.port f m ∧ Expands X Y f

/-- Contracting against a snapshot sums over actual branches, including
when encodings collide. -/
private theorem contract {I R : Type} [Fintype I] [Fintype R] (q : I → R) (c : I → F) (f : R → F) :
    (∑ r, (∑ i, if q i = r then c i else 0) * f r) = ∑ i, c i * f (q i) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem Expands.comp [Fintype Y.port.obj] {f g} (h : Expands X Y f) (k : Expands Y Z g) :
    Expands X Z (fun a b => ∑ y, f a y * g y b) := by
  intro s
  obtain ⟨I, _, q, c, hq, he⟩ := h s
  choose J fJ r d hr hd using fun i => k (q i)
  let _ : ∀ i, Fintype (J i) := fJ
  refine ⟨Σ i, J i, inferInstance, fun v => r v.1 v.2, fun v => c v.1 * d v.1 v.2, ?_, ?_⟩
  · intro a b
    simp only [hq, hr, Finset.mul_sum, Fintype.sum_sigma, mul_assoc]
  · intro a b t
    simp only [he]
    rw [contract, Fintype.sum_sigma]
    simp only [hd, Finset.mul_sum, mul_ite, mul_zero]

namespace Transforms

theorem mono (h : Transforms F u L X Y m) (hm : m ≤ n) : Transforms F u L X Y n :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.mono hm, he⟩

theorem widen {v : ℕ} {L' : Set (Table F)} (h : Transforms F u L X Y m) (hu : u ≤ v)
    (hs : L ⊆ L') : Transforms F v L' X Y m :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hs, he⟩

theorem comp (h : Transforms F u L X Y m) (k : Transforms F u L Y Z n) :
    Transforms F u L X Z (m + n) := by
  let _ := Fintype.ofFinite Y.port.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  exact ⟨_, hf.comp hg, he.comp hg'⟩

theorem of_map (f : X.port.obj → Y.port.obj) (q : X.state → Y.state)
    (hm : Map F u L X.port Y.port f m)
    (he : ∀ s, X.eval s = Y.eval (q s))
    (hc : ∀ s a b, f (X.encode s a b) = Y.encode (q s) a b) :
    Transforms F u L X Y m := by
  refine ⟨_, hm, fun s => ⟨Unit, inferInstance, fun _ => q s, fun _ => 1, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique, one_mul]
  · intro a b r
    simp only [hc, Fintype.sum_unique]

theorem refl (hu : 3 ≤ u) (X : Snapshot.{v} F x y) :
    Transforms F u L X X (4 * X.port.width) :=
  of_map id id (Map.circuit hu (Circuit.id F _)) (fun _ => rfl) (fun _ _ _ => rfl)

end Transforms

def Finishes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (X : Snapshot.{v} F x y) (m : ℕ) : Prop :=
  ∃ k : X.port.obj → F, Kernel F u L X.port (.wire .unit) (fun a _ => k a) m ∧
    ∀ s a b, k (X.encode s a b) = X.eval s a b

theorem Transforms.finish (h : Transforms F u L X Y m) (k : Finishes F u L Y n) :
    Finishes F u L X (m + n) := by
  let _ := Fintype.ofFinite Y.port.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨fun x => ∑ y, f x y * g y, hf.comp hg, fun s a b => ?_⟩
  obtain ⟨I, _, q, c, hq, hh⟩ := he s
  simp only [hh, contract, hg', hq]

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Realizing local factors on shared tapes

Copying a tape is paid once per actual read, even if the tape is
much larger than any individual factor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel

open Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] {A B C : Format} {u m : ℕ} {L : Set (Table F)}

theorem of_weight (hu : 3 ≤ u) {f : ((A.pins ⊕ B.pins) → Bool) → F}
    (h : WideWeight F u L f m) :
    Kernel F u L A B (fun x y => f (Sum.elim (A.code x) (B.code y))) (m + 4 * B.width) := by
  intro a b i j
  obtain ⟨s, hs, k⟩ := h (.pair a b) (i.sumCongr j)
  obtain ⟨t, ht, hc⟩ := (Net.cup F b).includeWide (L := L) hu
  have hw := (((k.par hc).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  have hb := (Fintype.card_congr j).trans (card_slots b)
  refine ⟨s + t, Nat.add_le_add hs (by rw [Format.width, hb]; exact ht), ?_⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hw
  convert hw using 1
  funext x y
  simp only [view_apply, Equiv.apply_symm_apply]
  apply congrArg f
  funext p
  cases p <;> rfl

theorem factors {I Y : Type} [Fintype I] [Fintype Y] {Z : I → Type} [∀ i, Fintype (Z i)]
    (k : (i : I) → (Z i → Bool) → F) (r : (i : I) → Z i → (A.pins ⊕ B.pins) ⊕ Y)
    (cost : I → ℕ) (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    Kernel F u L A B (fun x y => weightedSum k r (Sum.elim (A.code x) (B.code y)))
      (8 * (A.width + B.width + Fintype.card Y) + 9 * (∑ i, cost i) + 4 * B.width) := by
  simpa only [Fintype.card_sum] using of_weight hu (wide_sum k r cost hu h)

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact .empty
  | pair a b h k => simpa only [wd, one_mul] using (h.par k).pre (.unit' _)

theorem sum_hidden [Fintype C.obj] {f : (A.obj × C.obj) → B.obj → F}
    (hu : 3 ≤ u) (h : Kernel F u L (.pair A C) B f m) :
    Kernel F u L A B (fun a b => ∑ c, f (a, c) b) (m + 4 * C.width) := by
  intro a b i j
  let c := word C.width
  obtain ⟨s, hs, hk⟩ := h (.pair a c) b (i.sumCongr (names C)) j
  obtain ⟨t, ht, hf⟩ := (free (F := F) c).includeWide (L := L) hu
  have hw := ((hk.par hf).pre (.unit' _)).trace
  refine ⟨s + t, Nat.add_le_add hs (by simpa [c] using ht), ?_⟩
  simp only [mul_one] at hw
  convert hw using 1
  funext x y
  exact ((view C (names C)).sum_comp (fun z => f (view A i x, z) (view B j y))).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

/-!
# One selector word per branch of an exact expansion

The menu can depend on the entire preceding state. Only the exposed
selector format must stay fixed across the possible preceding states.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Transcript
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C : Format}

structure Selected (X Y : Snapshot.{v} F x y) (C : Format) where
  choice : X.state → Type
  [finite : ∀ s, Fintype (choice s)]
  index : ∀ s, Selector (choice s) C.obj
  next : ∀ s, choice s → Y.state
  scalar : ∀ s, choice s → F
  expands : ∀ s a b, X.eval s a b = ∑ i, scalar s i * Y.eval (next s i) a b

attribute [instance] Selected.finite

theorem Transforms.of_selector (hu : 3 ≤ u) (R : Selected X Y C)
    {k : X.port.obj × C.obj → Y.port.obj → F}
    (hk : Kernel F u L (.pair X.port C) Y.port k m)
    (he : ∀ s a b c t, k (X.encode s a b, c) t = ((R.index s).read c).elim 0
      (fun i => if Y.encode (R.next s i) a b = t then R.scalar s i else 0)) :
    Transforms F u L X Y (m + 4 * C.width) := by
  let _ := Fintype.ofFinite C.obj
  refine ⟨_, Kernel.sum_hidden hu hk, fun s =>
    ⟨R.choice s, inferInstance, R.next s, R.scalar s, R.expands s, fun a b t => ?_⟩⟩
  simp only [he, Selector.sum]

/-- The computation can reject invalid words by zero weight. -/
theorem Transforms.of_guard (hu : 3 ≤ u) (R : Selected X Y C)
    (out : X.port.obj × C.obj → Y.port.obj) (weight : X.port.obj × C.obj → F)
    (hk : Kernel F u L (.pair X.port C) Y.port (fun v t => if out v = t then weight v else 0) m)
    (hw : ∀ s a b c, weight (X.encode s a b, c) = ((R.index s).read c).elim 0 (R.scalar s))
    (ho : ∀ s a b i, out (X.encode s a b, (R.index s).write i) = Y.encode (R.next s i) a b) :
    Transforms F u L X Y (m + 4 * C.width) := by
  refine Transforms.of_selector hu R hk fun s a b c t => ?_
  rw [hw]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h, ho]
    rfl

theorem Finishes.start (hu : 3 ≤ u) (s : X.state)
    (h : Map F u L (.wire (.pair x y)) X.port (fun p => X.encode s p.1 p.2) m)
    (hf : Finishes F u L X n) :
    ∃ v ≤ m + n + 4 * wd y, Wide F u L x y (X.eval s) v := by
  obtain ⟨k, hk, he⟩ := hf
  obtain ⟨v, hv, hv'⟩ := h.then_kernel hk (.pair x y) .unit (.refl _) (.refl _)
  have viewId (z : Val (.pair x y)) : view (.wire (.pair x y)) (.refl _) z = z :=
    (bits _).symm_apply_apply z
  simp only [viewId, he] at hv'
  obtain ⟨w, hw, hcup⟩ := (Net.cup F y).includeWide (L := L) hu
  have hfin := (((hv'.par hcup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + w, Nat.add_le_add hv hw, ?_⟩
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hfin

/-- Stage budgets add even when ports, layouts and reachable states
change from round to round. -/
theorem Finishes.stages (X : ℕ → Snapshot.{v} F x y) (cost : ℕ → ℕ) (j : ℕ)
    (steps : ∀ i < j, Transforms F u L (X i) (X (i + 1)) (cost i))
    (stop : Finishes F u L (X j) m) :
    Finishes F u L (X 0) ((∑ i ∈ Finset.range j, cost i) + m) := by
  induction j generalizing m with
  | zero => simpa using stop
  | succ j ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact ih (fun i hi => steps i (Nat.lt_succ_of_lt hi)) ((steps j (by omega)).finish stop)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Compute -/
/-! # Navigation on a symmetric host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

/-- Unused entries point to their own host. Flags distinguish padding
from actual self contacts. -/
structure Directory {V : Type} (N : V → Finset V) (m : ℕ) (d : ℕ := 3) where
  host : V ↪ B m
  nav : B m → B d → B m
  index : V → V → B d
  nav_link : ∀ v u, u ∈ N v → nav (host v) (index v u) = host u
  reciprocal : ∀ i j, nav i j ≠ i → ∃! k, nav (nav i j) k = i
  closed : ∀ v j, nav (host v) j ∈ Set.range host
  flags : B m → B d → Bool
  marks : ∀ v u, u ∈ N v ↔ ∃ k, nav (host v) k = host u ∧ flags (host v) k = true

def Directory.numbered {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m)
    (link : ∀ v, ↥(N v) ↪ B d) : Directory N m d := by
  let index (v u : V) := if h : u ∈ N v then link v ⟨u, h⟩ else 0
  let edge i j u := ∃ v, host v = i ∧ u ∈ N v ∧ index v u = j
  let nav i j := if h : ∃ u, edge i j u then host h.choose else i
  have found {i j} (h : ∃ u, edge i j u) : ∃ u, edge i j u ∧ nav i j = host u :=
    ⟨h.choose, h.choose_spec, dif_pos h⟩
  have moving {i j} (h : nav i j ≠ i) : ∃ u, edge i j u ∧ nav i j = host u :=
    found (by by_contra hn; exact h (dif_neg hn))
  have follow v u (h : u ∈ N v) : nav (host v) (index v u) = host u := by
    obtain ⟨w, ⟨v', hv, hw, he⟩, hn⟩ := found (i := host v) (j := index v u) ⟨u, v, rfl, h, rfl⟩
    have := host.injective hv
    subst v'
    simp only [index, dif_pos hw, dif_pos h] at he
    have : w = u := congrArg Subtype.val ((link v).injective he)
    rwa [this] at hn
  refine ⟨host, nav, index, follow, ?_, ?_, fun i j => decide (∃ u, edge i j u), ?_⟩
  · intro i j h
    obtain ⟨u, ⟨v, hv, hu, _⟩, hn⟩ := moving h
    refine ⟨index u v, by rw [hn]; exact (follow _ _ (hs _ _ hu)).trans hv, ?_⟩
    intro k hk
    obtain ⟨w, ⟨z, hz, _, he⟩, hw⟩ := moving (show nav (nav i j) k ≠ nav i j by rw [hk]; exact h.symm)
    rw [host.injective (hz.trans hn), host.injective (hw.symm.trans (hk.trans hv.symm))] at he
    exact he.symm
  · intro v j
    by_cases h : nav (host v) j = host v
    · exact ⟨v, h.symm⟩
    obtain ⟨u, _, hu⟩ := moving h
    exact ⟨u, hu.symm⟩
  · intro v u
    constructor
    · intro h
      exact ⟨index v u, follow _ _ h, decide_eq_true ⟨u, v, rfl, h, rfl⟩⟩
    · rintro ⟨j, hn, hf⟩
      obtain ⟨w, ⟨z, hz, hw, _⟩, he⟩ := found (of_decide_eq_true hf)
      rwa [host.injective hz, host.injective (he.symm.trans hn)] at hw

theorem Directory.numbered_moving {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m) (link : ∀ v, ↥(N v) ↪ B d) :
    let A := Directory.numbered N hs host link
    ∀ i j, A.nav i j ≠ i → A.flags i j = true := by
  intro A i j h
  dsimp only [A, Directory.numbered] at h ⊢
  apply decide_eq_true
  exact Classical.byContradiction (fun hn => h (dif_neg hn))

theorem directory {V : Type} [Fintype V] (N : V → Finset V) (m : ℕ)
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ 8)
    (hm : Fintype.card V ≤ 2 ^ m) : Nonempty (Directory N m) := by
  obtain ⟨host⟩ : Nonempty (V ↪ B m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let link (v : V) : ↥(N v) ↪ B 3 :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hd v))
  exact ⟨Directory.numbered N hs host link⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Parallel networks on dependent families

Inputs and outputs carry disjoint named bit sets for each component.
Parallel realization uses the sum of the component budgets.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

variable {I : Type} [Fintype I]

abbrev Fmt.pi (A : I → Format) : Format :=
  ⟨∀ i, (A i).obj, Σ i, (A i).pins,
    (Equiv.piCongrRight (fun i => (A i).code)).trans
      (Equiv.piCurry (fun i (_ : (A i).pins) => Bool)).symm⟩

@[simp] theorem Fmt.width_pi (A : I → Format) :
    (Fmt.pi A).width = ∑ i, (A i).width := Fintype.card_sigma

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem Kernel.renamePins {A B C D : Format} {f : A.obj → B.obj → F}
    {g : C.obj → D.obj → F} {n : ℕ} (h : Kernel F u L A B f n)
    (e : A.pins ≃ C.pins) (d : B.pins ≃ D.pins)
    (hg : ∀ x y, f (A.code.symm (x ∘ e)) (B.code.symm (y ∘ d)) =
      g (C.code.symm x) (D.code.symm y)) : Kernel F u L C D g n := by
  intro a b i j
  have k := h a b (e.trans i) (d.trans j)
  simp only [view_apply, Equiv.coe_trans, ← Function.comp_assoc, hg] at k
  exact k

private def optionPins (A : Option I → Format) :
    (A none).pins ⊕ (Σ i, (A (some i)).pins) ≃ Σ i, (A i).pins where
  toFun
    | .inl x => ⟨none, x⟩
    | .inr ⟨i, x⟩ => ⟨some i, x⟩
  invFun
    | ⟨none, x⟩ => .inl x
    | ⟨some i, x⟩ => .inr ⟨i, x⟩
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, x⟩ <;> rfl

theorem Kernel.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj → F}
    {m : I → ℕ} (h : ∀ i, Kernel F u L (A i) (B i) (f i) (m i)) :
    Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i) := by
  refine Fintype.induction_empty_option (P := fun I => ∀ (A B : I → Format)
    (f : (i : I) → (A i).obj → (B i).obj → F) (m : I → ℕ),
    (∀ i, Kernel F u L (A i) (B i) (f i) (m i)) →
      Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i))
    ?_ ?_ ?_ I A B f m h
  · intro J I _ e ih A B f m h
    let _ := Fintype.ofEquiv I e.symm
    have k := ih (fun j => A (e j)) (fun j => B (e j)) (fun j => f (e j))
      (fun j => m (e j)) (fun j => h (e j))
    rw [e.sum_comp] at k
    refine k.renamePins (e.sigmaCongrLeft (β := fun i => (A i).pins))
      (e.sigmaCongrLeft (β := fun i => (B i).pins)) ?_
    intro x y
    exact e.prod_comp (fun i => f i ((Fmt.pi A).code.symm x i) ((Fmt.pi B).code.symm y i))
  · intro A B f m h
    let emp (C : PEmpty → Format) : (Fmt.pi C).pins ≃ slots .unit :=
      ⟨fun x => x.1.elim, Empty.elim, fun x => x.1.elim, fun x => Empty.elim x⟩
    refine Kernel.of_layout (emp A) (emp B) ⟨0, Nat.zero_le _, ?_⟩
    simpa using (Wide.empty (K := F) (u := u) (labels := L))
  · intro J _ ih A B f m h
    have k := ih (fun j => A (some j)) (fun j => B (some j)) (fun j => f (some j))
      (fun j => m (some j)) (fun j => h (some j))
    rw [Fintype.sum_option]
    refine ((h none).par k).renamePins (optionPins A) (optionPins B) ?_
    intro x y
    rw [Fintype.prod_option]
    rfl

theorem Map.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj}
    {m : I → ℕ} (h : ∀ i, Map F u L (A i) (B i) (f i) (m i)) :
    Map F u L (Fmt.pi A) (Fmt.pi B) (fun x i => f i (x i)) (∑ i, m i) := by
  unfold Map at h ⊢
  convert Kernel.family h using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Weighted deterministic maps on a common set of labels

Weights can encode rejection as well as field scalars withdrawn
during intermediate contractions. They multiply under composition.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical
variable {F : Type} [Field F] {A B C D : Format} {u m n : ℕ} {L : Set (Table F)}

def Action (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (w : A.obj → F) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then w x else 0) m

def lookup (F : Type) (A B : Format) (f : A.obj → B.obj → F) : Table F :=
  ⟨word A.width, word B.width, fun x y => f (view A (names A) x) (view B (names B) y)⟩

theorem Kernel.lookup {f : A.obj → B.obj → F} (hu : A.width + B.width ≤ u)
    (hl : Assembly.lookup F A B f ∈ L) : Kernel F u L A B f (1 + A.width + B.width) := by
  apply Kernel.of_layout (names A) (names B)
  exact ⟨_, by simp [add_assoc], .table _ _ _ (by simpa using hu) (.inr hl)⟩

theorem Kernel.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj → F)
    (h : ∀ i, Kernel F u L A B (f i) m) :
    Kernel F u L (.vec t A) (.vec t B) (fun x y => ∏ i, f i (x i) (y i)) (2 ^ t * m) := by
  have hs := Kernel.family (A := fun _ => A) (B := fun _ => B) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  exact hs.renamePins (Equiv.sigmaEquivProd _ _) (Equiv.sigmaEquivProd _ _) fun _ _ => rfl

namespace Action
variable {f : A.obj → B.obj} {w : A.obj → F}

theorem mono (h : Action F u L A B f w m) (hm : m ≤ n) : Action F u L A B f w n :=
  Kernel.mono h hm

theorem of_map (h : Map F u L A B f m) : Action F u L A B f (fun _ => 1) m := h

theorem comp {g : B.obj → C.obj} {v : B.obj → F}
    (h : Action F u L A B f w m) (k : Action F u L B C g v n) :
    Action F u L A C (g ∘ f) (fun x => w x * v (f x)) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  have hh := Kernel.comp h k
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  simpa only [Action, Function.comp_apply, mul_ite, mul_zero] using hh

theorem par {g : C.obj → D.obj} {v : C.obj → F} (h : Action F u L A B f w m)
    (k : Action F u L C D g v n) :
    Action F u L (.pair A C) (.pair B D) (Prod.map f g) (fun x => w x.1 * v x.2) (m + n) := by
  have hh := Kernel.par h k
  simp only [ite_mul, zero_mul] at hh
  simpa only [Action, Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, mul_ite, mul_zero] using hh

theorem pre {g : C.obj → A.obj} (h : Action F u L A B f w m) (k : Map F u L C A g n) :
    Action F u L C B (f ∘ g) (w ∘ g) (n + m) := k.then_kernel h

theorem post {g : B.obj → C.obj} (h : Action F u L A B f w m) (k : Map F u L B C g n) :
    Action F u L A C (g ∘ f) w (m + n) := by
  simpa only [mul_one] using h.comp (of_map k)

theorem vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (w : Coloring.B t → A.obj → F)
    (h : ∀ i, Action F u L A B (f i) (w i) m) :
    Action F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (fun x => ∏ i, w i (x i)) (2 ^ t * m) := by
  have hk := Kernel.vec _ h
  unfold Action
  convert hk using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

end Action

theorem Map.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (h : ∀ i, Map F u L A B (f i) m) :
    Map F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (2 ^ t * m) := by
  have he := Action.vec f _ (fun i => Action.of_map (h i))
  simp only [Finset.prod_const_one] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Partial computation on encoded states

Only reachable records need to be checked. Auxiliary data may be
kept by charging its actual width. Zero weight rejects a branch.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)} {I J : Type*}
  {A B C D : Format}

def Computes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (x : I → A.obj) (y : I → B.obj) (w : I → F) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L A B f m ∧ ∀ i v, f (x i) v = if y i = v then w i else 0

namespace Computes

variable {x : I → A.obj} {y : I → B.obj} {z : I → C.obj}
  {w v : I → F}

theorem restrict (h : Computes F u L A B x y w m) (j : J → I) :
    Computes F u L A B (x ∘ j) (y ∘ j) (w ∘ j) m :=
  let ⟨f, k, he⟩ := h
  ⟨f, k, fun i => he (j i)⟩

theorem mono (h : Computes F u L A B x y w m) (hm : m ≤ n) :
    Computes F u L A B x y w n :=
  let ⟨f, k, he⟩ := h
  ⟨f, k.mono hm, he⟩

theorem comp (h : Computes F u L A B x y w m) (k : Computes F u L B C y z v n) :
    Computes F u L A C x z (fun i => w i * v i) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.comp hg, fun i t => ?_⟩
  simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hg', mul_ite, mul_zero]

theorem par {q : I → D.obj} (h : Computes F u L A B x y w m) (k : Computes F u L C D z q v n) :
    Computes F u L (.pair A C) (.pair B D) (fun i => (x i, z i)) (fun i => (y i, q i))
      (fun i => w i * v i) (m + n) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.par hg, fun i t => ?_⟩
  simp only [he, hg', ite_mul, zero_mul]
  simp only [Prod.ext_iff, ite_and, mul_ite, mul_zero]

theorem of_action {f : A.obj → B.obj} {p : A.obj → F} (h : Action F u L A B f p m)
    (hf : ∀ i, f (x i) = y i) (hp : ∀ i, p (x i) = w i) : Computes F u L A B x y w m :=
  ⟨_, h, fun i t => by simp only [hf, hp]⟩

theorem of_map {f : A.obj → B.obj} (h : Map F u L A B f m)
    (hf : ∀ i, f (x i) = y i) : Computes F u L A B x y (fun _ => 1) m :=
  of_action (Action.of_map h) hf (fun _ => rfl)

theorem pair (hu : 3 ≤ u) (h : Computes F u L A B x y w m) (k : Computes F u L A C x z v n) :
    Computes F u L A (.pair B C) x (fun i => (y i, z i)) (fun i => w i * v i)
      (20 * A.width + (m + n)) := by
  have c : Circuit F A (.pair A A) (fun a => (a, a)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro a (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  have cp := of_map (L := L) (x := x) (Map.circuit hu c) (fun _ => rfl)
  have hh := cp.comp (h.par k)
  simpa only [one_mul, ← mul_assoc, show 4 * 5 = 20 by decide] using hh

end Computes
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# A controlled permutation of wide records

The tag order on the binary tree may differ from the numerical
order of addresses. A fixed permutation of the source slots
reconciles the two orders without any gates.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Install
open scoped Classical

variable {F : Type} [Field F] {j v m : ℕ}

theorem labeled_perm {A D : Type} (name : B j ≃ A) (a : B j → A)
    (x y : B j → D) :
    (List.ofFn (fun i => (a i, y i))).Perm (List.ofFn (fun i => (name i, x i))) ↔
      Function.Bijective a ∧ ∀ i, y i = x (name.symm (a i)) := by
  constructor
  · intro h
    have he := h.map Prod.fst
    simp only [List.map_ofFn, Function.comp_def] at he
    have hi := List.nodup_ofFn.mp (he.symm.nodup (List.nodup_ofFn.mpr name.injective))
    have hh : Function.Surjective a := by
      intro k
      exact List.mem_ofFn.mp (he.symm.subset (List.mem_ofFn.mpr ⟨name.symm k, name.apply_symm_apply _⟩))
    refine ⟨⟨hi, hh⟩, fun i => ?_⟩
    obtain ⟨l, hl⟩ := List.mem_ofFn.mp (h.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [← (Prod.mk.inj hl).1, name.symm_apply_apply]
    exact (Prod.mk.inj hl).2.symm
  · rintro ⟨ha, h⟩
    let e := (Equiv.ofBijective a ha).trans name.symm
    have he : (fun i => (a i, y i)) = (fun i => (name i, x i)) ∘ e := by
      funext i
      exact Prod.ext (name.apply_symm_apply _).symm (h i)
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

abbrev PermBus (j v : ℕ) :=
  (B j × slots (word v)) ⊕ (B j × (slots (word j) ⊕ slots (word v)))

def PermBus.address (z : PermBus j v → Bool) (i : B j) :=
  Control.decode j (fun p => z (.inr (i, .inl p)))

def PermBus.valid (z : PermBus j v → Bool) : Prop :=
  Function.Bijective (address z) ∧ ∀ i p, z (.inr (i, .inr p)) = z (.inl (address z i, p))

theorem permutation_weight (ht : Radix.Tag F j v m) :
    Weight F (fun z : PermBus j v → Bool => if PermBus.valid z then 1 else 0) m := by
  obtain ⟨A, hA⟩ := Layout.exists_tree (word j) j
  obtain ⟨B, hB⟩ := Layout.exists_tree (word v) j
  obtain ⟨C, hC⟩ := Layout.exists_tree (Tagged.row j (word v)) j
  let a := A.read (Tagged.indices j)
  have hi : Function.Injective a := List.nodup_ofFn.mp (by rw [hA]; exact Tagged.indices_nodup _)
  let π := Equiv.ofBijective (Control.index j ∘ a)
    (Finite.injective_iff_bijective.mp ((Control.index j).injective.comp hi))
  let e := ((π.symm.prodCongr (.refl _)).trans B.positions).sumCongr C.positions
  apply Weight.of_layout (a := Tagged.inputs j (word v)) e
  refine ⟨m, le_rfl, ?_⟩
  unfold Radix.Tag at ht
  convert ht using 1
  funext ⟨x, y⟩ _
  let z := bits (Tagged.inputs j (word v)) (x, y) ∘ e
  let n := π.trans (Control.index j).symm
  let s := fun i => (C.read y i).1
  let t := fun i => (C.read y i).2
  have hn : ⇑n = a := by funext i; exact (Control.index j).symm_apply_apply _
  have hL : flatten j (Tagged.label j x) = List.ofFn (fun i => (n i, B.read x i)) := by
    rw [Tagged.label, Control.flatten_zip, ← hB, ← hA, Control.zip_ofFn, hn]
  have hR : flatten j y = List.ofFn (fun i => (s i, t i)) := (hC y).symm
  have he (i : Coloring.B j) : PermBus.address z i = Control.index j (s i) := rfl
  have hb : Function.Bijective (PermBus.address z) ↔ Function.Bijective s := by
    constructor
    · intro h
      have h' := (Control.index j).symm.bijective.comp h
      simpa only [Function.comp_def, he, Equiv.symm_apply_apply] using h'
    · exact fun h => (Control.index j).bijective.comp h
  have hy (i : Coloring.B j) : (∀ p, z (.inr (i, .inr p)) = z (.inl (PermBus.address z i, p))) ↔
      t i = B.read x (n.symm (s i)) := by
    change _ ↔ (bits (word v)).symm _ = (bits (word v)).symm _
    rw [(bits (word v)).symm.injective.eq_iff, funext_iff]
    rfl
  have hv : PermBus.valid z ↔ (flatten j y).Perm (flatten j (Tagged.label j x)) := by
    rw [hL, hR, labeled_perm, PermBus.valid, hb]
    simp only [hy]
  change (if PermBus.valid z then (1 : F) else 0) = Tagged.tag F j (word v) (x, y) ()
  simp only [Tagged.tag, Tagged.permuted, hv]

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Tagged exchange on a vector of records with an arbitrary bit format -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Install
open scoped Classical

variable {F : Type} [Field F] {j v m u : ℕ} {L : Set (Table F)} (A : Format)

abbrev exchangeIn (j : ℕ) := (Perm j).pair (.vec j A)
abbrev exchangeOut (j : ℕ) := Format.vec j A

def exchange (F : Type) [Field F] (x : (exchangeIn A j).obj) (y : (exchangeOut A j).obj) : F :=
  if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0

def exchangeCheck (F : Type) [Field F] (z : (exchangeIn A j).pins ⊕ (exchangeOut A j).pins → Bool) :=
  exchange A F ((exchangeIn A j).code.symm (z ∘ Sum.inl)) ((exchangeOut A j).code.symm (z ∘ Sum.inr))

private def namesIn (e : A.pins ↪ slots (word v)) :
    (exchangeIn A j).pins ⊕ (exchangeOut A j).pins ↪ PermBus j v :=
  ((Equiv.sumComm _ _).sumCongr (.refl _)).toEmbedding.trans
    ((Equiv.sumAssoc _ _ _).toEmbedding.trans
      (((Function.Embedding.refl _).prodMap e).sumMap
        ((Equiv.prodSumDistrib _ _ _).symm.toEmbedding.trans
          ((Function.Embedding.refl _).prodMap ((Function.Embedding.refl _).sumMap e)))))

private theorem pad_weight {I T : Type} [Fintype I] [Fintype T] (e : I ↪ T)
    {f : (T → Bool) → F} (h : Weight F f m) :
    Weight F (fun x => f (Function.extend e x (fun _ => false)))
      (Fintype.card I + 34 * Fintype.card T + m) := by
  have hd : Depends (fun x => Function.extend e x (fun _ => false)) 1 := by
    intro k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hk
      exact ⟨{a}, by simp, fun x y h => by simpa [e.injective.extend_apply] using h a (by simp)⟩
    · exact ⟨∅, by simp, fun x y _ => by simp only [Function.extend_apply' _ _ _ hk]⟩
  exact (hd.bnet F).weight h

theorem exchange_weight (ht : Radix.Tag F j v m) (ha : A.width ≤ v) :
    Weight F (exchangeCheck (j := j) A F) (m + 100 * 2 ^ j * (j + v + 1)) := by
  obtain ⟨e⟩ : Nonempty (A.pins ↪ slots (word v)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Format.width] using ha)
  let k := namesIn (j := j) A e
  have h := pad_weight k (permutation_weight ht)
  have hn : Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) +
      34 * Fintype.card (PermBus j v) + m ≤ m + 100 * 2 ^ j * (j + v + 1) := by
    have hh := Fintype.card_le_of_embedding k
    change Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) ≤ Fintype.card (PermBus j v) at hh
    have he : Fintype.card (PermBus j v) = 2 ^ j * v + 2 ^ j * (j + v) := by simp [PermBus]
    rw [he] at hh ⊢
    generalize Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) = n at hh ⊢
    ring_nf at hh ⊢
    omega
  convert h.mono hn using 1
  funext z
  let t := Function.extend k z (fun _ => false)
  let x := (exchangeIn A j).code.symm (z ∘ Sum.inl)
  let y := (exchangeOut A j).code.symm (z ∘ Sum.inr)
  have h₁ (i : B j) (s : A.pins) : t (.inl (i, e s)) = z (.inl (.inr (i, s))) :=
    k.injective.extend_apply _ _ (.inl (.inr (i, s)))
  have h₂ (i : B j) (s : A.pins) : t (.inr (i, .inr (e s))) = z (.inr (i, s)) :=
    k.injective.extend_apply _ _ (.inr (i, s))
  have haddr : PermBus.address t = x.1 := by
    funext i
    apply congrArg (Control.decode j)
    funext s
    exact k.injective.extend_apply _ _ (.inl (.inl (i, s)))
  have hp (i l : B j) :
      y i = x.2 l ↔ ∀ s, t (.inr (i, .inr s)) = t (.inl (l, s)) := by
    change A.code.symm _ = A.code.symm _ ↔ _
    rw [A.code.symm.injective.eq_iff, funext_iff]
    constructor
    · intro he s
      by_cases hs : s ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hs
        rw [h₁, h₂]
        exact he _
      have he₁ : Sum.inr (i, Sum.inr s) ∉ Set.range k := by
        rintro ⟨(a | a) | a, hh⟩ <;> first
          | solve | cases hh
          | exact hs ⟨a.2, Sum.inr.inj (Prod.mk.inj (Sum.inr.inj hh)).2⟩
      have he₂ : Sum.inl (l, s) ∉ Set.range k := by
        rintro ⟨(a | a) | a, hh⟩ <;> first
          | solve | cases hh
          | exact hs ⟨a.2, (Prod.mk.inj (Sum.inl.inj hh)).2⟩
      simp only [t, Function.extend_apply' _ _ _ he₁, Function.extend_apply' _ _ _ he₂]
    · intro h s
      exact (h₂ i s).symm.trans ((h (e s)).trans (h₁ l s))
  have he : PermBus.valid t ↔ Function.Bijective x.1 ∧ y = x.2 ∘ x.1 := by
    simp only [PermBus.valid, haddr, funext_iff, Function.comp_apply, hp]
  change (if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then (1 : F) else 0) =
    if PermBus.valid t then 1 else 0
  simp only [he]

theorem permutation_kernel (hu : 3 ≤ u) (ht : Radix.Tag F j v m) (ha : A.width ≤ v) :
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F)
      (4 * m + 1000 * 2 ^ j * (j + v + 1)) := by
  have h := Kernel.of_weight hu (Transcript.of_weight (L := L) hu (exchange_weight A ht ha))
  have hh : 4 * (m + 100 * 2 ^ j * (j + v + 1)) + 4 * (exchangeOut A j).width ≤ 4 * m + 1000 * 2 ^ j * (j + v + 1) := by
    rw [Format.width_vec]
    have := Nat.mul_le_mul_left (2 ^ j) ha
    ring_nf at this ⊢
    omega
  simpa [exchangeCheck, Function.comp_def] using h.mono hh

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# A common interface for exchanging wide records

The compression argument uses a trivalent tagged permutation.
The many-list descent can instead spend a sorting table. Both
realizations have the same bit-level correctness condition.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

def Access (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) (j v n : ℕ) : Prop :=
  ∀ A : Format, A.width ≤ v →
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F) (4 * n + 1000 * 2 ^ j * (j + v + 1))

variable {F : Type} [Field F] {u j v n : ℕ} {L : Set (Table F)}

theorem Access.tag (h : 3 ≤ u) (ht : Radix.Tag F j v n) : Access F u L j v n :=
  fun A => permutation_kernel A h ht

theorem Access.widen {u' : ℕ} {L' : Set (Table F)} (h : Access F u L j v n)
    (hu : u ≤ u') (hL : L ⊆ L') : Access F u' L' j v n :=
  fun A ha => (h A ha).widen hu hL

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Transcript.Cost -/
/-!
# Encoding processor records without multiplicity

A transcript need only satisfy the aggregate and pointwise bounds when
it is accepted. The unused slots have prescribed contents.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Finset Classical

variable {P V k : ℕ} {R : Type}

def readRecord (x : Fin P → R) : Fin (P + 1) → Option (Fin P × R) :=
  Fin.lastCases none (fun p => some (p, x p))

def name : Option (Fin P × R) → Fin (P + 1)
  | none => Fin.last P
  | some (p, _) => p.castSucc

@[simp] theorem name_read (x : Fin P → R) (p : Fin (P + 1)) : name (readRecord x p) = p := by
  induction p using Fin.lastCases <;> simp [name, readRecord]

abbrev Records (P V k : ℕ) (R : Type) := Slot P V k → Option (Fin P × R)

/-- All occupied positions have the right charge and payload. An inactive
position carries no payload. -/
def Encodes (c : Fin P → R → ℕ) (x : Fin P → R) (y : Records P V k R) : Prop :=
  (∀ j : Fin (k + 1), OrderedSeats (bucket (fun p => c p (x p)) j.val)
    (fun s => name (y ⟨j, s⟩))) ∧
  ∀ s, y s = readRecord x (name (y s))

theorem unique_encoding (c : Fin P → R → ℕ) (x : Fin P → R)
    (hp : ∀ i, 0 < c i (x i)) (hs : ∑ i, c i (x i) ≤ V) :
    ∃! y : Records P V k R, Encodes c x y := by
  have h (j : Fin (k + 1)) := unique_seats _ (bucket_capacity hp hs j)
  let y : Records P V k R := fun s => readRecord x ((h s.1).choose s.2)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j; simpa only [y, name_read] using (h j).choose_spec.1
  · intro s; simp only [y, name_read]
  · intro z hz
    funext ⟨j, t⟩
    rw [hz.2]
    have he := (h j).choose_spec.2 _ (hz.1 j)
    exact congrArg (readRecord x) (congrFun he t)

theorem Encodes.covers {c : Fin P → R → ℕ} {x : Fin P → R} {y : Records P V k R}
    (h : Encodes c x y) (hc : ∀ i, c i (x i) ≤ 2 ^ k) (p : Fin P) :
    ∃ s : Slot P V k, y s = some (p, x p) := by
  have hp : Nat.clog 2 (c p (x p)) ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr (hc p)
  let j : Fin (k + 1) := ⟨_, Nat.lt_succ_of_le hp⟩
  obtain ⟨i, hi⟩ := ((h.1 j).2.1 p).mpr (by simp [bucket, j])
  refine ⟨⟨j, i⟩, ?_⟩
  change name (y ⟨j, i⟩) = p.castSucc at hi
  rw [h.2, hi]; simp [readRecord]

theorem Encodes.unique {c : Fin P → R → ℕ} {x z : Fin P → R} {y : Records P V k R}
    (h : Encodes c x y) (hc : ∀ i, c i (x i) ≤ 2 ^ k) (hz : Encodes c z y) : x = z := by
  funext p
  obtain ⟨s, he⟩ := h.covers hc p
  have ht := hz.2 s
  simpa [he, name, readRecord] using ht

/-- A bijective witness relation preserves a weighted sum in all
characteristics. Rejected configurations can have arbitrary lengths. -/
theorem encode_sum {F : Type} [AddCommMonoid F] [Fintype R]
    (c : Fin P → R → ℕ) (good : (Fin P → R) → Prop) (f : (Fin P → R) → F)
    (g : Records P V k R → F)
    (bounds : ∀ x, good x → (∀ i, 0 < c i (x i) ∧ c i (x i) ≤ 2 ^ k) ∧ ∑ i, c i (x i) ≤ V)
    (match_value : ∀ x y, good x → Encodes c x y → g y = f x)
    (reject : ∀ y, (¬∃ x, good x ∧ Encodes c x y) → g y = 0) :
    ∑ y, g y = ∑ x, if good x then f x else 0 := by
  have row (y : Records P V k R) :
      g y = ∑ x, if good x ∧ Encodes c x y then f x else 0 := by
    by_cases h : ∃ x, good x ∧ Encodes c x y
    · obtain ⟨x, hx, he⟩ := h
      have hu (z) : good z ∧ Encodes c z y ↔ z = x :=
        ⟨fun hz => (he.unique (fun i => ((bounds x hx).1 i).2) hz.2).symm,
          fun ez => ez.symm ▸ And.intro hx he⟩
      simp only [hu, sum_ite_eq', mem_univ, ite_true]
      exact match_value x y hx he
    · rw [reject y h]
      simp only [not_exists] at h
      simp only [h, ite_false, sum_const_zero]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : good x
  · obtain ⟨hp, hs⟩ := bounds x hx
    obtain ⟨y, hy, hu⟩ := unique_encoding (k := k) c x (fun i => (hp i).1) hs
    have hz (z) : Encodes c x z ↔ z = y := ⟨hu z, fun e => e.symm ▸ hy⟩
    simp only [hx, true_and, hz, sum_ite_eq', mem_univ, ite_true]
  · simp only [hx, false_and, ite_false, sum_const_zero]

end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section
/-!
# Connecting local weighted checks by packet communication

A sheet has fixed positions for guesses, advice, and message records.
Inactive records carry distinct dummy identifiers. The local factors
may include previously realized subnetworks or individual dictionary
entries. There is a single global check on the message tapes.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

structure Sheet (K : Type) (x y : Wire) (j H w : ℕ) where
  privateBits : Wire
  I : Type
  [finite : Fintype I]
  port : I → Wire
  data : ∀ i, Val (port i) → K
  read : ∀ i, slots (port i) → slots (.pair (.pair x y) privateBits)
  messages : slots (tree j (Messages.row H w)) → slots (.pair (.pair x y) privateBits)

attribute [instance] Sheet.finite

noncomputable section
namespace Sheet
open Classical

variable {K : Type} [Field K] {a b : Wire} {j H w : ℕ} (S : Sheet K a b j H w)

def eval (x : Val a) (y : Val b) : K :=
  ∑ z : Val S.privateBits,
    if Messages.valid j H w (Install.project S.messages ((x, y), z))
    then ∏ i, S.data i (Install.project (S.read i) ((x, y), z)) else 0

def volume (cost : S.I → ℕ) :=
  wd a + wd b + wd S.privateBits + ∑ i, cost i

private def allPorts : Option S.I → Wire
  | none => tree j (Messages.row H w)
  | some i => S.port i

private def allData : (i : Option S.I) → Val (S.allPorts i) → K
  | none => fun x => if Messages.valid j H w x then 1 else 0
  | some i => S.data i

private def allReads : (i : Option S.I) → slots (S.allPorts i) → slots (.pair (.pair a b) S.privateBits)
  | none => S.messages
  | some i => S.read i

theorem build {F : Type} [Field F] [Algebra F K] {r m : ℕ} {L : Set (Table K)}
    (hr : 3 ≤ r) (tag : Radix.Tag F j (H + w + 2) m) (cost : S.I → ℕ)
    (localChecks : ∀ i, ∃ s ≤ cost i, Wide K r L (S.port i) .unit (fun x _ => S.data i x) s) :
    ∃ s ≤ 9 * S.volume cost + 36 * (m + 10000 * 2 ^ j * (w + (1 + H) * (j + 1) ^ 2)),
      Wide K r L a b S.eval s := by
  obtain ⟨n, hn, check⟩ := Messages.net tag
  let t : Option S.I → ℕ := fun i => i.elim (4 * n) cost
  have factors (i : Option S.I) :
      ∃ s ≤ t i, Wide K r L (S.allPorts i) .unit (fun x _ => S.allData i x) s := by
    cases i with
    | some i => exact localChecks i
    | none =>
      have hm := check.map (algebraMap F K)
      simp only [apply_ite (algebraMap F K), map_one, map_zero] at hm
      exact hm.includeWide hr
  obtain ⟨s, hs, hw⟩ := wide S.allPorts S.allData t S.allReads hr factors
  refine ⟨s, ?_, ?_⟩
  · rw [Fintype.sum_option] at hs
    dsimp [volume, t] at hs ⊢
    omega
  · have he : value S.allPorts S.allData S.allReads = S.eval := by
      funext x y
      unfold value eval
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.prod_option]
      simp only [allPorts, allData, allReads]
      split_ifs <;> simp_all only [ite_true, ite_false, one_mul, zero_mul]
    rwa [he] at hw

end Sheet
end
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section
/-!
# Cost of fixed transcript communication

Choose a power of the height large enough for the wide-record routing
estimate and the ordinary sort of the headers. Local polylogarithmic
losses and a small power spent on routing fit within any positive slack.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Sheet
open Filter

private theorem widths (A h j H : ℕ) (hh : 1 ≤ h) (hj : j ≤ h ^ 2) (hH : H ≤ h ^ 2) :
    let w := h ^ (2 * A + 6)
    j ^ A ≤ H + w + 2 ∧ H + w + 2 ≤ 4 * w ∧ w + (1 + H) * (j + 1) ^ 2 ≤ 9 * w := by
  let w := h ^ (2 * A + 6)
  have hw : h ^ 6 ≤ w := pow_le_pow_right₀ hh (by omega)
  have h2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have h6 : h ^ 2 ≤ h ^ 6 := pow_le_pow_right₀ hh (by decide)
  have hscale : j ^ A ≤ w := calc
    _ ≤ (h ^ 2) ^ A := Nat.pow_le_pow_left hj _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hh (by omega)
  have hheads : (1 + H) * (j + 1) ^ 2 ≤ 8 * w := calc
    _ ≤ (2 * h ^ 2) * (2 * h ^ 2) ^ 2 := by gcongr <;> omega
    _ = 8 * h ^ 6 := by ring
    _ ≤ 8 * w := Nat.mul_le_mul_left _ hw
  change j ^ A ≤ H + w + 2 ∧ H + w + 2 ≤ 4 * w ∧ w + (1 + H) * (j + 1) ^ 2 ≤ 9 * w
  omega

private theorem eventually_small {τ ζ : ℝ} (hz : 2 * ζ < τ) (q : ℕ) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, C * (h : ℝ) ^ (2 * ζ) * (Real.log h) ^ q ≤ (h : ℝ) ^ τ := by
  have he := (isLittleO_log_rpow_rpow_atTop (q : ℝ) (sub_pos.mpr hz)).const_mul_left C
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually he.eventuallyLE] with h hh hb
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hh'.le _)] at hb
  calc
    _ = C * (Real.log h) ^ q * (h : ℝ) ^ (2 * ζ) := by ring
    _ ≤ (h : ℝ) ^ (τ - 2 * ζ) * (h : ℝ) ^ (2 * ζ) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (by positivity)
    _ = _ := by rw [← Real.rpow_add hh', sub_add_cancel]

/-- Fix the chunk width and processor overhead before fixing the exponent on
local logarithmic factors. In particular, the latter can affect the threshold
but cannot enter the polynomial exponent on the number of processors. -/
theorem realizes {F : Type} [Field F] (wide : Radix.WideTag F)
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra F K] (x y : Wire) (P V j H r : ℕ) (L : Set (Table K))
      (S : Sheet K x y j H (h ^ A)) (cost : S.I → ℕ),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → 3 ≤ r →
      (∀ i, ∃ s ≤ cost i, Wide K r L (S.port i) .unit (fun t _ => S.data i t) s) →
      (S.volume cost + 2 ^ j * h ^ A : ℕ) ≤ (Real.log h) ^ q * (V + (P : ℝ) * h ^ (A + c)) →
      ∃ s, Wide K r L x y S.eval s ∧ (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  let ζ := min τ 1 / 4
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz' : 2 * ζ < min τ 1 := by unfold ζ; linarith [lt_min hτ (by norm_num : (0 : ℝ) < 1)]
  obtain ⟨B, _, C, ht⟩ := wide ζ hz
  have hc : 0 ≤ C := by
    obtain ⟨m, _, hb⟩ := ht 1 1 le_rfl (by simp)
    norm_num at hb
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let A := 2 * B + 6
  let D := 9 + 36 * (4 * C + 90000)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨A, A + c + 1, by unfold A; omega, fun q => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_small hz' q D]
    with h hh hsmall K _ _ x y P V j H r L S cost hj hj' hH hr localChecks hvol
  let w := h ^ A
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  obtain ⟨hwidth, hdata, hheads⟩ := widths B h j H hh hj' hH
  obtain ⟨m, hm, hcost⟩ := ht j (H + w + 2) hj hwidth
  obtain ⟨s, hs, hsnet⟩ := S.build hr hm cost localChecks
  refine ⟨s, hsnet, ?_⟩
  let t := (h : ℝ) ^ (2 * ζ)
  have ht' : 1 ≤ t := Real.one_le_rpow hh' (by positivity)
  have hjz : (j : ℝ) ^ ζ ≤ t := calc
    _ ≤ ((h : ℝ) ^ 2 : ℝ) ^ ζ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj') hz.le
    _ = _ := by unfold t; rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  let U : ℝ := 2 ^ j * w
  have hU : 0 ≤ U := by unfold U; positivity
  have hcm : (m : ℝ) ≤ 4 * C * U * t := calc
    _ ≤ C * (2 : ℝ) ^ j * (H + w + 2 : ℕ) * (j : ℝ) ^ ζ := hcost
    _ ≤ C * (2 : ℝ) ^ j * (4 * (w : ℝ)) * t := by gcongr; exact_mod_cast hdata
    _ = _ := by unfold U; ring
  have hcs : s ≤ 9 * S.volume cost + 36 * (m + 90000 * (2 ^ j * w)) := by
    refine hs.trans ?_
    rw [show 90000 * (2 ^ j * w) = 10000 * 2 ^ j * (9 * w) by ring]
    gcongr
  have hnet : (s : ℝ) ≤ 9 * (S.volume cost : ℝ) + 36 * ((m : ℝ) + 90000 * U) := by
    unfold U; exact_mod_cast hcs
  have hst : (s : ℝ) ≤ D * t * ((S.volume cost : ℝ) + U) := by
    have h1 : 9 ≤ D * t := by unfold D; nlinarith
    have h2 : 36 * (4 * C * t + 90000) ≤ D * t := by unfold D; nlinarith
    nlinarith only [hnet, hcm, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (S.volume cost)),
      mul_le_mul_of_nonneg_right h2 hU]
  calc
    _ ≤ D * t * ((S.volume cost : ℝ) + U) := hst
    _ ≤ D * t * ((Real.log h) ^ q * (V + (P : ℝ) * h ^ (A + c))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [U, w, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hvol
    _ ≤ (h : ℝ) ^ (min τ 1) * (V + (P : ℝ) * h ^ (A + c)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ _ := by
      rw [mul_add, pow_succ, mul_comm ((h : ℝ) ^ (min τ 1)) ((P : ℝ) * _), mul_assoc]
      have h₁ := Real.rpow_le_rpow_of_exponent_le hh' (min_le_left τ 1)
      have h₂ := Real.rpow_le_rpow_of_exponent_le hh' (min_le_right τ 1)
      rw [Real.rpow_one] at h₂
      gcongr

end OAI.LinearAlgebra.MatrixExponent.Transcript.Sheet
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Calls -/
section
/-!
# Bit-addressed memory tapes

A row specifies an address, the bit before the access and the bit
after it. Initial contents are zero. Reads can write back the same
bit, and initialization by advice can be implemented by writes.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

abbrev Row (w : ℕ) := Format.pair (.addr w) (.pair .bit .bit)

abbrev Tape (j w : ℕ) := Format.vec j (Row w)

variable {j w : ℕ}

def cells (x : (Tape j w).obj) : ℕ → B w → Bool
  | 0 => fun _ => false
  | n + 1 => if h : n < 2 ^ j then
      Function.update (cells x n) (x ⟨n, h⟩).1 (x ⟨n, h⟩).2.2
    else cells x n

def Valid (x : (Tape j w).obj) : Prop :=
  ∀ i, (x i).2.1 = cells x i.val (x i).1

instance (x : (Tape j w).obj) : Decidable (Valid x) := by unfold Valid; infer_instance

theorem written (x : (Tape j w).obj) (i : B j) :
    cells x (i.val + 1) (x i).1 = (x i).2.2 := by
  rw [cells, dif_pos i.isLt, Function.update_self]

theorem unchanged (x : (Tape j w).obj) (a : B w) {start stop : ℕ} (h : start ≤ stop)
    (hn : ∀ i : B j, start ≤ i.val → i.val < stop → (x i).1 ≠ a) :
    cells x stop a = cells x start a := by
  induction stop, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hh := ih (fun i h₁ h₂ => hn i h₁ (by omega))
    rw [cells]
    split
    · rename_i hi
      rw [Function.update_of_ne (hn ⟨n, hi⟩ h (Nat.lt_succ_self n)).symm]
      exact hh
    · exact hh

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section
/-!
# Deterministic bit-graph programs with random-access memory

A gate sees a limited number of ordered arguments, plus one bit
of random-access memory. It produces one wire value and specifies
the new value of that cell. Returning the old value implements
read-only access. Gates may use constants and reuse any old wire.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

abbrev Source (X : Type) (j : ℕ) := X ⊕ (Bool ⊕ B j)

def Available {X : Type} {j : ℕ} (i : B j) : Source X j → Prop
  | .inr (.inr k) => k < i
  | _ => True

structure Program (X : Type) (j w r : ℕ) where
  address : B j → slots (word w) → Source X j
  args : B j → Fin r → Source X j
  instruction : B j → (Fin r → Bool) → Bool → Bool × Bool
  address_ready : ∀ i k, Available i (address i k)
  args_ready : ∀ i k, Available i (args i k)

/-- The columns are the memory bit before and after the access and
the value on the gate's output wire. -/
abbrev Trace (j : ℕ) := B j → Fin 3 → Bool

variable {X : Type} {j w r : ℕ}

def signal (x : X → Bool) (t : Trace j) : Source X j → Bool :=
  Sum.elim x (Sum.elim id (fun i => t i 2))

namespace Program
variable (P : Program X j w r) (x : X → Bool)

def addr (t : Trace j) (i : B j) : B w := Control.decode w (signal x t ∘ P.address i)

def tape (t : Trace j) : (Tape j w).obj := fun i => (P.addr x t i, t i 0, t i 1)

def obeys (t : Trace j) : Prop :=
  Valid (P.tape x t) ∧
    ∀ i, (t i 1, t i 2) = P.instruction i (signal x t ∘ P.args i) (t i 0)

private def row (i : B j) (t : Trace j) : Fin 3 → Bool :=
  let a := cells (P.tape x t) i.val (P.addr x t i)
  let b := P.instruction i (signal x t ∘ P.args i) a
  ![a, b.1, b.2]

private theorem obeys_iff (t : Trace j) : P.obeys x t ↔ ∀ i, t i = P.row x i t := by
  constructor
  · rintro ⟨ht, he⟩ i
    have h := ht i
    change t i 0 = cells (P.tape x t) i.val (P.addr x t i) at h
    dsimp only [row]
    rw [← h, ← he i]
    funext k
    fin_cases k <;> rfl
  · intro h
    constructor
    · intro i
      exact congrFun (h i) 0
    · intro i
      rw [h i]
      rfl

private theorem cells_congr {u v : (Tape j w).obj} (n : ℕ)
    (h : ∀ i : B j, i.val < n → u i = v i) : cells u n = cells v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cells, cells, ih (fun i hi => h i (by omega))]
    split <;> rename_i hn
    · rw [h ⟨n, hn⟩ (Nat.lt_succ_self _)]
    · rfl

private theorem row_congr {t u : Trace j} (i : B j)
    (h : ∀ k, k < i → t k = u k) : P.row x i t = P.row x i u := by
  have hs (k : B j) (hk : k ≤ i) (z : Source X j) (hz : Available k z) :
      signal x t z = signal x u z := by
    rcases z with z | z | z
    · rfl
    · rfl
    · exact congrFun (h _ (lt_of_lt_of_le hz hk)) _
  have ha (k : B j) (hk : k ≤ i) : P.addr x t k = P.addr x u k := by
    unfold addr
    congr 1
    exact funext (fun z => hs k hk _ (P.address_ready k z))
  have hm : cells (P.tape x t) i.val = cells (P.tape x u) i.val := by
    apply cells_congr
    intro k hk
    change k < i at hk
    simp only [tape, ha k hk.le, h k hk]
  have he : signal x t ∘ P.args i = signal x u ∘ P.args i :=
    funext fun z => hs i le_rfl _ (P.args_ready i z)
  simp only [row, hm, ha i le_rfl, he]

def run (i : B j) : Fin 3 → Bool :=
  P.row x i (fun k => if k < i then run k else fun _ => false)
termination_by i.val

theorem run_obeys : P.obeys x (P.run x) := by
  apply (P.obeys_iff x _).mpr
  intro i
  rw [run]
  exact P.row_congr x i (fun k hk => if_pos hk)

theorem unique {t : Trace j} (h : P.obeys x t) : t = P.run x := by
  have h₁ := (P.obeys_iff x t).mp h
  have h₂ := (P.obeys_iff x _).mp (P.run_obeys x)
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [h₁, h₂, P.row_congr x i ih]

def eval : Source X j → Bool := signal x (P.run x)

end Program
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section
/-! # Adjacent accesses in stable address order -/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

variable {j w : ℕ} (x : (Tape j w).obj)

def order : Equiv.Perm (B j) := permutation (fun i => (x i).1) (fun _ => true)

def sorted : (Tape j w).obj := x ∘ order x

private theorem earlier (i k : B j) :
    i < k ↔ (sorted x i).1 < (sorted x k).1 ∨
      (sorted x i).1 = (sorted x k).1 ∧ order x i < order x k := by
  let f := fun i : B j => toLex (false, toLex ((x i).1, i))
  have hi : Function.Injective f := fun _ _ h => congrArg (fun t => t.2.2) h
  have hm : StrictMono (f ∘ order x) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hi.comp (order x).injective)
  rw [← hm.lt_iff_lt]
  simp [f, sorted, Prod.Lex.toLex_lt_toLex]

def prev (i : B j) : B j := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- Any earlier access to this address lies no later than the previous
row in sorted order, which then has the same address. -/
private theorem previous (i k : B j) (hk : k < order x i) (he : (x k).1 = (sorted x i).1) :
    0 < i.val ∧ (sorted x (prev i)).1 = (sorted x i).1 ∧ k ≤ order x (prev i) := by
  let t := (order x).symm k
  have ht : order x t = k := (order x).apply_symm_apply k
  have he' : (sorted x t).1 = (sorted x i).1 := by rw [sorted, Function.comp_apply, ht]; exact he
  have hi : t < i := (earlier x t i).mpr (.inr ⟨he', ht.trans_lt hk⟩)
  change t.val < i.val at hi
  have hpos : 0 < i.val := by omega
  have hpred : t ≤ prev i := by change t.val ≤ i.val - 1; omega
  have hpred' : prev i < i := by change i.val - 1 < i.val; omega
  have hu : (sorted x (prev i)).1 ≤ (sorted x i).1 := by
    rcases (earlier x _ _).mp hpred' with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨hpos, ?_⟩
  rcases hpred.eq_or_lt with heq | hl
  · rw [← heq, ht]; exact ⟨he', le_rfl⟩
  rcases (earlier x _ _).mp hl with h | h
  · exact (hu.not_gt (he' ▸ h)).elim
  · exact ⟨h.1.symm.trans he', ht.symm.le.trans h.2.le⟩

def expected (i : B j) : Bool :=
  if 0 < i.val ∧ (x (prev i)).1 = (x i).1 then (x (prev i)).2.2 else false

private theorem before (i : B j) :
    cells x (order x i).val (sorted x i).1 = expected (sorted x) i := by
  unfold expected
  split
  · rename_i h
    have hp : prev i < i := by change i.val - 1 < i.val; omega
    have htime := ((earlier x _ _).mp hp).resolve_left (not_lt_of_ge h.2.ge)
    rw [unchanged x _ (Nat.succ_le_of_lt htime.2) (by
      intro k hk hk' he
      have ht : k.val ≤ (order x (prev i)).val := (previous x i k hk' he).2.2
      omega), ← h.2]
    exact written x _
  · rename_i h
    rw [unchanged x _ (Nat.zero_le _) (by
      intro k _ hk he
      obtain ⟨h₁, h₂, _⟩ := previous x i k hk he
      exact h ⟨h₁, h₂⟩)]
    rfl

theorem valid_iff : Valid x ↔ ∀ i, (sorted x i).2.1 = expected (sorted x) i := by
  simp_rw [← before]
  constructor
  · exact fun h i => h (order x i)
  · intro h i
    obtain ⟨k, rfl⟩ := (order x).surjective i
    exact h k

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section
/-! # Computing all the local checks in stable address order -/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

variable (F : Type) [Field F] (j w : ℕ)

private theorem tape_width : (Tape j w).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
  simp only [Tape, Row, Format.width_vec, Format.width_pair, Format.width_addr, pow_one]
  rw [Format.width_bit]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem cheap_sorted : Cheap F j (j + w + 2) (Tape j w) (Tape j w) sorted 43 := by
  have ha : (Format.vec j (.addr w)).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb : (Format.vec j .bit).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have pick : Cheap F j (j + w + 2) (Tape j w) (.vec j (.addr w)) (fun x i => (x i).1) 2 :=
    Cheap.project F (tape_width _ _) ha (fun i => (i.1, .inl i.2)) (fun _ _ => rfl)
  have mark := Cheap.const F (tape_width j w) hb (fun _ => true)
  have perm := (pick.pair mark).comp ((cheap_permutation F j w).widen (l := j + w + 2) (by omega))
  have read := Cheap.lookup F j (j + w + 2) (Row w) (by omega) (by simp [Row])
  have H := ((Cheap.id F (tape_width j w)).pair perm).comp read
  simp only [Function.comp_def, id_eq] at H
  exact H

private abbrev Test := Format.pair (.pair (.addr w) (.addr w)) (.pair .bit .bit)

private def neighbors (x : (Tape j w).obj) (i : B j) : (Test w).obj :=
  (((x (prev i)).1, (x i).1), ((x i).2.1, (x (prev i)).2.2))

private theorem test_width : (Test w).width ≤ (100 + (j + w + 2)) ^ 2 := by
  simp only [Test, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_neighbors : Cheap F j (j + w + 2) (Tape j w) (.vec j (Test w))
    (neighbors j w) 3 := by
  have ha : (Tape j w).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 2 :=
    (tape_width _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hb : (Format.vec j (Test w)).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 2 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (test_width j w)
  let e : (Format.vec j (Test w)).pins → (Tape j w).pins
    | (i, .inl (.inl a)) => (prev i, .inl a)
    | (i, .inl (.inr a)) => (i, .inl a)
    | (i, .inr (.inl a)) => (i, .inr (.inl a))
    | (i, .inr (.inr a)) => (prev i, .inr (.inr a))
  apply Cheap.project F ha hb e
  rintro x ⟨i, (a | a) | (a | a)⟩ <;> rfl

private def test (i : B j) (x : (Test w).obj) : Bool :=
  decide (x.2.1 = if 0 < i.val ∧ x.1.1 = x.1.2 then x.2.2 else false)

private theorem cheap_test (i : B j) : Cheap F 0 (j + w + 2) (Test w) .bit (test j w i) 2 := by
  let g := fun x : Bool × Bool × Bool => decide (x.2.1 = if 0 < i.val ∧ x.1 then x.2.2 else false)
  have hc := (numeric_eq F w).par (Circuit.id F (.pair .bit .bit))
  have ho := hc.comp (small (F := F) (A := .pair .bit (.pair .bit .bit)) (by simp) g)
  have he : Circuit F (Test w) .bit (test j w i) (2 * w + 1 + 2 + 200) := by
    rw [Format.width_pair .bit .bit, Format.width_bit] at ho
    convert ho using 1
    funext x
    simp only [test, g, Function.comp_apply, Prod.map, id_eq, decide_eq_true_eq]
  refine ⟨_, he, ?_⟩
  simp only [Test, Format.width_pair, Format.width_addr, pow_zero, one_mul]
  rw [Format.width_bit]
  ring_nf
  omega

def checks (x : (Tape j w).obj) (i : B j) : Bool :=
  decide ((sorted x i).2.1 = expected (sorted x) i)

theorem cheap_checks : Cheap F j (j + w + 2) (Tape j w) (.vec j .bit) (checks j w) 45 :=
  ((cheap_sorted F j w).comp (cheap_neighbors F j w)).comp (Cheap.map _ (cheap_test F j w))

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section
/-! # Trivalent verification of a named memory tape -/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring Install

private theorem estimate (j w : ℕ) :
    2 ^ j * (100 + (j + w + 2)) ^ 45 + 2 ^ j * 16 ≤ 2 ^ j * (100 + j + w) ^ 100 := by
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  let k := 100 + j + w
  have hk : 100 ≤ k := by unfold k; omega
  have hh : 100 + (j + w + 2) ≤ k ^ 2 := by unfold k; ring_nf; omega
  calc
    _ ≤ (k ^ 2) ^ 45 + 16 := Nat.add_le_add_right (Nat.pow_le_pow_left hh _) _
    _ = k ^ 90 + 16 := by rw [← pow_mul]
    _ ≤ k ^ 90 * k := by
      have h : 0 < k ^ 90 := pow_pos (by omega) _
      generalize k ^ 90 = v at h ⊢
      nlinarith
    _ ≤ k ^ 100 := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)

/-- One zero-one weight verifies every read against the most recent
write to the same address, with no multiplicity in any characteristic. -/
theorem weight (F : Type) [Field F] (j w : ℕ) :
    Weight F (fun b => if Valid ((Tape j w).code.symm b) then 1 else 0)
      (2 ^ j * (100 + j + w) ^ 100) := by
  let pin : (Unit → Bool) → F := fun x => if x () then 1 else 0
  have hp : Weight F pin 16 := Weight.dense F Unit pin
  obtain ⟨m, hm, hb⟩ := cheap_checks F j w
  have hn : m + 2 ^ j * 16 ≤ 2 ^ j * (100 + j + w) ^ 100 :=
    (Nat.add_le_add_right ((Nat.le_add_left _ _).trans hb) _).trans (estimate j w)
  have h := (BNet.weight hm (hp.prod j)).mono hn
  convert h using 1
  funext b
  let x := (Tape j w).code.symm b
  change (if Valid x then (1 : F) else 0) = ∏ i : B j, if checks j w x i then 1 else 0
  by_cases hx : Valid x
  · have hc (i : B j) : checks j w x i = true := decide_eq_true ((valid_iff x).mp hx i)
    simp only [hx, hc, ite_true, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt (valid_iff x).mpr hx)
    rw [if_neg hx]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [checks, hi])

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

/-!
# A weighted deterministic processor

Tap the output wires to check acceptance and to supply the arguments
of the installed dictionary tables. The only internal guesses are two
constant wires and the three columns of the execution. Their consistency
checks leave exactly one assignment, in every characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring Install
open scoped Classical

variable {X F D : Type} [Field F] {Z : D → Type} {j w r : ℕ}

private abbrev Hidden (j : ℕ) := Bool ⊕ (B j × Fin 3)

private def emit (t : Trace j) : Hidden j → Bool := Sum.elim id (Function.uncurry t)
private def decode (y : Hidden j → Bool) : Trace j := fun i k => y (.inr (i, k))
private def ref : Source X j → X ⊕ Hidden j :=
  Sum.map id (Sum.map id (fun i => (i, 2)))

private theorem read_ref (x : X → Bool) (t : Trace j) (a : Source X j) :
    Sum.elim x (emit t) (ref a) = signal x t a := by rcases a with a | a | a <;> rfl

private abbrev Tasks (j : ℕ) (D : Type) := Option (Option (B j ⊕ D))

private abbrev ports (j w r : ℕ) (Z : D → Type) : Tasks j D → Type
  | none => Bool
  | some none => (Tape j w).pins
  | some (some (.inl _)) => Fin r ⊕ Fin 3
  | some (some (.inr d)) => Z d

private instance [∀ d, Fintype (Z d)] (k : Tasks j D) : Fintype (ports j w r Z k) := by
  rcases k with _ | (_ | (i | d)) <;> unfold ports <;> infer_instance

namespace Program
variable (P : Program X j w r)
    (data : (d : D) → (Z d → Bool) → F) (tap : (d : D) → Z d → Source X j)

private def wiring : (k : Tasks j D) → ports j w r Z k → X ⊕ Hidden j
  | none, b => .inr (.inl b)
  | some none, (i, .inl a) => ref (P.address i a)
  | some none, (i, .inr (.inl _)) => .inr (.inr (i, 0))
  | some none, (i, .inr (.inr _)) => .inr (.inr (i, 1))
  | some (some (.inl i)), .inl a => ref (P.args i a)
  | some (some (.inl i)), .inr k => .inr (.inr (i, k))
  | some (some (.inr d)), a => ref (tap d a)

private def factor : (k : Tasks j D) → (ports j w r Z k → Bool) → F
  | none, y => if y = id then 1 else 0
  | some none, y => if Valid ((Tape j w).code.symm y) then 1 else 0
  | some (some (.inl i)), y =>
    if (y (.inr 1), y (.inr 2)) = P.instruction i (y ∘ Sum.inl) (y (.inr 0)) then 1 else 0
  | some (some (.inr d)), y => data d y

private theorem tape_layout (x : X → Bool) (t : Trace j) :
    (Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)) = P.tape x t := by
  apply (Tape j w).code.injective
  rw [Equiv.apply_symm_apply]
  funext ⟨i, a⟩
  rcases a with a | a | a
  · change Sum.elim x (emit t) (ref (P.address i a)) =
      (Control.decode w).symm (P.addr x t i) a
    rw [read_ref, addr, Equiv.symm_apply_apply]
    rfl
  · rfl
  · rfl

private theorem gate_layout (x : X → Bool) (t : Trace j) (i : B j) :
    P.factor data (some (some (.inl i))) (Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) =
      if (t i 1, t i 2) = P.instruction i (signal x t ∘ P.args i) (t i 0) then 1 else 0 := by
  have he : (Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) ∘ Sum.inl =
      signal x t ∘ P.args i := funext fun _ => read_ref _ _ _
  change (if (t i 1, t i 2) = P.instruction i
    ((Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) ∘ Sum.inl) (t i 0)
    then (1 : F) else 0) = _
  rw [he]

variable [Fintype D]

/-- The factors only see the wires intended as their arguments. -/
def products (x : X → Bool) : F := ∏ d, data d (P.eval x ∘ tap d)

private theorem only_execution (x : X → Bool) (y : Hidden j → Bool)
    (h : ∏ i, P.factor data i (Sum.elim x y ∘ P.wiring tap i) ≠ 0) : y = emit (P.run x) := by
  have he (i) : P.factor data i (Sum.elim x y ∘ P.wiring tap i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hc : y ∘ Sum.inl = id := by
    have hh := he none
    change (if y ∘ Sum.inl = id then (1 : F) else 0) ≠ 0 at hh
    by_contra! hn
    exact hh (if_neg hn)
  let t := decode y
  have hy : y = emit t := by
    funext k
    rcases k with b | ⟨i, l⟩
    · exact congrFun hc b
    · rfl
  rw [hy] at he ⊢
  apply congrArg emit
  apply P.unique x
  constructor
  · have h' := he (some none)
    change (if Valid ((Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)))
      then (1 : F) else 0) ≠ 0 at h'
    rw [tape_layout] at h'
    by_contra! hn
    exact h' (if_neg hn)
  · intro i
    have h' := he (some (some (.inl i)))
    rw [gate_layout] at h'
    by_contra! hn
    exact h' (if_neg hn)

private theorem run_product (x : X → Bool) :
    ∏ i, P.factor data i (Sum.elim x (emit (P.run x)) ∘ P.wiring tap i) = P.products data tap x := by
  let t := P.run x
  let f := fun i => P.factor data i (Sum.elim x (emit t) ∘ P.wiring tap i)
  have hc : f none = 1 := by
    change (if (id : Bool → Bool) = id then (1 : F) else 0) = 1
    rw [if_pos rfl]
  have ht : f (some none) = 1 := by
    change (if Valid ((Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)))
      then (1 : F) else 0) = 1
    rw [tape_layout, if_pos (P.run_obeys x).1]
  have hi (i : B j) : f (some (some (.inl i))) = 1 := by
    unfold f
    rw [gate_layout, if_pos ((P.run_obeys x).2 i)]
  have hd (d : D) : f (some (some (.inr d))) = data d (P.eval x ∘ tap d) :=
    congrArg (data d) (funext fun _ => read_ref x t _)
  change ∏ i, f i = _
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_sum_type]
  simp only [hc, ht, hi, hd, Finset.prod_const_one, one_mul, products]

variable [Fintype X] [∀ d, Fintype (Z d)]

def expense (j w r : ℕ) : ℕ :=
  2 ^ j * (3 + 4 * (100 + j + w) ^ 100 + 32 * 2 ^ (r + 3)) + 130

/-- All RAM operations and bounded-arity Boolean gates are trivalent.
The table set need only contain labels already used by the output factors. -/
theorem build {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (cost : D → ℕ)
    (hc : ∀ d, WideWeight F u L (data d) (cost d)) :
    WideWeight F u L (P.products data tap) (9 * (Fintype.card X + expense j w r + ∑ d, cost d)) := by
  let m : Tasks j D → ℕ
    | none => 128
    | some none => 4 * (2 ^ j * (100 + j + w) ^ 100)
    | some (some (.inl _)) => 32 * 2 ^ (r + 3)
    | some (some (.inr d)) => cost d
  have hh (i) : WideWeight F u L (P.factor data i) (m i) := by
    rcases i with _ | (_ | (i | d))
    · exact of_weight hu (Weight.dense F Bool _)
    · exact of_weight hu (RAM.weight F j w)
    · have := of_weight (L := L) hu (Weight.dense F (Fin r ⊕ Fin 3) (P.factor data (some (some (.inl i)))))
      simpa only [m, Fintype.card_sum, Fintype.card_fin, ← mul_assoc, show 4 * 8 = 32 from rfl] using this
    · exact hc d
  have he : weightedSum (P.factor data) (P.wiring tap) = P.products data tap := by
    funext x
    unfold weightedSum
    rw [Finset.sum_eq_single (emit (P.run x))]
    · exact P.run_product data tap x
    · exact fun y _ hy => not_ne_iff.mp (mt (P.only_execution data tap x y) hy)
    · simp
  have h := wide_sum (P.factor data) (P.wiring tap) m hu hh
  rw [he] at h
  intro a i
  obtain ⟨n, hn, ht⟩ := h a i
  refine ⟨n, hn.trans ?_, ht⟩
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [Hidden, m, expense, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  generalize (100 + j + w) ^ 100 = q
  ring_nf
  omega

end Program
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

/-!
# Dyadic dictionary seats

The active bit distinguishes an empty call from an unused seat.
Lengths are explicit and each width uses one common table label.
Uniformity is in the choice of the dictionary as well as the slot.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring Install
open scoped Classical

abbrev token (b : ℕ) := Format.pair .bit (.pair (.addr (b + 1)) (.vec b .bit))

def tokenValue {F : Type} [Field F] (U : ℕ) (W : List Bool → F) (b : ℕ) :
    (token b).obj → F :=
  fun (active, n, x) => if !active then 1 else
    if n.val ≤ U ∧ n.val ≤ 2 ^ b then W ((List.ofFn x).take n.val) else 0

private theorem token_width (b : ℕ) : (token b).width ≤ 4 * 2 ^ b := by
  simp only [token, Format.width_pair, Format.width_vec]
  rw [Format.width_bit, Format.width_addr]
  have := Nat.lt_two_pow_self (n := b)
  omega

def ceiling (U : ℕ) := Nat.clog 2 (U + 1)
abbrev Calls (t U : ℕ) := Slot t t (ceiling U)

variable {F : Type} [Field F] (U : ℕ) (W : List Bool → F)

private def sites (b : ℕ) : (token b).pins ≃ slots (word (token b).width) :=
  Fintype.equivOfCardEq (by simp [Format.width])

def label (b : ℕ) : Table F :=
  ⟨word (token b).width, .unit,
    fun x _ => tokenValue U W b ((token b).code.symm (bits (word (token b).width) x ∘ sites b))⟩

def labels : Set (Table F) := label U W '' Set.Iic (ceiling U)

theorem label_cost {b : ℕ} (hb : b ≤ ceiling U) :
    WideWeight F (8 * (U + 1)) (labels U W) (tokenValue U W b ∘ (token b).code.symm) (5 * 2 ^ b) := by
  have h₁ : 2 ^ b ≤ 2 * (U + 1) :=
    (Nat.pow_le_pow_right (by decide) hb).trans (pow_clog_le_twice (by omega))
  have hw := token_width b
  let a := word (token b).width
  let f := fun (x : Val a) (_ : Val .unit) =>
    tokenValue U W b ((token b).code.symm (bits a x ∘ sites b))
  have hn : Wide F (8 * (U + 1)) (labels U W) a .unit f (1 + wd a) := by
    apply Wide.table
    · simp only [a, wd_word, wd, add_zero]
      omega
    · exact .inr ⟨b, hb, rfl⟩
  intro c e
  refine ⟨1 + wd a, ?_, ?_⟩
  · show 1 + wd a ≤ 5 * 2 ^ b
    rw [show wd a = (token b).width from wd_word _]
    have := Nat.two_pow_pos b
    omega
  · simpa [f, Function.comp_def] using hn.pre (rewire_reindex ((sites b).symm.trans e))

/-- A processor with bounded total charge reserves the indicated
number of seats at each length. Taps can include final memory reads. -/
structure Processor (a : Wire) (t U : ℕ) where
  clock : ℕ
  addressBits : ℕ
  fanIn : ℕ
  program : Program (slots a) clock addressBits fanIn
  accept : Source (slots a) clock
  call : ∀ s : Calls t U, (token s.1.val).pins → Source (slots a) clock

variable {a : Wire} {t U : ℕ}
namespace Processor
variable (p : Processor a t U)

def cost := 9 * (wd a + Program.expense p.clock p.addressBits p.fanIn + 64 +
  10 * (ceiling U + 1) * t)

def value (x : slots a → Bool) : F :=
  let y := p.program.eval x
  if y p.accept then ∏ s : Calls t U, tokenValue U W s.1.val
    ((token s.1.val).code.symm (y ∘ p.call s)) else 0

private abbrev pins (k : Option (Calls t U)) : Type :=
  match k with
  | none => Unit
  | some s => (token s.1.val).pins

private instance (k : Option (Calls t U)) : Fintype (pins k) := by
  cases k <;> unfold pins <;> infer_instance

theorem build : WideWeight F (8 * (U + 1)) (labels U W) (p.value W) p.cost := by
  let data : (i : Option (Calls t U)) → (pins i → Bool) → F
    | none, x => if x () then 1 else 0
    | some s, x => tokenValue U W s.1.val ((token s.1.val).code.symm x)
  let tap : (i : Option (Calls t U)) → pins i → Source (slots a) p.clock
    | none, _ => p.accept
    | some s, i => p.call s i
  let c : Option (Calls t U) → ℕ
    | none => 64
    | some s => 5 * capacity s
  have hu : 3 ≤ 8 * (U + 1) := by omega
  have hc (k) : WideWeight F (8 * (U + 1)) (labels U W) (data k) (c k) := by
    cases k with
    | none => exact of_weight hu (Weight.dense F Unit _)
    | some s => exact label_cost U W (Nat.lt_succ_iff.mp s.1.isLt)
  have hv : p.program.products data tap = p.value W := by
    funext x
    unfold Program.products value
    rw [Fintype.prod_option]
    simp only [data, tap, Function.comp_apply, ite_mul, one_mul, zero_mul]
  have hn := p.program.build data tap hu c hc
  rw [hv, MatrixExponent.card_slots, Fintype.sum_option] at hn
  intro b e
  obtain ⟨n, h, he⟩ := hn b e
  refine ⟨n, h.trans ?_, he⟩
  simp only [c, cost, ← Finset.mul_sum]
  have hb := sum_capacity t t (ceiling U)
  linarith only [hb]

end Processor
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

/-!
# Packing variable-length calls

Every call costs at least one bit of charge. Within each dyadic bucket
we use an initial segment of the installed seats, in issuance order.
Unused seats contribute one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open scoped Classical
variable {F : Type} [Field F] {n t U : ℕ}

def callCharge (x : List Bool) := max 1 x.length

def emptyToken (b : ℕ) : (token b).obj := (false, 0, fun _ => false)

def encodeToken (b : ℕ) (x : List Bool) : (token b).obj :=
  if h : x.length < 2 ^ (b + 1) then
    (true, ⟨x.length, h⟩, fun i => x[i.val]?.getD false)
  else emptyToken b

theorem tokenValue_encode (W : List Bool → F) (b : ℕ) (x : List Bool)
    (hx : x.length ≤ U) (hb : x.length ≤ 2 ^ b) :
    tokenValue U W b (encodeToken b x) = W x := by
  have hn : x.length < 2 ^ (b + 1) := lt_of_le_of_lt hb (by rw [pow_succ]; have := Nat.two_pow_pos b; omega)
  simp only [encodeToken, dif_pos hn, tokenValue, Bool.not_true, Bool.false_eq_true, ite_false,
    hx, hb, and_self, ite_true]
  congr 1
  apply List.ext_getElem
  · simp [hb]
  · intro i h₁ h₂
    simp [h₂]

/-- A slot stores the ordinal of its call, or a sentinel for an unused seat. -/
def Issuance (x : Fin n → List Bool) (p : Calls t U → Fin (n + 1)) : Prop :=
  ∀ b : Fin (ceiling U + 1), OrderedSeats (bucket (fun i => callCharge (x i)) b)
    (fun s => p ⟨b, s⟩)

theorem unique_issuance (x : Fin n → List Bool) (h : ∑ i, callCharge (x i) ≤ t) :
    ∃! p : Calls t U → Fin (n + 1), Issuance x p := by
  have hp (i : Fin n) : 1 ≤ callCharge (x i) := le_max_left _ _
  have hn : n ≤ t := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans h
  have hh (b : Fin (ceiling U + 1)) := unique_seats (n := seats t t b)
    (bucket (fun i => callCharge (x i)) b.val)
    ((bucket_capacity hp h b.val).trans (min_le_min_right _ hn))
  let p := fun s : Calls t U => (hh s.1).choose s.2
  refine ⟨p, fun b => (hh b).choose_spec.1, ?_⟩
  intro q hq
  funext ⟨b, i⟩
  exact congrFun ((hh b).choose_spec.2 _ (hq b)) i

variable {x : Fin n → List Bool} {p : Calls t U → Fin (n + 1)}

private theorem Issuance.index (h : Issuance x p) {i s} (he : p s = i.castSucc) :
    Nat.clog 2 (callCharge (x i)) = s.1.val := by
  have hh := ((h s.1).2.1 i).mp ⟨s.2, he⟩
  simpa [bucket] using hh

theorem Issuance.covers (h : Issuance x p) (hu : ∀ i, (x i).length ≤ U) (i : Fin n) :
    ∃! s, p s = i.castSucc := by
  have hb : Nat.clog 2 (callCharge (x i)) ≤ ceiling U := by
    apply Nat.clog_mono_right
    exact max_le (by omega) ((hu i).trans (Nat.le_succ _))
  let b : Fin (ceiling U + 1) := ⟨_, Nat.lt_succ_of_le hb⟩
  obtain ⟨s, hs⟩ := ((h b).2.1 i).mpr (by simp [bucket, b])
  refine ⟨⟨b, s⟩, hs, ?_⟩
  rintro ⟨d, z⟩ hz
  have hd : d = b := Fin.ext (h.index hz).symm
  subst d
  have he : z = s := (h b).2.2 _ _ (hz.trans hs.symm) (hz.trans_ne (Fin.castSucc_ne_last i))
  rw [he]

def tokens (x : Fin n → List Bool) (p : Calls t U → Fin (n + 1)) (s : Calls t U) :
    (token s.1.val).obj :=
  Fin.lastCases (emptyToken _) (fun i => encodeToken _ (x i)) (p s)

theorem Issuance.product (h : Issuance x p) (hu : ∀ i, (x i).length ≤ U) (W : List Bool → F) :
    (∏ s, tokenValue U W s.1.val (tokens x p s)) = ∏ i, W (x i) := by
  have he (s : Calls t U) : tokenValue U W s.1.val (tokens x p s) =
      ∏ i : Fin n, if p s = i.castSucc then W (x i) else 1 := by
    by_cases hn : p s = Fin.last n
    · simp [tokens, hn, emptyToken, tokenValue, Ne.symm (Fin.castSucc_ne_last _)]
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hn
    have hb : (x i).length ≤ 2 ^ s.1.val := by
      rw [← h.index hi.symm]
      exact (le_max_right _ _).trans (Nat.le_pow_clog (by decide) _)
    simp [tokens, ← hi, tokenValue_encode W _ _ (hu i) hb]
  simp_rw [he]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨s, hs, hu⟩ := h.covers hu i
  rw [Finset.prod_eq_single s]
  · exact if_pos hs
  · intro z _ hz
    exact if_neg (mt (hu z) hz)
  · simp

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Transcript.Route.Restore -/
section
/-!
# Numbering within capacity buckets

The decoder at a bucket first range-checks the index, then reads
the entry at that rank in the ordered list for the bucket.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Selector

variable {I A C : Type}

def domain (S : Selector I C) (e : A ≃ I) : Selector A C where
  write a := S.write (e a)
  read c := (S.read c).map e.symm
  valid c a := by
    rw [Option.map_eq_some_iff]
    simp only [e.symm_apply_eq, exists_eq_right, S.valid]

def fiber {C : A → Type} (k : I → A) (S : ∀ a, Selector {i // k i = a} (C a)) :
    Selector I (Σ a, C a) where
  write i := ⟨k i, (S (k i)).write ⟨i, rfl⟩⟩
  read a := ((S a.1).read a.2).map Subtype.val
  valid a i := by
    rcases a with ⟨a, c⟩
    constructor
    · intro he
      obtain ⟨⟨j, hj⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp he
      change k j = a at hj
      subst a
      exact congrArg (Sigma.mk (k j)) (((S _).valid _ _).mp hc)
    · intro he
      cases he
      rw [((S _).valid _ _).mpr rfl]
      rfl

noncomputable section
open scoped Classical
variable {P V k : ℕ} [Fintype I] [LinearOrder I]

/-- A deterministic ordinal per bucket. -/
def ranked {n : ℕ} (h : Fintype.card I ≤ n) : Selector I (Fin n) :=
  (ordinal _ _ h).domain (Fintype.orderIsoFinOfCardEq I rfl).symm.toEquiv

private def level (f : I → ℕ) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) : Fin (k + 1) :=
  ⟨Nat.clog 2 (f i), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (hk i))⟩

omit [LinearOrder I] in
private theorem fits (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (b : Fin (k + 1)) :
    Fintype.card {i // level f hk i = b} ≤ seats P V b.val := by
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter (fun i => level f hk i = b)
  have hb (i : I) (hi : i ∈ S) : 2 ^ b.val ≤ 2 * f i := by
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    rw [← he]
    exact pow_clog_le_twice (hp i)
  refine le_min ((Finset.card_le_univ _).trans hn) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
  calc
    S.card * 2 ^ b.val = ∑ _ ∈ S, 2 ^ b.val := by simp
    _ ≤ ∑ i ∈ S, 2 * f i := Finset.sum_le_sum hb
    _ ≤ ∑ i, 2 * f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * V := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hs

def packed (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) : Selector I (Slot P V k) :=
  fiber (level f hk) (fun b => ranked (fits f hp hn hs hk b))

theorem packed_size (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) :
    f i ≤ capacity ((packed f hp hn hs hk).write i) :=
  Nat.le_pow_clog (by decide) _

end
end OAI.LinearAlgebra.MatrixExponent.Transcript.Selector
end

section
/-!
# Named chains of equalities

Each free bit has a distinguished root. All positions must be connected
to their named source and no equality may connect different names.
Redundant checks and changes of edge orientation are harmless.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

variable {X E T : Type}

structure Copies (X E T : Type) where
  link : X ⊕ T → X ⊕ T → Prop
  root : E → T
  origin : T → X ⊕ E
  root_name : ∀ i, origin (root i) = .inr i
  compatible : ∀ a b, link a b → Sum.elim Sum.inl origin a = Sum.elim Sum.inl origin b
  reaches : ∀ i, Relation.EqvGen link (.inr i) (Sum.map id root (origin i))

namespace Copies
variable (C : Copies X E T) (x : X → Bool)

def source := Sum.elim Sum.inl C.origin

def assign (b : E → Bool) : T → Bool := Sum.elim x b ∘ C.origin

def Agrees (t : T → Bool) : Prop := ∀ a b, C.link a b → Sum.elim x t a = Sum.elim x t b

theorem assign_root (b : E → Bool) : C.assign x b ∘ C.root = b := by
  funext i
  simp [assign, C.root_name]

theorem read (b : E → Bool) (a : X ⊕ T) :
    Sum.elim x (C.assign x b) a = Sum.elim x b (C.source a) := by
  cases a <;> rfl

theorem agrees_assign (b : E → Bool) : C.Agrees x (C.assign x b) := by
  intro i j he
  rw [C.read, C.read, show C.source i = C.source j from C.compatible _ _ he]

theorem determines {t : T → Bool} (h : C.Agrees x t) : t = C.assign x (t ∘ C.root) := by
  have he (i j : X ⊕ T) (hij : Relation.EqvGen C.link i j) : Sum.elim x t i = Sum.elim x t j := by
    induction hij with
    | refl => rfl
    | rel a b hab => exact h a b hab
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  funext i
  have hi := he _ _ (C.reaches i)
  unfold assign Function.comp
  cases ha : C.origin i <;> simpa only [ha, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq] using hi

def assignments : (E → Bool) ≃ {t // C.Agrees x t} where
  toFun b := ⟨C.assign x b, C.agrees_assign x b⟩
  invFun t := t.val ∘ C.root
  left_inv b := C.assign_root x b
  right_inv t := Subtype.ext (C.determines x t.2).symm

noncomputable section
open scoped Classical

/-- Internal summation over physical tape bits is exactly summation
over the independent roots. -/
theorem contract [Fintype E] [Fintype T] {F : Type} [AddCommMonoid F] (f : (T → Bool) → F) :
    (∑ t, if C.Agrees x t then f t else 0) = ∑ b, f (C.assign x b) := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := C.Agrees x) _ Finset.mem_filter_univ f]
  exact (Fintype.sum_equiv (C.assignments x) _ _ (fun _ => rfl)).symm

end
end Copies
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

/-! # Transporting diagram ports on a fixed private tape -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open scoped Classical

variable {F : Type} {x y : Wire}

abbrev Boundary (x y : Wire) := Bool ⊕ (slots x ⊕ slots y)

def exterior (a : Val x) (b : Val y) : Boundary x y → Bool :=
  Sum.elim id (Sum.elim (bits x a) (bits y b))

abbrev Ports (T : Table F) := slots T.1 ⊕ slots T.2.1

def sample (T : Table F) (z : Ports T → Bool) :=
  T.2.2 ((bits T.1).symm (z ∘ Sum.inl)) ((bits T.2.1).symm (z ∘ Sum.inr))

def wires (G : Diagram F x y) (v : G.V) : Ports (G.table v) → Boundary x y ⊕ G.E
  | .inl i => Sum.map (fun p => .inr (.inl p)) id (G.src ⟨v, i⟩)
  | .inr i => Sum.map (fun p => .inr (.inr p)) id (G.dst ⟨v, i⟩)

theorem sample_wires (G : Diagram F x y) (v : G.V) (a : Val x) (b : Val y) (z : G.E → Bool) :
    sample (G.table v) (Sum.elim (exterior a b) z ∘ wires G v) = G.vertex a b z v := by
  unfold sample Diagram.vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · simp only [Function.comp_apply, wires]
    cases G.src ⟨v, i⟩ <;> rfl
  · simp only [Function.comp_apply, wires]
    cases G.dst ⟨v, i⟩ <;> rfl

/-- Taps name physical bit positions. The origin of each must be the
specified exterior bit or internal edge of the diagram. -/
structure Route (G : Diagram F x y) (T : Type) where
  copies : Copies (Boundary x y) G.E T
  tap : ∀ v, Ports (G.table v) → Boundary x y ⊕ T
  source : ∀ v i, copies.source (tap v i) = wires G v i

namespace Route
variable {G : Diagram F x y} {T : Type} (r : Route G T)

def vertex (a : Val x) (b : Val y) (t : T → Bool) (v : G.V) :=
  sample (G.table v) (Sum.elim (exterior a b) t ∘ r.tap v)

theorem vertex_assign (a : Val x) (b : Val y) (z : G.E → Bool) (v : G.V) :
    r.vertex a b (r.copies.assign (exterior a b) z) v = G.vertex a b z v := by
  rw [← sample_wires]
  unfold vertex
  congr 1
  funext i
  simp only [Function.comp_apply, Copies.read, r.source]

variable [Field F]

def value (a : Val x) (b : Val y) (t : T → Bool) : F :=
  if r.copies.Agrees (exterior a b) t then ∏ v, r.vertex a b t v else 0

theorem contract [Fintype T] (a : Val x) (b : Val y) :
    ∑ t, r.value a b t = G.eval a b := by
  unfold value
  rw [Copies.contract]
  simp only [vertex_assign, Diagram.eval]

end Route
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section
/-!
# A single dictionary for a whole family of station tables

Use the left-to-right order of the named bit positions. The
argument length is exactly the label length plus the station arity.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

def positions : (a : Wire) → slots a ≃ Fin (wd a)
  | .unit => Equiv.equivOfIsEmpty Empty (Fin 0)
  | .bit => (Equiv.equivPUnit.{1, 1} Unit).trans (Equiv.equivPUnit (Fin 1)).symm
  | .pair a b => ((positions a).sumCongr (positions b)).trans finSumFinEquiv

variable {F : Type} {d : ℕ}

def query (name : Fin d → Bool) (T : Table F) (u : Ports T → Bool) : List Bool :=
  List.ofFn name ++ List.ofFn (u ∘ (positions (.pair T.1 T.2.1)).symm)

theorem query_length (name : Fin d → Bool) (T : Table F) (u : Ports T → Bool) :
    (query name T u).length = d + (wd T.1 + wd T.2.1) := by simp [query, wd]

noncomputable section
open scoped Classical

/-- Valid labels need only distinguish different station tables. -/
structure Dictionary (F : Type) (d : ℕ) where
  table : (Fin d → Bool) → Table F

namespace Dictionary
variable (D : Dictionary F d)

private abbrev Request := Σ c, Ports (D.table c) → Bool

private def encode (u : D.Request) := query u.1 (D.table u.1) u.2

private theorem injected : Function.Injective D.encode := by
  rintro ⟨a, x⟩ ⟨b, y⟩ he
  unfold encode query at he
  have h : a = b := by
    apply List.ofFn_injective
    simpa using congrArg (List.take d) he
  subst b
  have hy := List.ofFn_injective (List.append_cancel_left he)
  have hxy : x = y := by
    funext i
    simpa using congrFun hy (positions (.pair (D.table a).1 (D.table a).2.1) i)
  subst y
  rfl

def eval [Zero F] : List Bool → F :=
  Function.extend D.encode (fun u => sample (D.table u.1) u.2) (fun _ => 0)

theorem eval_query [Zero F] (name : Fin d → Bool) (T : Table F)
    (h : D.table name = T) (u : Ports T → Bool) : D.eval (query name T u) = sample T u := by
  subst T
  exact D.injected.extend_apply _ _ ⟨name, u⟩

theorem of_card [Zero F] (s : Finset (Table F)) (h : s.card ≤ 2 ^ d) :
    ∃ (D : Dictionary F d) (name : s → Fin d → Bool), ∀ a, D.table (name a) = a.val := by
  obtain ⟨f⟩ : Nonempty (s ↪ (Fin d → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using h
  let z : Table F := ⟨.unit, .unit, fun _ _ => 0⟩
  refine ⟨⟨Function.extend f Subtype.val (fun _ => z)⟩, f, ?_⟩
  exact fun a => f.injective.extend_apply Subtype.val (fun _ => z) a

end Dictionary
end
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section
/-!
# Ordered bundles at a station

Positions use the left-to-right order of the incoming and then
outgoing ports. An internal bundle occupies a contiguous interval
at each end. Exterior positions may have arbitrary global names.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

/-- Side of the local port and, for an internal edge, the remote
station and the offset on the opposite side of that station. -/
def portPeer (v : G.V) : Ports (G.table v) → Bool × Option (G.V × ℕ)
  | .inl i => (false, (G.src ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.dst.symm (.inr e)
      some (p.1, (positions (G.table p.1).2.1 p.2).val))
  | .inr i => (true, (G.dst ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.src.symm (.inr e)
      some (p.1, (positions (G.table p.1).1 p.2).val))

def peer (v : G.V) (i : Fin (G.arity v)) :=
  G.portPeer v ((positions (.pair (G.table v).1 (G.table v).2.1)).symm i)

def advance {V : Type} (p : Bool × Option (V × ℕ)) : Bool × Option (V × ℕ) :=
  (p.1, p.2.map (fun t => (t.1, t.2 + 1)))

def PortOrder (R : ℕ) : Prop :=
  ∀ v, ∃ block : Fin (G.arity v) → Fin R, Monotone block ∧
    ∀ i j, i.val + 1 = j.val → block i = block j → G.peer v j = advance (G.peer v i)

theorem portOrder_of_arity {R : ℕ} (h : ∀ v, G.arity v ≤ R) : G.PortOrder R := by
  intro v
  refine ⟨Fin.castLE (h v), fun _ _ he => he, fun i j he hh => ?_⟩
  have := congrArg Fin.val hh
  change i.val = j.val at this
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section
/-! # Source offsets in ordered runs of parallel wires -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def srcOffset (e : G.E) : ℕ :=
  let p := G.src.symm (.inr e)
  (positions (G.table p.1).1 p.2).val

theorem srcOffset_inj {e f : G.E} (hs : G.source e = G.source f)
    (ho : G.srcOffset e = G.srcOffset f) : e = f := by
  apply Sum.inr.inj
  apply G.src.symm.injective
  unfold source at hs
  unfold srcOffset at ho
  generalize G.src.symm (.inr e) = p, G.src.symm (.inr f) = q at hs ho ⊢
  rcases p with ⟨v, i⟩
  rcases q with ⟨w, j⟩
  change v = w at hs
  subst w
  have he : i = j := (positions (G.table v).1).injective (Fin.ext ho)
  rw [he]

private abbrev indexAt (v : G.V) : Ports (G.table v) ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

def wireAt (v : G.V) (i : Fin (G.arity v)) : Boundary a b ⊕ G.E :=
  wires G v ((G.indexAt v).symm i)

private theorem port_next (v : G.V) (i j : Ports (G.table v))
    (hs : (positions (.pair (G.table v).1 (G.table v).2.1) i).val + 1 =
      (positions (.pair (G.table v).1 (G.table v).2.1) j).val)
    (hn : G.portPeer v j = advance (G.portPeer v i)) :
    (∃ x y, wires G v i = .inl x ∧ wires G v j = .inl y) ∨
    (∃ e f, wires G v i = .inr e ∧ wires G v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  rcases i with i | i <;> rcases j with j | j
  · cases hi : G.src ⟨v, i⟩ <;> cases hj : G.src ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, ?_, hn.1.symm, ?_⟩
      · simp only [source, ←hi, ←hj, Equiv.symm_apply_apply]
      · unfold srcOffset
        rw [←hi, ←hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hs
  · cases congrArg Prod.fst hn
  · cases congrArg Prod.fst hn
  · cases hi : G.dst ⟨v, i⟩ <;> cases hj : G.dst ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, hn.1.symm, ?_, hn.2.symm⟩
      simp only [target, ←hi, ←hj, Equiv.symm_apply_apply]

/-- On adjacent ports within an ordered block, the side stays fixed
and the source offset of an internal wire advances by one. -/
theorem wireAt_next (v : G.V) {i j : Fin (G.arity v)}
    (hs : i.val + 1 = j.val) (hn : G.peer v j = advance (G.peer v i)) :
    (∃ x y, G.wireAt v i = .inl x ∧ G.wireAt v j = .inl y) ∨
    (∃ e f, G.wireAt v i = .inr e ∧ G.wireAt v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  apply G.port_next _ _ _ _ hn
  change (G.indexAt v ((G.indexAt v).symm i)).val + 1 = (G.indexAt v ((G.indexAt v).symm j)).val
  simpa only [Equiv.apply_symm_apply] using hs

/-- All indexed positions, including both ends of a loop, are distinct. -/
def endAt : (Σ v, Fin (G.arity v)) ≃ G.End :=
  (Equiv.sigmaCongrRight (fun v => (G.indexAt v).symm)).trans G.portEquiv

theorem station_endAt (p : Σ v, Fin (G.arity v)) : G.station (G.endAt p) = p.1 :=
  G.station_port _

def endWire : G.End → Boundary a b ⊕ G.E
  | .inl i => Sum.map (fun t => .inr (.inl t)) id i
  | .inr j => Sum.map (fun t => .inr (.inr t)) id j

theorem wireAt_eq (v : G.V) (i : Fin (G.arity v)) :
    G.wireAt v i = G.endWire (G.endAt ⟨v, i⟩) := by
  change wires G v _ = G.endWire (G.portEquiv ⟨v, (G.indexAt v).symm i⟩)
  cases (G.indexAt v).symm i <;> rfl

theorem peer_side (v : G.V) (i : Fin (G.arity v)) :
    (G.peer v i).1 = (G.endAt ⟨v, i⟩).isRight := by
  change (G.portPeer v ((G.indexAt v).symm i)).1 = (G.portEquiv ⟨v, (G.indexAt v).symm i⟩).isRight
  cases (G.indexAt v).symm i <;> rfl

theorem wireAt_incident (v : G.V) (i : Fin (G.arity v)) {e : G.E} (h : G.wireAt v i = .inr e) :
    G.source e = v ∨ G.target e = v := by
  have hv := G.station_endAt ⟨v, i⟩
  rw [wireAt_eq] at h
  generalize G.endAt ⟨v, i⟩ = z at hv h
  rcases z with (x|e') | (y|e') <;> cases h
  · exact .inl hv
  · exact .inr hv

theorem wireAt_inj (loopless : ∀ e, G.source e ≠ G.target e) (v : G.V) :
    Function.Injective (G.wireAt v) := by
  intro i j h
  have hi := G.station_endAt ⟨v, i⟩
  have hj := G.station_endAt ⟨v, j⟩
  rw [wireAt_eq, wireAt_eq] at h
  have eq : G.endAt ⟨v, i⟩ = G.endAt ⟨v, j⟩ := by
    generalize G.endAt ⟨v, i⟩ = z at hi h ⊢
    generalize G.endAt ⟨v, j⟩ = w at hj h ⊢
    rcases z with (x|e) | (y|e) <;> rcases w with (x'|e') | (y'|e') <;> cases h <;> try rfl
    · exact (loopless _ (hi.trans hj.symm)).elim
    · exact (loopless _ (hj.trans hi.symm)).elim
  exact eq_of_heq (Sigma.mk.inj (G.endAt.injective eq)).2

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section
/-! # Exterior names in station port order -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Transcript

variable {F E : Type} {a b : Wire}

def pickLeft : Boundary a b ⊕ E → Option (slots a)
  | .inl (.inr (.inl i)) => some i
  | _ => none

def pickRight : Boundary a b ⊕ E → Option (slots b)
  | .inl (.inr (.inr j)) => some j
  | _ => none

variable (G : Diagram F a b) (v : G.V)

def extLeft := (List.ofFn (G.wireAt v)).filterMap pickLeft
def extRight := (List.ofFn (G.wireAt v)).filterMap pickRight

private theorem exterior_spec {X : Type} (pick : Boundary a b ⊕ G.E → Option X)
    (side : X → G.End) (hs : ∀ e t, pick (G.endWire e) = some t ↔ e = side t) :
    ((List.ofFn (G.wireAt v)).filterMap pick).Nodup ∧
      ∀ t, t ∈ (List.ofFn (G.wireAt v)).filterMap pick ↔ G.station (side t) = v := by
  have he i t : pick (G.wireAt v i) = some t ↔ G.endAt ⟨v, i⟩ = side t := by
    rw [wireAt_eq, hs]
  constructor
  · rw [List.ofFn_eq_map, List.filterMap_map]
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j t hi hj
    have h := G.endAt.injective (((he i t).mp hi).trans ((he j t).mp hj).symm)
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro t
    constructor
    · rintro ht
      obtain ⟨w, hw, heq⟩ := List.mem_filterMap.mp ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      rw [← (he i t).mp heq, station_endAt]
    · intro ht
      obtain ⟨⟨w, i⟩, hi⟩ := G.endAt.surjective (side t)
      have hw : w = v := (G.station_endAt ⟨w, i⟩).symm.trans (hi ▸ ht)
      subst w
      exact List.mem_filterMap.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (he i t).mpr hi⟩

private theorem left_spec : (G.extLeft v).Nodup ∧
    ∀ i, i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v := by
  apply G.exterior_spec v pickLeft (fun i => .inl (.inl i))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickLeft]

private theorem right_spec : (G.extRight v).Nodup ∧
    ∀ j, j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v := by
  apply G.exterior_spec v pickRight (fun j => .inr (.inl j))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickRight]

theorem extLeft_nodup : (G.extLeft v).Nodup := (G.left_spec v).1

theorem extRight_nodup : (G.extRight v).Nodup := (G.right_spec v).1

@[simp] theorem mem_extLeft (i : slots a) : i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v :=
  (G.left_spec v).2 i

@[simp] theorem mem_extRight (j : slots b) : j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v :=
  (G.right_spec v).2 j

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section
/-! # Reading a table from local labels and its two exterior strings -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Transcript

variable {F α : Type} {a b : Wire}

/-- A tagged position reads an internal bit. An untagged position
consumes the next exterior bit on its side. -/
def restore (x : α → Bool) : List (Bool × Option α) → List Bool → List Bool → List Bool
  | [], _, _ => []
  | (_, some i) :: ps, l, r => x i :: restore x ps l r
  | (false, none) :: ps, l, r => l.headD false :: restore x ps l.tail r
  | (true, none) :: ps, l, r => r.headD false :: restore x ps l r.tail

def fromList (T : Table F) (l : List Bool) :=
  sample T (fun i => (l[(positions (.pair T.1 T.2.1) i).val]?).getD false)

variable (G : Diagram F a b) (v : G.V)

theorem exterior_side (i : Fin (G.arity v)) {k : slots a ⊕ slots b}
    (he : G.wireAt v i = .inl (.inr k)) : (G.peer v i).1 = k.isRight := by
  rw [peer_side]
  rw [wireAt_eq] at he
  generalize G.endAt ⟨v, i⟩ = j at he ⊢
  rcases j with (u|e)|(t|e) <;> cases he <;> rfl

theorem vertex_restore (p : Fin (G.arity v) → Bool × Option α) (x : α → Bool)
    (s : Val a) (t : Val b) (z : G.E → Bool)
    (hp : ∀ i e, G.wireAt v i = .inr e → ∃ j, (p i).2 = some j ∧ z e = x j)
    (hl : ∀ i k, G.wireAt v i = .inl (.inr k) → p i = (k.isRight, none)) :
    G.vertex s t z v = fromList (G.table v) (restore x (List.ofFn p)
      ((G.extLeft v).map (bits a s)) ((G.extRight v).map (bits b t))) := by
  let read i := Sum.elim (exterior s t) z (G.wireAt v i)
  have go (l : List (Fin (G.arity v))) :
      restore x (l.map p) (((l.map (G.wireAt v)).filterMap pickLeft).map (bits a s))
        (((l.map (G.wireAt v)).filterMap pickRight).map (bits b t)) = l.map read := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases he : G.wireAt v i with
      | inl k =>
        rcases k with c | (u | w)
        · rw [wireAt_eq] at he
          generalize G.endAt ⟨v, i⟩ = j at he
          rcases j with (u|e)|(t|e) <;> cases he
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
      | inr e =>
        obtain ⟨j, hj, hz⟩ := hp i e he
        obtain ⟨d, hd⟩ : ∃ d, p i = (d, some j) := ⟨_, Prod.ext rfl hj⟩
        simp [he, hd, restore, read, hz, pickLeft, pickRight, -List.filterMap_map]
        exact ih
  have hr : restore x (List.ofFn p) ((G.extLeft v).map (bits a s))
      ((G.extRight v).map (bits b t)) = List.ofFn read := by
    simpa only [extLeft, extRight, List.ofFn_eq_map] using go (List.finRange _)
  rw [hr, ← sample_wires, fromList]
  apply congrArg
  funext i
  let ord : Ports (G.table v) ≃ Fin (G.arity v) := positions (.pair (G.table v).1 (G.table v).2.1)
  change _ = ((List.ofFn read)[(ord i).val]?).getD false
  simp only [List.getElem?_ofFn, dif_pos (ord i).isLt, Option.getD_some]
  change _ = Sum.elim (exterior s t) z (wires G v (ord.symm (ord i)))
  rw [Equiv.symm_apply_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Transcript.Route.Graph -/
/-! # Verifying a deterministic controller on two named tapes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open Install
open scoped Classical
variable {F : Type} [Field F] {A D : Format} {f : A.obj → D.obj} {j k c : ℕ}

def graph (F : Type) [Field F] (A D : Format) (f : A.obj → D.obj)
    (z : A.pins ⊕ D.pins → Bool) : F :=
  if f (A.code.symm (z ∘ Sum.inl)) = D.code.symm (z ∘ Sum.inr) then 1 else 0

theorem Cheap.weight (h : Cheap F j k A D f c) :
    Weight F (graph F A D f) (2 ^ j * (100 + k) ^ c) := by
  obtain ⟨m, hf, hm⟩ := h
  let a := word A.width
  let b := word D.width
  let i : A.pins ≃ slots a := Fintype.equivOfCardEq (by simp [a, Format.width])
  let l : D.pins ≃ slots b := Fintype.equivOfCardEq (by simp [b, Format.width])
  obtain ⟨v, hv, hf⟩ := hf a b i l
  have hb : wd b = D.width := wd_word _
  apply Weight.of_layout (a := .pair a b) (i.sumCongr l)
  refine ⟨v + wd b, by omega, ?_⟩
  have hu (k : Val a → Val b → F) (hk : Net F a b k v) :
      Net F (.pair a b) .unit (fun x _ => k x.1 x.2) (v + wd b) := by
    have both := (hk.par (Tagged.cap b)).pre (.assoc a b b)
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
      (both.post (.swap _ _)).trace
  convert hu _ hf using 1
  funext z _
  have he (u : D.obj) : u = D.code.symm (bits b z.2 ∘ l) ↔
      (bits b).symm (D.code u ∘ l.symm) = z.2 := by
    rw [Equiv.eq_symm_apply, Equiv.symm_apply_eq]
    simp only [funext_iff, Function.comp_apply]
    exact ⟨fun h t => by simpa using h (l.symm t), fun h t => by simpa using h (l t)⟩
  change (if f (A.code.symm (bits a z.1 ∘ i)) = D.code.symm (bits b z.2 ∘ l) then (1 : F) else 0) = _
  simp only [he, Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Reading routed stations through a dictionary

Each station occupies exactly one installed seat. The other seats
are either dormant or encode withdrawn scalar factors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript

open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {d U : ℕ} {T J : Type}

structure Dispatch (D : Dictionary F d) (U : ℕ) (G : Diagram F x y)
    (T : Type) (width : J → ℕ) extends Route G T where
  place : Selector G.V J
  label : G.V → Fin d → Bool
  correct : ∀ v, D.table (label v) = G.table v
  size : ∀ v, d + G.arity v ≤ U ∧ d + G.arity v ≤ 2 ^ (width (place.write v))
  extra : (s : J) → (RAM.token (width s)).obj

namespace Dispatch
variable {D : Dictionary F d} {G : Diagram F x y} {width : J → ℕ}
  (P : Dispatch D U G T width)

def request (a : Val x) (b : Val y) (q : T → Bool) (v : G.V) : List Bool :=
  query (P.label v) (G.table v) (Sum.elim (exterior a b) q ∘ P.tap v)

def emit (a : Val x) (b : Val y) (q : T → Bool) (s : J) : (RAM.token (width s)).obj :=
  (P.place.read s).elim (P.extra s) (fun v => RAM.encodeToken _ (P.request a b q v))

def factor (s : J) : F :=
  if P.place.read s = none then RAM.tokenValue U D.eval (width s) (P.extra s) else 1

variable [Fintype J]

def scalar : F := ∏ s, P.factor s

theorem product (a : Val x) (b : Val y) (q : T → Bool) :
    (∏ s, RAM.tokenValue U D.eval (width s) (P.emit a b q s)) =
      P.scalar * ∏ v, P.toRoute.vertex a b q v := by
  have he (s : J) : RAM.tokenValue U D.eval (width s) (P.emit a b q s) =
      P.factor s * ∏ v, if s = P.place.write v then P.toRoute.vertex a b q v else 1 := by
    simp_rw [← P.place.valid]
    unfold emit factor
    cases h : P.place.read s with
    | none => simp
    | some v =>
      have hl : (P.request a b q v).length = d + G.arity v := query_length _ _ _
      have hv := P.size v
      rw [← (P.place.valid _ _).mp h] at hv
      simp only [Option.elim_some, reduceCtorEq, ite_false, one_mul, Option.some.injEq,
        Finset.prod_ite_eq, Finset.mem_univ, ite_true]
      rw [RAM.tokenValue_encode _ _ _ (hl.le.trans hv.1) (hl.le.trans hv.2)]
      exact D.eval_query _ _ (P.correct v) _
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  simp only [scalar, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end Dispatch
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

/-!
# Contracting a selected family

Control bits include intermediate deterministic decisions. A valid
selector has only one encoding. Payload bits may include paths and
padding; each internal edge retains exactly one independent bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript

open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {d U : ℕ} {T J I C : Type}
  {width : J → ℕ} {D : Dictionary F d} {G : I → Diagram F x y}

namespace Dispatch

variable (S : Selector I C) (P : ∀ i, Dispatch D U (G i) T width)

def authorized (a : Val x) (b : Val y) (c : C) (t : T → Bool) : Prop :=
  ∃ i, S.read c = some i ∧ (P i).copies.Agrees (exterior a b) t

/-- Multiplicity is checked on both levels, first the internal wires
of a summand and then the index of the summand. -/
theorem sum [Fintype I] [Fintype C] [Fintype T] [Fintype J] (a : Val x) (b : Val y)
    (ok : C → (T → Bool) → Prop)
    (calls : C → (T → Bool) → (s : J) → (RAM.token (width s)).obj)
    (allowed : ∀ c t, ok c t ↔ authorized S P a b c t)
    (reads : ∀ i t, (P i).copies.Agrees (exterior a b) t →
      calls (S.write i) t = (P i).emit a b t) :
    (∑ c, ∑ t, if ok c t then ∏ s, RAM.tokenValue U D.eval (width s) (calls c t s) else 0) =
      ∑ i, (P i).scalar * (G i).eval a b := by
  rw [← S.sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : S.read c with
  | none =>
    have he (t) : ¬ok c t := by simp [allowed, authorized, h]
    simp [he]
  | some i =>
    have he (t) : ok c t ↔ (P i).copies.Agrees (exterior a b) t := by
      simp only [allowed, authorized, h, Option.some.injEq, exists_eq_left']
    simp only [Option.elim_some]
    rw [← (P i).toRoute.contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hx : ok c t
    · rw [if_pos hx, (S.valid _ _).mp h, reads _ _ ((he _).mp hx), product]
      simp only [Route.value, if_pos ((he _).mp hx)]
    · rw [if_neg hx, Route.value, if_neg (mt (he _).mpr hx), mul_zero]

end Dispatch
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

/-!
# A charged sheet of bit-RAM processors

The fixed actors hold the static inputs. The other actors are
dyadic slots. Their programs read public or guessed bits, check
local consistency, and emit dictionary calls. The packet tape
uses the same bit sources.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

abbrev Actor (P V k : ℕ) := Fin P ⊕ Slot P V k

def quota {P V k : ℕ} : Actor P V k → ℕ := Sum.elim (fun _ => 1) capacity

/-- A variable-length transcript in dyadic slot form. -/
structure Layout (x y : Wire) (P V k j H w U : ℕ) where
  hidden : Wire
  port : Actor P V k → Wire
  processor : (i : Actor P V k) → Processor (port i) (quota i) U
  read : ∀ i, slots (port i) → slots (.pair (.pair x y) hidden)
  messages : slots (tree j (Messages.row H w)) → slots (.pair (.pair x y) hidden)

variable {x y : Wire} {P V k j H w U : ℕ} {F : Type} [Field F]

namespace Layout

variable (L : Layout x y P V k j H w U) (W : List Bool → F)

def sheet : Sheet F x y j H w where
  privateBits := L.hidden
  I := Actor P V k
  port := L.port
  data i z := (L.processor i).value W (bits (L.port i) z)
  read := L.read
  messages := L.messages

theorem localChecks (i : Actor P V k) :
    ∃ n ≤ (L.processor i).cost, Wide F (8 * (U + 1)) (labels U W)
      (L.port i) .unit (fun z _ => (L.sheet W).data i z) n :=
  (L.processor i).build W _ (Equiv.refl _)

/-- Resource bounds before verification. `B` absorbs polylogarithmic
factors, `C` the per-processor allowance, including partial packets. -/
structure Fits (B C : ℕ) : Prop where
  base : 100 ≤ B
  buckets : k + 1 ≤ B
  dictionary : ceiling U + 1 ≤ B
  perimeter : wd x + wd y + wd L.hidden + 2 ^ j * w ≤ B * (V + P * C)
  inputs : ∀ i, wd (L.port i) ≤ B * (quota i + C)
  time : ∀ i, 2 ^ (L.processor i).clock ≤ B * (quota i + C)
  widths : ∀ i, 100 + (L.processor i).clock + (L.processor i).addressBits ≤ B
  gates : ∀ i, 2 ^ ((L.processor i).fanIn + 3) ≤ B

private theorem actor_sum (C : ℕ) (hC : 1 ≤ C) :
    ∑ i : Actor P V k, (quota i + C) ≤ 3 * (k + 1) * (V + P * C) := by
  rw [Fintype.sum_sum_type]
  simp only [quota, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have h₁ := sum_capacity P V k
  have h₂ := Nat.mul_le_mul_right C (Transcript.card_slots P V k)
  have h₃ : P ≤ P * C := Nat.le_mul_of_pos_right P hC
  have h₄ : P * C ≤ (k + 1) * (P * C) := Nat.le_mul_of_pos_left _ (by omega)
  linarith only [h₁, h₂, h₃, h₄, Nat.zero_le ((k + 1) * V)]

variable {B C : ℕ}

private theorem Fits.actor_bound (h : L.Fits B C) (hC : 1 ≤ C) (i : Actor P V k) :
    (L.processor i).cost ≤ 3000 * B ^ 101 * (quota i + C) := by
  let t := quota i + C
  have ht : 0 < t := by unfold t; omega
  have hB : 0 < B := lt_of_lt_of_le (by decide) h.base
  have hpow : B ≤ B ^ 100 := Nat.le_pow (by decide)
  have hp : 0 < B ^ 100 := pow_pos hB _
  have hg : 3 + 4 * (100 + (L.processor i).clock + (L.processor i).addressBits) ^ 100
      + 32 * 2 ^ ((L.processor i).fanIn + 3) ≤ 39 * B ^ 100 := by
    have h₁ := Nat.pow_le_pow_left (h.widths i) 100
    have h₂ := (h.gates i).trans hpow
    omega
  have he := Nat.mul_le_mul (h.time i) hg
  have hd : (ceiling U + 1) * quota i ≤ B * t := Nat.mul_le_mul h.dictionary (Nat.le_add_right _ _)
  have hi := h.inputs i
  change wd (L.port i) ≤ B * t at hi
  have hcost : (L.processor i).cost ≤ 9 * (B * t + B * t * (39 * B ^ 100) + 194 + 10 * (B * t)) := by
    unfold Processor.cost Program.expense
    change _ ≤ B * t * (39 * B ^ 100) at he
    rw [mul_assoc 10]
    omega
  refine hcost.trans ?_
  change _ ≤ 3000 * B ^ 101 * t
  rw [show B ^ 101 = B * B ^ 100 from pow_succ' _ _]
  generalize B ^ 100 = a at hp ⊢
  have hbt : 0 < B * t := mul_pos hB ht
  linarith only [hbt, Nat.le_mul_of_pos_right (B * t) hp]

theorem Fits.volume (h : L.Fits B C) (hC : 1 ≤ C) :
    (L.sheet W).volume (fun i => (L.processor i).cost) + 2 ^ j * w ≤ B ^ 104 * (V + P * C) := by
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Fits.actor_bound L h hC i)
  rw [← Finset.mul_sum] at ha
  have hb : (∑ i : Actor P V k, (quota i + C)) ≤ 3 * B * (V + P * C) :=
    (actor_sum C hC).trans (by gcongr; exact h.buckets)
  have hc := ha.trans (Nat.mul_le_mul_left _ hb)
  have hd : (L.sheet W).volume (fun i => (L.processor i).cost) + 2 ^ j * w ≤
      B * (V + P * C) + 3000 * B ^ 101 * (3 * B * (V + P * C)) := by
    change wd x + wd y + wd L.hidden + (∑ i, (L.processor i).cost) + 2 ^ j * w ≤ _
    have := h.perimeter
    omega
  refine hd.trans ?_
  rw [show B ^ 104 = B ^ 102 * B ^ 2 from pow_add B 102 2,
    show B * (V + P * C) + 3000 * B ^ 101 * (3 * B * (V + P * C)) = (B + 9000 * B ^ 102) * (V + P * C) by ring]
  apply Nat.mul_le_mul_right
  have h₁ : B ≤ B ^ 102 := Nat.le_pow (by decide)
  have h₂ : 10000 ≤ B ^ 2 := by nlinarith only [h.base]
  have := Nat.mul_le_mul_left (B ^ 102) h₂
  omega

end Layout
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section
/-!
# Realization of a charged slot transcript

This is the slot normal form for the transcript estimate. A fixed
layout supplies the programs, their wiring and the packet format.
The bound has no network-cost or network-existence premise for any
local processor.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout

open Filter

theorem realizes {F : Type} [Field F] (wide : Radix.WideTag F) {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra F K] (x y : Wire) (P V k j H U B : ℕ)
      (L : Layout x y P V k j H (h ^ A) U) (W : List Bool → K),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → (B : ℝ) ≤ (Real.log h) ^ q → L.Fits B (h ^ (A + c)) →
      ∃ s, Wide K (8 * (U + 1)) (labels U W) x y (L.sheet W).eval s ∧
        (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  obtain ⟨A, C₀, hA, ht⟩ := Sheet.realizes wide hτ c
  refine ⟨A, C₀, hA, fun q => ?_⟩
  filter_upwards [ht (q * 104), eventually_ge_atTop 1] with h he hh
    K _ _ x y P V k j H U B L W hj hlen hH hB hf
  refine he K x y P V j H (8 * (U + 1)) (labels U W) (L.sheet W)
    (fun i => (L.processor i).cost) hj hlen hH (by omega) (L.localChecks W) ?_
  have hv := Fits.volume L W hf (one_le_pow₀ hh)
  calc
    _ ≤ (↑(B ^ 104 * (V + P * h ^ (A + c)) : ℕ) : ℝ) := Nat.cast_le.mpr hv
    _ = (B : ℝ) ^ 104 * ((V : ℝ) + P * (h : ℝ) ^ (A + c)) := by push_cast; rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hB 104) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout
end

/-!
# Recovering the sum over processor records

The three layout checks are the bucket order, the capacity claimed
by each active slot, and occurrence of each processor exactly once.
An accepted encoding can therefore be decoded without multiplicity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript

open scoped Classical
variable {P V k : ℕ} {R : Type} {c : Fin P → R → ℕ} {y : Records P V k R}

structure Canonical (c : Fin P → R → ℕ) (y : Records P V k R) : Prop where
  sorted : ∀ j : Fin (k + 1), Monotone (fun i => name (y ⟨j, i⟩))
  fits : ∀ s p r, y s = some (p, r) → Nat.clog 2 (c p r) = s.1.val
  occurs : ∀ p, ∃! s, ∃ r, y s = some (p, r)

theorem Canonical.records (h : Canonical c y) : ∃ x, Encodes c x y := by
  choose s hs hu using h.occurs
  choose x hx using hs
  have hh (i p r) (he : y i = some (p, r)) : i = s p ∧ r = x p := by
    have eq := hu p i ⟨r, he⟩
    rw [eq, hx] at he
    exact ⟨eq, (Prod.mk.inj (Option.some.inj he)).2.symm⟩
  have he (i p) (hi : name (y i) = p.castSucc) : i = s p := by
    cases hv : y i with
    | none => simp [hv, name, Ne.symm (Fin.castSucc_ne_last p)] at hi
    | some z =>
      obtain ⟨q, r⟩ := z
      have hpq : q = p := by simpa [hv, name] using hi
      exact hpq ▸ (hh _ _ _ hv).1
  refine ⟨x, fun j => ⟨h.sorted j, ?_, ?_⟩, ?_⟩
  · intro p
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.fits _ _ _ (hx p)]
    constructor
    · rintro ⟨i, hi⟩
      rw [← he _ _ hi]
    · intro eq
      have e : (s p).1 = j := Fin.ext eq
      subst j
      exact ⟨(s p).2, by simp [hx, name]⟩
  · intro i i' heq hlast
    obtain ⟨p, hp⟩ := Fin.exists_castSucc_eq.mpr hlast
    have hh := (he _ p hp.symm).trans (he _ p (heq.symm.trans hp.symm)).symm
    exact eq_of_heq (Sigma.mk.inj hh).2
  · intro i
    cases hv : y i with
    | none => simp [readRecord, name]
    | some z =>
      obtain ⟨p, r⟩ := z
      simp [readRecord, name, (hh i p r hv).2]

namespace RAM.Layout
variable {a b : Wire} {j H w U : ℕ} {F : Type} [Field F]
  (L : Layout a b P V k j H w U) (W : List Bool → F)

def entry (x : Val a) (y : Val b) (z : Val L.hidden) : F :=
  if Messages.valid j H w (Install.project L.messages ((x, y), z))
  then ∏ i, (L.sheet W).data i (Install.project (L.read i) ((x, y), z)) else 0

/-- Local decoding and inverse encoding on accepted records suffice.
Rejected private assignments may have noncanonical encodings. -/
theorem eval_records [Fintype R] (x : Val a) (y : Val b)
    (c : Fin P → R → ℕ) (good : (Fin P → R) → Prop) (value : (Fin P → R) → F)
    (read : Val L.hidden → Records P V k R) (write : Records P V k R → Val L.hidden)
    (bounds : ∀ z, good z → (∀ p, 0 < c p (z p) ∧ c p (z p) ≤ 2 ^ k) ∧ ∑ p, c p (z p) ≤ V)
    (live : ∀ b, L.entry W x y b ≠ 0 → Canonical c (read b) ∧ write (read b) = b ∧
      ∀ z, Encodes c z (read b) → good z)
    (accept : ∀ z s, good z → Encodes c z s → read (write s) = s ∧ L.entry W x y (write s) = value z) :
    (L.sheet W).eval x y = ∑ z, if good z then value z else 0 := by
  let f := L.entry W x y
  let g := fun s => ∑ b, if read b = s then f b else 0
  have hg : (L.sheet W).eval x y = ∑ s, g s := by
    change ∑ b, f b = _
    unfold g
    rw [Finset.sum_comm]
    simp
  rw [hg]
  apply encode_sum c good value g bounds
  · intro z s hz hs
    obtain ⟨h₁, h₂⟩ := accept z s hz hs
    unfold g
    rw [Finset.sum_eq_single (write s)]
    · simpa [h₁] using h₂
    · intro b _ hb
      split
      · rename_i he
        by_contra! hh
        exact hb ((live b hh).2.1.symm.trans (congrArg write he))
      · rfl
    · simp
  · intro s hs
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i he
      by_contra! hb
      obtain ⟨hc, _, hv⟩ := live b hb
      obtain ⟨z, hz⟩ := hc.records
      exact hs ⟨z, hv z hz, he ▸ hz⟩
    · rfl

end RAM.Layout
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

/-!
# From local controller observations to a weighted diagram family

The two observations are bit-level acceptance and the strings on
dictionary seats. Internal edges and exterior arguments are transported
by the declared equality links.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout

open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {P V k j H w U : ℕ}
  (L : Layout x y P V k j H w U)

abbrev Seat (P V k U : ℕ) := Σ i : Actor P V k, Calls (quota i) U

def depth (s : Seat P V k U) := s.2.1.val

def signals (a : Val x) (b : Val y) (z : Val L.hidden) (i : Actor P V k) :=
  (L.processor i).program.eval (bits (L.port i) (Install.project (L.read i) ((a, b), z)))

def ok (a : Val x) (b : Val y) (z : Val L.hidden) : Prop :=
  Messages.valid j H w (Install.project L.messages ((a, b), z)) ∧
    ∀ i, L.signals a b z i (L.processor i).accept = true

def calls (a : Val x) (b : Val y) (z : Val L.hidden) (s : Seat P V k U) :
    (token (depth s)).obj :=
  (token (depth s)).code.symm (L.signals a b z s.1 ∘ (L.processor s.1).call s.2)

theorem entry_eq (W : List Bool → F) (a : Val x) (b : Val y) (z : Val L.hidden) :
    L.entry W a b z =
      if L.ok a b z then ∏ s, tokenValue U W (depth s) (L.calls a b z s) else 0 := by
  unfold entry ok
  by_cases hm : Messages.valid j H w (Install.project L.messages ((a, b), z))
  swap
  · simp only [hm, false_and, ite_false]
  simp only [hm, true_and, ite_true]
  have hd (i : Actor P V k) :
      (L.sheet W).data i (Install.project (L.read i) ((a, b), z)) =
        if L.signals a b z i (L.processor i).accept then
          ∏ s, tokenValue U W (depth ⟨i, s⟩) (L.calls a b z ⟨i, s⟩) else 0 := rfl
  by_cases hp : ∀ i, L.signals a b z i (L.processor i).accept = true
  · rw [if_pos hp, Fintype.prod_sigma]
    exact Finset.prod_congr rfl (fun i _ => (hd i).trans (if_pos (hp i)))
  · rw [if_neg hp]
    obtain ⟨i, hi⟩ := not_forall.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hd i).trans (if_neg hi))

variable {d : ℕ} {I C T : Type} (D : Dictionary F d) (G : I → Diagram F x y)

/-- Selector snapshots are encoded separately from the routed bits.
The dictionary data are checked only on accepted snapshots. -/
structure Implements where
  choice : Selector I C
  store : C × (T → Bool) ≃ Val L.hidden
  dispatch : ∀ i, Dispatch D U (G i) T (depth (P := P) (V := V) (k := k) (U := U))
  allowed : ∀ a b c t, L.ok a b (store (c, t)) ↔ Dispatch.authorized choice dispatch a b c t
  emits : ∀ a b i t, (dispatch i).copies.Agrees (exterior a b) t →
    L.calls a b (store (choice.write i, t)) = (dispatch i).emit a b t

theorem Implements.eval [Fintype I] [Fintype C] [Fintype T] (H : L.Implements D G (C := C) (T := T))
    (a : Val x) (b : Val y) :
    (L.sheet D.eval).eval a b = ∑ i, (H.dispatch i).scalar * (G i).eval a b := by
  change (∑ z, L.entry D.eval a b z) = _
  rw [← Equiv.sum_comp H.store, Fintype.sum_prod_type]
  simp_rw [entry_eq]
  exact Dispatch.sum H.choice H.dispatch a b _ _ (H.allowed a b) (H.emits a b)

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout
end

/-! # Labeled networks for a selected family of routed diagrams -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Filter
open scoped Classical

theorem labeled {K : Type} [Field K] {a b : Wire} {f : Val a → Val b → K}
    {W : List Bool → K} {U s : ℕ} (h : Wide K (8 * (U + 1)) (labels U W) a b f s) :
    Labeled f (ceiling U + 1) s (8 * (U + 1)) := by
  let L := (Finset.range (ceiling U + 1)).image (label U W)
  have he : (↑L : Set (Table K)) = labels U W := by
    ext
    simp [L, labels]
  exact ⟨L, Finset.card_image_le.trans_eq (Finset.card_range _), he.symm ▸ h⟩

theorem Layout.realizes_routes {F : Type} [Field F] (wide : Radix.WideTag F)
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K I C T : Type) [Field K] [Algebra F K] [Fintype I] [Fintype C] [Fintype T]
      (x y : Wire) (P V k j H U B d : ℕ) (L : Layout x y P V k j H (h ^ A) U)
      (D : Dictionary K d) (G : I → Diagram K x y) (E : L.Implements D G (C := C) (T := T)),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → (B : ℝ) ≤ (Real.log h) ^ q → L.Fits B (h ^ (A + c)) →
      ∃ s, Labeled (fun a b => ∑ i, (E.dispatch i).scalar * (G i).eval a b)
        (ceiling U + 1) s (8 * (U + 1)) ∧ (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  obtain ⟨A, C, hA, ht⟩ := Layout.realizes wide hτ c
  refine ⟨A, C, hA, fun q => ?_⟩
  filter_upwards [ht q] with h he K I C T _ _ _ _ _ x y P V k j H U B d L D G E hj hj' hH hB hfit
  obtain ⟨s, hs, hcost⟩ := he K x y P V k j H U B L D.eval hj hj' hH hB hfit
  refine ⟨s, ?_, hcost⟩
  have hv : (L.sheet D.eval).eval = fun a b => ∑ i, (E.dispatch i).scalar * (G i).eval a b :=
    funext fun a => funext fun b => Layout.Implements.eval L D G E a b
  exact hv ▸ labeled hs

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end


