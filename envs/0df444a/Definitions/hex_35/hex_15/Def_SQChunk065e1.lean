-- Prove2me | Definitions.hex_35.hex_15.Def_SQChunk065e1
-- name    : SQChunk065e1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T05:09:50.083745+00:00
-- url     : https://prove2.me/theorems/35158460-b074-5016-bfce-4ca24b6e6e4f
-- title:
--   SQChunk065e1
-- statement:
--   SQChunk065e1 is a chunk in the squareexp development, following the published SQChunk064b chunk. It continues the argument, importing only that published predecessor chunk.

import Definitions.hex_64.hex_dd.Def_SQChunk064b

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing -/

/-!
# Attaching insertion tables to sphere forms

The ordinary network contains exterior bits and any private selectors.
The closed network contains the seams. A link joins one station of each
network. All three kinds of internal states are summed independently.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

structure Alphabet (I : Type) where
  state : I → Type
  [fs : ∀ i, Fintype (state i)]
  width : I → ℕ
  code : ∀ i, state i ↪ (Fin (width i) → Bool)

attribute [instance] Alphabet.fs

abbrev Alphabet.State {I : Type} (A : Alphabet I) := ∀ i, A.state i

variable {F I : Type} [Fintype I] {a b : Wire} (A : Alphabet I)

structure Attach (L : Bundled (A.State → F) a b) (R : Bundled (A.State → F) .unit .unit) where
  left : I → L.V
  right : I → R.V
  left_local : ∀ v x y z s t, (∀ i, left i = v → s i = t i) →
    L.station v x y z s = L.station v x y z t
  right_local : ∀ v z s t, (∀ i, right i = v → s i = t i) →
    R.station v () () z s = R.station v () () z t

theorem Bundled.eval_equiv [Field F] {Y : Type} [Fintype Y] (G : Bundled F a b)
    (x : Val a) (y : Val b) (e : G.State ≃ Y) (f : Y → F)
    (h : ∀ s, ∏ v, G.station v x y s = f (e s)) : G.eval x y = ∑ t, f t :=
  Fintype.sum_equiv e _ _ h

namespace Attach

variable {A} {L : Bundled (A.State → F) a b} {R : Bundled (A.State → F) .unit .unit}
  (H : Attach A L R)

abbrev net : Bundled F a b where
  V := L.V ⊕ R.V
  E := L.E ⊕ (R.E ⊕ I)
  src := Sum.elim (.inl ∘ L.src) (Sum.elim (.inr ∘ R.src) (.inl ∘ H.left))
  dst := Sum.elim (.inl ∘ L.dst) (Sum.elim (.inr ∘ R.dst) (.inr ∘ H.right))
  left := .inl ∘ L.left
  right := .inl ∘ L.right
  state := Sum.elim L.state (Sum.elim R.state A.state)
  fs := Sum.rec L.fs (Sum.rec R.fs A.fs)
  width := Sum.elim L.width (Sum.elim R.width A.width)
  code := Sum.rec L.code (Sum.rec R.code A.code)
  station v x y z := Sum.elim
    (fun u => L.station u x y (fun i => z (.inl i)) (fun i => z (.inr (.inr i))))
    (fun u => R.station u () () (fun i => z (.inr (.inl i))) (fun i => z (.inr (.inr i)))) v
  locality := by
    intro v x y z x' y' z' hx hy hz
    cases v with
    | inl v =>
      have h := L.locality v x y (fun i => z (.inl i)) x' y' (fun i => z' (.inl i))
        (fun i hi => hx i (congrArg Sum.inl hi)) (fun i hi => hy i (congrArg Sum.inl hi))
        (fun i hi => hz (.inl i) (hi.imp (congrArg Sum.inl) (congrArg Sum.inl)))
      exact (congrFun h _).trans (H.left_local _ _ _ _ _ _ fun i hi =>
        hz (.inr (.inr i)) (.inl (congrArg Sum.inl hi)))
    | inr v =>
      have h := R.locality v () () (fun i => z (.inr (.inl i))) () () (fun i => z' (.inr (.inl i)))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun i hi => hz (.inr (.inl i)) (hi.imp (congrArg Sum.inr) (congrArg Sum.inr)))
      exact (congrFun h _).trans (H.right_local _ _ _ _ fun i hi =>
        hz (.inr (.inr i)) (.inr (congrArg Sum.inr hi)))

def split : H.net.State ≃ L.State × R.State × A.State :=
  (Equiv.sumPiEquivProdPi _).trans ((Equiv.refl _).prodCongr (Equiv.sumPiEquivProdPi _))

theorem eval_net [Field F] (x : Val a) (y : Val b) :
    H.net.eval x y = ∑ s : L.State, ∑ t : R.State, ∑ u : A.State,
      (∏ v, L.station v x y s u) * ∏ v, R.station v () () t u := by
  let f (w : L.State × R.State × A.State) :=
    (∏ v, L.station v x y w.1 w.2.2) * ∏ v, R.station v () () w.2.1 w.2.2
  calc
    _ = ∑ w, f w := by
      apply H.net.eval_equiv x y H.split f
      intro s
      exact Fintype.prod_sum_type _
    _ = _ := by simp only [Fintype.sum_prod_type, f]

theorem left_arity (v : L.V) :
    H.net.arity (.inl v) = L.arity v + ∑ i, if H.left i = v then A.width i else 0 := by
  simp [Bundled.arity, net, Fintype.card_subtype, Fintype.sum_sum_type, add_assoc, add_comm,
    add_left_comm]

theorem right_arity (v : R.V) :
    H.net.arity (.inr v) = R.arity v + ∑ i, if H.right i = v then A.width i else 0 := by
  simp [Bundled.arity, net, Fintype.sum_sum_type, add_assoc]

end Attach
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! Assignment spaces for the two forms at every cell and chunk. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ}

/-- The parameters may include ordinary selector bits. A table must read
only the ordinary ports at its assigned station. -/
structure Backdrop (C : V → Surface.Cell F (M * r) (M * t) T E X) (a b : Wire) where
  base : Bundled F a b
  owner : Place C → base.V
  param : Val a → Val b → base.State → X
  paramAt : Place C → Val a → Val b → base.State → X
  compatible : ∀ x y z, (∏ v, base.station v x y z) ≠ 0 → ∀ i,
    (item C i).table (paramAt i x y z) = (item C i).table (param x y z)
  local_param : ∀ i x y z x' y' z',
    (∀ j, base.left j = owner i → bits a x j = bits a x' j) →
    (∀ j, base.right j = owner i → bits b y j = bits b y' j) →
    (∀ e, base.src e = owner i ∨ base.dst e = owner i → z e = z' e) →
    (item C i).table (paramAt i x y z) = (item C i).table (paramAt i x' y' z')
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (C v).ports → src j.1 = v ∨ dst j.1 = v

abbrev Grid (M : ℕ) (I : Type) := (I × Fin M) ⊕ (I × Fin M)

def Grid.point {I : Type} : Grid M I → I := Sum.elim Prod.fst Prod.fst

def Grid.map {I J : Type} (f : I → J) : Grid M I → Grid M J :=
  Sum.map (Prod.map f id) (Prod.map f id)

namespace Profile
variable (p : Profile C d)

abbrev seam (i : E × Fin M) := Level r ((p.1 (.inl i.1)).val i.2).val

abbrev leg : Grid M (Place C) → Type :=
  Sum.elim (fun i => Level r ((p.1 (.inr i.1)).val i.2).val)
    (fun i => Level t ((p.2 i.1).val i.2).val)

instance (i : Grid M (Place C)) : Fintype (p.leg i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Level r _))
  | .inr _ => inferInstanceAs (Fintype (Level t _))

abbrev Seams := ∀ i, p.seam i
abbrev Legs := ∀ i, p.leg i

def first (y : p.Seams) (z : p.Legs) : p.AState
  | .inl i, j => y (i, j)
  | .inr i, j => z (.inl (i, j))

def second (z : p.Legs) : p.BState := fun i j => z (.inr (i, j))

def assignments : p.Seams × p.Legs ≃ p.AState × p.BState where
  toFun s := (p.first s.1 s.2, p.second s.2)
  invFun s := (fun i => s.1 (.inl i.1) i.2,
    Sum.rec (fun i => s.1 (.inr i.1) i.2) (fun i => s.2 i.1 i.2))
  left_inv s := by
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl
  right_inv s := by
    apply Prod.ext
    · funext i j; cases i <;> rfl
    · rfl

structure Widths where
  seam : E × Fin M → ℕ
  leg : Grid M (Place C) → ℕ
  seam_bound : ∀ i, Fintype.card (p.seam i) ≤ 2 ^ (seam i)
  leg_bound : ∀ i, Fintype.card (p.leg i) ≤ 2 ^ (leg i)

def widths : p.Widths where
  seam i := Chunk.width r ((p.1 (.inl i.1)).val i.2).val
  leg := Sum.elim (fun i => Chunk.width r ((p.1 (.inr i.1)).val i.2).val)
    (fun i => Chunk.width t ((p.2 i.1).val i.2).val)
  seam_bound _ := Chunk.card_le _ _
  leg_bound := by rintro (i | i) <;> exact Chunk.card_le _ _

abbrev Widths.alphabet {p : Profile C d} (w : p.Widths) : Alphabet (Grid M (Place C)) where
  state := p.leg
  width := w.leg
  code i := binaryCode _ _ (w.leg_bound i)

def insertion (z : p.Legs) (x : X) (i : Place C) :=
  (item C i).table x (Chunk.states M r _ ⟨p.1 (.inr i), fun j => z (.inl (i, j))⟩)
    (p.joinB (p.second z) i)

def form (P : ℕ) (y : p.Seams) (z : p.Legs) : Grid M V → F
  | .inl (v, j) => read (firstPoint C P) (fun i => (p.first y z (source C i) j).val) (firstList C v)
  | .inr (v, j) => read (secondPoint C) (fun i => (p.second z i j).val) (secondList C v)

end Profile
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! The scalar from reordering generators is fixed by the energy profile. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Profile
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ} (p : Profile C d)

private def signA (v : V) : F :=
  (-1) ^ Plant.shuffle (fun i j => ((p.1 (source C i)).val j).val)
    (List.finRange M) (firstList C v)

private def signB (v : V) : F :=
  (-1) ^ Plant.shuffle (fun i j => ((p.2 i).val j).val)
    (List.finRange M) (secondList C v)

def sign : F := (∏ v, p.signA v) * ∏ v, p.signB v

omit [Fintype E] in
theorem factors_split (P : ℕ) (x : X) (y : p.Seams) (z : p.Legs) :
    factors C P d x (p.joinA (p.first y z)) (p.joinB (p.second z)) =
      p.sign * ((∏ i, p.insertion z x i) * ∏ v, p.form P y z v) := by
  have ha (v : V) :
      read (firstPoint C P) (fun i => (p.joinA (p.first y z) (source C i)).val) (firstList C v) =
        p.signA v * ∏ j, p.form P y z (.inl (v, j)) :=
    Chunk.wick_chunks (firstPoint C P) (fun i => firstEnergy C d (source C i))
      (fun i => p.1 (source C i)) (fun i => p.first y z (source C i)) (firstList C v)
  have hb (v : V) :
      read (secondPoint C) (fun i => (p.joinB (p.second z) i).val) (secondList C v) =
        p.signB v * ∏ j, p.form P y z (.inr (v, j)) :=
    Chunk.wick_chunks (secondPoint C) (secondEnergy C) p.2 (p.second z) (secondList C v)
  have he (i : Place C) : (item C i).table x (p.joinA (p.first y z) (.inr i)) (p.joinB (p.second z) i) =
      p.insertion z x i := rfl
  rw [Fintype.prod_sum_type (p.form P y z), Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [factors, he, ha, hb, prod_mul_distrib, sign]
  ring

theorem value_split (P : ℕ) (x : X) :
    p.value P x = p.sign * ∑ y : p.Seams, ∑ z : p.Legs,
      (∏ i, p.insertion z x i) * ∏ v, p.form P y z v := by
  let f (s : p.AState × p.BState) := factors C P d x (p.joinA s.1) (p.joinB s.2)
  calc
    _ = ∑ s, f s := (Fintype.sum_prod_type f).symm
    _ = ∑ s, f (p.assignments s) := (p.assignments.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change ∑ y, ∑ z, factors C P d x (p.joinA (p.first y z)) (p.joinB (p.second z)) = _
      simp only [factors_split, mul_sum]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Profile
end

/-!
# Emitting a network at fixed chunk energies

A form has its own station in each cell and chunk on each sphere.
Insertion vertices retain the original exterior bits and selector wires.
Each seam state is shared by its two ends.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ} {a b : Wire}

private theorem read_ext {I : Type} {q : ℕ} {f g : I → Wedge q} (l : List I) (z : I → F)
    (h : ∀ i ∈ l, f i = g i) : read z f l = read z g l := by
  unfold read
  congr 1
  exact List.flatMap_congr fun i hi => congrArg (Surface.modes (z i)) (h i hi)

namespace Backdrop

variable (B : Backdrop C a b) (p : Profile C d)

def arm (i : Grid M (Place C)) := B.owner (Grid.point i)

def socket (i : Grid M (Place C)) : Grid M V := Grid.map Sigma.fst i

def seamEnd (s : E → V) (i : E × Fin M) : Grid M V := .inl (s i.1, i.2)

omit [Fintype E] [Fintype V] in
private theorem form_eq (P : ℕ) (v : Grid M V) (s s' : p.Seams) (z z' : p.Legs)
    (hs : ∀ e, seamEnd B.src e = v ∨ seamEnd B.dst e = v → s e = s' e)
    (hz : ∀ i, socket i = v → z i = z' i) :
    p.form P s z v = p.form P s' z' v := by
  rcases v with ⟨v, j⟩ | ⟨v, j⟩
  · apply read_ext
    simp only [firstList, secondList, List.forall_mem_append, List.forall_mem_map]
    constructor
    · intro k _
      exact congrArg Subtype.val (hz (.inl (⟨v, k⟩, j)) rfl)
    · intro k hk
      apply congrArg Subtype.val
      apply hs (k.1, j)
      simpa [seamEnd] using B.meets v k hk
  · apply read_ext
    simp only [secondList, List.forall_mem_map]
    intro k _
    exact congrArg Subtype.val (hz (.inr (⟨v, k⟩, j)) rfl)

abbrev ordinary : Bundled (p.Legs → F) a b where
  V := B.base.V
  E := B.base.E
  state := B.base.state
  width := B.base.width
  code := B.base.code
  left := B.base.left
  right := B.base.right
  src := B.base.src
  dst := B.base.dst
  station v x y s z := B.base.station v x y s *
    ∏ i, if B.owner i = v then p.insertion z (B.paramAt i x y s) i else 1
  locality := by
    intro v x y s x' y' s' hx hy hs
    funext z
    rw [B.base.locality _ _ _ _ _ _ _ hx hy hs]
    congr 1
    apply prod_congr rfl
    intro i _
    split_ifs with h
    · unfold Profile.insertion
      subst v
      rw [B.local_param _ _ _ _ _ _ _ hx hy hs]
    · rfl

abbrev chambers (P : ℕ) (w : p.Widths) : Bundled (p.Legs → F) .unit .unit where
  V := Grid M V
  E := E × Fin M
  state := p.seam
  width := w.seam
  code i := binaryCode _ _ (w.seam_bound i)
  left := Empty.elim
  right := Empty.elim
  src := seamEnd B.src
  dst := seamEnd B.dst
  station v _ _ s z := p.form P s z v
  locality := by
    intro v _ _ s _ _ s' _ _ hs
    funext z
    exact B.form_eq p P v s s' z z hs (fun _ _ => rfl)

abbrev emit (P : ℕ) (w : p.Widths) : Attach w.alphabet (B.ordinary p) (B.chambers p P w) where
  left := B.arm
  right := socket
  left_local := by
    intro v x y s z z' h
    change _ * ∏ i, (if B.owner i = v then p.insertion z (B.paramAt i x y s) i else 1) =
      _ * ∏ i, (if B.owner i = v then p.insertion z' (B.paramAt i x y s) i else 1)
    congr 1
    apply prod_congr rfl
    intro i _
    split_ifs with hi
    · have ha : (fun j => z (.inl (i, j))) = fun j => z' (.inl (i, j)) :=
        funext fun j => h (.inl (i, j)) hi
      have hb : (fun j => z (.inr (i, j))) = fun j => z' (.inr (i, j)) :=
        funext fun j => h (.inr (i, j)) hi
      unfold Profile.insertion
      change _ = (item C i).table _ _ (Chunk.states M t _ ⟨p.2 i, fun j => z' (.inr (i, j))⟩)
      rw [← ha, ← hb]
      rfl
    · rfl
  right_local v s z z' h := B.form_eq p P v s s z z' (fun _ _ => rfl) h

omit [Fintype E] in
private theorem ordinary_prod (x : Val a) (y : Val b) (s : B.base.State) (z : p.Legs) :
    (∏ v, (B.ordinary p).station v x y s z) =
      (∏ v, B.base.station v x y s) * ∏ i, p.insertion z (B.param x y s) i := by
  unfold ordinary
  rw [prod_mul_distrib, prod_comm]
  by_cases h : (∏ v, B.base.station v x y s) = 0
  · simp [h]
  · have eq (i : Place C) : p.insertion z (B.paramAt i x y s) i = p.insertion z (B.param x y s) i := by
      unfold Profile.insertion
      rw [B.compatible x y s h i]
    simp [eq]

theorem profile_eval (P : ℕ) (w : p.Widths) (x : Val a) (y : Val b) :
    p.sign * (B.emit p P w).net.eval x y =
      ∑ s : B.base.State, (∏ v, B.base.station v x y s) * p.value P (B.param x y s) := by
  rw [Attach.eval_net, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Profile.value_split]
  simp only [mul_sum]
  refine sum_congr (by ext; simp) ?_
  intro t _
  refine sum_congr (by ext; simp) ?_
  intro u _
  change p.sign * ((∏ v, (B.ordinary p).station v x y s u) * ∏ v, p.form P t u v) = _
  rw [B.ordinary_prod]
  ring

/-- Expand over public energy profiles, keeping all ordinary selectors
inside each contraction. Each profile has one scalar sign. -/
theorem expansion (P : ℕ) (w : ∀ p : Profile C d, p.Widths) (x : Val a) (y : Val b) :
    (∑ p : Profile C d, p.sign * (B.emit p P (w p)).net.diagram.eval x y) =
      ∑ s : B.base.State, (∏ v, B.base.station v x y s) * Surface.eval P C d (B.param x y s) := by
  simp only [Bundled.eval_diagram, profile_eval, eval_shapes, mul_sum]
  rw [sum_comm]

end Backdrop
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-!
# Routing whole bundles through relay stations

Every old bundle follows its own path. A relay table is the product
of the equality constraints for paths passing through it. Each old
assignment consequently has exactly one consistent extension.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F Y : Type} {a b : Wire} (G : Bundled F a b)

/-- The internal vertices of a directed path for each bundle. -/
structure Routes (Y : Type) where
  length : G.E → ℕ
  via : ∀ e, Fin (length e) → Y

namespace Routes
variable {G} (R : Routes G Y)

abbrev Hop := Σ e, Fin (R.length e + 1)
abbrev Data := ∀ i : R.Hop, G.state i.1

def src (i : R.Hop) : G.V ⊕ Y :=
  Fin.cases (.inl (G.src i.1)) (fun j => .inr (R.via i.1 j)) i.2

def dst (i : R.Hop) : G.V ⊕ Y :=
  Fin.lastCases (.inl (G.dst i.1)) (fun j => .inr (R.via i.1 j)) i.2

def read (v : G.V) (z : R.Data) : G.State := fun e =>
  if G.src e = v then z ⟨e, 0⟩ else z ⟨e, Fin.last _⟩

def Valid (v : Y) (z : R.Data) : Prop :=
  ∀ e j, R.via e j = v → z ⟨e, j.castSucc⟩ = z ⟨e, j.succ⟩

def copy (z : G.State) : R.Data := fun i => z i.1

theorem copy_injective : Function.Injective R.copy := by
  intro x y h
  exact funext fun i => congrFun h ⟨i, 0⟩

private theorem copy_of_valid {z : R.Data} (h : ∀ v, R.Valid v z) :
    ∃ s, R.copy s = z := by
  refine ⟨fun e => z ⟨e, 0⟩, ?_⟩
  funext i
  obtain ⟨e, j⟩ := i
  change z ⟨e, 0⟩ = z ⟨e, j⟩
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (h _ e j rfl)

variable [Fintype Y] [Field F]

abbrev net : Bundled F a b where
  V := G.V ⊕ Y
  E := R.Hop
  src := R.src
  dst := R.dst
  state i := G.state i.1
  width i := G.width i.1
  code i := G.code i.1
  left := .inl ∘ G.left
  right := .inl ∘ G.right
  station v x y z := Sum.elim (fun u => G.station u x y (R.read u z))
    (fun u => if R.Valid u z then 1 else 0) v
  locality := by
    intro v x y z x' y' z' hx hy hz
    cases v with
    | inl v =>
      apply G.locality _ _ _ _ _ _ _ (fun i hi => hx i (congrArg Sum.inl hi))
        (fun i hi => hy i (congrArg Sum.inl hi))
      intro e he
      unfold read
      split_ifs with hs
      · exact hz ⟨e, 0⟩ (.inl (by simp [src, hs]))
      · exact hz ⟨e, Fin.last _⟩ (.inr (by simp [dst, he.resolve_left hs]))
    | inr v =>
      have hh : R.Valid v z ↔ R.Valid v z' := by
        unfold Valid
        apply forall_congr'
        intro e
        apply forall_congr'
        intro j
        apply imp_congr_right
        intro hj
        rw [hz ⟨e, j.castSucc⟩ (.inr (by simp [dst, hj])), hz ⟨e, j.succ⟩ (.inl (by simp [src, hj]))]
      simp only [Sum.elim_inr, hh]

theorem copy_prod (x : Val a) (y : Val b) (s : G.State) :
    ∏ v, R.net.station v x y (R.copy s) = ∏ v, G.station v x y s := by
  rw [Fintype.prod_sum_type]
  have hv (v : Y) : R.Valid v (R.copy s) := fun _ _ _ => rfl
  have he (v : G.V) : R.read v (R.copy s) = s := by funext e; simp [read, copy]
  simp [he, hv]

theorem eval_net : R.net.eval = G.eval := by
  funext x y
  symm
  unfold Bundled.eval
  calc
    _ = ∑ z ∈ univ.image R.copy, ∏ v, R.net.station v x y z := by
      rw [sum_image R.copy_injective.injOn]
      exact sum_congr rfl fun s _ => (R.copy_prod x y s).symm
    _ = ∑ z : R.Data, ∏ v, R.net.station v x y z := by
      apply sum_subset (subset_univ _)
      intro z _ hz
      have : ¬∀ v, R.Valid v z := fun h => hz (by
        obtain ⟨s, rfl⟩ := R.copy_of_valid h
        exact mem_image_of_mem _ (mem_univ _))
      obtain ⟨v, hv⟩ := not_forall.mp this
      exact prod_eq_zero (mem_univ (Sum.inr v : G.V ⊕ Y)) (if_neg hv)
    _ = _ := by congr!

def hits (v : G.V ⊕ Y) := ∑ e, ∑ j : Fin (R.length e), if .inr (R.via e j) = v then G.width e else 0

omit [Field F] [Fintype Y] in
private theorem count_src (v : G.V ⊕ Y) :
    (∑ s, if R.src s = v then G.width s.1 else 0) =
      (∑ e, if .inl (G.src e) = v then G.width e else 0) + R.hits v := by
  unfold hits
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_succ]
  simp only [src, Fin.cases_zero, Fin.cases_succ]
  congr!

omit [Field F] [Fintype Y] in
private theorem count_dst (v : G.V ⊕ Y) :
    (∑ s, if R.dst s = v then G.width s.1 else 0) =
      (∑ e, if .inl (G.dst e) = v then G.width e else 0) + R.hits v := by
  unfold hits
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_castSucc, add_comm]
  simp only [dst, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem old_arity (v : G.V) : R.net.arity (.inl v) = G.arity v := by
  simp only [Bundled.arity, net]
  rw [count_src, count_dst]
  simp [hits, Fintype.card_subtype]

theorem relay_arity (v : Y) : R.net.arity (.inr v) = 2 * R.hits (.inr v) := by
  simp only [Bundled.arity, net]
  rw [count_src, count_dst]
  simp [two_mul]

theorem total_relay : ∑ v : Y, R.net.arity (.inr v) = 2 * ∑ e, R.length e * G.width e := by
  simp_rw [relay_arity]
  rw [← mul_sum]
  unfold hits
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp

end Routes
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-!
# Ordinary values shared across cells

A key has a connected footprint in the seam graph. Link its storage
at each visited cell to the local readers and to the neighboring hubs.
The local factors enforce equality at each hub, even on cycles.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
open Finset

variable {F T X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}

structure Sharing (C : V → Surface.Cell F (M * r) (M * t) T E X) (a b : Wire) (Y : Alphabet K) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (C v).ports → src j.1 = v ∨ dst j.1 = v
  seen : V → Finset K
  reads : Place C → Finset K
  within : ∀ i, reads i ⊆ seen i.1
  present : ∀ k, ∃ v, k ∈ seen v
  connected : ∀ k v w, k ∈ seen v → k ∈ seen w →
    Relation.EqvGen (fun p q => k ∈ seen p ∧ k ∈ seen q ∧ ∃ e, src e = p ∧ dst e = q) v w
  left : slots a → Place C
  right : slots b → Place C
  param : Val a → Val b → Y.State → X
  locality : ∀ i x y z x' y' z',
    (∀ j, left j = i → bits a x j = bits a x' j) →
    (∀ j, right j = i → bits b y j = bits b y' j) →
    (∀ k ∈ reads i, z k = z' k) →
    (item C i).table (param x y z) = (item C i).table (param x' y' z')

namespace Sharing
variable {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

abbrev Vertex (_ : Sharing C a b Y) := Place C ⊕ V ⊕ V
abbrev Stores (k : K) := {v // k ∈ S.seen v}
abbrev Links (k : K) := {e // k ∈ S.seen (S.src e) ∧ k ∈ S.seen (S.dst e)}
abbrev Readers (k : K) := {i // k ∈ S.reads i}
abbrev Line (k : K) := S.Stores k ⊕ S.Links k ⊕ S.Readers k
abbrev Edge := Σ k, S.Line k
abbrev State := ∀ e : S.Edge, Y.state e.1

instance : Fintype S.State :=
  @Pi.instFintype S.Edge (fun e => Y.state e.1) (Classical.typeDecidableEq _) _ (fun e => Y.fs e.1)

def start {k : K} : S.Line k → S.Stores k
  | .inl v => v
  | .inr (.inl e) => ⟨S.src e.val, e.property.1⟩
  | .inr (.inr i) => ⟨i.val.1, S.within i.val i.property⟩

def source (e : S.Edge) : S.Vertex := .inr (.inl (S.start e.2).val)

def target : S.Edge → S.Vertex
  | ⟨_, .inl v⟩ => .inr (.inr v.val)
  | ⟨_, .inr (.inl e)⟩ => .inr (.inl (S.dst e.val))
  | ⟨_, .inr (.inr i)⟩ => .inl i.val

def checks (p : S.Vertex) (z : S.State) : Prop :=
  ∀ k (v : S.Stores k), p = .inr (.inl v.val) → ∀ e : S.Line k,
    S.source ⟨k, e⟩ = p ∨ S.target ⟨k, e⟩ = p → z ⟨k, e⟩ = z ⟨k, .inl v⟩

abbrev base : Bundled F a b where
  V := S.Vertex
  E := S.Edge
  state e := Y.state e.1
  width e := Y.width e.1
  code e := Y.code e.1
  src := S.source
  dst := S.target
  left j := .inl (S.left j)
  right j := .inl (S.right j)
  station p _ _ z := if S.checks p z then 1 else 0
  locality p _ _ z _ _ z' _ _ hz := by
    have same : S.checks p z ↔ S.checks p z' := by
      unfold checks
      refine forall_congr' fun k => forall_congr' fun v => imp_congr_right fun hp =>
        forall_congr' fun e => imp_congr_right fun he => ?_
      rw [hz _ he, hz ⟨k, .inl v⟩ (.inl hp.symm)]
    simp only [same]

def store (k : K) : S.Stores k := ⟨(S.present k).choose, (S.present k).choose_spec⟩

def decode (z : S.State) : Y.State := fun k => z ⟨k, .inl (S.store k)⟩

def encode (x : Y.State) : S.State := fun e => x e.1

omit [Field F] [Fintype K] [Fintype V] [Fintype E] in
private theorem consistent (z : S.State) (ok : ∀ p, S.checks p z) :
    S.encode (S.decode z) = z := by
  have same (k : K) (p q : S.Stores k) : z ⟨k, .inl p⟩ = z ⟨k, .inl q⟩ := by
    let value (v : V) := if h : k ∈ S.seen v then z ⟨k, .inl ⟨v, h⟩⟩ else S.decode z k
    have link (v w : V) (h : Relation.EqvGen
        (fun i j => k ∈ S.seen i ∧ k ∈ S.seen j ∧ ∃ e, S.src e = i ∧ S.dst e = j) v w) :
        value v = value w := by
      induction h with
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
      | rel v w he =>
        obtain ⟨hv, hw, e, rfl, rfl⟩ := he
        let l : S.Line k := .inr (.inl ⟨e, hv, hw⟩)
        simp only [value, dif_pos hv, dif_pos hw]
        exact (ok _ k ⟨_, hv⟩ rfl l (.inl rfl)).symm.trans (ok _ k ⟨_, hw⟩ rfl l (.inr rfl))
    simpa only [value, dif_pos p.property, dif_pos q.property] using
      link _ _ (S.connected k _ _ p.property q.property)
  funext ⟨k, e⟩
  exact (same k (S.store k) (S.start e)).trans (ok _ k (S.start e) rfl e (.inl rfl)).symm

def localState (i : Place C) (z : S.State) : Y.State :=
  fun k => if h : k ∈ S.reads i then z ⟨k, .inr (.inr ⟨i, h⟩)⟩ else S.decode z k

private theorem valid (x : Val a) (y : Val b) (z : S.State)
    (hp : (∏ v, S.base.station v x y z) ≠ 0) : S.encode (S.decode z) = z := by
  apply S.consistent
  intro v
  by_contra h
  exact hp (prod_eq_zero (mem_univ v) (if_neg h))

abbrev backdrop : Backdrop C a b where
  base := S.base
  owner := .inl
  param x y z := S.param x y (S.decode z)
  paramAt i x y z := S.param x y (S.localState i z)
  compatible x y z hp i := by
    refine S.locality i x y _ x y _ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro k hk
    rw [localState, dif_pos hk]
    exact (congrFun (S.valid x y z hp) ⟨k, .inr (.inr ⟨i, hk⟩)⟩).symm
  local_param i x y z x' y' z' hx hy hz := by
    apply S.locality _ _ _ _ _ _ _ (fun j hj => hx j (congrArg Sum.inl hj))
      (fun j hj => hy j (congrArg Sum.inl hj))
    intro k hk
    simp only [localState, dif_pos hk]
    exact hz _ (.inr rfl)
  src := S.src
  dst := S.dst
  meets := S.meets

/-- Each shared assignment contributes once. Inconsistent assignments
contribute zero. -/
theorem eval (x : Val a) (y : Val b) (f : X → F) :
    ∑ z : S.State, (∏ v, S.backdrop.base.station v x y z) * f (S.backdrop.param x y z) =
      ∑ a, f (S.param x y a) := by
  let g (z : S.State) := (∏ v, S.base.station v x y z) * f (S.param x y (S.decode z))
  have hinj : Function.Injective S.encode := Function.LeftInverse.injective (g := S.decode) (fun _ => rfl)
  have hgood (a : Y.State) : g (S.encode a) = f (S.param x y a) := by
    have h (v : S.Vertex) : S.checks v (S.encode a) := fun _ _ _ _ _ => rfl
    change (∏ v, if S.checks v (S.encode a) then (1 : F) else 0) * f (S.param x y a) = _
    simp [h]
  trans ∑ z ∈ univ.image S.encode, g z
  · symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have he : (∏ v, S.base.station v x y z) = 0 := by
      by_contra hp
      exact hz (mem_image.mpr ⟨S.decode z, mem_univ _, S.valid x y z hp⟩)
    exact mul_eq_zero_of_left he _
  · rw [sum_image hinj.injOn]
    exact sum_congr rfl (fun z _ => hgood z)

end Sharing
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-!
# Routing on the common host

Independent blocks have distinct physical vertices but use the same
host slots. Every subbundle follows a source branch, crosses to the
peer's leaf, and follows the target branch backwards.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F V I : Type} {a b : Wire} {d : ℕ} {G : Bundled F a b}

private theorem Routes.connect {Y : Type} (R : Routes G Y) (rel : G.V ⊕ Y → G.V ⊕ Y → Prop)
    (pos : ∀ e, 0 < R.length e)
    (first : ∀ e j, j.val = 0 → rel (.inl (G.src e)) (.inr (R.via e j)))
    (last : ∀ e j, j.val + 1 = R.length e → rel (.inr (R.via e j)) (.inl (G.dst e)))
    (mid : ∀ e j k, j.val + 1 = k.val → rel (.inr (R.via e j)) (.inr (R.via e k))) :
    ∀ h, rel (R.src h) (R.dst h) := by
  rintro ⟨e, i⟩
  have h := pos e
  have hs (j : Fin (R.length e + 1)) :
      (j.val = 0 ∧ R.src ⟨e, j⟩ = .inl (G.src e)) ∨
      ∃ k, k.val + 1 = j.val ∧ R.src ⟨e, j⟩ = .inr (R.via e k) := by
    induction j using Fin.cases with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ k => exact .inr ⟨k, rfl, rfl⟩
  have ht (j : Fin (R.length e + 1)) :
      (j.val = R.length e ∧ R.dst ⟨e, j⟩ = .inl (G.dst e)) ∨
      ∃ k, k.val = j.val ∧ R.dst ⟨e, j⟩ = .inr (R.via e k) := by
    induction j using Fin.lastCases with
    | last => exact .inl ⟨rfl, by simp [dst]⟩
    | cast k => exact .inr ⟨k, rfl, by simp [dst]⟩
  rcases hs i with ⟨hs, es⟩ | ⟨j, hs, es⟩ <;> rcases ht i with ⟨ht, et⟩ | ⟨k, ht, et⟩
  · omega
  · rw [es, et]; exact first e k (by omega)
  · rw [es, et]; exact last e j (by omega)
  · rw [es, et]; exact mid e j k (by omega)

/-- One station per host slot per independent block. -/
structure Fanout (G : Bundled F a b) (T : Trie V d) (I : Type) where
  site : G.V → V × I
  one : Function.Injective site
  near : ∀ e, (site (G.dst e)).1 ∈ T.near (site (G.src e)).1
  group : ∀ e, (site (G.src e)).2 = (site (G.dst e)).2

namespace Fanout
variable {T : Trie V d} (H : Fanout G T I)

def place : Node G.V d → Node V d × I
  | .inl v => (.inl (H.site v).1, (H.site v).2)
  | .inr u => (.inr ((H.site u.1).1, u.2), (H.site u.1).2)

theorem injective : Function.Injective H.place := by
  rintro (v|⟨v, i⟩) (w|⟨w, j⟩) h
  all_goals simp only [place, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    false_and] at h
  · rw [H.one (Prod.ext h.1 h.2)]
  · rw [H.one (Prod.ext h.1.1 h.2), h.1.2]

def side (v w : G.V) (i : Fin (d + 1)) : Relay G.V d :=
  (v, i, T.address (H.site v).1 (H.site w).1 i)

abbrev route : Routes G (Relay G.V d) where
  length _ := (d + 1) + (d + 1)
  via e := Fin.append (H.side (G.src e) (G.dst e))
    (fun j => H.side (G.dst e) (G.src e) j.rev)

def linked (x y : Node G.V d) : Prop :=
  (H.place x).2 = (H.place y).2 ∧ (H.place y).1 ∈ T.adj (H.place x).1

private theorem reverse {x y} (h : H.linked x y) : H.linked y x :=
  ⟨h.1.symm, T.adj_symm h.2⟩

private theorem arm (v w : G.V) : H.linked (.inl v) (.inr (H.side v w 0)) :=
  ⟨rfl, T.root _ _⟩

private theorem next (v w : G.V) (j k : Fin (d + 1)) (hj : j.val + 1 = k.val) :
    H.linked (.inr (H.side v w j)) (.inr (H.side v w k)) := by
  let s : Fin d := ⟨j.val, by have := k.isLt; omega⟩
  have h₁ : j = s.castSucc := Fin.ext rfl
  have h₂ : k = s.succ := Fin.ext hj.symm
  rw [h₁, h₂]
  exact ⟨rfl, T.edge _ _ _⟩

private theorem bridge (e : G.E) :
    H.linked (.inr (H.side (G.src e) (G.dst e) (Fin.last d)))
      (.inr (H.side (G.dst e) (G.src e) (Fin.last d))) :=
  ⟨H.group e, T.join (H.near e)⟩

theorem edges (i : H.route.Hop) : H.linked (H.route.src i) (H.route.dst i) := by
  apply Routes.connect H.route H.linked (fun _ => by change 0 < (d + 1) + (d + 1); omega)
  · intro e j hj
    have he : j = Fin.castAdd (d + 1) (0 : Fin (d + 1)) := Fin.ext hj
    simp only [he, Fin.append_left]
    exact H.arm _ _
  · intro e j hj
    have he : j = Fin.natAdd (d + 1) (Fin.last d) := Fin.ext (by
      change j.val + 1 = (d + 1) + (d + 1) at hj
      change j.val = d + 1 + d
      omega)
    simp only [he, Fin.append_right, Fin.rev_last]
    exact H.reverse (H.arm _ _)
  · intro e j k hjk
    change Fin ((d + 1) + (d + 1)) at j k
    induction j using Fin.addCases <;> induction k using Fin.addCases
    all_goals simp only [Fin.append_left, Fin.append_right]
    · exact H.next _ _ _ _ hjk
    · rename_i j k
      change j.val + 1 = d + 1 + k.val at hjk
      have hj : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
      have hk : k = 0 := Fin.ext (by change k.val = 0; have := j.isLt; omega)
      rw [hj, hk, Fin.rev_zero]
      exact H.bridge e
    · rename_i j k
      change d + 1 + j.val + 1 = k.val at hjk
      have := k.isLt
      omega
    · rename_i j k
      apply H.reverse
      apply H.next
      change d + 1 + j.val + 1 = d + 1 + k.val at hjk
      change (d + 1 - (k.val + 1)) + 1 = d + 1 - (j.val + 1)
      have := k.isLt
      omega

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Load -/

/-! # Arity charges for tree routing -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F V I : Type} {a b : Wire} {d : ℕ} (G : Bundled F a b)

/-- The total width from one station to another, in both orientations. -/
def Bundled.ties (u v : G.V) :=
  (∑ e, if G.src e = u ∧ G.dst e = v then G.width e else 0) +
    (∑ e, if G.dst e = u ∧ G.src e = v then G.width e else 0)

theorem Bundled.ties_le (u v : G.V) : G.ties u v ≤ G.arity v := by
  unfold ties arity
  rw [add_comm (∑ e, if G.src e = u ∧ G.dst e = v then G.width e else 0)]
  apply Nat.add_le_add
  · apply le_trans _ (Nat.le_add_left _ _)
    exact sum_le_sum (fun e _ => by split_ifs <;> simp_all)
  · exact sum_le_sum (fun e _ => by split_ifs <;> simp_all)

namespace Fanout
variable {G} {T : Trie V d} (H : Fanout G T I)

private theorem side_count (u v : G.V) (s : Relay G.V d) (w : ℕ) :
    (∑ j, if H.side u v j = s then w else 0) =
      if H.side u v s.2.1 = s then w else 0 := by
  apply Fintype.sum_eq_single s.2.1
  intro j hj
  exact if_neg (fun h => hj (congrArg (fun x => x.2.1) h))

private theorem hits (s : Relay G.V d) :
    H.route.hits (.inr s) =
      (∑ e, if H.side (G.src e) (G.dst e) s.2.1 = s then G.width e else 0) +
      (∑ e, if H.side (G.dst e) (G.src e) s.2.1 = s then G.width e else 0) := by
  unfold Routes.hits
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Sum.inr.injEq]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hr := Equiv.sum_comp Fin.revPerm
    (fun j => if H.side (G.dst e) (G.src e) j = s then G.width e else 0)
  simp only [Fin.revPerm_apply] at hr
  rw [hr, side_count, side_count]

theorem total [Field F] : ∑ s, H.route.net.arity (.inr s) = 4 * (d + 1)*∑ e, G.width e := by
  rw [Routes.total_relay]
  change 2 * (∑ e, ((d + 1) + (d + 1)) * G.width e) = _
  rw [← mul_sum]
  ring

private theorem sides_le (s : Relay G.V d) (L R : G.E → G.V) (p : G.E → Prop)
    [DecidablePred p] (h : ∀ e, H.side (L e) (R e) s.2.1 = s → p e) :
    (∑ e, if H.side (L e) (R e) s.2.1 = s then G.width e else 0) ≤
      ∑ e, if p e then G.width e else 0 := by
  apply sum_le_sum
  intro e _
  by_cases he : H.side (L e) (R e) s.2.1 = s
  · rw [if_pos he, if_pos (h e he)]
  · rw [if_neg he]; exact Nat.zero_le _

theorem relay_le [Field F] (s : Relay G.V d) :
    H.route.net.arity (.inr s) ≤ 2 * G.arity s.1 := by
  rw [Routes.relay_arity, hits, Bundled.arity]
  have bound (L R : G.E → G.V) := H.sides_le s L R (fun e => L e = s.1)
    (fun _ he => congrArg Prod.fst he)
  have h := bound G.src G.dst
  have i := bound G.dst G.src
  omega

/-- On a frozen branch the address identifies one opposite station. -/
theorem frozen_relay [Field F] (s : Relay G.V d) (hf : T.frozen (H.site s.1).1) :
    ∃ v, H.route.net.arity (.inr s) ≤ 2 * G.ties s.1 v := by
  let p := (T.peer (H.site s.1).1 s.2.2, (H.site s.1).2)
  let v := if h : ∃ v, H.site v = p then h.choose else s.1
  have unique (u w : G.V) (h : H.side u w s.2.1 = s)
      (hn : (H.site w).1 ∈ T.near (H.site u).1) (hg : (H.site u).2 = (H.site w).2) :
      u = s.1 ∧ w = v := by
    have hu : u = s.1 := congrArg Prod.fst h
    subst u
    have he := congrArg (fun x => x.2.2) h
    simp only [side, Trie.address, if_pos hf] at he
    have hw : H.site w = p := Prod.ext (by unfold p; rw [← he, T.peer_code hn]) hg.symm
    have hx : ∃ v, H.site v = p := ⟨w, hw⟩
    exact ⟨rfl, by unfold v; rw [dif_pos hx]; exact H.one (hw.trans hx.choose_spec.symm)⟩
  refine ⟨v, ?_⟩
  rw [Routes.relay_arity, hits, Bundled.ties]
  have hl := H.sides_le s G.src G.dst (fun e => G.src e = s.1 ∧ G.dst e = v)
    (fun e he => unique _ _ he (H.near e) (H.group e))
  have hr := H.sides_le s G.dst G.src (fun e => G.dst e = s.1 ∧ G.src e = v)
    (fun e he => unique _ _ he (T.symm _ _ (H.near e)) (H.group e).symm)
  omega

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Host -/

/-! # Placing a bit-encoded, degree-reduced network on a block host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Finset Classical Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))

def fixed (v : G.V) := T.frozen (H.site v).1

def exterior := (∀ i, H.fixed (G.left i)) ∧ (∀ i, H.fixed (G.right i))

abbrev freeze (he : H.exterior) : Freeze H.route.net.diagram where
  frozen j := T.fixed (H.place j).1
  exterior := by
    rintro (q|q)
    · exact he.1 q
    · exact he.2 q
  separate i := T.separate (H.edges i.1).2

abbrev frame (he : H.exterior) : (H.freeze he).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := (H.edges i.1).1
  edge i := mem_filter.mpr ⟨(H.edges i.val.1).2, i.property⟩
  full i := (H.edges i.1).2

/-- The floor charge is paid once even for unused relay positions. -/
abbrev term (he : H.exterior) (hw : ∀ e, u ∣ G.width e) : Rounds.LocalTerm F a b h u where
  V := Node V d
  diagram := H.route.net.diagram
  freeze := H.freeze he
  frame := H.frame he
  one := H.injective
  width v w := H.route.net.divisible v w u (fun e _ _ => hw e.1)
  charge v := H.route.net.arity v + (u : ℝ)
  cover v := by rw [Bundled.arity_diagram]; exact le_add_of_nonneg_right (by positivity)
  floor v := le_add_of_nonneg_left (by positivity)

variable (he : H.exterior) (hw : ∀ e, u ∣ G.width e)

theorem eval_term : (H.term he hw).diagram.eval = G.eval := by
  rw [Bundled.eval_diagram, Routes.eval_net]

abbrev Frozen := {v // H.fixed v}
abbrev Mobile := {v // ¬ H.fixed v}

def fixedEquiv : H.Frozen ≃ (H.freeze he).Fixed where
  toFun v := ⟨.inl v.val, v.property⟩
  invFun
    | ⟨.inl v, hv⟩ => ⟨v, hv⟩
    | ⟨.inr _, hv⟩ => False.elim hv
  left_inv _ := rfl
  right_inv := by rintro ⟨v|v, hv⟩; rfl; exact False.elim hv

def coreEquiv : H.Mobile ⊕ Relay G.V d ≃ (H.freeze he).Core where
  toFun
    | .inl v => ⟨.inl v.val, v.property⟩
    | .inr v => ⟨.inr v, fun h => h⟩
  invFun
    | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩
    | ⟨.inr v, _⟩ => .inr v
  left_inv := by rintro (v | v) <;> rfl
  right_inv := by rintro ⟨v | v, _⟩ <;> rfl

theorem old_charge (v : G.V) : (H.term he hw).charge (.inl v) = G.arity v + (u : ℝ) := by
  change (H.route.net.arity (.inl v) : ℝ) + u = _
  rw [Routes.old_arity]

theorem core_max {B : ℝ} (hB : 0 ≤ B) (hcore : ∀ v : H.Mobile, G.arity v.val ≤ B)
    (hties : ∀ v w : H.Frozen, G.ties v.val w.val ≤ B) (v : (H.freeze he).Core) :
    (H.term he hw).charge v.val ≤ 2 * B + u := by
  obtain ⟨v|v, hv⟩ := v
  · rw [old_charge]
    have := hcore ⟨v, hv⟩
    change (G.arity v : ℝ) ≤ B at this
    linarith
  · have hh : (H.route.net.arity (.inr v) : ℝ) ≤ 2 * B := by
      by_cases h : H.fixed v.1
      · obtain ⟨w, hw⟩ := H.frozen_relay v h
        have hb : (G.ties v.1 w : ℝ) ≤ B := by
          by_cases ht : H.fixed w
          · exact hties ⟨v.1, h⟩ ⟨w, ht⟩
          · exact (Nat.cast_le.mpr (G.ties_le _ w)).trans (hcore ⟨w, ht⟩)
        exact (show (H.route.net.arity (.inr v) : ℝ) ≤ 2 * (G.ties v.1 w : ℝ) by exact_mod_cast hw).trans
          (by gcongr)
      · exact (show (H.route.net.arity (.inr v) : ℝ) ≤ 2 * (G.arity v.1 : ℝ) by
          exact_mod_cast H.relay_le v).trans (mul_le_mul_of_nonneg_left (hcore ⟨v.1, h⟩) (by norm_num))
    exact add_le_add_left hh _

theorem core_sum :
    (∑ v : (H.freeze he).Core, (H.term he hw).charge v.val) =
      (∑ v : H.Mobile, ((G.arity v.val : ℝ) + u)) +
        4 * (d + 1) * (∑ e, (G.width e : ℝ)) + Fintype.card (Relay G.V d) * (u : ℝ) := by
  rw [← (H.coreEquiv he).sum_comp, Fintype.sum_sum_type]
  change (∑ v : H.Mobile, (H.term he hw).charge (.inl v.val)) +
    (∑ v : Relay G.V d, ((H.route.net.arity (.inr v) : ℝ) + u)) = _
  have ht : (∑ v, (H.route.net.arity (.inr v) : ℝ)) = 4 * (d + 1) * (∑ e, (G.width e : ℝ)) := by
    exact_mod_cast H.total
  simp only [Routes.old_arity, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht, add_assoc]

theorem frozen_sum (f : ℝ → ℝ) :
    (∑ v : (H.freeze he).Fixed, f ((H.term he hw).charge v.val)) =
      ∑ v : H.Frozen, f (G.arity v.val + (u : ℝ)) := by
  rw [← (H.fixedEquiv he).sum_comp]
  exact sum_congr rfl (fun v _ => congrArg f (old_charge H he hw v.val))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

/-!
# Padding before routing

Round each bundle once. Routing afterwards preserves divisibility,
including when several bundles share a tree edge. The rounding cost is
bounded in terms of the number of incident bundles.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

variable {F V I : Type} {a b : Wire}

namespace Bundled
variable (G : Bundled F a b) (u : ℕ)

private def paddedCode (e : G.E) : G.state e ↪ (Fin (Diagram.padWidth u (G.width e)) → Bool) where
  toFun s i := if h : i.val < G.width e then G.code e s ⟨i.val, h⟩ else false
  inj' x y h := by
    apply (G.code e).injective
    funext i
    simpa using congrFun h (Fin.castLE (Diagram.le_padWidth u (G.width e)) i)

abbrev pad : Bundled F a b :=
  { G with width := fun e => Diagram.padWidth u (G.width e), code := G.paddedCode u }

theorem eval_pad [Field F] : (G.pad u).eval = G.eval := rfl

theorem divisible_pad (hu : 0 < u) (e : G.E) : u ∣ (G.pad u).width e :=
  Diagram.dvd_padWidth hu _

def degree (v : G.V) :=
  (∑ e, if G.src e = v then 1 else 0) + (∑ e, if G.dst e = v then 1 else 0)

private theorem round_le (p q : G.E → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ e, p e → q e) :
    (∑ e, if p e then Diagram.padWidth u (G.width e) else 0) ≤
      (∑ e, if p e then G.width e else 0) + u * ∑ e, if q e then 1 else 0 := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases he : p e
  · simpa [he, h e he] using Diagram.padWidth_le u (G.width e)
  · simp [he]

theorem arity_pad (v : G.V) : (G.pad u).arity v ≤ G.arity v + u * G.degree v := by
  have hs := G.round_le u (fun e => G.src e = v) _ (fun _ h => h)
  have ht := G.round_le u (fun e => G.dst e = v) _ (fun _ h => h)
  simp only [arity, pad, degree, mul_add]
  omega

theorem ties_pad (v w : G.V) : (G.pad u).ties v w ≤ G.ties v w + u * G.degree v := by
  have hs := G.round_le u (fun e => G.src e = v ∧ G.dst e = w) (fun e => G.src e = v)
    (fun _ h => h.1)
  have ht := G.round_le u (fun e => G.dst e = v ∧ G.src e = w) (fun e => G.dst e = v)
    (fun _ h => h.1)
  simp only [ties, pad, degree, mul_add]
  omega

theorem total_pad : ∑ e, (G.pad u).width e ≤ (∑ e, G.width e) + Fintype.card G.E * u := by
  simpa [sum_add_distrib] using sum_le_sum (fun e (_ : e ∈ univ) => Diagram.padWidth_le u (G.width e))

end Bundled

namespace Fanout
variable {G : Bundled F a b} {d : ℕ} {T : Trie V d}

abbrev pad (H : Fanout G T I) (u : ℕ) : Fanout (G.pad u) T I :=
  ⟨H.site, H.one, H.near, H.group⟩

variable [Field F] [Fintype V] {h u : ℕ} (H : Fanout G T (Packing.Cell h))

abbrev finish (he : H.exterior) (hu : 0 < u) : Rounds.LocalTerm F a b h u :=
  (H.pad u).term he (G.divisible_pad u hu)

theorem eval_finish (he : H.exterior) (hu : 0 < u) : (H.finish he hu).diagram.eval = G.eval :=
  ((H.pad u).eval_term he _).trans (G.eval_pad u)

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! Pre-routing estimates and the final common power of the scale. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Classical Finset Rounds Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {c d h D T R g : ℕ} {W : ℝ}
  {G : Bundled F a b} {S : Trie V (c * d)} (H : Fanout G S (Cell h))

def exponent (c ℓ : ℕ) := 64 * (c + ℓ + 1) ^ 2

/-- All charges before routing and rounding. Only direct contacts between
frozen stations need a bound beyond the individual core arities. -/
structure Caps (P : Input F a b h D T R g W) (ℓ : ℕ) : Prop where
  cells : Fintype.card V ≤ D ^ c * Fintype.card P.V
  size : ((Fintype.card G.V : ℝ) + Fintype.card G.E) * T ≤ (D : ℝ) ^ c * W
  degree : ∀ v, G.degree v ≤ D ^ c
  frozenCount : (Fintype.card H.Frozen : ℝ) * D * T ≤ c * W
  frozenMax : ∀ v : H.Frozen, (G.arity v.val : ℝ) ≤ c * (D : ℝ) * T
  frozenSquare : (∑ v : H.Frozen, (G.arity v.val : ℝ) ^ 2) ≤ c * W * T
  coreMax : ∀ v : H.Mobile, (G.arity v.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2)
  ties : ∀ v w : H.Frozen, (G.ties v.val w.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2)
  coreSum : (∑ v : H.Mobile, (G.arity v.val : ℝ)) ≤ c * W * (1 + (d : ℝ))
  edges : (∑ e, (G.width e : ℝ)) ≤ c * W * (1 + (d : ℝ))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

/-! # Counting incidences and bundle widths -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Bundled
open Classical Finset

variable {F V E : Type} {a b : Wire}

private theorem push_total [Fintype V] [Fintype E] (f : E → V) (w : E → ℕ) :
    (∑ v, ∑ e, if f e = v then w e else 0) = ∑ e, w e := by
  rw [sum_comm]
  simp

variable (G : Bundled F a b)

theorem degree_total : ∑ v, G.degree v = 2 * Fintype.card G.E := by
  unfold degree
  rw [sum_add_distrib, push_total, push_total]
  simp [two_mul]

theorem arity_total : ∑ v, G.arity v = wd a + wd b + 2 * ∑ e, G.width e := by
  unfold arity
  simp only [Fintype.card_subtype, card_filter, sum_add_distrib, push_total, sum_const, card_univ,
    card_slots, smul_eq_mul, mul_one]
  ring

/-- Counting the arities just at source hubs covers all wires. -/
theorem width_le_source [Fintype V] (f : V → G.V) (h : ∀ e, G.src e ∈ Set.range f) :
    ∑ e, G.width e ≤ ∑ v, G.arity (f v) := by
  choose j hj using h
  rw [← push_total j G.width]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ∑ e, if G.src e = f v then G.width e else 0 := by
      apply sum_le_sum
      intro e _
      by_cases he : j e = v
      · rw [← hj e, he, if_pos rfl, if_pos rfl]
      · rw [if_neg he]; exact Nat.zero_le _
    _ ≤ G.arity (f v) := by unfold arity; omega

theorem count_le_source [Fintype V] (f : V → G.V) (h : ∀ e, G.src e ∈ Set.range f) :
    Fintype.card G.E ≤ ∑ v, G.degree (f v) := by
  choose j hj using h
  rw [show Fintype.card G.E = ∑ _ : G.E, 1 by simp, ← push_total j (fun _ => 1)]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ∑ e, if G.src e = f v then 1 else 0 := by
      apply sum_le_sum
      intro e _
      by_cases he : j e = v
      · rw [← hj e, he, if_pos rfl, if_pos rfl]
      · rw [if_neg he]; exact Nat.zero_le _
    _ ≤ G.degree (f v) := Nat.le_add_right _ _

theorem sum_mobile (p : G.V → Prop) [DecidablePred p] (hl : ∀ i, ¬ p (G.left i))
    (hr : ∀ i, ¬ p (G.right i)) : ∑ v : {v // p v}, G.arity v.val ≤ 2 * ∑ e, G.width e := by
  let cost (v : G.V) := (∑ e, if G.src e = v then G.width e else 0) +
    (∑ e, if G.dst e = v then G.width e else 0)
  have he (v : {v // p v}) : G.arity v.val = cost v.val := by
    have h₁ (i) : G.left i ≠ v.val := fun h => hl i (h.symm ▸ v.property)
    have h₂ (i) : G.right i ≠ v.val := fun h => hr i (h.symm ▸ v.property)
    simp [arity, cost, h₁, h₂]
  simp_rw [he]
  calc
    _ = ∑ v ∈ univ.filter p, cost v := (sum_subtype _ (by simp) cost).symm
    _ ≤ ∑ v, cost v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [show (∑ v, cost v) = _ from sum_add_distrib, push_total, push_total, two_mul]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Bundled
end

/-! # Loads of station legs and seams after splitting into chunks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical Packing Real

def proxy (M r e : ℕ) := 4 * sqrt ((M : ℝ) * r * e) + M

theorem proxy_nonneg (M r e : ℕ) : 0 ≤ proxy M r e := by unfold proxy; positivity

theorem chunk_le {M e : ℕ} (r : ℕ) (s : Chunk.Shape M e) (j : Fin M) :
    Chunk.width r (s.val j).val * sqrt M ≤ proxy M r e := by
  have h : (s.val j).val ≤ e := Nat.le_of_lt_succ (s.val j).isLt
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by have := j.isLt; omega)
  have hm : sqrt (M : ℝ) ≤ M := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc
    _ ≤ (4 * sqrt ((r : ℝ) * e) + 1) * sqrt M := by
      gcongr
      refine (Chunk.width_le _ _).trans ?_
      gcongr
    _ ≤ _ := by
      unfold proxy
      rw [mul_assoc (M : ℝ), sqrt_mul (by positivity : (0 : ℝ) ≤ M)]
      linarith

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ) {a b : Wire}

def seamWidth (_ : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ) (e : E) :=
  proxy M r (d e)

def legWidth (i : Place C) := proxy M r (item C i).a + proxy M t (item C i).b

omit [Field F] [Fintype E] [Fintype V] in
theorem legWidth_nonneg (i : Place C) : 0 ≤ legWidth C i :=
  add_nonneg (proxy_nonneg ..) (proxy_nonneg ..)

namespace Backdrop

variable {C d} (B : Backdrop C a b) (p : Profile C d) (P : ℕ)

abbrev emitted := (B.emit p P p.widths).net

def chamberLoad (d : E → ℕ) (v : V) :=
  push B.src (seamWidth C d) v + push B.dst (seamWidth C d) v +
    push Sigma.fst (legWidth C) v

theorem chamberA (v : V) (j : Fin M) :
    (B.emitted p P).arity (.inr (.inl (v, j))) =
      (∑ e, if B.src e = v then p.widths.seam (e, j) else 0) +
      (∑ e, if B.dst e = v then p.widths.seam (e, j) else 0) +
      ∑ i, if i.1 = v then p.widths.leg (.inl (i, j)) else 0 := by
  rw [Attach.right_arity]
  simp [Bundled.arity, chambers, seamEnd, socket, Grid.map, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

theorem chamberB (v : V) (j : Fin M) :
    (B.emitted p P).arity (.inr (.inr (v, j))) =
      ∑ i, if i.1 = v then p.widths.leg (.inr (i, j)) else 0 := by
  rw [Attach.right_arity]
  simp [Bundled.arity, chambers, seamEnd, socket, Grid.map, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

theorem station (v : B.base.V) :
    (B.emitted p P).arity (.inl v) = B.base.arity v +
      ∑ i, if B.owner i = v then
        (∑ j, p.widths.leg (.inl (i, j))) + (∑ j, p.widths.leg (.inr (i, j))) else 0 := by
  rw [Attach.left_arity]
  simp only [arm, Grid.point, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : B.owner i = v <;> simp [h]

private theorem push_est {Y Z : Type} [Fintype Y] (loc : Y → Z) (v : Z) (w : Y → ℕ)
    (cost : Y → ℝ) (x : ℝ) (hw : ∀ i, w i * x ≤ cost i) :
    (∑ i, if loc i = v then w i else 0 : ℕ) * x ≤ push loc cost v := by
  rw [Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : loc i = v <;> simp [h, hw i]

theorem station_le (v : B.base.V) : ((B.emitted p P).arity (.inl v) : ℝ) ≤
    B.base.arity v + push B.owner (legWidth C) v := by
  rw [station, Nat.cast_add]
  gcongr
  rw [← mul_one (↑(∑ i, if B.owner i = v then
    (∑ j, p.widths.leg (.inl (i, j))) + (∑ j, p.widths.leg (.inr (i, j))) else 0) : ℝ)]
  apply push_est
  intro i
  rw [mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  exact add_le_add (Chunk.total_width r (p.1 (.inr i))) (Chunk.total_width t (p.2 i))

theorem chamber_le (s : Grid M V) :
    (B.emitted p P).arity (.inr s) * sqrt M ≤ B.chamberLoad d (Grid.point s) := by
  have h (v : V) (j : Fin M) (f : E → V) :=
    push_est f v (fun e => p.widths.seam (e, j)) (seamWidth C d) (sqrt M)
      (fun e => chunk_le r (p.1 (.inl e)) j)
  rcases s with ⟨v, j⟩ | ⟨v, j⟩
  · rw [chamberA, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
    refine add_le_add (add_le_add (h v j B.src) (h v j B.dst)) ?_
    apply push_est
    intro i
    exact (chunk_le r (p.1 (.inr i)) j).trans (le_add_of_nonneg_right (proxy_nonneg ..))
  · rw [chamberB]
    have hn (f : E → V) := push_nonneg f (seamWidth C d) (fun _ => proxy_nonneg ..) v
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (hn B.src) (hn B.dst)))
    apply push_est
    intro i
    exact (chunk_le t (p.2 i) j).trans (le_add_of_nonneg_left (proxy_nonneg ..))

theorem emitted_width :
    (∑ e, ((B.emitted p P).width e : ℝ)) ≤
      (∑ e, (B.base.width e : ℝ)) + (∑ e, seamWidth C d e) + ∑ i, legWidth C i := by
  simp only [emitted, Attach.net, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  rw [← sum_add_distrib, ← add_assoc]
  refine add_le_add (add_le_add le_rfl (sum_le_sum ?_)) (sum_le_sum ?_)
  · exact fun e _ => Chunk.total_width r (p.1 (.inl e))
  · exact fun i _ => add_le_add (Chunk.total_width r (p.1 (.inr i))) (Chunk.total_width t (p.2 i))

theorem emitted_total : (∑ v, ((B.emitted p P).arity v : ℝ)) ≤
    (∑ v, (B.base.arity v : ℝ)) + 2 * ((∑ e, seamWidth C d e) + ∑ i, legWidth C i) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum, Bundled.arity_total, Bundled.arity_total]
  push_cast
  linarith only [B.emitted_width p P]

end Backdrop
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-!
# Host slots for a sphere expansion

Within each occupied cell reserve slots for stations of either status,
two ordinary hubs, and the two forms in each chunk. The larger host is
independent of the profile or the active station list.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {h D T R g : ℕ} {W : ℝ} (P : Input F a b h D T R g W)

/-- Shared across the independent block occurrences of a host. -/
structure Steering {V : Type} (adj : V → Finset V) (n : ℕ) where
  rank : V → V → Fin (n + 1)
  inject : ∀ v, Set.InjOn (rank v) (insert v (adj v) : Finset V)

def Steering.any {V : Type} (adj : V → Finset V) (n : ℕ) (h : ∀ v, (adj v).card ≤ n) :
    Steering adj n := by
  let f (v : V) : ↥(insert v (adj v)) ↪ Fin (n + 1) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact (card_insert_le ..).trans (Nat.add_le_add_right (h v) 1)))
  refine ⟨fun v w => if h : w ∈ insert v (adj v) then f v ⟨w, h⟩ else 0, ?_⟩
  intro v x hx y hy he
  change x ∈ insert v (adj v) at hx
  change y ∈ insert v (adj v) at hy
  simp only [dif_pos hx, dif_pos hy] at he
  exact congrArg Subtype.val ((f v).injective he)

/-- The seam contacts respect the input blocks. -/
structure Geo (k : ℕ) where
  site : V ↪ P.V × Cell h
  near : ∀ e, let p := site (S.src e); let q := site (S.dst e)
    p.2 = q.2 ∧ (q.1 = p.1 ∨ q.1 ∈ P.adj p.1)
  count : ∀ v, (C v).stations.length ≤ D ^ k
  chunks : M ≤ D ^ k
  degree : g ≤ D ^ k
  frozen : Place C → Prop
  left : ∀ i, frozen (S.left i)
  right : ∀ i, frozen (S.right i)
  steer : Steering P.adj (D ^ k) := Steering.any _ _ (fun i => (P.degree i).trans degree)

abbrev Position := S.Vertex ⊕ Grid M V

def home : S.Position → V
  | .inl (.inl i) => i.1
  | .inl (.inr (.inl v)) | .inl (.inr (.inr v)) => v
  | .inr s => Grid.point s

abbrev Slot (M D k : ℕ) := (Bool × Fin (D ^ k)) ⊕ (Bool ⊕ (Fin M ⊕ Fin M))

def frozenSlot {M D k : ℕ} : Slot M D k → Prop
  | .inl i => i.1 = true
  | .inr _ => False

def radius (k : ℕ) := 8 * (k + 1)

namespace Geo

variable {S P} {k : ℕ} (G : S.Geo P k)

def slot : S.Position → Slot M D k
  | .inl (.inl i) => .inl (decide (G.frozen i), Fin.castLE (G.count i.1) i.2)
  | .inl (.inr (.inl _)) => .inr (.inl false)
  | .inl (.inr (.inr _)) => .inr (.inl true)
  | .inr (.inl p) => .inr (.inr (.inl p.2))
  | .inr (.inr p) => .inr (.inr (.inr p.2))

def place (x : S.Position) : (P.V × Slot M D k) × Cell h :=
  (((G.site (S.home x)).1, G.slot x), (G.site (S.home x)).2)

theorem one : Function.Injective G.place := by
  intro x y h
  have he : S.home x = S.home y := G.site.injective (congrArg (fun p => (p.1.1, p.2)) h)
  have hf : G.slot x = G.slot y := congrArg (fun p => p.1.2) h
  rcases x with ((⟨v, i⟩ | v | v) | (⟨v, i⟩ | ⟨v, i⟩)) <;>
    rcases y with ((⟨u, j⟩ | u | u) | (⟨u, j⟩ | ⟨u, j⟩))
  all_goals simp only [slot, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hf
  all_goals change v = u at he
  all_goals subst u
  · have : i = j := Fin.ext (congrArg (fun x : Fin (D ^ k) => x.val) hf.2)
    rw [this]
  · rfl
  · rfl
  · rw [hf]
  · rw [hf]

def neighbors (_ : S.Geo P k) (p : P.V × Slot M D k) :=
  insert p.1 (P.adj p.1) ×ˢ (univ : Finset (Slot M D k))

theorem symmetric (x y : P.V × Slot M D k) (h : x ∈ G.neighbors y) : y ∈ G.neighbors x := by
  simp only [neighbors, mem_product, mem_univ, and_true, mem_insert] at h ⊢
  exact h.imp Eq.symm (P.sym _ _)

include G in
theorem slot_count (hD : 4 ≤ D) : Fintype.card (Slot M D k) ≤ 6 * D ^ k := by
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  have := G.chunks
  have : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  omega

theorem polynomial (hD : 4 ≤ D) (k : ℕ) : 64 * (D ^ k) ^ 3 ≤ D ^ radius k := by
  calc
    _ ≤ D ^ 3 * (D ^ k) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 3)
    _ = D ^ (3 + k * 3) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold radius; omega)

include G in
theorem host_count (hD : 4 ≤ D) :
    Fintype.card (P.V × Slot M D k) ≤ D ^ radius k * Fintype.card P.V := by
  rw [Fintype.card_prod, mul_comm]
  apply Nat.mul_le_mul_right
  exact ((G.slot_count hD).trans (Nat.mul_le_mul (by decide : 6 ≤ 64) (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans
    (polynomial hD k)

theorem neighbor_count (hD : 4 ≤ D) (v : P.V × Slot M D k) :
    (G.neighbors v).card ≤ D ^ radius k := by
  rw [neighbors, card_product, card_univ]
  have h₁ := (card_insert_le v.1 (P.adj v.1)).trans (Nat.add_le_add_right ((P.degree _).trans G.degree) 1)
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (D ^ k + 1) * (6 * D ^ k) := Nat.mul_le_mul h₁ (G.slot_count hD)
    _ ≤ 64 * (D ^ k) ^ 3 := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)]
    _ ≤ _ := polynomial hD k

variable {d : ℕ} (hD : D = 2 ^ d) (hD' : 4 ≤ D)

def steeringCode (hc : M ≤ D ^ k) : Fin (D ^ k + 1) × Slot M D k ↪ Address (radius k * d) := by
  apply binaryCode
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  rw [mul_comm (radius k), pow_mul, ←hD]
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (D ^ k + 1) * (6 * D ^ k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 64 * (D ^ k) ^ 3 := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)]
    _ ≤ _ := polynomial hD' k

abbrev tree : Trie (P.V × Slot M D k) (radius k * d) where
  near := G.neighbors
  symm := G.symmetric
  frozen v := frozenSlot v.2
  code v w := steeringCode hD hD' G.chunks (G.steer.rank v.1 w.1, w.2)
  inject v x hx y hy he := by
    obtain ⟨he, hs⟩ := Prod.mk.inj ((steeringCode hD hD' G.chunks).injective he)
    exact Prod.ext (G.steer.inject _ (mem_product.mp hx).1 (mem_product.mp hy).1 he) hs

variable [Field F] [Fintype E] [Fintype V] [Fintype K] {e : E → ℕ} (p : Profile C e) (L : ℕ)

private theorem contacts (i : (S.backdrop.emitted p L).E) :
    let s := G.place ((S.backdrop.emitted p L).src i)
    let t := G.place ((S.backdrop.emitted p L).dst i)
    s.2 = t.2 ∧ (t.1.1 = s.1.1 ∨ t.1.1 ∈ P.adj s.1.1) := by
  rcases i with ⟨i, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact G.near j.val
  · exact ⟨rfl, .inl rfl⟩
  · exact G.near i
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

abbrev layout : Fanout (S.backdrop.emitted p L) (G.tree hD hD') (Cell h) where
  site := G.place
  one := G.one
  group i := (G.contacts p L i).1
  near i := mem_product.mpr ⟨mem_insert.mpr (G.contacts p L i).2, mem_univ _⟩

theorem fixed_item (i : Place C) :
    (G.layout hD hD' p L).fixed (.inl (.inl i)) ↔ G.frozen i := by
  change decide (G.frozen i) = true ↔ _
  simp

theorem external : (G.layout hD hD' p L).exterior :=
  ⟨fun i => (G.fixed_item hD hD' p L _).mpr (G.left i),
    fun i => (G.fixed_item hD hD' p L _).mpr (G.right i)⟩

def frozenEquiv : {i // G.frozen i} ≃ (G.layout hD hD' p L).Frozen where
  toFun i := ⟨.inl (.inl i.val), (G.fixed_item hD hD' p L _).mpr i.property⟩
  invFun
    | ⟨.inl (.inl i), hi⟩ => ⟨i, (G.fixed_item hD hD' p L _).mp hi⟩
    | ⟨.inl (.inr (.inl _)), hi⟩ | ⟨.inl (.inr (.inr _)), hi⟩
    | ⟨.inr (.inl _), hi⟩ | ⟨.inr (.inr _), hi⟩ => False.elim hi
  left_inv _ := rfl
  right_inv := by
    rintro ⟨((i | v | v) | (v|v)), hi⟩
    · rfl
    all_goals exact False.elim hi

end Geo
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

section
/-! # Scale inequalities for the common routing host -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Finset

variable {c d D T u ℓ C : ℕ}

theorem exponent_bounds (hC : exponent c ℓ ≤ C) :
    3 * c + ℓ + 2 ≤ C ∧ 8 * (c + 1) ^ 2 ≤ C := by
  unfold exponent at hC
  constructor <;> nlinarith [Nat.zero_le (c * ℓ)]

theorem host_bound (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hC : exponent c ℓ ≤ C) :
    (1 + (c * d + 1) * 2 ^ (c * d)) * D ^ c ≤ D ^ C ∧ (c * d + 1) * 2 ^ (c * d) ≤ (D ^ c) ^ 2 ∧
      max 3 (2 ^ (c * d)) ≤ D ^ C := by
  have hc := (exponent_bounds hC).1
  have he : 2 ^ (c * d) = D ^ c := by rw [hD, ← pow_mul, mul_comm c]
  have hp : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hq : c * d + 1 ≤ D ^ c := by rw [← he]; exact Nat.lt_two_pow_self
  have hr : (c * d + 1) * 2 ^ (c * d) ≤ (D ^ c) ^ 2 := by rw [he, pow_two]; gcongr
  have h := Nat.pow_le_pow_right (by omega : 0 < D) (show 3 * c + 1 ≤ C by omega)
  refine ⟨?_, hr, max_le ?_ ?_⟩
  · refine le_trans ?_ h
    rw [pow_succ, mul_comm 3 c, pow_mul D c 3]
    calc
      _ ≤ (1 + (D ^ c) ^ 2) * D ^ c := by gcongr
      _ ≤ (D ^ c) ^ 3 * 2 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (D ^ c)]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · exact (show 3 ≤ D by omega).trans (Nat.le_self_pow (by omega) _)
  · rw [he]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem padding_budget (hD : 4 ≤ D) (hC : exponent c ℓ ≤ C) (hs : u * D ^ C ≤ T) :
    (u : ℝ) * ((D : ℝ) ^ c) ^ 3 ≤ T ∧
      ((u : ℝ) * ((D : ℝ) ^ c + 1)) * (4 * (D : ℝ) ^ ℓ) ≤ T := by
  have hc := (exponent_bounds hC).1
  have hp : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hb (n) (hn : n ≤ C) : u * D ^ n ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hn)).trans hs
  have h₁ := hb (c * 3) (by omega)
  rw [pow_mul] at h₁
  have h₂ : u * (D ^ c + 1) * (4 * D ^ ℓ) ≤ T := calc
    _ ≤ u * (D ^ c * 2) * (4 * D ^ ℓ) := by gcongr; omega
    _ = u * D ^ c * D ^ ℓ * 8 := by ring
    _ ≤ u * D ^ c * D ^ ℓ * D ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = u * D ^ (c + ℓ + 2) := by simp [pow_add, mul_assoc]
    _ ≤ T := hb _ (by omega)
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

/-!
# Concentration after binary routing

The square budget covers frozen charges. A logarithmic routing depth
multiplies the total core width; rounding every bundle and charging
unused slots consume only the allowed polynomial padding margin.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Classical Finset Rounds Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {c d h D T R g u C ℓ : ℕ} {W : ℝ}
  {G : Bundled F a b} {S : Trie V (c * d)} (H : Fanout G S (Cell h))
  (P : Input F a b h D T R g W)

omit [Field F] in
private theorem charge_pad (h : H.Caps P ℓ) (u : ℕ) (v : G.V) :
    ((G.pad u).arity v : ℝ) + u ≤ G.arity v + (u : ℝ) * ((D : ℝ) ^ c + 1) := by
  have hh : (G.pad u).arity v ≤ G.arity v + u * D ^ c :=
    (G.arity_pad u v).trans (by gcongr; exact h.degree v)
  have ht : ((G.pad u).arity v : ℝ) ≤ G.arity v + u * (D : ℝ) ^ c := by exact_mod_cast hh
  linarith

omit [Field F] in
private theorem size_pad (h : H.Caps P ℓ) (hD : 4 ≤ D) (hC : exponent c ℓ ≤ C)
    (hs : u * D ^ C ≤ T) :
    ((Fintype.card G.V : ℝ) + Fintype.card G.E) * u * ((D : ℝ) ^ c) ^ 2 ≤ W := by
  have hp : 0 < (D : ℝ) ^ c := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = ((Fintype.card G.V : ℝ) + Fintype.card G.E) * (u * ((D : ℝ) ^ c) ^ 3) := by ring
    _ ≤ ((Fintype.card G.V : ℝ) + Fintype.card G.E) * T := by
      gcongr
      exact (padding_budget hD hC hs).1
    _ ≤ _ := h.size.trans_eq (mul_comm _ _)

private theorem sum_finish (hcap : H.Caps P ℓ) (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hc : 1 ≤ c)
    (hC : exponent c ℓ ≤ C) (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior) :
    (∑ v : (H.finish he hu).freeze.Core, (H.finish he hu).charge v.val) ≤ C * W * (1 + (d : ℝ)) ^ 2 := by
  let p := (D : ℝ) ^ c
  have hp : 1 ≤ p := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))
  have ht := H.size_pad P hcap hD' hC hs
  have hW : 0 ≤ W := le_trans (by positivity) ht
  have hv : (Fintype.card G.V : ℝ) * u * p ^ 2 ≤ W := le_trans (by gcongr; simp) ht
  have hj : (Fintype.card G.E : ℝ) * u ≤ W := calc
    _ ≤ (Fintype.card G.E : ℝ) * u * p ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
    _ ≤ _ := le_trans (by gcongr; simp) ht
  have hrelay : (Fintype.card (Relay G.V (c * d)) : ℝ) * u ≤ W := by
    have hh : Fintype.card (Relay G.V (c * d)) ≤ Fintype.card G.V * (D ^ c) ^ 2 := by
      simp only [Relay, Address, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      exact Nat.mul_le_mul_left _ (host_bound hD hD' hC).2.1
    calc
      _ ≤ (Fintype.card G.V : ℝ) * p ^ 2 * u := by gcongr; unfold p; exact_mod_cast hh
      _ = (Fintype.card G.V : ℝ) * u * p ^ 2 := by ring
      _ ≤ _ := hv
  have hold : (∑ v : H.Mobile, (((G.pad u).arity v.val : ℝ) + u)) ≤
      c * W * (1 + (d : ℝ)) + 2 * W := by
    have hb : (Fintype.card H.Mobile : ℝ) ≤ Fintype.card G.V :=
      Nat.cast_le.mpr (Fintype.card_subtype_le _)
    calc
      _ ≤ ∑ v : H.Mobile, ((G.arity v.val : ℝ) + u * (p + 1)) :=
        sum_le_sum fun v _ => H.charge_pad P hcap u v.val
      _ = (∑ v : H.Mobile, (G.arity v.val : ℝ)) + Fintype.card H.Mobile * (u * (p + 1)) := by
        simp [sum_add_distrib]
      _ ≤ c * W * (1 + (d : ℝ)) + Fintype.card G.V * (u * (2 * p ^ 2)) := by
        gcongr
        · exact hcap.coreSum
        · nlinarith only [hp]
      _ ≤ _ := by linarith only [hv]
  have hsum : (∑ e, ((G.pad u).width e : ℝ)) ≤ c * W * (1 + (d : ℝ)) + W := by
    have hb := G.total_pad u
    have hh : (∑ e, ((G.pad u).width e : ℝ)) ≤ (∑ e, (G.width e : ℝ)) + Fintype.card G.E * (u : ℝ) := by
      exact_mod_cast hb
    exact hh.trans (add_le_add hcap.edges hj)
  have hh := (H.pad u).core_sum he (G.divisible_pad u hu)
  refine hh.trans_le ?_
  push_cast
  calc
    _ ≤ (c * W * (1 + (d : ℝ)) + 2 * W) + 4 * (c * d + 1) * (c * W * (1 + d) + W) + W := by
      exact add_le_add (add_le_add hold (mul_le_mul_of_nonneg_left hsum (by positivity))) hrelay
    _ ≤ 8 * ((c : ℝ) + 1) ^ 2 * W * (1 + d) ^ 2 := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    _ ≤ _ := by gcongr; exact_mod_cast (exponent_bounds hC).2

private theorem max_finish (hcap : H.Caps P ℓ) (hD : 4 ≤ D)
    (hC : exponent c ℓ ≤ C) (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior)
    (v : (H.finish he hu).freeze.Core) :
    (H.finish he hu).charge v.val * (D : ℝ) ^ ℓ ≤ T := by
  let B := (T : ℝ) / (D : ℝ) ^ (ℓ + 2)
  let p := (D : ℝ) ^ c
  have hh := (H.pad u).core_max he (G.divisible_pad u hu) (B := B + u * p)
    (by unfold B p; positivity) (by
      intro w
      exact (show ((G.pad u).arity w.val : ℝ) ≤ G.arity w.val + (u : ℝ) * p by
        have := H.charge_pad P hcap u w.val
        unfold p; linarith).trans (add_le_add_left (hcap.coreMax w) _)) (by
      intro w w'
      have h₁ := (G.ties_pad u w.val w'.val).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left u (hcap.degree w.val)) _)
      exact (show ((G.pad u).ties w.val w'.val : ℝ) ≤ G.ties w.val w'.val + (u : ℝ) * p by
        unfold p; exact_mod_cast h₁).trans (add_le_add_left (hcap.ties w w') _)) v
  have hD' : 4 ≤ (D : ℝ) := by exact_mod_cast hD
  have h₁ : B * (D : ℝ) ^ ℓ ≤ T / 4 := by
    have h : B * (D : ℝ) ^ ℓ = T / (D : ℝ) ^ 2 := by
      unfold B
      rw [pow_add]
      field_simp
    rw [h]
    gcongr
    nlinarith
  have h₂ : (u : ℝ) * (p + 1) * (4 * (D : ℝ) ^ ℓ) ≤ T := (padding_budget hD hC hs).2
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  linarith only [h₁, h₂, show 0 ≤ (u : ℝ) * (D : ℝ) ^ ℓ by positivity]

theorem concentrated (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hc : 1 ≤ c) (hC : exponent c ℓ ≤ C)
    (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior) (hcap : H.Caps P ℓ) :
    Concentrated P (H.finish he hu) C d ℓ := by
  have hC₄ : 4 * c ≤ C := by have := (exponent_bounds hC).2; nlinarith
  have hCc : c ≤ C := by omega
  have hW : 0 ≤ W := le_trans (by positivity) (H.size_pad P hcap hD' hC hs)
  have hscale : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hp : (u : ℝ) * ((D : ℝ) ^ c + 1) ≤ T := by
    refine (le_mul_of_one_le_right (by positivity) ?_).trans (padding_budget hD' hC hs).2
    have : 1 ≤ (D : ℝ) ^ ℓ := one_le_pow₀ hscale
    linarith
  have charge (v : G.V) : ((G.pad u).arity v : ℝ) + u ≤ G.arity v + (T : ℝ) :=
    (H.charge_pad P hcap u v).trans (add_le_add_right hp _)
  have host := host_bound hD hD' hC
  let H' := H.pad u
  have hw := G.divisible_pad u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, H.max_finish P hcap hD' hC hu hs he,
    H.sum_finish P hcap hD hD' hc hC hu hs he⟩
  · change Fintype.card (Node V (c * d)) ≤ _
    rw [node_count]
    calc
      _ ≤ (1 + (c * d + 1) * 2 ^ (c * d)) * (D ^ c * Fintype.card P.V) := Nat.mul_le_mul_left _ hcap.cells
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ host.1
  · intro v
    exact (S.core_degree v).trans (by omega)
  · intro v
    exact (S.degree v).trans host.2.2
  · rw [← Fintype.card_congr (H'.fixedEquiv he)]
    exact hcap.frozenCount.trans (by gcongr)
  · intro v
    obtain ⟨w, rfl⟩ := (H'.fixedEquiv he).surjective v
    change (H'.term he hw).charge (.inl w.val) ≤ _
    rw [H'.old_charge he hw]
    calc
      _ ≤ G.arity w.val + (T : ℝ) := charge w.val
      _ ≤ (c : ℝ) * D * T + D * T := add_le_add (hcap.frozenMax w)
        (le_mul_of_one_le_left (by positivity) hscale)
      _ = ((c : ℝ) + 1) * D * T := by ring
      _ ≤ _ := by gcongr; exact_mod_cast (show c + 1 ≤ C by omega)
  · refine (H'.frozen_sum he hw (fun t => t ^ 2)).trans_le ?_
    have hsum : (Fintype.card H.Frozen : ℝ) * T ≤ c * W := calc
      _ ≤ Fintype.card H.Frozen * (D : ℝ) * T := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hscale
      _ ≤ _ := hcap.frozenCount
    calc
      _ ≤ ∑ v : H.Frozen, (2 * (G.arity v.val : ℝ) ^ 2 + 2 * (T : ℝ) ^ 2) := by
        apply sum_le_sum
        intro v _
        have hb := pow_le_pow_left₀ (by positivity) (charge v.val) 2
        nlinarith only [hb, sq_nonneg ((G.arity v.val : ℝ) - T)]
      _ = 2 * (∑ v : H.Frozen, (G.arity v.val : ℝ) ^ 2) + 2 * (Fintype.card H.Frozen * T) * T := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ 4 * (c : ℝ) * W * T := by
        linarith only [hcap.frozenSquare, mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg T)]
      _ ≤ _ := by gcongr; exact_mod_cast hC₄

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end


