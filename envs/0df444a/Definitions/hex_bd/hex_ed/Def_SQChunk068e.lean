-- Prove2me | Definitions.hex_bd.hex_ed.Def_SQChunk068e
-- name    : SQChunk068e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:07:55.904991+00:00
-- url     : https://prove2.me/theorems/bded696a-d375-5728-beed-47202ee19ad8
-- title:
--   SQChunk068e
-- statement:
--   SQChunk068e is a chunk in the squareexp development, the 068 successor importing the published Def_SQChunk067e module together with two Mathlib modules. It develops the next stage of the sphere surface exponent argument, including the history, stage and reachability estimates for the motion.

import Definitions.hex_1d.hex_f3.Def_SQChunk067e
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Order.History -/

/-!
# Finite keys for the motion history

A cell's private selector has its original name. Each new ordinary
residue wire is numbered by the previous stack length.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
open Finset Surface

abbrev Key (V : Type) (ns : List ℕ) := V ⊕ Fin ns.length

namespace Key
variable {V : Type}

def name (ns : List ℕ) : Key V ns ↪ V ⊕ ℕ :=
  (Function.Embedding.refl _).sumMap ⟨Fin.val, Fin.val_injective⟩

theorem available (ns : List ℕ) (i : Key V ns) : Surface.available ns.length (name ns i) := by
  cases i with
  | inl _ => exact trivial
  | inr i => exact i.isLt

theorem exists_name (ns : List ℕ) (i : V ⊕ ℕ) (hi : Surface.available ns.length i) :
    ∃ j, name ns j = i := by
  cases i with
  | inl i => exact ⟨.inl i, rfl⟩
  | inr i => exact ⟨.inr ⟨i, hi⟩, rfl⟩

def filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) : Finset (Key V ns) :=
  univ.filter fun i => name ns i ∈ s

@[simp] theorem mem_filter [Fintype V] {ns : List ℕ} {s : Finset (V ⊕ ℕ)} {i : Key V ns} :
    i ∈ filter ns s ↔ name ns i ∈ s := by simp [filter]

theorem card_filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) :
    (filter ns s).card ≤ s.card := by
  rw [← card_map (name ns)]
  apply card_le_card
  rintro _ he
  obtain ⟨i, hi, rfl⟩ := mem_map.mp he
  exact mem_filter.mp hi

def order : (ns : List ℕ) → Fin ns.length → ℕ
  | [] => Fin.elim0
  | n :: ns => Fin.snoc (order ns) n

theorem order_mem (ns : List ℕ) (i : Fin ns.length) : order ns i ∈ ns := by
  induction ns with
  | nil => exact i.elim0
  | cons n ns ih =>
    induction i using Fin.lastCases with
    | last => simp [order]
    | cast i => simp [order, ih i]

def alphabet (Y : Alphabet V) (t : ℕ) (ns : List ℕ) : Alphabet (Key V ns) where
  state := Sum.elim Y.state fun j => Level t (order ns j)
  fs := Sum.rec Y.fs (fun j => inferInstanceAs (Fintype (Level t (order ns j))))
  width := Sum.elim Y.width fun j => Chunk.width t (order ns j)
  code := Sum.rec Y.code (fun j => binaryCode (Level t (order ns j)) _ (Chunk.card_le t (order ns j)))

@[simp] theorem width_inl (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (v : V) :
    (alphabet Y t ns).width (.inl v) = Y.width v := rfl

@[simp] theorem width_inr (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (j : Fin ns.length) :
    (alphabet Y t ns).width (.inr j) = Chunk.width t (order ns j) := rfl

theorem width_le (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (J : ℝ)
    (original : ∀ v, (Y.width v : ℝ) ≤ J)
    (residue : ∀ b ∈ ns, (Chunk.width t b : ℝ) ≤ J) (i : Key V ns) :
    ((alphabet Y t ns).width i : ℝ) ≤ J := by
  cases i with
  | inl v => exact original v
  | inr j => exact residue _ (order_mem ns j)

end Key
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! # Identifying the motion stack with independently named ordinary wires -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
open Surface
open scoped Classical

variable {V X F : Type} {t : ℕ}

abbrev Values (t : ℕ) (ns : List ℕ) := ∀ i : Fin ns.length, Level t (order ns i)

def cut (n : ℕ) (ns : List ℕ) : Values t (n::ns) ≃ Values t ns × Level t n :=
  (Fin.snocEquiv (fun i => Level t (order (n::ns) i))).symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.piCongrRight fun i => Equiv.cast (by simp [order])).prodCongr
      (Equiv.cast (by simp [order]))))

def nest (x : X) : (ns : List ℕ) → Values t ns → Stack X t ns
  | [], _ => x
  | n::ns, z => (nest x ns (cut n ns z).1, (cut n ns z).2)

private theorem trace_nest [Field F] (x : X) (ns : List ℕ) (f : Stack X t ns → F) :
    traceStack t x ns f = ∑ z, f (nest x ns z) := by
  induction ns with
  | nil => simp [traceStack, nest, Values]
  | cons n ns ih =>
    rw [traceStack, ih, ← (cut (t := t) n ns).symm.sum_comp, Fintype.sum_prod_type]
    simp only [nest, Equiv.apply_symm_apply]

private theorem observe_nest (keys : V → X → X → Prop) (x y : X) (ns : List ℕ)
    (u : V ⊕ ℕ) (z z' : Values t ns)
    (orig : ∀ i, u = .inl i → keys i x y)
    (fresh : ∀ i : Fin ns.length, u = .inr i.val → z i = z' i) :
    Stage.Observe keys ns u (nest x ns z) (nest y ns z') := by
  induction ns with
  | nil => cases u with
    | inl i => exact orig i rfl
    | inr _ => exact trivial
  | cons n ns ih =>
    refine ⟨ih _ _ ?_, ?_⟩
    · intro i hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) i.castSucc) ≃ _)
        (fresh i.castSucc hi)
    · intro hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) (Fin.last ns.length)) ≃ _)
        (fresh (Fin.last ns.length) hi)

private theorem base_nest (x : X) (ns : List ℕ) (z : Values t ns) :
    Stage.base ns (nest x ns z) = x := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih _

variable (Y : Alphabet V) (t : ℕ) (ns : List ℕ)

def old (z : (alphabet Y t ns).State) : Y.State := fun i => z (.inl i)

/-- Fill the original parameters and unwind the numbered residue states
into the order in which the motion procedure produced them. -/
def stack (init : Y.State → X) (z : (alphabet Y t ns).State) : Stack X t ns :=
  nest (init (old Y t ns z)) ns (fun i => z (.inr i))

@[simp] theorem base_stack (init : Y.State → X) (z : (alphabet Y t ns).State) :
    Stage.base ns (stack Y t ns init z) = init (old Y t ns z) := base_nest _ _ _

theorem observe_stack (keys : V → X → X → Prop) (init init' : Y.State → X)
    (old_keys : ∀ v x y, x v = y v → keys v (init x) (init' y))
    (z z' : (alphabet Y t ns).State) (k : Key V ns) (hz : z k = z' k) :
    Stage.Observe keys ns (name ns k) (stack Y t ns init z) (stack Y t ns init' z') := by
  refine observe_nest _ _ _ _ _ _ _ ?_ ?_
  · intro i hi
    have he : k = .inl i := (name ns).injective hi
    subst k
    exact old_keys i _ _ hz
  · intro i hi
    have he : k = .inr i := (name ns).injective hi
    subst k
    exact hz

theorem sum_stack [Field F] [Fintype V] (init : Y.State → X) (f : Stack X t ns → F) :
    (∑ z, f (stack Y t ns init z)) = ∑ x : Y.State, traceStack t (init x) ns f := by
  let e : (alphabet Y t ns).State ≃ Y.State × Values t ns :=
    Equiv.sumPiEquivProdPi (alphabet Y t ns).state
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_nest]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

/-! # From terminal stages to ordinary shared values -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
open Surface Finset
open scoped Classical

variable {V E T F X : Type} {r t M : ℕ}

/-- Input data for the ordinary network before choosing a chunk layout. -/
structure Source (Y : Alphabet V) (a b : Wire) (S : Stage F r t T V E X) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (S.scene.cell v).ports → src j.1 = v ∨ dst j.1 = v
  tracks : Tracks src dst S.footprint S.hidden.length
  left : slots a → Place S.scene.cell
  right : slots b → Place S.scene.cell
  init : Val a → Val b → Y.State → X
  keys : V → X → X → Prop
  ext : T → X → X → Prop
  controls : S.Controls keys ext
  original : ∀ i x y z x' y' z', z i = z' i → keys i (init x y z) (init x' y' z')
  exterior : ∀ i j, (item S.scene.cell i).label.name = some j → ∀ x y z x' y' z',
    (∀ k, left k = i → bits a x k = bits a x' k) →
    (∀ k, right k = i → bits b y k = bits b y' k) → ext j (init x y z) (init x' y' z')

variable {Y : Alphabet V} {a b : Wire} [Fintype V]
  (S : Stage F (M * r) (M * t) T V E X) (A : Source Y a b S)

/-- Read only ordinary wires belonging to the station's footprint. -/
def share : Sharing S.scene.cell a b (alphabet Y (M * t) S.hidden) where
  src := A.src
  dst := A.dst
  meets := A.meets
  seen v := filter S.hidden (S.footprint v)
  reads i := filter S.hidden (item S.scene.cell i).label.reads
  within i _ h := mem_filter.mpr
    ((A.controls i.1 _ (List.get_mem _ i.2)).within (mem_filter.mp h))
  present k := by
    obtain ⟨v, hv⟩ := (A.tracks.present _).mpr (available S.hidden k)
    exact ⟨v, mem_filter.mpr hv⟩
  connected k v w hv hw := by
    simp only [mem_filter]
    exact A.tracks.connected _ _ _ (mem_filter.mp hv) (mem_filter.mp hw)
  left := A.left
  right := A.right
  param x y := stack Y (M * t) S.hidden (A.init x y)
  locality i x y z x' y' z' hx hy hz := by
    have ctrl := A.controls i.1 _ (List.get_mem _ i.2)
    apply ctrl.respects
    · intro j hj
      have hav := (A.tracks.present j).mp ⟨_, ctrl.within hj⟩
      obtain ⟨k, rfl⟩ := exists_name S.hidden j hav
      exact observe_stack Y (M * t) S.hidden A.keys _ _
        (fun v a b => A.original v x y a x' y' b) z z' k (hz k (mem_filter.mpr hj))
    · intro j hj
      rw [base_stack, base_stack]
      exact A.exterior i j hj _ _ _ _ _ _ hx hy

/-- Contracting the ordinary network sums all private keys and
residual wires, each with multiplicity one. -/
theorem eval_share [Field F] [Fintype E] (P : ℕ) (x : Val a) (y : Val b) :
    let B := (share S A).backdrop
    (∑ z : (share S A).State, (∏ v, B.base.station v x y z) * S.scene.value P (B.param x y z)) =
      ∑ i : Y.State, S.value P (A.init x y i) := by
  refine ((share S A).eval x y (S.scene.value P)).trans ?_
  refine Eq.trans ?_ (sum_stack Y (M * t) S.hidden (A.init x y) (S.scene.value P))
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

/-! # Local operands of the emitted tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)

abbrev Line (S : Sharing C a b Y) := S.Edge ⊕ (E × Fin M) ⊕ Layout.Grid M (Place C)
abbrev Vertex (S : Sharing C a b Y) := S.Vertex ⊕ Layout.Grid M V

def keyTag (k : K) : Y.state k ↪ Signal M r t :=
  (L.tag k).trans ⟨.key, fun _ _ h => Signal.key.inj h⟩

def frontTag (e : ℕ) : Level r e ↪ Signal M r t :=
  ⟨fun x => .front x.val, fun _ _ h => Subtype.ext (Signal.front.inj h)⟩

def backTag (e : ℕ) : Level t e ↪ Signal M r t :=
  ⟨fun x => .back x.val, fun _ _ h => Subtype.ext (Signal.back.inj h)⟩

def tagAt : (i : Line S) → (S.backdrop.emitted p P).state i ↪ Signal M r t
  | .inl e => L.keyTag e.1
  | .inr (.inl _) | .inr (.inr (.inl _)) => frontTag _
  | .inr (.inr (.inr _)) => backTag _

def program : Vertex S → Program F (Signal M r t)
  | .inl (.inl i) => load (L.label i)
  | .inl (.inr (.inl _)) => checkPairs
  | .inl (.inr (.inr _)) => fun _ _ _ => 1
  | .inr (.inl (v, _)) => chamber Signal.first ((firstList C v).map (firstPoint C P))
  | .inr (.inr (v, _)) => chamber Signal.second ((secondList C v).map (secondPoint C))

def reader (i : Place C) (j : {k // k ∈ L.reads i}) : Line S :=
  .inl ⟨j.val, .inr (.inr ⟨i, L.seen i j.val j.property⟩)⟩

def front (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inl (i, j)))
def back (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inr (i, j)))

def first (j : Fin M) : Marked C → Line S
  | .inl i => .inr (.inl (i.1, j))
  | .inr i => front i j

def operands : Vertex S → List (Line S)
  | .inl (.inl i) => (L.reads i).attach.map (L.reader i) ++ List.ofFn (front i) ++ List.ofFn (back i)
  | .inl (.inr (.inl v)) => (hubReads S v).map .inl
  | .inl (.inr (.inr _)) => []
  | .inr (.inl (v, j)) => (firstList C v).map (first j)
  | .inr (.inr (v, j)) => (secondList C v).map (fun i => back i j)

theorem incident (v : Vertex S) : ∀ i ∈ L.operands v,
    (S.backdrop.emitted p P).src i = v ∨ (S.backdrop.emitted p P).dst i = v := by
  rcases v with ((i|v|v) | (⟨v, j⟩|⟨v, j⟩))
  · simp only [operands, List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff]
    exact ⟨⟨fun _ _ => .inr rfl, fun _ => .inl rfl⟩, fun _ => .inl rfl⟩
  · simp only [operands, List.forall_mem_map]
    exact fun i hi => (hub_meets S v i hi).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · simp [operands]
  · simp only [operands, firstList, secondList, List.forall_mem_map, List.forall_mem_append]
    refine ⟨fun _ _ => .inr rfl, fun k hk => ?_⟩
    let f (v : V) : Vertex S := .inr (.inl (v, j))
    exact (S.meets v k hk).imp (congrArg f) (congrArg f)
  · simp only [operands, secondList, List.forall_mem_map]
    exact fun _ _ => .inr rfl

variable (z : (S.backdrop.emitted p P).State)

private def value (j : Line S) := L.tagAt p P j (z j)

private def ordinary : S.State := fun i => z (.inl i)

private def links : p.Legs := fun i => z (.inr (.inr i))

private def seam : p.Seams := fun i => z (.inr (.inl i))

private def args (i : Place C) : Args M r t :=
  ((L.reads i).map (fun k => L.tag k (S.localState i (ordinary p P z) k)),
    fun j => ((links p P z) (.inl (i, j))).val, fun j => ((links p P z) (.inr (i, j))).val)

private theorem operands_item (i : Place C) :
    (L.operands (.inl (.inl i))).map (L.value p P z) = symbols (L.args p P z i) := by
  simp only [operands, symbols, args, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Sharing.localState, dif_pos (L.seen i k.val k.property)]
  rfl

private theorem insert_eq (i : Place C) (x : Val a) (y : Val b) :
    p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i =
      load (L.label i) ((L.left.ports i).map (bits a x)) ((L.right.ports i).map (bits b y))
        (symbols (L.args p P z i)) := by
  rw [load_symbols]
  exact L.run i x y (S.localState i (ordinary p P z))
    (p.joinA (p.first (seam p P z) (links p P z)) (.inr i)) (p.joinB (p.second (links p P z)) i)

abbrev script : Script (S.backdrop.emitted p P) (Signal M r t) where
  left := (L.left.lift (V ⊕ V)).lift (Layout.Grid M V)
  right := (L.right.lift (V ⊕ V)).lift (Layout.Grid M V)
  tag := L.tagAt p P
  program := L.program P
  reads := L.operands
  incident := L.incident p P
  run := by
    rintro ((i|v|v)|(⟨v, j⟩|⟨v, j⟩)) x y z
    · have he : (S.backdrop.emitted p P).station (.inl (.inl i)) x y z =
          p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i := by
        simp [Sharing.checks]
        rfl
      rw [he, L.insert_eq]
      exact congrArg (load (L.label i) _ _) (L.operands_item p P z i).symm
    · have he : (S.backdrop.emitted p P).station (.inl (.inr (.inl v))) x y z =
          if S.checks (.inr (.inl v)) (ordinary p P z) then 1 else 0 := by
        simp
        rfl
      rw [he]
      change _ = checkPairs [] [] (((hubReads S v).map Sum.inl).map (L.value p P z))
      rw [List.map_map]
      exact (hub_eval S v L.keyTag (ordinary p P z) [] []).symm
    · change (S.backdrop.emitted p P).station (.inl (.inr (.inr v))) x y z = 1
      simp [Sharing.checks]
    · change p.form P (seam p P z) (links p P z) (.inl (v, j)) =
        chamber Signal.first ((firstList C v).map (firstPoint C P)) [] []
          (((firstList C v).map (first j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      simp only [Profile.form]
      congr 1
      funext h
      cases h <;> rfl
    · change p.form P (seam p P z) (links p P z) (.inr (v, j)) =
        chamber Signal.second ((secondList C v).map (secondPoint C)) [] []
          (((secondList C v).map (fun i => back i j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
end

/-!
# One physical dictionary for all emitted configurations

The operations use the input book, the two families of marked sphere
forms, and equality. The decoders depend only on the supplied ordinary
alphabet or one chunk energy, and on the unpadded width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Finset Classical Surface.Stage OAI.LinearAlgebra.MatrixExponent.Sphere.Layout OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage.Layout

variable {F : Type} [Field F] [Fintype F] {M r t : ℕ}

def operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    Finset (Program F (Signal M r t)) :=
  (book.image load) ∪ {checkPairs, fun _ _ _ => 1} ∪
    ((strings univ k).image (chamber Signal.first)) ∪
      ((strings univ k).image (chamber Signal.second))

def frontDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le r e)) (Rules.frontTag e)

def backDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le t e)) (Rules.backTag e)

def signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N : ℕ) :
    Finset (Decoder (Signal M r t)) :=
  (codes.image (Decoder.map Signal.key)) ∪ ((range (N + 1)).image (frontDecode M r t)) ∪
    ((range (N + 1)).image (backDecode M r t))

def paddedSignals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :=
  ((range (N + 1)) ×ˢ signals r codes N).image fun i => Decoder.pad u i.1 i.2

def dictionary (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t))))
    (k N u : ℕ) : Finset (Table F) :=
  menu (operations book k) (paddedSignals r codes N u) k N

theorem count_operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    (operations book k).card ≤ book.card + 2 + 2 * (Fintype.card F + 1) ^ k := by
  unfold operations
  have hh := card_strings (univ : Finset F) k
  simp only [card_univ] at hh
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  exact (card_insert_le _ _).trans_eq (by rw [card_singleton])

theorem count_signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :
    (paddedSignals r codes N u).card ≤ (N + 1) * (codes.card + 2 * (N + 1)) := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  unfold signals
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq (card_range _)))
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans_eq (card_range _)))

private theorem polynomial (B N k A S H : ℕ) (hB : 4 ≤ B)
    (hN : N + 2 ≤ B) (hA : A ≤ B) (hS : S ≤ B) (hH : H + 1 ≤ B) :
    ((N + 1) * (N + 2) ^ k) ^ 2 * (A + 2 + 2 * (H + 1) ^ k) * ((2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1) ^ k) ^ 2 ≤
      B ^ ((k + 12) ^ 3) := by
  have hb : 0 < B := by omega
  have he : 1 ≤ B ^ k := Nat.one_le_pow _ _ hb
  have hk : k ≤ B ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₁ : (N + 1) * (N + 2) ^ k ≤ B ^ (k + 1) := by rw [pow_succ']; gcongr; omega
  have h₂ : A + 2 + 2 * (H + 1) ^ k ≤ B ^ (k + 2) := by
    have := Nat.pow_le_pow_left hH k
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (B ^ k) (show 4 * B ≤ B ^ 2 by nlinarith)]
  have h₃ : (N + 1) * (S + 2 * (N + 1)) ≤ B ^ 3 := calc
    _ ≤ B * (B + 2 * B) := by gcongr <;> omega
    _ ≤ B ^ 3 := by nlinarith [Nat.mul_le_mul_right (B ^ 2) hB]
  have h₄ : 2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1 ≤ B ^ (k + 4) := calc
    _ ≤ 2 * B ^ k * B ^ 3 + 1 := by gcongr
    _ ≤ B ^ (k + 4) := by
      rw [pow_add]
      nlinarith [Nat.mul_le_mul_right (B ^ k * B ^ 3) hB, Nat.one_le_pow 3 B hb]
  calc
    _ ≤ (B ^ (k + 1)) ^ 2 * B ^ (k + 2) * ((B ^ (k + 4)) ^ k) ^ 2 := by gcongr
    _ = B ^ ((k + 1) * 2 + (k + 2) + (k + 4) * (k * 2)) := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hb (by nlinarith [Nat.zero_le (k ^ 3)])

theorem dictionary_count (book : Finset (Label F (M * r) (M * t)))
    (codes : Finset (Decoder (Symbol (M * t)))) (k N u : ℕ) :
    (dictionary book codes k N u).card ≤
      (N + 2 + Fintype.card F + book.card + codes.card) ^ ((k + 12) ^ 3) := by
  have hf : 1 < Fintype.card F := Fintype.one_lt_card
  refine (menu_count _ _ _ _).trans (le_trans ?_ (polynomial _ N k book.card codes.card
    (Fintype.card F) (by omega) (by omega) (by omega) (by omega) (by omega)))
  gcongr
  · exact count_operations _ _
  · exact count_signals _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! # Ordered tables preserve all host, placement and charge information -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order Finset Classical Packing Rounds

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hw : ∀ e, u ∣ G.width e) (D : Drawing H.route.net)

private abbrev drawnFreeze : Freeze D.diagram where
  frozen v := T.fixed (H.place v).1
  exterior i := by rw [D.exterior]; cases i with
    | inl i => exact he.1 i
    | inr i => exact he.2 i
  separate i := by rw [D.source, D.target]; exact T.separate (H.edges i.1).2

private abbrev drawnFrame : (drawnFreeze H he D).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := by rw [D.source, D.target]; exact (H.edges i.1).1
  edge i := mem_filter.mpr ⟨by rw [D.source, D.target]; exact (H.edges i.val.1).2, i.property⟩
  full i := by rw [D.source, D.target]; exact (H.edges i.1).2

abbrev drawn : LocalTerm F a b h u where
  V := Node V d
  diagram := D.diagram
  freeze := drawnFreeze H he D
  frame := drawnFrame H he D
  one := H.injective
  width v w := by
    have h := H.route.net.divisible v w u (fun e _ _ => hw e.1)
    convert h using 1
    refine @Fintype.card_congr _ _ ?_ ?_ ?_
    exact Equiv.subtypeEquivRight fun i => by rw [D.source, D.target]; rfl
  charge := (H.term he hw).charge
  cover v := by rw [D.arity]; exact le_add_of_nonneg_right (by positivity)
  floor := (H.term he hw).floor

theorem drawn_concentrated {n c K A R g ℓ : ℕ} {W : ℝ} (P : Input F a b h n A R g W)
    (hP : Concentrated P (H.term he hw) K c ℓ) : Concentrated P (H.drawn he hw D) K c ℓ :=
  ⟨hP.cells, hP.coreDegree, hP.fullDegree, hP.frozenCount, hP.frozenMax, hP.frozenSquare,
    hP.coreMax, hP.coreSum⟩

abbrev routed (s : Script G α) (u : ℕ) := (s.pad u).route (H.pad u).route

abbrev ordered (hu : 0 < u) (s : Script G α) : LocalTerm F a b h u :=
  (H.pad u).drawn he (G.divisible_pad u hu) (H.routed s u).drawing

theorem eval_ordered (hu : 0 < u) (s : Script G α) : (H.ordered he hu s).diagram.eval = G.eval :=
  (H.routed s u).eval.trans ((H.pad u).route.eval_net.trans (G.eval_pad u))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

/-! # Numerical hypotheses for emitting a terminal configuration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds
open SphereScale (Scales size budget q)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)
  (hk : allocation g ℓ ≤ k)

include s hk in
theorem slots_fit : SphereScale.probes ℓ D + D ^ 5 ≤ D ^ k ∧
    SphereScale.chunks ℓ D ≤ D ^ k ∧ g ≤ D ^ k := by
  have h := s.bound
  have hpos := s.Dpos
  have he : 8 * (ℓ + 32) + 10 ≤ k :=
    (Nat.add_le_add_right (Nat.le_add_left _ _) 10).trans hk
  have hx : 1600 * D ≤ D ^ 2 := by nlinarith
  have hn : SphereScale.probes ℓ D ≤ D ^ (2 + (ℓ + 32) * 8) := by
    rw [SphereScale.probes, size, q, pow_add D 2, pow_mul]
    exact Nat.mul_le_mul_right _ hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * D ^ (2 + (ℓ + 32) * 8) := by
        rw [two_mul]
        exact Nat.add_le_add hn (Nat.pow_le_pow_right hpos (by omega))
      _ ≤ D ^ (2 + (ℓ + 32) * 8 + 1) := by rw [pow_succ']; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
  · rw [SphereScale.chunks, q, ← pow_mul]
    exact Nat.pow_le_pow_right hpos (by omega)
  · exact (show g ≤ D by have := s.degree; omega).trans (Nat.le_self_pow (by omega) _)

include hr s hM in
omit [Field F] [Fintype K] in
theorem term_count (hroom : ∀ v, (C v).stations.length ≤ SphereScale.room ℓ D g) :
    Fintype.card (Profile C e) ≤ (SphereScale.depth ℓ D g L (m * B) + 1) ^
      (SphereScale.chunks ℓ D * (Fintype.card E + 2 * SphereScale.room ℓ D g * Fintype.card V)) := by
  let N := SphereScale.depth ℓ D g L (m * B)
  have he (i : E) : e i ≤ N := (hr.seamEnergy i).trans (by
    unfold N SphereScale.depth
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ s.pos))
  have h₁ (i : Place C) : (item C i).a ≤ N :=
    ((Nat.le_mul_of_pos_left _ s.pos).trans (Nat.le_add_right _ _)).trans (hr.energy i)
  have h₂ (i : Place C) : (item C i).b ≤ N := (Nat.le_add_left _ _).trans (hr.energy i)
  refine (card_profile C e N he h₁ h₂).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) ?_)
  have hc : Fintype.card (Place C) ≤ SphereScale.room ℓ D g * Fintype.card V := by
    rw [Fintype.card_sigma, mul_comm (SphereScale.room ℓ D g)]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) _ (fun v _ => hroom v)
  rw [← hM, mul_assoc]
  gcongr

include hr s ha hb hM hk

theorem budgets (d : ℕ) : G.Budgets d ℓ e := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hD := s.Dpos
  have hbig : 122 * budget g ≤ k ∧ 17 * (budget g) ^ 2 ≤ k ∧ 14 ≤ k := by
    unfold allocation at hk
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hk]
  have hk' : budget g ≤ k := by omega
  refine ⟨?_, ?_, ?_, hr.ordinary_small s, ?_, ?_, ?_, ?_, hr.chamber_load s ha hb hM, ?_⟩
  · refine le_trans ?_ hr.occupied
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD)
  · exact fun v => (hr.keys v).trans (Nat.pow_le_pow_right s.Dpos hbig.2.2)
  · exact fun v => ((hr.seams v).trans (show budget g ≤ D by have := s.large; omega)).trans
      (Nat.le_self_pow (by omega) _)
  · exact hr.collectors.trans (by gcongr)
  · intro i hi
    have hx : (S.exteriorLoad i : ℝ) ≤ budget g * (D : ℝ) * T := by exact_mod_cast hr.exterior i hi
    calc
      _ ≤ 11 * (budget g : ℝ) * D * T := by unfold stationLoad; linarith only [hx, hr.leg_le s ha hb hM i]
      _ ≤ _ := by gcongr; exact_mod_cast (show 11 * budget g ≤ k by omega)
  · refine (hr.frozen_square s ha hb hM).trans ?_
    gcongr
    exact_mod_cast hbig.1
  · exact fun i hi => (hr.residue_le s ha hb hM i hi).trans (room hD (by decide))
  · refine (hr.total_load s ha hb hM).trans ?_
    calc
      _ ≤ (k : ℝ) * W := by gcongr; exact_mod_cast hbig.2.1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end

/-! # Coverage of all vertices and decoders by the same dictionaries -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
open Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Surface.Stage

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)
  (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t)))) (k N : ℕ)

theorem signal_mem (h : ∀ i, L.signal i ∈ codes)
    (hd : ∀ i, d i ≤ N) (ha : ∀ i, (item C i).a ≤ N) (hb : ∀ i, (item C i).b ≤ N)
    (e : Line S) : (L.script p P).signal e ∈ signals r codes N := by
  have ma (j : ℕ) (hj : j ≤ N) : frontDecode M r t j ∈ signals r codes N :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))
  have mb (j : ℕ) (hj : j ≤ N) : backDecode M r t j ∈ signals r codes N :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))
  rcases e with e | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · change decode _ _ (Y.code e.1) (Signal.key ∘ L.tag e.1) ∈ _
    rw [decode_comp]
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h e.1)))
  · exact ma _ ((Nat.le_of_lt_succ ((p.1 (.inl i)).val j).isLt).trans (hd i))
  · exact ma _ ((Nat.le_of_lt_succ ((p.1 (.inr i)).val j).isLt).trans (ha i))
  · exact mb _ ((Nat.le_of_lt_succ ((p.2 i).val j).isLt).trans (hb i))

variable (hl : ∀ v, (C v).stations.length + (C v).ports.length ≤ k)
include hl

theorem program_mem [Fintype F] (h : ∀ i, L.label i ∈ book) (v : Vertex S) :
    (L.script p P).program v ∈ operations book k := by
  have hm (l : List F) (hn : l.length ≤ k) : l ∈ strings univ k :=
    mem_strings _ _ _ hn (fun _ _ => mem_univ _)
  rcases v with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h i))))
  · simp [operations, program]
  · simp [operations, program]
  · apply mem_union_left
    apply mem_union_right
    apply mem_image_of_mem
    apply hm
    simpa [firstList, secondList] using hl v
  · apply mem_union_right
    apply mem_image_of_mem
    apply hm
    simpa [secondList] using (Nat.le_add_right _ _).trans (hl v)

theorem reads_bound (h : ∀ i, (L.reads i).length + 2 * M ≤ k)
    (hg : ∀ v, 2 * (S.backdrop.emitted p P).degree v ≤ k) (v : Vertex S) :
    ((L.script p P).reads v).length ≤ k := by
  rcases v with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · simpa [operands, two_mul, add_assoc] using h i
  · have hh := hg (.inl (.inr (.inl v)))
    rw [Backdrop.base_degree] at hh
    have hle : 2 * S.base.degree (.inr (.inl v)) ≤ k := (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hh
    simpa [operands] using (length_hubReads S v).trans hle
  · simp [operands]
  · simpa [operands, firstList, secondList] using hl v
  · simpa [operands, secondList] using (Nat.le_add_right _ _).trans (hl v)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
end

/-! # The dictionary and port-order bounds survive routing and padding -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order Packing Rounds Classical Finset

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hu : 0 < u)

omit [Fintype V] [Field F] in
theorem source_arity (G : Bundled F a b) (e : G.E) : G.width e ≤ G.arity (G.src e) := by
  have h := single_le_sum (f := fun j => if G.src j = G.src e then G.width j else 0)
    (fun _ (_ : _ ∈ univ) => Nat.zero_le _) (mem_univ e)
  rw [if_pos rfl] at h
  unfold Bundled.arity
  omega

variable {D W₀ R g C z ℓ : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  (hc : Concentrated P (H.finish he hu) C z ℓ) (hD : 1 ≤ D) (hC : 1 ≤ C)

include hc hD hC in
theorem arity_max (v : Node G.V d) : (H.pad u).route.net.arity v ≤ C * D * W₀ := by
  have hl : ((H.pad u).route.net.arity v : ℝ) ≤ (H.finish he hu).charge v :=
    le_add_of_nonneg_right (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine hl.trans ?_
  by_cases hv : (H.finish he hu).freeze.frozen v
  · exact hc.frozenMax ⟨v, hv⟩
  · calc
      _ ≤ (H.finish he hu).charge v * (D : ℝ) ^ ℓ := le_mul_of_one_le_right
        ((Nat.cast_nonneg _).trans hl) (one_le_pow₀ (by exact_mod_cast hD))
      _ ≤ W₀ := hc.coreMax ⟨v, hv⟩
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos hC hD)

include hc hD hC in
theorem ordered_properties (s : Script G α) (k N K : ℕ)
    (ops : Finset (Program F α)) (signals : Finset (Decoder α))
    (h₀ : checkPairs ∈ ops) (hop : ∀ v, s.program v ∈ ops)
    (hs : ∀ e, s.signal e ∈ signals) (hr : ∀ v, (s.reads v).length ≤ k)
    (hk : ∀ v, G.degree v ≤ K) (hR : 4 * K ≤ k) (hN : C * D * W₀ ≤ N) :
    Concentrated P (H.ordered he hu s) C z ℓ ∧
      (H.ordered he hu s).diagram.PortOrder (k + 2) ∧
      ∀ v, (H.ordered he hu s).diagram.table v ∈ menu ops
        (((range (N + 1)) ×ˢ signals).image fun i => Decoder.pad u i.1 i.2) k N := by
  let q := H.routed s u
  have ha (v) := (H.arity_max he hu hc hD hC v).trans hN
  have hd (v) : (H.pad u).route.net.degree v ≤ 2 * K := (H.pad u).fan_degree hk v
  have hdeg (v) : (H.pad u).route.net.degree v ≤ k := (hd v).trans (by omega)
  refine ⟨(H.pad u).drawn_concentrated he _ _ P hc, q.drawing.order (fun v => Nat.add_le_add_right (hdeg v) 2), ?_⟩
  apply q.menu_mem _ _ _ _ _ _ ha hdeg
  · rintro (v|v)
    · simpa [q] using hr v
    · exact ((s.pad u).length_route (H.pad u).route v).trans (by have := hd (.inr v); omega)
  · rintro (v|v)
    · exact hop v
    · exact h₀
  · intro e
    have hh : G.width e.1 ≤ N := calc
      _ ≤ (G.pad u).width e.1 := Diagram.le_padWidth _ _
      _ ≤ (G.pad u).arity (G.src e.1) := source_arity (G.pad u) _
      _ = (H.pad u).route.net.arity (.inl (G.src e.1)) := (Routes.old_arity _ _).symm
      _ ≤ N := ha _
    exact mem_image.mpr ⟨(G.width e.1, s.signal e.1), mem_product.mpr ⟨mem_range.mpr (by omega), hs e.1⟩,
      (s.signal_pad u e.1).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Scalar.Term -/

/-! # Inserting a finite family of isolated scalar tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Packing
open scoped Classical

private def discard {V I : Type} (X : V ⊕ I → Type) (empty : ∀ i, X (.inr i) → False) :
    (Σ j, X j) ≃ Σ j, X (.inl j) where
  toFun
    | ⟨.inl v, p⟩ => ⟨v, p⟩
    | ⟨.inr i, p⟩ => (empty i p).elim
  invFun t := ⟨.inl t.1, t.2⟩
  left_inv := by
    rintro ⟨v|i, p⟩
    · rfl
    · exact (empty i p).elim
  right_inv _ := rfl

variable {F I : Type} [Fintype I] {x y : Wire} (G : Diagram F x y) (c : I → F)

abbrev scalarTable (v : F) : Table F := ⟨.unit, .unit, fun _ _ => v⟩

abbrev withScalars : Diagram F x y where
  V := G.V ⊕ I
  E := G.E
  table := Sum.elim G.table (scalarTable ∘ c)
  src := (discard (fun j => slots ((Sum.elim G.table (scalarTable ∘ c)) j).1) (fun _ => Empty.elim)).trans G.src
  dst := (discard (fun j => slots ((Sum.elim G.table (scalarTable ∘ c)) j).2.1) (fun _ => Empty.elim)).trans G.dst

theorem scalar_portEnd (i : slots x ⊕ slots y) : portEnd (G.withScalars c) i = .inl (portEnd G i) := by
  cases i <;> rfl

theorem scalar_source (i : G.E) : (G.withScalars c).source i = .inl (G.source i) := rfl
theorem scalar_target (i : G.E) : (G.withScalars c).target i = .inl (G.target i) := rfl

theorem eval_scalars [Field F] (a : Val x) (b : Val y) :
    (G.withScalars c).eval a b = (∏ i, c i) * G.eval a b := by
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∏ i : G.V ⊕ I, (G.withScalars c).vertex a b z i) = _
  rw [Fintype.prod_sum_type, mul_comm]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-!
# Counting terminal collectors

Each occupied cell starts with one extra vacuum collector. A new
collector can only be created by using a full movement allowance.
Charge its crossings to incidences at occupied cells.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ} [Fintype V] (s : Stage F r t T V E X)

theorem card_collectors :
    Fintype.card {i : Sphere.Layout.Place s.scene.cell //
      (Sphere.Layout.item s.scene.cell i).label.role = .collector} = s.collectors := by
  have eq (r : Role) : (if r = .collector then 1 else 0) = r.collected 1 := by
    cases r <;> simp [Role.collected]
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
  unfold collectors
  apply sum_congr rfl
  intro v _
  simp only [Sphere.Layout.item, tally]
  let l := (s.scene.cell v).stations
  let f := fun a : s.St => a.label.role.collected 1
  trans ∑ i : Fin l.length, f (l.get i)
  · exact sum_congr rfl fun i _ => eq _
  change _ = (l.map f).sum
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [←List.map_ofFn, List.ofFn_get]

theorem hits_le_visits [Fintype E] (src : E → V) (incident : ∀ e, e ∈ s.edges (src e)) :
    (∑ e, s.hits e) ≤ ∑ v, s.visits v := by
  rw [← sum_fiberwise univ src]
  apply sum_le_sum
  intro v _
  apply sum_le_sum_of_subset
  intro e he
  rw [← (mem_filter.mp he).2]
  exact incident e

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private SphereScale
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def collectorCount (c : P.Occupied) : ℕ :=
  1 + ∑ v ∈ P.grid.stations c, if ¬P.mobile v then 1 else 0

theorem plant_collector_cell (t : ℕ) (c : P.Occupied) :
    (P.plant p s).tally t (fun r _ => r.collected 1) c = P.collectorCount c := by
  let wt := fun v => if ¬P.mobile v then 1 else 0
  unfold Stage.tally collectorCount
  change ((Template.cells p P.tag s c).stations.map (fun u => u.label.role.collected 1)).sum =
    1 + ∑ v ∈ P.grid.stations c, wt v
  rw [Template.cells_stations, ←sum_coe_sort, ←(Grid.number P.grid.stationRank (P.grid.stations c)).sum_comp]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append, List.sum_ofFn]
  change 1 + ((∑ _ : Fin n, 0) + ∑ i, (P.tag (n := n) c (.inl (P.grid.label c i))).role.collected 1)
    = 1 + ∑ i, wt (P.grid.label c i)
  simp only [sum_const_zero, zero_add]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : P.mobile (P.grid.label c i) <;> simp [wt, tag, h, Role.collected]

theorem plant_collectors :
    (P.plant p s).collectors = Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} := by
  let wt := fun v => if ¬P.mobile v then 1 else 0
  have each c : (P.plant p s).tally 0 (fun r _ => r.collected 1) c =
      1 + ∑ v ∈ P.grid.stations c, wt v := P.plant_collector_cell p s 0 c
  unfold Stage.collectors
  simp only [each, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
  simp only [Grid.stations, sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, wt, sum_boole, Nat.cast_id, Fintype.card_subtype]

theorem final_count {ℓ : ℕ} (sc : Scales g ℓ D T m b d)
    {t : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) t)
    (visits : ∀ v, t.visits v ≤ budget g * D ^ 2) :
    (t.collectors : ℝ) * D * T ≤ budget g * W := by
  have total : D ^ 5 * t.expired ≤ ∑ v, t.visits v := by
    have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s _) rfl).2.2.2.1
    refine ht.trans (t.hits_le_visits (fun e => e.val.1) ?_)
    intro e
    rw [reach.edges_eq, Stage.edges, List.mem_toFinset]
    exact ((P.plant_layout p s sc.Rpos).incident _ e).mpr (Or.inl rfl)
  have hb : budget g * D ^ 2 ≤ D ^ 5 := calc
    _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by have := sc.large; omega)
    _ ≤ _ := by rw [←pow_succ']; exact Nat.pow_le_pow_right sc.Dpos (by decide)
  have exp : t.expired ≤ Fintype.card P.Occupied := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos sc.Dpos 5)
    apply total.trans
    simpa [mul_comm] using sum_le_sum (fun v (_ : v ∈ univ) => (visits v).trans hb)
  have cnt := reach.collectors
  rw [P.plant_collectors] at cnt
  have bnd : t.collectors ≤ 2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} := by omega
  have occ : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    simpa only [Occupied, Fintype.card_coe] using P.occupied
  calc
    _ ≤ (2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} : ℝ) * D * T := by
      gcongr
      exact_mod_cast bnd
    _ ≤ 3 * W := by linarith only [occ, P.immobile]
    _ ≤ budget g * W := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3 ≤ budget g by have := budget_large g; omega))
      (le_trans (by positivity) occ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Uniform room for the motion of planted stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m H U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def initialEnergy (D T b d n m H : ℕ) : ℝ :=
  reserve D b d n m H + m * (8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ))

theorem plant_room (hr : 0 < d * b) (hm : 0 < m) (hh : 0 < H) (M N : ℕ)
    (size : (2 * m * H * (100 * D + n + 1 + 2 * g) : ℕ) + initialEnergy D T b d n m H ≤ (2 * m * H * M : ℕ))
    (en : (1 + 4 * g : ℕ) * initialEnergy D T b d n m H ≤ N)
    {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (hz : (P.plant p s).Reach m (2 * g) H U z) : z.Room M N := by
  let S := P.plant p s
  let A := S.ledger m H
  let seam c := ∑ e ∈ S.edges c, A.seam e
  let total c := A.mobile c + A.collected c + seam c
  have ht c : (total c : ℝ) ≤ initialEnergy D T b d n m H := P.plant_local_energy p s hr H c
  apply hz.room hm hh (P.plant_layout p s hr).unique M N
  · intro c
    have pos : (S.scene.cell c).positions.length ≤ 100 * D + n + 1 + 2 * g := by
      rw [Cell.positions, List.length_append, List.length_map, List.length_map]
      exact Nat.add_le_add (P.plant_length p s c) ((P.plant_layout p s hr).degree c)
    have hs : (seam c : ℝ) ≤ initialEnergy D T b d n m H :=
      ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _)).trans (ht c)
    change (2 * m * H) * (S.scene.cell c).positions.length + seam c ≤ 2 * m * H * M
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    exact (add_le_add ((Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_left _ pos)) hs).trans size
  · intro c
    change A.cost (2 * g) c + (1 + 2 * (2 * g)) * (seam c) ≤ N
    calc
      _ ≤ (1 + 4 * g) * (total c) := by
        dsimp only [total, Ledger.cost]
        rw [show 2 * (2 * g) = 4 * g by omega, mul_add, mul_add]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) _
      _ ≤ N := by
        apply (Nat.cast_le (α := ℝ)).mp
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (ht c) (Nat.cast_nonneg _)).trans en

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# A separate bank of scalar stations

The new bank uses the input host and block indices. All new
stations are mobile, have no edges, and pay the unit floor charge.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u : ℕ} {W : ℝ}
    (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u) (c : P.Occupied → F)

local notation "G" => Q.diagram.withScalars c

def scalarPlace : Q.diagram.V ⊕ P.Occupied → (Q.V ⊕ P.V) × Cell h
  | .inl v => (.inl (Q.frame.place v).1, (Q.frame.place v).2)
  | .inr i => (.inr i.val.1, i.val.2)

private theorem scalar_one : Function.Injective (P.scalarPlace Q) := by
  rintro (a|a) (b|b) e
  · exact congrArg Sum.inl (Q.one (Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2))
  · cases (Prod.mk.inj e).1
  · cases (Prod.mk.inj e).1
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Sum.inr.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2))

abbrev scalarAdj (N : Q.V → Finset Q.V) : Q.V ⊕ P.V → Finset (Q.V ⊕ P.V) :=
  Sum.elim (fun v => (N v).map Function.Embedding.inl) (fun _ => ∅)

private theorem scalar_sym {N : Q.V → Finset Q.V} (hn : ∀ v w, w ∈ N v → v ∈ N w) :
    ∀ v w, w ∈ P.scalarAdj Q N v → v ∈ P.scalarAdj Q N w := by
  rintro (v|v) w hw
  · obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
    exact mem_map_of_mem _ (hn v z hz)
  · exact (notMem_empty w hw).elim

abbrev scalarFreeze : Freeze (G) where
  frozen := Sum.elim Q.freeze.frozen (fun _ => False)
  exterior i := by rw [Diagram.scalar_portEnd]; exact Q.freeze.exterior i
  separate i := Q.freeze.separate i

abbrev scalarFrame : (P.scalarFreeze Q c).Frame (Q.V ⊕ P.V) h where
  place := P.scalarPlace Q
  frozen := Sum.elim Q.frame.frozen (fun _ => False)
  keep v := by cases v with | inl v => exact Q.frame.keep v | inr _ => rfl
  N := P.scalarAdj Q Q.frame.N
  C := P.scalarAdj Q Q.frame.C
  ns := P.scalar_sym Q Q.frame.ns
  cs := P.scalar_sym Q Q.frame.cs
  sub v := by
    cases v with
    | inl v => exact map_subset_map.mpr (Q.frame.sub v)
    | inr _ => exact Subset.rfl
  group e := Q.frame.group e
  edge e := mem_map_of_mem _ (Q.frame.edge ⟨e.val, e.property⟩)
  full e := mem_map_of_mem _ (Q.frame.full e)

private theorem scalar_width (v w : (G).V) :
    u ∣ Fintype.card {e // (G).source e = v ∧ (G).target e = w} := by
  rcases v with v|v <;> rcases w with w|w <;>
    simp only [Fintype.card_subtype, Diagram.scalar_source, Diagram.scalar_target, Sum.inl.injEq,
      reduceCtorEq, false_and, and_false, filter_false, card_empty, dvd_zero]
  simpa only [Fintype.card_subtype] using Q.width v w

abbrev weighted : LocalTerm F x y h u where
  V := Q.V ⊕ P.V
  diagram := G
  freeze := P.scalarFreeze Q c
  frame := P.scalarFrame Q c
  one := P.scalar_one Q
  width v w := by simpa only [Fintype.card_eq_nat_card] using P.scalar_width Q c v w
  charge := Sum.elim Q.charge (fun _ => (u : ℝ))
  cover v := by
    cases v with
    | inl v => exact Q.cover v
    | inr _ => exact Nat.cast_le.mpr (Nat.zero_le _)
  floor v := by cases v with | inl v => exact Q.floor v | inr _ => rfl

theorem weighted_eval [Field F] (a : Val x) (b : Val y) :
    (P.weighted Q c).diagram.eval a b = (∏ v, c v) * Q.diagram.eval a b :=
  Q.diagram.eval_scalars c a b

theorem weighted_portEnd (i : slots x ⊕ slots y) :
    portEnd (P.weighted Q c).diagram i = .inl (portEnd Q.diagram i) :=
  Q.diagram.scalar_portEnd c i

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Concentration after incorporating the scalar weights

Each occupied cell pays the floor charge once. The input bound
on occupied cells covers these charges without a factor growing
with the number of blocks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C d ℓ : ℕ} {W : ℝ}
    (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u) (c : P.Occupied → F)

local notation "A" => P.weighted Q c

namespace Input

def scalarFixed : Q.freeze.Fixed ≃ (A).freeze.Fixed where
  toFun v := ⟨.inl v.val, v.property⟩
  invFun
    | ⟨.inl v, h⟩ => ⟨v, h⟩
    | ⟨.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨v|i, h⟩; rfl; exact False.elim h

def scalarCore : Q.freeze.Core ⊕ P.Occupied ≃ (A).freeze.Core where
  toFun
    | .inl v => ⟨.inl v.val, v.property⟩
    | .inr i => ⟨.inr i, fun h => h⟩
  invFun
    | ⟨.inl v, h⟩ => .inl ⟨v, h⟩
    | ⟨.inr i, _⟩ => .inr i
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_, _⟩ <;> rfl

theorem scalar_sum :
    (∑ v : (A).freeze.Core, (A).charge v.val) =
      (∑ v : Q.freeze.Core, Q.charge v.val) + Fintype.card P.Occupied * u := by
  rw [← (P.scalarCore Q c).sum_comp, Fintype.sum_sum_type]
  change (∑ v : Q.freeze.Core, Q.charge v.val) + (∑ _ : P.Occupied, (u : ℝ)) = _
  simp only [sum_const, card_univ, nsmul_eq_mul]

end Input

variable {P Q}

theorem Concentrated.weighted (hc : Concentrated P Q C d ℓ) (c : P.Occupied → F)
    (hD : 2 ≤ D) (hu : u * D ^ ℓ ≤ T) : Concentrated P (P.weighted Q c) (C + 2) d ℓ := by
  have hd : 0 < D := by omega
  have hw : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T) |>.trans P.occupied
  have he : D ^ C + 1 ≤ D ^ (C + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow : D ^ C ≤ D ^ (C + 2) := (Nat.le_add_right ..).trans he
  have hC : (C : ℝ) ≤ (C + 2 : ℕ) := Nat.cast_le.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (Q.V ⊕ P.V) ≤ _
    rw [Fintype.card_sum]
    calc
      _ ≤ D ^ C * Fintype.card P.V + Fintype.card P.V := Nat.add_le_add_right hc.cells _
      _ = (D ^ C + 1) * Fintype.card P.V := by rw [add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ he
  · rintro (v|v)
    · exact (card_map _).le.trans ((hc.coreDegree v).trans (by omega))
    · exact Nat.zero_le _
  · rintro (v|v)
    · exact (card_map _).le.trans ((hc.fullDegree v).trans hpow)
    · exact Nat.zero_le _
  · rw [← Fintype.card_congr (P.scalarFixed Q c)]
    exact hc.frozenCount.trans (mul_le_mul_of_nonneg_right hC hw)
  · intro i
    obtain ⟨v, rfl⟩ := (P.scalarFixed Q c).surjective i
    exact (hc.frozenMax v).trans (by gcongr)
  · rw [← (P.scalarFixed Q c).sum_comp]
    exact hc.frozenSquare.trans (by gcongr)
  · rintro ⟨v|j, hv⟩
    · exact hc.coreMax ⟨v, hv⟩
    · change (u : ℝ) * D ^ ℓ ≤ T
      exact_mod_cast hu
  · rw [P.scalar_sum]
    have hu' : u ≤ D * T := ((Nat.le_mul_of_pos_right _ (pow_pos hd _)).trans hu).trans
      (Nat.le_mul_of_pos_left _ hd)
    have cost : (Fintype.card P.Occupied : ℝ) * u ≤ W := calc
      _ ≤ (Fintype.card P.Occupied : ℝ) * (D * T) := mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
      _ ≤ _ := by simpa only [Input.Occupied, Fintype.card_coe, mul_assoc] using P.occupied
    refine (add_le_add hc.coreSum cost).trans ?_
    have hh : (1 : ℝ) ≤ (1 + (d : ℝ)) ^ 2 := one_le_pow₀ (by simp)
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hh hw, hw]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Concentration.Kits -/

/-! # Initial energy estimates at the chosen public and private scales -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
open Routing.Private

variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
private theorem constants (c : ℕ) :
    200 + 1600 * (c + 1) ≤ 2000 * (c + 1) ∧ 2000 * (c + 1) + 16 ≤ 10000000 * (c + 1) := by
  constructor <;> omega

include s

private theorem block_le : b ≤ m * size ℓ D := by
  rw [s.block]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right s.qpos (by decide))

theorem reserve_bound :
    Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      2000 * (energyConstant + 1) * D * m * energy ℓ D (d * b) := by
  let R := d * b
  let A := size ℓ D
  let H := R * A ^ 2
  have h₁ : m * R ≤ m * R * A := Nat.le_mul_of_pos_right _ s.apos
  have h₂ : d * (energyConstant * b ^ 2) ≤ energyConstant * m * R * A := calc
    _ = (energyConstant * R) * b := by unfold R; ring
    _ ≤ (energyConstant * R) * (m * A) := Nat.mul_le_mul_left _ s.block_le
    _ = _ := by ring
  unfold Input.reserve probes
  change 2 * m * H * (100 * D) + 1600 * D * A * (m * R + d * (energyConstant * b ^ 2)) ≤ _
  calc
    _ ≤ 2 * m * H * (100 * D) + 1600 * D * A * (m * R * A + energyConstant * m * R * A) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)) _
    _ = (200 + 1600 * (energyConstant + 1)) * (D * m * H) := by unfold H; ring
    _ ≤ (2000 * (energyConstant + 1)) * (D * m * H) := Nat.mul_le_mul_right (D * m * H)
      (constants energyConstant).1
    _ = _ := by change _ = 2000 * (energyConstant + 1) * D * m * H; ring

private theorem square_upper :
    (T : ℝ) ^ 2 ≤ 4 * (d * b : ℕ) * energy ℓ D (d * b) := by
  have ht : T ^ 2 ≤ 4 * (d * b) * energy ℓ D (d * b) := calc
    _ ≤ (2 * (d * b * size ℓ D)) ^ 2 := Nat.pow_le_pow_left s.upper _
    _ = _ := by unfold energy; ring
  exact_mod_cast ht

theorem initial_bound :
    (1 + 4 * g : ℕ) * Input.initialEnergy D T b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      (budget g * D ^ 2 * m * energy ℓ D (d * b) : ℕ) := by
  let H := energy ℓ D (d * b)
  have ht : 8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ) ≤ (1280000 * D ^ 2 * H : ℕ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ = (320000 * (D : ℝ) ^ 2) * T ^ 2 := by ring
      _ ≤ (320000 * (D : ℝ) ^ 2) * (4 * (d * b : ℕ) * H) :=
        mul_le_mul_of_nonneg_left s.square_upper (by positivity)
      _ = _ := by push_cast; ring
  let A := 2000 * (energyConstant + 1)
  have r : Input.reserve D b d (probes ℓ D) m H ≤ A * D ^ 2 * m * H :=
    s.reserve_bound.trans (by gcongr; exact Nat.le_self_pow (by decide) _)
  have hx : Input.initialEnergy D T b d (probes ℓ D) m H ≤
      (A * D ^ 2 * m * H + m * (1280000 * D ^ 2 * H) : ℕ) := by
    rw [Input.initialEnergy, Nat.cast_add, Nat.cast_mul m]
    exact add_le_add (Nat.cast_le.mpr r) (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
  rw [← Nat.cast_mul, Nat.cast_le]
  change _ ≤ budget g * D ^ 2 * m * H
  calc
    _ = (A + 1280000) * ((1 + 4 * g) * D ^ 2 * m * H) := by ring
    _ ≤ (10000000 * (energyConstant + 1)) * ((1 + 4 * g) * D ^ 2 * m * H) :=
      Nat.mul_le_mul_right _ (by unfold A; omega)
    _ = _ := by unfold budget; ring

theorem global_bound (N : ℕ) (W : ℝ) (hN : (N : ℝ) * D * T ≤ W) :
    (1 + 4 * g : ℕ) * (N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) +
      m * (8 * W * T / (d * b : ℕ))) ≤ budget g * (m : ℝ) * size ℓ D * W := by
  have hw : 0 ≤ W := le_trans (by positivity) hN
  let A := size ℓ D
  let Q := 2000 * (energyConstant + 1)
  have hr : Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤ Q * D * m * (T * A) :=
    s.reserve_bound.trans (Nat.mul_le_mul_left _ s.smallH)
  have hx : N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) ≤ (Q : ℝ) * m * A * W := calc
    _ ≤ (N : ℝ) * (Q * D * m * (T * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)
    _ = (Q : ℝ) * m * A * (N * D * T) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  have ht : 8 * W * T / (d * b : ℕ) ≤ 16 * W * A := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ ≤ 8 * W * (2 * (d * b * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.upper) (by positivity)
      _ = _ := by push_cast; ring
  apply (mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)))
    (Nat.cast_nonneg _)).trans
  have h : (1 + 4 * g) * (Q + 16) ≤ budget g := by
    rw [budget, mul_comm 10000000, mul_assoc]
    exact Nat.mul_le_mul_left (1 + 4 * g) (constants energyConstant).2
  calc
    _ = ((1 + 4 * g) * (Q + 16) : ℕ) * ((m : ℝ) * A * W) := by push_cast; ring
    _ ≤ (budget g : ℝ) * ((m : ℝ) * A * W) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
    _ = _ := by unfold A; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
end

section
/-! # Polynomial bounds for cell slots and ordinary key counts -/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Sphere.Layout.Sharing
variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
include s

theorem Scales.budget_le : budget g ≤ D := by have := s.large; omega

theorem Scales.hits_le : budget g * D ^ 2 ≤ D ^ 3 := calc
  _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ s.budget_le
  _ = _ := by ring

theorem Scales.room_le : room ℓ D g ≤ D ^ allocation g ℓ := by
  let a := size ℓ D
  have ha : 1 ≤ a := s.apos
  have hD := s.bound
  have hl : 100 * D + 2 * g + 1 ≤ 200 * D := by have := s.degree; omega
  have hD' : 1800 * D ≤ D ^ 2 := by nlinarith
  calc
    _ = (100 * D + 2 * g + 1) + 1600 * D * a + budget g * D ^ 2 := by unfold room slots probes a; ring
    _ ≤ 200 * D * a + 1600 * D * a + D ^ 3 * a := Nat.add_le_add
      (Nat.add_le_add_right (hl.trans (Nat.le_mul_of_pos_right _ ha)) _)
      (s.hits_le.trans (Nat.le_mul_of_pos_right _ ha))
    _ = (1800 * D + D ^ 3) * a := by ring
    _ ≤ D ^ 4 * a := by
      apply Nat.mul_le_mul_right
      have h₂ := hD'.trans (Nat.pow_le_pow_right s.Dpos (by decide : 2 ≤ 3))
      have h₃ := Nat.mul_le_mul_right (D ^ 3) (by omega : 2 ≤ D)
      rw [show D * D ^ 3 = D ^ 4 by ring] at h₃
      omega
    _ = D ^ (4 + (ℓ + 32) * 8) := by unfold a size q; rw [pow_add D 4, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.chunks_le : chunks ℓ D ≤ D ^ allocation g ℓ := by
  unfold chunks q
  rw [← pow_mul]
  exact Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.footprint_le :
    budget g * D ^ 2 * Sphere.Surface.Stage.loadLimit (D ^ 5) (budget g * D ^ 2) + 1 ≤ D ^ 14 := by
  have hd := s.bound
  have h₁ := Nat.le_self_pow (by decide : 5 ≠ 0) D
  have h₂ := Nat.le_self_pow (by decide : 3 ≠ 0) D
  have h₃ := Nat.le_self_pow (by decide : 8 ≠ 0) D
  have hp := s.hits_le
  unfold Sphere.Surface.Stage.loadLimit
  calc
    _ ≤ D ^ 3 * ((2 * D ^ 5) * (2 * D ^ 3) + 1) + 1 := by gcongr <;> omega
    _ = 4 * D ^ 11 + D ^ 3 + 1 := by ring
    _ ≤ 6 * D ^ 11 := by have := Nat.pow_le_pow_right s.Dpos (by decide : 3 ≤ 11); omega
    _ ≤ D ^ 3 * D ^ 11 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-! # Energy, space, and visitation bounds throughout a motion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open SphereScale (Scales size budget probes room depth)
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g ℓ m U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m (probes ℓ D) ε)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "H" => SphereScale.energy ℓ D (d * b)
local notation "N" => depth ℓ D g m (d * b)

variable (sc : Scales g ℓ D T m b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}
  (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) U z)

include sc

private theorem initial_local (c : P.Occupied) :
    let a := (P.plant p s).ledger m H
    (1 + 2 * (2 * g)) * (a.mobile c + a.collected c + ∑ e ∈ (P.plant p s).edges c, a.seam e) ≤ N := by
  rw [show 2 * (2 * g) = 4 * g by omega]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (P.plant_local_energy p s sc.Rpos H c)
    (Nat.cast_nonneg _)).trans sc.initial_bound

private theorem initial_seam_bound (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m H).seam e) ≤ N :=
  (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
    (P.initial_local p s sc c))

include reach

theorem moved_room : z.Room (room ℓ D g) N := by
  refine P.plant_room p s sc.Rpos sc.pos sc.Hpos _ _ ?_ sc.initial_bound reach
  let e := initialEnergy D T b d (probes ℓ D) m H
  have h₀ : 0 ≤ e := by unfold e initialEnergy; positivity
  have he : e ≤ (N : ℝ) := (le_mul_of_one_le_left h₀ (by norm_cast; omega)).trans sc.initial_bound
  have h₁ : 2 * m * H * (100 * D + probes ℓ D + 1 + 2 * g) + N ≤ 2 * m * H * room ℓ D g := by
    conv_rhs => rw [room, SphereScale.slots, mul_add]
    rw [show 100 * D + 2 * g + probes ℓ D + 1 = 100 * D + probes ℓ D + 1 + 2 * g by omega]
    apply Nat.add_le_add_left
    change budget g * D ^ 2 * m * H ≤ _
    rw [show 2 * m * H * (budget g * D ^ 2) = 2 * (budget g * D ^ 2 * m * H) by ring]
    omega
  exact (add_le_add_right he _).trans (by exact_mod_cast h₁)

theorem moved_visits (c : P.Occupied) : z.visits c ≤ budget g * D ^ 2 := by
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).2.2.1 c
  have hb := ht.trans (P.initial_seam_bound p s sc c)
  have hv : 2 * m * H * z.visits c ≤ N := by
    unfold Stage.visits
    rw [reach.edges_eq]
    exact hb
  have pos : 0 < m * H := Nat.mul_pos sc.pos sc.Hpos
  apply Nat.le_of_mul_le_mul_left _ pos
  exact ((Nat.mul_le_mul_right _ (show m * H ≤ 2 * m * H by rw [mul_assoc]; omega)).trans hv).trans_eq
    (by unfold depth; ring)

theorem moved_seam (e : P.grid.Seam) : z.scene.level e ≤ budget g * D ^ 2 * H := by
  let c := e.val.1
  have he : e ∈ (P.plant p s).edges c := by
    rw [P.plant_edges]
    simp [Grid.ports, c]
  have hi : ((P.plant p s).ledger m H).seam e ≤ N :=
    (single_le_sum (fun _ _ => Nat.zero_le _) he).trans (P.initial_seam_bound p s sc c)
  have ht := reach.budget.edge e
  change m * z.scene.level e + _ ≤ ((P.plant p s).ledger m H).seam e + 2 * m * H * 0 at ht
  rw [mul_zero, add_zero] at ht
  apply Nat.le_of_mul_le_mul_left _ sc.pos
  exact ((Nat.le_add_right _ _).trans (ht.trans hi)).trans_eq (by unfold depth; ring)

omit reach sc in
private theorem item_sum (v : P.Occupied) :
    (∑ i : Fin (z.scene.cell v).stations.length, energyOf m (Layout.item z.scene.cell ⟨v, i⟩)) ≤
      (z.ledger m H).mobile v + (z.ledger m H).collected v := by
  refine le_trans ?_ (z.energy_le m H v)
  dsimp only [Layout.item, energyOf]
  rw [sum_add_distrib, ← mul_sum]
  have he (f : z.St → ℕ) : ∑ i, f ((z.scene.cell v).stations.get i) =
      ((z.scene.cell v).stations.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ (z.scene.cell v).stations.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he Station.a, he Station.b]
  exact le_rfl

theorem moved_energy (i : Layout.Place z.scene.cell) :
    energyOf m (Layout.item z.scene.cell i) ≤ N := by
  rcases i with ⟨v, i⟩
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).2.1 v
  exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((P.item_sum p (z := z) v).trans (ht.trans (P.initial_local p s sc v)))

theorem moved_total (frozen : Layout.Place z.scene.cell → Prop) :
    (∑ i : {i // frozen i}, (energyOf m (Layout.item z.scene.cell i.val) : ℝ)) ≤
      budget g * (m : ℝ) * size ℓ D * W := by
  let f (i : Layout.Place z.scene.cell) := energyOf m (Layout.item z.scene.cell i)
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).1
  have hs : (∑ i : {i // frozen i}, f i.val) ≤ ∑ i, f i := by
    rw [← sum_subtype (univ.filter frozen) (fun _ => mem_filter_univ _) f]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sigma] at hs
  have h₁ := (hs.trans (sum_le_sum fun c _ => P.item_sum p (z := z) c)).trans ht
  have hc : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    rw [show Fintype.card P.Occupied = (univ.image P.place).card from Fintype.card_coe _]
    exact P.occupied
  rw [← Nat.cast_sum]
  apply ((Nat.cast_le (α := ℝ)).mpr h₁).trans
  rw [Nat.cast_mul, show 2 * (2 * g) = 4 * g by omega]
  exact (mul_le_mul_of_nonneg_left (P.plant_global_energy p s sc.Rpos H) (Nat.cast_nonneg _)).trans
    (sc.global_bound _ _ hc)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Expansion of one terminal surface into padded bit diagrams -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

abbrev Tools (K : Type) [Field K] [Algebra K F] (ℓ m : ℕ) :=
  P.Kits K m (SphereScale.probes ℓ D) (SphereScale.rate ℓ D)

abbrev Configuration (p : P.Tools K ℓ m) :=
  Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)

def termsBound (ℓ m : ℕ) :=
  (SphereScale.depth ℓ D g m (d * b) + 1) ^
    (SphereScale.chunks ℓ D * (Fintype.card P.grid.Seam + 2 * SphereScale.room ℓ D g *
      Fintype.card P.Occupied))

def Emitted (p : P.Tools K ℓ m) (z : P.Configuration p) (u C a : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ P.termsBound ℓ m ∧
    (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m ((x, y), j)) ∧
    ∀ i, Concentrated P (Q i) C a ℓ

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Exterior bits stay at named collectors

The place of each immobile station is unique, including its index
within the cell. Charging exterior bits to the original station then
preserves the initial maximum and square bounds.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open Sphere.Layout (Place item)
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

include hz in
private theorem name_unique {v : P.diagram.V} (i j : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some v)
    (hj : (item z.scene.cell j).label.name = some v) : i = j := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  have hab : a = b := (P.reached_name p s hz (List.get_mem _ i) hi).2.symm.trans
    (P.reached_name p s hz (List.get_mem _ j) hj).2
  subst b
  have hn := (hz.names (P.plant_controls p s) a).nodup_iff.mpr (P.plant_nodup p s a)
  have hp := List.pairwise_iff_get.mp (List.pairwise_filterMap.mp hn)
  rcases lt_trichotomy i j with he | rfl | he
  · exact (hp i j he _ hi _ hj rfl).elim
  · rfl
  · exact (hp j i he _ hj _ hi rfl).elim

include hz in
private theorem exists_named (q : slots x ⊕ slots y) :
    ∃ i : Place z.scene.cell, (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) := by
  obtain ⟨⟨c, a⟩, ⟨hm, he⟩, _⟩ := P.reached_unique p s hz _ (P.ext q)
  change a ∈ (z.scene.cell c).stations at hm
  obtain ⟨j, rfl⟩ := List.get_of_mem hm
  exact ⟨⟨c, j⟩, he⟩

def draw (q : slots x ⊕ slots y) : Place z.scene.cell := (P.exists_named p s hz q).choose

theorem draw_name (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.name = some (Packing.portEnd P.diagram q) :=
  (P.exists_named p s hz q).choose_spec

theorem draw_eq (q : slots x ⊕ slots y) (i : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q)) :
    P.draw p s hz q = i :=
  P.name_unique p s hz _ _ (P.draw_name p s hz q) hi

theorem draw_collector (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.role = .collector :=
  (hz.controls (P.plant_controls p s) _ _ (List.get_mem ..)).named
    (fun h => by have := (P.draw_name p s hz q).symm.trans h; cases this)

def drawLoad (i : Place z.scene.cell) :=
  Fintype.card {j // P.draw p s hz (.inl j) = i} + Fintype.card {j // P.draw p s hz (.inr j) = i}

private theorem draw_load (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤
    ((item z.scene.cell i).label.name.elim 0 P.diagram.arity : ℕ) := by
  have he q : P.draw p s hz q = i ↔ (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) :=
    ⟨fun h => h ▸ P.draw_name p s hz q, P.draw_eq p s hz q i⟩
  cases hn : (item z.scene.cell i).label.name with
  | none => simp [drawLoad, he, hn]
  | some v =>
    have ho : P.drawLoad p s hz i = Packing.exterior P.diagram id v := by
      simp only [drawLoad, Packing.exterior, Fintype.card_subtype, he, hn, Option.some.injEq,
        Packing.portEnd, Sum.elim_inl, Sum.elim_inr, id_eq, eq_comm (a := v)]
    have hw := Packing.site_arity P.diagram id v
    simp only [Packing.push, id_eq, sum_ite_eq', mem_univ, ite_true] at hw
    simpa [ho] using (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq hw.symm

theorem draw_max (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤ 100 * D * T := by
  refine (P.draw_load p s hz i).trans ?_
  cases hn : (item z.scene.cell i).label.name with
  | none => simp; positivity
  | some v =>
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)

theorem draw_squares :
    (∑ i : Place z.scene.cell, (P.drawLoad p s hz i : ℝ) ^ 2) ≤ W * T := by
  calc
    _ ≤ ∑ i : Place z.scene.cell, ∑ v,
        if (item z.scene.cell i).label.name = some v then (P.diagram.arity v : ℝ) ^ 2 else 0 := by
      refine sum_le_sum fun i _ => ?_
      have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (P.draw_load p s hz i) 2
      cases hn : (item z.scene.cell i).label.name <;> simpa [hn] using hd
    _ ≤ ∑ v, (P.diagram.arity v : ℝ) ^ 2 := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      by_cases he : ∃ i, (item z.scene.cell i).label.name = some v
      · obtain ⟨i, hi⟩ := he
        have hq j : (item z.scene.cell j).label.name = some v ↔ j = i :=
          ⟨fun hj => P.name_unique p s hz j i hj hi, fun h => h ▸ hi⟩
        simp only [hq, sum_ite_eq', mem_univ, ite_true, le_refl]
      · push Not at he
        simp [he]
    _ ≤ _ := P.squares

theorem draw_fixed_squares :
    (∑ i : {i : Place z.scene.cell // (item z.scene.cell i).label.role = .collector},
      (P.drawLoad p s hz i.val : ℝ) ^ 2) ≤ W * T := by
  refine le_trans ?_ (P.draw_squares p s hz)
  rw [← sum_subtype (univ.filter fun i => (item z.scene.cell i).label.role = .collector)
    (by simp) (fun i => (P.drawLoad p s hz i : ℝ) ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Unchunked motion bounds for a terminal stage -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Sphere Finset Surface
open Sphere.Layout (Place item Alphabet)
open SphereScale (budget room depth size probes q)
open scoped Classical

variable {F T X : Type} [Field F] {x y : Wire} {h D u b d g r t : ℕ} {W : ℝ}
  (P : Input F x y h D u (d * b) g W) {Y : Alphabet P.Occupied}
  {z : Stage F r t T P.Occupied P.grid.Seam X} (A : Layout.Key.Source Y x y z)

def fixed (i : Place z.scene.cell) := (item z.scene.cell i).label.role = .collector

def exterior (i : Place z.scene.cell) :=
  Fintype.card {j // A.left j = i} + Fintype.card {j // A.right j = i}

/-- Numerical inputs before reindexing public and private species by
chunks. All dimensions are energies or counts on the original cells. -/
structure FinalBounds (ℓ m : ℕ) : Prop where
  near : ∀ e, let v := (A.src e).val; let w := (A.dst e).val
    w.2 = v.2 ∧ (w.1 = v.1 ∨ w.1 ∈ P.adj v.1)
  left : ∀ i, P.fixed (A.left i)
  right : ∀ i, P.fixed (A.right i)
  positions : ∀ v, (z.scene.cell v).stations.length ≤ room ℓ D g
  seams : ∀ v, Packing.degree (fun e => (A.src e, A.dst e)) v ≤ budget g
  seamEnergy : ∀ i, z.scene.level i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (d * b)
  energy : ∀ i, energyOf m (item z.scene.cell i) ≤ depth ℓ D g m (d * b)
  collected : (∑ i : {i : Place z.scene.cell // P.fixed i}, (energyOf m (item z.scene.cell i.val) : ℝ)) ≤
    budget g * (m : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i : Place z.scene.cell // P.fixed i} : ℝ) * D * u ≤ budget g * W
  extMax : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * u
  extSquare : (∑ i : {i : Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
    budget g * W * u
  light : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    thinStation (item z.scene.cell ⟨v, i⟩)} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    ¬thinStation (item z.scene.cell ⟨v, i⟩)} ≤ D ^ 5
  aux : ∀ i, thinStation (item z.scene.cell i) →
    (item z.scene.cell i).a ≤ d * b ∧ (item z.scene.cell i).b ≤ d * (Routing.Private.energyConstant * b ^ 2)
  residue : ∀ i, ¬thinStation (item z.scene.cell i) → ¬P.fixed i → (item z.scene.cell i).a = 0
  keys : ∀ v, (z.footprint v).card ≤ D ^ 14
  hidden : ∀ j ∈ z.hidden, j ≤ depth ℓ D g m (d * b)
  selector : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)

def terminalExponent (g ℓ : ℕ) :=
  Layout.Fanout.exponent (Layout.Sharing.radius (Layout.Sharing.allocation g ℓ)) ℓ

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Numerical bounds after the movers have stopped -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface
open SphereScale (q budget room depth probes)
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seam_degree (hr : 0 < d * b) (v : P.Occupied) :
    Packing.degree (fun e : P.grid.Seam => e.val) v ≤ budget g := by
  have side (f : P.grid.Seam → P.Occupied)
      (hf : ∀ e, f e = e.val.1 ∨ f e = e.val.2) : Fintype.card {e // f e = v} ≤ 2 * g := by
    refine le_trans ?_ (P.ports_bound hr v)
    rw [Fintype.card_subtype]
    apply card_le_card
    intro e he
    have hv := (mem_filter.mp he).2
    simp only [Grid.ports, mem_filter_univ]
    rcases hf e with h|h
    · exact .inl (h.symm.trans hv)
    · exact .inr (h.symm.trans hv)
  have h₁ := side (fun e => e.val.1) (fun _ => .inl rfl)
  have h₂ := side (fun e => e.val.2) (fun _ => .inr rfl)
  have hh : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  simp only [Packing.degree, ← Nat.card_eq_fintype_card] at h₁ h₂ ⊢
  omega

variable [Field F] [Field K] [Algebra K F] (p : P.Tools K ℓ m)
  (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
  (sc : SphereScale.Scales g ℓ D T m b d) {z : P.Configuration p}
  (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)

include sc hz in
theorem reached_bounds (hs : z.Stopped) {Y : Layout.Alphabet P.Occupied}
    (A : Layout.Key.Source Y x y z) (hsrc : ∀ e, A.src e = e.val.1) (hdst : ∀ e, A.dst e = e.val.2)
    (hl : ∀ i, P.fixed (A.left i)) (hr : ∀ i, P.fixed (A.right i))
    (hm : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * T)
    (he : (∑ i : {i : Layout.Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
      budget g * W * T)
    (hy : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)) :
    P.FinalBounds A ℓ m := by
  have hv := P.moved_visits p s sc hz
  obtain ⟨hlight, hheavy, haux, hres⟩ := P.plant_final p s sc hz hs hv
  refine ⟨?_, hl, hr, ?_, ?_, P.moved_seam p s sc hz, P.moved_energy p s sc hz,
    P.moved_total p s sc hz _, ?_, hm, he, hlight, hheavy, haux, hres, ?_, ?_, hy⟩
  · intro e
    obtain ⟨i, hi, hj⟩ := e.property.2
    rw [hsrc, hdst, ← hi, ← hj]
    exact P.contact sc.Rpos i
  · intro v
    have h := (P.moved_room p s sc hz v).1
    simp only [Cell.positions, List.length_append, List.length_map] at h
    exact (Nat.le_add_right _ _).trans h
  · simp only [hsrc, hdst, Prod.mk.eta]
    exact P.seam_degree sc.Rpos
  · have h : Fintype.card {i : Layout.Place z.scene.cell // P.fixed i} = z.collectors := by
      refine Eq.trans ?_ (Stage.card_collectors z)
      exact Fintype.card_congr (Equiv.refl _)
    rw [h]
    exact P.final_count p s sc hz hv
  · intro v
    refine (hz.footprint_bound (Stage.init_load (P.plant_controls p s) (fun _ => rfl))
      (fun _ reach => P.moved_visits p s sc reach) v).trans sc.footprint_le
  · apply Stage.Reach.hidden_le hz (by simp [plant])
    intro z hz v a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact (Nat.le_add_left _ _).trans (P.moved_energy p s sc hz ⟨v, i⟩)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Enough auxiliary marks for every occupied cell -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

omit [Field F] in
theorem probe_width (sc : SphereScale.Scales g ℓ D T m b d) (v : P.Occupied) :
    ∑ i, 4 * P.grid.width v i ≤ SphereScale.probes ℓ D := by
  apply Nat.le_of_mul_le_mul_right _ sc.Rpos
  rw [← mul_sum, mul_assoc]
  calc
    _ ≤ 4 * (200 * D * T) := Nat.mul_le_mul_left _ (P.grid_width v)
    _ ≤ 4 * (200 * D * (2 * (d * b * SphereScale.size ℓ D))) := by gcongr; exact sc.upper
    _ = _ := by unfold SphereScale.probes; ring

theorem tools_exist (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : Nonempty (P.Tools K ℓ m) := by
  refine ⟨fun v => Classical.choice ?_⟩
  exact hK F _ _ _ inferInstance inferInstance (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Binary width of the original private selectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere SphereScale

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)

abbrev selectors : Layout.Alphabet P.Occupied where
  state i := Fin (p i).program.labels
  width i := Nat.clog 2 (p i).program.labels
  code i := Layout.binaryCode (Fin (p i).program.labels) _ (by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _)

/-- The species ratio makes the target width integral. -/
theorem selector_le (hc : Scales g ℓ D T m b d) (i : P.Occupied) :
    ((P.selectors p).width i : ℝ) ≤ d * b / (q ℓ D : ℝ) := by
  let n := d * m * q ℓ D ^ 3
  have hn : d * b = n * q ℓ D := by unfold n; rw [hc.block]; ring
  have hq : (0 : ℝ) < q ℓ D := Nat.cast_pos.mpr hc.qpos
  have hd : (d : ℝ) * b = n * (q ℓ D : ℝ) := by exact_mod_cast hn
  have hr : rate ℓ D * d * b = (n : ℝ) / 4 := by
    unfold rate
    rw [mul_assoc, hd]
    field_simp
  have hlog : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have bound : ((p i).program.labels : ℝ) ≤ (2 : ℝ) ^ n := calc
    _ ≤ Real.exp (rate ℓ D * d * b) := (p i).small
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := by
      rw [hr, div_eq_mul_one_div]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hd, mul_div_cancel_right₀ _ hq.ne']
  exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow (by exact_mod_cast bound))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Realizing the ordinary inputs of a reachable stage -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface SphereScale Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)
  (s : P.Occupied → Shape (probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

/-- The original port names still determine all exterior bits. Other
information enters only through connected footprints. -/
def shared (hR : 0 < d * b) :
    Layout.Key.Source (P.selectors p) x y z where
  src e := e.val.1
  dst e := e.val.2
  meets v j hj := by
    apply ((P.plant_layout p s hR).incident v j.1).mp
    rw [← hz.ports_eq]
    exact List.mem_map_of_mem hj
  tracks := hz.tracks (P.plant_layout p s hR) (P.plant_controls p s) tracks_init
  left i := P.draw p s hz (.inl i)
  right i := P.draw p s hz (.inr i)
  init a b c := ((a, b), c)
  keys := P.keyEq p
  ext := P.extEq p
  controls := hz.controls (P.plant_controls p s)
  original := fun _ _ _ _ _ _ _ h => h
  exterior i j he _ _ _ _ _ _ hl hr k hk := by
    have hh := P.draw_eq p s hz k i (he.trans (congrArg some hk.symm))
    cases k with
    | inl k => exact hl k hh
    | inr k => exact hr k hh

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Combining the three finite expansions

The ordinary selector remains summed inside every surface term. The
outer choices are energy profiles, movement branches and level splits
in the final diagrams. Bounds grow exponentially only in the number
of occupied cells.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Surface Routing.Private SphereScale
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g m ℓ u C a : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seams_bound (hr : 0 < d * b) :
    Fintype.card P.grid.Seam ≤ 2 * g * Fintype.card P.Occupied := by
  let f (e : P.grid.Seam) : Σ v, ↥(P.grid.ports v) :=
    ⟨e.val.1, e, by simp [Grid.ports]⟩
  have inj : Function.Injective f := fun i j h => congrArg (fun x : Σ v, ↥(P.grid.ports v) => x.2.val) h
  refine (Fintype.card_le_of_injective f inj).trans ?_
  rw [Fintype.card_sigma]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => P.ports_bound hr i)

private theorem terminal_bound (hr : 0 < d * b) :
    P.termsBound ℓ m ≤ finalChoices g ℓ D m b d ^ Fintype.card P.Occupied := by
  unfold termsBound finalChoices
  rw [← pow_mul, mul_assoc (chunks ℓ D) _ (Fintype.card P.Occupied), add_mul]
  exact Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (P.seams_bound hr) _))

variable [Field F] [Field K] [Algebra K F] (kit : P.Tools K ℓ m)

private theorem potential_bound (s : P.Occupied → Shape (probes ℓ D) b d) :
    (P.plant kit s).potential (D ^ 5) ≤ ((2 + 2 * D ^ 5) * (100 * D + probes ℓ D + 1)) * Fintype.card P.Occupied := by
  refine ((P.plant kit s).potential_le _).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => P.plant_length kit s i)

def SumOf (good : LocalTerm F x y h u → Prop) (n : ℕ) (f : Val x → Val y → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ n ∧ (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = f x y) ∧
      ∀ i, good (Q i)

variable {good : LocalTerm F x y h u → Prop}

private theorem SumOf.mono {n n' : ℕ} {f} (hs : SumOf good n f) (hn : n ≤ n') :
    SumOf good n' f := by
  obtain ⟨I, fi, Q, c, hc, he, hq⟩ := hs
  exact ⟨I, fi, Q, c, hc.trans hn, he, hq⟩

private theorem combine {I : Type} [Fintype I] {n : ℕ} (k : I → F)
    (f : I → Val x → Val y → F) (hs : ∀ i, SumOf good n (f i)) :
    SumOf good (Fintype.card I * n) (fun x y => ∑ i, k i * f i x y) := by
  unfold SumOf at hs ⊢
  choose J fj Q c hc he hq using hs
  let _ := fj
  refine ⟨Σ i, J i, inferInstance, fun i => Q i.1 i.2, fun i => k i.1 * c i.1 i.2,
    ?_, fun x y => ?_, fun i => hq _ _⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun i _ => hc i)
  · simp only [Fintype.sum_sigma, mul_assoc, ← mul_sum, he]

def ordinary (z : P.Configuration kit) (v : Val x) (w : Val y) := ∑ i, z.value m ((v, w), i)

variable (sc : Scales g ℓ D T m b d)
variable (terminal : ∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g)
    (SphereScale.energy ℓ D (d * b)) (D ^ 5) z → z.Valid (D ^ 5) → z.Stopped → Input.SumOf good (P.termsBound ℓ m) (P.ordinary kit z))

include sc terminal in
private theorem emit_stage (s : P.Occupied → Shape (probes ℓ D) b d)
    (hs : Stage.Terms m (fun z => (P.plant kit s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z ∧
      z.Valid (D ^ 5) ∧ z.Stopped) (branches m (2 * g) (SphereScale.energy ℓ D (d * b)) (room ℓ D g)
        (depth ℓ D g m (d * b)) ^ (P.plant kit s).potential (D ^ 5)) ((P.plant kit s).value m)) :
    SumOf good ((moveChoices g ℓ D m b d * finalChoices g ℓ D m b d) ^ Fintype.card P.Occupied)
      (P.ordinary kit (P.plant kit s)) := by
  obtain ⟨I, fi, k, z, hc, hz, he⟩ := hs
  have hc' : Fintype.card I ≤ moveChoices g ℓ D m b d ^ Fintype.card P.Occupied := by
    rw [moveChoices, ← pow_mul]
    exact hc.trans (Nat.pow_le_pow_right (branches_pos _ _ _ _ _) (P.potential_bound kit s))
  have emit (i : I) : SumOf good (P.termsBound ℓ m) (P.ordinary kit (z i)) :=
    terminal s (z i) (hz i).1 (hz i).2.1 (hz i).2.2
  have eqn : P.ordinary kit (P.plant kit s) = fun x y => ∑ i, k i * P.ordinary kit (z i) x y := by
    funext v w
    simp only [ordinary, he, mul_sum]
    rw [sum_comm]
  rw [eqn, mul_pow]
  exact (combine k _ emit).mono (Nat.mul_le_mul hc' (P.terminal_bound sc.Rpos))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Finset Sphere.Surface Routing.Private
open scoped Classical

/-- Select the field threshold and bit-count constant before the
input width, working field and family of diagrams are specified. -/
theorem stack_with (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d} (_ : Scales g ℓ D T m b d) (F K : Type) [Field F] [Fintype F]
      [Field K] [Algebra K F] (p l : ℕ) [ExpChar F p], m = p ^ l →
      A * (1 + T) ^ A ≤ Fintype.card F →
      ∀ {x y h W} (P : Input F x y h D T (d * b) g W) (kit : P.Tools K ℓ m) (u : ℕ) (good : LocalTerm F x y h u → Prop),
      (∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g) (energy ℓ D (d * b)) (D ^ 5) z →
        z.Valid (D ^ 5) → z.Stopped → Input.SumOf good (P.termsBound ℓ m) (P.ordinary kit z)) →
      Input.SumOf good (2 ^ (A * (1 + Nat.clog 2 (T + 1)) * (univ.image P.place).card)) P.diagram.eval := by
  obtain ⟨A, hA⟩ := choice_bound g ℓ D m b
  refine ⟨A, ?_⟩
  intro T d sc F K _ _ _ _ p l _ hm hF x y h W P kit u good terminal
  subst m
  obtain ⟨hroom, hindex⟩ := hA sc
  let I := P.Occupied → Shape (probes ℓ D) b d
  let n := (moveChoices g ℓ D (p ^ l) b d * finalChoices g ℓ D (p ^ l) b d) ^ Fintype.card P.Occupied
  have terms (s : I) : Input.SumOf good n (P.ordinary kit (P.plant kit s)) := by
    apply P.emit_stage kit sc terminal s
    exact (P.plant kit s).complete p l (P.plant_layout kit s sc.Rpos)
      (P.plant_valid kit s _) (fun _ reach => P.moved_room kit s sc reach) (hroom.trans_le hF)
  have total := Input.combine (fun _ : I => 1) _ terms
  simp only [one_mul] at total
  have eqn : (fun v w => ∑ s : I, P.ordinary kit (P.plant kit s) v w) = P.diagram.eval :=
    funext fun v => funext fun w => P.eval_plant kit v w
  rw [eqn] at total
  apply total.mono
  have hI : Fintype.card I = initialChoices ℓ D b d ^ Fintype.card P.Occupied := by
    unfold I
    rw [Fintype.card_fun, card_shape]
    rfl
  unfold n
  rw [hI, ← mul_pow, ← mul_assoc, pow_mul, ← Fintype.card_coe (univ.image P.place)]
  exact Nat.pow_le_pow_left hindex _

theorem stack (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d} (_ : Scales g ℓ D T m b d) (F K : Type) [Field F] [Fintype F]
      [Field K] [Algebra K F] (p l : ℕ) [ExpChar F p], m = p ^ l →
      A * (1 + T) ^ A ≤ Fintype.card F →
      ∀ {x y h W} (P : Input F x y h D T (d * b) g W) (kit : P.Tools K ℓ m) (u C a : ℕ),
      (∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g) (energy ℓ D (d * b)) (D ^ 5) z →
        z.Valid (D ^ 5) → z.Stopped → P.Emitted kit z u C a) →
      LocalExpansion P u C a ℓ A := by
  obtain ⟨A, hA⟩ := stack_with g ℓ D m b
  refine ⟨A, ?_⟩
  intro T d sc F K _ _ _ _ p l _ hm hF x y h W P kit u C a terminal
  exact hA sc F K p l hm hF P kit u (fun Q => Concentrated P Q C a ℓ) terminal

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Sphere.Control.Initial -/

/-!
# The finite alphabet of each ordinary key

A local catalog translates short key names to selector cardinalities
and residual energies. Updating a region requires only the incoming
catalogs, the new footprint, and the fresh keys of that region.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F T V E X K N : Type} {r t P g H U M D n Q W : ℕ}

def kind (size : V → ℕ) (ns : List ℕ) : V ⊕ ℕ → ℕ ⊕ ℕ
  | .inl j => .inl (size j)
  | .inr j => .inr (degree ns (.inr j : V ⊕ ℕ))

theorem degree_order (ns : List ℕ) (j : Fin ns.length) :
    degree ns (.inr j.val : V ⊕ ℕ) = Layout.Key.order ns j := by
  induction ns with
  | nil => exact j.elim0
  | cons n ns ih =>
    induction j using Fin.lastCases with
    | last => simp [degree, Layout.Key.order]
    | cast i =>
      simp only [degree, Fin.val_castSucc, List.reverse_cons, Layout.Key.order, Fin.snoc_castSucc]
      rw [List.getElem?_append_left (by simp)]
      exact ih i

def catalog [DecidableEq K] (size : V → ℕ) (β : V ⊕ ℕ → K) (s : Stage F r t T V E X) (v : V) :=
  (s.footprint v).image (fun j => (β j, kind size s.hidden j))

theorem kind_congr (size : V → ℕ) {ns ms : List ℕ} {j : V ⊕ ℕ}
    (h : degree ns j = degree ms j) : kind size ns j = kind size ms j := by
  cases j with
  | inl => rfl
  | inr => exact congrArg Sum.inr h

namespace Wave
variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key} {a : Index C}

/-- A fresh key and any preexisting key have different wave numbers.
Inside one region older names cannot collide either. -/
theorem Origins.catalog (o : Origins C a s q β γ) (sep : Separate C)
    {near : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean near s β wave.val)
    (room : ∀ v w x, Together C v w → Together C v x → near w x)
    (root : Fin n → V) (fresh : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U)
    (size : V → ℕ) (v : V) (j : Stamp Q W U) (w : ℕ ⊕ ℕ) :
    (j, w) ∈ Local.catalog size γ q v ↔ j ∈ (q.footprint v).image γ ∧
      ((∃ x, Together C v x ∧ (j, w) ∈ Local.catalog size β s x) ∨
        ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ h, w = .inr h ∧
          (j, h) ∈ (C i).action.fresh (a i)) := by
  classical
  let possible (k : ℕ ⊕ ℕ) :=
    (∃ x, Together C v x ∧ (j, k) ∈ Local.catalog size β s x) ∨
      ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ h, k = .inr h ∧ (j, h) ∈ (C i).action.fresh (a i)
  have forward (k : ℕ ⊕ ℕ) (hm : (j, k) ∈ Local.catalog size γ q v) :
      j ∈ (q.footprint v).image γ ∧ possible k := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hm
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    refine ⟨mem_image.mpr ⟨z, hz, he₁⟩, ?_⟩
    obtain ⟨offset, ho⟩ := o
    rcases ho v z hz with ⟨x, hx, hz', hj, hkind⟩|⟨i, hi, l, hl, hk⟩
    · refine .inl ⟨x, hx, mem_image.mpr ⟨z, hz', ?_⟩⟩
      exact Prod.ext (hj.symm.trans he₁) ((kind_congr size hkind).symm.trans he₂)
    · refine .inr ⟨i, hi, degree q.hidden z, ?_, ?_⟩
      · rw [← he₂, hl]; rfl
      · rw [← he₁, hk]
        exact List.get_mem ..
  have named (i) (u : ℕ) (hu : (j, u) ∈ (C i).action.fresh (a i)) :
      ∃ k : Fin ((C i).action.fresh (a i)).length,
        k.val < U ∧ j = created color wave (root i) k.val ∧
          u = (((C i).action.fresh (a i)).get k).2 := by
    obtain ⟨k, hk⟩ := List.get_of_mem hu
    obtain ⟨hl, he⟩ := fresh i (a i)
    simp only [zero_add] at hl he
    exact ⟨k, k.isLt.trans_le hl, (congrArg Prod.fst hk).symm.trans (he k), (congrArg Prod.snd hk).symm⟩
  have mixed {x i l h} (hx : (j, l) ∈ Local.catalog size β s x)
      (hi : (j, h) ∈ (C i).action.fresh (a i)) : False := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hx
    obtain ⟨k, _, he', _⟩ := named i h hi
    exact earlier.ne_created color wave (old.old _ _ hz) _ _ ((congrArg Prod.fst he).trans he')
  have uniq {k l} (hk : possible k) (hl : possible l) : k = l := by
    rcases hk with ⟨x, hx, hm⟩|⟨i, hi, u, rfl, hu⟩ <;>
      rcases hl with ⟨y, hy, hn⟩|⟨i', hi', u', rfl, hu'⟩
    · obtain ⟨z, hz, he⟩ := mem_image.mp hm
      obtain ⟨w, hw, he'⟩ := mem_image.mp hn
      have e := old.distinct _ _ (room v x y hx hy) z hz w hw
        ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
      subst w
      exact (congrArg Prod.snd he).symm.trans (congrArg Prod.snd he')
    · exact (mixed hm hu').elim
    · exact (mixed hn hu).elim
    · have e : i = i' := by
        by_contra hn
        exact Set.disjoint_left.mp (sep.vertex i i' hn) hi hi'
      subst i'
      obtain ⟨k, hk, hj, he⟩ := named i u hu
      obtain ⟨k', hk', hj', he'⟩ := named i u' hu'
      have hu := congrArg (fun p => p.2.val) (Option.some.inj (congrArg Prod.snd (hj.symm.trans hj')))
      change min k.val U = min k'.val U at hu
      rw [min_eq_left hk.le, min_eq_left hk'.le] at hu
      rw [he, he', Fin.ext hu]
  refine ⟨forward _, fun ⟨h, hp⟩ => ?_⟩
  obtain ⟨z, hz, hj⟩ := mem_image.mp h
  have hm : (j, kind size q.hidden z) ∈ Local.catalog size γ q v :=
    mem_image.mpr ⟨z, hz, Prod.ext hj rfl⟩
  rwa [uniq (forward _ hm).2 hp] at hm

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Distributing updated key catalogs after a wave -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X K N J L : Type} {r t P g H U M D n Q W : ℕ}

abbrev Catalog (K : Type) := Finset (K × (ℕ ⊕ ℕ))

/-- Only the old catalogs of the region and its own newly allocated
keys are needed to construct any output catalog. -/
def collect [Fintype J] (seen : Finset K) (old : J → Catalog K) (fresh : List (K × ℕ)) :
    Catalog K :=
  ((univ.biUnion old) ∪ (fresh.toFinset.image (fun k => (k.1, .inr k.2)))).filter
    (fun p => p.1 ∈ seen)

theorem mem_collect [Fintype J] (seen : Finset K) (old : J → Catalog K) (fresh : List (K × ℕ))
    (k : K) (w : ℕ ⊕ ℕ) :
    (k, w) ∈ collect seen old fresh ↔ k ∈ seen ∧
      ((∃ j, (k, w) ∈ old j) ∨ ∃ h, w = .inr h ∧ (k, h) ∈ fresh) := by
  simp only [collect, mem_filter, mem_union, mem_biUnion, mem_univ, true_and, mem_image,
    List.mem_toFinset, Prod.exists, Prod.mk.injEq]
  aesop

namespace Wave
variable [Field F] {key : V → X → ℕ}
  {C : Fin n → Command F r t T V E X K N P g H U M D key} {a : Index C}

theorem Separate.index (h : Separate C) {i j : Fin n} {v : V}
    (hi : v ∈ Set.range (C i).ref.vertex) (hj : v ∈ Set.range (C j).ref.vertex) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (h.vertex i j hn) hi hj

theorem Separate.together (h : Separate C) {i : Fin n} {v w : V} (hi : v ∈ Set.range (C i).ref.vertex) :
    Together C v w ↔ w ∈ Set.range (C i).ref.vertex := by
  constructor
  · rintro (rfl|⟨j, hj, hj'⟩)
    · exact hi
    · rwa [h.index hi hj]
  · exact fun hw => .inr ⟨i, hi, hw⟩

variable (C) [∀ i, Fintype (C i).vertices]

def carryInfo (a : Index C) (q : V → Catalog K) : V → Catalog K :=
  write (fun i => (C i).ref.vertex) q (fun i v =>
    collect (((C i).action.result (a i)).footprint v) (q ∘ (C i).ref.vertex)
      ((C i).action.fresh (a i)))

end Wave
namespace Wave

variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key}
  [∀ i, Fintype (C i).vertices] {a : Index C}

theorem Finish.catalog (h : Finish C s q β γ a) (sep : Separate C) (o : Origins C a s q β γ)
    {near : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean near s β wave.val)
    (room : ∀ v w x, Together C v w → Together C v x → near w x)
    (root : Fin n → V) (new : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U)
    (valid : Known s) (size : V → ℕ) :
    Local.catalog size γ q = carryInfo C a (Local.catalog size β s) := by
  funext v
  unfold carryInfo
  by_cases hv : v ∈ vertices C
  · obtain ⟨i, z, rfl⟩ := hv
    let v := (C i).ref.vertex z
    have hv : v ∈ Set.range (C i).ref.vertex := ⟨z, rfl⟩
    rw [write_at _ _ _ sep.vertex i z]
    ext ⟨j, w⟩
    rw [mem_collect, o.catalog sep color wave old room root new size]
    have e := (h.result i).footprint z
    simp only [← e, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨he, ⟨x, hx, hm⟩|⟨l, hl, hc⟩⟩
      · obtain ⟨x, rfl⟩ := (sep.together hv).mp hx
        exact ⟨he, .inl ⟨x, hm⟩⟩
      · have := sep.index hv hl
        subst l
        exact ⟨he, .inr hc⟩
    · rintro ⟨he, ⟨x, hx⟩|hc⟩
      · exact ⟨he, .inl ⟨_, (sep.together hv).mpr ⟨x, rfl⟩, hx⟩⟩
      · exact ⟨he, .inr ⟨i, hv, hc⟩⟩
  · rw [write_away _ _ _ v hv]
    unfold Local.catalog
    rw [h.outside.footprint v hv]
    apply image_congr
    intro j hj
    have hj' := valid v j hj
    exact Prod.ext (h.outside.old j hj') (kind_congr size (h.outside.degree_old hj'))

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# A station's route through its packet coordinates

A port needs its side and either an exterior marker or a packet and
species index. Within an ordered run, the next port is predictable
except at the last species of a packet.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere
open scoped Classical

abbrev PathStep (A r : ℕ) := Bool × Option (Fin A × Fin r)

def nextStep {A r : ℕ} (p : PathStep A r) : PathStep A r :=
  (p.1, p.2.map fun t => (t.1, finRotate r t.2))

variable {F : Type} {x y : Wire} {h D T r g A : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

theorem packet_mem (v : P.diagram.V) (i : Fin (P.diagram.arity v)) {e : P.diagram.E}
    (he : P.diagram.wireAt v i = .inr e) : (P.packets.bits e).1 ∈ P.grid.uses v := by
  simp only [Grid.uses, mem_filter, mem_univ, true_and]
  simpa only [grid, P.packets.left, P.packets.right] using P.diagram.wireAt_incident v i he

variable (ha : ∀ v, (P.grid.uses v).card ≤ A) (v : P.diagram.V)

def path (i : Fin (P.diagram.arity v)) : PathStep A r :=
  ((P.diagram.peer v i).1, (P.diagram.wireAt v i).elim (fun _ => none) fun e =>
    if he : (P.packets.bits e).1 ∈ P.grid.uses v then
      some (Fin.castLE (ha v) ((Grid.number P.grid.packetRank (P.grid.uses v)).symm ⟨(P.packets.bits e).1, he⟩),
        (P.packets.bits e).2) else none)

theorem path_internal (i : Fin (P.diagram.arity v)) {e : P.diagram.E}
    (he : P.diagram.wireAt v i = .inr e) :
    P.path ha v i = ((P.diagram.peer v i).1,
      some (Fin.castLE (ha v) ((Grid.number P.grid.packetRank (P.grid.uses v)).symm
        ⟨(P.packets.bits e).1, P.packet_mem v i he⟩), (P.packets.bits e).2)) := by
  simp only [path, he, Sum.elim_inr, dif_pos (P.packet_mem v i he)]

theorem path_exterior (i : Fin (P.diagram.arity v)) {z : Transcript.Boundary x y}
    (he : P.diagram.wireAt v i = .inl z) :
    P.path ha v i = ((P.diagram.peer v i).1, none) := by
  simp only [path, he, Sum.elim_inl]

private theorem runs {n R : ℕ} (f : Fin n → Fin R) (hf : Monotone f) :
    ∃ s : Finset (Fin n), s.card ≤ R ∧ ∀ i j, i.val + 1 = j.val → i ∉ s → f i = f j := by
  let s := univ.filter fun i => ∀ j, i < j → f i < f j
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((mem_filter.mp hi).2 j h).ne he |>.elim
    · exact h
    · exact ((mem_filter.mp hj).2 i h).ne he.symm |>.elim
  refine ⟨s, ?_, ?_⟩
  · simpa only [card_univ, Fintype.card_fin] using
      card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
  · intro i j hij hn
    simp only [s, mem_filter_univ] at hn
    push Not at hn
    obtain ⟨k, hk, hk'⟩ := hn
    exact le_antisymm (hf (by omega)) ((hf (by omega : j ≤ k)).trans hk')

private def packetEnds := univ.filter fun i : Fin (P.diagram.arity v) =>
  ∃ e, P.diagram.wireAt v i = .inr e ∧ (P.packets.bits e).2.val + 1 = r

private theorem ends_le : (P.packetEnds v).card ≤ (P.grid.uses v).card := by
  let s := P.packetEnds v
  choose edge wire last using fun i : s => (mem_filter.mp i.property).2
  let pkt (i : s) : P.grid.uses v := ⟨(P.packets.bits (edge i)).1, P.packet_mem v i.val (wire i)⟩
  have inj : Function.Injective pkt := by
    intro i j he
    have heq : edge i = edge j := P.packets.bits.injective (Prod.ext (congrArg Subtype.val he)
      (Fin.ext (Nat.add_right_cancel ((last i).trans (last j).symm))))
    apply Subtype.ext
    apply P.diagram.wireAt_inj P.loopless
    rw [wire i, wire j, heq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pkt inj

theorem path_sparse {R : ℕ} (ho : P.diagram.PortOrder R) (v : P.diagram.V) :
    Sphere.Control.Sparse nextStep (P.path ha v) (R + A) := by
  obtain ⟨b, hb, hstep⟩ := ho v
  obtain ⟨s, hs, same⟩ := runs b hb
  refine ⟨s ∪ P.packetEnds v, (card_union_le _ _).trans
    (Nat.add_le_add hs ((P.ends_le v).trans (ha v))), ?_⟩
  intro i j hij hi
  have hpeer := hstep _ _ hij (same i j hij (fun hi' => hi (mem_union_left _ hi')))
  have side : (P.diagram.peer v j).1 = (P.diagram.peer v i).1 := by rw [hpeer]; rfl
  rcases P.diagram.wireAt_next v hij hpeer with ⟨_, _, he, hf⟩ | ⟨e, f, he, hf, hu, hv, ht⟩
  · rw [P.path_exterior ha v i he, P.path_exterior ha v j hf, side]
    rfl
  · have hh : (P.packets.bits e).2.val + 1 < r := by
      have hn : (P.packets.bits e).2.val + 1 ≠ r := fun eq =>
        hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, he, eq⟩))
      have := (P.packets.bits e).2.isLt
      omega
    obtain ⟨ep, es⟩ := P.packets_succ hu hv ht hh
    have er : finRotate r (P.packets.bits e).2 = (P.packets.bits f).2 := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add]
      change (_ + 1 % r) % r = _
      rw [Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mod_eq_of_lt hh, es]
    rw [P.path_internal ha v i he, P.path_internal ha v j hf, side]
    simp only [nextStep, Option.map_some, ep, er]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Computing a sphere station weight from local packet labels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Plant
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g A : ℕ} {W : ℝ}

private def packetReadFromPathLabel {w : ℕ} (s : bitsAt w r) (i : Fin A × Fin r) : Bool :=
  if h : i.1.val < w then s i.2 ⟨i.1.val, h⟩ else false

/-- The station table, local path and exterior strings suffice. A wedge
outside the range of the packet code contributes zero. -/
def pathLabel [Field F] (w : ℕ) (S : Table F)
    (p : Fin (wd S.1 + wd S.2.1) → PathStep A r) (l t : List Bool) (v : Wedge r) : F :=
  ∑ z : bitsAt w r, if (markCode w r z).val = v then
    Diagram.fromList S (Diagram.restore (packetReadFromPathLabel z) (List.ofFn p) l t) else 0

variable (P : Input F x y h D T r g W) (ha : ∀ v, (P.grid.uses v).card ≤ A)

private theorem weight_restore (j : P.diagram.V) (s : Finset P.Edges) (hs : s = P.grid.uses j)
    (q : Val x × Val y) (z : bitsAt s.card r) :
    P.weight j q (fun e t => Grid.read P.grid.packetRank s (z t) e) =
      Diagram.fromList (P.diagram.table j)
        (Diagram.restore (packetReadFromPathLabel z) (List.ofFn (P.path ha j))
          ((P.diagram.extLeft j).map (bits x q.1)) ((P.diagram.extRight j).map (bits y q.2))) := by
  subst s
  apply P.diagram.vertex_restore
  · intro i e he
    rw [P.path_internal ha j i he]
    refine ⟨_, rfl, ?_⟩
    change Grid.read P.grid.packetRank (P.grid.uses j) (z (P.packets.bits e).2) (P.packets.bits e).1 = _
    simp [Grid.read, P.packet_mem j i he, packetReadFromPathLabel]
  · intro i a he
    rw [P.path_exterior ha j i he, P.diagram.exterior_side j i he]

theorem pathLabel_eq [Field F] (K : Type) [Field K] (v : P.Occupied)
    (i : Fin (P.grid.stations v).card) (q : Val x × Val y)
    (s : Level r ((P.grid.template K P.weight v).level ((P.grid.template K P.weight v).old i))) :
    (P.grid.template K P.weight v).stationWeight q i s =
      pathLabel (P.grid.uses (P.grid.label v i)).card (P.diagram.table (P.grid.label v i))
        (P.path ha (P.grid.label v i)) ((P.diagram.extLeft (P.grid.label v i)).map (bits x q.1))
        ((P.diagram.extRight (P.grid.label v i)).map (bits y q.2)) s.val := by
  rw [← P.grid.mark_label v i]
  unfold Template.stationWeight pathLabel
  apply sum_congr rfl
  intro z _
  apply if_congr Subtype.ext_iff _ rfl
  exact P.weight_restore ha _ _ (P.grid.mark_label v i) q z

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # The symbolic alphabet of a named ordinary key -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key

open Surface.Stage
open scoped Classical

variable {V X : Type} {t : ℕ}

private theorem copy_val {k j : ℕ} (h : k = j) (x : Level t k) :
    (Equiv.cast (congrArg (Level t) h) x).val = x.val := by subst j; rfl

private theorem left_nest (key : V → X → ℕ) (x : X) (v : V) (ns : List ℕ) (z : Values t ns) :
    lookup key ns (.inl v) (nest x ns z) = .inl (key v x) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [lookup_previous key (ns := ns) (.inl v) trivial]; exact ih _

private theorem right_nest (key : V → X → ℕ) (x : X) (ns : List ℕ)
    (z : Values t ns) (j : Fin ns.length) :
    lookup key ns (.inr j.val) (nest x ns z) = .inr (z j).val := by
  induction ns with
  | nil => exact j.elim0
  | cons n ns ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.val_last, lookup_fresh]
      exact congrArg Sum.inr (copy_val (by simp [order]) (z (Fin.last ns.length)))
    | cast j =>
      rw [Fin.val_castSucc, lookup_previous key (ns := ns) (.inr j.val) j.isLt]
      change lookup key ns (.inr j.val) (nest x ns (cut n ns z).1) = _
      rw [ih]
      exact congrArg Sum.inr (copy_val (by simp [order]) (z j.castSucc))

variable {Y : Alphabet V} (index : ∀ v, Y.state v ↪ ℕ) (t : ℕ) (ns : List ℕ)

def symbol : (k : Key V ns) → (alphabet Y t ns).state k ↪ Symbol t
  | .inl v => (index v).trans ⟨.inl, Sum.inl_injective⟩
  | .inr _ => ⟨fun x => .inr x.val, Sum.inr_injective.comp Subtype.val_injective⟩

theorem lookup_stack (key : V → X → ℕ) (init : Y.State → X)
    (hi : ∀ v a, key v (init a) = index v (a v)) (z : (alphabet Y t ns).State) (k : Key V ns) :
    lookup key ns (name ns k) (stack Y t ns init z) = symbol index t ns k (z k) := by
  cases k with
  | inl i =>
    exact (left_nest key _ i ns _).trans (congrArg Sum.inl (hi i (old Y t ns z)))
  | inr j => exact right_nest key _ ns _ j

def residueDecoder (k : ℕ) : Order.Decoder (Symbol t) :=
  Order.decode (Level t k) (Chunk.width t k)
    (binaryCode _ _ (Chunk.card_le _ _)) (fun x => .inr x.val)

def decoders (N : ℕ) (D : Finset (Order.Decoder ℕ)) : Finset (Order.Decoder (Symbol t)) :=
  D.image (.map Sum.inl ·) ∪ (Finset.range (N + 1)).image (residueDecoder t)

theorem card_decoders (N : ℕ) (D : Finset (Order.Decoder ℕ)) :
    (decoders t N D).card ≤ D.card + (N + 1) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem decode_symbol (N : ℕ) (D : Finset (Order.Decoder ℕ))
    (hd : ∀ i, Order.decode _ _ (Y.code i) (index i) ∈ D) (hk : ∀ i ∈ ns, i ≤ N)
    (k : Key V ns) :
    Order.decode _ _ ((alphabet Y t ns).code k) (symbol index t ns k) ∈ decoders t N D := by
  cases k with
  | inl v =>
    apply Finset.mem_union_left
    change Order.decode _ _ (Y.code v) (Sum.inl ∘ index v) ∈ _
    rw [Order.decode_comp]
    exact Finset.mem_image_of_mem _ (hd v)
  | inr i =>
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _ (order_mem ns i))))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

/-! # Translating station descriptions into local wire-reading rules -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key

open scoped Classical
open Surface Stage
variable {V X E T F : Type} {r t M : ℕ} {a b : Wire} {Y : Alphabet V}

private theorem lift_names (ns : List ℕ) (u : List (V ⊕ ℕ))
    (h : ∀ j ∈ u, Surface.available ns.length j) :
    ∃ q : List (Key V ns), q.map (name ns) = u := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons j u ih =>
    obtain ⟨i, hi⟩ := exists_name ns j (h _ (by simp))
    obtain ⟨l, hl⟩ := ih (fun k hk => h k (.tail _ hk))
    exact ⟨i::l, by simp [hi, hl]⟩

/-- A common label menu, the exterior order, and the address convention
for the original selectors. No chunk shape needs to be fixed yet. -/
structure Book (s : Stage F r t T V E X) (Q : Source Y a b s)
    (labels : Finset (Label F r t)) (dec : Finset (Order.Decoder ℕ)) (n : ℕ) where
  left : Order.Exterior Q.left
  right : Order.Exterior Q.right
  key : V → X → ℕ
  ext : Option T → X → List Bool × List Bool
  index : ∀ v, Y.state v ↪ ℕ
  key_init : ∀ v x y z, key v (Q.init x y z) = index v (z v)
  ext_init : ∀ i x y z, ext (item s.scene.cell i).label.name (Q.init x y z) =
    ((left.ports i).map (bits a x), (right.ports i).map (bits b y))
  decoder : ∀ v, Order.decode _ _ (Y.code v) (index v) ∈ dec
  recorded : ∀ i, Tabulated key ext s.hidden (item s.scene.cell i) labels n

variable [Fintype V] {s : Stage F (M * r) (M * t) T V E X} {Q : Source Y a b s}
  {labels : Finset (Label F (M * r) (M * t))} {dec : Finset (Order.Decoder ℕ)} {n N : ℕ}

theorem rules_of_describes (left : Order.Exterior Q.left) (right : Order.Exterior Q.right)
    (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool)
    (index : ∀ v, Y.state v ↪ ℕ) (key_init : ∀ v x y z, key v (Q.init x y z) = index v (z v))
    (ext_init : ∀ i x y z, ext (item s.scene.cell i).label.name (Q.init x y z) =
      ((left.ports i).map (bits a x), (right.ports i).map (bits b y)))
    (f : Place s.scene.cell → Label F (M * r) (M * t)) (u : Place s.scene.cell → List (V ⊕ ℕ))
    (hd : ∀ i, Describes key ext s.hidden (item s.scene.cell i) (f i) (u i)) :
    ∃ W : Order.Rules (share s Q), W.left = left ∧ W.right = right ∧
      W.tag = symbol index (M * t) s.hidden ∧ W.label = f ∧
        ∀ i, (W.reads i).map (name s.hidden) = u i := by
  have valid (i : Place s.scene.cell) (j) (hj : j ∈ u i) : Surface.available s.hidden.length j := by
    have hv := (Q.controls i.1 _ (List.get_mem _ i.2)).within
    apply (Q.tracks.present _).mp
    exact ⟨_, hv ((hd i).1 ▸ List.mem_toFinset.mpr hj)⟩
  choose k hk using fun i => lift_names s.hidden (u i) (valid i)
  let W : Order.Rules (share s Q) :=
    { left := left, right := right, tag := symbol index (M * t) s.hidden, label := f
      reads := k
      seen := by
        intro i j hj
        apply mem_filter.mpr
        rw [← (hd i).1, ← hk i, List.mem_toFinset]
        exact List.mem_map_of_mem hj
      run := by
        intro i x y z a' b'
        change (item s.scene.cell i).table (stack Y (M * t) s.hidden (Q.init x y) z) a' b' = _
        rw [(hd i).2, base_stack, ext_init, ← hk i, List.map_map]
        simp only [Function.comp_def, lookup_stack index (M * t) s.hidden key (Q.init x y)
          (fun j w => key_init j x y w)] }
  exact ⟨W, rfl, rfl, rfl, rfl, hk⟩

theorem Book.rules (L : Book s Q labels dec n) (hN : ∀ j ∈ s.hidden, j ≤ N) :
    ∃ W : Order.Rules (share s Q),
      (∀ i, W.label i ∈ labels) ∧ (∀ i, (W.reads i).length ≤ n) ∧
        ∀ j, W.signal j ∈ decoders (M * t) N dec := by
  choose f hf u hn hd using L.recorded
  obtain ⟨W, _, _, ht, hl, hr⟩ := rules_of_describes L.left L.right L.key L.ext L.index
    L.key_init L.ext_init f u hd
  refine ⟨W, hl.symm ▸ hf, fun i => ?_, ?_⟩
  · have h := hn i
    rwa [← hr i, List.length_map] at h
  · intro j
    rw [Order.Rules.signal, ht]
    exact decode_symbol _ _ _ _ _ L.decoder hN j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

/-! # Emitting the specific labels selected by a local script -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Surface Surface.Stage Surface.Local
open scoped Classical
variable {F T V E X J L K N : Type} {r t M : ℕ}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}

namespace Surface.Local.Matches

variable {G : Record F r t V E K N} {s : Stage F r t T V E X}
  (h : Matches R.world β s G)

def row (i : Layout.Place s.scene.cell) : Entry F r t K N :=
  (G.rows i.1).get ⟨i.2.val, (h.rows i.1).length_eq ▸ i.2.isLt⟩

theorem represents (i : Layout.Place s.scene.cell) :
    Represents R.world β s.hidden (Layout.item s.scene.cell i) (h.row i) :=
  (h.rows i.1).get i.2.isLt _

end Surface.Local.Matches
namespace Layout.Key

variable {Y : Alphabet V} (index : ∀ v, Y.state v ↪ ℕ)

/-- Alphabet width and exact decoder determined by the key's kind. -/
def info (t : ℕ) : ℕ ⊕ ℕ → ℕ × Order.Decoder (Symbol t)
  | .inl n => (Nat.clog 2 n, Order.decode (Fin n) (Nat.clog 2 n)
      (binaryCode _ _ (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) n))
      (fun v => .inl v.val))
  | .inr n => (Chunk.width t n, residueDecoder t n)

theorem symbol_info (size : V → ℕ)
    (sel : ∀ v, (Y.width v, Order.decode _ _ (Y.code v) (Sum.inl ∘ index v)) =
      info t (.inl (size v)))
    (ns : List ℕ) (j : Key V ns) :
    ((alphabet Y t ns).width j, Order.decode _ _ ((alphabet Y t ns).code j) (symbol index t ns j)) =
      info t (kind size ns (name ns j)) := by
  cases j with
  | inl v => exact sel v
  | inr i =>
    change _ = info t (.inr (Local.degree ns (.inr i.val : V ⊕ ℕ)))
    rw [degree_order]
    rfl

variable [Fintype V] {a b : Wire} {G : Record F (M * r) (M * t) V E K N}
  {s : Stage F (M * r) (M * t) T V E X} {A : Source Y a b s}

theorem intrinsic (h : Matches R.world β s G)
    (left : Order.Exterior A.left) (right : Order.Exterior A.right)
    (hi : ∀ v x y z, R.key v (A.init x y z) = index v (z v))
    (he : ∀ i x y z, R.ext (item s.scene.cell i).label.name (A.init x y z) =
      ((left.ports i).map (bits a x), (right.ports i).map (bits b y))) :
    ∃ W : Order.Rules (share s A), W.left = left ∧ W.right = right ∧
      W.tag = symbol index (M * t) s.hidden ∧ ∀ i, W.label i = (h.row i).label ∧
        (W.reads i).map (β ∘ name s.hidden) = (h.row i).reads := by
  choose u hu hv using fun i => (h.represents i).label
  obtain ⟨W, hw, hw', hk, hl, hr⟩ := rules_of_describes left right R.key R.ext index hi he _ _ hv
  exact ⟨W, hw, hw', hk, fun i => ⟨congrFun hl i, by rw [← List.map_map, hr, hu]⟩⟩

end Layout.Key
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! # Labels of auxiliary insertion tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Surface Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ n : ℕ} {W : ℝ} {ε : ℝ} (P : Input F x y h D T (d * b) g W)

def kit (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : P.Tools K ℓ m :=
  fun v => SphereScale.canonical hK (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

theorem kit_mem [Fintype K] (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) (v : P.Occupied) :
    (P.kit sc hK v).program ∈ SphereScale.pool F hK :=
  mem_image_of_mem _ (mem_univ (SphereScale.pattern (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)))

variable (p : P.Kits K m n ε)

def key (v : P.Occupied) (s : P.Parameters p) := (s.2 v).val

def external (v : Option P.diagram.V) (s : P.Parameters p) : List Bool × List Bool :=
  match v with
  | none => ([], [])
  | some v => ((P.diagram.extLeft v).map (bits x s.1.1), (P.diagram.extRight v).map (bits y s.1.2))

def auxLabel (q : Program F n b d) (s : Shape n b d) (j : Option (Fin n)) :
    Stage.Label F (d * b) d := fun _ _ u a b =>
  match u with
  | [.inl i] =>
      if h : i < q.labels then
        match j with
        | none => q.scalar s ⟨i, h⟩
        | some j =>
            if he : Sphere.energy a.val = (s.1 j).val ∧ Sphere.energy b.val = (s.2 j).val then
              q.table s ⟨i, h⟩ j ⟨a, he.1⟩ ⟨b, he.2⟩
            else 0
      else 0
  | _ => 0

def auxMenu (S : Finset (Program F n b d)) : Finset (Stage.Label F (d * b) d) :=
  univ.image fun i : ↥S × Shape n b d × Option (Fin n) => auxLabel i.1.val i.2.1 i.2.2

theorem card_auxMenu (S : Finset (Program F n b d)) :
    (auxMenu S).card ≤ S.card * (((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ n * (n + 1)) := by
  unfold auxMenu
  refine card_image_le.trans_eq ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_option,
    Fintype.card_fun, Fintype.card_fin, mul_pow]

theorem mem_auxMenu (S : Finset (Program F n b d)) (q : Program F n b d) (hq : q ∈ S)
    (e : Shape n b d) (i : Option (Fin n)) : auxLabel q e i ∈ auxMenu S :=
  mem_image_of_mem _ (mem_univ ((⟨q, hq⟩ : ↥S), e, i))

variable (s : P.Occupied → Shape n b d) (v : P.Occupied)

theorem collector_label :
    Stage.Describes (P.key p) (P.external p) [] (Template.collectorAt p P.tag s v)
      (auxLabel (p v).program (s v) none) [.inl v] := by
  refine ⟨by simp; rfl, fun a u w => ?_⟩
  change (p v).program.scalar (s v) (a.2 v) =
    auxLabel (p v).program (s v) none [] [] [.inl (a.2 v).val] u.val w.val
  simp [auxLabel]

theorem auxiliary_label (j : Fin n) :
    Stage.Describes (P.key p) (P.external p) [] (Template.auxAt p P.tag s v j)
      (auxLabel (p v).program (s v) (some j)) [.inl v] := by
  refine ⟨by simp; rfl, fun a u w => ?_⟩
  change Level (d * b) ((s v).1 j).val at u
  change Level d ((s v).2 j).val at w
  change (p v).program.table (s v) (a.2 v) j u w =
    auxLabel (p v).program (s v) (some j) [] [] [.inl (a.2 v).val] u.val w.val
  simp [auxLabel, u.property, w.property]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Exterior port order at the terminal collectors

Each named station retains its two original lists of exterior bits
in local port order. Unnamed stations carry no exterior bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Routing.Private
open Sphere.Layout (Place item)

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

private def collectPorts {X : Type} (side : X → slots x ⊕ slots y)
    (l : P.diagram.V → List X) (nd : ∀ v, (l v).Nodup)
    (hm : ∀ v i, i ∈ l v ↔ Packing.portEnd P.diagram (side i) = v) :
    Order.Exterior (P.draw p s hz ∘ side) where
  ports i := (item z.scene.cell i).label.name.elim [] l
  nodup i := by cases (item z.scene.cell i).label.name <;> simp [nd]
  mem i j := by
    have hd : P.draw p s hz (side j) = i ↔
        (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram (side j)) :=
      ⟨fun h => h ▸ P.draw_name p s hz (side j), P.draw_eq p s hz (side j) i⟩
    rw [Function.comp_apply, hd]
    cases (item z.scene.cell i).label.name <;> simp [hm, eq_comm]

def inputPorts : Order.Exterior (P.draw p s hz ∘ Sum.inl) :=
  P.collectPorts p s hz Sum.inl P.diagram.extLeft P.diagram.extLeft_nodup P.diagram.mem_extLeft

def outputPorts : Order.Exterior (P.draw p s hz ∘ Sum.inr) :=
  P.collectPorts p s hz Sum.inr P.diagram.extRight P.diagram.extRight_nodup P.diagram.mem_extRight

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # A finite menu for the original station insertions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ n : ℕ} {W ε : ℝ}

private abbrev Route (L : Table F) (r n R : ℕ) :=
  {p : Fin (wd L.1 + wd L.2.1) → PathStep n r // Control.Sparse nextStep p (R + n)}

private def fromPath (L : Table F) (r t n R : ℕ) (v : Fin (n + 1) × Route L r n R) :
    Stage.Label F r t :=
  fun x y _ a _ => pathLabel v.1.val L v.2.val x y a

/-- Only tables below the cell arity bound are needed. Each can use
any ordered route with a bounded number of interruptions. -/
def oldMenu (S : Finset (Table F)) (r t n R Z : ℕ) : Finset (Stage.Label F r t) :=
  (S.filter fun L => wd L.1 + wd L.2.1 ≤ Z).biUnion fun L => univ.image (fromPath L r t n R)

theorem card_oldMenu (S : Finset (Table F)) (r t n R Z : ℕ) :
    (oldMenu S r t n R Z).card ≤ S.card * ((n + 1) * (Z * (2 * (n * r + 1)) + 1) ^ (R + n + 1)) := by
  let a := S.filter fun L => wd L.1 + wd L.2.1 ≤ Z
  unfold oldMenu
  calc
    _ ≤ ∑ L ∈ a, (univ.image (fromPath L r t n R)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ a, (n + 1) * (Z * (2 * (n * r + 1)) + 1) ^ (R + n + 1) := by
      apply sum_le_sum
      intro L hL
      have h := Control.card_sparse (@nextStep n r) (wd L.1 + wd L.2.1) (R + n)
      have hz := (mem_filter.mp hL).2
      have he : Fintype.card (PathStep n r) = 2 * (n * r + 1) := by simp [PathStep]
      rw [he] at h
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (h.trans (by gcongr))
    _ ≤ _ := by
      rw [sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)

variable (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

theorem external_original (v : P.Occupied) (j : P.diagram.V) (s : P.Parameters p) :
    P.external p (P.tag (n := n) v (.inl j)).name s =
      ((P.diagram.extLeft j).map (bits x s.1.1), (P.diagram.extRight j).map (bits y s.1.2)) := by
  by_cases hm : P.mobile j
  · have hl : P.diagram.extLeft j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => P.ext (.inl i) ((P.diagram.mem_extLeft _ _).mp hi ▸ hm)
    have hr : P.diagram.extRight j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => P.ext (.inr i) ((P.diagram.mem_extRight _ _).mp hi ▸ hm)
    simp [tag, hm, external, hl, hr]
  · simp [tag, hm, external]

theorem original_label (ha : ∀ v, (P.grid.uses v).card ≤ n) (S : Finset (Table F))
    (hS : ∀ v, P.diagram.table v ∈ S) {R Z : ℕ} (ho : P.diagram.PortOrder R)
    (hZ : ∀ v, P.diagram.arity v ≤ Z) (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    ∃ L ∈ oldMenu S (d * b) d n R Z,
      Stage.Describes (P.key p) (P.external p) [] (Template.originalAt p P.tag c i) L [] := by
  let j := P.grid.label c i
  let t := P.diagram.table j
  let v : Fin (n + 1) × Route t (d * b) n R :=
    (⟨_, Nat.lt_succ_of_le (ha j)⟩, ⟨P.path ha j, P.path_sparse ha ho j⟩)
  refine ⟨fromPath t (d * b) d n R v, ?_, ?_, ?_⟩
  · apply mem_biUnion.mpr
    exact ⟨t, mem_filter.mpr ⟨hS j, hZ j⟩, mem_image_of_mem _ (mem_univ v)⟩
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a b
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card t (P.path ha j)
        (P.external p (P.tag (n := n) c (.inl j)).name x).1
        (P.external p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [external_original]
    exact P.pathLabel_eq ha K c i _ _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Initial table descriptions uniform across all ordered input diagrams -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] [Fintype K] {x y : Wire}
  {h D T b d g m ℓ R : ℕ} {W : ℝ}

def initialMenu (hK : Ready K ℓ D g m b d) (S : Finset (Table F)) (T R : ℕ) :=
  oldMenu S (d * b) d (probes ℓ D) R (100 * D * T) ∪ auxMenu (pool F hK)

theorem card_initialMenu (hK : Ready K ℓ D g m b d) (S : Finset (Table F)) (T R : ℕ) :
    let n := probes ℓ D
    (initialMenu hK S T R).card ≤
      S.card * ((n + 1) * (100 * D * T * (2 * (n * (d * b) + 1)) + 1) ^ (R + n + 1)) +
      Fintype.card (Pattern K D g n) *
        (((d * b + 1) * (d * (Routing.Private.energyConstant * b ^ 2) + 1)) ^ n * (n + 1)) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_oldMenu ..)
  exact (card_auxMenu _).trans (Nat.mul_le_mul_right _ (pool_bound F hK))

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

omit [Field F] in
theorem maxArity (v : P.diagram.V) : P.diagram.arity v ≤ 100 * D * T := by
  have hb : (P.diagram.arity v : ℝ) ≤ 100 * D * T := by
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  exact_mod_cast hb

omit [Field F] in
theorem maxPackets (sc : Scales g ℓ D T m b d) (v : P.diagram.V) :
    (P.grid.uses v).card ≤ probes ℓ D := by
  apply Nat.le_of_mul_le_mul_left _ sc.Rpos
  calc
    _ ≤ P.diagram.arity v := P.uses_card v
    _ ≤ 100 * D * T := P.maxArity v
    _ ≤ 100 * D * (2 * (d * b * size ℓ D)) := Nat.mul_le_mul_left _ sc.upper
    _ = d * b * (200 * D * size ℓ D) := by ring
    _ ≤ _ := by unfold probes; gcongr; decide

theorem plant_tabulated (hK : Ready K ℓ D g m b d) (S : Finset (Table F))
    (hS : ∀ v, P.diagram.table v ∈ S) (ho : P.diagram.PortOrder R)
    (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d) :
    let p := P.kit sc hK
    ∀ c, ∀ u ∈ ((P.plant p s).scene.cell c).stations,
      Stage.Tabulated (P.key p) (P.external p) [] u (initialMenu hK S T R) 1 := by
  intro p c u hu
  have aux (i : Option (Fin (probes ℓ D))) :
      auxLabel (p c).program (s c) i ∈ initialMenu hK S T R :=
    mem_union_right _ (mem_auxMenu _ _ (P.kit_mem sc hK c) (s c) i)
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, aux none, _, le_rfl, P.collector_label p s c⟩
  · exact ⟨_, aux (some i), _, le_rfl, P.auxiliary_label p s c i⟩
  · obtain ⟨L, hL, h⟩ := P.original_label p (P.maxPackets sc) S hS ho P.maxArity c i
    exact ⟨L, mem_union_left _ hL, [], Nat.zero_le _, h⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.Panel.Pattern -/

/-!
# Ordering initial data by local keys

Station numbers only need to distinguish one occupied cell, and host
numbers one closed neighborhood. A packet is then identified by its
two endpoint keys and its quotient index in the parallel bundle.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

structure LocalRanks : Prop where
  supplied : P.ranks.isSome
  stations : ∀ a b, P.place a = P.place b → P.stationRank a = P.stationRank b → a = b
  hosts : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)

def atHost (c : P.Occupied) (v : P.diagram.V) :=
  (P.place v).2 = c.val.2 ∧ (P.place v).1 ∈ insert c.val.1 (P.adj c.val.1)

def incidentPacket (c : P.Occupied) (e : P.Edges) :=
  P.grid.cell (P.grid.src e) = c ∨ P.grid.cell (P.grid.dst e) = c

theorem endpoints_atHost (hr : 0 < r) (c : P.Occupied) (e : P.Edges) (he : P.incidentPacket c e) :
    P.atHost c (P.grid.src e) ∧ P.atHost c (P.grid.dst e) := by
  obtain ⟨block, edge⟩ := P.contact hr e
  rcases he with h|h
  · have h' : P.place (P.grid.src e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨True.intro, .inl True.intro⟩, block, edge⟩
  · have h' : P.place (P.grid.dst e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨block.symm, edge.imp Eq.symm (P.sym _ _)⟩, True.intro, .inl True.intro⟩

variable {P}

theorem LocalRanks.node (H : P.LocalRanks) {c : P.Occupied} {a b : P.diagram.V}
    (ha : P.atHost c a) (hb : P.atHost c b) (he : P.nodeRank a = P.nodeRank b) : a = b := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp he
  exact H.stations a b (Prod.ext (H.hosts _ ha.2 hb.2 h₁) (ha.1.trans hb.1.symm)) h₂

theorem LocalRanks.station (H : P.LocalRanks) (c : P.Occupied) :
    Set.InjOn P.grid.stationRank (P.grid.stations c) := by
  intro a ha b hb h
  simp only [Grid.stations, mem_coe, mem_filter, mem_univ, true_and] at ha hb
  exact H.stations a b (congrArg Subtype.val (ha.trans hb.symm)) h

variable (P)

private def first (hr : 0 < r) (e : P.Edges) := P.packets.bits.symm (e, ⟨0, hr⟩)

private theorem first_eq (hr : 0 < r) (e : P.Edges) : (P.packets.bits (P.first hr e)).1 = e :=
  congrArg Prod.fst (P.packets.bits.apply_symm_apply _)

theorem packetRank_eq (hr : 0 < r) (hs : P.ranks.isSome) (e : P.diagram.E) :
    P.packetRank (P.packets.bits e).1 = Nat.pair (P.nodeRank (P.diagram.source e))
      (Nat.pair (P.nodeRank (P.diagram.target e)) (ordinal P.diagram e / r)) := by
  let u := P.first hr (P.packets.bits e).1
  have hp : (P.packets.bits u).1 = (P.packets.bits e).1 := P.first_eq hr _
  have h₁ : P.diagram.source u = P.diagram.source e := by rw [← P.packets.left, hp, P.packets.left]
  have h₂ : P.diagram.target u = P.diagram.target e := by rw [← P.packets.right, hp, P.packets.right]
  have he := (P.packets_numbered.2 u e h₁ h₂).mp hp
  unfold packetRank
  rw [dif_pos (And.intro hs hr)]
  dsimp only
  rw [P.packets.left, P.packets.right, ← he]
  rfl

variable {P}

theorem LocalRanks.packet (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.packetRank {e | P.incidentPacket c e} := by
  intro i hi j hj he
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  change P.packetRank i = P.packetRank j at he
  unfold packetRank at he
  simp only [dif_pos (And.intro H.supplied hr), Nat.pair_eq_pair] at he
  have hs := H.node a a' he.1
  have ht := H.node b b' he.2.1
  let u := P.first hr i
  let v := P.first hr j
  have h₁ : P.diagram.source u = P.diagram.source v := by
    rw [← P.packets.left u, ← P.packets.left v, P.first_eq, P.first_eq]
    exact hs
  have h₂ : P.diagram.target u = P.diagram.target v := by
    rw [← P.packets.right u, ← P.packets.right v, P.first_eq, P.first_eq]
    exact ht
  have hh := (P.packets_numbered.2 u v h₁ h₂).mpr he.2.2
  simpa only [u, v, first_eq] using hh

theorem LocalRanks.mark (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) (i : P.grid.Index c) :
    Set.InjOn P.grid.packetRank (P.grid.mark c i) :=
  (H.packet hr c).mono (fun _ h => P.grid.touches c i h)

theorem LocalRanks.seam (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.seamRank (P.grid.ports c) := by
  let next (v : P.Occupied) := v.val.2 = c.val.2 ∧ v.val.1 ∈ insert c.val.1 (P.adj c.val.1)
  have eq {u v : P.Occupied} (hu : next u) (hv : next v) (h : P.grid.cellRank u = P.grid.cellRank v) :
      u = v := Subtype.ext (Prod.ext (H.hosts _ hu.2 hv.2 h) (hu.1.trans hv.1.symm))
  have inside (i : P.grid.Seam) (hi : i ∈ P.grid.ports c) : next i.val.1 ∧ next i.val.2 := by
    obtain ⟨e, he, he'⟩ := i.property.2
    simp only [Grid.ports, mem_filter, mem_univ, true_and, ← he, ← he'] at hi
    rw [← he, ← he']
    exact P.endpoints_atHost hr c e hi
  intro i hi j hj e
  obtain ⟨a, b⟩ := inside i hi
  obtain ⟨a', b'⟩ := inside j hj
  obtain ⟨e, e'⟩ := Nat.pair_eq_pair.mp e
  exact Subtype.ext (Prod.ext (eq a a' e) (eq b b' e'))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset
open scoped Classical
theorem number_idxOf {A : Type} {s : Finset A} {f : A → ℕ} (hf : Set.InjOn f s) (x : s) :
    ((number f s).symm x).val = ((s.image f).sort (· ≤ ·)).idxOf (f x.val) := by
  let g i := f (number f s i).val
  have h : (List.ofFn g).Nodup := by rw [number_keys hf]; exact Finset.sort_nodup _ _
  have h' := h.idxOf_getElem ((number f s).symm x).val
    (by simp : ((number f s).symm x).val < (List.ofFn g).length)
  simp only [List.getElem_ofFn] at h'
  rw [← number_keys hf]
  simpa [g] using h'.symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

/-! # Reading a parallel bundle using only its endpoint keys and offsets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical

abbrev Peer := Bool × Option (ℕ × ℕ)
abbrev Line := (ℕ × ℕ) × ℕ

def line (v i : ℕ) (p : Peer) : Option Line :=
  p.2.map fun t => if p.1 then ((t.1, v), t.2) else ((v, t.1), i)

structure StationView (F : Type) where
  table : Table F
  mobile : Bool
  route : List Peer

def StationView.pin {F : Type} (v : StationView F) (i : ℕ) : Peer :=
  v.route[i]?.getD (false, none)

def StationView.line {F : Type} (v : StationView F) (k i : ℕ) := Input.line k i (v.pin i)

def rankEdge (i : Line) := Nat.pair i.1.1 (Nat.pair i.1.2 i.2)

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)

def inspect (v : P.diagram.V) : StationView F where
  table := P.diagram.table v
  mobile := decide (P.mobile v)
  route := List.ofFn (fun i => ((P.diagram.peer v i).1,
    (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)))

theorem inspect_pin (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).pin i = ((P.diagram.peer v i).1, (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)) := by
  simp [inspect, StationView.pin]

def wireKey (e : P.diagram.E) : Line :=
  ((P.nodeRank (P.diagram.source e), P.nodeRank (P.diagram.target e)), P.diagram.srcOffset e)

private theorem at_port (v : P.diagram.V) (j : Transcript.Ports (P.diagram.table v)) :
    let G := P.diagram
    let i := Transcript.positions (.pair (G.table v).1 (G.table v).2.1) j
    (P.inspect v).line (P.nodeRank v) i.val =
      (Transcript.wires G v j).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  intro G i
  unfold StationView.line
  rw [inspect_pin P v i]
  have h : G.peer v i = G.portPeer v j := by simp [Diagram.peer, i]
  rw [h]
  cases j with
  | inl j =>
    cases he : G.src ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.src.symm (.inr e) = ⟨v, j⟩ := G.src.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        Bool.false_eq_true, ↓reduceIte, id_eq]
      unfold wireKey Diagram.source Diagram.srcOffset
      rw [h]
      rfl
  | inr j =>
    cases he : G.dst ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.dst.symm (.inr e) = ⟨v, j⟩ := G.dst.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        ↓reduceIte, id_eq]
      unfold wireKey Diagram.target
      rw [h]
      rfl

theorem inspect_line (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).line (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  let a := Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1)
  have h := P.at_port v (a.symm i)
  dsimp only at h
  rw [show Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1) (a.symm i) = i from a.apply_symm_apply i] at h
  exact h

theorem has_slot (v : P.diagram.V) (e : P.diagram.E)
    (he : P.diagram.source e = v ∨ P.diagram.target e = v) :
    ∃ i, P.diagram.wireAt v i = .inr e := by
  have go (z : P.diagram.End) (h : P.diagram.station z = v) (hz : P.diagram.endWire z = .inr e) :
      ∃ i, P.diagram.wireAt v i = .inr e := by
    obtain ⟨⟨w, i⟩, hi⟩ := P.diagram.endAt.surjective z
    rw [← hi, P.diagram.station_endAt] at h
    change w = v at h
    subst w
    exact ⟨i, by rw [Diagram.wireAt_eq, hi, hz]⟩
  exact he.elim (fun h => go (.inl (.inr e)) h rfl) (fun h => go (.inr (.inr e)) h rfl)

def earlier (a b : Option Line) : Prop :=
  ∃ i j, a = some i ∧ b = some j ∧ i.1 = j.1 ∧ i.2 < j.2

def StationView.arity (v : StationView F) := wd v.table.1 + wd v.table.2.1

def StationView.ord (v : StationView F) (k i : ℕ) :=
  (univ.filter (fun j : Fin v.arity => earlier (v.line k j.val) (v.line k i))).card

theorem inspect_ord (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V) (i : Fin (P.diagram.arity v))
    {e : P.diagram.E} (he : P.diagram.wireAt v i = .inr e) :
    (P.inspect v).ord (P.nodeRank v) i = ordinal P.diagram e := by
  let earlier' (j : Fin (P.diagram.arity v)) :=
    earlier ((P.inspect v).line (P.nodeRank v) j) ((P.inspect v).line (P.nodeRank v) i)
  let before (f : P.diagram.E) := (P.diagram.source f, P.diagram.target f) =
    (P.diagram.source e, P.diagram.target e) ∧ P.diagram.srcOffset f < P.diagram.srcOffset e
  have inside (t : Fin (P.diagram.arity v)) (f : P.diagram.E) (hf : P.diagram.wireAt v t = .inr f) :
      P.atHost (P.grid.cell v) (P.diagram.source f) ∧ P.atHost (P.grid.cell v) (P.diagram.target f) := by
    have h := P.endpoints_atHost hr (P.grid.cell v) (P.packets.bits f).1
      (by simpa [incidentPacket, grid, P.packets.left, P.packets.right] using
        (P.diagram.wireAt_incident v t hf).imp (congrArg P.grid.cell) (congrArg P.grid.cell))
    simpa only [grid, P.packets.left, P.packets.right] using h
  have iff' (j) : earlier' j ↔ ∃ f, P.diagram.wireAt v j = .inr f ∧ before f := by
    unfold earlier'
    rw [inspect_line, inspect_line, he]
    cases hf : P.diagram.wireAt v j with
    | inl _ => simp [earlier]
    | inr f =>
      have h₁ := inside _ _ he
      have h₂ := inside _ _ hf
      have hk : (P.wireKey f).1 = (P.wireKey e).1 ↔
          (P.diagram.source f, P.diagram.target f) = (P.diagram.source e, P.diagram.target e) := by
        constructor
        · intro h
          exact Prod.ext (H.node h₂.1 h₁.1 (congrArg Prod.fst h)) (H.node h₂.2 h₁.2 (congrArg Prod.snd h))
        · exact fun h => congrArg (Prod.map P.nodeRank P.nodeRank) h
      simp [earlier, before, hk]
      intro _ _; rfl
  change (univ.filter earlier').card = (univ.filter before).card
  let f (j) (h : j ∈ univ.filter earlier') := ((iff' j).mp (mem_filter.mp h).2).choose
  have spec j h : P.diagram.wireAt v j = .inr (f j h) ∧ before (f j h) :=
    ((iff' j).mp (mem_filter.mp h).2).choose_spec
  refine card_bij f (fun j h => mem_filter.mpr ⟨mem_univ _, (spec j h).2⟩) ?_ ?_
  · intro a ha b hb h
    apply P.diagram.wireAt_inj P.loopless
    rw [(spec a ha).1, (spec b hb).1, h]
  · intro z hz
    have h := (mem_filter.mp hz).2
    obtain ⟨j, hj⟩ := P.has_slot v z (by
      obtain ⟨a, b⟩ := Prod.mk.inj h.1
      rw [a, b]; exact P.diagram.wireAt_incident _ _ he)
    have hm : j ∈ univ.filter earlier' := mem_filter.mpr ⟨mem_univ _, (iff' j).mpr ⟨z, hj, h⟩⟩
    exact ⟨j, hm, Sum.inr.inj ((spec j hm).1.symm.trans hj)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # An explicit initial record of a planted surface -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private
open scoped Classical
variable {F K B A : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m n : ℕ} {W ε : ℝ} (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

def reference (name : P.diagram.V → A) :
    Reference P.Occupied P.grid.Seam A P.Occupied P.grid.Seam P.diagram.V (P.Parameters p) :=
  ⟨.refl _, .refl _, name, P.key p, P.external p, fun _ => rfl⟩

variable (ha : ∀ v, (P.grid.uses v).card ≤ n)

def stationLabel (j : P.diagram.V) : Stage.Label F (d * b) d :=
  fun x y _ a _ => pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j) x y a

private theorem stationLabel_spec (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    Stage.Describes (P.key p) (P.external p) [] (Template.originalAt p P.tag c i)
      (P.stationLabel ha (P.grid.label c i)) [] := by
  let j := P.grid.label c i
  constructor
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a _
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j)
        (P.external p (P.tag (n := n) c (.inl j)).name x).1
        (P.external p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [external_original]
    exact P.pathLabel_eq ha K c i _ _

variable (name : P.diagram.V → A) (code : P.Occupied → B) (s : P.Occupied → Shape n b d)

def initialCopy (c : P.Occupied) (i : Fin (P.grid.stations c).card) : Entry F (d * b) d B A :=
  let j := P.grid.label c i
  let u := Template.originalAt p P.tag c i
  ⟨u.pos, u.a, 0, u.label.role, u.label.name.map name, [], P.stationLabel ha j⟩

def initialAux (c : P.Occupied) (i : Option (Fin n)) : Entry F (d * b) d B A :=
  match i with
  | none => ⟨(p c).pos (.inr none), 0, 0, .collector, none, [code c], auxLabel (p c).program (s c) none⟩
  | some j => ⟨(p c).pos (.inr (some j)), ((s c).1 j).val, ((s c).2 j).val, .residue, none, [code c],
      auxLabel (p c).program (s c) (some j)⟩

def originRecord : Record F (d * b) d P.Occupied P.grid.Seam B A where
  rows c := P.initialAux p code s c none ::
    (List.ofFn (fun i => P.initialAux p code s c (some i)) ++ List.ofFn (P.initialCopy p ha name c))
  ports := (P.plant p s).ports
  level := (P.plant p s).scene.level
  footprint c := {code c}

private theorem rel_ofFn {α β : Type} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  simp only [List.forall₂_iff_get, List.length_ofFn, List.get_ofFn, true_and]
  exact fun i _ _ => h ⟨i, by assumption⟩

theorem matches_origin (β : P.Occupied ⊕ ℕ → B) (hb : ∀ c, β (.inl c) = code c) :
    Matches (P.reference p name).world β (P.plant p s) (P.originRecord p ha name code s) := by
  let R := (P.reference p name).world
  let G := P.originRecord p ha name code s
  refine ⟨fun v => ?_, fun v => ?_, fun _ => rfl, fun v => ?_, fun v j hj => ?_⟩
  · change List.Forall₂ (Represents R β []) ((P.plant p s).scene.cell v).stations (G.rows v)
    rw [plant_stations]
    refine .cons ?_ (List.rel_append (rel_ofFn fun i => ?_) (rel_ofFn fun i => ?_))
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.collector_label p s v⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.auxiliary_label p s v i⟩
    · have e := P.stationLabel_spec p ha v i
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, [], rfl, e⟩
      · change (P.tag (n := n) v (.inl (P.grid.label v i))).role ≠ .collector →
          (P.tag (n := n) v (.inl (P.grid.label v i))).name = none
        by_cases h : P.mobile (P.grid.label v i) <;> simp [tag, h]
      · intro j hj
        rw [← e.1] at hj
        simp at hj
  · change (P.plant p s).ports v = ((P.plant p s).ports v).map id
    rw [List.map_id]
  · change ({.inl v} : Finset _).image β = {code v}
    rw [image_singleton, hb]
  · change j ∈ {Sum.inl v} at hj
    rw [mem_singleton.mp hj]; trivial

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Recovering packet names and station labels from a local port sequence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g n : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

def StationView.address (s : StationView F) (r k i : ℕ) : Option (ℕ × ℕ) :=
  (s.line k i).map fun p => (rankEdge (p.1, s.ord k i / r), s.ord k i % r)

def StationView.packets (s : StationView F) (r k : ℕ) : Finset ℕ :=
  ((List.finRange s.arity).filterMap fun i => (s.address r k i.val).map Prod.fst).toFinset

def StationView.step (s : StationView F) (r k n i : ℕ) : PathStep n r :=
  ((s.pin i).1, (s.address r k i).bind fun p =>
    let j := ((s.packets r k).sort (· ≤ ·)).idxOf p.1
    if h : j < n ∧ p.2 < r then some (⟨j, h.1⟩, ⟨p.2, h.2⟩) else none)

variable (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V)
include H hr

theorem inspect_address (i : Fin (P.diagram.arity v)) :
    (P.inspect v).address r (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none)
        (fun e => some (P.packetRank (P.packets.bits e).1, (P.packets.bits e).2.val)) := by
  unfold StationView.address
  rw [inspect_line]
  cases he : P.diagram.wireAt v i with
  | inl _ => rfl
  | inr e =>
    simp only [Sum.elim_inr, Option.map_some, P.inspect_ord H hr _ _ he,
      P.packets_numbered.1, P.packetRank_eq hr H.supplied, rankEdge, wireKey]

theorem inspect_packets :
    (P.inspect v).packets r (P.nodeRank v) = (P.grid.uses v).image P.packetRank := by
  ext k
  simp only [StationView.packets, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and, mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change Fin (P.diagram.arity v) at i
    rw [P.inspect_address H hr v i] at hi
    cases he : P.diagram.wireAt v i with
    | inl x => simp [he] at hi
    | inr e =>
      exact ⟨_, P.packet_mem v i he, by simpa [he] using hi⟩
  · rintro ⟨p, hp, rfl⟩
    let e := P.packets.bits.symm (p, ⟨0, hr⟩)
    have he : (P.packets.bits e).1 = p := congrArg Prod.fst (P.packets.bits.apply_symm_apply _)
    obtain ⟨i, hi⟩ := P.has_slot v e (by
      rw [← P.packets.left, ← P.packets.right, he]
      exact (mem_filter.mp hp).2)
    exact ⟨i, by rw [P.inspect_address H hr, hi, Sum.elim_inr, Option.map_some, he]⟩

theorem LocalRanks.uses : Set.InjOn P.packetRank (P.grid.uses v) := by
  apply (H.packet hr (P.grid.cell v)).mono
  intro i hi
  exact ((mem_filter.mp hi).2).imp (congrArg P.grid.cell) (congrArg P.grid.cell)

theorem inspect_step (ha : ∀ v, (P.grid.uses v).card ≤ n) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).step r (P.nodeRank v) n i = P.path ha v i := by
  unfold StationView.step
  simp only [inspect_pin, inspect_address P H hr, inspect_packets P H hr]
  cases he : P.diagram.wireAt v i with
  | inl _ => rw [P.path_exterior _ _ _ he]; rfl
  | inr e =>
    rw [P.path_internal _ _ _ he]
    have key := Grid.number_idxOf (H.uses P hr v) ⟨_, P.packet_mem v i he⟩
    have bound := ((Grid.number P.packetRank (P.grid.uses v)).symm ⟨_, P.packet_mem v i he⟩).isLt
    simp only [Sum.elim_inr, Option.bind_some, ← key, dif_pos (And.intro (bound.trans_le (ha v))
      (P.packets.bits e).2.isLt)]
    rfl

omit H hr
variable [Field F]

def StationView.label (s : StationView F) (r t n k : ℕ) : Surface.Stage.Label F r t :=
  fun x y _ a _ => pathLabel (s.packets r k).card s.table (fun i => s.step r k n i.val) x y a

theorem inspect_label {b d : ℕ} (P : Input F x y h D T (d * b) g W)
    (H : P.LocalRanks) (hr : 0 < d * b) (ha : ∀ v, (P.grid.uses v).card ≤ n) (v : P.diagram.V) :
    (P.inspect v).label (d * b) d n (P.nodeRank v) = P.stationLabel ha v := by
  have step : (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) =
      P.path ha v := funext (P.inspect_step H hr _ ha)
  unfold StationView.label
  rw [P.inspect_packets H hr, card_image_iff.mpr (H.uses P hr v)]
  change (fun x y _ a _ => pathLabel _ (P.diagram.table v)
    (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) x y a) = _
  rw [step]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Recovering every seam and its ordered packets from a cell's stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

structure Seed (F : Type) where
  color : ℕ
  rows : List (ℕ × StationView F)

def Seed.use (s : Seed F) (r : ℕ) (v : ℕ × StationView F) :=
  v.2.packets r (Nat.pair s.color v.1)

def Seed.pool (s : Seed F) (r : ℕ) := s.rows.toFinset.biUnion (s.use r)

def homes (e : ℕ) := (e.unpair.1.unpair.1, e.unpair.2.unpair.1.unpair.1)

def seamKey (e : ℕ) := Nat.pair (homes e).1 (homes e).2

def Seed.seams (s : Seed F) (r : ℕ) :=
  ((s.pool r).filter fun e => (homes e).1 ≠ (homes e).2).image seamKey

def Seed.carry (s : Seed F) (r i : ℕ) := (s.pool r).filter fun e => seamKey e = i

variable (P : Input F x y h D T r g W)

def entry (v : P.diagram.V) := (P.stationRank v, P.inspect v)

def seed (c : P.Occupied) : Seed F :=
  ⟨P.hostRank c.val.1, List.ofFn fun i => P.entry (P.grid.label c i)⟩

theorem seed_rows (c : P.Occupied) : (P.seed c).rows.toFinset = (P.grid.stations c).image P.entry := by
  ext v
  simp only [seed, List.mem_toFinset, List.mem_ofFn, mem_image]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (Grid.number _ _ i).property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(Grid.number P.grid.stationRank _).symm ⟨i, hi⟩, by simp [Grid.label]⟩

private theorem carried (e : P.Edges) (j : P.grid.Seam) : e ∈ P.grid.carries j ↔
    P.grid.cell (P.grid.src e) = j.val.1 ∧ P.grid.cell (P.grid.dst e) = j.val.2 := by
  simp [Grid.carries]

private theorem belongs (e : P.grid.Seam) (c : P.Occupied) :
    e ∈ P.grid.ports c ↔ e.val.1 = c ∨ e.val.2 = c := by simp [Grid.ports]

variable (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem seed_use (v : P.diagram.V) (hv : P.grid.cell v = c) :
    (P.seed c).use r (P.entry v) = (P.grid.uses v).image P.packetRank := by
  subst c
  exact P.inspect_packets H hr v

theorem seed_pool (e : ℕ) :
    e ∈ (P.seed c).pool r ↔ ∃ i, P.incidentPacket c i ∧ P.packetRank i = e := by
  simp only [Seed.pool, seed_rows, mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    have eq : P.grid.cell v = c := by simpa [Grid.stations] using hv
    rw [P.seed_use H hr c v eq] at he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    refine ⟨i, ?_, rfl⟩
    rcases (mem_filter.mp hi).2 with ht|ht
    · exact .inl ((congrArg P.grid.cell ht).trans eq)
    · exact .inr ((congrArg P.grid.cell ht).trans eq)
  · rintro ⟨i, hi, rfl⟩
    have go (v : P.diagram.V) (hv : P.grid.cell v = c) (ht : i ∈ P.grid.uses v) :
        ∃ z, (∃ j ∈ P.grid.stations c, P.entry j = z) ∧ P.packetRank i ∈ (P.seed c).use r z := by
      refine ⟨P.entry v, ⟨v, by simp [Grid.stations, hv], rfl⟩, ?_⟩
      rw [P.seed_use H hr _ _ hv]; exact mem_image_of_mem _ ht
    exact hi.elim (fun h => go _ h (by simp [Grid.uses])) (fun h => go _ h (by simp [Grid.uses]))

theorem packet_homes (e : P.Edges) : homes (P.packetRank e) =
    (P.grid.cellRank (P.grid.cell (P.grid.src e)), P.grid.cellRank (P.grid.cell (P.grid.dst e))) := by
  simp [homes, packetRank, nodeRank, H.supplied, hr, grid]

private theorem seam_nodes {i j : P.Edges} (hi : P.incidentPacket c i) (hj : P.incidentPacket c j)
    (e : seamKey (P.packetRank i) = seamKey (P.packetRank j)) :
    P.grid.cell (P.grid.src i) = P.grid.cell (P.grid.src j) ∧ P.grid.cell (P.grid.dst i) = P.grid.cell (P.grid.dst j) := by
  simp only [seamKey, P.packet_homes H hr, Nat.pair_eq_pair] at e
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  exact ⟨Subtype.ext (Prod.ext (H.hosts _ a.2 a'.2 e.1) (a.1.trans a'.1.symm)),
    Subtype.ext (Prod.ext (H.hosts _ b.2 b'.2 e.2) (b.1.trans b'.1.symm))⟩

theorem packet_seam {i : P.Edges} {e : P.grid.Seam} (hi : i ∈ P.grid.carries e) :
    seamKey (P.packetRank i) = P.grid.seamRank e := by
  obtain ⟨h₁, h₂⟩ := ((P.carried _ _).mp hi)
  simp only [seamKey, P.packet_homes H hr, h₁, h₂, Grid.seamRank]

theorem seed_seams : (P.seed c).seams r = (P.grid.ports c).image P.grid.seamRank := by
  ext i
  simp only [Seed.seams, mem_image, mem_filter, seed_pool P H hr c]
  constructor
  · rintro ⟨_, ⟨⟨e, he, rfl⟩, ne⟩, rfl⟩
    rw [P.packet_homes H hr] at ne
    let v := P.grid.cell (P.grid.src e)
    let w := P.grid.cell (P.grid.dst e)
    let j : P.grid.Seam := ⟨(v, w), fun eq => ne (congrArg P.grid.cellRank eq), e, rfl, rfl⟩
    exact ⟨j, (P.belongs _ _).mpr he, (P.packet_seam H hr ((P.carried _ _).mpr ⟨rfl, rfl⟩)).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have use : P.incidentPacket c j := by
      unfold incidentPacket; rw [hj, hj']; exact (P.belongs _ _).mp he
    refine ⟨_, ⟨⟨j, use, rfl⟩, ?_⟩, P.packet_seam H hr ((P.carried _ _).mpr ⟨hj, hj'⟩)⟩
    obtain ⟨a, b⟩ := P.endpoints_atHost hr c j use
    rw [P.packet_homes H hr]
    intro eq
    apply e.property.1
    rw [← hj, ← hj']
    exact Subtype.ext (Prod.ext (H.hosts _ a.2 b.2 eq) (a.1.trans b.1.symm))

theorem seed_carry (e : P.grid.Seam) (he : e ∈ P.grid.ports c) :
    (P.seed c).carry r (P.grid.seamRank e) = (P.grid.carries e).image P.packetRank := by
  have hit (i : P.Edges) (hi : i ∈ P.grid.carries e) : P.incidentPacket c i := by
    unfold incidentPacket
    rw [((P.carried _ _).mp hi).1, ((P.carried _ _).mp hi).2]
    exact (P.belongs _ _).mp he
  ext x
  simp only [Seed.carry, mem_filter, seed_pool P H hr c, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have hm : j ∈ P.grid.carries e := (P.carried _ _).mpr ⟨hj, hj'⟩
    obtain ⟨a, b⟩ := P.seam_nodes H hr c hi (hit j hm) (h.trans (P.packet_seam H hr hm).symm)
    exact ⟨i, (P.carried _ _).mpr ⟨a.trans hj, b.trans hj'⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hit i hi, rfl⟩, P.packet_seam H hr hi⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Canonical station order from an unordered set of local records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Sphere Finset
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def arrange (color : ℕ) (rows : Finset (ℕ × StationView F)) : Seed F :=
  ⟨color, List.ofFn fun i => (Grid.number Prod.fst rows i).val⟩

theorem seed_arrange (P : Input F x y h D T r g W) (H : P.LocalRanks) (c : P.Occupied) :
    P.seed c = arrange (P.hostRank c.val.1) ((P.grid.stations c).image P.entry) := by
  let A := (P.grid.stations c).image P.entry
  let f := Grid.number Prod.fst A
  have inj : Set.InjOn Prod.fst (↑A : Set (ℕ × StationView F)) := by
    intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact congrArg P.entry (H.station c hi hj e)
  have h₁ : (P.seed c).rows.Pairwise (fun x y => x.1 < y.1) := by
    apply List.pairwise_ofFn.mpr
    exact fun _ _ h => (Grid.number_lt (H.station c) _ _).mpr h
  have h₂ : (List.ofFn fun i => (f i).val).Pairwise (fun x y => x.1 < y.1) :=
    List.pairwise_ofFn.mpr fun _ _ h => (Grid.number_lt inj _ _).mpr h
  have eqn : (P.seed c).rows = List.ofFn (fun i => (f i).val) := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) h₁ h₂
    apply (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr
    intro x
    rw [← List.mem_toFinset, seed_rows, List.mem_ofFn]
    exact ⟨fun h => ⟨f.symm ⟨x, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (f i).property⟩
  exact congrArg (Seed.mk _) eqn

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Deterministic recovery of the one-species wiring pattern -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def Seed.ordered (s : Seed F) (r : ℕ) := (s.seams r).sort (· ≤ ·)

def Seed.lists (s : Seed F) (r : ℕ) :=
  s.rows.map (s.use r) ++ (s.ordered r).map (s.carry r)

def Seed.names (s : Seed F) (r i : ℕ) := ((s.lists r).getD i ∅).sort (· ≤ ·)

def Seed.agree (s : Seed F) (r : ℕ) {k : ℕ} (w : Fin k → ℕ) (f : Plant.Bits w) : Prop :=
  ∀ i j (u : Fin (w i)) (v : Fin (w j)),
    (s.names r i).getD u 0 = (s.names r j).getD v 0 → f i u = f j v

variable (P : Input F x y h D T r g W) (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem ordered_seams : (P.seed c).ordered r = List.ofFn (fun i => P.grid.seamRank (P.grid.seam c i)) := by
  rw [Seed.ordered, P.seed_seams H hr c, ← Grid.number_keys (H.seam hr c)]
  rfl

private theorem seed_lists : (P.seed c).lists r = List.ofFn (fun i => (P.grid.mark c i).image P.packetRank) := by
  unfold Seed.lists
  rw [P.ordered_seams H hr c]
  simp only [seed, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Grid.mark_label]
    exact P.seed_use H hr c _ (P.grid.label_cell c i)
  | right i =>
    rw [Fin.append_right, Grid.mark_seam]
    exact P.seed_carry H hr c _ (Grid.number _ _ i).property

theorem seed_names (i : P.grid.Index c) :
    (P.seed c).names r i = List.ofFn (fun j => P.packetRank (Grid.number P.packetRank (P.grid.mark c i) j).val) := by
  rw [Seed.names, P.seed_lists H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt,
    Option.getD_some]
  exact (Grid.number_keys (H.mark hr c i)).symm

theorem seed_width (i : P.grid.Index c) :
    ((P.seed c).names r i).length = P.grid.width c i := by
  rw [P.seed_names H hr, List.length_ofFn]; rfl

theorem seed_agree (f : Plant.Bits (P.grid.width c)) :
    P.grid.Agree c f ↔ (P.seed c).agree r (P.grid.width c) f := by
  let n (i : P.grid.Index c) := Grid.number P.grid.packetRank (P.grid.mark c i)
  have key (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      ((P.seed c).names r i).getD u 0 = P.grid.packetRank (n i u).val := by
    have he : u.val < (P.grid.mark c i).card := u.isLt
    rw [P.seed_names H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos he, Option.getD_some]
    rfl
  have read (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      Grid.read P.grid.packetRank (P.grid.mark c i) (f i) (n i u).val = f i u := by
    unfold Grid.read
    erw [dif_pos (n i u).property]
    exact congrArg (f i) ((n i).symm_apply_apply u)
  constructor
  · intro h i j u v e
    rw [key, key] at e
    have eq : (n i u).val = (n j v).val := H.packet hr c
      (P.grid.touches c i (n i u).property) (P.grid.touches c j (n j v).property) e
    rw [← read i u, ← read j v, ← eq]
    exact h _ _ _ (n i u).property (eq.symm ▸ (n j v).property)
  · intro h i j e he hf
    simp only [Grid.read, dif_pos he, dif_pos hf]
    apply h
    erw [key, key]
    simp [n]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Choosing a planting program from local data -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g ℓ n m : ℕ} {W : ℝ}

structure Seed.Identifies (s : Seed F) (r : ℕ) (p : Pattern K D g n) : Prop where
  stations : p.1.val = s.rows.length
  ports : p.2.1.val = (s.ordered r).length
  width : ∀ i, (p.2.2.1.val i).val = (s.names r i.val).length
  rule : ∀ x, p.2.2.2 x = if s.agree r _ x then 1 else 0

omit [Field F] [Algebra K F] in
theorem Seed.Identifies.unique {s : Seed F} {r : ℕ} {p q : Pattern K D g n}
    (a : s.Identifies r p) (c : s.Identifies r q) : p = q := by
  obtain ⟨i, j, u, f⟩ := p
  obtain ⟨k, l, v, h⟩ := q
  have e : i = k := Fin.ext (a.stations.trans c.stations.symm)
  subst k
  have e : j = l := Fin.ext (a.ports.trans c.ports.symm)
  subst l
  have e : u = v := Subtype.ext (funext fun i => Fin.ext ((a.width i).trans (c.width i).symm))
  subst v
  have e : f = h := funext fun x => (a.rule x).trans (c.rule x).symm
  rw [e]

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

def planAt (K : Type) [Field K] (c : P.Occupied) : Pattern K D g (probes ℓ D) :=
  pattern (P.grid.template K P.weight c) (P.probe_width sc c)
    (P.stations_bound c) (P.ports_bound sc.Rpos c)

omit [Field F] [Algebra K F] in
theorem seed_identifies (hc : P.LocalRanks) (c : P.Occupied) :
    (P.seed c).Identifies (d * b) (P.planAt sc K c) := by
  refine ⟨?_, ?_, fun i => (P.seed_width hc sc.Rpos c i).symm, ?_⟩
  · exact List.length_ofFn.symm
  · rw [P.ordered_seams hc sc.Rpos, List.length_ofFn]; rfl
  · intro f
    change (if P.grid.Agree c f then (1 : K) else 0) = _
    simp only [P.seed_agree hc sc.Rpos c f]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Panel.Wave -/

/-!
# Emission of a terminal configuration

Reindex the species into equally sized chunks, retain the selector and
motion wires inside each diagram, then pad and route the resulting
bundles on a common block host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds
open Sphere Surface Finset
open SphereScale (Scales chunks budget q)
open Sphere.Layout (Key Sharing Alphabet Place item)
open scoped Classical

variable {F Z X : Type} [Field F] {x y : Wire} {H D T b d g r t ℓ m : ℕ} {W : ℝ}
  {P : Input F x y H D T (d * b) g W} {Y : Alphabet P.Occupied}

section Chunked
variable {z : Stage F (chunks ℓ D * r) (chunks ℓ D * t) Z P.Occupied P.grid.Seam X}
  {A : Key.Source Y x y z} (h : P.FinalBounds A ℓ m) (sc : Scales g ℓ D T m b d)

abbrev geometry : (Key.share z A).Geo P (Sharing.allocation g ℓ) where
  site := Function.Embedding.subtype _
  near e := ⟨(h.near e).1.symm, (h.near e).2⟩
  count v := (h.positions v).trans sc.room_le
  chunks := sc.chunks_le
  degree := (Sharing.Geo.Raw.slots_fit sc le_rfl).2.2
  frozen := P.fixed (z := z)
  left := h.left
  right := h.right

omit [Field F] in
theorem raw (ht : chunks ℓ D * t = d) :
    (geometry h sc).Raw ℓ m b d z.scene.level
      (fun i => thinStation (item z.scene.cell i)) (fun k => k.isLeft) := by
  have hex (i : Place z.scene.cell) : (Key.share z A).exteriorLoad i = P.exterior A i := by
    unfold Sharing.exteriorLoad exterior
    congr!
  refine ⟨?_, h.seams, h.seamEnergy, h.energy, h.collected, h.collectors, ?_, ?_,
    h.light, h.heavy, h.aux, h.residue, ?_, ?_, ?_, ?_⟩
  · simpa only [Occupied, Fintype.card_coe] using P.occupied
  · simpa only [hex] using h.extMax
  · simpa only [hex] using h.extSquare
  · exact fun v => (Key.card_filter _ _).trans (h.keys v)
  · apply Key.width_le
    · intro i
      refine (h.selector i).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast (Nat.le_mul_of_pos_right (d * b) sc.apos).trans sc.lower
    · intro j hj
      rw [ht]
      exact sc.hidden_width j (h.hidden j hj)
  · rintro (v | j) hj
    · exact h.selector v
    · contradiction
  · intro i hi j hj
    have hh := hi.2 _ (Key.mem_filter.mp hj)
    cases j <;> exact hh

end Chunked

variable {z : Stage F r t Z P.Occupied P.grid.Seam X} {A : Key.Source Y x y z}

abbrev profileType {E V : Type} [Fintype E] [Fintype V] {M r t : ℕ}
    (C : V → Surface.Cell F (M * r) (M * t) Z E X) (e : E → ℕ) :
    Fintype (Layout.Profile C e) := inferInstance

theorem emit (h : P.FinalBounds A ℓ m) (sc : Scales g ℓ D T m b d)
    {r' t' a u : ℕ} (hr : r = chunks ℓ D * r') (ht : t = chunks ℓ D * t')
    (ha : r = d * b) (hb : t = d) (hD : D = 2 ^ a) (hu : 0 < u)
    (hu' : u * D ^ (terminalExponent g ℓ) ≤ T) :
    ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y H u) (c : I → F),
      Fintype.card I ≤ P.termsBound ℓ m ∧
      (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m (A.init x y j)) ∧
      ∀ i, Concentrated P (Q i) (terminalExponent g ℓ) a ℓ := by
  subst r t
  have hD' : 4 ≤ D := le_trans (by decide) sc.bound
  let G := geometry h sc
  have hraw := raw h sc hb
  have hc := hraw.budgets sc ha hb rfl le_rfl a
  let I := Layout.Profile z.scene.cell z.scene.level
  refine ⟨I, profileType _ _, fun p => G.output hD hD' p m hu, Layout.Profile.sign,
    hraw.term_count sc rfl h.positions, ?_, ?_⟩
  · intro x y
    have he := G.sum_output hD hD' (e := z.scene.level) m hu x y
    refine he.trans ?_
    have ht := Key.sum_stack Y (chunks ℓ D * t') z.hidden (A.init x y) (z.scene.value m)
    refine Eq.trans ?_ (ht.trans ?_)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
  · exact fun p => G.concentrated hD hD' hc p m hu le_rfl hu'

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds
end

/-! # The terminal diagrams of a local expansion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Sphere Surface SphereScale Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (sc : Scales g ℓ D T m b d)

theorem final_bounds (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
    (z : P.Configuration p)
    (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)
    (hs : z.Stopped) : P.FinalBounds (P.shared p s hz sc.Rpos) ℓ m := by
  let A := P.shared p s hz sc.Rpos
  have hlarge : 100 ≤ budget g := (by have := budget_large g; omega)
  have hW : 0 ≤ W := le_trans (by positivity) P.occupied
  have hb : P.FinalBounds A ℓ m := by
    refine P.reached_bounds p s sc hz hs A (fun _ => rfl) (fun _ => rfl)
      (fun i => P.draw_collector p s hz (.inl i)) (fun i => P.draw_collector p s hz (.inr i))
      ?_ ?_ (P.selector_le p sc)
    · intro i _
      have he : P.drawLoad p s hz i ≤ 100 * D * T := by exact_mod_cast P.draw_max p s hz i
      exact he.trans (by gcongr)
    · have he := P.draw_fixed_squares p s hz
      refine le_trans ?_ (show W * T ≤ budget g * W * T by
        gcongr
        exact le_mul_of_one_le_left hW (by exact_mod_cast (show 1 ≤ budget g by omega)))
      refine le_trans (le_of_eq ?_) he
      let e : {i : Layout.Place z.scene.cell // P.fixed i} ≃
          {i : Layout.Place z.scene.cell // (Layout.item z.scene.cell i).label.role = .collector} :=
        Equiv.refl _
      exact Fintype.sum_equiv e (fun i => (P.exterior A i.val : ℝ) ^ 2)
        (fun i => (P.drawLoad p s hz i.val : ℝ) ^ 2) (fun _ => rfl)
  exact hb

include sc in
theorem terminal {a : ℕ} (hD : D = 2 ^ a) {u : ℕ} (hu : 0 < u)
    (hu' : u * D ^ (terminalExponent g ℓ) ≤ T) :
    ∀ s (z : P.Configuration p),
      (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z →
      z.Valid (D ^ 5) → z.Stopped → P.Emitted p z u (terminalExponent g ℓ) a := by
  intro s z hz _ hs
  have hb := P.final_bounds p sc s z hz hs
  obtain ⟨j, hj⟩ := sc.divides
  have hdb : d * b = chunks ℓ D * (j * b) := by rw [hj, mul_assoc]
  exact hb.emit sc hdb hj rfl rfl hD hu hu'

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Uniform local concentration from the sphere price -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

/-- The host bound is chosen before the subdivision, the field threshold
before the scale, and the packet width before the diagram. -/
theorem local_law {k : Type} [Field k] [Finite k]
    (sync : Prices.SharedPrice (AlgebraicClosure k)) (ℓ : ℕ) : LocalLaw k ℓ := by
  intro g _
  refine ⟨Input.terminalExponent g ℓ, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * SphereScale.budget g)] with a ha
  let D := 2 ^ a
  have hD : 2 * SphereScale.budget g ≤ D := ha.trans Nat.lt_two_pow_self.le
  obtain ⟨K, _, _, _, p, l, b, _, _, hc⟩ := SphereScale.choose (ℓ := ℓ) k sync hD
  obtain ⟨A, hA⟩ := SphereScale.stack g ℓ D (p ^ l) b
  refine ⟨A, K, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [hc] with T hT
  obtain ⟨d, sc, hK⟩ := hT
  refine ⟨d * b, sc.Rpos, sc.smallR, ?_⟩
  intro F _ _ _ hF u hu hu' x y h W P
  have : CharP F p := charP_of_injective_algebraMap' K p
  obtain ⟨kit⟩ := P.tools_exist sc hK
  exact hA sc F K p l rfl hF P kit u _ a (P.terminal kit sc rfl hu hu')

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset Function
open scoped Classical

variable {V : Type} [Fintype V]

/-- A symmetric family of closed neighborhoods admits a coloring
with one color per possible neighbor. -/
theorem distinguish (B : V → Finset V) (d : ℕ) (hd : ∀ i, (B i).card ≤ d)
    (sym : ∀ i j, j ∈ B i → i ∈ B j) :
    ∃ color : V → Fin (d + 1), ∀ i j, j ∈ B i → color i = color j → i = j := by
  have h (s : Finset V) : ∃ color : V → Fin (d + 1),
      ∀ i ∈ s, ∀ j ∈ s, j ∈ B i → color i = color j → i = j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      have bound : ((B a).image f).card < (univ : Finset (Fin (d + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (hd a))
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card bound
      refine ⟨update f a c, fun i hi j hj hm h => ?_⟩
      by_cases h₁ : i = a
      · subst i
        by_contra ne
        rw [update_self, update_of_ne (Ne.symm ne)] at h
        exact hc (h.symm ▸ mem_image_of_mem f hm)
      by_cases h₂ : j = a
      · subst j
        rw [update_self, update_of_ne h₁] at h
        exact (hc (h ▸ mem_image_of_mem f (sym i a hm))).elim
      rw [update_of_ne h₁, update_of_ne h₂] at h
      exact hf i ((mem_insert.mp hi).resolve_left h₁) j ((mem_insert.mp hj).resolve_left h₂) hm h
  obtain ⟨f, hf⟩ := h univ
  exact ⟨f, fun i j => hf i (mem_univ i) j (mem_univ j)⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring Finset
open scoped Classical
variable {m d : ℕ} (g : B m → B d → B m)

def ball (r : ℕ) (x : B m) := univ.image (expand r g x)

theorem mem_ball (r : ℕ) (x y : B m) : y ∈ ball g r x ↔ Reach g r x y := by
  simp only [ball, mem_image, mem_univ, true_and, mem]

theorem card_ball (r : ℕ) (x : B m) : (ball g r x).card ≤ 2 ^ ((d + 1) * r) := by
  exact card_image_le.trans_eq (by simp)

theorem color (r : ℕ) (hg : ∀ i j, g i j ≠ i → ∃ l, g (g i j) l = i) :
    ∃ c : B m → Fin (2 ^ ((d + 1) * r) + 1), ∀ i j, Reach g r i j → c i = c j → i = j := by
  have h := Sphere.Surface.Local.distinguish (ball g r) _ (card_ball g r)
    (fun i j h => (mem_ball _ _ _ _).mpr (((mem_ball _ _ _ _).mp h).symm hg))
  simpa only [mem_ball] using h

theorem Reach.join {g : B m → B d → B m} {x y z : B m} {r t : ℕ}
    (h : Reach g r x y) (h' : Reach g t y z) : Reach g (r + t) x z := by
  induction r generalizing x with
  | zero => simpa [show x = y from h] using h'
  | succ r ih =>
    obtain ⟨u, hx, hu⟩ := h
    rw [Nat.succ_add]
    exact ⟨u, hx, ih hu⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

section
/-!
# Local coordinates on a host shared by independent networks

An occupied vertex is a host position and a block number. Different
blocks never share a seam. Colors distinguish the bounded neighborhood
of each host position independently of the number of blocks.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Coloring Assembly

structure Atlas (V E : Type) (m d h : ℕ) where
  coord : V ↪ B m × B h
  graph : B m → B d → B m
  reciprocal : ∀ i j, graph i j ≠ i → ∃ l, graph (graph i j) l = i
  src : E → V
  dst : E → V
  links : Function.Injective (fun i => (src i, dst i))
  adjacent : ∀ i, (coord (src i)).2 = (coord (dst i)).2 ∧
    ∃ j, graph (coord (src i)).1 j = (coord (dst i)).1

variable {V E : Type} {m d h q R : ℕ}

namespace Atlas

variable (a : Atlas V E m d h)

def near (R : ℕ) (x y : V) : Prop :=
  (a.coord x).2 = (a.coord y).2 ∧ Neighborhood.Reach a.graph R (a.coord x).1 (a.coord y).1

theorem near.refl (R : ℕ) (x : V) : a.near R x x :=
  ⟨rfl, Neighborhood.Reach.refl _ _ _⟩

theorem near_edge (i : E) : a.near 1 (a.src i) (a.dst i) :=
  ⟨(a.adjacent i).1, _, .inr (a.adjacent i).2, rfl⟩

variable {a} {x y z : V} {r s : ℕ}

theorem near.symm (e : a.near r x y) : a.near r y x :=
  ⟨e.1.symm, e.2.symm a.reciprocal⟩

theorem near.join (e : a.near r x y) (f : a.near s y z) : a.near (r + s) x z :=
  ⟨e.1.trans f.1, e.2.join f.2⟩

theorem near.mono (e : a.near r x y) (h : r ≤ s) : a.near s x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact e.join (.refl a k y)

end Atlas

structure Palette (a : Atlas V E m d h) (R q : ℕ) where
  color : B m → Fin q
  valid : ∀ x y, Neighborhood.Reach a.graph R x y → color x = color y → x = y

theorem Atlas.palette (a : Atlas V E m d h) (R : ℕ) :
    Nonempty (Palette a R (2 ^ ((d + 1) * R) + 1)) := by
  obtain ⟨c, h⟩ := Neighborhood.color a.graph R a.reciprocal
  exact ⟨c, h⟩

namespace Palette
variable {a : Atlas V E m d h} (c : Palette a R q)

def mark (v : V) := c.color (a.coord v).1

def edge (i : E) := (c.mark (a.src i), c.mark (a.dst i))

theorem distinguish {x y : V} (h : a.near R x y) (e : c.mark x = c.mark y) : x = y :=
  a.coord.injective (Prod.ext (c.valid _ _ h.2 e) h.1)

theorem injective_at {x u v : V} {r : ℕ} (h : r + r ≤ R)
    (hu : a.near r x u) (hv : a.near r x v) (e : c.mark u = c.mark v) : u = v :=
  c.distinguish ((hu.symm.join hv).mono h) e

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# A unique coloring certified by local predecessor checks

At each host the choice of a fresh color depends only on colors
at smaller neighboring addresses. Uniqueness avoids a multiplicity
factor when the certificate is summed in positive characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood

open Finset Coloring

variable {m d q : ℕ}

private theorem free (f : B q → Option (B (q + 1))) : ∃ c, ∀ j, f j ≠ some c := by
  let v j := (f j).getD 0
  have bound : (univ.image v).card < (univ : Finset (B (q + 1))).card := by
    apply card_image_le.trans_lt
    simp [pow_succ]
  obtain ⟨c, _, h⟩ := exists_mem_notMem_of_card_lt_card bound
  refine ⟨c, fun j e => h (mem_image.mpr ⟨j, mem_univ _, ?_⟩)⟩
  simp only [v, e, Option.getD_some]

def choose (f : B q → Option (B (q + 1))) : B (q + 1) := (free f).choose

abbrev paletteSize (d r : ℕ) := 2 ^ ((d + 1) * r + 1)

variable (g : B m → B d → B m) (r : ℕ)

def tone (i : B m) : Fin (paletteSize d r) :=
  choose fun j => if _h : expand r g i j < i then some (tone (expand r g i j)) else none
termination_by i.val

def correct (t : B m → Fin (paletteSize d r)) (i : B m) : Prop :=
  t i = choose fun j => if expand r g i j < i then some (t (expand r g i j)) else none

theorem tone_correct (i : B m) : correct g r (tone g r) i := by
  unfold correct
  conv_lhs => rw [tone]
  rfl

theorem correct_iff (t : B m → Fin (paletteSize d r)) :
    (∀ i, correct g r t i) ↔ t = tone g r := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [show t i = _ from h i, show tone g r i = _ from tone_correct g r i]
      congr 1
      funext j
      split_ifs with he
      · rw [ih _ he]
      · rfl
  · rintro rfl; exact tone_correct g r

theorem tone_separates (reciprocal : ∀ i j, g i j ≠ i → ∃ k, g (g i j) k = i) (i j : B m)
    (edge : Reach g r i j) (he : tone g r i = tone g r j) : i = j := by
  have diff (i j : B m) (h : Reach g r i j) (lt : j < i) : tone g r i ≠ tone g r j := by
    obtain ⟨k, hk⟩ := mem.mpr h
    let f l := if expand r g i l < i then some (tone g r (expand r g i l)) else none
    intro eq
    have bad := (free f).choose_spec k
    change f k ≠ some (choose f) at bad
    apply bad
    rw [show choose f = tone g r i from (tone_correct g r i).symm, eq]
    simp [f, hk, lt]
  rcases lt_trichotomy i j with h|h|h
  · exact (diff j i (edge.symm reciprocal) h he.symm).elim
  · exact h
  · exact (diff i j edge h he).elim

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

/-! # Preparing the local checks of a guessed host coloring -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring
variable {m q d t : ℕ} (F : Type) [Field F]

abbrev Colors (m q : ℕ) := Format.vec m (.addr (q + 1))
abbrev Entry (q : ℕ) := Format.pair .bit (.addr (q + 1))
abbrev Check (q : ℕ) := Format.vec q (Entry q)
abbrev Checks (m q : ℕ) := Format.vec m (Check q)

def previous (x : (Rows m q).obj × (Colors m q).obj) : (Checks m q).obj :=
  fun i j => (decide (x.1 i j < x.1 i 0), x.2 (x.1 i j))

private theorem cheap_previous (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (.pair (Rows m q) (Colors m q)) (Checks m q) previous 22 := by
  let A := Format.pair (Rows m q) (Colors m q)
  have hq' : q + 1 ≤ t := Nat.lt_two_pow_self.trans_le hq
  have hw : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [A, Rows, Colors, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    rw [Format.width_addr]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add (Nat.mul_le_mul hq hm) hq').trans ?_)
    ring_nf; omega
  have base := Cheap.id F hw
  have col (i : B q) := base.fst.comp (column F hm hq i)
  have get := Cheap.lookup F m t (.addr (q + 1)) hm (by rw [Format.width_addr]; exact hq')
  have lt : Cheap F 0 t (.pair (.addr m) (.addr m)) .bit (fun z => decide (z.1 < z.2)) 3 := by
    refine ⟨_, numeric_lt F m, ?_⟩
    rw [Format.width_pair, Format.width_addr, Format.width_bit]
    ring_nf; omega
  have bit (i : B q) : Cheap F m t A (.vec m (Entry q)) (fun x j => previous x j i) 16 := by
    have read := (base.snd.pair (col i)).comp get
    have test := ((col i).pair (col 0)).zip.comp (Cheap.map _ fun _ => lt)
    exact (test.pair read).zip.mono (by decide)
  have all := Cheap.share _ bit hq
  let B := Format.vec q (.vec m (Entry q))
  have bounds : (Checks m q).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Checks, Check, Entry, Format.width_vec, Format.width_pair]
    rw [Format.width_bit, Format.width_addr]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul hq (Nat.add_le_add_left hq' 1)).trans ?_
    ring_nf; omega
  have hb : B.width = (Checks m q).width := by simp only [B, Checks, Check, Format.width_vec]; ring
  have flip : Cheap F m t B (Checks m q) (fun a i j => a j i) 4 :=
    Cheap.project F (hb.le.trans bounds) bounds (fun z => (z.2.1, z.1, z.2.2)) (fun _ _ => rfl)
  exact (all.comp flip).mono (by decide)

def prepareColor (r : ℕ) (x : (Rows m d).obj × (Colors m ((d + 1) * r)).obj) :=
  previous (expand r x.1, x.2)

theorem cheap_color (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (.pair (Rows m d) (Colors m ((d + 1) * r)))
      (Checks m ((d + 1) * r)) (prepareColor r) 210 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have hw : (Format.pair (Rows m d) (Colors m q)).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Rows, Colors, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    rw [Format.width_addr]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add (Nat.mul_le_mul hd hm) (Nat.lt_two_pow_self.trans_le hq)).trans ?_)
    ring_nf; omega
  have base := Cheap.id F hw
  have h := ((base.fst.comp (cheap F m d r hr)).pair base.snd).comp (cheap_previous F hm hq)
  exact h.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

/-! # An exact host-coloring network with no high-arity labels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u m d q r : ℕ} {L : Set (Table F)}

private def colorOf (a : (Check q).obj) : (Format.addr (q + 1)).obj := (a 0).2

private def weight (a : (Check q).obj) : F :=
  if colorOf a = choose (fun i => if (a i).1 then some (a i).2 else none) then 1 else 0

private theorem weight_spec (g : (Rows m d).obj) (t : (Colors m ((d + 1) * r)).obj) (i : B m) :
    weight (F := F) (prepareColor r (g, t) i) = if correct g r t i then 1 else 0 := by
  by_cases h : correct g r t i
  · rw [if_pos h, weight, if_pos]
    simp only [colorOf, prepareColor, previous, origin, decide_eq_true_eq]
    exact h
  · rw [if_neg h, weight, if_neg]
    simp only [colorOf, prepareColor, previous, origin, decide_eq_true_eq]
    exact h

private theorem weights (g : (Rows m d).obj) (t : (Colors m ((d + 1) * r)).obj) :
    ∏ i, weight (F := F) (prepareColor r (g, t) i) = if t = tone g r then 1 else 0 := by
  simp only [weight_spec (F := F) g t]
  by_cases h : t = tone g r
  · simp [h, tone_correct]
  rw [if_neg h, ← correct_iff] at *
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

private theorem small {A B : Format} (hu : 3 ≤ u) (f : A.obj → B.obj → F) :
    Kernel F u L A B f (32 * 2 ^ (A.width + B.width)) := by
  intro a b i j
  obtain ⟨v, h, hv⟩ := Net.dense a b (fun x y => f (view A i x) (view B j y))
  obtain ⟨s, hs, h⟩ := h.includeWide (L := L) hu
  have ha := (Fintype.card_congr i).trans (card_slots a)
  have hb := (Fintype.card_congr j).trans (card_slots b)
  exact ⟨s, by rw [← ha, ← hb] at hv; unfold Format.width; omega, h⟩

private theorem small_action {A B : Format} (hu : 3 ≤ u) (f : A.obj → B.obj) (w : A.obj → F) :
    Action F u L A B f w (32 * 2 ^ (A.width + B.width)) := small hu _

private theorem collapse {A C : Format} (hu : 3 ≤ u) (f : A.obj → C.obj)
    {a : (A.pair C).obj → C.obj} {w : (A.pair C).obj → F} {n : ℕ}
    (h : Action F u L (A.pair C) C a w n)
    (ha : ∀ x y, a (x, y) = y) (hw : ∀ x y, w (x, y) = if y = f x then 1 else 0) :
    Map F u L A C f (n + 4 * C.width) := by
  let _ := Fintype.ofFinite C.obj
  have hs := Kernel.sum_hidden hu h
  simp only [ha, hw, sum_ite_eq', mem_univ, ite_true] at hs
  simpa only [Map, eq_comm] using hs

def paintCost (m d r : ℕ) :=
  let q := (d + 1) * r
  4 * (2 ^ m * (100 + (m + 2 ^ q)) ^ 210) + 2 ^ m * (32 * 2 ^ ((Check q).width + q + 1)) + 4 * (Colors m q).width

/-- Only the host count, not the number of blocks, multiplies the
long-address work. Invalid colorings have weight zero. -/
theorem paint (m d r : ℕ) (hr : 0 < r) (hu : 3 ≤ u) :
    Map F u L (Rows m d) (Colors m ((d + 1) * r)) (fun g => tone g r) (paintCost m d r) := by
  let q := (d + 1) * r
  let A := Rows m d
  let C := Colors m q
  let D := Format.addr (q + 1)
  let B := Check q
  obtain ⟨n, h, hn⟩ := cheap_color F m d r hr
  have step : Action F u L B D colorOf weight (32 * 2 ^ (B.width + q + 1)) := by
    rw [Nat.add_assoc, ← show D.width = q + 1 from Format.width_addr _]
    exact small_action hu _ _
  have cells := Action.vec (A := B) (B := D) (fun _ : Coloring.B m => colorOf)
    (fun _ => weight) (fun _ => step)
  have both := cells.pre (Map.circuit (L := L) hu h)

  have size : 4 * n + 2 ^ m * (32 * 2 ^ (B.width + q + 1)) + 4 * C.width ≤ paintCost m d r := by
    unfold paintCost; dsimp only [B, C, q]; omega
  apply Map.mono (collapse (A := A) (C := C) hu (fun g => tone g r) both ?_ ?_) size
  · intro g t
    funext i
    simp only [Function.comp_apply, colorOf, prepareColor, previous, origin]
  · intro g t
    simp only [Function.comp_apply, weights]
    by_cases h : t = tone g r
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

/-! # Naming occupied vertices and their incident seams by local colors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {V E : Type} {m d h q R U : ℕ} {a : Atlas V E m d h}

def Atlas.touches (a : Atlas V E m d h) (U : ℕ) (v : V) (i : E) :=
  a.near U v (a.src i) ∨ a.near U v (a.dst i)

theorem Atlas.touches.near {v : V} {i : E} (h : a.touches U v i) :
    a.near (U + 1) v (a.src i) ∧ a.near (U + 1) v (a.dst i) := by
  rcases h with h | h
  · exact ⟨h.mono (by omega), h.join (a.near_edge i)⟩
  · exact ⟨h.join (a.near_edge i).symm, h.mono (by omega)⟩

variable [Fintype V] [Fintype E]

private def names {B : Type} (f : V → B) (p : V → Prop) := (univ.filter p).image f

private theorem mem_names {B : Type} {f : V → B} {p : V → Prop} {b : B} :
    b ∈ names f p ↔ ∃ x, p x ∧ f x = b := by simp [names]

private def address {B : Type} (f : V → B) (p : V → Prop) : ↥(names f p) ↪ V where
  toFun i := (mem_names.mp i.property).choose
  inj' i j h := Subtype.ext ((mem_names.mp i.property).choose_spec.2.symm.trans
    ((congrArg f h).trans (mem_names.mp j.property).choose_spec.2))

private theorem addr_spec {B : Type} (f : V → B) (p : V → Prop) (i : names f p) :
    p (address f p i) ∧ f (address f p i) = i.val := (mem_names.mp i.property).choose_spec

namespace Palette

variable (c : Palette a R q) (U : ℕ) (v : V)

def vertices := names c.mark (a.near U v)
def labels := names c.edge (a.touches U v)
def vertex : ↥(c.vertices U v) ↪ V := address c.mark (a.near U v)
def seam : ↥(c.labels U v) ↪ E := address c.edge (a.touches U v)

def center : c.vertices U v := ⟨c.mark v, mem_names.mpr ⟨v, .refl _ _ _, rfl⟩⟩

omit [Fintype E] in
theorem vertex_spec (j : c.vertices U v) :
    a.near U v (c.vertex U v j) ∧ c.mark (c.vertex U v j) = j.val := addr_spec _ _ j

omit [Fintype V] in
theorem seam_spec (j : c.labels U v) :
    a.touches U v (c.seam U v j) ∧ c.edge (c.seam U v j) = j.val := addr_spec _ _ j

variable {U v} (hr : 2 * U + 2 ≤ R)
include hr

omit [Fintype E] in
theorem center_eq : c.vertex U v (c.center U v) = v :=
  c.injective_at (by omega) (c.vertex_spec ..).1 (.refl _ _ _) (c.vertex_spec ..).2

omit [Fintype E] in
theorem vertex_range {w : V} : w ∈ Set.range (c.vertex U v) ↔ a.near U v w := by
  constructor
  · rintro ⟨i, rfl⟩; exact (c.vertex_spec ..).1
  · intro hw
    let j : c.vertices U v := ⟨c.mark w, mem_names.mpr ⟨w, hw, rfl⟩⟩
    exact ⟨j, c.injective_at (by omega) (c.vertex_spec ..).1 hw (c.vertex_spec ..).2⟩

omit [Fintype V] in
theorem seam_range {i : E} : i ∈ Set.range (c.seam U v) ↔ a.touches U v i := by
  constructor
  · rintro ⟨j, rfl⟩; exact (c.seam_spec ..).1
  · intro hi
    let j : c.labels U v := ⟨c.edge i, mem_names.mpr ⟨i, hi, rfl⟩⟩
    obtain ⟨hj, he⟩ := c.seam_spec U v j
    refine ⟨j, a.links (Prod.ext ?_ ?_)⟩
    · exact c.injective_at (by omega) hj.near.1 hi.near.1 (congrArg Prod.fst he)
    · exact c.injective_at (by omega) hj.near.2 hi.near.2 (congrArg Prod.snd he)

/-- Initiators of the same color have no shared vertex or incident seam. -/
theorem separate {w : V} (hn : v ≠ w) (he : c.mark v = c.mark w) :
    Disjoint (Set.range (c.vertex U v)) (Set.range (c.vertex U w)) ∧
      Disjoint (Set.range (c.seam U v)) (Set.range (c.seam U w)) := by
  have no (z : V) (h : a.near (U + 1) v z) (k : a.near (U + 1) w z) : False :=
    hn (c.distinguish ((h.join k.symm).mono (by omega)) he)
  refine ⟨Set.disjoint_left.mpr (fun z h k => ?_), Set.disjoint_left.mpr (fun j h k => ?_)⟩
  · exact no z (((c.vertex_range hr).mp h).mono (by omega)) (((c.vertex_range hr).mp k).mono (by omega))
  · exact no _ ((c.seam_range hr).mp h).near.1 ((c.seam_range hr).mp k).near.1

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Restricting the motion data to a colored neighborhood -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F V E K N T X J L : Type} {r t m d h q R U g : ℕ}
  {a : Atlas V E m d h}

structure Incident (G : Record F r t V E K N) (a : Atlas V E m d h) : Prop where
  loopless : ∀ e, a.src e ≠ a.dst e
  endpoints : ∀ v e, e ∈ (G.ports v).map Prod.fst ↔ a.src e = v ∨ a.dst e = v

theorem Matches.incident {G : Record F r t V E K N} {ref : Reference J L N V E T X}
    {β : V ⊕ ℕ → K} {s : Stage F r t T V E X} (h : Matches ref.world β s G)
    (hl : s.Layout a.src a.dst g) : Incident G a := by
  refine ⟨hl.loopless, fun v e => ?_⟩
  have he := h.ports v
  change s.ports v = (G.ports v).map id at he
  rw [List.map_id] at he
  rw [← he]
  exact hl.incident v e

namespace Palette

variable [Fintype V] [Fintype E] (c : Palette a R q) (U : ℕ) (v : V)

abbrev Region (F : Type) (r t : ℕ) (K N : Type) :=
  Record F r t ↥(c.vertices U v) ↥(c.labels U v) K N

def localPorts (l : List (E × F)) : List (↥(c.labels U v) × F) :=
  l.filterMap (fun y => if h : c.edge y.1 ∈ c.labels U v then some (⟨c.edge y.1, h⟩, y.2) else none)

def extract (G : Record F r t V E K N) : c.Region U v F r t K N where
  rows i := G.rows (c.vertex U v i)
  ports i := c.localPorts U v (G.ports (c.vertex U v i))
  level i := G.level (c.seam U v i)
  footprint i := G.footprint (c.vertex U v i)

variable {U v} (hr : 2 * U + 2 ≤ R)
include hr

omit [Fintype V] in
private theorem ports_eq (l : List (E × F)) (hl : ∀ x ∈ l, a.touches U v x.1) :
    (c.localPorts U v l).map (Prod.map (c.seam U v) id) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i, hi⟩ := (c.seam_range hr).mpr (hl x (by simp))
    have e : c.edge x.1 = i.val := by rw [← hi, (c.seam_spec U v i).2]
    rw [localPorts, List.filterMap_cons]
    simp only [e, i.property, ↓reduceDIte, List.map_cons]
    change (c.seam U v i, x.2) :: (c.localPorts U v l).map _ = x :: l
    rw [hi, ih (fun y hy => hl y (.tail _ hy))]

variable {G : Record F r t V E K N}

theorem view (hl : Incident G a) : View G (c.vertex U v) (c.seam U v) (c.extract U v G) := by
  refine ⟨fun _ => rfl, fun i => ?_, fun _ => rfl, fun _ => rfl⟩
  symm
  apply c.ports_eq hr
  intro x hx
  have near := (c.vertex_spec U v i).1
  rcases (hl.endpoints _ _).mp (List.mem_map_of_mem hx) with e|e
  · exact .inl (e.symm ▸ near)
  · exact .inr (e.symm ▸ near)

theorem covers (hl : Incident G a) : Covers (c.extract U v G).ports (c.center U v) U := by
  let f := c.vertex U v
  let k := c.seam U v
  let H := c.extract U v G
  have e := c.view hr (v := v) hl
  have go (n b : ℕ) (i : c.vertices U v) (hb : b + n ≤ U) (hi : a.near b v (f i)) :
      Covers H.ports i n := by
    induction n generalizing b i with
    | zero => trivial
    | succ n ih =>
      intro x hx
      have h' : (k x.1, x.2) ∈ G.ports (f i) := by
        rw [e.ports]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨w, ne, edge, other⟩ : ∃ w, w ≠ f i ∧ a.near 1 (f i) w ∧
          k x.1 ∈ (G.ports w).map Prod.fst := by
        let j := k x.1
        rcases (hl.endpoints _ _).mp (List.mem_map.mpr ⟨_, h', rfl⟩) with hp|hp
        · rw [← hp]
          exact ⟨a.dst j, (hl.loopless j).symm, a.near_edge j, (hl.endpoints _ _).mpr (.inr rfl)⟩
        · rw [← hp]
          exact ⟨a.src j, hl.loopless j, (a.near_edge j).symm, (hl.endpoints _ _).mpr (.inl rfl)⟩
      obtain ⟨i', he⟩ := (c.vertex_range hr).mpr ((hi.join edge).mono (by omega : b + 1 ≤ U))
      subst w
      rw [e.ports] at other
      obtain ⟨_, hmem, he⟩ := List.mem_map.mp other
      obtain ⟨⟨u, y⟩, hmem', rfl⟩ := List.mem_map.mp hmem
      have hsame := k.injective he
      subst u
      exact ⟨i', y, fun eq => ne (congrArg f eq), hmem', ih (b + 1) i' (by omega) (hi.join edge)⟩
  exact go U 0 (c.center U v) (by omega) (by unfold f; rw [c.center_eq hr]; exact .refl a 0 v)

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# A deterministic wave lookup on colored regions

The complete input to the local kernel is a panel indexed by host
colors and ordered pairs of colors. A panel does not contain the
ambient graph or the interpretation of its local names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open scoped Classical
variable {F V E X T J L K N : Type} {m d h q R U r t n : ℕ}

structure Panel (F : Type) (r t q U : ℕ) (K N : Type) where
  vertices : Finset (Fin q)
  edges : Finset (Fin q × Fin q)
  center : vertices
  input : Record F r t vertices edges K N
  pos : F
  fresh : Fin (U + 1) → K

namespace Panel

variable (a : Panel F r t q U K N)

def key (j : ℕ) := a.fresh ⟨min j U, by omega⟩
def safe := Covers a.input.ports a.center U

variable [Field F] [Fintype F] (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)

def action : Script F r t a.vertices a.edges K N :=
  if e : a.safe then (a.input.run p l g H U M D hF a.center a.pos a.key e).choose
    else Script.pure a.input

theorem spec (e : a.safe) :
    let s := a.action p l g H M D hF
    s.Ordered a.key 0 U ∧ s.Runs a.input (p ^ l) g H U M D a.center a.pos ∧
      Fintype.card s.I ≤ breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) := by
  rw [action, dif_pos e]
  exact (a.input.run p l g H U M D hF a.center a.pos a.key e).choose_spec

abbrev Kernel (F : Type) (r t q : ℕ) (K N : Type) :=
  Σ (v : Finset (Fin q)) (e : Finset (Fin q × Fin q)), Script F r t v e K N

def kernel : Kernel F r t q K N :=
  ⟨a.vertices, a.edges, a.action p l g H M D hF⟩

end Panel

namespace Palette
variable [Fintype V] [Fintype E] {a : Atlas V E m d h} (c : Palette a R q)

def panel (U : ℕ) (G : Record F r t V E K N) (v : V) (z : F) (ν : ℕ → K) : Panel F r t q U K N :=
  ⟨c.vertices U v, c.labels U v, c.center U v, c.extract U v G, z, fun i => ν i.val⟩

variable [Field F] [Fintype F] (hr : 2 * U + 2 ≤ R) (G : Record F r t V E K N) (hG : Incident G a)
  (ref : Reference J L N V E T X) (p l g H M D : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (v : Fin n ↪ V) (z : Fin n → F) (ν : V → ℕ → K)

def wave (i : Fin n) : Command F r t T V E X K N (p ^ l) g H U M D ref.key where
  vertices := c.vertices U (v i)
  edges := c.labels U (v i)
  ref := ref.region (c.vertex U (v i)) (c.seam U (v i))
  shared := rfl
  input := c.extract U (v i) G
  action := (c.panel U G (v i) (z i) (ν (v i))).action p l g H M D hF
  start := c.center U (v i)
  pos := z i
  runs := ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).2.1

local notation "C" => c.wave hr G hG ref p l g H M D hF v z ν

theorem prepared (color : ∀ i j, c.mark (v i) = c.mark (v j)) : Wave.Prepared C G ref :=
  ⟨⟨fun i j h => (c.separate hr (v.injective.ne h) (color i j)).1,
    fun i j h => (c.separate hr (v.injective.ne h) (color i j)).2⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun i => c.view hr (v := v i) hG⟩

theorem wave_target (i : Fin n) : (C i).target = (v i, z i) := by
  exact Prod.ext (c.center_eq hr) rfl

theorem wave_ordered (i : Fin n) : (C i).action.Ordered (ν (v i)) 0 U := by
  have hh := ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).1
  intro j
  obtain ⟨bound, h⟩ := hh j
  refine ⟨bound, fun k => ?_⟩
  rw [zero_add] at bound
  have hk : k.val ≤ U := k.isLt.le.trans bound
  have e := h k
  simp only [Panel.key, panel, zero_add, min_eq_left hk] at e
  rw [zero_add]
  exact e

theorem wave_bound (i : Fin n) : Fintype.card (C i).action.I ≤
    breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) :=
  ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).2.2

/-- Includes the index type, multiplicities, coefficients, output
records and allocation order. Equal panels have identical kernels. -/
theorem wave_kernel (i : Fin n) :
    (⟨c.vertices U (v i), c.labels U (v i), (C i).action⟩ : Panel.Kernel F r t q K N) =
      (c.panel U G (v i) (z i) (ν (v i))).kernel p l g H M D hF := rfl

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end


