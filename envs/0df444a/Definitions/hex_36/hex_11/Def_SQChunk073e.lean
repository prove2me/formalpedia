-- Prove2me | Definitions.hex_36.hex_11.Def_SQChunk073e
-- name    : SQChunk073e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:48:55.382378+00:00
-- url     : https://prove2.me/theorems/3611610d-1594-50df-9cf3-4603e9c0d1fe
-- title:
--   SQChunk073e
-- statement:
--   SQChunk073e is a chunk in the square-exponent development, the final 073 successor importing only the published Def_SQChunk072e2 module. It develops the last stage of the square-exponent assembly, completing the outer, sweep and terminal estimates toward the final exponent bound.

import Definitions.hex_46.hex_d3.Def_SQChunk072e2

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Move -/

section
/-! # The local product at a rotor and its gathering trees -/

namespace OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
open Spectral.Packet

variable {F A : Type} [Field F] [Fintype A] {Y w n : ℕ}
  (R : Rotor F Y w) (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
  (lane : A → Fin n × Fin w) (inj : Function.Injective (fun a => (p a, lane a)))
  (route : ∀ a, σ (lane a).1 (p a) = q a)

theorem treeRule_entry (b : Bool) (v : R.Hardware) (x y : A → Bool) (u : PathEdge w A → Bool) :
    (R.treeRule p lane b).entry () v x y u =
      (Rule.path F (fun k a => R.walk b (p a) (lane a).2 k) (Nat.clog 2 w + 1)).entry () v x y u :=
  rfl

/-- At a hardware port the path variable on the first edge gives
the unique allowed value of the intermediate bit. -/
theorem deployRule_entry (v : R.Hardware) (x y : A → Bool) (u : R.Supply A n → Bool) :
    let s := fun e => u (.inl (0, e))
    let t := fun e => u (.inr (.inr (0, e)))
    (R.deployRule p q σ lane inj route).entry () v x y u =
      (R.treeRule p lane false).entry () v s x (u ∘ Sum.inl) *
        ((R.layerRule p q σ lane inj route).entry () v s t (u ∘ Sum.inr ∘ Sum.inl) *
          (R.treeRule q lane true).entry () v t y (u ∘ Sum.inr ∘ Sum.inr)) := by
  intro s t
  let f := R.treeRule p lane false
  let g := R.layerRule p q σ lane inj route
  let h := R.treeRule q lane true
  have hs := Rule.series_eval f.reverse (g.series h) v x y u s (by
    intro a ha _ e he
    exact Rule.path_head (K := F) (fun j e => R.walk false (p e) (lane e).2 j) v a x _ ha e he)
  have ht := Rule.series_eval g h v s y (u ∘ Sum.inr) t (by
    intro a _ ha e he
    exact Rule.path_head (K := F) (fun j e => R.walk true (q e) (lane e).2 j) v a y _ ha e he)
  rw [ht] at hs
  exact hs

end OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
end

/-! # Reindexing a layer of a programmed rotor -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule
open scoped Classical
variable {F S A B E : Type} [Field F] [Fintype S] [Fintype A] [Fintype B]

def fill (i : A → E) (x : A → Bool) (a : E) :=
  if ha : ∃ b, i b = a then x ha.choose else false

theorem fill_eval (i : A → E) (x : A → Bool) (hi : Function.Injective i) (a : A) :
    fill i x (i a) = x a := by
  have ht := show ∃ b, i b = i a from ⟨a, rfl⟩
  simp only [fill, dif_pos ht, hi ht.choose_spec]

theorem fill_map (i : A → E) (j : B → E) (hi : Function.Injective i)
    (e : A ≃ B) (he : ∀ a, i a = j (e a)) (x : A → Bool) (y : B → Bool)
    (hx : ∀ a, x a = y (e a)) : fill i x = fill j y := by
  have hj : Function.Injective j := by
    intro b c hh
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨d, rfl⟩ := e.surjective c
    rw [← he, ← he, hi.eq_iff] at hh
    rw [hh]
  funext v
  by_cases ht : ∃ a, i a = v
  · obtain ⟨a, rfl⟩ := ht
    rw [fill_eval i x hi, he, fill_eval j y hj, hx]
  have ht' : ¬∃ b, j b = v := by
    rintro ⟨b, h⟩
    exact ht ⟨e.symm b, by rw [he, e.apply_symm_apply, h]⟩
  simp only [fill, ht, ht', dite_false]

theorem path_map (n : ℕ) (P : ℕ → A → S) (Q : ℕ → B → S) (e : A ≃ B)
    (hp : ∀ k a, P k a = Q k (e a)) (v : S) (x y : A → Bool) (z : Fin n × A → Bool)
    (x' y' : B → Bool) (z' : Fin n × B → Bool)
    (hx : ∀ a, x a = x' (e a)) (hy : ∀ a, y a = y' (e a)) (hz : ∀ i a, z (i, a) = z' (i, e a)) :
    (Rule.path F P n).entry () v x y z = (Rule.path F Q n).entry () v x' y' z' := by
  have left (i : Fin (n + 1)) a :
      Fin.cons (α := fun _ => A → Bool) x (Function.curry z) i a =
        Fin.cons (α := fun _ => B → Bool) x' (Function.curry z') i (e a) := by
    induction i using Fin.cases <;> simp [hx, hz]
  have right (i : Fin (n + 1)) a :
      Fin.snoc (α := fun _ => A → Bool) (Function.curry z) y i a =
        Fin.snoc (α := fun _ => B → Bool) (Function.curry z') y' i (e a) := by
    induction i using Fin.lastCases <;> simp [hy, hz]
  simp only [path_entry, left, right, hp]
  congr! 2 with i
  constructor
  · intro h b; obtain ⟨a, rfl⟩ := e.surjective b; exact h a
  · exact fun h a => h _

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule

namespace OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
open Spectral.Packet
open scoped Classical
variable {F A B : Type} [Field F] [Fintype A] [Fintype B] {Y w n : ℕ} (R : Rotor F Y w)

private def plug (p : A → Fin Y) (lane : A → Fin n × Fin w) (a : A) : Σ _ : Fin n, Fin Y × Fin w :=
  ⟨(lane a).1, p a, (lane a).2⟩

variable (p q : A → Fin Y) (p' q' : B → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
  (l : A → Fin n × Fin w) (l' : B → Fin n × Fin w)
  (hi : Function.Injective (fun a => (p a, l a))) (hr : ∀ a, σ (l a).1 (p a) = q a)
  (hi' : Function.Injective (fun a => (p' a, l' a))) (hr' : ∀ a, σ (l' a).1 (p' a) = q' a)

theorem layer_map (e : A ≃ B) (hp : ∀ a, p a = p' (e a)) (hl : ∀ a, l a = l' (e a))
    (v : R.Hardware) (x y : A → Bool) (x' y' : B → Bool) (z : R.LayerEdge n → Bool)
    (hx : ∀ a, x a = x' (e a)) (hy : ∀ a, y a = y' (e a)) :
    (R.layerRule p q σ l hi hr).entry () v x y z =
      (R.layerRule p' q' σ l' hi' hr').entry () v x' y' z := by
  have he : Function.Injective (plug p l) := by
    intro a b hab
    simp only [plug, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hab
    exact hi (Prod.ext hab.2.1 (Prod.ext hab.1 hab.2.2))
  have ht : ∀ a, plug p l a = plug p' l' (e a) := by intro a; simp only [plug, hp, hl]
  have hx' := Rule.fill_map _ _ he e ht x x' hx
  have hy' := Rule.fill_map _ _ he e ht y y' hy
  let f := Rule.parallel_one (fun t : Fin n => (R.packet (σ t)).rule)
  let g := f.place (fun t => (Sum.inl t.2 : R.Hardware))
  change g.entry () v (Rule.fill (plug p l) x) (Rule.fill (plug p l) y) z =
    g.entry () v (Rule.fill (plug p' l') x') (Rule.fill (plug p' l') y') z
  rw [hx', hy']

def supplyMap {m : ℕ} (e : A ≃ B) (hn : n = m) : R.Supply A n → R.Supply B m
  | .inl (j, a) => .inl (j, e a)
  | .inr (.inl ⟨i, b⟩) => .inr (.inl ⟨i.cast hn, b⟩)
  | .inr (.inr (j, a)) => .inr (.inr (j, e a))

theorem deploy_map {m : ℕ} (σ' : Fin m → Equiv.Perm (Fin Y)) (l' : B → Fin m × Fin w)
    (hi' : Function.Injective (fun a => (p' a, l' a))) (hr' : ∀ a, σ' (l' a).1 (p' a) = q' a)
    (e : A ≃ B) (hn : n = m) (hp : ∀ a, p a = p' (e a)) (hq : ∀ a, q a = q' (e a))
    (hl : ∀ a, ((l a).1.cast hn, (l a).2) = l' (e a)) (hc : ∀ i, σ i = σ' (i.cast hn))
    (v : R.Hardware) (x y : A → Bool) (z : R.Supply A n → Bool) (x' y' : B → Bool)
    (z' : R.Supply B m → Bool)
    (hx : ∀ a, R.root false (p a) = v → x a = x' (e a))
    (hy : ∀ a, R.root true (q a) = v → y a = y' (e a))
    (hz : ∀ i, (R.supply p q l i).1 = v ∨ (R.supply p q l i).2 = v →
      z i = z' (R.supplyMap e hn i)) :
    (R.deployRule p q σ l hi hr).entry () v x y z =
      (R.deployRule p' q' σ' l' hi' hr').entry () v x' y' z' := by
  subst m
  have hσ : σ = σ' := funext hc
  subst σ'
  have hl' : ∀ a, l a = l' (e a) := hl
  have hh := (R.deployRule p q σ l hi hr).local' () v x y z (x' ∘ e) (y' ∘ e)
    (z' ∘ R.supplyMap e rfl) hx hy hz
  rw [hh, deployRule_entry, deployRule_entry]
  apply congrArg₂ (·*·)
  · rw [treeRule_entry, treeRule_entry]
    apply Rule.path_map _ _ _ e
    · intro k a; simp only [hp, hl']
    · intro; rfl
    · intro; rfl
    · intro _ _; rfl
  apply congrArg₂ (·*·)
  · exact R.layer_map p q p' q' σ l l' hi hr hi' hr' e hp hl' v _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  rw [treeRule_entry, treeRule_entry]
  apply Rule.path_map _ _ _ e
  · intro k a; simp only [hq, hl']
  · intro; rfl
  · intro; rfl
  · intro _ _; rfl

end OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
end

/-! # Evaluating one site's contribution in a parallel delivery -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule

open scoped Classical

theorem select_entry_equiv {K S A B E : Type} [Field K] [Fintype S] [Fintype A] [Fintype B]
    [Fintype E] {D : B → S × S} {W : E → S × S} (h : Rule K D (fun _ : Unit => W))
    (i : A ≃ B) (v : S) (x y : A → Bool) (z : E → Bool) :
    (h.select i.toEmbedding).entry () v x y z = h.entry () v (x ∘ i.symm) (y ∘ i.symm) z := by
  have he (x : A → Bool) : fill i x = x ∘ i.symm := by
    funext b
    obtain ⟨a, rfl⟩ := i.surjective b
    simp only [fill_eval i x i.injective, Function.comp_apply, Equiv.symm_apply_apply]
  rw [← he, ← he]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule

namespace OAI.LinearAlgebra.MatrixExponent.Packing.Delivery
open Spectral.Packet Finset
open scoped Classical

variable {P U X W F : Type} [Fintype P] [Field F] [Fintype X] [Fintype U]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem deploy_entry (v : X) (t : R.Hardware) (x y : {e // good e} → Bool) (z : d.Wires R → Bool) :
    (d.deployRule R).entry () (v, t) x y z =
      (R.deployRule (d.inputAt v) (d.outputAt v) (d.config v) (d.lane v) (d.input v)
        (d.routes v)).entry () t (fun e => if e.val.2 then y e.val.1 else x e.val.1)
        (fun e => z (.inr e.val.1)) (fun b => z (.inl ⟨v, b⟩)) := by
  let s : Finset (Σ _ : X, R.Hardware) := univ.filter fun b => (b.1, b.2) = (v, t)
  have hs : s = {⟨v, t⟩} := by ext ⟨i, j⟩; simp [s]
  dsimp only [s] at hs
  simp only [deployRule, Rule.join_outputs, Rule.select_entry_equiv, Rule.place, hs, prod_singleton]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Packing.Delivery
end

/-! # Closure rules for compressed reset factors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule
open Assembly.History.Reset Classical

variable {F S E U : Type} [Field F] [Fintype S] [Fintype E] [Fintype U]
  {D : E → S × S} {W : U → S × S}

/-- Every way of plugging named bits or zero into this site gives
a product of trivalent factors. -/
def Simple (h : Rule F D (fun _ : Unit => W)) : Prop :=
  ∀ (J : Type) [Fintype J] (v : S) (x y : E → Option J) (z : U → Option J),
    (fun a => h.entry () v (readBit J a ∘ x) (readBit J a ∘ y) (readBit J a ∘ z)) ∈ simple F J

namespace Simple
variable {h : Rule F D (fun _ : Unit => W)}

theorem congr {D' W'} (hh : Simple h) (hd : D = D') (hw : W = W') :
    Simple (h.congr hd (congrArg (fun t _ => t) hw)) := by
  subst D' W'
  exact hh

theorem place {T : Type} [Fintype T] (hh : Simple h) (g : S → T) : Simple (h.place g) := by
  intro J _ v x y z
  exact prod_simple (Finset.univ.filter (fun w => g w = v)) _ (fun w _ => hh J w x y z)

theorem select {B : Type} [Fintype B] (hh : Simple h) (e : B ↪ E) : Simple (h.select e) := by
  intro J _ v x y z
  let fill (p : B → Option J) (i : E) := if hi : ∃ b, e b = i then p hi.choose else none
  have ext (a : J → Bool) (p : B → Option J) :
      (fun i => if hi : ∃ b, e b = i then readBit J a (p hi.choose) else false) =
        readBit J a ∘ fill p := by
    funext i
    unfold Function.comp fill
    split_ifs <;> rfl
  convert hh J v (fill x) (fill y) z using 1
  funext a
  rw [← ext, ← ext]
  rfl

theorem partition (G : E → Prop) [DecidablePred G] {Z : Type} [Fintype Z] {V : Z → S × S}
    {hf : Rule F (fun e : {i // G i} => D e.val) (fun _ : Unit => W)}
    {hg : Rule F (fun e : {i // ¬G i} => D e.val) (fun _ : Unit => V)}
    (f : Simple hf) (g : Simple hg) : Simple (Rule.partition G D hf hg) := by
  intro J _ v x y z
  exact (simple F J).mul_mem (f J v (x ∘ Subtype.val) (y ∘ Subtype.val) (z ∘ Sum.inl))
    (g J v (x ∘ Subtype.val) (y ∘ Subtype.val) (z ∘ Sum.inr))

theorem parallel {K : Type} [Fintype K] {S E U : K → Type}
    [∀ k, Fintype (S k)] [∀ k, Fintype (E k)] [∀ k, Fintype (U k)]
    {D : (k : K) → E k → S k × S k} {W : (k : K) → U k → S k × S k}
    {h : ∀ k, Rule F (D k) (fun _ : Unit => W k)} (hs : ∀ k, Simple (h k)) :
    Simple (Rule.parallel_one h) := by
  rintro J _ ⟨k, v⟩ x y z
  exact hs k J v (x ∘ Sigma.mk k) (y ∘ Sigma.mk k) (z ∘ Sigma.mk k)

theorem join_outputs {a b : E × Bool → S}
    {h : Rule F (fun e => (a e, b e)) (fun _ : Unit => W)} (hh : Simple h) :
    Simple h.join_outputs := by
  intro J _ v x y z
  let p (e : E × Bool) := if e.2 then y e.1 else x e.1
  convert hh J v p (fun e => z (.inr e.1)) (z ∘ Sum.inl) using 1
  funext a
  have he : readBit J a ∘ p = fun e => if e.2 then readBit J a (y e.1) else readBit J a (x e.1) := by
    funext e
    simp only [Function.comp_apply, p]
    split_ifs <;> rfl
  rw [he]
  rfl

end Simple

theorem path_simple (D : ℕ → E → S) (n : ℕ) : (Rule.path F D n).Simple := by
  intro J _ v x y z
  let a : Fin (n + 1) → E → Option J := Fin.cons x (Function.curry z)
  let b : Fin (n + 1) → E → Option J := Fin.snoc (Function.curry z) y
  let t := Finset.univ.filter (fun p : Fin (n + 1) × E => D p.1.val p.2 = v)
  have h := prod_simple t _ (fun p _ => check_simple (F := F) (a p.1 p.2) (b p.1 p.2))
  convert h using 1
  funext g
  rw [path_entry, Finset.prod_ite_zero, Finset.prod_const_one]
  have ha (i : Fin (n + 1)) e :
      Fin.cons (α := fun _ => E → Bool) (readBit J g ∘ x) (Function.curry (readBit J g ∘ z)) i e =
        readBit J g (a i e) := by induction i using Fin.cases <;> simp [a]
  have hb (i : Fin (n + 1)) e :
      Fin.snoc (α := fun _ => E → Bool) (Function.curry (readBit J g ∘ z)) (readBit J g ∘ y) i e =
        readBit J g (b i e) := by induction i using Fin.lastCases <;> simp [b]
  simp only [ha, hb, t, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule
end

/-! # Trivalent factors of a deployed rotor -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
open Assembly.History.Reset Spectral.Packet Classical
variable {F A : Type} [Field F] [Fintype A] {Y w n : ℕ}
  (R : Rotor F Y w)

theorem packet_simple (σ : Equiv.Perm (Fin Y)) : (R.packet σ).rule.Simple := by
  intro J _ v x y z
  let f : RotorEnd Y w R.E → Option J
    | .inl (false, i, j) => x (i, j)
    | .inl (true, i, j) => y (σ.symm i, j)
    | .inr (.inl i) => z i
    | .inr (.inr i) => z i
  apply local_table _ (fun i : {q // R.pos q = v} => f i.val) (R.degree v)
  intro a b he
  apply (R.packet σ).rule.local'
  · rintro ⟨i, j⟩ h
    exact he ⟨.inl (false, i, j), h⟩
  · rintro ⟨i, j⟩ h
    simpa only [f, Function.comp_apply, Equiv.symm_apply_apply] using he ⟨.inl (true, σ i, j), h⟩
  · rintro e (h|h)
    · exact he ⟨.inr (.inl e), h⟩
    · exact he ⟨.inr (.inr e), h⟩

variable (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
  (lane : A → Fin n × Fin w) (inj : Function.Injective (fun a => (p a, lane a)))
  (route : ∀ a, σ (lane a).1 (p a) = q a)

theorem layer_simple : (R.layerRule p q σ lane inj route).Simple := by
  unfold layerRule
  apply Rule.Simple.congr
  apply Rule.Simple.place
  apply Rule.Simple.select
  exact Rule.Simple.parallel (fun t => R.packet_simple (σ t))
  rfl

theorem tree_simple (b : Bool) : (R.treeRule p lane b).Simple := by
  intro J _ v x y z
  simp only [treeRule_entry]
  exact Rule.path_simple _ _ J v x y z

theorem deploy_simple : (R.deployRule p q σ lane inj route).Simple := by
  intro J _ v x y z
  let s := fun e => z (.inl (0, e))
  let t := fun e => z (.inr (.inr (0, e)))
  have h₁ := R.tree_simple p lane false J v s x (z ∘ Sum.inl)
  have h₂ := R.layer_simple p q σ lane inj route J v s t (z ∘ Sum.inr ∘ Sum.inl)
  have h₃ := R.tree_simple q lane true J v t y (z ∘ Sum.inr ∘ Sum.inr)
  convert (simple F J).mul_mem h₁ ((simple F J).mul_mem h₂ h₃) using 1
  funext a
  exact R.deployRule_entry p q σ lane inj route v _ _ _

end OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
end

/-! # The load pays for visible spans, hidden bundles and inherited histories -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring Packing Finset
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

theorem loaded_bound : push q.owner (Function.uncurry G.load) v ≤ 89 * B' :=
  (le_add_of_nonneg_right (by positivity)).trans (q.load v)

theorem hidden_bound : (Fintype.card (Hidden q v) : ℝ) * u ≤ 89 * B' := by
  let f := fun e => Prod.map q.owner q.owner (G.pair e)
  have hk : Fintype.card (Hidden q v) ≤ degree f v + degree q.supply v := by
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum, degree_sum,
      Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, ← sum_add_distrib]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro e _
      simp [ends, arityCost, f, HostNet.pair]
      apply le_of_eq; congr
    · apply sum_le_sum
      intro e _
      by_cases he : q.supply e = (v, v) <;> simp [ends, he, arityCost]
  have hold : (degree f v : ℝ) * u ≤ push q.owner (Function.uncurry G.load) v := by
    unfold f
    rw [degree_map, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hj : q.owner j = v
    · simp only [if_pos hj]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    · simp [hj]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_add, add_mul]
  exact (add_le_add_left hold _).trans (q.load v)

variable (hu : ∀ j, u ≤ p.toPresentation.borderWidth j)

include hu in
theorem width_floor (j : Port p q v) : u ≤ width p q v j := by
  rcases j with ⟨j|j, _⟩|j
  · exact hu j
  · exact le_rfl
  · exact le_rfl

include hu in
theorem visible_bound : (Fintype.card (Visible p q v) : ℝ) * u ≤ 89 * B' := by
  have hk : Fintype.card (Visible p q v) * u ≤ (q.contract G.units).arity v := by
    have eq := Fintype.card_congr (visibleBits p q v)
    simp only [Fintype.card_sigma, Fintype.card_fin, Diagram.Port, Fintype.card_sum, card_slots] at eq
    have hl (j : Visible p q v) : u ≤ visibleWidth p q j.val :=
      width_floor p q v hu (.inl j)
    have hh := sum_le_sum (s := univ) (fun j _ => hl j)
    rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hh
    exact hh.trans_eq eq
  rw [← Nat.cast_mul]
  apply (Nat.cast_le.mpr hk).trans (q.arity_contract G.units ?_ v)
  intro i
  exact (le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _)

include p in
private theorem live_cost (c : Live q v → ℝ) (mass : G.V × Cell h → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hc : ∀ w, c w ≤ mass (G.units.place w.val)) :
    (∑ w, c w) ≤ push q.owner mass v := by
  let f (t : G.V × Cell h) := if q.owner t = v then mass t else 0
  let e : Live q v ↪ G.V × Cell h := ⟨fun i => G.units.place i.val, by
    intro i j hij
    change G.units.place i.val = G.units.place j.val at hij
    apply Subtype.ext
    apply p.vertex.injective
    rw [p.vertex_eq, p.vertex_eq, hij]⟩
  have hh : push q.owner mass v = ∑ i, f i := by
    apply sum_congr rfl
    intro i _
    unfold f; congr
  rw [hh]
  calc
    _ ≤ ∑ w, f (e w) := sum_le_sum fun w _ => (hc w).trans_eq (if_pos w.property.2).symm
    _ ≤ _ := by
      rw [← sum_map univ e]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      unfold f
      split <;> first | exact hm i | exact le_rfl

def inherited (o : B S.ℓ ≃ B S.ℓ) := ∑ w : Live q v, Dense.used (o (oldLabel p w.val).1).val

theorem inherited_le (o : B S.ℓ ≃ B S.ℓ) (mass : G.V × Cell h → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (hc : ∀ w, 0 < G.diagram.arity w → (Dense.used (o (oldLabel p w).1).val : ℝ) ≤ mass (G.units.place w)) :
    (inherited p q v o : ℝ) ≤ push q.owner mass v := by
  rw [inherited, Nat.cast_sum]
  exact live_cost p q v _ mass hm fun w => hc w.val w.property.1

include hu in
private theorem live_floor (w : Live q v) : u ≤ G.diagram.arity w.val := by
  have eq := Fintype.card_congr (p.pin w.val)
  simp only [Diagram.Port, Fintype.card_sum, card_slots] at eq
  change G.diagram.arity w.val = Fintype.card (S.LocalPin r (p.vertex w.val)) at eq
  obtain ⟨⟨j, t⟩⟩ := Fintype.card_pos_iff.mp (w.property.1.trans_eq eq)
  let m := oldMap p q v w.val w.property.2
  have hl : u ≤ S.width r (p.vertex w.val, j) :=
    (width_floor p q v hu _).trans_eq (m.size j t.pos)
  rw [eq]
  simp only [Scheme.LocalPin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact hl.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))

include hu in
theorem live_bound : (Fintype.card (Live q v) : ℝ) * u ≤ 89 * B' := by
  have hload (w : Live q v) : (u : ℝ) ≤ Function.uncurry G.load (G.units.place w.val) := by
    let t := G.units.place w.val
    have hv : (G.diagram.arity w.val : ℝ) ≤ push G.units.place (fun i => (G.diagram.arity i : ℝ)) t := by
      unfold push
      refine le_trans ?_ (single_le_sum (fun i _ => by split_ifs <;> positivity) (mem_univ w.val))
      simp [t]
    change _ ≤ G.load t.1 t.2
    rw [G.load_eq t]
    exact ((Nat.cast_le.mpr (live_floor p q v hu w)).trans hv).trans
      ((le_add_of_nonneg_right (mul_nonneg L.pos.le (push_nonneg _ _ L.nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _))))
  have hc := live_cost p q v (fun _ => (u : ℝ)) (Function.uncurry G.load)
    (fun t => G.load_nonneg t.1 t.2) hload
  rw [sum_const, card_univ, nsmul_eq_mul] at hc
  exact hc.trans (loaded_bound q v)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Encoding station references and collecting the new factors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex) {e : ℕ}
  (slot : Port p q v → Addr e) (o : B S.ℓ ≃ B S.ℓ)

def access (g : Addr e → ℕ → Bool) : Tape p q v := fun i j => g (slot i) j.val

private def instruction (i : Live q v) : Control S e :=
  (true, (oldLabel p i.val).2, fun j =>
    if hj : 0 < (original S (oldLabel p i.val)).width j then
      slot ((oldMap p q v i.val i.property.2).slot j hj)
    else .inl 0)

private theorem instruction_eq (i : Live q v) (g : Addr e → ℕ → Bool) :
    prior o (instruction p q v slot i) (o (oldLabel p i.val).1) g =
      previous p q v (access p q v slot g) i := by
  unfold prior
  rw [Equiv.symm_apply_apply]
  unfold instruction previous
  dsimp only [original, access]
  rw [if_pos rfl]
  apply congrArg
  funext j t
  erw [dif_pos t.pos]
  rfl

theorem previous_code (n : Live q v ↪ B e) :
    ∃ c : B e → Control S e, ∃ t : B e → B S.ℓ, Dense.cost t = inherited p q v o ∧
      ∀ g : Addr e → ℕ → Bool,
      (∏ j, prior o (c j) (t j) g) = ∏ i, previous p q v (access p q v slot g) i := by
  let c := Function.extend n (instruction p q v slot) (fun _ => (false, 0, fun _ => Sum.inl 0))
  let t := Function.extend n (fun i => o (oldLabel p i.val).1) (fun _ => 0)
  refine ⟨c, t, ?_, ?_⟩
  · symm
    refine Fintype.sum_of_injective n n.injective _ _ ?_ ?_
    · intro j hj
      simp only [t, Function.extend_apply' _ _ _ hj]
      exact Dense.used_zero
    · intro j
      simp only [t, n.injective.extend_apply]
  · intro g
    symm
    refine Fintype.prod_of_injective n n.injective _ _ ?_ ?_
    · intro j hj
      simp only [c, Function.extend_apply' _ _ _ hj]
      rfl
    · intro j
      simp only [c, t, n.injective.extend_apply]
      exact (instruction_eq p q v slot o j g).symm

private def sourceRef (t : Bool) (i : G.E) : Option (Addr e) :=
  if h : demandSite q i t = v then some (slot (demand p q v i t h)) else none

private def wireRef (i : q.wire) : Option (Addr e) :=
  if h : supplySite q i false = v then some (slot (supply p q v i false h))
  else if h : supplySite q i true = v then some (slot (supply p q v i true h)) else none

theorem created_code (hs : q.rule.Simple) : ∃ c : Tables F (Addr e),
    ∀ g : Addr e → ℕ → Bool,
      (∏ j : Fin u, evaluate F (Addr e) c (fun i => g i j.val)) =
        created p q v (access p q v slot g) := by
  obtain ⟨c, hc⟩ := hs (Addr e) v (sourceRef p q v slot false)
    (sourceRef p q v slot true) (wireRef p q v slot)
  refine ⟨c, fun g => Finset.prod_congr rfl ?_⟩
  intro j _
  let y (i : Addr e) := g i j.val
  have src (t : Bool) : readBit _ y ∘ sourceRef p q v slot t =
      inBits p q v (access p q v slot g) t j := by
    funext i
    unfold Function.comp sourceRef inBits
    split_ifs <;> rfl
  have dest : readBit _ y ∘ wireRef p q v slot =
      outBits p q v (access p q v slot g) j := by
    funext i
    unfold Function.comp wireRef outBits
    split_ifs <;> rfl
  exact (congrFun hc y).trans (by rw [src, src, dest])

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-!
# Existence of a short recipe

The order of the hidden wires and of the previous stations is arbitrary.
Only the lengths of the occupied old labels contribute to the variable
part of a recipe.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex) {e : ℕ}
  (seat : Visible p q v ↪ B e) (o : B S.ℓ ≃ B S.ℓ)

theorem describe (hs : q.rule.Simple)
    (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)
    (hi : Fintype.card (Hidden q v) ≤ 2 ^ e) (hl : Fintype.card (Live q v) ≤ 2 ^ e) :
    ∃ a : Recipe S e, run o u a = localEval p q v seat ∧ Dense.cost a.2 = inherited p q v o := by
  let J := Fintype.equivFin (Hidden q v)
  let slot : Port p q v → Addr e := Sum.map seat (fun i => (J i).castLE hi)
  let b := J.prodCongr (Equiv.refl (Fin u))
  have hread (x : B e → ℕ → Bool) (z : Fin (Fintype.card (Hidden q v)) × Fin u → Bool) :
      access p q v slot (fetch x z) = tape p q v seat x (z ∘ b) := by
    funext j t
    cases j with
    | inl j => rfl
    | inr j =>
      change fetch x z (.inr ((J j).castLE hi)) t.val = z (J j, t)
      have ht : (J j).val < Fintype.card (Hidden q v) ∧ t.val < u := ⟨(J j).isLt, t.isLt⟩
      simp only [fetch, Fin.val_castLE, dif_pos ht]
      rfl
  let n := (Fintype.equivFin (Live q v)).toEmbedding.trans (Fin.castLEEmb hl)
  obtain ⟨c, t, ht, hc⟩ := previous_code p q v slot o n
  obtain ⟨d, hd⟩ := created_code p q v slot hs
  refine ⟨((⟨_, Nat.lt_succ_of_le hi⟩, c, d), t), ?_, ht⟩
  funext x
  rw [eval_formula p q v hn]
  unfold run
  refine Fintype.sum_equiv (b.symm.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro z
  change (∏ j, prior o (c j) (t j) (fetch x z)) *
    (∏ j : Fin u, evaluate F (Addr e) d (fun i => fetch x z i j.val)) = _
  rw [hc, hd, hread]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Recovering the predecessor of each exterior span after a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)

open BatchDescent.Trail

def facePointer : Face p q → Option (B 0 × Stub S)
  | .inl j => some (0, stub (p.vertex j.val.1, j.val.2))
  | .inr _ => none

namespace Allocation
variable {p q} {U : Scheme F} (A : Allocation p q U) (parent : B U.m → B S.m)

/-- A reset never imports an exterior span from a neighbor of the
parent host. All the predecessor pointers therefore have hop zero. -/
def move : Move S U 0 where
  nav i _ := parent i
  read := Function.extend A.span (facePointer p q) (fun _ => none)

@[simp] theorem read_span (j : Face p q) :
    (A.move parent).read (A.span j) = facePointer p q j :=
  A.span_injective.extend_apply (facePointer p q) (fun _ => none) j

theorem read_idle (s : U.Span) (hs : s ∉ Set.range A.span) : (A.move parent).read s = none :=
  Function.extend_apply' (facePointer p q) (fun _ => none) s hs

private theorem previous_span (hp : ∀ w, parent (A.host w) = p.host (q.origin w))
    (j : p.toPresentation.BorderSpan) :
    (A.move parent).previous (A.span (.inl j)) = some (p.vertex j.val.1, j.val.2) := by
  rw [Move.previous, read_span]
  change some ((parent (A.host (q.owner (G.units.place j.val.1)).2),
    (p.vertex j.val.1).2), j.val.2) = _
  rw [hp, q.origin_owner, p.vertex_eq]

private theorem boundary_val {x y : Wire} {G : Diagram F x y} {S : Scheme F}
    {r : S.format.obj} (p : S.Presentation r G) (i : slots x ⊕ slots y) :
    (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem move_agrees {out : U.format.obj} (l : A.Lengths out) (H : A.Agrees l)
    (parent : B U.m → B S.m) (hp : ∀ w, parent (A.host w) = p.host (q.origin w)) :
    (A.move parent).Agrees p.toPresentation (A.posting l H).toPresentation := by
  have he (j : p.toPresentation.BorderBit) :
      ((A.posting l H).toPresentation.boundary (p.toPresentation.exteriorBits j)).val =
        ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ := by
    rw [boundary_val]
    exact A.exposed_pin l H j
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := p.toPresentation.exteriorBits.surjective i
    rw [he, boundary_val, p.toPresentation.border_pin]
    exact ⟨A.previous_span parent hp _, l.used (.inl j.1), rfl⟩
  · intro s hs
    by_cases h : s ∈ Set.range A.span
    · obtain ⟨j|j, rfl⟩ := h
      · let t : p.toPresentation.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
        exact ⟨p.toPresentation.exteriorBits t, congrArg Sigma.fst (he t)⟩
      · rw [read_span] at hs
        cases hs
    · rw [A.read_idle parent s h] at hs
      cases hs

end Allocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Raw.Local -/

/-! # Consistency of the reserved slot of a matched good unit -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {t : Bool} {e : U.G.E} {f : V.G.E}

private theorem addr_aux {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (p q : Cell h) (he : i = j) (hp : p = q) :
    (⟨i, ancestor hi p⟩ : Chart.Address) = ⟨j, ancestor hj q⟩ := by cases he; cases hp; rfl

theorem Agree.address (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.address (U.Z.link e) = Chart.address (V.Z.link f) := by
  have hd := (c.contact r he hf).1.depth
  have hm : U.Z.π (U.G.ix e) = V.Z.π (V.G.ix f) := by rw [c.mix, r.ix]
  exact addr_aux _ _ _ _ hd hm

private theorem drop_addr {k l : ℕ} (b : ℕ) (hg : l = k - b) (x : Cell k) :
    (⟨l, fun i => suffix b x (Fin.cast hg i)⟩ : Chart.Address) = ⟨k - b, suffix b x⟩ := by
  subst l; rfl

theorem Agree.drop_address (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.address (dropContact a (U.Z.link e)) = Chart.address (dropContact a (V.Z.link f)) := by
  let d (p : Chart.Address) : Chart.Address := ⟨p.1 - a, suffix a p.2⟩
  calc
    _ = d (Chart.address (U.Z.link e)) := drop_addr a _ _
    _ = d (Chart.address (V.Z.link f)) := congrArg d (c.address r he hf)
    _ = _ := (drop_addr a _ _).symm

abbrev Fiber (U : Setup S h u a Δ D Y w B') (e : U.G.E) :=
  Dispatch.LinkFiber U.Z.good U.Z.link (U.Z.link e)

private theorem Agree.link_maps (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z)
    (hg : U.Z.good e) (hs : U.Z.group (U.G.ix e) = σ) (p : U.Fiber e) :
    ∃ q : V.Fiber f, linkName U.post p.val.val = linkName V.post q.val.val := by
  obtain ⟨⟨b, hb⟩, hl⟩ := p
  change U.Z.link b = U.Z.link e at hl
  have hc : U.contact b = U.contact e := congrArg Sigma.fst hl
  have hroot : Scheme.side U.G b t = v := by rw [← U.ends, hc, U.ends, he]
  have hleaf : U.Z.leaf ((demands U.G).point b t) = U.Z.leaf ((demands U.G).point e t) := by
    rw [U.Z.routes b hb, U.Z.routes e hg, hl]
  have hgroup : U.Z.group (U.G.ix b) = σ := by
    exact ((U.Z.group_end b t).symm.trans ((congrArg (Site.group a) hleaf).trans
      (U.Z.group_end e t))).trans hs
  obtain ⟨j, hj, hroot', r'⟩ := c.fwd b t hb hgroup hroot
  have heq : V.Z.link j = V.Z.link f := by
    apply Chart.address_inj
    · change V.contact j = V.contact f
      apply unique_contact ((V.ends j t).trans hroot') ((V.ends f t).trans hf)
      rw [V.ends, V.ends, ← r'.label, ← r.label, ← U.ends, ← U.ends, hc]
    · rw [← c.address r' hroot hroot', ← c.address r he hf, hl]
  exact ⟨⟨⟨j, hj⟩, heq⟩, r'.name false⟩

variable [NeZero Y] [NeZero w]

theorem Agree.slot (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z)
    (hg : U.Z.good e) (hg' : V.Z.good f) (hs : U.Z.group (U.G.ix e) = σ) :
    (U.delivery.slot ⟨e, hg⟩).val = (V.delivery.slot ⟨f, hg'⟩).val := by
  have hs' : V.Z.group (V.G.ix f) = σ := by rw [← r.ix, ← c.group, hs]
  let i : U.Fiber e := ⟨⟨e, hg⟩, rfl⟩
  let j : V.Fiber f := ⟨⟨f, hg'⟩, rfl⟩
  have h₁ := linkName_inj U.post U.hu U.Z (U.Z.link e)
  have h₂ := linkName_inj V.post V.hu V.Z (V.Z.link f)
  obtain ⟨p, hp⟩ := Dispatch.equivalent _ _ h₁ h₂ (c.link_maps r he hf hg hs)
    (c.symm.link_maps r.symm hf he hg' hs')
  have hij : p i = j := h₂ ((hp i).trans (r.name false))
  have heq := U.local_delivery.slot_congr V.local_delivery p hp (c.contact r he hf).2 i
  rw [hij] at heq
  exact heq

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # A reset label consists of span headers and one encoded contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring
variable {F : Type} [Field F] {m d h e ℓ cap : ℕ}

/-- Outside the stated span length the decoder sees zeros. -/
def totalize (w : B e → ℕ) (x : Positions w → Bool) (s : B e) (i : ℕ) :=
  if H : i < w s then x ⟨s, ⟨i, H⟩⟩ else false

def pattern (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F)
    (r : (Post.record d e ℓ (.addr cap)).obj) : Pattern F d 0 e where
  width _ t := len (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then decode r.2.2
    (totalize (fun t => len (r.2.1 t).1) (fun i => x i.1 i.2)) else 1

abbrev scheme (m d h e ℓ cap : ℕ) (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F) : Scheme F :=
  ⟨m, d, h, 0, e, Post.width d e ℓ cap, pattern len decode ∘ (Post.record d e ℓ (.addr cap)).serial.symm⟩

variable (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F)
local notation "U" => scheme m d h e ℓ cap len decode

theorem table_eq (out : (U).format.obj) (v : (U).Vtx) (r : (Post.record d e ℓ (.addr cap)).obj)
    (hr : (U).pattern out v = pattern len decode r) (x : (U).LocalPin out v → Bool) :
    (U).table out v x = if r.1 then
      decode r.2.2 (totalize (fun t => (U).width out (v, t)) x) else 1 := by
  have eq (P : Pattern F d 0 e) (he : P = pattern len decode r) (j : B 0)
      (z : Positions (P.width j) → Bool) :
      P.value j (fun s i => z ⟨s, i⟩) =
        if r.1 then decode r.2.2 (totalize (P.width j) z) else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Dictionaries shared by all occurrences in one reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} (S : Scheme F) (u e cap : ℕ)

structure Book (S : Scheme F) (u e cap : ℕ) where
  ord : B S.ℓ ≃ B S.ℓ
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  unit : len (put u) = u

namespace Book

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem dictionary (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 u) = u ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert u W)
  have hc : U.card ≤ W.card + 3 :=
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))).trans
      (Nat.le_succ _)
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe, Fintype.card_fin]
    exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let k := i.trans (Equiv.swap (i a) 0).toEmbedding
  let len := Function.extend k Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then k ⟨j, h⟩ else 0
  have hl (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dif_pos h, len, k.injective.extend_apply]
  have hz : len 0 = 0 := by
    rw [← show k a = 0 from Equiv.swap_apply_left _ _]
    exact k.injective.extend_apply _ _ a
  exact ⟨(put, len), hz, hl _ (by simp [U]), fun j hj => hl j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S u e cap where
  ord := ord
  d := lenBits W
  len := (dictionary u W).choose.2
  put := (dictionary u W).choose.1
  zero := (dictionary u W).choose_spec.1
  unit := (dictionary u W).choose_spec.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S u e cap ord W
    b.len (b.put j) = j :=
  (dictionary u W).choose_spec.2.2 _ hj

variable {S u e cap} [Field F] [Fintype F] (b : Book S u e cap)

abbrev scheme (m' d' h' : ℕ) :=
  Reset.scheme m' d' h' e b.d cap b.len (decoder b.ord u cap)

variable {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h a : ℕ}
  {G : HostNet F L h u} {r : S.format.obj} (p : S.Posting r G)
  {B' W' : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D)

def size : Face p q → B b.d := b.put ∘ visibleWidth p q

def payload (v : Cell a × q.vertex) (seat : Visible p q v ↪ B e) : B cap :=
  canonical b.ord u cap (localEval p q v seat)

end Book
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Matching reset deliveries on corresponding leaves -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)

abbrev Occ := Dispatch.Base U.Z.leaf (v, x)
abbrev End := GoodEnd U.Z.leaf (demands U.G).point U.Z.good (v, x)

theorem end_root (q : U.End v x) : Scheme.side U.G q.val.1.val q.val.2 = v :=
  (point_side ..).symm.trans (congrArg (fun y : Site U.G.V h => y.1) q.2)

theorem end_group (q : U.End v x) :
    U.Z.group (U.G.ix q.val.1.val) = Site.group a (v, x) :=
  (U.Z.group_end ..).symm.trans (congrArg (Site.group a) q.2)

variable [NeZero Y] [NeZero w]

def data : Dispatch.Site (U.Occ v x) (U.End v x) Y :=
  Dispatch.site U.delivery (occName (G := U.G)) (endName U.post) (v, x)

private def port (q : U.End v x) :=
  dropSlot a U.Z.lo (v, x) (portOf _ _ _ _ _ _ Y U.delivery.agree U.delivery.slot q)

private theorem port_key (q : U.End v x) :
    U.chart.plugKey U.G.cs (relHi a U.Z.depth) U.Z.capacity _ (U.port v x q) =
      (q.val.2, U.chart.label v (Scheme.side U.G q.val.1.val (!q.val.2)),
       Chart.address (dropContact a (U.Z.link q.val.1.val)), (U.delivery.slot q.val.1).val) := by
  rw [← U.ends]
  rfl

variable {U v x} {V : Setup S h u a Δ D Y w B'} {σ : Cell a} {z : V.G.V}
  (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)

include c hx in
theorem Agree.output {q : U.End v x} {q' : V.End z x}
    (ht : q.val.2 = q'.val.2) (r : Related U V v z q.val.2 q.val.1.val q'.val.1.val) :
    (U.data v x).output q = (V.data z x).output q' := by
  have he := U.end_root v x q
  have hf := V.end_root z x q'
  rw [← ht] at hf
  have haddr := c.drop_address r he hf
  have hslot := c.slot r he hf q.val.1.property q'.val.1.property ((U.end_group v x q).trans hx)
  have hp : U.chart.plugKey U.G.cs (relHi a U.Z.depth) U.Z.capacity _ (U.port v x q) =
      V.chart.plugKey V.G.cs (relHi a V.Z.depth) V.Z.capacity _ (V.port z x q') := by
    rw [port_key, port_key, ← ht, r.label, haddr, hslot]
  exact U.chart.plugs_eq U.G.cs (relHi a U.Z.depth) U.Z.capacity
    V.chart V.G.cs (relHi a V.Z.depth) V.Z.capacity c.relative c.symm.relative
    U.bound V.bound (Site.drop a (v, x)).2 (U.port v x q) (V.port z x q') hp

include c hx in
private theorem Agree.occ_map (p : U.Occ v x) :
    ∃ p' : V.Occ z x, (U.data v x).occurrence p = (V.data z x).occurrence p' ∧
      (U.data v x).load p = (V.data z x).load p' := by
  obtain ⟨⟨t, j⟩, he⟩ := p
  have ht : t = v := congrArg (fun p : Site U.G.V h => p.1) he
  subst t
  have hj : U.Z.group j = σ := (U.Z.leaf_group (v, j)).symm.trans
    ((congrArg (Site.group a) he).trans hx)
  have hy := (c.leaf j hj).symm.trans (congrArg Prod.snd he)
  exact ⟨⟨(z, j), Prod.ext rfl hy⟩, rfl, congrArg (· / B') (c.load j hj)⟩

include c hx in
omit [NeZero Y] [NeZero w] in
theorem Agree.end_map (p : U.End v x) :
    ∃ q : V.End z x, p.val.2 = q.val.2 ∧ Related U V v z p.val.2 p.val.1.val q.val.1.val := by
  have hv := U.end_root v x p
  have hs := (U.end_group v x p).trans hx
  obtain ⟨f, hf, hz, hr⟩ := c.fwd _ _ p.val.1.property hs hv
  have he : (demands U.G).point p.val.1.val p.val.2 = (v, U.G.ix p.val.1.val) :=
    Prod.ext ((point_side ..).trans hv) rfl
  have he' : (demands V.G).point f p.val.2 = (z, U.G.ix p.val.1.val) :=
    Prod.ext ((point_side ..).trans hz) hr.ix.symm
  have hleaf : V.Z.leaf ((demands V.G).point f p.val.2) = (z, x) := by
    rw [he']
    apply Prod.ext
    · rfl
    rw [← c.leaf _ hs, ← he, p.2]
  exact ⟨⟨(⟨f, hf⟩, p.val.2), hleaf⟩, rfl, hr⟩

private def occKey (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)
    (p : U.Occ v x) := ((U.data v x).occurrence p, (U.data v x).load p)

private def endKey (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)
    (p : U.End v x) := ((U.data v x).contact p, (U.data v x).input p, (U.data v x).output p)

private theorem occ_inj : Function.Injective (U.occKey v x) :=
  fun _ _ h => occName_inj U.Z (v, x) (Prod.mk.inj h).1

private theorem end_inj : Function.Injective (U.endKey v x) :=
  fun _ _ h => endName_inj U.post U.hu U.Z (v, x) (Prod.mk.inj h).1

include c hx in
private theorem Agree.endKey_map (p : U.End v x) : ∃ q : V.End z x, U.endKey v x p = V.endKey z x q := by
  obtain ⟨q, ht, hr⟩ := c.end_map hx p
  refine ⟨q, Prod.ext ?_ (Prod.ext ?_ (c.output hx ht hr))⟩
  · change endName U.post _ _ = endName V.post _ _
    rw [← ht, hr.name]
  · exact congrArg (fun j : Cell h => (cellIndex h j).val) hr.ix

include c hx in
/-- Matching sibling blocks and incident units identify all local
inputs to the deterministic routing schedule. -/
theorem Agree.matching :
    ∃ e : U.Occ v x ≃ V.Occ z x, ∃ f : U.End v x ≃ V.End z x,
      Dispatch.Match (U.data v x) (V.data z x) e f := by
  have hx' : Site.group a (z, x) = σ := hx
  have ho := c.occ_map hx
  have ho' := c.symm.occ_map hx'
  obtain ⟨e, he⟩ := Dispatch.equivalent (U.occKey v x) (V.occKey z x) occ_inj occ_inj
    (by simpa only [occKey, Prod.mk.injEq] using ho) (by simpa only [occKey, Prod.mk.injEq] using ho')
  obtain ⟨f, hf⟩ := Dispatch.equivalent (U.endKey v x) (V.endKey z x) end_inj end_inj
    (c.endKey_map hx) (c.symm.endKey_map hx')
  simp only [occKey, endKey, Prod.mk.injEq] at he hf
  exact ⟨e, f, fun p => (he p).1, fun q => (hf q).1, fun p => (he p).2,
    fun q => (hf q).2.1, fun q => (hf q).2.2⟩

include c hx in
theorem Agree.route : Dispatch.schedule U.delivery (occName (G := U.G)) (endName U.post) (v, x) =
    Dispatch.schedule V.delivery (occName (G := V.G)) (endName V.post) (z, x) := by
  obtain ⟨e, f, he⟩ := c.matching hx
  exact Dispatch.schedule_eq he

include c hx in
theorem Agree.layers : U.delivery.layers (v, x) = V.delivery.layers (z, x) := by
  rw [U.local_delivery.layers_eq, V.local_delivery.layers_eq]
  exact congrArg Dispatch.Route.layers (c.route hx)

include c hx in
theorem Agree.config (i : Fin (U.delivery.layers (v, x))) (j : Fin (V.delivery.layers (z, x)))
    (hij : i.val = j.val) : U.delivery.config (v, x) i = V.delivery.config (z, x) j := by
  rw [U.local_delivery.config_eq, V.local_delivery.config_eq, hij]
  exact congrArg (fun r : Dispatch.Route Y w => r.config j.val) (c.route hx)

include c hx in
theorem Agree.lane {q : U.End v x} {q' : V.End z x} (ht : q.val.2 = q'.val.2)
    (r : Related U V v z q.val.2 q.val.1.val q'.val.1.val) :
    ((U.delivery.lane (v, x) q).1.val, (U.delivery.lane (v, x) q).2) =
      ((V.delivery.lane (z, x) q').1.val, (V.delivery.lane (z, x) q').2) := by
  rw [U.local_delivery.lane_eq, V.local_delivery.lane_eq, ← ht, r.name]
  exact congrArg (fun k : Dispatch.Route Y w => k.lane (endName V.post q'.val.1.val q.val.2))
    (c.route hx)

include c in
theorem Agree.terminal (j : Cell h) (hj : U.Z.group j = σ) :
    U.delivery.terminal (v, j) = V.delivery.terminal (z, j) := by
  let x := (U.Z.leaf (v, j)).2
  let p : U.Occ v x := ⟨(v, j), rfl⟩
  let q : V.Occ z x := ⟨(z, j), Prod.ext rfl (c.leaf j hj).symm⟩
  have hx : Site.group a (v, x) = σ := (U.Z.leaf_group (v, j)).trans hj
  change U.delivery.terminal p.val = V.delivery.terminal q.val
  rw [U.local_delivery.terminal_eq (v, x) p, V.local_delivery.terminal_eq (z, x) q]
  exact congrArg (fun k : Dispatch.Route Y w => k.terminal (cellIndex h j).val) (c.route hx)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Naming reset wires at each incident host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev Raw := U.Z.Wires (L := terminalWidth Δ Y) U.delivery R
abbrev Coord (R : Rotor F Y w) (h a Δ : ℕ) := R.Host (Schedule.Address (h - a)) (terminalWidth Δ Y)

def place : Cell a × (U.result R fit).vertex ≃ Cell a × U.G.V × Coord R h a Δ :=
  (Equiv.refl _).prodCongr (Schedule.splitHost R a h _)

def rawPlace (e : U.Raw R) (t : Bool) :=
  U.place R fit (cond t ((U.result R fit).supply e).2 ((U.result R fit).supply e).1)

inductive RawId (R : Rotor F Y w) (h : ℕ) where
  | path (x : Schedule.Address h) (out : Bool) (step name : ℕ)
  | layer (x : Schedule.Address h) (j : ℕ) (e : R.E)
  | direct (name : ℕ)
  | detour (step name : ℕ)

def localKey (x : Site U.G.V h) : U.delivery.LocalWires R x → RawId R h
  | .inl (j, q) => .path x.2 false j.val (endName U.post q.val.1.val q.val.2)
  | .inr (.inl v) => .layer x.2 v.1.val v.2
  | .inr (.inr (j, q)) => .path x.2 true j.val (endName U.post q.val.1.val q.val.2)

def step (j : ℕ) (t : Bool) := if t then j + 1 else j

def rawKey (e : U.Raw R) (t : Bool) : RawId R h :=
  match e with
  | .inl (.inl ⟨x, b⟩) => U.localKey R x b
  | .inl (.inr q) => .direct (endName U.post q.val t)
  | .inr (j, q) => .detour j.val
      (endName U.post q.val (Detour.Switch.side (terminalWidth Δ Y) (step j.val t)))

theorem local_place (x : Site U.G.V h) (b : U.delivery.LocalWires R x) (t : Bool) :
    let p := R.supply (U.delivery.inputAt x) (U.delivery.outputAt x) (U.delivery.lane x) b
    U.rawPlace R fit (.inl (.inl ⟨x, b⟩)) t = (x.group a, x.1, .inl ((x.drop a).2, cond t p.2 p.1)) := by
  cases t <;> rfl

theorem direct_place (q : {e // U.Z.good e}) (t : Bool) :
    let x := U.Z.leaf ((demands U.G).point q.val t)
    U.rawPlace R fit (.inl (.inr q)) t = (U.Z.group (U.G.ix q.val), Scheme.side U.G q.val t,
      .inl ((x.drop a).2, R.root true (U.delivery.plug q t).2)) := by
  have he : Site.group a (U.Z.leaf ((demands U.G).point q.val t)) = U.Z.group (U.G.ix q.val) :=
    U.Z.group_end q.val t
  rw [← point_side, ← he]
  cases t <;> rfl

def switch : Detour.Switch (Site U.G.V (h - a) × Fin Y) (terminalWidth Δ Y) :=
  ⟨terminalNear U.G.C Δ Y, terminal_symm U.G.cs _ _, U.pins⟩

abbrev endTerm (e : U.G.E) (t : Bool) := U.Z.terminal U.delivery ((demands U.G).point e t)

theorem reaches (e : U.G.E) : U.endTerm e true ∈ U.switch.near (U.endTerm e false) :=
  Finset.mem_product.mpr ⟨U.Z.leaf_near U.G.cs U.G.sub (fun _ _ he => by simp [he])
    (U.G.edge e) (U.G.ix e), Finset.mem_univ _⟩

def stop (e : U.G.E) (j : ℕ) : U.G.V × Coord R h a Δ :=
  Schedule.splitHost R a h _ (R.hub (U.switch.path (U.reaches e) j))

theorem detour_place (j : Fin (Detour.steps (terminalWidth Δ Y))) (q : U.Z.Exceptional) (t : Bool) :
    U.rawPlace R fit (.inr (j, q)) t = (U.Z.group (U.G.ix q.val), U.stop R q.val (step j.val t)) := by
  cases t <;> rfl

theorem stop_side (e : U.G.E) (j : ℕ) :
    (U.stop R e j).1 = Scheme.side U.G e (Detour.Switch.side (terminalWidth Δ Y) j) := by
  have h (x : Detour.Hub (Site U.G.V (h - a) × Fin Y) (terminalWidth Δ Y)) :
      (Schedule.splitHost R a h _ (R.hub x)).1 = (Detour.owner x).1.1 := by cases x <;> rfl
  unfold stop
  rw [h, U.switch.path_owner]
  cases Detour.Switch.side (terminalWidth Δ Y) j <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Uniqueness of raw supply names at a fixed host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem end_inj_at {e f : U.G.E} {t : Bool} (hz : Scheme.side U.G e t = Scheme.side U.G f t)
    (hk : endName U.post e t = endName U.post f t) : e = f := by
  obtain ⟨hi, hj⟩ := Prod.mk.inj (Encodable.encode_injective hk)
  exact U.post.stub_unique U.hu _ _ t hz ((cellIndex h).injective hi) (Prod.mk.inj hj).1

variable [NeZero Y] [NeZero w] (fit : U.Fits R c)

private def category : RawId R h → Option (Schedule.Address h) ⊕ Unit
  | .path x .. | .layer x .. => .inl (some x)
  | .direct _ => .inl none
  | .detour .. => .inr ()

private theorem local_category (x : Site U.G.V h) (b : U.delivery.LocalWires R x) :
    category R (U.localKey R x b) = .inl (some x.2) := by
  rcases b with b|b|b <;> rfl

theorem localKey_injective (x : Site U.G.V h) : Function.Injective (U.localKey R x) := by
  have he := endName_inj U.post U.hu U.Z x
  rintro (⟨j, e⟩|⟨j, e⟩|⟨j, e⟩) (⟨k, f⟩|⟨k, f⟩|⟨k, f⟩) hk <;>
    simp [localKey] at hk
  · rw [Fin.ext hk.1, he hk.2]
  · rw [hk.2, Fin.ext hk.1]
  · rw [Fin.ext hk.1, he hk.2]

/-- Together with the endpoint flag the local name distinguishes
all incident wires, including both ends of loops. -/
theorem raw_inj {e f : U.Raw R} {t : Bool}
    (hv : (U.rawPlace R fit e t).2.1 = (U.rawPlace R fit f t).2.1)
    (he : U.rawKey R e t = U.rawKey R f t) : e = f := by
  have hc := congrArg (category R) he
  rcases e with (⟨x, e⟩|e)|⟨i, e⟩ <;> rcases f with (⟨y, f⟩|f)|⟨j, f⟩ <;>
    simp only [rawKey, local_category] at hc <;> try {simp [category] at hc; done}
  · rw [local_place, local_place] at hv
    have hxy : x = y := Prod.ext hv (Option.some.inj (Sum.inl.inj hc))
    subst y
    rw [U.localKey_injective R x he]
  · rw [direct_place, direct_place] at hv
    have : e = f := Subtype.ext (U.end_inj_at hv (RawId.direct.inj he))
    rw [this]
  · obtain ⟨h, h'⟩ := RawId.detour.inj he
    have heq := Fin.ext h
    subst j
    simp only [detour_place, stop_side] at hv
    have : e = f := Subtype.ext (U.end_inj_at hv h')
    rw [this]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Matching an old unit and the terminals at both ends -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {e : U.G.E} {f : V.G.E}

structure UnitPair (Q : Relation U V) (σ : Cell a) (k : ℕ) (e : U.G.E) (f : V.G.E) : Prop where
  ix : U.G.ix e = V.G.ix f
  stub : ∀ b, U.post.stub e b = V.post.stub f b
  hosts : ∀ b, Q k (Scheme.side U.G e b) (Scheme.side V.G f b)
  group : U.Z.group (U.G.ix e) = σ
  good : U.Z.good e ↔ V.Z.good f

theorem Region.unit_pair (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)
    (e : U.G.E) (b : Bool) (z : V.G.V) (hg : U.Z.group (U.G.ix e) = σ)
    (hr : Q k (Scheme.side U.G e b) z) :
    ∃ f, Scheme.side V.G f b = z ∧ UnitPair Q σ (k + 1) e f := by
  obtain ⟨f, hs, he, ho⟩ := p.fwd.hits _ _ _ hr (by omega) e b hg rfl
  have ht : Q k (Scheme.side U.G e b) (Scheme.side V.G f b) := hs ▸ hr
  refine ⟨f, hs, he.ix, he.stub, ?_, hg, p.toSurvey.good hk he.ix ht ho hg⟩
  intro t
  by_cases h : t = b
  · subst t; exact p.widen (by omega) ht
  · have h' : t = !b := by cases b <;> cases t <;> first | rfl | contradiction
    rwa [h']

theorem point_eq (U : Setup S h u a Δ D Y w B') (e : U.G.E) (t : Bool) :
    (demands U.G).point e t = (Scheme.side U.G e t, U.G.ix e) :=
  Prod.ext (point_side ..) rfl

namespace UnitPair
variable (r : UnitPair Q σ k e f) (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)

include p r in
theorem group' : V.Z.group (V.G.ix f) = σ := by rw [← r.ix, ← p.fwd.group, r.group]

include r in
theorem name (b : Bool) : endName U.post e b = endName V.post f b := by
  rw [endName, endName, r.ix, r.stub]

include p hk r in
theorem related (b : Bool) :
    Related U V (Scheme.side U.G e b) (Scheme.side V.G f b) b e f :=
  ⟨r.ix, r.stub, p.labels (by omega) (r.hosts b) (p.widen (by omega) (r.hosts (!b)))⟩

include p hk r in
theorem leaf (b : Bool) :
    (U.Z.leaf ((demands U.G).point e b)).2 = (V.Z.leaf ((demands V.G).point f b)).2 := by
  rw [point_eq, point_eq, ← r.ix]
  exact p.toSurvey.leaf (by omega) (r.hosts b) r.group

variable [NeZero Y] [NeZero w]

include p hk r in
theorem terminal (b : Bool) :
    U.delivery.terminal ((demands U.G).point e b) =
      V.delivery.terminal ((demands V.G).point f b) := by
  rw [point_eq, point_eq, ← r.ix]
  exact (p.toSurvey.agree hk (r.hosts b)).terminal _ r.group

include p hk r in
theorem drop (b : Bool) : (U.endTerm e b).1.2 = (V.endTerm f b).1.2 :=
  congrArg (fun x => (Site.drop a ((), x)).2) (r.leaf p hk b)

end UnitPair

variable [NeZero Y] [NeZero w]

theorem endTerm_host (U : Setup S h u a Δ D Y w B') (e : U.G.E) (b : Bool) :
    (U.endTerm e b).1.1 = Scheme.side U.G e b := point_side e b

private theorem output_plug {x : Site U.G.V h}
    (t : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
    U.delivery.outputAt x t = (U.delivery.plug t.val.1 t.val.2).2 := by
  obtain ⟨⟨j, b⟩, rfl⟩ := t
  rfl

theorem UnitPair.plug (r : UnitPair Q σ k e f) (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)
    (he : U.Z.good e) (hf : V.Z.good f) (b : Bool) :
    (U.delivery.plug ⟨e, he⟩ b).2 = (V.delivery.plug ⟨f, hf⟩ b).2 := by
  let v := Scheme.side U.G e b
  let z := Scheme.side V.G f b
  let x := (U.Z.leaf ((demands U.G).point e b)).2
  have h₁ : U.Z.leaf ((demands U.G).point e b) = (v, x) := Prod.ext (point_side ..) rfl
  have h₂ : V.Z.leaf ((demands V.G).point f b) = (z, x) :=
    Prod.ext (point_side ..) (r.leaf p hk b).symm
  let i : U.End v x := ⟨(⟨e, he⟩, b), h₁⟩
  let j : V.End z x := ⟨(⟨f, hf⟩, b), h₂⟩
  have hx : Site.group a (v, x) = σ := (U.end_group v x i).symm.trans r.group
  have hh := (p.toSurvey.agree hk (r.hosts b)).output hx (q := i) (q' := j) rfl (r.related p hk b)
  change U.delivery.outputAt _ i = V.delivery.outputAt _ j at hh
  rwa [output_plug, output_plug] at hh

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Correspondence of rotor paths and layers within one leaf -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {σ : Cell a}
  {v : U.G.V} {z : V.G.V} {x : Schedule.Address h}

theorem Agree.input (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)
    {q : U.End v x} {q' : V.End z x} (hi : U.G.ix q.val.1.val = V.G.ix q'.val.1.val) :
    U.delivery.inputAt (v, x) q = V.delivery.inputAt (z, x) q' := by
  unfold Delivery.inputAt
  rw [point_eq, point_eq, U.end_root, V.end_root, ← hi]
  exact c.terminal _ ((U.end_group v x q).trans hx)

def localSupply (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (x : Site U.G.V h) :=
  R.supply (U.delivery.inputAt x) (U.delivery.outputAt x) (U.delivery.lane x)

theorem Agree.local_wire (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)
    (R : Rotor F Y w) (e : U.delivery.LocalWires R (v, x)) :
    ∃ f : V.delivery.LocalWires R (z, x),
      U.localKey R (v, x) e = V.localKey R (z, x) f ∧
      U.localSupply R (v, x) e = V.localSupply R (z, x) f := by
  have matchEnd (q : U.End v x) : ∃ q' : V.End z x,
      endName U.post q.val.1.val q.val.2 = endName V.post q'.val.1.val q'.val.2 ∧
      (U.delivery.lane (v, x) q).2 = (V.delivery.lane (z, x) q').2 ∧
      U.delivery.inputAt (v, x) q = V.delivery.inputAt (z, x) q' ∧
      U.delivery.outputAt (v, x) q = V.delivery.outputAt (z, x) q' := by
    obtain ⟨q', ht, hr⟩ := c.end_map hx q
    refine ⟨q', ?_, (Prod.mk.inj (c.lane hx ht hr)).2, c.input hx hr.ix, c.output hx ht hr⟩
    rw [← ht, hr.name]
  rcases e with ⟨i, q⟩ | ⟨i, q⟩ | ⟨i, q⟩
  · obtain ⟨p, hn, hl, hi, _⟩ := matchEnd q
    refine ⟨.inl (i, p), ?_, ?_⟩
    · simp only [localKey, hn]
    · simp only [localSupply, Rotor.supply, Sum.elim_inl, Rotor.pathEdge, hi, hl]
  · refine ⟨.inr (.inl ⟨i.cast (c.layers hx), q⟩), rfl, rfl⟩
  · obtain ⟨p, hn, hl, _, ho⟩ := matchEnd q
    refine ⟨.inr (.inr (i, p)), ?_, ?_⟩
    · simp only [localKey, hn]
    · simp only [localSupply, Rotor.supply, Sum.elim_inr, Rotor.pathEdge, ho, hl]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Matching pins and stops on the two arms of a detour -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {e : U.G.E} {f : V.G.E}

theorem Region.neighbors (p : Region U V σ Q n) (hk : k < n)
    {v : U.G.V} {z : V.G.V} (hr : Q k v z) : U.chart.Maps V.chart v z := by
  intro x hx
  obtain ⟨c, hc, _, hl, _⟩ := p.fwd.siblings _ _ _ hr hk ⟨(v, x), hx⟩ false rfl
  exact ⟨unitEnds c true, hc ▸ Chart.partner_mem V.G.cs c false, hl⟩

abbrev Terminal (U : Setup S h u a Δ D Y w B') := Site U.G.V (h - a) × Fin Y

def tipKey (x : U.Terminal) := (x.1.2, x.2)

theorem Region.pins_eq (p : Region U V σ Q n) (hk : k < n)
    {x y : U.Terminal} {x' y' : V.Terminal} (hxy : y ∈ terminalNear U.G.C Δ Y x)
    (hxy' : y' ∈ terminalNear V.G.C Δ Y x')
    (hx : Q k x.1.1 x'.1.1) (hy : Q n y.1.1 y'.1.1)
    (h₁ : tipKey x = tipKey x') (h₂ : tipKey y = tipKey y') :
    U.pins x ⟨y, hxy⟩ = V.pins x' ⟨y', hxy'⟩ := by
  rcases x with ⟨⟨v, a⟩, j⟩
  rcases x' with ⟨⟨v', b⟩, j'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  exact U.chart.treePin_eq V.chart (p.neighbors hk hx) (p.symm.neighbors hk hx)
    U.hΔ U.deg V.deg _ _ _ _ (Prod.ext (p.labels hk hx hy) h₂)

variable [NeZero Y] [NeZero w] (r : UnitPair Q σ k e f) (p : Region U V σ Q n)
  (hk : k + (h - a) + 2 ≤ n)

include r p hk in
theorem UnitPair.tip (t : Bool) : tipKey (U.endTerm e t) = tipKey (V.endTerm f t) :=
  Prod.ext (r.drop p hk t) (r.terminal p hk t)

def pinAt (U : Setup S h u a Δ D Y w B') (e : U.G.E) (b : Bool) :=
  U.pins (U.endTerm e b) ⟨U.endTerm e (!b), by
    cases b
    · exact U.reaches e
    · exact U.switch.sym _ _ (U.reaches e)⟩

include r p hk in
theorem UnitPair.pin (b : Bool) : U.pinAt e b = V.pinAt f b := by
  unfold pinAt
  apply p.pins_eq (k := k) (by omega)
  · rw [endTerm_host, endTerm_host]; exact r.hosts b
  · rw [endTerm_host, endTerm_host]; exact p.widen (by omega) (r.hosts (!b))
  · exact r.tip p hk b
  · exact r.tip p hk (!b)

variable (R : Rotor F Y w)
local notation "L" => terminalWidth Δ Y
local notation "m" => Nat.clog 2 L

private def arm (x : Schedule.Address (h - a) × Fin Y) (pin : Fin L) (k : ℕ) : Coord R h a Δ :=
  if k ≤ m then .inr (x, Tree.climb pin k) else .inl (x.1, R.root false x.2)

private theorem stop_coord (U : Setup S h u a Δ D Y w B') (e : U.G.E) (j : ℕ) :
    (U.stop R e j).2 =
      if j ≤ m + 1 then arm R (tipKey (U.endTerm e false)) (U.pinAt e false) (m + 1 - j)
      else arm R (tipKey (U.endTerm e true)) (U.pinAt e true) (j - (m + 2)) := by
  have aux (x : U.Terminal) (i : Fin L) (t : ℕ) :
      (Schedule.splitHost R a h L (R.hub (if t ≤ m then .inr (x, Tree.climb i t) else .inl x))).2 =
        arm R (tipKey x) i t := by unfold arm; split <;> rfl
  unfold stop Detour.Switch.path
  split
  · exact aux _ _ _
  · exact aux _ _ _

include r p hk in
theorem UnitPair.stop (j : ℕ) : (U.stop R e j).2 = (V.stop R f j).2 := by
  simp only [stop_coord, r.tip p hk, r.pin p hk]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Comparing bit assignments at a reset station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (fit' : V.Fits R c)

abbrev Value := (U.G.E × Bool) ⊕ U.Raw R → Bool

def oldPlace (e : U.G.E) (t : Bool) :=
  U.place R fit ((U.result R fit).owner ((demands U.G).point e t))

def valueAt (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) (x : U.Value R) :=
  (U.result R fit).rule.entry () ((U.place R fit).symm (σ, v, loc))
    (fun i => x (.inl (i, false))) (fun i => x (.inl (i, true))) (x ∘ Sum.inr)

theorem old_place (e : U.G.E) (t : Bool) :
    let x := U.Z.leaf ((demands U.G).point e t)
    U.oldPlace R fit e t = (U.Z.group (U.G.ix e), Scheme.side U.G e t,
      .inl ((x.drop a).2, R.root false (U.delivery.terminal ((demands U.G).point e t)))) := by
  rw [← point_side]
  rfl

variable {U V}
structure Alignment (σ : Cell a) (v : U.G.V) (z : V.G.V) (loc : Coord R h a Δ)
    (x : U.Value R) (y : V.Value R) : Prop where
  old : ∀ i j t, U.oldPlace R fit i t = (σ, v, loc) → V.oldPlace R fit' j t = (σ, z, loc) →
    endName U.post i t = endName V.post j t → x (.inl (i, t)) = y (.inl (j, t))
  wire : ∀ i j t, U.rawPlace R fit i t = (σ, v, loc) → V.rawPlace R fit' j t = (σ, z, loc) →
    U.rawKey R i t = V.rawKey R j t → x (.inr i) = y (.inr j)

variable {R fit fit'} {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {x : U.Value R} {y : V.Value R}

theorem Alignment.symm (e : Alignment R fit fit' σ v z loc x y) :
    Alignment R fit' fit σ z v loc y x :=
  ⟨fun i j t h h' he => (e.old j i t h' h he.symm).symm,
    fun i j t h h' he => (e.wire j i t h' h he.symm).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-!
# Separating the programmed rotor from the exceptional contacts

A site receives a product from the rotor stations mapped there.
For each exceptional path, consecutive bits must agree whenever
the path passes through this site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule
open scoped Classical
open Finset

variable {F S E T : Type} [Field F] [Fintype S] [Fintype E] [Fintype T] {n : ℕ}

def through (x y : E → Bool) (z : Fin n × E → Bool) (i : Fin (n + 1)) (e : E) : Prop :=
  Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
    Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e

theorem path_place (D : ℕ → E → S) (g : S → T) (v : T)
    (x y : E → Bool) (z : Fin n × E → Bool) :
    ((Rule.path F D n).place g).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, g (D i.val e) = v → through x y z i e then 1 else 0 := by
  change (∏ w ∈ univ.filter (fun w => g w = v), (Rule.path F D n).entry () w x y z) = _
  simp only [path_entry, prod_ite_zero, prod_const_one, mem_filter, mem_univ, true_and]
  congr! 1
  constructor
  · exact fun h i e he => h _ he i e rfl
  · rintro h w hw i e rfl; exact h i e hw

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Spectral.Packet Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) (x : U.Value R)

local notation "L" => terminalWidth Δ Y

def rotorWeight (t : Site U.G.V h × R.Hardware) :=
  (U.delivery.deployRule R).entry () t (fun e => x (.inl (e.val, false)))
    (fun e => x (.inl (e.val, true))) (fun i => x (.inr (.inl i)))

def joins (i : Fin (Detour.steps L + 1)) (e : U.Z.Exceptional) :=
  Rule.through (fun e => x (.inl (e.val, false))) (fun e => x (.inl (e.val, true)))
    (fun j => x (.inr (.inr j))) i e

def detours : Prop :=
  ∀ (i : Fin (Detour.steps L + 1)) (e : U.Z.Exceptional),
    (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc) → U.joins R x i e

def selected (q : Schedule.Address h) (t : R.Hardware) : Prop :=
  Site.group a ((), q) = σ ∧ Sum.inl ((Site.drop a ((), q)).2, t) = loc

def mainValue :=
  ∏ q : Schedule.Address h, ∏ t : R.Hardware,
    if selected R σ loc q t then U.rotorWeight R x ((v, q), t) else 1

private theorem main_eq :
    (∏ t ∈ univ.filter (fun t => Schedule.mainPlace R t = (U.place R fit).symm (σ, v, loc)),
      U.rotorWeight R x t) = U.mainValue R σ v loc x := by
  have he (z : U.G.V) (q : Schedule.Address h) (t : R.Hardware) :
      Schedule.mainPlace R ((z, q), t) = (U.place R fit).symm (σ, v, loc) ↔
        z = v ∧ selected R σ loc q t := by
    refine (U.place R fit).eq_symm_apply.trans ?_
    change (Site.group a ((), q), z, Sum.inl ((Site.drop a ((), q)).2, t)) = (σ, v, loc) ↔ _
    simp only [Prod.mk.injEq, selected, and_left_comm]
  rw [prod_filter, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [he, ite_and, prod_ite_irrel, prod_const_one, prod_ite_eq', mem_univ, ite_true, mainValue]

private def treeWalk (i : ℕ) (e : U.Z.Exceptional) :=
  (U.Z.group (U.G.ix e.val), U.switch.path (U.reaches e.val) i)

private theorem detour_eq :
    ((Rule.path F U.treeWalk (Detour.steps L)).place (Schedule.treePlace R)).entry ()
      ((U.place R fit).symm (σ, v, loc)) (fun e => x (.inl (e.val, false)))
      (fun e => x (.inl (e.val, true))) (fun j => x (.inr (.inr j))) =
      if U.detours R σ v loc x then 1 else 0 := by
  have he (i : ℕ) (e : U.Z.Exceptional) :
      Schedule.treePlace R (U.treeWalk i e) = (U.place R fit).symm (σ, v, loc) ↔
        (U.Z.group (U.G.ix e.val), U.stop R e.val i) = (σ, v, loc) :=
    (U.place R fit).eq_symm_apply
  refine (Rule.path_place U.treeWalk (Schedule.treePlace R) _ _ _ _).trans ?_
  congr! 1
  simp only [he, detours, joins]

theorem value_eq :
    U.valueAt R fit σ v loc x = U.mainValue R σ v loc x * if U.detours R σ v loc x then 1 else 0 := by
  rw [← U.main_eq R fit, ← U.detour_eq R fit]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Headers -/

/-!
# Expanding relative reset headers

An address bit is either copied from the local suffix or selected
from the parent and its neighbors. Test each possible hop in
parallel. The cost per child is linear in the parent address width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Coloring Install
open scoped Classical

/-- Test a disjunction of conjunctions, each test depending on at
most one input bit. -/
private theorem any_all (F I J U V : Type) [Field F] [Fintype I] [Fintype J]
    [Fintype U] [Fintype V] (bad : (I → Bool) → (J × U) × V → Bool)
    (h : Depends bad 1) :
    BNet F (fun x j => decide (∃ u, ∀ v, bad x ((j, u), v) = false))
      (Fintype.card I + Fintype.card J * (1 + 40 * Fintype.card U * (Fintype.card V + 1))) := by
  have reject := (h.bnet F).comp ((BNet.any F V).copies (J × U))
  have neg : Depends (fun (x : (J × U) × Unit → Bool) (p : J × U) => !(x (p, ()))) 1 := by
    intro p
    exact ⟨{(p, ())}, by simp, fun _ _ e => congrArg Bool.not (e _ (by simp))⟩
  have accept := (reject.comp (neg.bnet F)).comp ((BNet.any F U).copies J)
  have net := accept.rename (.refl I) (Equiv.prodUnique J Unit)
  convert net.mono (n := Fintype.card I +
    Fintype.card J * (1 + 40 * Fintype.card U * (Fintype.card V + 1))) ?_ using 1
  · funext x j
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def]
    exact decide_eq_true_iff.symm
  · simp only [localCost, Fintype.card_prod, Fintype.card_unit]
    ring_nf
    omega

/-- The key bits are projections and each candidate value is a projection
or a constant. -/
private def Selects (A : Format) (n : ℕ) (f : A.obj → Bool) : Prop :=
  ∃ (key : A.obj → B n) (kn : slots (word n) → A.pins)
    (val : B n → A.pins ⊕ Bool),
    (∀ x i, (Format.addr n).code (key x) i = A.code x (kn i)) ∧
    ∀ x, f x = Sum.elim (A.code x) id (val (key x))

private theorem select_net (F : Type) [Field F] {A D : Format} {n : ℕ}
    {f : A.obj → D.obj} (H : ∀ j, Selects A n (fun x => D.code (f x) j)) :
    Circuit F A D f (A.width + D.width * (1 + 40 * 2 ^ n * (n + 2))) := by
  choose key kn val hk hv using H
  let bad (x : A.pins → Bool) (p : (D.pins × B n) × Option (slots (word n))) :=
    let j := p.1.1
    let u := p.1.2
    match p.2 with
    | none => !(Sum.elim x id (val j u))
    | some i => decide (x (kn j i) ≠ (Format.addr n).code u i)
  have hd : Depends bad 1 := by
    rintro ⟨⟨j, u⟩, _|i⟩
    · cases he : val j u with
      | inl v => exact ⟨{v}, by simp, fun x y h => by simp [bad, he, h v (by simp)]⟩
      | inr b => exact ⟨∅, by simp, fun _ _ _ => by simp [bad, he]⟩
    · exact ⟨{kn j i}, by simp, fun x y h => by simp [bad, h (kn j i) (by simp)]⟩
  have net := any_all F _ _ _ _ bad hd
  have valid (x : A.obj) (j) (u) :
      (∀ i, bad (A.code x) ((j, u), i) = false) ↔
      key j x = u ∧ Sum.elim (A.code x) id (val j u) = true := by
    constructor
    · intro ht
      refine ⟨(Format.addr n).code.injective (funext fun i => ?_), by simpa [bad] using ht none⟩
      simpa [bad, hk] using ht (some i)
    · rintro ⟨rfl, ht⟩ (_ | i)
      · simp [bad, ht]
      · simp [bad, hk]
  unfold Circuit
  convert net using 1
  · funext x j
    obtain ⟨v, rfl⟩ := A.code.surjective x
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def, valid, hv]
  · simp [Format.width, B, Nat.add_assoc]

private theorem build_selects (m d k l : ℕ) (t : (Graph (m + k) l).pins) :
    Selects (Input m d k l) (d + 1) (fun x => (Graph (m + k) l).code (build m d k l x) t) := by
  let I := Input m d k l
  let hop (i : B (m + k)) (j : B l) (x : I.obj) := ((x.2 i).2 j).2.1
  have useHop {g : I.obj → Bool} (i : B (m + k)) (j : B l)
      (v : B (d + 1) → I.pins ⊕ Bool) (he : ∀ x, g x = Sum.elim (I.code x) id (v (hop i j x))) :
      Selects I (d + 1) g :=
    ⟨hop i j, fun t => .inr (i, .inr (j, .inr (.inl t))), v, fun _ _ => rfl, he⟩
  rcases t with ⟨i, j, z⟩ | ⟨i, z|⟨j, z⟩⟩
  · let parent := (Match.rowIndex m k i).1
    obtain ⟨q, hq⟩ := Match.append_pin m k z
    rcases q with q | q
    · let v (a : B (d + 1)) : I.pins ⊕ Bool :=
        if he : a.val < 2 ^ d then .inl (.inl (parent, ⟨a.val, he⟩, q))
        else .inr ((Format.addr m).code parent q)
      refine useHop i j v fun x => ?_
      refine (hq (follow x.1 parent (hop i j x)) ((x.2 i).2 j).2.2).trans ?_
      simp only [Sum.elim_inl, follow, v]
      split <;> rfl
    · refine useHop i j (fun _ => .inl (.inr (i, .inr (j, .inr (.inr q))))) fun x => ?_
      exact hq (follow x.1 parent (hop i j x)) ((x.2 i).2 j).2.2
  · exact useHop i 0 (fun _ => .inl (.inr (i, .inl z))) fun _ => rfl
  · exact useHop i j (fun _ => .inl (.inr (i, .inr (j, .inl z)))) fun _ => rfl

def buildCost (m d k l : ℕ) := 1000 * 2 ^ (m + k + l + d) * (2 + d) * (4 + k + m)

theorem build_net (F : Type) [Field F] (m d k l : ℕ) :
    Circuit F (Input m d k l) (Graph (m + k) l) (build m d k l) (buildCost m d k l) := by
  apply (select_net F (build_selects m d k l)).mono
  have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + d ≤ m + k + l + d by omega)
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + k ≤ m + k + l by omega)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + k + l ≤ m + k + l + d by omega)
  have hi : (Input m d k l).width ≤ 2 ^ (m + k + l + d) * (m + 5 + d + k) := by
    have hu := Nat.mul_le_mul_right m h₀
    have hv := Nat.mul_le_mul_right (5 + d + k) h₂
    simp only [Input, Suffix, Neighborhood.Rows, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit, Format.width_addr (d + 1)]
    simp only [pow_add] at hu hv h₁ ⊢
    ring_nf at hu hv h₁ ⊢
    omega
  have ho : (Graph (m + k) l).width ≤ 2 ^ (m + k + l) * (4 + m + k) := by
    simp only [Graph, Group.Flags, Neighborhood.Rows, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    simp only [pow_add] at h₁ ⊢
    ring_nf at h₁ ⊢
    omega
  have hcost : 1 + 40 * 2 ^ (d + 1) * (d + 1 + 2) ≤ 200 * 2 ^ d * (2 + d) := by
    have := Nat.two_pow_pos d
    rw [pow_succ]
    ring_nf
    omega
  refine (Nat.add_le_add hi (Nat.mul_le_mul ho hcost)).trans ?_
  unfold buildCost
  rw [pow_add 2 (m + k + l) d]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

/-!
# Comparing reset headers without block data

The common child graph only needs the graph masks, base depths
and contact totals. Neither the chosen mixer nor the block records
enter this comparison.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
    {U V : Setup S h u a Δ D Y w B'} {full : Bool}
    (P : U.Reading full) (Q : V.Reading full) (R : Relation U V) (n : ℕ)

structure Preview : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z

variable {P Q R n}

theorem Look.preview {σ : Cell a} (p : Look P Q σ R n) : Preview P Q R n :=
  ⟨p.widen, p.same, p.next, p.margin, p.flags, p.counts, p.base⟩

namespace Preview

variable (p : Preview P Q R n) {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem symm : Preview Q P (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm, fun r => (p.base r).symm⟩

section
variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end

theorem neighbor (hk : k < n) (hr : R k v z) (he : v' ∈ U.G.C v) :
    ∃ z' ∈ V.G.C z, R (k + 1) v' z' := by
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp he
  have ht := hj ▸ p.next hr j
  exact ⟨_, (p.core hk hr (p.widen hk ht)).mp he, ht⟩

theorem maps (hk : k < n) (hr : R k v z) : U.chart.Maps V.chart v z := by
  intro i hi
  obtain ⟨j, hj, he⟩ := p.neighbor hk hr hi
  exact ⟨j, hj, p.labels hk hr (p.widen hk he)⟩

theorem capacity {c : CoreContact U.G.C} {c' : CoreContact V.G.C}
    (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, p.columns hk hr hb, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
    (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
  rw [hc, hd, p.margin]

theorem opposite (hk : k + 1 < n) (hr : R k v z) (c : CoreContact U.G.C)
    (t : Bool) (he : unitEnds c t = v) :
    ∃ c' : CoreContact V.G.C, unitEnds c' t = z ∧
      R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t)) ∧
      Chart.Matches (relBase a U.Z.base) (relBase a V.Z.base) c c' ∧
      U.Z.capacity c = V.Z.capacity c' := by
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨w, hw, ht⟩ := p.neighbor (by omega) hr hm
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  have base {i j} (r : R (k + 1) i j) : relBase a U.Z.base i = relBase a V.Z.base j :=
    congrArg (· - a) (p.base (p.widen hk.le r))
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hw⟩
    exact ⟨c', rfl, ht, fun b => by cases b <;> first | exact base hv | exact base ht,
      p.capacity (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hw⟩
    exact ⟨c', rfl, ht, fun b => by cases b <;> first | exact base ht | exact base hv,
      p.capacity (c' := c') hk ht hv⟩

theorem relative (hk : k + 1 < n) (hr : R k v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity (relBase a U.Z.base) (relBase a V.Z.base) v z := by
  intro c t ht
  obtain ⟨c', ht', he, hd, hc⟩ := p.opposite hk hr c t ht
  exact ⟨c', ht', p.labels (by omega) hr (p.widen hk.le he), hd, hc⟩

end Preview
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Agreement of both ends of the reserved output links -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B')

private abbrev Contact := Link (relBase a U.Z.base) (unitEnds (C := U.G.C))
private abbrev Place (e : U.Contact) := Fin ⌈U.Z.capacity e.1 * Y / 8⌉₊
private abbrev anchor := outLeaf (relBase a U.Z.base) (unitEnds (C := U.G.C)) (relHi a U.Z.depth)

private def reserved (e : U.Contact) (t : Bool) (i : U.Place e) : Site U.G.V (h - a) × Fin Y :=
  (U.anchor e t, U.plugs _ ⟨⟨(e, t), rfl⟩, i⟩)

private theorem reserved_slot (e : U.Contact) (t : Bool) (i : U.Place e)
    (x : Site U.G.V (h - a)) (hx : U.anchor e t = x) :
    (U.reserved e t i).2 = U.plugs x ⟨⟨(e, t), hx⟩, i⟩ := by subst x; rfl

private theorem peer_unused (x : Site U.G.V (h - a) × Fin Y)
    (hn : ¬∃ e t i, U.reserved e t i = x) : Packing.peer U.plugs x = x := by
  unfold Packing.peer
  exact dif_neg (by rintro ⟨⟨⟨e, i⟩, t⟩, he⟩; exact hn ⟨e, t, i, he⟩)

private theorem peer_at (e : U.Contact) (t : Bool) (i : U.Place e) :
    Packing.peer U.plugs (U.reserved e t i) = U.reserved e (!t) i := by
  unfold Packing.peer
  split
  · rename_i he
    have hh := he.choose_spec
    generalize he.choose = p at *
    rcases p with ⟨⟨q, j⟩, b⟩
    change U.reserved q b j = U.reserved e t i at hh
    have hz : U.anchor q b = U.anchor e t := congrArg Prod.fst hh
    have hn : U.plugs _ ⟨⟨(q, b), hz⟩, j⟩ = U.plugs (U.anchor e t) ⟨⟨(e, t), rfl⟩, i⟩ :=
      (U.reserved_slot q b j _ hz).symm.trans (congrArg Prod.snd hh)
    obtain ⟨hk, hi⟩ := Sigma.mk.inj ((U.plugs _).injective hn)
    have hp : (q, b) = (e, t) := congrArg Subtype.val hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    cases eq_of_heq hi
    rfl
  · rename_i hn
    exact (hn ⟨(⟨e, i⟩, t), rfl⟩).elim

/-- Unused terminals stay at home. Used terminals reach core neighbors. -/
theorem peer_host (v : U.G.V) (d : Schedule.Address (h - a)) (i : Fin Y) :
    (Packing.peer U.plugs ((v, d), i)).1.1 ∈ insert v (U.G.C v) := by
  by_cases he : ∃ e t k, U.reserved e t k = ((v, d), i)
  · obtain ⟨e, t, k, hk⟩ := he
    rw [← hk, peer_at]
    have hv : unitEnds e.1 t = v := congrArg (·.1.1) hk
    exact Finset.mem_insert_of_mem (hv ▸ Chart.partner_mem U.G.cs e.1 t)
  · rw [peer_unused U _ he]
    exact Finset.mem_insert_self _ _

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
    {R : Relation U V} {n k : ℕ} (p : Preview P Q R n) {v : U.G.V} {z : V.G.V}

include p in
private theorem Preview.slot_eq (hk : k + 1 < n) {e : U.Contact} {f : V.Contact}
    (t : Bool) (hr : R k (unitEnds e.1 t) (unitEnds f.1 t))
    (hs : R n (unitEnds e.1 (!t)) (unitEnds f.1 (!t)))
    (hd : (U.anchor e t).2 = (V.anchor f t).2) (ha : Chart.address e = Chart.address f)
    {i : U.Place e} {j : V.Place f} (hi : i.val = j.val) :
    (U.reserved e t i).2 = (V.reserved f t j).2 := by
  let x := (U.anchor e t).2
  have hu : U.anchor e t = (unitEnds e.1 t, x) := rfl
  have hv : V.anchor f t = (unitEnds f.1 t, x) := Prod.ext rfl hd.symm
  rw [U.reserved_slot _ _ _ _ hu, V.reserved_slot _ _ _ _ hv]
  apply Chart.plugs_eq U.chart U.G.cs _ _ V.chart V.G.cs _ _
    (p.relative hk hr) (p.symm.relative hk hr)
  exact Prod.ext rfl (Prod.ext (p.labels (by omega) hr hs) (Prod.ext ha hi))

include p in
private theorem Preview.peer_on (hk : k + 3 ≤ n) (hr : R k v z) {d : Schedule.Address (h - a)} {i : Fin Y}
    (e : U.Contact) (t : Bool) (j : U.Place e) (he : U.reserved e t j = ((v, d), i)) :
    let x := Packing.peer U.plugs ((v, d), i)
    let y := Packing.peer V.plugs ((z, d), i)
    R (k + 1) x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  have hv : unitEnds e.1 t = v := congrArg (·.1.1) he
  obtain ⟨c, hz, hp, hm, hc⟩ := p.opposite (by omega) hr e.1 t hv
  obtain ⟨f, rfl, ha⟩ := Chart.link_exists e c hm
  let l : V.Place f := ⟨j.val, hc ▸ j.isLt⟩
  have hs (b) : (U.anchor e b).2 = (V.anchor f b).2 :=
    Chart.Matches.site _ _ hm ha b
  have hr' : R k (unitEnds e.1 t) (unitEnds f.1 t) := by rw [hv, hz]; exact hr
  have hf : V.reserved f t l = ((z, d), i) := by
    have eq := p.slot_eq (by omega) t hr' (p.widen (by omega) hp) (hs t) ha (i := j) (j := l) rfl
    exact Prod.ext (Prod.ext hz ((hs t).symm.trans (congrArg (·.1.2) he)))
      (eq.symm.trans (congrArg Prod.snd he))
  rw [← he, ← hf, U.peer_at, V.peer_at]
  refine ⟨hp, hs (!t), p.slot_eq (by omega) (!t) hp ?_ (hs (!t)) ha rfl⟩
  rw [Bool.not_not]
  exact p.widen (by omega) hr'

include p in
/-- The extra radius compares both the near and far reservations. -/
theorem Preview.peer (hk : k + 3 ≤ n) (hr : R k v z) (d : Schedule.Address (h - a)) (i : Fin Y) :
    let x := Packing.peer U.plugs ((v, d), i)
    let y := Packing.peer V.plugs ((z, d), i)
    R (k + 1) x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  by_cases hu : ∃ e t j, U.reserved e t j = ((v, d), i)
  · obtain ⟨e, t, j, he⟩ := hu
    exact p.peer_on hk hr e t j he
  by_cases hv : ∃ f t j, V.reserved f t j = ((z, d), i)
  · obtain ⟨f, t, j, hf⟩ := hv
    obtain ⟨he, hd, hi⟩ := p.symm.peer_on hk hr f t j hf
    exact ⟨he, hd.symm, hi.symm⟩
  rw [U.peer_unused _ hu, V.peer_unused _ hv]
  exact ⟨p.widen (by omega) hr, rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The forms of links in a reset graph -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

local notation "L" => terminalWidth Δ Y
local notation "SiteAddr" => Schedule.Address (h - a)
local notation "Part" => Child.Part R Δ (h - a)

inductive PartLink (mode : Bool) : U.G.V → Part → U.G.V → Part → Prop where
  | rotor (v s r t) (he : t ∈ R.support r) : PartLink mode v (.inl (s, r)) v (.inl (s, t))
  | peer (v s i z t j) (he : Packing.peer U.plugs ((v, s), i) = ((z, t), j)) :
      PartLink mode v (.inl (s, R.root true i)) z (.inl (t, R.root true j))
  | enter (v s i) : PartLink mode v (.inl (s, R.root false i)) v (.inr ((s, i), Tree.root L))
  | leave (v s i) : PartLink mode v (.inr ((s, i), Tree.root L)) v (.inl (s, R.root false i))
  | tree (v s i p q) (he : q ∈ Tree.adj p) : PartLink mode v (.inr ((s, i), p)) v (.inr ((s, i), q))
  | bridge (v s i z t j) (he : ((z, t), j) ∈ U.switch.near ((v, s), i)) :
      PartLink mode v (.inr ((s, i), Tree.tip (U.pins _ ⟨_, he⟩)))
        z (.inr ((t, j), Tree.tip (U.pins _ ⟨_, U.switch.sym _ _ he⟩)))
  | tether (v s i z t j) (hm : mode = true) (he : ((z, t), j) ∈ terminalNear U.G.N D Y ((v, s), i)) :
      PartLink mode v (.inl (s, R.root false i)) z (.inl (t, R.root false j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Translating between hardware links and numbered parts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

private theorem detour_cases {X : Type} [Fintype X] {l : ℕ} (sw : Detour.Switch X l)
    (x : X) (p : Tree.Node l) {q : Detour.Hub X l} (hq : q ∈ sw.adj (.inr (x, p))) :
    (∃ t ∈ Tree.adj p, q = .inr (x, t)) ∨ (p = Tree.root l ∧ q = .inl x) ∨
    (∃ y, ∃ h : y ∈ sw.near x, p = Tree.tip (sw.pin x ⟨y, h⟩) ∧
      q = .inr (y, Tree.tip (sw.pin y ⟨x, sw.sym _ _ h⟩))) := by
  rcases mem_union.mp hq with hq|hq
  · rcases mem_union.mp hq with hq|hq
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      exact .inl ⟨t, ht, rfl⟩
    · split_ifs at hq with hp
      · exact .inr (.inl ⟨hp, mem_singleton.mp hq⟩)
      · exact (Finset.notMem_empty _ hq).elim
  · obtain ⟨⟨y, t⟩, ht, rfl⟩ := mem_image.mp hq
    obtain ⟨he, hp, ht⟩ := (mem_filter.mp ht).2
    exact .inr (.inr ⟨y, he, hp.symm, congrArg (fun i => Sum.inr (y, i)) ht.symm⟩)

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

local notation "L" => terminalWidth Δ Y
local notation "SiteAddr" => Schedule.Address (h - a)
local notation "Part" => Child.Part R Δ (h - a)

variable (fits : U.Fits R c) (mode : Bool)
local notation "parts" => (Setup.parts U R fits)
local notation "links" => (Rotor.links R (switch U) (Packing.peer (plugs U)))

private theorem core_link {x y : (U.graph R fits).V} (he : y ∈ links x) :
    PartLink U R mode (parts x).1 (parts x).2 (parts y).1 (parts y).2 := by
  rcases x with ⟨⟨v, s⟩, r⟩|⟨⟨⟨v, s⟩, i⟩, p⟩
  · rcases mem_union.mp he with he|he
    · obtain ⟨⟨⟨z, t⟩, q⟩, hq, rfl⟩ := mem_image.mp he
      rcases (R.mem_net ..).mp hq with ⟨hx, hq⟩|⟨i, hi, hq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        exact .rotor _ _ _ _ hq
      · change r = R.root true i at hi
        subst r
        generalize hh : Packing.peer U.plugs ((v, s), i) = j at hq
        obtain ⟨⟨z', t'⟩, j⟩ := j
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
        exact .peer _ _ _ _ _ _ hh
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hr : r = R.root false i := (mem_filter.mp hi).2
      subst r
      exact .enter _ _ _
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    rcases detour_cases U.switch _ _ hq with ⟨t, ht, rfl⟩|⟨rfl, rfl⟩|⟨⟨⟨z, t⟩, j⟩, hn, rfl, rfl⟩
    · exact .tree _ _ _ _ _ ht
    · exact .leave _ _ _
    · exact .bridge _ _ _ _ _ _ hn

theorem part_link {x y : (U.graph R fits).V} (he : y ∈ U.neighbors R fits mode x) :
    PartLink U R mode (parts x).1 (parts x).2 (parts y).1 (parts y).2 := by
  cases mode
  · exact core_link U R fits false he
  rcases mem_union.mp he with he|he
  · exact core_link U R fits true he
  · split_ifs at he with hx
    · obtain ⟨⟨⟨z, t⟩, j⟩, hz, rfl⟩ := mem_image.mp he
      have hv := hx.choose_spec
      generalize hx.choose = i at hv hz
      obtain ⟨⟨v, s⟩, i⟩ := i
      rw [← hv]
      exact .tether _ _ _ _ _ _ rfl hz
    · exact (Finset.notMem_empty _ he).elim

private theorem from_core (x y : (U.graph R fits).V) (hy : y ∈ links x) :
    y ∈ U.neighbors R fits mode x := by
  cases mode
  · exact hy
  · exact (U.graph R fits).sub _ hy

set_option maxHeartbeats 650000 in
theorem link_part {x y : U.G.V} {s t : Part} (he : PartLink U R mode x s y t) :
    (parts).symm (y, t) ∈ U.neighbors R fits mode ((parts).symm (x, s)) := by
  cases he with
  | rotor j p q he =>
    apply from_core U R fits mode
    exact R.links_net U.switch _ ((R.mem_net ..).mpr (.inl ⟨rfl, he⟩))
  | peer i p z j q he =>
    apply from_core U R fits mode
    apply R.links_net
    apply (R.mem_net ..).mpr
    exact .inr ⟨p, rfl, by rw [he]⟩
  | enter j i =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (v:=.inl ((x, j), i)) (mem_singleton_self _)
  | leave j i =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (U.switch.adj_symm (.inl ((x, j), i)) _ (mem_singleton_self _))
  | tree j i p q he =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (U.switch.adj_inner ((x, j), i) he)
  | bridge j i z q l he =>
    apply from_core U R fits mode
    have ht := U.switch.adj_bridge _ _ he
    have heq : U.switch.pin = U.pins := rfl
    rw [heq] at ht
    have link := R.links_detour U.switch (Packing.peer U.plugs) ht
    exact link
  | tether i p z j q hm he =>
    subst mode
    have hh := R.input_full U.switch (Packing.peer U.plugs) (terminalNear U.G.N D Y) he
    exact hh

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Transporting a child link between matching parent neighborhoods -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
    {B' : ℝ} {U V : Setup S h u a Δ D Y w B'} {full : Bool}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V} {k n : ℕ}

namespace Preview
variable (p : Preview P Q T n) {x x' : U.G.V} {y y' : V.G.V}
    {s t : Schedule.Address (h - a)} {i j : Fin Y}
include p

private theorem move_terminal {C : U.G.V → Finset U.G.V} {C' : V.G.V → Finset V.G.V}
    {L : ℕ} (hr : T k x y) (hc : ∀ v ∈ C x, ∃ z ∈ C' y, T (k + 1) v z)
    (he : ((x', t), j) ∈ terminalNear C L Y ((x, s), i)) :
    ∃ z, ((z, t), j) ∈ terminalNear C' L Y ((y, s), i) ∧ T (k + 1) x' z := by
  rcases (mem_near ..).mp (mem_product.mp he).1 with eq | ⟨hv, ht⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨y, mem_product.mpr ⟨near_self _ _ _, mem_univ _⟩, p.widen (by omega) hr⟩
  obtain ⟨z, hz, r⟩ := hc _ hv
  exact ⟨z, mem_product.mpr ⟨(mem_near ..).mpr (.inr ⟨hz, ht⟩), mem_univ _⟩, r⟩

private theorem pin_eq (hn : k < n) (hr : T k x y) (ht : T n x' y')
    (he : ((x', t), j) ∈ terminalNear U.G.C Δ Y ((x, s), i))
    (hf : ((y', t), j) ∈ terminalNear V.G.C Δ Y ((y, s), i)) :
    U.pins _ ⟨_, he⟩ = V.pins _ ⟨_, hf⟩ :=
  U.chart.treePin_eq V.chart (p.maps hn hr) (p.symm.maps hn hr)
    U.hΔ U.deg V.deg s i _ _ (Prod.ext (p.labels hn hr ht) rfl)

/-- Both parts of a link are unchanged when its parent hosts are relabeled. -/
theorem move_link (R : Rotor F Y w) (mode : Bool) (hm : mode = true → full = true)
    {i j : Child.Part R Δ (h - a)} (hn : k + 4 ≤ n) (hr : T k x y)
    (hx : PartLink U R mode x i x' j) :
    ∃ y', PartLink V R mode y i y' j ∧ T (k + 1) x' y' := by
  have hk : k < n := by omega
  have hw : T (k + 1) x y := p.widen (by omega) hr
  cases hx with
  | rotor s r t he => exact ⟨y, .rotor _ _ _ _ he, hw⟩
  | enter s i => exact ⟨y, .enter _ _ _, hw⟩
  | leave s i => exact ⟨y, .leave _ _ _, hw⟩
  | tree s i b c he => exact ⟨y, .tree _ _ _ _ _ he, hw⟩
  | peer s i z t j he =>
    have hp := p.peer (by omega) hr s i
    rw [he] at hp
    exact ⟨_, .peer _ _ _ _ _ _ (Prod.ext (Prod.ext rfl hp.2.1.symm) hp.2.2.symm), hp.1⟩
  | bridge s i z t j he =>
    obtain ⟨b, hb, hz⟩ := p.move_terminal hr (fun _ h => p.neighbor hk hr h) he
    have hf := p.pin_eq hk hr (p.widen hk hz) he hb
    have hg := p.pin_eq (by omega) hz (p.widen hk.le hr)
      (U.switch.sym _ _ he) (V.switch.sym _ _ hb)
    rw [hf, hg]
    exact ⟨b, .bridge _ _ _ _ _ _ hb, hz⟩
  | tether s i z t j ha he =>
    have hh := hm ha
    subst full
    have hc (v) (hv : v ∈ U.G.N x) : ∃ b ∈ V.G.N y, T (k + 1) v b := by
      obtain ⟨q, hq, _⟩ := (P.links _ _).mp hv
      have hb := hq ▸ p.next hr q
      exact ⟨_, (p.links hk hr (p.widen hk hb)).mp hv, hb⟩
    obtain ⟨b, hb, hz⟩ := p.move_terminal hr hc he
    exact ⟨b, .tether _ _ _ _ _ _ ha hb, hz⟩

end Preview
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Reconstructing child adjacency from the parent computation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

local notation "Part" => Child.Part R Δ (h - a)

omit [NeZero Y] [NeZero w] in
private theorem part_parent (full : Bool) {v z : U.G.V} {i j : Part}
    (e : PartLink U R full v i z j) : z ∈ insert v (U.adj full v) := by
  have sub (v : U.G.V) : insert v (U.G.C v) ⊆ insert v (U.adj full v) := by
    cases full
    · exact subset_rfl
    · exact insert_subset_insert _ (U.G.sub v)
  cases e with
  | rotor | enter | leave | tree => exact mem_insert_self ..
  | peer s i z t j he =>
    have ht := U.peer_host v s i
    rw [he] at ht
    exact sub _ ht
  | bridge s i z t j he =>
    exact sub _ (Chart.near_host (mem_product.mp he).1)
  | tether s i z t j hm he =>
    subst full
    exact Chart.near_host (mem_product.mp he).1

theorem parent_mem (fits : U.Fits R c) (full : Bool) {x y : (U.graph R fits).V}
    (he : y ∈ U.neighbors R fits full x) :
    (U.parts R fits y).1 ∈ insert (U.parts R fits x).1 (U.adj full (U.parts R fits x).1) :=
  part_parent U R full (part_link U R fits full he)

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {k n : ℕ}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V}

theorem Preview.adjacent (p : Preview P Q T n) (R : Rotor F Y w) (fu : U.Fits R c) (fv : V.Fits R c)
    (mode : Bool) (hm : mode = true → full = true) {x x' : (U.graph R fu).V} {y : (V.graph R fv).V}
    (hn : k + 4 ≤ n) (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
    (he : (U.parts R fu x).2 = (V.parts R fv y).2) (hx : x' ∈ U.neighbors R fu mode x) :
    ∃ y' ∈ V.neighbors R fv mode y, T (k + 1) (U.parts R fu x').1 (V.parts R fv y').1 ∧
      (U.parts R fu x').2 = (V.parts R fv y').2 := by
  obtain ⟨z, ha, hz⟩ := p.move_link R mode hm hn hr (part_link U R fu mode hx)
  rw [he] at ha
  have hh := link_part V R fv mode ha
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at hh
  refine ⟨_, hh, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨hz, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-!
# Numbering child neighbors by relative names

Slot zero is reserved for the child itself. Number its strict
neighbors by the return hop at the parent and the hardware suffix.
The resulting order needs no ambient host names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)


private def coord (x y : (U.graph R fits).V) :=
  (U.chart.label (U.parts R fits x).1 (U.parts R fits y).1, (U.parts R fits y).2)

private def candidates (mode : Bool) (x : (U.graph R fits).V) :=
  ((U.neighbors R fits mode x).image (U.coord R fits x)).erase (U.coord R fits x x)

private theorem card_candidates (mode : Bool) (x : (U.graph R fits).V) :
    (U.candidates R fits mode x).card < 2 ^ (Child.width D Y mode) := by
  refine lt_of_le_of_lt (card_erase_le.trans card_image_le) ?_
  cases mode
  · exact Nat.lt_succ_of_le ((U.result R fits).core_degree x)
  · have hd := (U.result R fits).full_degree x
    have ht := Nat.le_pow_clog (by decide : 1 < 2) (4 + terminalWidth D Y)
    change ((U.result R fits).full x).card < 2 ^ Nat.clog 2 (4 + terminalWidth D Y)
    omega

private def number {A : Type} (s : Finset A) (x : A) : ℕ :=
  if hp : x ∈ s then (s.equivFin ⟨x, hp⟩).val + 1 else 0

private theorem number_le {A : Type} (s : Finset A) (x : A) : number s x ≤ s.card := by
  unfold number
  split
  · exact (s.equivFin _).isLt
  · exact Nat.zero_le _

private theorem number_inj {A : Type} (s : Finset A) (x : A) :
    Set.InjOn (number s) (insert x (s : Set A)) := by
  intro i hi j hj he
  unfold number at he
  split at he <;> split at he
  · exact congrArg Subtype.val (s.equivFin.injective (Fin.ext (Nat.add_right_cancel he)))
  · omega
  · omega
  · rename_i h₁ h₂
    exact (hi.resolve_right h₁).trans (hj.resolve_right h₂).symm

def index (full : Bool) (x y : (U.graph R fits).V) : B (Child.width D Y full) :=
  ⟨number (U.candidates R fits full x) (U.coord R fits x y),
    (number_le ..).trans_lt (U.card_candidates R fits full x)⟩

theorem index_self (full : Bool) (x : (U.graph R fits).V) : U.index R fits full x x = 0 := by
  apply Fin.ext
  simp [index, number, candidates]

theorem index_inj (full : Bool) (P : U.Reading full) (x : (U.graph R fits).V) :
    Set.InjOn (U.index R fits full x) (↑(insert x (U.neighbors R fits full x))) := by
  let f := U.coord R fits x
  let A := U.candidates R fits full x
  let base := (U.parts R fits x).1
  have info (i : (U.graph R fits).V) (hi : i ∈ insert x (U.neighbors R fits full x)) :
      f i ∈ insert (f x) (A : Set _) ∧
        (f i).1.elim base (U.post.nav base) = (U.parts R fits i).1 := by
    have hm : (U.parts R fits i).1 ∈ insert base (U.adj full base) := by
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_insert_self ..
      · exact U.parent_mem R fits full hi
    refine ⟨?_, ?_⟩
    · by_cases he : f i = f x
      · exact .inl he
      · have hi' := (mem_insert.mp hi).resolve_left (mt (congrArg f) he)
        exact .inr (mem_erase.mpr ⟨he, mem_image_of_mem _ hi'⟩)
    · change (U.chart.label base _).elim base _ = _
      rw [P.chart]
      refine label_spec _ ((mem_insert.mp hm).imp_right (fun h => ?_))
      obtain ⟨j, hj, _⟩ := (P.links _ _).mp h
      exact ⟨j, hj⟩
  intro i hi j hj he
  obtain ⟨hi, di⟩ := info i hi
  obtain ⟨hj, dj⟩ := info j hj
  have hh : f i = f j := number_inj A (f x) hi hj (congrArg Fin.val he)
  apply (U.parts R fits).injective
  exact Prod.ext (di.symm.trans (hh ▸ dj)) (congrArg (fun t => t.2) hh)

namespace Preview

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {n k : ℕ}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V} (p : Preview P Q T n)
    (R : Rotor F Y w) (fu : U.Fits R c) (fv : V.Fits R c)
    {x x' : (U.graph R fu).V} {y y' : (V.graph R fv).V}
    (hk : k + 4 ≤ n) (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
    (he : (U.parts R fu x).2 = (V.parts R fv y).2)
    (hr' : T n (U.parts R fu x').1 (V.parts R fv y').1)
    (he' : (U.parts R fu x').2 = (V.parts R fv y').2)

include p hk hr he hr' he'

private theorem neighbor_forward (mode : Bool) (hm : mode = true → full = true)
    (hx : x' ∈ U.neighbors R fu mode x) : y' ∈ V.neighbors R fv mode y := by
  obtain ⟨z, hz, ht, heq⟩ := p.adjacent R fu fv mode hm hk hr he hx
  have same : z = y' := (V.parts R fv).injective (Prod.ext
    ((p.same (p.widen (by omega) ht) hr').mp rfl) (heq.symm.trans he'))
  rwa [same] at hz

theorem neighbors_iff (mode : Bool) (hm : mode = true → full = true) :
    x' ∈ U.neighbors R fu mode x ↔ y' ∈ V.neighbors R fv mode y :=
  ⟨p.neighbor_forward R fu fv hk hr he hr' he' mode hm,
   p.symm.neighbor_forward R fv fu hk hr he.symm hr' he'.symm mode hm⟩

omit he in
private theorem same_coord : U.coord R fu x x' = V.coord R fv y y' :=
  Prod.ext (p.labels (by omega) hr hr') he'

omit hr' he' in
private theorem image_sub :
    (U.neighbors R fu full x).image (U.coord R fu x) ⊆
      (V.neighbors R fv full y).image (V.coord R fv y) := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb, ht, heq⟩ := p.adjacent R fu fv full id hk hr he hz
  exact mem_image.mpr ⟨b, hb, (p.same_coord R fu fv hk hr (p.widen (by omega) ht) heq).symm⟩

theorem idx_match : U.index R fu full x x' = V.index R fv full y y' := by
  have hset := subset_antisymm (p.image_sub R fu fv hk hr he)
    (p.symm.image_sub R fv fu hk hr he.symm)
  have self := p.same_coord R fu fv hk hr (p.widen (by omega) hr) he
  have eq := p.same_coord R fu fv hk hr hr' he'
  apply Fin.ext
  change number (U.candidates R fu full x) _ = number (V.candidates R fv full y) _
  unfold candidates
  rw [self, hset, eq]

end Preview
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Reassembling a reset from graph headers and block decisions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F)

abbrev graph := Format.pair (Neighborhood.Rows D.scheme.m D.scheme.d)
  (.vec D.scheme.m (.pair (.pair .bit .bit) (Group.Flags D.scheme.d)))

def header (r : D.format.obj) : (graph D).obj :=
  (D.nav r, fun v => ((D.live r v, D.frozen r v), D.flags r v))

abbrev body := Format.vec D.scheme.m (.vec D.scheme.h (output A D))

def assemble (r : (Format.pair (graph D) (body A D)).obj) : (whole A D).obj :=
  ((fun v => (r.1.1 v, fun j => (r.2 v j).1.1),
    fun v => ((r.1.2 v).1, (r.1.2 v).2, fun j => (r.2 v j).1.2)),
    fun v j => (r.2 v j).2)

theorem assemble_part (x : (whole A D).obj) :
    assemble A D (header D x.1, part A D x) = x := rfl

def assembleCost := (Format.pair (graph D) (body A D)).width + 2 * (whole A D).width

theorem assemble_net [Field F] :
    Circuit F (.pair (graph D) (body A D)) (whole A D) (assemble A D) (assembleCost A D) := by
  let idx : (whole A D).pins → (Format.pair (graph D) (body A D)).pins
    | .inl (.inl (v, .inl j)) => .inl (.inl (v, j))
    | .inl (.inl (v, .inr (b, j))) => .inr (v, b, .inl (.inl j))
    | .inl (.inr (v, .inl j)) => .inl (.inr (v, .inl j))
    | .inl (.inr (v, .inr (.inl j))) => .inl (.inr (v, .inr j))
    | .inl (.inr (v, .inr (.inr (b, j)))) => .inr (v, b, .inl (.inr j))
    | .inr (v, b, j) => .inr (v, b, .inr j)
  apply Circuit.project idx
  rintro _ ((⟨v, j|⟨b, j⟩⟩|⟨v, j|j|⟨b, j⟩⟩)|⟨v, b, j⟩) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

/-! # Applying a selected mixer to the short fields of every host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)
local notation "G" => Mixing.Groups A.scheme.h a (data A) A.scheme.m
local notation "D" => Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m)
local notation "R" => pair A k
local notation "B" => bank A a k

private def split (x : (R).obj) : (D).obj :=
  (x.2.1, fun v i => ((x.1.1 v).2 i, A.counter x.1 v i))

private def join (x : (Format.pair R G).obj) : (B).obj :=
  fun v => (A.nav x.1.1 v, fun i => (x.1.2.2 v, A.flags x.1.1 v, x.2 v i))

def packetCost := 10 * (R).width + 2 * (D).width + (G).width + 2 * (B).width + Mixing.applyCost A.scheme.h (data A) A.scheme.m

variable [Field F]

private theorem split_net : Circuit F R D (split A k) ((R).width + 2 * (D).width) := by
  let idx : (D).pins → (R).pins
    | .inl j => .inr (.inl j)
    | .inr (v, i, .inl j) => .inl (.inl (v, .inr (i, j)))
    | .inr (v, i, .inr j) => .inl (.inr (v, .inr (.inr (i, j))))
  exact Circuit.project idx (by rintro _ (j|⟨v, i, j|j⟩) <;> rfl)

private theorem join_net : Circuit F (.pair R G) B (join A a k) ((Format.pair R G).width + 2 * (B).width) := by
  let idx : (B).pins → (Format.pair R G).pins
    | (v, .inl j) => .inl (.inl (.inl (v, .inl j)))
    | (v, .inr (_, .inl j)) => .inl (.inr (.inr (v, j)))
    | (v, .inr (_, .inr (.inl j))) => .inl (.inl (.inr (v, .inr (.inl j))))
    | (v, .inr (i, .inr (.inr j))) => .inr (v, i, j)
  exact Circuit.project idx (by rintro _ ⟨v, j|⟨i, j|j|j⟩⟩ <;> rfl)

theorem packet_net : Circuit F R B (packet A a k ha) (packetCost A a k) := by
  have mix := (split_net A k).comp (Mixing.apply_mixer A.scheme.h a ha (data A) A.scheme.m)
  have net := ((Circuit.id F R).pair mix).comp (join_net A a k)
  exact net.mono (by rw [packetCost, Format.width_pair R G]; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Ports.Correspondence -/

/-! # Transporting the equality checks of exceptional paths -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
local notation "L" => terminalWidth Δ Y
local notation "m" => Detour.steps L

theorem old_start (e : U.G.E) :
    U.oldPlace R fit e false = (U.Z.group (U.G.ix e), U.stop R e 0) := by
  unfold stop
  rw [Detour.Switch.path_zero]
  rfl

theorem old_end (e : U.G.E) :
    U.oldPlace R fit e true = (U.Z.group (U.G.ix e), U.stop R e m) := by
  unfold stop
  rw [Detour.Switch.path_last]
  rfl

variable {U V R fit} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y) {e : U.Z.Exceptional} {f : V.Z.Exceptional}

include al in
theorem Alignment.joins (i : Fin (m + 1))
    (he : (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc))
    (hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc))
    (hn : ∀ b, endName U.post e.val b = endName V.post f.val b) :
    U.joins R x i e ↔ V.joins R y i f := by
  have wire (j : Fin m) (b : Bool) (hj : step j.val b = i.val) :
      x (.inr (.inr (j, e))) = y (.inr (.inr (j, f))) := by
    apply al.wire _ _ b
    · rw [detour_place, hj]; exact he
    · rw [detour_place, hj]; exact hf
    · simp only [rawKey, hn]
  unfold Setup.joins Rule.through
  apply Iff.of_eq
  apply congrArg₂ Eq
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact al.old _ _ false ((U.old_start R fit e.val).trans he) ((V.old_start R fit' f.val).trans hf) (hn false)
    | succ j =>
      simp only [Fin.cons_succ]
      exact wire j true rfl
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact al.old _ _ true ((U.old_end R fit e.val).trans he) ((V.old_end R fit' f.val).trans hf) (hn true)
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact wire j false rfl

variable {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include al p hk hr

private theorem pull_detours (hy : V.detours R σ z loc y) : U.detours R σ v loc x := by
  intro i e he
  let t := Detour.Switch.side L i.val
  have hv : Scheme.side U.G e.val t = v := (U.stop_side R e.val i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).1
  obtain ⟨g, hg, r⟩ := p.unit_pair (k := k) (by omega) e.val t z (Prod.mk.inj he).1 (hv ▸ hr)
  let f : V.Z.Exceptional := ⟨g, mt r.good.mpr e.property⟩
  have hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc) :=
    Prod.ext (r.group' p) (Prod.ext ((V.stop_side R g i).trans hg)
      ((r.stop p (by omega) R i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).2))
  exact (al.joins i he hf r.name).mpr (hy i f hf)

theorem Alignment.detours : U.detours R σ v loc x ↔ V.detours R σ z loc y :=
  ⟨pull_detours al.symm p.symm hk hr, pull_detours al p hk hr⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Corresponding ports of two programmed rotor copies -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {q : Schedule.Address h} {t : R.Hardware}

theorem old_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root false (U.delivery.inputAt (v, q) e) = t) :
    U.oldPlace R fit e.val.1.val e.val.2 = (σ, v, loc) := by
  rw [old_place, e.property, U.end_root]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl (he ▸ hs.2))

theorem direct_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root true (U.delivery.outputAt (v, q) e) = t) :
    U.rawPlace R fit (.inl (.inr e.val.1)) e.val.2 = (σ, v, loc) := by
  have aux {x : Site U.G.V h} (p : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
      U.delivery.outputAt x p = (U.delivery.plug p.val.1 p.val.2).2 := by
    obtain ⟨⟨j, b⟩, rfl⟩ := p
    rfl
  rw [direct_place, e.property, U.end_root, ← aux e, he]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl hs.2)

theorem inside_selected (e : U.delivery.LocalWires R (v, q)) (b : Bool) (hs : selected R σ loc q t)
    (he : cond b (U.localSupply R (v, q) e).2 (U.localSupply R (v, q) e).1 = t) :
    U.rawPlace R fit (.inl (.inl ⟨(v, q), e⟩)) b = (σ, v, loc) := by
  rw [local_place]
  unfold localSupply at he
  rw [he]
  exact Prod.ext hs.1 (Prod.ext rfl hs.2)

variable {U V R}

structure Program (v : U.G.V) (z : V.G.V) (q : Schedule.Address h)
    (e : U.End v q ≃ V.End z q) : Prop where
  side : ∀ i, i.val.2 = (e i).val.2
  name : ∀ i, endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2
  input : ∀ i, U.delivery.inputAt (v, q) i = V.delivery.inputAt (z, q) (e i)
  output : ∀ i, U.delivery.outputAt (v, q) i = V.delivery.outputAt (z, q) (e i)
  layers : U.delivery.layers (v, q) = V.delivery.layers (z, q)
  lane : ∀ i, ((U.delivery.lane (v, q) i).1.cast layers, (U.delivery.lane (v, q) i).2) =
    V.delivery.lane (z, q) (e i)
  config : ∀ j, U.delivery.config (v, q) j = V.delivery.config (z, q) (j.cast layers)

theorem Agree.program (p : Agree U V σ v z) (hq : Site.group a (v, q) = σ) :
    ∃ e, Program (U := U) (V := V) v z q e := by
  obtain ⟨m, e, hm⟩ := p.matching hq
  have name (i : U.End v q) :
      endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2 := (hm.contact i).symm
  have he (i : U.End v q) : i.val.2 = (e i).val.2 ∧
      Related U V v z i.val.2 i.val.1.val (e i).val.1.val := by
    obtain ⟨j, hj, hr⟩ := p.end_map hq i
    have eq : j = e i := endName_inj V.post V.hu V.Z (z, q) (by
      change endName V.post j.val.1.val j.val.2 = _
      rw [← hj, ← hr.name]
      exact name i)
    subst j
    exact ⟨hj, hr⟩
  refine ⟨e, fun i => (he i).1, name, fun i => p.input hq (he i).2.ix, fun i => (hm.output i).symm, p.layers hq, ?_,
    fun j => p.config hq _ _ rfl⟩
  intro i
  obtain ⟨hl, ht⟩ := Prod.mk.inj (p.lane hq (he i).1 (he i).2)
  exact Prod.ext (Fin.ext hl) ht

theorem Program.wire {e : U.End v q ≃ V.End z q} (p : Program v z q e) (R : Rotor F Y w)
    (i : U.delivery.LocalWires R (v, q)) :
    U.localKey R (v, q) i = V.localKey R (z, q) (R.supplyMap e p.layers i) ∧
    U.localSupply R (v, q) i = V.localSupply R (z, q) (R.supplyMap e p.layers i) := by
  have hl (i : U.End v q) := (Prod.mk.inj (p.lane i)).2
  rcases i with ⟨j, b⟩|⟨j, b⟩|⟨j, b⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inl,
      Rotor.pathEdge, p.input, hl, and_self]
  · exact ⟨rfl, rfl⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inr,
      Rotor.pathEdge, p.output, hl, and_self]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Corresponding stations implement the same reset packet -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y)

private theorem pair_read {T : Type} (f : T × Bool → Bool) (i : T) (b : Bool) :
    (if b then f (i, true) else f (i, false)) = f (i, b) := by cases b <;> rfl

variable (U R) (q : Schedule.Address h)

private def rotorIn (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  if i.val.2 then x (.inl (i.val.1.val, true)) else x (.inl (i.val.1.val, false))

private def rotorOut (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  x (.inr (.inl (.inr i.val.1)))

private def rotorRead (v : U.G.V) (x : U.Value R) (i : U.delivery.LocalWires R (v, q)) :=
  x (.inr (.inl (.inl ⟨(v, q), i⟩)))

-- Use the same enumeration of incident ends as the abstract delivery.
local instance {V : Type} {h : ℕ} : DecidableEq (Site V h) := Classical.decEq _

local instance {A : Type} [Fintype A] {n : ℕ} : Fintype (R.Supply A n) := inferInstance

private theorem rotor_eval (v : U.G.V) (x : U.Value R) (t : R.Hardware) :
    U.rotorWeight R x ((v, q), t) =
    (R.deployRule (U.delivery.inputAt (v, q)) (U.delivery.outputAt (v, q))
      (U.delivery.config (v, q)) (U.delivery.lane (v, q)) (U.delivery.input (v, q)) (U.delivery.routes (v, q))).entry () t
      (U.rotorIn R q v x) (U.rotorOut R q v x) (U.rotorRead R q v x) := by
  unfold rotorWeight rotorIn rotorOut rotorRead
  rw [Delivery.deploy_entry]

variable {U R q} {t : R.Hardware} {e : U.End v q ≃ V.End z q}
  (prog : Program v z q e) (hs : selected R σ loc q t)

include al prog hs in
private theorem input_eq (i : U.End v q) (hi : R.root false (U.delivery.inputAt (v, q) i) = t) :
    U.rotorIn R q v x i = V.rotorIn R q z y (e i) := by
  unfold rotorIn
  have h := U.old_selected R fit i hs hi
  have h' := V.old_selected R fit' (e i) hs ((congrArg (R.root false) (prog.input i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  have eq := al.old _ _ _ h h' hn
  have a := pair_read (x ∘ Sum.inl) i.val.1.val i.val.2
  have b := pair_read (y ∘ Sum.inl) (e i).val.1.val (e i).val.2
  rw [prog.side i] at eq
  rw [prog.side i] at a
  simp only [prog.side i]
  exact a.trans (eq.trans b.symm)

include al prog hs in
private theorem output_eq (i : U.End v q) (hi : R.root true (U.delivery.outputAt (v, q) i) = t) :
    U.rotorOut R q v x i = V.rotorOut R q z y (e i) := by
  have h := U.direct_selected R fit i hs hi
  have h' := V.direct_selected R fit' (e i) hs ((congrArg (R.root true) (prog.output i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  exact al.wire _ _ _ h h' (congrArg RawId.direct hn)

include al prog hs in
private theorem inside_eq (i : U.delivery.LocalWires R (v, q))
    (hi : (U.localSupply R (v, q) i).1 = t ∨ (U.localSupply R (v, q) i).2 = t) :
    U.rotorRead R q v x i = V.rotorRead R q z y (R.supplyMap e prog.layers i) := by
  obtain ⟨hkey, heq⟩ := prog.wire R i
  have hs' : ∃ b : Bool, cond b (U.localSupply R (v, q) i).2 (U.localSupply R (v, q) i).1 = t :=
    hi.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨b, hb⟩ := hs'
  exact al.wire _ _ _ (U.inside_selected R fit i b hs hb)
    (V.inside_selected R fit' (R.supplyMap e prog.layers i) b hs (heq ▸ hb)) hkey

include al in
theorem Alignment.rotor (p : Agree U V σ v z) {q : Schedule.Address h} {t : R.Hardware}
    (hs : selected R σ loc q t) :
    U.rotorWeight R x ((v, q), t) = V.rotorWeight R y ((z, q), t) := by
  obtain ⟨e, prog⟩ := p.program (q := q) hs.1
  rw [rotor_eval, rotor_eval]
  exact R.deploy_map _ _ _ _ _ _ _ _ _ _ _ _ e prog.layers prog.input prog.output
    prog.lane prog.config t _ _ _ _ _ _
    (input_eq al prog hs) (output_eq al prog hs) (inside_eq al prog hs)

include al in
theorem Alignment.main (p : Agree U V σ v z) :
    U.mainValue R σ v loc x = V.mainValue R σ z loc y := by
  unfold mainValue
  refine prod_congr rfl fun q _ => prod_congr rfl fun t _ => ?_
  split
  · exact al.rotor p ‹_›
  · rfl

include al in
theorem Alignment.value {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n)
    (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z) :
    U.valueAt R fit σ v loc x = V.valueAt R fit' σ z loc y := by
  simp only [value_eq, al.main (p.toSurvey.agree (by omega) hr), al.detours p hk hr]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Correspondence of both endpoints of each reset supply wire -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c c' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'}
  (R : Rotor F Y w) (fit : U.Fits R c) (fit' : V.Fits R c')
  (Q : Relation U V) (σ : Cell a) (k : ℕ)

inductive RawMode : U.Raw R → V.Raw R → Prop
  | inside (x : Schedule.Address h) (v z)
      (e : U.delivery.LocalWires R (v, x)) (f : V.delivery.LocalWires R (z, x)) :
      RawMode (.inl (.inl ⟨(v, x), e⟩)) (.inl (.inl ⟨(z, x), f⟩))
  | direct (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
      RawMode (.inl (.inr e)) (.inl (.inr f))
  | detour (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
      (r : UnitPair Q σ k e.val f.val) : RawMode (.inr (j, e)) (.inr (j, f))

structure RawPair (e : U.Raw R) (f : V.Raw R) : Prop where
  mode : RawMode R Q σ k e f
  key : ∀ t, U.rawKey R e t = V.rawKey R f t
  group : ∀ t, (U.rawPlace R fit e t).1 = σ
  group' : ∀ t, (V.rawPlace R fit' f t).1 = σ
  host : ∀ t, Q k (U.rawPlace R fit e t).2.1 (V.rawPlace R fit' f t).2.1
  coord : ∀ t, (U.rawPlace R fit e t).2.2 = (V.rawPlace R fit' f t).2.2

variable {Q σ k} {n : ℕ} (p : Region U V σ Q n)

include p in
theorem RawPair.direct (hk : k + (h - a) + 2 ≤ n)
    (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inl (.inr e)) (.inl (.inr f)) := by
  refine ⟨.direct _ _ r, fun t => congrArg RawId.direct (r.name t), ?_, ?_, ?_, ?_⟩
  · intro t; rw [direct_place]; exact r.group
  · intro t; rw [direct_place]; exact r.group' p
  · intro t; rw [direct_place, direct_place]; exact r.hosts t
  · intro t
    rw [direct_place, direct_place]
    exact congrArg Sum.inl (Prod.ext (r.drop p hk t)
      (congrArg (R.root true) (r.plug p hk e.property f.property t)))

include p in
theorem RawPair.detour (hk : k + (h - a) + 2 ≤ n)
    (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
    (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inr (j, e)) (.inr (j, f)) := by
  refine ⟨.detour _ _ _ r, fun t => congrArg (RawId.detour j.val) (r.name _), ?_, ?_, ?_, ?_⟩
  · intro t; rw [detour_place]; exact r.group
  · intro t; rw [detour_place]; exact r.group' p
  · intro t; simp only [detour_place, stop_side]; exact r.hosts _
  · intro t; rw [detour_place, detour_place]; exact r.stop p hk R _

include p in
/-- A hit at one endpoint identifies a supply at both endpoints.
The peer can use one extra step in the neighborhood relation. -/
theorem Region.raw (hk : k + (h - a) + 3 ≤ n) (e : U.Raw R) (t : Bool) (z : V.G.V)
    (hg : (U.rawPlace R fit e t).1 = σ) (hv : Q k (U.rawPlace R fit e t).2.1 z) :
    ∃ f, (V.rawPlace R fit' f t).2.1 = z ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  rcases e with (⟨⟨v, x⟩, b⟩|j)|⟨i, j⟩
  · simp only [local_place] at hg hv
    obtain ⟨d, hd, hl⟩ := (p.toSurvey.agree (by omega) hv).local_wire hg R b
    refine ⟨.inl (.inl ⟨(z, x), d⟩), by rw [local_place], .inside .., fun _ => hd, ?_, ?_, ?_, ?_⟩
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place, local_place]; exact p.widen (by omega) hv
    · intro t
      simp only [local_place]
      unfold localSupply at hl
      rw [hl]
      rfl
  · simp only [direct_place] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val t z hg hv
    let g := Subtype.mk f (hr.good.mp j.2)
    exact ⟨.inl (.inr g), by rw [direct_place]; exact hf,
      RawPair.direct R fit fit' p (by omega) j g hr⟩
  · simp only [detour_place, stop_side] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val _ z hg hv
    let g : V.Z.Exceptional := ⟨f, mt hr.good.mpr j.2⟩
    exact ⟨.inr (i, g), by simp only [detour_place, stop_side]; exact hf,
      RawPair.detour R fit fit' p (by omega) i j g hr⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Visible and hidden span names at a reset station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev At := Cell a × (U.result R fit).vertex
abbrev station (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  (U.place R fit).symm (σ, v, loc)

inductive PortId (R : Rotor F Y w) (h : ℕ) where
  | border (b : Cell h) (j : ℕ)
  | demand (t : Bool) (name : ℕ)
  | line (visible t : Bool) (id : RawId R h)

variable (v : U.At R fit)
local notation "Dlv" => U.result R fit

def portKey : Reset.Port U.post Dlv v → PortId R h
  | .inl ⟨.inl q, _⟩ => .border (U.G.units.place q.val.1).2 q.val.2.val
  | .inl ⟨.inr (e, t), _⟩ => .line true t (U.rawKey R e.val t)
  | .inr ⟨.inl e, _⟩ => .demand false (endName U.post e false)
  | .inr ⟨.inr (.inl e), _⟩ => .demand true (endName U.post e true)
  | .inr ⟨.inr (.inr e), _⟩ => .line false false (U.rawKey R e false)

theorem exterior_key (j : U.post.toPresentation.BorderSpan) (hj) :
    U.portKey R fit v (exterior U.post Dlv v j hj) =
      .border (U.G.units.place j.val.1).2 j.val.2.val := rfl

theorem demand_key (e : U.G.E) (t : Bool) (he) :
    U.portKey R fit v (demand U.post Dlv v e t he) = .demand t (endName U.post e t) := by
  cases t <;> rfl

theorem supply_key (e : U.Raw R) (t : Bool) (he) :
    U.portKey R fit v (supply U.post Dlv v e t he) =
      if ((Dlv).supply e).1 = ((Dlv).supply e).2 then .line false false (U.rawKey R e false)
      else .line true t (U.rawKey R e t) := by
  unfold supply
  split <;> rfl

theorem supply_place (e : U.Raw R) (t : Bool) :
    U.place R fit (supplySite Dlv e t) = U.rawPlace R fit e t := rfl

theorem demand_place (e : U.G.E) (t : Bool) :
    U.place R fit (demandSite Dlv e t) = U.oldPlace R fit e t := by rw [oldPlace, point_eq]

theorem owner_place (p : U.G.V × Cell h) :
    U.place R fit ((Dlv).owner p) = (U.Z.group p.2, p.1,
      .inl (((U.Z.leaf p).drop a).2, R.root false (U.delivery.terminal p))) := rfl

private theorem unique_border {j k : U.post.toPresentation.BorderSpan}
    (he : (Dlv).owner (U.G.units.place j.val.1) = (Dlv).owner (U.G.units.place k.val.1))
    (hb : (U.G.units.place j.val.1).2 = (U.G.units.place k.val.1).2) (hs : j.val.2.val = k.val.2.val) :
    j = k := by
  have hp := congrArg (U.place R fit) he
  rw [owner_place, owner_place] at hp
  have hplace : U.G.units.place j.val.1 = U.G.units.place k.val.1 :=
    Prod.ext (congrArg (fun p => p.2.1) hp) hb
  apply Subtype.ext
  refine Prod.ext ?_ (Fin.ext hs)
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, hplace]

private theorem unique_demand {e f : U.G.E} (t : Bool)
    (he : demandSite Dlv e t = demandSite Dlv f t) (hh : endName U.post e t = endName U.post f t) : e = f := by
  apply U.end_inj_at _ hh
  have hp := congrArg (U.place R fit) he
  simp only [demand_place, old_place] at hp
  exact congrArg (fun p => p.2.1) hp

theorem portKey_injective : Function.Injective (U.portKey R fit v) := by
  rintro (⟨j|⟨e, t⟩, he⟩ | ⟨e|e|e, he⟩) (⟨k|⟨f, b⟩, hf⟩ | ⟨f|f|f, hf⟩) hh <;>
    simp [portKey] at hh
  · have : j = k := unique_border U R fit (he.trans hf.symm) hh.1 hh.2
    subst k; rfl
  · obtain ⟨rfl, hk⟩ := hh
    have hp : U.rawPlace R fit e.val t = U.rawPlace R fit f.val t :=
      congrArg (U.place R fit) (he.trans hf.symm)
    have : e = f := Subtype.ext (U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hk)
    subst f; rfl
  · have : e = f := unique_demand U R fit false (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have : e = f := unique_demand U R fit true (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have hp : U.rawPlace R fit e false = U.rawPlace R fit f false :=
      congrArg (fun p => U.place R fit p.1) (he.trans hf.symm)
    have : e = f := U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hh
    subst f; rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Resident wires and their peer endpoints -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n : ℕ} {t : Bool}

theorem RawPair.loop {e : U.Raw R} {f : V.Raw R} (r : RawPair R fit fit' Q σ k e f)
    (p : Region U V σ Q n) (hk : k ≤ n) :
    ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 ↔
      ((V.result R fit').supply f).1 = ((V.result R fit').supply f).2 := by
  have eqn : U.rawPlace R fit e false = U.rawPlace R fit e true ↔
      V.rawPlace R fit' f false = V.rawPlace R fit' f true := by
    have ha := p.same (p.widen hk (r.host false)) (p.widen hk (r.host true))
    simp only [Prod.ext_iff, r.group, r.group', r.coord, ha]
  simpa only [rawPlace, Bool.cond_false, Bool.cond_true, Equiv.apply_eq_iff_eq] using eqn

theorem old_at {e : U.G.E} : demandSite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.oldPlace R fit e t = (σ, v, loc) := by
  rw [station, Equiv.eq_symm_apply, demand_place]

theorem raw_at {e : U.Raw R} : supplySite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.rawPlace R fit e t = (σ, v, loc) := (U.place R fit).eq_symm_apply

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include p hk hr

theorem Region.old_here {e : U.G.E} (he : U.oldPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.oldPlace R fit' f t = (σ, z, loc) ∧ UnitPair Q σ (k + 1) e f := by
  simp only [old_place, Prod.mk.injEq] at he
  obtain ⟨f, hf, r⟩ := p.unit_pair (by omega) e t z he.1 (he.2.1 ▸ hr)
  refine ⟨f, ?_, r⟩
  simp only [old_place, Prod.mk.injEq]
  refine ⟨r.group' p, hf, ?_⟩
  rw [← he.2.2]
  exact congrArg Sum.inl (Prod.ext (r.drop p (by omega) t).symm
    (congrArg (R.root false) (r.terminal p (by omega) t).symm))

theorem Region.raw_here {e : U.Raw R} (he : U.rawPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.rawPlace R fit' f t = (σ, z, loc) ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨f, hf, r⟩ := p.raw R fit fit' hk e t z (by rw [he]) (by rwa [he])
  exact ⟨f, Prod.ext (r.group' t) (Prod.ext hf ((r.coord t).symm.trans (by rw [he]))), r⟩

theorem Region.raw_pair {e : U.Raw R} {f : V.Raw R}
    (he : U.rawPlace R fit e t = (σ, v, loc)) (hf : V.rawPlace R fit' f t = (σ, z, loc))
    (hn : U.rawKey R e t = V.rawKey R f t) : RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨j, hj, r⟩ := p.raw_here (fit' := fit') hk hr he
  have : j = f := V.raw_inj R fit' (by rw [hj, hf]) ((r.key t).symm.trans hn)
  rwa [this] at r

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The scheduled reset has a short local factorization -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Spectral.Packet Classical

namespace Delivery
variable {P U X W F : Type} [Fintype P] [Field F] [Fintype X] [Fintype U]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem deploy_simple : (d.deployRule R).Simple := by
  unfold deployRule
  apply Rule.Simple.join_outputs
  apply Rule.Simple.select
  apply Rule.Simple.place
  apply Rule.Simple.parallel
  intro x
  exact R.deploy_simple _ _ _ _ _ _

end Delivery

namespace Schedule
variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
  {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
  {l : V → Cell h → ℝ} {u g ε : ℝ}
  (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
  (D : Z.Dispatch o w) (R : Rotor F Y w)
  (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
  (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

theorem rule_simple : (Z.rule D R sw ok).Simple := by
  unfold rule
  apply Rule.Simple.partition
  · apply Rule.Simple.congr
    · exact (D.deploy_simple R).place _
    · rfl
  · apply Rule.Simple.place
    unfold Detour.Switch.rule
    apply Rule.Simple.congr
    · exact Rule.path_simple _ _
    · rfl

end Schedule
end OAI.LinearAlgebra.MatrixExponent.Packing

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem result_simple (fits : U.Fits R c) : (U.result R fits).rule.Simple :=
  U.Z.rule_simple U.delivery R _ _

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Serializing the outgoing spans and local tensor after a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Allocation

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D}
  {m d h' e ℓ cap : ℕ} {len : B ℓ → ℕ} {decode : B cap → (B e → ℕ → Bool) → F}

local notation "U" => scheme m d h' e ℓ cap len decode
local notation "Host" => endHost (q := q)
local notation "R" => Post.record d e ℓ (Format.addr cap)

variable (A : Allocation p q (scheme m d h' e ℓ cap len decode)) (size : Face p q → B ℓ)
  (payload : Cell a × q.vertex → B cap) (nav : B m → B d → B m)

def header : Face p q → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) => (size (.inr (b, t)), t, true, A.index (Host b t) (Host b (!t)), A.unitSeat b (!t))

def fields (v : Cell a × q.vertex) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Cell a × q.vertex) : (R).obj :=
  (true, A.fields size v, payload v)

def records (x : B m) (y : B h') : (R).obj :=
  Function.extend A.vertex (A.localRecord size payload) (fun _ => Post.vacant) (x, y, 0)

def output : (U).format.obj := fun v => (nav v, (R).serial ∘ A.records size payload v)

local notation "out" => A.output size payload nav

theorem read_output (v : (U).Vtx) :
    (U).pattern out v = pattern len decode (A.records size payload v.1 v.2.1) :=
  congrArg (pattern len decode) ((R).serial.symm_apply_apply _)

theorem record_at (v : Cell a × q.vertex) :
    A.records size payload (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size payload v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : (U).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size payload v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e ℓ cap ((out (A.host v.2)).2 (A.block v.1))).val ≤
      Dense.used (payload v).val + (Post.headerFmt d e ℓ).width := by
  change Dense.used (Post.order d e ℓ cap
    ((R).serial (A.records size payload (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [record_at]
  exact Post.order_length (A.localRecord size payload v)

theorem used (j : Face p q) :
    (A.records size payload (A.span j).1.1 (A.span j).1.2.1).2.1 (A.span j).2 = A.header size j := by
  let v := whereAt p q j
  change (A.records size payload (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
  rw [record_at]
  let t : Visible p q v := ⟨j, rfl⟩
  change A.fields size v (A.seat v t) = A.header size t.val
  rw [fields, (A.seat v).injective.extend_apply]

theorem idle (t : (U).Span) (ht : t ∉ Set.range A.span) :
    (A.records size payload t.1.1 t.1.2.1).2.1 t.2 = Post.unused := by
  rcases t with ⟨v, j⟩
  by_cases hv : v ∈ Set.range A.vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [record_at]
    have hn : j ∉ Set.range (A.seat w) := by
      rintro ⟨t, rfl⟩
      exact ht ⟨t.val, Prod.ext (congrArg A.vertex t.property) (A.slot_eq w t)⟩
    change A.fields size w j = _
    rw [fields, Function.extend_apply' _ _ _ hn]
  · rw [record_vacant _ _ _ _ hv]
    rfl

theorem exposed_direction (j : p.toPresentation.BorderSpan) :
    (U).direction out (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, read_output]
  simp only [pattern, used, header]

variable (h₀ : len 0 = 0) (hlen : ∀ j, len (size j) = visibleWidth p q j)

include h₀ hlen in
theorem lengths : A.Lengths out where
  used j := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.used]
    rcases j with j|⟨b, t⟩ <;> exact hlen _
  idle t ht := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.idle _ _ _ ht]
    exact h₀

local notation "l" => A.lengths size payload nav h₀ hlen

theorem agrees
    (hop : ∀ (b : q.Survivors) t,
      nav (A.host (Host b t)) (A.index (Host b t) (Host b (!t))) = A.host (Host b (!t)))
    (H : ∀ v (x : B e → ℕ → Bool), decode (payload v) x =
      Transcript.sample ((q.contract G.units).table v)
        (fun j => let y := (visibleBits p q v).symm j; x (A.seat v y.1) y.2.val)) :
    A.Agrees l where
  sample v t := by
    rw [table_eq len decode out _ _ (A.read_output size payload nav _), record_at]
    change decode (payload v) _ = _
    rw [H]
    apply congrArg
    funext i
    obtain ⟨⟨j, b⟩, rfl⟩ := (visibleBits p q v).surjective i
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, A.pin_at]
    have ht : b.val < (U).width out (A.vertex v, A.seat v j) := by
      rw [A.length_at l]
      exact b.isLt
    exact dif_pos ht
  vacant v hv t := by
    rw [table_eq len decode out _ _ (A.read_output size payload nav _), record_vacant _ _ _ _ hv]
    rfl
  outside j := by
    rw [Scheme.peer, read_output]
    simp only [pattern, used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, read_output]
    simp only [pattern, A.idle _ _ t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, read_output]
    simp only [pattern, used, header]
  link b t := by
    dsimp only
    rw [read_output]
    simp only [pattern, used, header, ↓reduceIte]
  nav b t := hop b t

theorem boundary (H : A.Agrees l) (t : slots x ⊕ slots y) :
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := (A.presentation l H).toSeating.ends (boundaryEnd _ t)
    (U).width out b'.1 = S.width r b.1 ∧ (U).direction out b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.toPresentation.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.toPresentation.border_pin, A.exposed_pin]
  exact ⟨(l).used (.inl j.1), A.exposed_direction size payload nav j.1, rfl⟩

theorem floor (H : A.Agrees l) {w : ℕ} (hw : ∀ b, w ≤ p.toPresentation.borderWidth b) :
    ∀ b, w ≤ (A.presentation l H).borderWidth b := by
  let p' := A.presentation l H
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits j)
  have h := (A.boundary size payload nav h₀ hlen H (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at h
  exact (hw _).trans_eq h.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Allocation
end

/-! # Posting a reset network from descriptions of the local tensors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} (b : Book S u e cap)
  (A : Allocation p q (b.scheme m d h')) (nav : B m → B d → B m)

abbrev data (v : Cell a × q.vertex) := b.payload p q v (A.seat v)

abbrev output := A.output (b.size p q) (b.data A) nav

local notation "Host" => Allocation.endHost (q := q)

/-- A recipe witnesses the length bound. Only its decoded function
determines the emitted label. -/
structure Ready : Prop where
  sizes : ∀ j, b.len (b.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j
  hop : ∀ (t : q.Survivors) i,
    nav (A.host (Host t i)) (A.index (Host t i) (Host t (!i))) = A.host (Host t (!i))
  describe : ∀ v, ∃ c : Recipe S e,
    run b.ord u c = localEval p q v (A.seat v) ∧ Dense.cost c.2 = inherited p q v b.ord
  budget : ∀ v, overhead S e + inherited p q v b.ord ≤ cap

namespace Ready

variable {b A nav} (H : b.Ready A nav)
local notation "out" => b.output A nav
local notation "U" => b.scheme m d h'

include H in
theorem length (j : Face p q) : b.len (b.size p q j) = visibleWidth p q j := by
  cases j with
  | inl j => exact H.sizes j
  | inr _ => exact b.unit

include H in
theorem lengths : A.Lengths out := A.lengths (b.size p q) (b.data A) nav b.zero H.length

include H in
theorem data_spec (v : Cell a × q.vertex) :
    decoder b.ord u cap (b.data A v) = localEval p q v (A.seat v) ∧
      Dense.used (b.data A v).val ≤ overhead S e + inherited p q v b.ord := by
  obtain ⟨c, hc, hl⟩ := H.describe v
  rw [← hl]
  exact canonical_spec c hc (by rw [hl]; exact H.budget v)

theorem agrees : A.Agrees H.lengths :=
  A.agrees (b.size p q) (b.data A) nav b.zero H.length H.hop (fun v t => congrFun (H.data_spec v).1 t)

def posting : (U).Posting out (G.afterReset q) := A.posting H.lengths H.agrees

theorem boundary (t : slots x ⊕ slots y) :
    let i := p.toSeating.ends (boundaryEnd _ t)
    let j := H.posting.toSeating.ends (boundaryEnd _ t)
    (U).width out j.1 = S.width r i.1 ∧ (U).direction out j.1 = S.direction r i.1 ∧
      j.2.val = i.2.val :=
  A.boundary (b.size p q) (b.data A) nav b.zero H.length H.agrees t

theorem floor {w : ℕ} (hw : ∀ j, w ≤ p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  A.floor (b.size p q) (b.data A) nav b.zero H.length H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := H.posting.toPresentation
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have hh := (H.boundary (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at hh
  exact Eq.mp (congrArg (· ∈ W) hh.symm) (hw t.1)

include H in
theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e b.d cap ((out (A.host v.2)).2 (A.block v.1))).val ≤
      (Post.headerFmt d e b.d).width + overhead S e + inherited p q v b.ord := by
  refine (A.stored (b.size p q) (b.data A) nav v).trans ?_
  have := (H.data_spec v).2
  omega

end Ready
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Ports.Eval -/

/-! # Old vertices and exterior spans resident at a reset station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  (U V : Setup S h u a Δ D Y w B') {R : Rotor F Y w}
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}

def Tags (σ : Cell a) (v : U.G.V) (z : V.G.V) :=
  ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j

private theorem positive_arity (t : U.G.diagram.V) :
    0 < U.G.diagram.arity t ↔ ∃ j, 0 < S.width U.r (U.post.vertex t, j) := by
  have he : 0 < U.G.diagram.arity t ↔ Nonempty (S.LocalPin U.r (U.post.vertex t)) := by
    rw [← Fintype.card_pos_iff, ← Fintype.card_congr (U.post.pin t)]
    simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]
  rw [he]
  exact ⟨fun ⟨⟨j, i⟩⟩ => ⟨j, i.pos⟩, fun ⟨j, hj⟩ => ⟨⟨j, ⟨0, hj⟩⟩⟩⟩

private theorem exists_vertex (v : U.G.V) (j : Cell h) (t : B S.e) (ht : 0 < (U.pat v j).width 0 t) :
    ∃ x, 0 < U.G.diagram.arity x ∧ U.G.units.place x = (v, j) := by
  let b : S.Vtx := (U.post.host v, U.post.block j, 0)
  obtain ⟨x, hx⟩ := U.post.cover ⟨(b, t), ⟨0, ht⟩⟩
  change U.post.vertex x = b at hx
  refine ⟨x, (U.positive_arity x).mpr ⟨t, by rw [hx]; exact ht⟩, ?_⟩
  rw [U.post.vertex_eq] at hx
  exact Prod.ext (U.post.host.injective (Prod.mk.inj hx).1)
    (U.post.block.injective (Prod.mk.inj (Prod.mk.inj hx).2).1)

variable {U V} [NeZero Y] [NeZero w] {fit : U.Fits R c} {fit' : V.Fits R c}
  (p : Agree U V σ v z) (ht : U.Tags V σ v z)

include p ht in
omit [NeZero Y] [NeZero w] in
theorem Tags.symm : V.Tags U σ z v := fun j hj => (ht j ((p.group j).trans hj)).symm

theorem owner_here {s : U.G.V × Cell h} (he : (U.result R fit).owner s = U.station R fit σ v loc) :
    U.Z.group s.2 = σ ∧ s.1 = v := by
  have := (U.place R fit).eq_symm_apply.mp he
  simp only [owner_place, Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1⟩

include p in
theorem Agree.owner_here {s : U.G.V × Cell h}
    (he : (U.result R fit).owner s = U.station R fit σ v loc) :
    (V.result R fit').owner (z, s.2) = V.station R fit' σ z loc := by
  obtain ⟨v', j⟩ := s
  obtain ⟨hg, hv⟩ := Setup.owner_here he
  change v' = v at hv
  subst v'
  have hdrop := congrArg (fun b => (Site.drop a ((), b)).2) (p.leaf j hg)
  change ((U.Z.leaf (v, j)).drop a).2 = ((V.Z.leaf (z, j)).drop a).2 at hdrop
  simp only [station, Equiv.eq_symm_apply, owner_place, Prod.mk.injEq, true_and] at he ⊢
  rwa [← p.group, ← hdrop, ← p.terminal j hg]

abbrev Actors (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
    (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  Live (U.result R fit) (U.station R fit σ v loc)

def blockOf (t : U.Actors R fit σ v loc) : Cell h := (U.G.units.place t.val).2

theorem actor_label (t : U.Actors R fit σ v loc) :
    oldLabel U.post t.val = (U.tag v (blockOf t), 0) := by
  unfold oldLabel
  rw [U.post.vertex_eq, (Setup.owner_here t.2.2).2]
  rfl

private theorem block_inj : Function.Injective (blockOf (U := U) (fit := fit) (σ := σ) (v := v) (loc := loc)) := by
  intro i j he
  apply Subtype.ext
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, (owner_here i.2.2).2, (owner_here j.2.2).2]
  unfold blockOf at he
  rw [he]

include p ht in
private theorem Agree.actor_map (t : U.Actors R fit σ v loc) :
    ∃ t' : V.Actors R fit' σ z loc, blockOf t = blockOf t' := by
  obtain ⟨j, hj⟩ := (U.positive_arity t.val).mp t.2.1
  have htag := ht (blockOf t) (Setup.owner_here t.2.2).1
  rw [U.post.vertex_eq, (Setup.owner_here t.2.2).2] at hj
  change 0 < (S.decode (U.tag v (blockOf t))).width 0 j at hj
  rw [htag] at hj
  obtain ⟨x, hx, he⟩ := V.exists_vertex _ _ j hj
  refine ⟨⟨x, hx, by rw [he]; exact p.owner_here t.2.2⟩, (congrArg Prod.snd he).symm⟩

include p ht in
theorem Agree.actors :
    ∃ e : U.Actors R fit σ v loc ≃ V.Actors R fit' σ z loc, ∀ t, blockOf (e t) = blockOf t :=
  Dispatch.equivalent _ _ block_inj block_inj (p.actor_map ht) (p.symm.actor_map (ht.symm p))

include p ht in
theorem Agree.border_map (t : U.post.toPresentation.BorderSpan)
    (he : (U.result R fit).owner (U.G.units.place t.val.1) = U.station R fit σ v loc) :
    ∃ j : V.post.toPresentation.BorderSpan,
      (V.result R fit').owner (V.G.units.place j.val.1) = V.station R fit' σ z loc ∧
      (V.G.units.place j.val.1).2 = (U.G.units.place t.val.1).2 ∧ j.val.2 = t.val.2 ∧
      V.post.toPresentation.borderWidth j = U.post.toPresentation.borderWidth t := by
  let i := (U.G.units.place t.val.1).2
  have hl : U.pat v i = V.pat z i := congrArg S.decode (ht i (Setup.owner_here he).1)
  have hv : U.post.vertex t.val.1 = (U.post.host v, U.post.block i, 0) := by
    rw [U.post.vertex_eq, (Setup.owner_here he).2]
  have h := t.property
  rw [hv] at h
  have hm : 0 < (V.pat z i).width 0 t.val.2 := by rw [← hl]; exact h.1
  obtain ⟨x, _, hx⟩ := V.exists_vertex _ _ _ hm
  have hz : V.post.vertex x = (V.post.host z, V.post.block i, 0) := by rw [V.post.vertex_eq, hx]
  have hh : S.peer V.r (V.post.vertex x, t.val.2) = none := by
    rw [hz]
    have hs : (U.pat v i).peer 0 t.val.2 = none := by simpa [pat, tag, Scheme.peer, Scheme.pattern] using h.2
    rw [hl] at hs
    simpa [pat, tag, Scheme.peer, Scheme.pattern] using hs
  let j : V.post.toPresentation.BorderSpan := ⟨(x, t.val.2), by rw [hz]; exact hm, hh⟩
  refine ⟨j, ?_, congrArg Prod.snd hx, rfl, ?_⟩
  · change (V.result R fit').owner (V.G.units.place x) = _
    rw [hx]; exact p.owner_here he
  · change S.width V.r (V.post.vertex x, _) = S.width U.r (U.post.vertex t.val.1, _)
    rw [hz, hv]
    exact congrArg (fun p : Pattern F S.d S.k S.e => p.width 0 t.val.2) hl.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The visible and hidden carriers at matching reset stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

abbrev Seen := Visible U.post (U.result R fit) (U.station R fit σ v loc)
abbrev Unseen := Hidden (U.result R fit) (U.station R fit σ v loc)

def visibleKey (t : U.Seen R fit σ v loc) := U.portKey R fit _ (.inl t)
def hiddenKey (t : U.Unseen R fit σ v loc) := U.portKey R fit _ (.inr t)

theorem visible_inj : Function.Injective (U.visibleKey R fit σ v loc) :=
  fun _ _ he => Sum.inl.inj (U.portKey_injective R fit _ he)

theorem hidden_inj : Function.Injective (U.hiddenKey R fit σ v loc) :=
  fun _ _ he => Sum.inr.inj (U.portKey_injective R fit _ he)

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V} {Q : Relation U V} {k n : ℕ}

theorem distinct_keys (j : U.Seen R fit σ v loc) (t : V.Unseen R fit' σ z loc) :
    U.visibleKey R fit σ v loc j ≠ V.hiddenKey R fit' σ z loc t := by
  rcases j with ⟨j | ⟨q, b⟩, hj⟩ <;> rcases t with ⟨e|e|e, he⟩ <;>
    simp [visibleKey, hiddenKey, portKey]

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  (ht : U.Tags V σ v z)

include p hk hr ht in
theorem Region.visible_map (t : U.Seen R fit σ v loc) :
    ∃ j : V.Seen R fit' σ z loc, U.visibleKey R fit σ v loc t = V.visibleKey R fit' σ z loc j ∧
      visibleWidth U.post (U.result R fit) t.val = visibleWidth V.post (V.result R fit') j.val := by
  rcases t with ⟨q | ⟨e, b⟩, he⟩
  · obtain ⟨j, hj, hb, hs, hw⟩ := (p.toSurvey.agree (by omega) hr).border_map (fit' := fit') ht q he
    refine ⟨⟨.inl j, hj⟩, ?_, hw.symm⟩
    exact congrArg₂ PortId.border hb.symm (congrArg Fin.val hs.symm)
  · obtain ⟨f, hf, r⟩ := p.raw_here (fit' := fit') hk hr (raw_at.mp he)
    let g : (V.result R fit').Survivors := ⟨f, mt (r.loop p (by omega)).mpr e.property⟩
    exact ⟨⟨.inr (g, b), raw_at.mpr hf⟩, congrArg (PortId.line true b) (r.key b), rfl⟩

include p hk hr ht in
theorem Region.visible :
    ∃ e : U.Seen R fit σ v loc ≃ V.Seen R fit' σ z loc, ∀ t,
      V.visibleKey R fit' σ z loc (e t) = U.visibleKey R fit σ v loc t ∧
      visibleWidth V.post (V.result R fit') (e t).val = visibleWidth U.post (U.result R fit) t.val := by
  have a := p.visible_map (fit := fit) (fit' := fit') (loc := loc) hk hr ht
  have b := p.symm.visible_map (fit := fit') (fit' := fit) (loc := loc) hk hr
    (ht.symm (p.toSurvey.agree (by omega) hr))
  obtain ⟨e, he⟩ := Dispatch.equivalent _ _ (U.visible_inj R fit σ v loc) (V.visible_inj R fit' σ z loc)
    (fun x => (a x).imp (fun _ h => h.1)) (fun x => (b x).imp (fun _ h => h.1))
  refine ⟨e, fun t => ⟨he t, ?_⟩⟩
  obtain ⟨q, hq, hw⟩ := b (e t)
  rw [U.visible_inj R fit σ v loc (hq.symm.trans (he t))] at hw
  exact hw

include p hk hr in
private theorem Region.hidden_map (t : U.Unseen R fit σ v loc) :
    ∃ j : V.Unseen R fit' σ z loc, U.hiddenKey R fit σ v loc t = V.hiddenKey R fit' σ z loc j := by
  rcases t with ⟨e|e|e, he⟩
  · have h : demandSite (U.result R fit) e false = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.old_here (fit' := fit') hk hr (old_at.mp h)
    exact ⟨⟨.inl f, Prod.ext (old_at.mpr hf) (old_at.mpr hf)⟩, congrArg (PortId.demand false) (r.name false)⟩
  · have h : demandSite (U.result R fit) e true = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.old_here (fit' := fit') hk hr (old_at.mp h)
    exact ⟨⟨.inr (.inl f), Prod.ext (old_at.mpr hf) (old_at.mpr hf)⟩,
      congrArg (PortId.demand true) (r.name true)⟩
  · have h : supplySite (U.result R fit) e false = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.raw_here (fit' := fit') hk hr (raw_at.mp h)
    have hh := (r.loop p (by omega)).mp ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    exact ⟨⟨.inr (.inr f), Prod.ext (raw_at.mpr hf) (hh.symm.trans (raw_at.mpr hf))⟩,
      congrArg (PortId.line false false) (r.key false)⟩

include p hk hr in
theorem Region.hidden :
    ∃ e : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc, ∀ t,
      V.hiddenKey R fit' σ z loc (e t) = U.hiddenKey R fit σ v loc t :=
  Dispatch.equivalent _ _ (U.hidden_inj ..) (V.hidden_inj ..)
    (p.hidden_map hk hr) (p.symm.hidden_map hk hr)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Reading the same reset rule on matching port tapes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

abbrev Pins := Port U.post (U.result R fit) (U.station R fit σ v loc)
abbrev Readings := Tape U.post (U.result R fit) (U.station R fit σ v loc)

def values (x : U.Readings R fit σ v loc) (j : Fin u) : U.Value R :=
  Sum.elim (fun i => inBits U.post _ _ x i.2 j i.1) (outBits U.post _ _ x j)

private theorem loop_port (e : U.Raw R) (h₁ : supplySite (U.result R fit) e false = U.station R fit σ v loc)
    (h₂ : supplySite (U.result R fit) e true = U.station R fit σ v loc) :
    supply U.post (U.result R fit) (U.station R fit σ v loc) e false h₁ = supply U.post (U.result R fit) (U.station R fit σ v loc) e true h₂ := by
  have he : ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 := h₁.trans h₂.symm
  simp only [supply, dif_pos he]

private theorem read_line (x : U.Readings R fit σ v loc) (j : Fin u) (e : U.Raw R) (t : Bool)
    (he : supplySite (U.result R fit) e t = U.station R fit σ v loc) :
    U.values R fit σ v loc x j (.inr e) = x (supply U.post (U.result R fit) (U.station R fit σ v loc) e t he)
      (j.cast (width_supply U.post (U.result R fit) (U.station R fit σ v loc) e t he).symm) := by
  change outBits U.post (U.result R fit) (U.station R fit σ v loc) x j e = _
  unfold outBits
  cases t
  · rw [dif_pos he]
  · by_cases hf : supplySite (U.result R fit) e false = U.station R fit σ v loc
    · rw [dif_pos hf]
      congr 1
      · exact U.loop_port R fit σ v loc e hf he
      · apply (Fin.heq_ext_iff ((width_supply ..).trans (width_supply ..).symm)).mpr
        rfl
    · rw [dif_neg hf, dif_pos he]

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V} {Q : Relation U V} {k n : ℕ}

def Reads (x : U.Readings R fit σ v loc) (y : V.Readings R fit' σ z loc) : Prop :=
  ∀ i j, U.portKey R fit _ i = V.portKey R fit' _ j →
    ∀ t t', t.val = t'.val → x i t = y j t'

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  {x : U.Readings R fit σ v loc} {y : V.Readings R fit' σ z loc} (hread : Reads x y)

include p hk hr hread in
theorem Region.alignment (j : Fin u) : Alignment R fit fit' σ v z loc
    (U.values R fit σ v loc x j) (V.values R fit' σ z loc y j) := by
  constructor
  · intro e f t he hf hn
    have he' := old_at.mpr he
    have hf' := old_at.mpr hf
    change inBits U.post _ _ x t j e = inBits V.post _ _ y t j f
    simp only [inBits, dif_pos he', dif_pos hf']
    refine hread _ _ ?_ _ _ rfl
    rw [demand_key, demand_key, hn]
  · intro e f t he hf hn
    have he' := raw_at.mpr he
    have hf' := raw_at.mpr hf
    have r := p.raw_pair hk hr he hf hn
    rw [U.read_line R fit σ v loc x j e t he', V.read_line R fit' σ z loc y j f t hf']
    refine hread _ _ ?_ _ _ rfl
    simp only [supply_key, r.loop p (by omega), r.key]

include p hk hr hread in
theorem Region.created : created U.post _ _ x = created V.post _ _ y := by
  apply Finset.prod_congr rfl
  intro j _
  exact (p.alignment hk hr hread j).value p hk hr

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Recovering old argument names from a posted local table -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

def oldKey (S : Scheme F) (b : Cell h) (k : B S.ℓ × B S.k) (j : B S.e) : PortId R h :=
  let pat := S.decode k.1
  if pat.peer k.2 j = none then .border b j.val
  else .demand (pat.direction k.2 j) (Encodable.encode (cellIndex h b, j, pat.direction k.2 j))

theorem origin_key (x : U.Actors R fit σ v loc) (j : B S.e)
    {p : Port U.post (U.result R fit) (U.station R fit σ v loc)}
    (hp : Origin U.post (U.result R fit) (U.station R fit σ v loc) x.val j p) :
    U.portKey R fit _ p = oldKey R S (blockOf x) (oldLabel U.post x.val) j := by
  unfold oldKey
  dsimp only
  let t := U.post.vertex x.val
  change _ = if (S.pattern U.r t).peer t.2.2 j = none then PortId.border _ _ else _
  cases hp with
  | outside q hq he =>
    have h : (S.pattern U.r t).peer t.2.2 j = none := by
      have h := q.property.2
      rw [hq] at h
      simpa [t, Scheme.peer] using h
    rw [if_pos h, exterior_key, hq]
    rfl
  | inside e b he hs =>
    have ht : (U.post.span e b).1 = t := congrArg Prod.fst he
    have hj : U.post.stub e b = j := congrArg Prod.snd he
    have hb : U.G.ix e = blockOf x := by
      unfold blockOf
      apply U.post.block.injective
      rw [U.post.vertex_eq] at he
      exact congrArg (fun p : S.Span => p.1.2.1) he
    have hi : (S.pattern U.r t).peer t.2.2 j ≠ none := by
      rw [← ht, ← hj]
      exact (U.post.link e b).trans_ne (by simp)
    rw [if_neg hi, demand_key]
    change PortId.demand b (endName U.post e b) =
      .demand (S.direction U.r (t, j)) (Encodable.encode (cellIndex h (blockOf x), j, S.direction U.r (t, j)))
    have hd : S.direction U.r (t, j) = b := (congrArg (S.direction U.r) he).symm.trans (U.post.dir e b)
    rw [hd, endName, hb, hj]

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V}

omit [Field F] in
private theorem original_congr {m n : B S.ℓ × B S.k} (h : m = n)
    (x : ∀ j : B S.e, Fin ((History.original S m).width j) → Bool)
    (y : ∀ j : B S.e, Fin ((History.original S n).width j) → Bool)
    (he : ∀ j t t', t.val = t'.val → x j t = y j t') :
    (History.original S m).weight x = (History.original S n).weight y := by
  subst n
  exact congrArg _ (funext fun j => funext fun t => he j t t rfl)

theorem Reads.previous {x : U.Readings R fit σ v loc} {y : V.Readings R fit' σ z loc}
    (r : Reads x y) (ht : U.Tags V σ v z)
    (i : U.Actors R fit σ v loc) (j : V.Actors R fit' σ z loc) (hb : blockOf i = blockOf j) :
    previous U.post _ _ x i = previous V.post _ _ y j := by
  have hl : oldLabel U.post i.val = oldLabel V.post j.val := by
    rw [actor_label, actor_label, ← hb, ht (blockOf i) (owner_here i.2.2).1]
  unfold Reset.previous
  apply original_congr hl
  intro t a b he
  apply r _ _ _ _ _ he
  have h₁ := U.origin_key R fit σ v loc i t (station_origin U.post _ _ i.val i.property.2 t a.pos)
  have h₂ := V.origin_key R fit' σ z loc j t (station_origin V.post _ _ j.val j.property.2 t b.pos)
  exact h₁.trans ((congrArg₂ (fun q l => oldKey R S q l t) hb hl).trans h₂.symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Local equality of contracted reset tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n e e' : ℕ}

local notation "d" => U.result R fit
local notation "d'" => V.result R fit'
local notation "b" => U.station R fit σ v loc
local notation "b'" => V.station R fit' σ z loc

private def renameBits (f : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc) :
    (Inner d b → Bool) ≃ (Inner d' b' → Bool) :=
  (f.prodCongr (.refl _)).arrowCongr (.refl _)

private theorem tape_eq (f : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc)
    (hf : ∀ t, V.hiddenKey R fit' σ z loc (f t) = U.hiddenKey R fit σ v loc t)
    (s : U.Seen R fit σ v loc ↪ B e) (s' : V.Seen R fit' σ z loc ↪ B e')
    (x : B e → ℕ → Bool) (y : B e' → ℕ → Bool)
    (he : ∀ i j, U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j → ∀ l, x (s i) l = y (s' j) l)
    (t : Inner d b → Bool) :
    Reads (tape U.post d b s x t) (tape V.post d' b' s' y (renameBits f t)) := by
  rintro (i|i) (j|j) h a a' ha
  · exact (he i j h a.val).trans (congrArg (y (s' j)) ha)
  · exact (distinct_keys i j h).elim
  · exact (distinct_keys j i h.symm).elim
  · have hj := V.hidden_inj R fit' σ z loc ((hf i).trans h)
    change t (i, a) = t (f.symm j, a')
    rw [← hj, Equiv.symm_apply_apply, Fin.ext ha]

/-- Matched input patches yield exactly the same table for all
assignments agreeing at their named exterior ports. -/
theorem Region.eval (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
    (ht : U.Tags V σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (s : U.Seen R fit σ v loc ↪ B e) (s' : V.Seen R fit' σ z loc ↪ B e')
    (x : B e → ℕ → Bool) (y : B e' → ℕ → Bool)
    (he : ∀ i j, U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j → ∀ l, x (s i) l = y (s' j) l) :
    localEval U.post d b s x = localEval V.post d' b' s' y := by
  obtain ⟨f, hf⟩ := p.hidden (fit := fit) (fit' := fit') (loc := loc) hk hr
  obtain ⟨g, hg⟩ := (p.toSurvey.agree (by omega) hr).actors (fit := fit) (fit' := fit') (loc := loc) ht
  rw [eval_formula _ _ _ hu, eval_formula _ _ _ hv]
  apply Fintype.sum_equiv (renameBits f)
  intro t
  have H := tape_eq f hf s s' x y he t
  apply congrArg₂ (· * ·) _ (p.created hk hr H)
  exact Fintype.prod_equiv g _ _ (fun i => H.previous ht i (g i) (hg i).symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # A common numbering of all visible spans at a reset station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  (Z : Scheme F)

def visibleName (v : U.At R fit) : Visible U.post (U.result R fit) v ↪ PortId R h :=
  ⟨fun j => U.portKey R fit v (.inl j), (U.portKey_injective R fit v).comp Sum.inl_injective⟩

def Room := ∀ v, Fintype.card (Visible U.post (U.result R fit) v) ≤ 2 ^ Z.e

def allocate (host : (U.result R fit).vertex ↪ B Z.m) (block : Cell a ↪ B Z.h)
    (index : (U.result R fit).vertex → (U.result R fit).vertex → B Z.d)
    (room : U.Room R fit Z) : Allocation U.post (U.result R fit) Z where
  host := host
  block := block
  index := index
  seat v := rank (U.visibleName R fit v) (room v)

variable {U V R fit Z}

def Ranked (A : Allocation U.post (U.result R fit) Z) :=
  ∀ v, A.seat v = rank (U.visibleName R fit v) (by simpa using Fintype.card_le_of_embedding (A.seat v))

variable {fit' : V.Fits R c} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {A : Allocation U.post (U.result R fit) Z} {A' : Allocation V.post (V.result R fit') Z}
  (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  (ht : U.Tags V σ v z) (ha : Ranked A) (hb : Ranked A')

include p hk hr ht ha hb in
theorem Region.seat {i : U.Seen R fit σ v loc} {j : V.Seen R fit' σ z loc}
    (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j) :
    A.seat _ i = A'.seat _ j := by
  obtain ⟨e, he'⟩ := p.visible (fit := fit) (fit' := fit') (loc := loc) hk hr ht
  rw [ha, hb]
  apply rank_eq _ _ he
  · exact fun i => ⟨e i, (he' i).1.symm⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, (he' i).1⟩

variable {s : (U.result R fit).Survivors} {r : (V.result R fit').Survivors} {b : Bool}

theorem end_site (s : (U.result R fit).Survivors) (b : Bool) :
    (U.place R fit).symm (U.rawPlace R fit s.val b) = whereAt U.post (U.result R fit) (.inr (s, b)) :=
  (U.place R fit).symm_apply_apply _

include p hk hr ht ha hb in
theorem Region.unit_seat
    (hs : U.rawPlace R fit s.val b = (σ, v, loc)) (hr' : V.rawPlace R fit' r.val b = (σ, z, loc))
    (he : U.rawKey R s.val b = V.rawKey R r.val b) : A.unitSeat s b = A'.unitSeat r b := by
  let i : U.Seen R fit σ v loc := ⟨.inr (s, b), raw_at.mpr hs⟩
  let j : V.Seen R fit' σ z loc := ⟨.inr (r, b), raw_at.mpr hr'⟩
  have eq : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j :=
    congrArg (PortId.line true b) he
  exact (A.slot_eq _ i).trans ((p.seat hk hr ht ha hb eq).trans (A'.slot_eq _ j).symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The peer address of a surviving span after a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S Z : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} (A : Allocation U.post (U.result R fit) Z)
  (A' : Allocation V.post (V.result R fit') Z)
  (Q : Relation U V) (σ : Cell a) (v : U.G.V) (z : V.G.V)

def IndexAgrees : Prop :=
  ∀ v' z', Q 1 v' z' → ∀ loc loc',
    A.index (U.station R fit σ v loc).2 (U.station R fit σ v' loc').2 =
    A'.index (V.station R fit' σ z loc).2 (V.station R fit' σ z' loc').2

variable {A A' Q σ v z} {loc : Coord R h a Δ} {n : ℕ}
  (p : Region U V σ Q n) (hk : (h - a) + 4 ≤ n) (hr : Q 0 v z)
  (ht : ∀ i j, Q 1 i j → U.Tags V σ i j) (ha : Ranked A) (hb : Ranked A')
  (hi : IndexAgrees A A' Q σ v z)
  {s : (U.result R fit).Survivors} {r : (V.result R fit').Survivors} {b : Bool}

theorem station_end (hs : U.rawPlace R fit s.val b = (σ, v, loc)) :
    (U.station R fit σ v loc).2 = Allocation.endHost (q := U.result R fit) s b := by
  rw [station, ← hs, end_site]
  rfl

include p hk hr ht ha hb hi in
theorem Region.link
    (hs : U.rawPlace R fit s.val b = (σ, v, loc)) (hr' : V.rawPlace R fit' r.val b = (σ, z, loc))
    (he : U.rawKey R s.val b = V.rawKey R r.val b) :
    A.unitSeat s (!b) = A'.unitSeat r (!b) ∧
    A.index (Allocation.endHost (q := U.result R fit) s b) (Allocation.endHost (q := U.result R fit) s (!b)) =
    A'.index (Allocation.endHost (q := V.result R fit') r b) (Allocation.endHost (q := V.result R fit') r (!b)) := by
  have hh := p.raw_pair (k := 0) (by omega) hr hs hr' he
  let x := U.rawPlace R fit s.val (!b)
  let y := V.rawPlace R fit' r.val (!b)
  have hx : U.rawPlace R fit s.val (!b) = (σ, x.2.1, x.2.2) := Prod.ext (hh.group _) rfl
  have hy : V.rawPlace R fit' r.val (!b) = (σ, y.2.1, x.2.2) :=
    Prod.ext (hh.group' _) (Prod.ext rfl (hh.coord _).symm)
  have heq : Q 1 x.2.1 y.2.1 := hh.host (!b)
  refine ⟨p.unit_seat (by omega) heq (ht _ _ heq) ha hb hx hy (hh.key _), ?_⟩
  rw [← station_end hs, ← station_end hx, ← station_end hr', ← station_end hy]
  exact hi _ _ heq loc x.2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Both the header and the exterior return pointer are local -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap m d : ℕ}
  {b : Book S u e cap}
  (A : Allocation U.post (U.result R fit) (b.scheme m d a))
  (A' : Allocation V.post (V.result R fit') (b.scheme m d a))
  (Q : Relation U V) (σ : Cell a) (v : U.G.V) (z : V.G.V) (n : ℕ)

structure Corresponds : Prop where
  region : Region U V σ Q n
  depth : h - a + 4 ≤ n
  root : Q 0 v z
  tags : ∀ i j, Q 1 i j → U.Tags V σ i j
  block : U.post.block = V.post.block
  left : Ranked A
  right : Ranked A'
  index : IndexAgrees A A' Q σ v z

namespace Corresponds
variable {A A' Q σ v z n} (p : Corresponds A A' Q σ v z n) {loc : Coord R h a Δ}
  {i : U.Seen R fit σ v loc} {j : V.Seen R fit' σ z loc}
include p

theorem at_root : U.Tags V σ v z := p.tags _ _ (p.region.widen (by omega) p.root)

theorem seat (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j) :
    A.seat _ i = A'.seat _ j :=
  p.region.seat (k := 0) (by have := p.depth; omega) p.root p.at_root p.left p.right he

theorem header (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j)
    (hw : visibleWidth U.post (U.result R fit) i.val = visibleWidth V.post (V.result R fit') j.val) :
    A.header (b.size U.post (U.result R fit)) i.val = A'.header (b.size V.post (V.result R fit')) j.val ∧
    facePointer U.post (U.result R fit) i.val = facePointer V.post (V.result R fit') j.val := by
  have hb := congrArg b.put hw
  change b.size _ _ i.val = b.size _ _ j.val at hb
  rcases i with ⟨s|⟨s, t⟩, hs⟩ <;> rcases j with ⟨r|⟨r, t'⟩, hr⟩
  · obtain ⟨hx, hy⟩ := PortId.border.inj he
    have hy := Fin.ext hy
    obtain ⟨hg, hv⟩ := owner_here hs
    obtain ⟨_, hz⟩ := owner_here hr
    have hdr : S.direction U.r (U.post.vertex s.val.1, s.val.2) =
        S.direction V.r (V.post.vertex r.val.1, r.val.2) := by
      rw [U.post.vertex_eq, V.post.vertex_eq]
      change (U.pat _ _).direction 0 _ = (V.pat _ _).direction 0 _
      rw [hv, hz, ← hx, hy]
      unfold pat
      rw [p.at_root _ hg]
    constructor
    · simp only [Allocation.header, hdr, hb]
    · simp only [facePointer, stub, U.post.vertex_eq, V.post.vertex_eq, p.block, hx, hy]
  · cases he
  · cases he
  · obtain ⟨_, rfl, hn⟩ := PortId.line.inj he
    obtain ⟨hseat, hindex⟩ := p.region.link p.depth p.root p.tags p.left p.right p.index
      (raw_at.mp hs) (raw_at.mp hr) hn
    exact ⟨by simp only [Allocation.header, hb, hseat, hindex], rfl⟩

end Corresponds
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Serializing matched local fields and pointers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap m d : ℕ}
  {b : Book S u e cap}
  (A : Allocation U.post (U.result R fit) (b.scheme m d a))
  (A' : Allocation V.post (V.result R fit') (b.scheme m d a))

private theorem span_at (x : U.At R fit) (j : Visible U.post (U.result R fit) x) :
    A.span j.val = (A.vertex x, A.seat x j) :=
  Prod.ext (congrArg A.vertex j.property) (A.slot_eq _ j)

private theorem unused_at (x : U.At R fit) {s : B e} (hs : s ∉ Set.range (A.seat x)) :
    (A.vertex x, s) ∉ Set.range A.span := by
  rintro ⟨j, he⟩
  have hv : whereAt U.post (U.result R fit) j = x := A.vertex.injective (Prod.mk.inj he).1
  exact hs ⟨⟨j, hv⟩, (A.slot_eq x ⟨j, hv⟩).symm.trans (Prod.mk.inj he).2⟩

variable (parent : B m → B S.m)

def localPointers (x : U.At R fit) := (A.move parent).commands (A.host x.2) (A.block x.1)

variable {A A'} {Q : Relation U V} {σ : Cell a} {v : U.G.V} {z : V.G.V} {n : ℕ}
  (p : Corresponds A A' Q σ v z n) (loc : Coord R h a Δ)
local notation "src" => U.station R fit σ v loc
local notation "dst" => V.station R fit' σ z loc

include p in
private theorem slot_value (s : B e) :
    A.fields (b.size _ _) src s = A'.fields (b.size _ _) dst s ∧
    (A.move parent).read (A.vertex src, s) = (A'.move parent).read (A'.vertex dst, s) := by
  obtain ⟨f, hf⟩ := p.region.visible (k := 0) (fit := fit) (fit' := fit') (loc := loc)
    (by have := p.depth; omega) p.root p.at_root
  have hs (i) : A.seat src i = A'.seat dst (f i) := p.seat (hf i).1.symm
  by_cases h : s ∈ Set.range (A.seat src)
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨hh, hp⟩ := p.header (hf i).1.symm (hf i).2.symm
    constructor
    · rw [Allocation.fields, Allocation.fields, (A.seat _).injective.extend_apply, hs,
        (A'.seat _).injective.extend_apply]
      exact hh
    · rw [← span_at, Allocation.read_span, hs, ← span_at, Allocation.read_span]
      exact hp
  have h' : s ∉ Set.range (A'.seat dst) := by
    rintro ⟨j, rfl⟩
    exact h ⟨f.symm j, by rw [hs, f.apply_symm_apply]⟩
  constructor
  · rw [Allocation.fields, Allocation.fields, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h']
  · rw [A.read_idle _ _ (unused_at A _ h), A'.read_idle _ _ (unused_at A' _ h')]

include p in
theorem Corresponds.pointers : localPointers A parent src = localPointers A' parent dst := by
  funext j s
  have : j = 0 := Fin.eq_zero _
  subst j
  exact congrArg (point S) (slot_value parent p loc s).2

include p in
theorem Corresponds.tag (nav nav' : B m → B d → B m)
    (payload : b.data A src = b.data A' dst) :
    (b.output A nav (A.host (src).2)).2 (A.block (src).1) =
      (b.output A' nav' (A'.host (dst).2)).2 (A'.block (dst).1) := by
  change (Post.record d e b.d (.addr cap)).serial
    (A.records _ _ (A.vertex src).1 (A.vertex src).2.1) =
    (Post.record d e b.d (.addr cap)).serial (A'.records _ _ (A'.vertex dst).1 (A'.vertex dst).2.1)
  rw [Allocation.record_at, Allocation.record_at]
  have hh := funext fun s => (slot_value (fun _ => 0) p loc s).1
  simp only [Allocation.localRecord, hh, payload]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The output template shared by all branches of a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Packing History

variable {F : Type} [Field F] [Fintype F] {Y l u e cap : ℕ}

abbrev resetTarget (T : Template F) (b : Reset.Book T.scheme u e cap) (M : Meter)
    (m d a : ℕ) : Template F where
  scheme := b.scheme m d a
  count := M.count
  load := M.load
  park := M.park
  past := M.past
  order := Post.order d e b.d cap
  full := T.full

abbrev reset (T : Template F) (P : Rotor F Y l) (Δ D a : ℕ)
    (b : Reset.Book T.scheme u e cap) (M : Meter) : Template F :=
  T.resetTarget b M (T.scheme.m + Reset.Child.extra P Δ (T.scheme.h - a))
    (Reset.Child.width D Y T.full) a

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Combining local reset histories and the common graph header -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter)

variable {mx dx : ℕ}
local notation "E" => (A.resetTarget b M mx dx a)

abbrev Layout (mx dx : ℕ) := Allocation U.post (U.result R fit) (b.scheme mx dx a)

variable {U R fit b} (L : U.Layout R fit b mx dx) (g : (Child.Graph mx dx).obj)

theorem hop (h : Child.Describes (m := mx) (d := dx) A.full (U.graph R fit) L.host L.index g)
    (i : (U.result R fit).Survivors) (t : Bool) :
    let src := Allocation.endHost (q := U.result R fit) i t
    let dst := Allocation.endHost (q := U.result R fit) i (!t)
    g.1 (L.host src) (L.index src dst) = L.host dst := by
  apply h.hop
  cases t
  · exact (U.graph R fit).edge i
  · exact (U.graph R fit).cs _ _ ((U.graph R fit).edge i)

def counters (i : B mx) (j : B a) : B M.count :=
  Function.extend L.host (fun v => M.read (U.graph R fit) (v, (cellIndex a).symm j)) (fun _ => 0) i

def printed : (E).format.obj :=
  (b.output (m := mx) (d := dx) (h' := a) L g.1, fun i => ((g.2 i).1, (g.2 i).2, counters M L i))

theorem printed_header : Tile.header E (printed M L g) = g := rfl

theorem counter_at (v : (U.graph R fit).V) (i : Cell a) :
    (E).counter (printed M L g) (L.host v) (cellIndex a i) = M.read (U.graph R fit) (v, i) := by
  change counters M L _ _ = _
  refine (L.host.injective.extend_apply _ _ _).trans ?_
  exact congrArg (fun j => M.read (U.graph R fit) (v, j)) ((cellIndex a).symm_apply_apply i)

def outputEncodes (H : b.Ready (m := mx) (d := dx) (h' := a) L g.1) (blk : L.block = (cellIndex a).toEmbedding)
    (head : Child.Describes (m := mx) (d := dx) A.full (U.graph R fit) L.host L.index g)
    (meter : M.Valid (U.graph R fit)) :
    (E).Encodes (printed M L g) (U.graph R fit) where
  post := H.posting
  block i := congrArg (fun f => f i) blk
  live := head.live
  frozen := head.frozen
  closed := head.closed
  reciprocal := head.reciprocal
  edge := head.edge
  core := head.core
  load v i := by
    change M.load ((E).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).1
  park v i := by
    change M.park ((E).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).2.1
  past v i := by
    change M.past ((E).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The static parent of each reset station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] (A : Template F) {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U : Setup A.scheme A.scheme.h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}
  (L : U.Layout R fit b (A.scheme.m + t) d) (locate : Coord R A.scheme.h a Δ ↪ B t)

structure Placed : Prop where
  block : L.block = (cellIndex a).toEmbedding
  host : ∀ σ v loc, L.host (U.station R fit σ v loc).2 =
    (Match.rowIndex A.scheme.m t).symm (U.post.host v, locate loc)

abbrev parent (t : ℕ) (j : B (A.scheme.m + t)) := (Match.rowIndex A.scheme.m t j).1

variable {A L locate} (p : Placed A L locate)

omit [Fintype F] in
theorem station_owner (U : Setup A.scheme A.scheme.h u a Δ D Y w B') (R : Rotor F Y w)
    (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ) :
    (U.result R fit).origin (U.station R fit σ v loc).2 = v := by
  cases loc <;> rfl

include p in
theorem Placed.parent (w : (U.result R fit).vertex) :
    parent A t (L.host w) = U.post.host ((U.result R fit).origin w) := by
  obtain ⟨⟨σ, v, loc⟩, he⟩ := (U.place R fit).symm.surjective (0, w)
  have hw : (U.station R fit σ v loc).2 = w := congrArg Prod.snd he
  rw [← hw, p.host, station_owner]
  exact congrArg Prod.fst ((Match.rowIndex _ _).apply_symm_apply _)

include p in
theorem Placed.live (v : B A.scheme.m) (s : B t) :
    (Match.rowIndex _ _).symm (v, s) ∈ Set.range L.host ↔
      v ∈ Set.range U.post.host ∧ s ∈ Set.range locate := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨σ, z, loc⟩, he⟩ := (U.place R fit).symm.surjective (0, w)
    have hz : (U.station R fit σ z loc).2 = w := congrArg Prod.snd he
    rw [← hz, p.host] at hw
    obtain ⟨hv, hs⟩ := Prod.mk.inj ((Match.rowIndex _ _).symm.injective hw)
    exact ⟨⟨z, hv⟩, ⟨loc, hs⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨(U.station R fit 0 i j).2, p.host ..⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Placing the reset hardware and successively numbering its spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : U.Fits R cost)
  {e cap d : ℕ} (b : Book A.scheme u e cap)
local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + t)
variable (index : (U.graph R fit).V → (U.graph R fit).V → B d)
    (room : U.Room R fit (b.scheme (A.scheme.m + Child.extra R Δ (A.scheme.h - a)) d a))

def arrange : U.Layout R fit b mx d :=
  U.allocate R fit (b.scheme mx d a) (U.host R fit) (cellIndex a).toEmbedding index room

omit [Fintype F] in
theorem station_parts (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ) :
    U.parts R fit (U.station R fit σ v loc).2 = (v, loc) :=
  (U.parts R fit).apply_symm_apply _

theorem arrange_placed : Placed A (U.arrange R fit b index room) (Child.code R Δ (A.scheme.h - a)) := by
  refine ⟨rfl, fun σ v loc => ?_⟩
  change U.host R fit _ = _
  exact congrArg (fun x => (Match.rowIndex _ _).symm
    (U.post.host x.1, Child.code R Δ (A.scheme.h - a) x.2)) (station_parts U R fit σ v loc)

theorem arrange_ranked : Ranked (U.arrange R fit b index room) := fun _ => rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Described -/

/-!
# Relocating frozen stations after a reset

Retain the old seat and the suffix of the mixed block. The child block
supplies the prefix, so the inverse mixer recovers the original block.
The ownership test suppresses duplicates at all other children.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {W c : ℝ}
  [NeZero Y] [NeZero w] (T : Attachment A) (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  {R : Rotor F Y w} {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}

local notation "n" => A.scheme.h - a
local notation "k" => A.scheme.h - a + T.k

def recover (i : B a) (j : B n) : Cell A.scheme.h :=
  U.Z.π.symm ((splitCell a U.groups).symm ((cellIndex a).symm i, (cellIndex _).symm j))

omit [Fintype F] [NeZero Y] [NeZero w] in
theorem recover_eq (i : B a) (j : B n) (s : Cell A.scheme.h) :
    U.recover i j = s ↔ i = cellIndex a (U.Z.group s) ∧
      j = cellIndex _ (suffix a (U.Z.π s)) := by
  unfold recover
  rw [LinearEquiv.symm_apply_eq, Equiv.symm_apply_eq]
  change (_, _) = (U.Z.group s, suffix a (U.Z.π s)) ↔ _
  rw [Prod.mk.injEq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

def resetSlot (slot : U.T → B T.k) (i : U.T) : B k :=
  (Match.rowIndex n T.k).symm (cellIndex _ (suffix a (U.Z.π (U.G.park i).2)), slot i)

omit [Fintype F] [NeZero Y] [NeZero w] in
theorem resetSlot_pos (slot : U.T → B T.k) (hs : ∀ i, slot i ≠ 0) (i : U.T) :
    resetSlot T U slot i ≠ 0 := by
  intro h
  have hz : (Match.rowIndex n T.k 0).2 = 0 := by apply Fin.ext; simp [Match.rowIndex]
  have h' := congrArg (fun z => (Match.rowIndex n T.k z).2) h
  rw [resetSlot, Equiv.apply_symm_apply, hz] at h'
  exact hs i h'

variable {U} (M : Template.Meter) (L : U.Layout R fit b (A.scheme.m + t) d)
local notation "Out" => A.resetTarget b M (A.scheme.m + t) d a
local notation "P" => U.result R fit

def hosts (j : B (A.scheme.m + t)) (s : Cell A.scheme.h) :=
  ∃ v, L.host ((P).owner (v, s)).2 = j

def relocation : T.Relocation Out k where
  parent := Setup.parent A t
  prev v i j :=
    let y := Match.rowIndex n T.k j
    let s := U.recover i y.1
    if hosts L v s then some (cellIndex _ s, y.2) else none

variable {L} {locate : Coord R A.scheme.h a Δ ↪ B t} (pl : Placed A L locate)

include pl in
theorem Placed.owner_parent (v : U.G.V) (j : Cell A.scheme.h) :
    Setup.parent A t (L.host ((P).owner (v, j)).2) = U.post.host v := by
  rw [pl.parent, (P).origin_owner]

include pl in
theorem Placed.back (slot : U.T → B T.k) (i : U.T) (v : B (A.scheme.m + t)) (j : B a) (s : B k) :
    (relocation T M L).back (v, j, s) =
      some (U.post.host (U.G.park i).1, cellIndex _ (U.G.park i).2, slot i) ↔
    (v, j, s) = (L.host ((U.graph R fit).park i).1, cellIndex a ((U.graph R fit).park i).2,
      resetSlot T U slot i) := by
  let p := U.G.park i
  let q := Match.rowIndex n T.k
  let block := U.recover j (q s).1
  let grp := cellIndex a (U.Z.group p.2)
  let suffixIdx := cellIndex _ (suffix a (U.Z.π p.2))
  let dest := L.host ((P).owner p).2
  change Option.map (Prod.mk (Setup.parent A t v))
    (if hosts L v block then some (cellIndex _ block, (q s).2) else none) =
    some (U.post.host p.1, cellIndex _ p.2, slot i) ↔ (v, j, s) = (dest, grp, q.symm (suffixIdx, slot i))
  constructor
  · intro he
    split at he <;> try contradiction
    rename_i h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, (cellIndex _).injective.eq_iff] at he
    obtain ⟨hv, hb, hs⟩ := he
    obtain ⟨hj, hq⟩ := (U.recover_eq ..).mp hb
    obtain ⟨u, hu⟩ := h
    have hu' : u = p.1 := U.post.host.injective ((pl.owner_parent u block).symm.trans (hu ▸ hv))
    rw [hu', hb] at hu
    exact Prod.ext hu.symm (Prod.ext hj (q.eq_symm_apply.mpr (Prod.ext hq hs)))
  · intro he
    obtain ⟨hv, hj, hs⟩ := (by simpa only [Prod.mk.injEq] using he)
    have eqn := q.eq_symm_apply.mp hs
    have hb : block = p.2 := (U.recover_eq ..).mpr ⟨hj, congrArg Prod.fst eqn⟩
    have ok : hosts L v block := ⟨p.1, by rw [hb]; exact hv.symm⟩
    rw [if_pos ok, Option.map_some, hb, eqn, hv, show Setup.parent A t dest = U.post.host p.1 from pl.owner_parent ..]

include pl in
theorem Placed.moves {x y : Wire} {Z : Border F U.T x y U.x U.y} {s : (Out).format.obj}
    {r : T.format.obj} (q : T.Encloses r U.G Z) (p : (Out).Encodes s (U.graph R fit))
    (h : q.core.post.host = U.post.host) (h' : p.post.host = L.host) :
    (relocation T M L).Moves q p (resetSlot T U q.slot) where
  positive := resetSlot_pos T U q.slot q.positive
  iff := by
    rintro ⟨v, j, s⟩ i
    rw [q.frozen, q.core.block, p.block, h, h']
    exact pl.back T M q.slot i v j s

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Active and vacant output records of a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap mx dx : ℕ} {b : Book A.scheme u e cap}
  (M : Template.Meter) (L : U.Layout R fit b mx dx) (g : (Child.Graph mx dx).obj)
  (parent : B mx → B A.scheme.m)
local notation "E" => (A.resetTarget b M mx dx a)

def emitted : (Tile.whole A E).obj := (printed M L g, (L.move parent).commands)

def vacant : (Tile.output A E).obj :=
  (((Post.record dx e b.d (.addr cap)).serial Post.vacant, 0), fun _ _ => point A.scheme none)

theorem emitted_vacant {v : B mx} (hv : v ∉ Set.range L.host) (i : B a) :
    Tile.part A E (emitted M L g parent) v i = vacant M := by
  have he : (v, i, 0) ∉ Set.range L.vertex := by
    rintro ⟨t, ht⟩
    exact hv ⟨t.2, congrArg Prod.fst ht⟩
  have hp (j : B 0) (t : B e) : ((v, i, j), t) ∉ Set.range L.span := by
    rintro ⟨x, hx⟩
    exact hv ⟨(whereAt _ _ x).2, congrArg (fun p => p.1.1) hx⟩
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (Post.record dx e b.d (.addr cap)).serial
        (L.record_vacant (b.size _ _) (b.data L) _ he)
    · change counters M L v i = 0
      unfold counters
      exact Function.extend_apply' _ _ _ hv
  · funext j t
    exact congrArg (point A.scheme) (L.read_idle parent _ (hp j t))

theorem emitted_at (blk : L.block = (cellIndex a).toEmbedding) (v : U.At R fit) :
    Tile.part A E (emitted M L g parent) (L.host v.2) (L.block v.1) =
      (((b.output L g.1 (L.host v.2)).2 (L.block v.1), M.read (U.graph R fit) v.swap),
        localPointers L parent v) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (E).counter (printed M L g) (L.host v.2) (L.block v.1) = _
  rw [blk]
  exact counter_at M L g v.2 v.1

variable (L' : V.Layout R fit' b mx dx) (g' : (Child.Graph mx dx).obj)

theorem volume_eq (H : b.Ready L g.1) (H' : b.Ready L' g'.1)
    (v : U.At R fit) (z : V.At R fit')
    (eq : (b.output L g.1 (L.host v.2)).2 (L.block v.1) = (b.output L' g'.1 (L'.host z.2)).2 (L'.block z.1)) :
    (U.graph R fit).tetherLoad v.swap + degree (U.graph R fit).pair v.swap * u =
      (V.graph R fit').tetherLoad z.swap + degree (V.graph R fit').pair z.swap * u := by
  have he : H.posting.atBlock v.swap = H'.posting.atBlock z.swap := congrArg (b.scheme mx dx a).decode eq
  exact congrArg₂ (·+·)
    ((H.posting.exterior_volume v.swap).symm.trans
      ((congrArg (fun r => r.volume false) he).trans (H'.posting.exterior_volume z.swap)))
    ((H.posting.internal_volume v.swap).symm.trans
      ((congrArg (fun r => r.volume true) he).trans (H'.posting.internal_volume z.swap)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The attachment query issued by a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {W c : ℝ}
  [NeZero Y] [NeZero w] (T : Attachment A) {U : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {R : Rotor F Y w} {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}
  (M : Template.Meter) (L : U.Layout R fit b (A.scheme.m + t) d)
  (g : (Child.Graph (A.scheme.m + t) d).obj) (old : T.format.obj)

local notation "Out" => A.resetTarget b M (A.scheme.m + t) d a

def query : Attachment.Query T Out (A.scheme.h - a + T.k) 0 where
  R := relocation T M L
  M := L.move (parent A t)
  old := old
  fresh := printed M L g
  active j _ := decide (j ∈ Set.range L.host)

theorem query_active (p : (Out).Encodes (printed M L g) (U.graph R fit))
    (hp : p.post.host = L.host) : Attachment.Relocation.WriteActive p (query T M L g old).active := by
  intro i j
  change decide (i ∈ Set.range L.host) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v, rfl⟩
    let q : (U.graph R fit).diagram.V := ((cellIndex a).symm j, v)
    refine ⟨q, ?_⟩
    rw [p.post.vertex_eq, hp, p.block]
    change (L.host v, cellIndex a ((cellIndex a).symm j), _) = _
    rw [Equiv.apply_symm_apply]
  · rintro ⟨q, hq⟩
    rw [p.post.vertex_eq, hp] at hq
    exact ⟨_, congrArg Prod.fst hq⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-!
# Relative neighbor addresses of a reset host

Each occupied column names the adjacent host by a parent hop and
a hardware suffix. Unused columns return to the current host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {u h a Δ D Y w : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w W) (R : Rotor F Y w)
  (fit : U.Fits R cost) (full : Bool)
local notation "t" => (Child.extra R Δ (h - a))
local notation "d" => (Child.width D Y full)
local notation "V" => HostNet.V (U.graph R fit)
local notation "col" => (Child.Suffix S.d t d)
local notation "adj" => (U.neighbors R fit full)
local notation "code" => (Child.code R Δ (h - a))
local notation "split" => (U.parts R fit)
local notation "hop" => (BatchDescent.Trail.hop S.d)
local notation "idx" => (U.index R fit full)

def vacantSuffix (z : B t) : (col).obj := ((false, false), fun _ => ((false, false), hop none, z))

def liveSuffix (v : V) : (col).obj :=
  ((true, decide ((U.graph R fit).frozen v)), fun j =>
    if hj : ∃ x ∈ adj v, idx v x = j then
      let x := hj.choose
      ((true, decide (x ∈ (U.graph R fit).C v)), hop (U.chart.label (split v).1 (split x).1), code (split x).2)
    else ((false, false), hop none, code (split v).2))

def desc : B (S.m + t) → (col).obj :=
  Function.extend (U.host R fit) (U.liveSuffix R fit full)
    (fun i => vacantSuffix (S := S) (D := D) R full (Match.rowIndex _ _ i).2)

theorem desc_live (v : V) : U.desc R fit full (U.host R fit v) = U.liveSuffix R fit full v :=
  (U.host R fit).injective.extend_apply _ _ v

theorem desc_vacant (i : B (S.m + t)) (hi : i ∉ Set.range (U.host R fit)) :
    U.desc R fit full i = vacantSuffix (S := S) (D := D) R full (Match.rowIndex _ _ i).2 :=
  Function.extend_apply' _ _ _ hi

theorem suffix_used (P : U.Reading full) (v z : V) (he : z ∈ adj v) :
    (U.liveSuffix R fit full v).2 (idx v z) =
      ((true, decide (z ∈ (U.graph R fit).C v)), hop (U.chart.label (split v).1 (split z).1), code (split z).2) := by
  have h : ∃ x ∈ adj v, idx v x = idx v z := ⟨z, he, rfl⟩
  have eq : h.choose = z := U.index_inj R fit full P v
    (mem_insert_of_mem h.choose_spec.1) (mem_insert_of_mem he) h.choose_spec.2
  simp only [liveSuffix, dif_pos h, eq]

theorem suffix_spare (v : V) (j : B d) (he : ∀ z ∈ adj v, idx v z ≠ j) :
    (U.liveSuffix R fit full v).2 j = ((false, false), hop none, code (split v).2) := by
  have hn : ¬∃ x ∈ adj v, idx v x = j := by rintro ⟨x, hx, hh⟩; exact he x hx hh
  simp only [liveSuffix, dif_neg hn]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The emitted child header describes the reset graph exactly -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : U.Fits R cost) (b : Board A U k)

local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "d" => (Child.width D Y A.full)
local notation "host" => (U.host R fit)
local notation "parts" => (U.parts R fit)

local notation "idx" => (U.index R fit A.full)
local notation "profile" => (U.desc R fit A.full)

theorem describes : Child.Describes A.full (U.graph R fit) host idx
      (Child.build _ _ _ _ (A.nav b.tape.1, profile)) := by
  let src : (Child.Input A.scheme.m A.scheme.d t d).obj := (A.nav b.tape.1, profile)
  apply Child.describes_of_columns
  · intro i
    change (profile i).1.1 = true ↔ _
    by_cases hi : i ∈ Set.range host
    · obtain ⟨j, rfl⟩ := hi
      rw [desc_live]
      exact ⟨fun _ => ⟨j, rfl⟩, fun _ => rfl⟩
    · rw [desc_vacant _ _ _ _ _ hi]
      exact ⟨fun e => Bool.noConfusion e, fun he => (hi he).elim⟩
  · intro i
    change (profile (host i)).1.2 = true ↔ _
    rw [desc_live]
    exact decide_eq_true_iff
  · intro i hi j
    apply Child.build_stay src i j
    change ((profile i).2 j).2 = _
    rw [desc_vacant _ _ _ _ _ hi]
    rfl
  · intro i j he
    have hd := U.suffix_used R fit A.full b.read i j he
    rw [← desc_live] at hd
    refine ⟨?_, congrArg Prod.fst hd⟩
    have hx := Child.build_hop src (host i) (idx i j) _ _ (congrArg Prod.snd hd)
    rw [host_parts] at hx
    have hn := b.parent_hop _ _ (U.parent_mem R fit A.full he)
    refine hx.trans ?_
    change (Match.rowIndex _ t).symm ((U.chart.label (parts i).1 (parts j).1).elim _ (A.nav b.tape.1 _), _) = _
    rw [hn]
    rfl
  · intro i j he
    have hd := U.suffix_spare R fit A.full i j he
    rw [← desc_live] at hd
    refine ⟨Child.build_stay src (host i) j ?_, congrArg Prod.fst hd⟩
    rw [host_parts]
    exact congrArg Prod.snd hd

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # Matching the relative addresses in two reset headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Preview
open Coloring Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {u h a Δ D Y w : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w W} {full : Bool} {n k : ℕ}
  {P : U.Reading full} {Q : V.Reading full} {T : Relation U V}
  (p : Preview P Q T n) (R : Rotor F Y w) (fu : U.Fits R cost) (fv : V.Fits R cost)
  {x x' : (U.graph R fu).V} {y y' : (V.graph R fv).V} (hk : k + 4 ≤ n)
  (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
  (he : (U.parts R fu x).2 = (V.parts R fv y).2)

include p hk hr he
private theorem used_eq (i : B (Child.width D Y full))
    (hx : ∃ v ∈ U.neighbors R fu full x, U.index R fu full x v = i) :
    (U.liveSuffix R fu full x).2 i = (V.liveSuffix R fv full y).2 i := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨z, hz, ht, hv'⟩ := p.adjacent R fu fv full id hk hr he hv
  have hw := p.widen (by omega : k + 1 ≤ n) ht
  have hi := p.idx_match R fu fv hk hr he hw hv'
  have hc : v ∈ (U.graph R fu).C x ↔ z ∈ (V.graph R fv).C y :=
    p.neighbors_iff R fu fv hk hr he hw hv' false (by simp)
  rw [U.suffix_used R fu full P x v hv, hi, V.suffix_used R fv full Q y z hz]
  simp only [hc, p.labels (by omega : k < n) hr hw, hv']

theorem suffix_eq (hf : (U.graph R fu).frozen x ↔ (V.graph R fv).frozen y) :
    U.liveSuffix R fu full x = V.liveSuffix R fv full y := by
  apply Prod.ext
  · simp only [liveSuffix, hf]
  funext i
  by_cases hx : ∃ v ∈ U.neighbors R fu full x, U.index R fu full x v = i
  · exact p.used_eq R fu fv hk hr he i hx
  by_cases hy : ∃ v ∈ V.neighbors R fv full y, V.index R fv full y v = i
  · exact (p.symm.used_eq R fv fu hk hr he.symm i hy).symm
  push Not at hx hy
  rw [U.suffix_spare R fu full x i hx, V.suffix_spare R fv full y i hy, he]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Preview
end

/-! # Equal samples determine the same local reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k n : ℕ} {W : ℝ}
  {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  (b : Board A U k) (c : Board A V k) (v : U.G.V) (z : V.G.V) (σ : Cell a)

def path : U.Relation V := fun n i j =>
  ∃ p : List (B A.scheme.d), p.length ≤ n ∧ node v p = i ∧ node z p = j

theorem start : path v z 0 v z := ⟨[], le_rfl, rfl, rfl⟩

structure Sample (n : ℕ) : Prop where
  mixer : b.tape.2.1 = c.tape.2.1
  mask : Tile.mask A n b.tape.1 (U.post.host v) = Tile.mask A n c.tape.1 (V.post.host z)
  rows : (Window.reads n (Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ) =
    (Window.reads n (Tile.packet A a k V.groups c.tape) (V.post.host z)).2 (cellIndex a σ)

variable {b c v z σ}

theorem sample {t : ℕ} (i j : B t)
    (he : Tile.look A a k U.groups n t b.tape ((Match.rowIndex _ t).symm (U.post.host v, i)) (cellIndex a σ) =
      Tile.look A a k V.groups n t c.tape ((Match.rowIndex _ t).symm (V.post.host z, j)) (cellIndex a σ)) :
    Sample b c v z σ n := by
  simp only [Tile.look, Equiv.apply_symm_apply, Prod.mk.injEq] at he
  exact ⟨he.2.1.1, he.2.2.1, he.2.2.2⟩

namespace Sample
variable (e : Sample b c v z σ n) {i i' : U.G.V} {j j' : V.G.V}
include e

theorem mix : U.Z.π = V.Z.π := by rw [b.mix, c.mix, e.mixer]

theorem same (h : path v z n i j) (h' : path v z n i' j') : i = i' ↔ j = j' := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨q, hq, rfl, rfl⟩ := h'
  obtain ⟨r, hr⟩ := Assembly.Child.visit_slot p hp
  obtain ⟨s, hs⟩ := Assembly.Child.visit_slot q hq
  have eq := congrFun (congrFun e.mask r) s
  simp only [Tile.mask, hr, hs, ← b.at_node, ← c.at_node, U.post.host.injective.eq_iff,
    V.post.host.injective.eq_iff, decide_eq_decide] at eq
  exact eq

theorem row (h : path v z n i j) : b.localRow i σ = c.localRow j σ := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨r, hr⟩ := Assembly.Child.visit_slot p hp
  have eq := congrFun e.rows r
  change ((Tile.packet A a k U.groups b.tape) (Neighborhood.walks n (A.nav b.tape.1) _ r)).2 _ =
    ((Tile.packet A a k V.groups c.tape) (Neighborhood.walks n (A.nav c.tape.1) _ r)).2 _ at eq
  rw [hr, hr, ← b.at_node, ← c.at_node] at eq
  exact eq

theorem record (h : path v z n i j) (x : Cell A.scheme.h) (hx : U.Z.group x = σ) :
    U.tag i x = V.tag j x ∧ A.counter b.tape.1 (U.post.host i) (cellIndex _ x) =
      A.counter c.tape.1 (V.post.host j) (cellIndex _ x) := by
  let r := cellIndex _ (splitCell a U.groups (U.Z.π x)).2
  have hp : Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex a σ) r = x :=
    hx ▸ b.original x
  have hq : Mixing.original A.scheme.h a V.groups c.tape.2.1 (cellIndex a σ) r = x := by
    rw [← e.mixer]; exact hp
  have he := congrFun (congrArg (fun w => w.2.2) (e.row h)) r
  simp only [localRow, Tile.packet, hp, hq, Prod.mk.injEq] at he
  rw [b.tag, c.tag]
  exact he

theorem look : Setup.Look b.read c.read σ (path v z) n := by
  refine ⟨?_, e.same, ?_, b.margin.trans c.margin.symm, e.mix, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l m i j hm ⟨p, hp, rfl, rfl⟩
    exact ⟨p, hp.trans hm, rfl, rfl⟩
  · rintro l i j ⟨p, hp, rfl, rfl⟩ q
    exact ⟨q::p, Nat.succ_le_succ hp, rfl, rfl⟩
  · intro i j h
    rw [b.flags, c.flags]
    exact congrArg (fun w => w.2.1) (e.row h)
  · intro i j h; funext s
    rw [b.counts, c.counts]
    exact congrArg (fun w => (w.1.2 s).val) (e.row h)
  · intro i j h
    rw [b.depth, c.depth]
    exact congrArg (fun w => w.1.1.val) (e.row h)
  · exact fun h x hx => (e.record h x hx).1
  · intro i j h x hx
    rw [b.load, c.load, (e.record h x hx).2]

end Sample
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

/-! # Deciding occupancy and the relative address of a child -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}

theorem matched (hL : Placed A L locate) (hL' : Placed A L' locate)
    {v z : B (A.scheme.m + t)} {i j : B a}
    (he : Tile.look A a k U.groups n t b.tape v i = Tile.look A a k V.groups n t c.tape z j) :
    (v ∉ Set.range L.host ∧ z ∉ Set.range L'.host) ∨
    ∃ σ s q loc, i = cellIndex _ σ ∧ j = cellIndex _ σ ∧
      v = L.host (U.station R fit σ s loc).2 ∧ z = L'.host (V.station R fit' σ q loc).2 ∧
      Sample b c s q σ n := by
  obtain ⟨⟨v, r⟩, rfl⟩ := (Match.rowIndex A.scheme.m t).symm.surjective v
  obtain ⟨⟨z, r'⟩, rfl⟩ := (Match.rowIndex A.scheme.m t).symm.surjective z
  have h := he
  simp only [Tile.look, Equiv.apply_symm_apply, Prod.mk.injEq] at h
  obtain ⟨⟨live, rfl⟩, ⟨_, rfl⟩, _⟩ := h
  have eqv : v ∈ Set.range U.post.host ↔ z ∈ Set.range V.post.host := by rw [← b.live, ← c.live, live]
  by_cases hv : v ∈ Set.range U.post.host ∧ r ∈ Set.range locate
  · obtain ⟨q, rfl⟩ := eqv.mp hv.1
    obtain ⟨⟨s, rfl⟩, ⟨loc, rfl⟩⟩ := hv
    obtain ⟨σ, rfl⟩ := (cellIndex a).surjective i
    exact .inr ⟨σ, s, q, loc, rfl, rfl, (hL.host ..).symm, (hL'.host ..).symm, sample _ _ he⟩
  · left
    rw [hL.live, hL'.live, ← eqv]
    exact ⟨hv, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

/-! # The frozen-seat pointers depend only on the local sample -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Setup Coloring Packing
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}

private theorem hosts_at (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ)
    (x : Cell A.scheme.h) (hx : U.Z.group x = σ) :
    hosts L (L.host (U.station R fit σ v loc).2) x ↔
      (U.result R fit).owner (v, x) = U.station R fit σ v loc := by
  constructor
  · rintro ⟨w, hw⟩
    have he := L.host.injective hw
    have hv := congrArg (U.result R fit).origin he
    rw [(U.result R fit).origin_owner, station_owner] at hv
    change w = v at hv
    subst w
    exact Prod.ext hx he
  · exact fun h => ⟨v, congrArg (fun p => L.host p.2) h⟩

private theorem no_host {v : B (A.scheme.m + t)} (hv : v ∉ Set.range L.host) (x : Cell A.scheme.h) :
    ¬ hosts L v x := fun ⟨_, h⟩ => hv ⟨_, h⟩

variable (T : Attachment A) (M : Template.Meter) (hL : Placed A L locate) (hL' : Placed A L' locate)
  (hn : A.scheme.h - a + 2 < n) (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
  {v z : B (A.scheme.m + t)} {i j : B a}
  (he : Tile.look A a k U.groups n t b.tape v i = Tile.look A a k V.groups n t c.tape z j)

include hL hL' hn hD delayed he in
theorem Board.relocate_eq :
    (relocation T M L).prev v i = (relocation T M L').prev z j := by
  rcases Board.matched hL hL' he with ⟨hv, hz⟩ | ⟨σ, s, q, loc, rfl, rfl, rfl, rfl, e⟩
  · funext k
    simp only [relocation, no_host hv, no_host hz, ite_false]
  · have ha := (e.look.region hn hD delayed).toSurvey.agree (k := 0) (by omega) (Board.start s q)
    have hx (y : B (A.scheme.h - a)) : U.recover (cellIndex a σ) y = V.recover (cellIndex a σ) y := by
      unfold recover
      rw [e.mix]
    funext k
    let y := (Match.rowIndex (A.scheme.h - a) T.k k).1
    let x := U.recover (cellIndex a σ) y
    have hu : U.Z.group x = σ :=
      (cellIndex a).injective ((U.recover_eq (cellIndex a σ) y x).mp rfl).1.symm
    have hv : V.Z.group x = σ := (ha.group x).symm.trans hu
    have eqn : hosts L (L.host (U.station R fit σ s loc).2) x ↔
        hosts L' (L'.host (V.station R fit' σ q loc).2) x := by
      rw [hosts_at _ _ _ _ hu, hosts_at _ _ _ _ hv]
      exact ⟨fun h => ha.owner_here h, fun h => ha.symm.owner_here h⟩
    simp only [relocation, ← hx]
    exact if_congr eqn rfl rfl

include hL hL' hn hD delayed he in
theorem Board.query_eq {g g' : (Child.Graph (A.scheme.m + t) d).obj} (old old' : T.format.obj)
    (hm : Tile.part A (A.resetTarget B' M _ d a) (emitted M L g (parent A t)) v i =
      Tile.part A (A.resetTarget B' M _ d a) (emitted M L' g' (parent A t)) z j) :
    ((query T M L g old).ticketAt v i).2 = ((query T M L' g' old').ticketAt z j).2 := by
  have hl : v ∈ Set.range L.host ↔ z ∈ Set.range L'.host := by
    rcases Board.matched hL hL' he with ⟨hv, hz⟩ | ⟨σ, s, q, loc, _, _, rfl, rfl, _⟩
    · exact iff_of_false hv hz
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  have hprev := Board.relocate_eq T M hL hL' hn hD delayed he
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact decide_eq_decide.mpr hl
  · exact congrFun (congrArg Prod.snd hm) 0
  · exact funext fun k => congrArg T.tag (congrFun hprev k)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Local determination of the charge and history carried through a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing
open scoped Classical

variable {F : Type} [Field F] {u a Δ D Y w : ℕ} {W cost : ℝ} [NeZero Y] [NeZero w]

namespace Setup

variable {S : Scheme F} {h : ℕ} {U V : Setup S h u a Δ D Y w W} {R : Rotor F Y w}
  {fit : U.Fits R cost} {fit' : V.Fits R cost} {v : U.G.V} {z : V.G.V}
  {σ : Cell a} {loc : Coord R h a Δ}

private theorem local_sum (x : U.G.V × Cell h → ℝ) :
    push (Prod.swap ∘ (U.result R fit).owner) x (U.station R fit σ v loc).swap =
      ∑ j, if (U.result R fit).owner (v, j) = U.station R fit σ v loc then x (v, j) else 0 := by
  unfold push
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single v]
  · simp
  · intro t ht
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    intro he
    exact ht (owner_here (Prod.swap_injective he)).2

private theorem Agree.push_eq (g : Agree U V σ v z) (x : U.G.V × Cell h → ℝ)
    (y : V.G.V × Cell h → ℝ) (eq : ∀ j, U.Z.group j = σ → x (v, j) = y (z, j)) :
    push (Prod.swap ∘ (U.result R fit).owner) x (U.station R fit σ v loc).swap =
      push (Prod.swap ∘ (V.result R fit').owner) y (V.station R fit' σ z loc).swap := by
  rw [local_sum, local_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (U.result R fit).owner (v, j) = U.station R fit σ v loc
  · rw [if_pos hj, if_pos (g.owner_here hj)]
    exact eq j (Setup.owner_here hj).1
  · exact (if_neg hj).trans (if_neg (fun h => hj (g.symm.owner_here h))).symm

private theorem after_past :
    ((U.graph R fit).past (U.station R fit σ v loc).swap : ℝ) =
      push (Prod.swap ∘ (U.result R fit).owner)
        (fun x => (U.G.past x + degree U.G.pair x * u : ℕ)) (U.station R fit σ v loc).swap := by
  change (U.G.carried _ _ : ℝ) = _
  simp only [HostNet.carried, push, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

private theorem after_park :
    push (U.graph R fit).park U.L.charge (U.station R fit σ v loc).swap =
      push (Prod.swap ∘ (U.result R fit).owner) (push U.G.park U.L.charge) (U.station R fit σ v loc).swap :=
  (push_comp U.G.park (Prod.swap ∘ (U.result R fit).owner) U.L.charge _).symm

end Setup

namespace Board

variable {A : Template F} {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {k n : ℕ} {b : Board A U k} {c : Board A V k} {v : U.G.V} {z : V.G.V} {σ : Cell a}

/-- Equal records give the same past, parked charge and internal volume.
Once the new arities match, all three arguments of the meter agree. -/
theorem Sample.meter (e : Sample b c v z σ n) (hn : A.scheme.h - a + 8 ≤ n)
    (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (M : Template.Meter) (R : Rotor F Y w) (fit : U.Fits R cost) (fit' : V.Fits R cost)
    (loc : Setup.Coord R A.scheme.h a Δ)
    (har : let p := (U.station R fit σ v loc).swap
           let q := (V.station R fit' σ z loc).swap
           (U.graph R fit).tetherLoad p + degree (U.graph R fit).pair p * u =
             (V.graph R fit').tetherLoad q + degree (V.graph R fit').pair q * u) :
    M.read (U.graph R fit) (U.station R fit σ v loc).swap =
      M.read (V.graph R fit') (V.station R fit' σ z loc).swap := by
  have region := e.look.region (show A.scheme.h - a + 2 < n by omega) hD delayed
  have g := region.toSurvey.agree (by omega) (start v z)
  have records := e.record (e.look.widen (Nat.zero_le n) (start v z))
  unfold Template.Meter.read
  dsimp only at har
  rw [har]
  refine congrArg₂ (M.encode _) ?_ ?_
  · rw [Setup.after_park, Setup.after_park]
    apply g.push_eq
    intro j hj
    rw [b.park, c.park, (records j hj).2]
  · apply Nat.cast_injective (R := ℝ)
    rw [Setup.after_past, Setup.after_past]
    apply g.push_eq
    intro j hj
    have hc := records j hj
    have htag : U.post.atBlock (v, j) = V.post.atBlock (z, j) := congrArg A.scheme.decode hc.1
    simp only [← U.post.internal_volume, ← V.post.internal_volume, htag, b.past, c.past, hc.2]

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # The full record at an occupied child is locally determined -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k} {v : U.G.V} {z : V.G.V} {σ : Cell a}
  (p : Sample b c v z σ n) (hn : A.scheme.h - a + 8 ≤ n)
  (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap m d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' m d} {L' : V.Layout R fit' B' m d}
  (ha : Ranked L) (hb : Ranked L') (hi : IndexAgrees L L' (path v z) σ v z)
include p hn hD delayed ha hb hi

theorem Sample.corresponds : Corresponds L L' (path v z) σ v z (n - 1) := by
  refine ⟨p.look.region (by omega) hD delayed, by omega, start _ _, ?_, ?_, ha, hb, hi⟩
  · exact fun _ _ hr => p.look.tag (p.look.widen (by omega) hr)
  · ext x
    rw [b.block, c.block]

variable (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
  (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
  (loc : Coord R A.scheme.h a Δ)
local notation "x" => U.station R fit σ v loc
local notation "y" => V.station R fit' σ z loc
include hu hv

theorem Sample.payload : B'.data L x = B'.data L' y := by
  have h := p.corresponds hn hD delayed ha hb hi
  apply congrArg (canonical B'.ord u cap)
  funext w
  exact h.region.eval (k := 0) (by omega) h.root h.at_root hu hv (L.seat x) (L'.seat y) w w
    (fun i j he t => congrArg (fun s => w s t) (h.seat he))

variable (M : Template.Meter) {g g' : (Child.Graph m d).obj}
  (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
  (blk : L.block = (cellIndex a).toEmbedding) (blk' : L'.block = (cellIndex a).toEmbedding)
  (parent : B m → B A.scheme.m)
local notation "E" => A.resetTarget B' M m d a
include hs ht blk blk'

theorem Sample.cell :
    Tile.part A E (emitted M L g parent) (L.host (x).2) (cellIndex a σ) =
      Tile.part A E (emitted M L' g' parent) (L'.host (y).2) (cellIndex a σ) := by
  have h := p.corresponds hn hD delayed ha hb hi
  have payload := p.payload hn hD delayed ha hb hi hu hv loc
  have tag := h.tag loc g.1 g'.1 payload
  have arity := volume_eq L g L' g' hs ht x y tag
  have meter := p.meter hn hD delayed M R fit fit' loc arity
  have left := emitted_at M L g parent blk x
  have right := emitted_at M L' g' parent blk' y
  have he := left.trans ((Prod.ext (Prod.ext tag meter) (h.pointers parent loc)).trans right.symm)
  rw [blk, blk'] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end


