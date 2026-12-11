-- Prove2me | Definitions.hex_70.hex_81.Def_SQChunk055c2
-- name    : SQChunk055c2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:23:28.634591+00:00
-- url     : https://prove2.me/theorems/708170a1-af3f-561f-85df-97e77bac2260
-- title:
--   SQChunk055c2
-- statement:
--   SQChunk055c2 is a split continuation chunk in the square-exponent matrix development, following the published chunk 055c1. It contains the remaining units of the former chunk 055 development, narrowed to import only the published predecessor 055c1 and a single Mathlib module. This chunk continues the assembly and restoration constructions for the matrix-exponent argument.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/055c2/chunk_55c2.lean (gate run181).

import Definitions.hex_ed.hex_b7.Def_SQChunk055c1
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Mates -/

section
/-! # Local replacement of a stack of identical tables -/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack

/-- All copies of each original exterior port meet one named vertex.
There is room for one more adjacency when joining devices. -/
structure Device {F : Type} [Field F] (T : Table F) (t : ℕ) where
  diagram : Diagram F (copies T.1 (2 ^ t)) (copies T.2.1 (2 ^ t))
  eval : diagram.eval = (BatchDescent.Stack.tensor T (2 ^ t)).2.2
  name : Transcript.Ports T ↪ diagram.V
  external : ∀ p : Transcript.Ports (BatchDescent.Stack.tensor T (2 ^ t)),
    Packing.portEnd diagram p = name ((BatchDescent.Stack.pin T (2 ^ t)) p).2
  adj : diagram.V → Finset diagram.V
  sym : ∀ v w, w ∈ adj v → v ∈ adj w
  degree : ∀ v, (adj v).card ≤ 4
  linked : ∀ e, diagram.target e ∈ adj (diagram.source e)
  loopless : ∀ e, diagram.source e ≠ diagram.target e
  arity : ∀ v, diagram.arity v ≤ 4 * 2 ^ t
  size : Fintype.card diagram.V ≤ 4 * (1 + wd T.1 + wd T.2.1) * (t + 1)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

/-!
# Joining the station devices of a replicated network

The local graph contributes at most four neighbors. Distinct port
names leave at most one further neighbor on the original network.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ}
  (G : Diagram F a b) (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

abbrev built := (BatchDescent.Stack.gathered G c).plug (fun v => (f v.2).diagram)

abbrev Location := Σ v, (f v).diagram.V

namespace Device

def endpoint : G.End ↪ Location G f :=
  G.portEquiv.symm.toEmbedding.trans ((Function.Embedding.refl G.V).sigmaMap fun v => (f v).name)

theorem exact_value : (built G f c).eval = power G.eval n :=
  ((BatchDescent.Stack.gathered G c).eval_plug _ (fun v => (f v.2).eval)).trans
    ((BatchDescent.Stack.eval_gathered G c).trans (G.eval_replicate c))

def place : (built G f c).V ≃ Location G f × Cell h where
  toFun z := (⟨z.1.2, z.2⟩, z.1.1)
  invFun z := ⟨(z.2, z.1.1), z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def partner (z : Location G f) :=
  if h : ∃ e, endpoint G f e = z then endpoint G f (other G h.choose) else z

theorem partner_end (e : G.End) :
    partner G f (endpoint G f e) = endpoint G f (other G e) := by
  have he : ∃ d, endpoint G f d = endpoint G f e := ⟨e, rfl⟩
  simp only [partner, dif_pos he, (endpoint G f).injective he.choose_spec]

theorem partner_involution : Function.Involutive (partner G f) := by
  intro z
  by_cases he : ∃ e, endpoint G f e = z
  · obtain ⟨e, rfl⟩ := he
    rw [partner_end, partner_end]
    rcases e with (i|e)|(j|e) <;> rfl
  · have eq : partner G f z = z := dif_neg he
    rw [eq, eq]

def neighbors (z : Location G f) : Finset (Location G f) :=
  insert (partner G f z) (((f z.1).adj z.2).image (Sigma.mk z.1))

theorem sym_neighbors (v w : Location G f) (h : w ∈ neighbors G f v) :
    v ∈ neighbors G f w := by
  rcases mem_insert.mp h with rfl | h
  · exact mem_insert.mpr (.inl (partner_involution G f v).symm)
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image_of_mem (Sigma.mk v.1) ((f v.1).sym _ _ hx))

theorem neighbors_bound (v : Location G f) : (neighbors G f v).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ((f v.1).degree _)) 1)

theorem outer_source (i : Cell h) (j : Fin (2 ^ t)) (e : G.E) :
    place G f c ((built G f c).source (.inl ((i, j), e))) = (endpoint G f (.inl (.inr e)), i) := by
  let p := G.src.symm (.inr e)
  let k := (Diagonal.port (G.table p.1).1 (2 ^ t)).symm (j, p.2)
  change ((⟨p.1, portEnd (f p.1).diagram (.inl k)⟩ : Location G f), i) =
    (⟨p.1, (f p.1).name (.inl p.2)⟩, i)
  rw [(f p.1).external]
  simp [BatchDescent.Stack.pin, k]

theorem outer_target (i : Cell h) (j : Fin (2 ^ t)) (e : G.E) :
    place G f c ((built G f c).target (.inl ((i, j), e))) = (endpoint G f (.inr (.inr e)), i) := by
  let p := G.dst.symm (.inr e)
  let k := (Diagonal.port (G.table p.1).2.1 (2 ^ t)).symm (j, p.2)
  change ((⟨p.1, portEnd (f p.1).diagram (.inr k)⟩ : Location G f), i) =
    (⟨p.1, (f p.1).name (.inr p.2)⟩, i)
  rw [(f p.1).external]
  simp [BatchDescent.Stack.pin, k]

theorem wires (e : (built G f c).E) :
    let p := place G f c ((built G f c).source e)
    let q := place G f c ((built G f c).target e)
    q.2 = p.2 ∧ q.1 ∈ neighbors G f p.1 := by
  rcases e with ⟨⟨i, j⟩, e⟩ | ⟨⟨i, v⟩, e⟩
  · rw [outer_source, outer_target]
    exact ⟨rfl, mem_insert.mpr (.inl (partner_end G f (.inl (.inr e))).symm)⟩
  · exact ⟨rfl, mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) ((f v).linked e))⟩

theorem built_loopless (e : (built G f c).E) :
    (built G f c).source e ≠ (built G f c).target e := by
  intro he
  rcases e with ⟨⟨i, j⟩, e⟩ | ⟨⟨i, v⟩, e⟩
  · have eq := congrArg (place G f c) he
    rw [outer_source, outer_target] at eq
    cases (endpoint G f).injective (congrArg Prod.fst eq)
  · exact (f v).loopless e (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem location_bound : Fintype.card (Location G f) ≤ 4 * G.cost * (t + 1) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ v, 4 * (1 + G.arity v) * (t + 1) :=
      sum_le_sum fun v _ => by simpa [Diagram.arity, add_assoc] using (f v).size
    _ = _ := by rw [Diagram.cost, mul_sum, sum_mul]

abbrev board : Board F (copies a n) (copies b n) h where
  V := Location G f
  diagram := built G f c
  place := place G f c
  one := (place G f c).injective
  adj := neighbors G f
  sym := sym_neighbors G f
  edge := wires G f c
  charge _ := 4 * (2 : ℝ) ^ t
  cover z := by
    change ((f z.1.2).diagram.arity z.2 : ℝ) ≤ _
    exact_mod_cast (f z.1.2).arity z.2

theorem seats_bound : (board G f c).seats ≤ 4 * G.cost * (t + 1) * 2 ^ h :=
  Nat.mul_le_mul_right _ (location_bound G f)

theorem ready {D : ℕ} {θ : ℝ} (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    (board G f c).Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * (board G f c).seats) θ := by
  have size : Fintype.card (built G f c).V = (board G f c).seats := by
    rw [Fintype.card_congr (place G f c), Fintype.card_prod, card_cell]
    rfl
  refine ⟨neighbors_bound G f, ?_, ?_, ?_⟩
  · change (∑ _ : (built G f c).V, 4 * (2 : ℝ) ^ t) ≤ _
    rw [sum_const, card_univ, size, nsmul_eq_mul, mul_comm]
    gcongr; norm_num
  · change (∑ _ : (built G f c).V, (4 * (2 : ℝ) ^ t) ^ 2) ≤ _
    rw [sum_const, card_univ, size, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro v
    change 4 * (2 : ℝ) ^ t ≤ _ ∧ (_ ∨ θ * _ ≤ 4 * (2 : ℝ) ^ t)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨?_, .inr (mul_le_mul_of_nonneg_right hθ (by positivity))⟩
    have hD' : (8 : ℝ) ≤ D := by exact_mod_cast hD
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]

end Device
end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

/-!
# Transposing the copies of a single table

Store every copy at layer zero. Route its bits to the final layer,
where each port of the table has one vertex shared by all copies.
The equality constraints have one solution for every exterior input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Finset Packing Transcript BatchDescent.Stack
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ}

namespace Butterfly

private abbrev dim (T : Table F) (_ : Unit) := Nat.clog 2 (wd T.1 + wd T.2.1)
private abbrev Site (T : Table F) (t : ℕ) := Node (t := t) (dim T)
private abbrev Pin (T : Table F) (t : ℕ) := Ports (tensor T (2 ^ t))
private abbrev Link (T : Table F) (t : ℕ) := Fin t × Pin T t

private def idx (t : ℕ) : Fin (2 ^ t) ≃ Cell t := Fintype.equivOfCardEq (by simp [Cell])

private def addr (T : Table F) : Ports T ↪ Σ j, Cell (dim T j) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Ports, Fintype.card_sum, card_slots, Fintype.card_sigma, card_cell, dim, sum_const,
      card_univ, Fintype.card_unit, one_smul]
    exact Nat.le_pow_clog (by decide) _))

private def terminal (T : Table F) (t : ℕ) : Ports T ↪ Site T t :=
  ⟨fun p => (addr T p, Fin.last t), fun _ _ h => (addr T).injective (congrArg Prod.fst h)⟩

variable (hd : ∀ j, dim T j ≤ t)

private def loc (k : Fin (t + 1)) (p : Pin T t) : Site T t :=
  Node.atLayer hd k (idx t (pin T _ p).1) (addr T (pin T _ p).2)

private def base (i : Fin (2 ^ t)) : Site T t := Node.start hd () (idx t i)

private theorem first (i : Fin (2 ^ t)) (p : Ports T) :
    loc hd 0 ((pin T _).symm (i, p)) = base hd i := by
  simp only [loc, Equiv.apply_symm_apply, Node.layer_zero, base]

private theorem last (p : Pin T t) : loc hd (Fin.last t) p = terminal T t ((pin T _ p).2) := by
  rw [loc, Node.layer_last]; rfl

private def code (k : Fin (t + 1)) (p : Pin T t) : Cell t :=
  Node.residue k.val (addr T (pin T _ p).2).1 (idx t (pin T _ p).1) (addr T (pin T _ p).2).2

private theorem unique {i j : Fin (t + 1)} {p q : Pin T t}
    (hl : loc hd i p = loc hd j q) (hc : code i p = code j q) : i = j ∧ p = q := by
  obtain ⟨hk, hx, hp⟩ := Node.layer_inj hd hl hc
  exact ⟨hk, (pin T _).injective (Prod.ext ((idx t).injective hx) ((addr T).injective hp))⟩

/-- At each layer there are at most as many bits at one site as copies.
Residual addresses distinguish bits with the same layer address. -/
private theorem capacity {X : Type} [Fintype X]
    (f : X → Pin T t) (hf : Function.Injective f)
    (k : Fin t → Fin (t + 1)) (hk : Function.Injective k) (v : Site T t) :
    Fintype.card {q : X ⊕ Link T t // Sum.elim (fun x => loc hd (Fin.last t) (f x))
      (fun e => loc hd (k e.1) e.2) q = v} ≤ 2 * 2 ^ t := by
  let key : X ⊕ Link T t → Cell t ⊕ Cell t := Sum.elim
    (fun x => .inl (code (Fin.last t) (f x))) (fun e => .inr (code (k e.1) e.2))
  refine le_trans ?_ (show Fintype.card (Cell t ⊕ Cell t) ≤ 2 * 2 ^ t by simp [two_mul, Cell])
  refine Fintype.card_le_of_injective (fun q => key q.val) ?_
  rintro ⟨x | e, hx⟩ ⟨y | j, hy⟩ h
  · exact Subtype.ext (congrArg Sum.inl (hf (unique hd (hx.trans hy.symm) (Sum.inl.inj h)).2))
  · cases h
  · cases h
  · obtain ⟨ha, hp⟩ := unique hd (hx.trans hy.symm) (Sum.inr.inj h)
    exact Subtype.ext (congrArg Sum.inr (Prod.ext (hk ha) hp))

private def src : slots (copies T.1 (2 ^ t)) ⊕ Link T t → Site T t :=
  Sum.elim (fun i => loc hd (Fin.last t) (.inl i)) (fun e => loc hd e.1.castSucc e.2)

private def dst : slots (copies T.2.1 (2 ^ t)) ⊕ Link T t → Site T t :=
  Sum.elim (fun i => loc hd (Fin.last t) (.inr i)) (fun e => loc hd e.1.succ e.2)

private abbrev X (T : Table F) (t : ℕ) := slots (copies T.1 (2 ^ t)) ⊕ Link T t → Bool
private abbrev Y (T : Table F) (t : ℕ) := slots (copies T.2.1 (2 ^ t)) ⊕ Link T t → Bool

private def read (x : X T t) (y : Y T t) (k : Fin (t + 1)) (p : Pin T t) : Bool :=
  Fin.lastCases (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inl) p) (fun k => x (.inr (k, p))) k

private def weight (v : Site T t) (x : X T t) (y : Y T t) : F :=
  if ∀ e : Link T t, dst hd (.inr e) = v → y (.inr e) = read x y e.1.succ e.2 then
    ∏ i ∈ univ.filter (fun i => base hd i = v),
      sample T (fun p => read x y 0 ((pin T _).symm (i, p)))
  else 0

private theorem local_weight : Diagram.Local (src hd) (dst hd) (weight hd) := by
  intro v x y x' y' hx hy
  have hr (k : Fin (t + 1)) (p : Pin T t) (h : loc hd k p = v) :
      read x y k p = read x' y' k p := by
    induction k using Fin.lastCases with
    | last =>
      simp only [read, Fin.lastCases_last]
      cases p with
      | inl i => exact hx (.inl i) h
      | inr i => exact hy (.inl i) h
    | cast k =>
      simp only [read, Fin.lastCases_castSucc]
      exact hx (.inr (k, p)) h
  have hc : (∀ e : Link T t, dst hd (.inr e) = v → y (.inr e) = read x y e.1.succ e.2) ↔
      (∀ e : Link T t, dst hd (.inr e) = v → y' (.inr e) = read x' y' e.1.succ e.2) := by
    refine forall_congr' fun e => imp_congr_right fun he => ?_
    rw [hy _ he, hr _ _ he]
  simp only [weight, hc]
  split
  · refine prod_congr rfl fun i hi => congrArg (sample T) (funext fun p => ?_)
    exact hr _ _ ((first hd i p).trans (mem_filter.mp hi).2)
  · rfl

private abbrev network := Diagram.ofLocal (src hd) (dst hd) (weight hd)

private theorem evaluate : (network hd).eval = (tensor T (2 ^ t)).2.2 := by
  funext x y
  let f : Pin T t → Bool := Sum.elim (bits (copies T.1 (2 ^ t)) x) (bits (copies T.2.1 (2 ^ t)) y)
  let z₀ : Link T t → Bool := fun e => f e.2
  let val (z : Link T t → Bool) := read (Sum.elim (bits (copies T.1 (2 ^ t)) x) z) (Sum.elim (bits (copies T.2.1 (2 ^ t)) y) z)
  have end_val (z) (p) : val z (Fin.last t) p = f p := by
    simp only [val, read, Fin.lastCases_last]
    cases p <;> rfl
  have before (z) (i : Fin t) (p) : val z i.castSucc p = z (i, p) := by
    simp [val, read]
  have good (k : Fin (t + 1)) (p) : val z₀ k p = f p := by
    induction k using Fin.lastCases with
    | last => exact end_val _ _
    | cast k => exact before z₀ k p
  have forced (z : Link T t → Bool) (h : ∀ e, z e = val z e.1.succ e.2) : z = z₀ := by
    funext ⟨k, p⟩
    have eq (i : Fin (t + 1)) : val z i p = f p := by
      induction i using Fin.reverseInduction with
      | last => exact end_val _ _
      | cast i ih => exact (before z i p).trans ((h (i, p)).trans ih)
    exact (h (k, p)).trans (eq k.succ)
  have hw (v) (z : Link T t → Bool) : (network hd).vertex x y z v =
      if ∀ e, dst hd (.inr e) = v → z e = val z e.1.succ e.2 then
        ∏ i ∈ univ.filter (fun i => base hd i = v),
          sample T (fun p => val z 0 ((pin T _).symm (i, p))) else 0 :=
    Diagram.vertex_ofLocal _ _ _ (local_weight hd) x y z v
  unfold Diagram.eval
  rw [sum_eq_single z₀]
  · have ht (v) : (network hd).vertex x y z₀ v =
        ∏ i ∈ univ.filter (fun i => base hd i = v),
          sample T (fun p => f ((pin T _).symm (i, p))) := by
      rw [hw, if_pos (fun e _ => (good _ _).symm)]
      simp only [good]
    simp_rw [ht]
    rw [prod_fiberwise, ←sample_tensor]
    simp only [sample, f, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
  · intro z _ hne
    have h : ¬∀ e, z e = val z e.1.succ e.2 := fun h => hne (forced z h)
    push Not at h
    obtain ⟨e, he⟩ := h
    refine prod_eq_zero (mem_univ (dst hd (.inr e))) ?_
    rw [hw, if_neg (fun h => he (h e rfl))]
  · simp

private theorem arity (v : Site T t) : (network hd).arity v ≤ 4 * 2 ^ t := by
  rw [Diagram.arity_ofLocal]
  have h₁ := capacity hd Sum.inl Sum.inl_injective Fin.castSucc (Fin.castSucc_injective _) v
  have h₂ := capacity hd Sum.inr Sum.inr_injective Fin.succ (Fin.succ_injective _) v
  convert! Nat.add_le_add h₁ h₂ using 1 <;> first | omega | congr! 3

omit [Field F] in
private theorem size (T : Table F) (t : ℕ) :
    Fintype.card (Site T t) ≤ 4 * (1 + wd T.1 + wd T.2.1) * (t + 1) := by
  simp only [Site, Node, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, card_cell, dim,
    sum_const, card_univ, Fintype.card_unit, one_smul]
  apply Nat.mul_le_mul_right
  by_cases h : wd T.1 + wd T.2.1 = 0
  · simp only [h, Nat.clog_zero_right, pow_zero]; omega
  · exact (Transcript.pow_clog_le_twice (Nat.pos_of_ne_zero h)).trans (by omega)

private def make : Device T t where
  diagram := network hd
  eval := evaluate hd
  name := terminal T t
  external p := by cases p <;> exact last hd _
  adj v := (Node.links v).filter (fun w => v ∈ Node.links w)
  sym _ _ hw := mem_filter.mpr ⟨(mem_filter.mp hw).2, (mem_filter.mp hw).1⟩
  degree v := (card_filter_le ..).trans (Node.links_card v)
  linked e := mem_filter.mpr
    ⟨Node.layer_link hd _ _ (.inl rfl) _ _, Node.layer_link hd _ _ (.inr rfl) _ _⟩
  loopless e he := by
    have := congrArg (fun v : Site T t => v.2.val) he
    change e.1.val = e.1.val + 1 at this
    omega
  arity := arity hd
  size := size T t

end Butterfly

/-- Replace one stacked table, preserving the copy order on every port. -/
theorem device (T : Table F) (t : ℕ) (_ht : 0 < t) (bound : wd T.1 + wd T.2.1 ≤ 2 ^ t) :
    Nonempty (Device T t) :=
  ⟨Butterfly.make (fun _ => Nat.clog_le_of_le_pow bound)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

/-!
# Spans inside one local butterfly

Parallel wires in a fixed direction form one span. The exterior bits
at a device terminal form another span, ordered by stack index. All
numbering in this file uses only the device of a single input table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
open Assembly Coloring Transcript Packing Finset
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ} (D : Device T t)
local notation "G" => D.diagram

def pair (e : (G).E) := ((G).source e, (G).target e)
abbrev Link := Set.range D.pair
def link (e : (G).E) : D.Link := ⟨D.pair e, e, rfl⟩

abbrev Line := (D.Link × Bool) ⊕ Ports T

def site : D.Line → (G).V
  | .inl (e, b) => cond b e.val.2 e.val.1
  | .inr p => D.name p

def side : D.Line → Bool
  | .inl (_, b) => b
  | .inr p => p.isRight

def width : D.Line → ℕ
  | .inl (e, _) => Fintype.card {i // D.link i = e}
  | .inr _ => 2 ^ t

theorem width_pos (l : D.Line) : 0 < D.width l := by
  rcases l with ⟨e, b⟩|p
  · obtain ⟨i, hi⟩ := e.property
    exact Fintype.card_pos_iff.mpr ⟨⟨i, Subtype.ext hi⟩⟩
  · exact Nat.two_pow_pos _

def bundle : (G).E ≃ Σ e : D.Link, Fin (Fintype.card {i // D.link i = e}) :=
  (Equiv.sigmaFiberEquiv D.link).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

abbrev Bit := Σ l, Fin (D.width l)

def inside (e : (G).E) (b : Bool) : (G).End := cond b (.inr (.inr e)) (.inl (.inr e))

def decode : D.Bit → (G).End
  | ⟨.inl (e, b), i⟩ => D.inside (D.bundle.symm ⟨e, i⟩) b
  | ⟨.inr p, i⟩ => boundaryEnd (G) ((BatchDescent.Stack.pin T _).symm (i, p))

def internal (e : (G).E) (b : Bool) : D.Bit := ⟨.inl (D.link e, b), (D.bundle e).2⟩

def externalPin (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) : D.Bit :=
  let q := BatchDescent.Stack.pin T (2 ^ t) p
  ⟨.inr q.2, q.1⟩

def encode : (G).End → D.Bit
  | .inl (.inl p) => D.externalPin (.inl p)
  | .inr (.inl p) => D.externalPin (.inr p)
  | .inl (.inr e) => D.internal e false
  | .inr (.inr e) => D.internal e true

@[simp] theorem encode_inside (e : (G).E) (b : Bool) : D.encode (D.inside e b) = D.internal e b := by
  cases b <;> rfl

@[simp] theorem encode_boundary (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) :
    D.encode (boundaryEnd (G) p) = D.externalPin p := by cases p <;> rfl

private theorem decode_internal (e : (G).E) (b : Bool) : D.decode (D.internal e b) = D.inside e b :=
  congrArg (fun k => D.inside k b) (D.bundle.symm_apply_apply e)

private theorem decode_outer (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) :
    D.decode (D.externalPin p) = boundaryEnd (G) p :=
  congrArg (boundaryEnd (G)) ((BatchDescent.Stack.pin T _).symm_apply_apply p)

def codec : (G).End ≃ D.Bit where
  toFun := D.encode
  invFun := D.decode
  left_inv
    | .inl (.inl p) => D.decode_outer (.inl p)
    | .inr (.inl p) => D.decode_outer (.inr p)
    | .inl (.inr e) => D.decode_internal e false
    | .inr (.inr e) => D.decode_internal e true
  right_inv q := by
    rcases q with ⟨⟨e, b⟩|p, i⟩
    · rw [decode, encode_inside]
      exact congrArg (fun p => (⟨.inl (p.1, b), p.2⟩ : D.Bit)) (D.bundle.apply_symm_apply ⟨e, i⟩)
    · rw [decode, encode_boundary]
      exact congrArg (fun q => (⟨.inr q.2, q.1⟩ : D.Bit))
        ((BatchDescent.Stack.pin T _).apply_symm_apply (i, p))

theorem site_codec (e : (G).End) : D.site (D.codec e).1 = (G).station e := by
  rcases e with (i|e)|(i|e)
  · exact (D.external (.inl i)).symm
  · rfl
  · exact (D.external (.inr i)).symm
  · rfl

theorem side_codec (e : (G).End) : D.side (D.codec e).1 = e.isRight := by
  rcases e with (i|e)|(i|e) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
end

/-! # Constantly many span names per butterfly station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
open Assembly Coloring Transcript Packing Finset
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ} (D : Device T t)
local notation "G" => D.diagram

private def neighbor (v : (G).V) : ↥(D.adj v) ↪ Fin 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using D.degree v))

private def number (v w : (G).V) := if h : w ∈ D.adj v then D.neighbor v ⟨w, h⟩ else 0

private theorem number_inj {v w x y : (G).V} (hw : w ∈ D.adj v) (hy : y ∈ D.adj x)
    (he : v = x) (hn : D.number v w = D.number x y) : w = y := by
  subst x
  simp only [number, dif_pos hw, dif_pos hy] at hn
  exact congrArg Subtype.val ((D.neighbor _).injective hn)

theorem linked_at (c : D.Link) : c.val.2 ∈ D.adj c.val.1 := by
  obtain ⟨e, he⟩ := c.property
  rw [← he]; exact D.linked e

private def code : Option (Bool × Fin 4) ↪ B 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simp))

def slot : D.Line → B 4
  | .inl (c, b) => code (some (b, D.number (D.site (.inl (c, b))) (D.site (.inl (c, !b)))))
  | .inr _ => code none

theorem slot_inj {x y : D.Line} (hv : D.site x = D.site y) (hs : D.slot x = D.slot y) : x = y := by
  rcases x with ⟨c, b⟩|p <;> rcases y with ⟨d, a⟩|q
  · obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj (code.injective hs))
    have hc := D.linked_at c
    have hd := D.linked_at d
    have eq : c = d := by
      apply Subtype.ext
      cases b
      · exact Prod.ext hv (D.number_inj hc hd hv he)
      · exact Prod.ext (D.number_inj (D.sym _ _ hc) (D.sym _ _ hd) hv he) hv
    rw [eq]
  · cases code.injective hs
  · cases code.injective hs
  · exact congrArg Sum.inr (D.name.injective hv)

def line (v : (G).V) (s : B 4) : Option D.Line :=
  if h : ∃ p, D.site p = v ∧ D.slot p = s then some h.choose else none

theorem line_eq (v : (G).V) (s : B 4) (p : D.Line) :
    D.line v s = some p ↔ D.site p = v ∧ D.slot p = s := by
  unfold line
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun he =>
      D.slot_inj (h.choose_spec.1.trans he.1.symm) (h.choose_spec.2.trans he.2.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨p, e⟩)

def sizeAt (v : (G).V) (s : B 4) := (D.line v s).elim 0 D.width

theorem sizeAt_slot (v : (G).V) (l : D.Line) (h : D.site l = v) :
    D.sizeAt v (D.slot l) = D.width l := by
  rw [sizeAt, (D.line_eq ..).mpr ⟨h, rfl⟩]; rfl

def localBit (v : (G).V) (p : (G).Port v) := D.codec ((G).portEquiv ⟨v, p⟩)

theorem local_site (v : (G).V) (p : (G).Port v) : D.site (D.localBit v p).1 = v := by
  rw [localBit, site_codec, Diagram.station_port]

def address (v : (G).V) (p : (G).Port v) : Σ s, Fin (D.sizeAt v s) :=
  ⟨D.slot (D.localBit v p).1, (D.localBit v p).2.cast (D.sizeAt_slot _ _ (D.local_site v p)).symm⟩

theorem bijective (v : (G).V) : Function.Bijective (D.address v) := by
  constructor
  · intro a b he
    have h := D.slot_inj ((D.local_site _ a).trans (D.local_site _ b).symm) (congrArg Sigma.fst he)
    have e : D.localBit v a = D.localBit v b := Sigma.ext h
      ((Fin.heq_ext_iff (congrArg D.width h)).mpr (congrArg (fun i => i.2.val) he))
    exact eq_of_heq (Sigma.mk.inj ((G).portEquiv.injective (D.codec.injective e))).2
  · rintro ⟨s, i⟩
    cases h : D.line v s with
    | none => have := i.isLt; simp [sizeAt, h] at this
    | some l =>
      obtain ⟨hv, hs⟩ := (D.line_eq ..).mp h
      have hw : D.sizeAt v s = D.width l := by rw [sizeAt, h]; rfl
      obtain ⟨⟨u, p⟩, he⟩ := ((G).portEquiv.trans D.codec).surjective ⟨l, i.cast hw⟩
      change D.localBit u p = _ at he
      have hu : u = v := (D.local_site u p).symm.trans (he ▸ hv)
      subst u
      refine ⟨p, ?_⟩
      have h₁ : (D.address v p).1 = s := (congrArg (fun k : D.Bit => D.slot k.1) he).trans hs
      exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (D.sizeAt v) h₁)).mpr
        (congrArg (fun k : D.Bit => k.2.val) he))

abbrev Guide := B 4 → Option (B 3 × B 0 × B 4)

/-- Only the guide depends on the placement of the device. Its alphabet
is fixed independently of the original graph and the stack width. -/
def pattern (v : (G).V) (g : Guide) : Pattern F 3 0 4 where
  width _ := D.sizeAt v
  direction _ s := (D.line v s).elim false D.side
  peer _ := g
  value _ x := sample ((G).table v) (fun p => x (D.address v p).1 (D.address v p).2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
end

/-! # One shared dictionary for the devices of a stack -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Assembly Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {t : ℕ}

def emptyPattern (F : Type) [Field F] : Pattern F 3 0 4 where
  width _ _ := 0
  direction _ _ := false
  peer _ _ := none
  value _ _ := 1

structure Codec (G : Diagram F a b) (f : ∀ v, Device (G.table v) t) (ℓ : ℕ) where
  decode : B ℓ → Pattern F 3 0 4
  label : ∀ v, (f v).diagram.V → Device.Guide → B ℓ
  read : ∀ v z a, decode (label v z a) = (f v).pattern z a
  blank : B ℓ
  empty : decode blank = emptyPattern F

/-- Equal tables use the same device. A label names only a table, a
vertex within that device and a guide. Reserve one extra blank label. -/
theorem codec (G : Diagram F a b) (ht : 0 < t) (bound : ∀ v, G.arity v ≤ 2 ^ t)
    {M : ℕ} (hc : (univ.image G.table).card ≤ M) :
    ∃ f : ∀ v, Device (G.table v) t,
      Nonempty (Codec G f (Nat.clog 2 (1 + M * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide))) := by
  let L := univ.image G.table
  have hwidth (T : L) : wd T.val.1 + wd T.val.2.1 ≤ 2 ^ t := by
    obtain ⟨v, _, hv⟩ := mem_image.mp T.property
    rw [← hv]
    exact bound v
  let D (T : L) := Classical.choice (device T.val t ht (hwidth T))
  let ofV (v : G.V) : L := ⟨G.table v, mem_image_of_mem _ (mem_univ v)⟩
  let f := fun v => D (ofV v)
  let K := Option (Σ T : L, (D T).diagram.V × Device.Guide)
  let N := 1 + M * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide
  have hcard : Fintype.card K ≤ N := by
    have hs (T : L) : Fintype.card (D T).diagram.V ≤ 4 * (1 + 2 ^ t) * (t + 1) := by
      refine (D T).size.trans ?_
      have := hwidth T
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    simp only [K, Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, ←Nat.card_eq_fintype_card (α := Device.Guide)]
    calc
      _ ≤ (∑ _ : L, 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide) + 1 :=
        Nat.add_le_add_right (sum_le_sum fun T _ => Nat.mul_le_mul_right _ (hs T)) _
      _ ≤ N := by
        rw [sum_const, card_univ, Fintype.card_coe, Nat.nsmul_eq_mul]
        unfold N
        conv_rhs => rw [add_comm]
        simp only [mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := K) (β := B (Nat.clog 2 N))
    (by rw [Fintype.card_fin]; exact hcard.trans (Nat.le_pow_clog (by decide) _))
  let pattern : K → Pattern F 3 0 4
    | none => emptyPattern F
    | some z => (D z.1).pattern z.2.1 z.2.2
  let decode := pattern ∘ Function.invFun e
  have read (k : K) : decode (e k) = pattern k :=
    congrArg pattern (Function.leftInverse_invFun e.injective k)
  exact ⟨f, ⟨⟨decode, fun v z g => e (some ⟨ofV v, z, g⟩),
    fun v z g => read (some ⟨ofV v, z, g⟩), e none, read none⟩⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

/-! # Tracking all named ports through a stack of local devices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

def wireEnd (e : G.E) (b : Bool) : G.End := cond b (.inr (.inr e)) (.inl (.inr e))

abbrev Stub := Σ v, (f v).Line

def site (s : Stub G f) : Location G f := ⟨s.1, (f s.1).site s.2⟩
def slot (s : Stub G f) := (f s.1).slot s.2
def side (s : Stub G f) := (f s.1).side s.2
def width (s : Stub G f) := (f s.1).width s.2

def outer (e : G.End) : Stub G f :=
  let q := G.portEquiv.symm e
  ⟨q.1, .inr q.2⟩

def inner (v : G.V) (e : (f v).diagram.E) (s : Bool) : Stub G f :=
  ⟨v, .inl ((f v).link e, s)⟩

def lift := (BatchDescent.Stack.gathered G c).plugEnd (fun v => (f v.2).diagram)

def read (e : (built G f c).End) : Cell h × Stub G f × ℕ :=
  let i := (lift G f c).symm e
  let b := (f i.1.2).codec i.2
  (i.1.1, ⟨i.1.2, b.1⟩, b.2.val)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
end

/-! # Matching local spans without using full vertex names in the labels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {t : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t)

private def across : G.End → Option (Stub G f)
  | .inl (.inr e) => some (outer G f (.inr (.inr e)))
  | .inr (.inr e) => some (outer G f (.inl (.inr e)))
  | _ => none

def mate : Stub G f → Option (Stub G f)
  | ⟨v, .inl (e, b)⟩ => some ⟨v, .inl (e, !b)⟩
  | ⟨v, .inr p⟩ => across G f (G.portEquiv ⟨v, p⟩)

private theorem mate_outer (e : G.End) : mate G f (outer G f e) = across G f e :=
  congrArg (across G f) (G.portEquiv.apply_symm_apply e)

theorem mate_edge (e : G.E) (b : Bool) :
    mate G f (outer G f (wireEnd G e b)) = some (outer G f (wireEnd G e (!b))) := by
  rw [mate_outer]; cases b <;> rfl

theorem mate_inner (v : G.V) (e : (f v).diagram.E) (b : Bool) :
    mate G f (inner G f v e b) = some (inner G f v e (!b)) := rfl

theorem mate_boundary (i : slots a ⊕ slots b) :
    mate G f (outer G f (boundaryEnd G i)) = none := by
  rw [mate_outer]; cases i <;> rfl

theorem side_outer (e : G.End) : side G f (outer G f e) = e.isRight := by
  cases e <;> rfl

private theorem adjacent_outer (e : G.End) :
    site G f (outer G f (other G e)) ∈ Device.neighbors G f (site G f (outer G f e)) :=
  mem_insert.mpr (.inl (Device.partner_end G f e).symm)

theorem mate_props {i j : Stub G f} (h : mate G f i = some j) :
    mate G f j = some i ∧ width G f i = width G f j ∧ side G f i ≠ side G f j ∧
    site G f j ∈ Device.neighbors G f (site G f i) := by
  rcases i with ⟨v, ⟨e, z⟩|p⟩
  · have : j = ⟨v, .inl (e, !z)⟩ := (Option.some.inj h).symm
    subst j
    have w := (f v).linked_at e
    cases z
    · exact ⟨rfl, rfl, Bool.false_ne_true, mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) w)⟩
    · exact ⟨rfl, rfl, Ne.symm Bool.false_ne_true,
        mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) ((f v).sym _ _ w))⟩
  · have e : (⟨v, .inr p⟩ : Stub G f) = outer G f (G.portEquiv ⟨v, p⟩) :=
      congrArg (fun k : Σ v, G.Port v => (⟨k.1, .inr k.2⟩ : Stub G f))
        (G.portEquiv.symm_apply_apply ⟨v, p⟩).symm
    rw [e] at h ⊢
    rw [mate_outer] at h
    generalize G.portEquiv ⟨v, p⟩ = k at h ⊢
    rcases k with (i|d)|(i|d)
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨mate_edge G f d true, rfl, Bool.false_ne_true, adjacent_outer G f (.inl (.inr d))⟩
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨mate_edge G f d false, rfl, Ne.symm Bool.false_ne_true, adjacent_outer G f (.inr (.inr d))⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
end

/-! # The block, span and ordinal of every end of the joined stack -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
open Assembly Packing

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

private theorem read_outer (z : Cell h × Fin (2 ^ t)) (i : G.End) (e : (built G f c).End)
    (he : let p := G.portEquiv.symm i
      (lift G f c).symm e = ⟨(z.1, p.1), boundaryEnd (f p.1).diagram
        ((BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).symm (z.2, p.2))⟩) :
    read G f c e = (z.1, outer G f i, z.2.val) := by
  unfold read
  rw [he]
  let p := G.portEquiv.symm i
  let D := f p.1
  let q := (BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).symm (z.2, p.2)
  have hc : D.codec (boundaryEnd D.diagram q) = ⟨.inr p.2, z.2⟩ := by
    change D.encode _ = _
    rw [D.encode_boundary, Device.externalPin]
    exact congrArg (fun r => (⟨.inr r.2, r.1⟩ : D.Bit))
      ((BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).apply_symm_apply (z.2, p.2))
  exact congrArg (fun r : D.Bit => (z.1, (⟨p.1, r.1⟩ : Stub G f), r.2.val)) hc

theorem read_edge (z : Cell h × Fin (2 ^ t)) (e : G.E) (s : Bool) :
    read G f c (wireEnd (built G f c) (.inl (z, e)) s) = (z.1, outer G f (wireEnd G e s), z.2.val) := by
  apply read_outer
  cases s <;> rfl

theorem read_inner (z : Cell h) (v : G.V) (e : (f v).diagram.E) (s : Bool) :
    read G f c (wireEnd (built G f c) (.inr ⟨(z, v), e⟩) s) =
      (z, inner G f v e s, ((f v).bundle e).2.val) := by
  cases s <;> rfl

def copiedPort (a b : Wire) (n : ℕ) :
    slots (copies a n) ⊕ slots (copies b n) ≃ Fin n × (slots a ⊕ slots b) :=
  ((Diagonal.port a n).sumCongr (Diagonal.port b n)).trans (Equiv.prodSumDistrib _ _ _).symm

theorem read_boundary (i : slots (copies a n) ⊕ slots (copies b n)) :
    let p := copiedPort a b n i
    let z := c.symm p.1
    read G f c (boundaryEnd (built G f c) i) = (z.1, outer G f (boundaryEnd G p.2), z.2.val) := by
  apply read_outer
  cases i <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.General.Pruned -/

/-! # Endpoints retained by loop removal -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev LocalLoop (v : G.V) := {e : G.E // G.source e = v ∧ G.target e = v}

variable [Field F]

def embedEnd : G.removeLoops.End ↪ G.End :=
  let c : G.removeLoops.E ↪ G.E := ⟨Subtype.val, Subtype.val_injective⟩
  ((Function.Embedding.refl (slots a)).sumMap c).sumMap ((Function.Embedding.refl (slots b)).sumMap c)

theorem station_embedEnd (p : G.removeLoops.End) :
    G.station (G.embedEnd p) = G.removeLoops.station p := by
  rcases p with (p|p)|(p|p) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-!
# The local order of a station's ports

Each side begins with its exterior bits. Named internal bundles follow
in the chosen order, with ascending offsets inside each bundle.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset

abbrev View := List Bool × List (List Bool)
abbrev Recipe (F : Type) := View → View → F

structure Panel where
  ext : ℕ
  count : ℕ
  width : Fin count → ℕ

namespace Panel
variable (P : Panel)

def size := ∑ i, P.width i
abbrev Inner := Σ i, Fin (P.width i)
abbrev Port := Fin P.ext ⊕ P.Inner

def wire := Wire.pair (word P.ext) (word P.size)

theorem wd_wire : wd P.wire = P.ext + P.size := by simp [wire, wd, wd_word]

private def bitOrder (n : ℕ) := (positions (word n)).trans (finCongr (wd_word n))

private def serial : Fin P.size ≃ P.Inner :=
  (Fintype.orderIsoFinOfCardEq (Lex P.Inner) (by simp [size, Inner])).toEquiv.trans ofLex

def port : slots P.wire ≃ P.Port :=
  (bitOrder P.ext).sumCongr ((bitOrder P.size).trans P.serial)

def number (i : P.Port) := ((positions P.wire) (P.port.symm i)).val

def block : P.Port → ℕ := Sum.elim (fun _ => 0) (fun i => i.1.val + 1)

theorem block_le (i : P.Port) : P.block i ≤ P.count := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i => exact i.1.isLt

private theorem bitOrder_val (n : ℕ) (i : Fin n) :
    ((positions (word n)) ((bitOrder n).symm i)).val = i.val := by
  simp [bitOrder]

theorem number_ext (i : Fin P.ext) : P.number (.inl i) = i.val := by
  change ((positions (word P.ext)) ((bitOrder P.ext).symm i)).val = _
  exact bitOrder_val _ _

theorem number_inner (i : P.Inner) :
    P.number (.inr i) = P.ext + Processor.start P.width i.1 + i.2.val := by
  change wd (word P.ext) + ((positions (word P.size)) ((bitOrder P.size).symm (P.serial.symm i))).val = _
  rw [wd_word, bitOrder_val, Nat.add_assoc]
  congr 1
  exact Processor.serial_rank _ _ (toLex i)

theorem monotone (i j : P.Port) (h : P.number i ≤ P.number j) : P.block i ≤ P.block j := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i =>
    rw [number_inner] at h
    cases j with
    | inl j => rw [number_ext] at h; have := j.isLt; omega
    | inr j =>
      rw [number_inner] at h
      change i.1.val + 1 ≤ j.1.val + 1
      by_contra! he
      have hj : j.1 < i.1 := Fin.lt_def.mpr (by omega)
      have hh := Processor.start_left P.width _ _ hj
      have := j.2.isLt
      omega

def view (x : Val P.wire) : View :=
  (List.ofFn fun i => bits P.wire x (P.port.symm (.inl i)),
    List.ofFn fun j : Fin P.count => List.ofFn fun i => bits P.wire x (P.port.symm (.inr ⟨j, i⟩)))

def table {F : Type} (Q : Panel) (f : Recipe F) : Table F :=
  ⟨P.wire, Q.wire, fun x y => f (P.view x) (Q.view y)⟩

end Panel
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! Incidence bijections with independently prescribed local orders. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset Classical

variable {X V E : Type} {f : X → V}

structure Enum (f : X → V) where
  count : V → ℕ
  elem : ∀ v, Fin (count v) ≃ {x // f x = v}

namespace Enum
def any [Fintype X] (f : X → V) : Enum f :=
  ⟨fun v => Fintype.card {x // f x = v}, fun _ => (Fintype.equivFin _).symm⟩

variable (B : Enum f)

def full : (Σ v, Fin (B.count v)) ≃ X :=
  (Equiv.sigmaCongrRight B.elem).trans (Equiv.sigmaFiberEquiv f)

abbrev get (v : V) (i : Fin (B.count v)) := B.full ⟨v, i⟩

def index (x : X) := (B.elem (f x)).symm ⟨x, rfl⟩

theorem owner (v : V) (i : Fin (B.count v)) : f (B.get v i) = v := (B.elem v i).property

@[simp] theorem get_index (x : X) : B.get (f x) (B.index x) = x :=
  congrArg Subtype.val ((B.elem (f x)).apply_symm_apply ⟨x, rfl⟩)

theorem count_eq [Fintype X] (v : V) : B.count v = Fintype.card {x // f x = v} :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (B.elem v))

end Enum

structure Side (f : X → V) (g : E → V) where
  ext : Enum f
  inner : Enum g

namespace Side

variable {g : E → V} (S : Side f g) (w : E → ℕ)

abbrev panel (v : V) : Panel :=
  ⟨S.ext.count v, S.inner.count v, fun j => w (S.inner.get v j)⟩

abbrev Bit := Σ e, Fin (w e)

def ports : (Σ v, slots (S.panel w v).wire) ≃ X ⊕ Bit w :=
  (Equiv.sigmaCongrRight fun v => (S.panel w v).port).trans <|
    (Equiv.sigmaSumDistrib _ _).trans <|
      S.ext.full.sumCongr ((Equiv.sigmaAssoc fun v j => Fin (w (S.inner.get v j))).symm.trans
        (Equiv.sigmaCongrLeft (β := fun e => Fin (w e)) S.inner.full))

theorem ports_ext (v : V) (i : Fin (S.ext.count v)) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inl i)⟩ = .inl (S.ext.get v i) := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem ports_inner (v : V) (i : Fin (S.inner.count v)) (k : Fin (w (S.inner.get v i))) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inr ⟨i, k⟩)⟩ = .inr ⟨S.inner.get v i, k⟩ := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem owner (i : X ⊕ Bit w) :
    ((S.ports w).symm i).1 = Sum.elim f (fun e => g e.1) i := by
  obtain ⟨⟨v, k⟩, rfl⟩ := (S.ports w).surjective i
  rw [Equiv.symm_apply_apply]
  obtain ⟨j|⟨j, l⟩, rfl⟩ := (S.panel w v).port.symm.surjective k
  · rw [S.ports_ext w v j]; exact (S.ext.owner _ _).symm
  · rw [S.ports_inner w v j l]; exact (S.inner.owner _ _).symm

def peer (i : Bit w) : V × ℕ :=
  let s := (S.ports w).symm (.inr i)
  (s.1, (positions (S.panel w s.1).wire s.2).val)

theorem peer_offset (e : E) : ∃ n : ℕ, ∀ k, S.peer w ⟨e, k⟩ = (g e, n + k.val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := S.inner.full.surjective e
  refine ⟨S.ext.count v + Processor.start (S.panel w v).width i, fun k => ?_⟩
  change S.peer w ⟨S.inner.get v i, k⟩ = (g (S.inner.get v i), _)
  unfold peer
  rw [← ports_inner, Equiv.symm_apply_apply, S.inner.owner]
  exact congrArg (fun n => (v, n)) ((S.panel w v).number_inner ⟨i, k⟩)

def view (v : V) (x : X → Bool) (y : Bit w → Bool) : View :=
  (List.ofFn (fun i => x (S.ext.get v i)),
    List.ofFn (fun i => List.ofFn (fun k => y ⟨S.inner.get v i, k⟩)))

theorem read (v : V) (x : X → Bool) (z : Bit w → Bool) :
    (S.panel w v).view ((bits (S.panel w v).wire).symm (fun i => Sum.elim x z (S.ports w ⟨v, i⟩))) =
      S.view w v x z := by
  simp only [Panel.view, Equiv.apply_symm_apply, view]
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_))
    (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  · rw [S.ports_ext w v i]; rfl
  · rw [S.ports_inner w v i j]; rfl

theorem wd_panel [Fintype X] [Fintype E] (v : V) :
    wd (S.panel w v).wire = Fintype.card {x // f x = v} + ∑ e, if g e = v then w e else 0 := by
  rw [Panel.wd_wire]
  change S.ext.count v + (∑ i, w (S.inner.get v i)) = _
  rw [S.ext.count_eq, ← sum_filter, sum_subtype _ (by simp : ∀ e, e ∈ univ.filter (fun e => g e = v) ↔ g e = v) w]
  exact congrArg _ ((S.inner.elem v).sum_comp (fun j => w j.val))

end Side
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-!
# Ordered bundles presented to local concentration

The table label includes any local permutation of its arguments.
The decoder reads only this label, the lengths and directions of
the bundles, and their bits in order. It never reads a remote
vertex name or an exterior wire name.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Restore Restore.Chain.Frame
open scoped Classical

abbrev BundleReader (F : Type) (a e : ℕ) :=
  B a → (B e → ℕ) → (B e → Bool) → (B e → ℕ → Bool) → F

variable {F : Type} {x y : Wire} (G : Diagram F x y) {a e : ℕ} (read : BundleReader F a e)

structure BundleOrder where
  label : G.V → B a
  width : G.V × B e → ℕ
  dir : G.V × B e → Bool
  place : G.End ≃ Σ j, Fin (width j)
  station : ∀ i, (place i).1.1 = G.station i
  direction : ∀ i, dir (place i).1 = i.isRight
  paired : ∀ i j, (place i).1 = (place j).1 →
    (opposite G i).map (fun t => (place t).1) = (opposite G j).map (fun t => (place t).1)
  aligned : ∀ i, (place (tip G i false)).2.val = (place (tip G i true)).2.val
  sample : ∀ v z, read (label v) (fun j => width (v, j)) (fun j => dir (v, j)) z =
    Transcript.sample (G.table v) (fun i =>
      let t := place (G.portEquiv ⟨v, i⟩)
      z t.1.2 t.2.val)

namespace BundleOrder
variable {G read} (o : BundleOrder G read)

def lane (i : G.End) := (o.place i).1.2
def offset (i : G.End) := (o.place i).2.val

theorem position (i : G.End) : (o.place i).1 = (G.station i, o.lane i) := Prod.ext (o.station i) rfl

theorem fills {s : G.V × B e} {n : ℕ} (hn : n < o.width s) :
    ∃ i, (o.place i).1 = s ∧ o.offset i = n := by
  obtain ⟨i, hi⟩ := o.place.surjective ⟨s, ⟨n, hn⟩⟩
  exact ⟨i, by rw [hi], by rw [offset, hi]⟩

theorem size (v : G.V) (s : B e) : o.width (v, s) ≤ G.arity v := by
  let take (t : Fin (o.width (v, s))) : {i // G.station i = v} :=
    ⟨o.place.symm ⟨(v, s), t⟩, by rw [← o.station, Equiv.apply_symm_apply]⟩
  have inj : Function.Injective take := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (o.place.symm.injective (congrArg Subtype.val h))).2
  simpa only [Fintype.card_fin, G.degree] using Fintype.card_le_of_injective take inj

def peer (s : G.V × B e) :=
  if h : 0 < o.width s then
    (opposite G (o.place.symm ⟨s, ⟨0, h⟩⟩)).map (fun t => (o.place t).1)
  else none

theorem peer_at (i : G.End) :
    o.peer (o.place i).1 = (opposite G i).map (fun t => (o.place t).1) := by
  rw [peer, dif_pos (o.place i).2.pos]
  exact o.paired _ _ (by rw [Equiv.apply_symm_apply])

theorem peer_edge (i : G.E) (b : Bool) :
    o.peer (o.place (tip G i b)).1 = some (o.place (tip G i (!b))).1 := by
  rw [peer_at, opposite_tip]; rfl

theorem width_le {s t : G.V × B e} (h : o.peer s = some t) : o.width s ≤ o.width t := by
  by_contra! hn
  obtain ⟨i, hs, hi⟩ := o.fills hn
  rw [← hs, peer_at] at h
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · cases j <;> cases h
  rw [opposite_tip, Option.map_some, Option.some.injEq] at h
  have hh : o.offset (tip G j b) = o.offset (tip G j (!b)) := by
    cases b <;> first | exact o.aligned _ | exact (o.aligned _).symm
  have ht := (o.place (tip G j (!b))).2.isLt
  exact (Nat.lt_irrefl _ ((hi.symm.trans hh).trans_lt (ht.trans_eq (congrArg o.width h))))

theorem peer_source {s t : G.V × B e} (h : o.peer s = some t) :
    ∃ i b, (o.place (tip G i b)).1 = s ∧ (o.place (tip G i (!b))).1 = t := by
  have hw : 0 < o.width s := by by_contra he; simp [peer, he] at h
  obtain ⟨i, rfl, _⟩ := o.fills hw
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · rw [peer_at] at h
    cases j <;> cases h
  exact ⟨j, b, rfl, Option.some.inj ((o.peer_edge j b).symm.trans h)⟩

end BundleOrder
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Identifying entire bundles that close at their own station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame
open scoped Classical
variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

def turn (v : G.V) (j : B e) : Option (B e) :=
  (o.peer (v, j)).bind fun t => if t.1 = v then some t.2 else none

theorem turn_tip (i : G.E) (b : Bool) :
    o.turn (G.station (tip G i b)) (o.lane (tip G i b)) =
      if G.source i = G.target i then some (o.lane (tip G i (!b))) else none := by
  rw [turn, ← o.position, o.peer_edge, Option.bind_some, o.position]
  cases b <;> simp [station_tip, endpoint, eq_comm]

theorem turn_outer (i : slots x ⊕ slots y) :
    o.turn (G.station (boundaryEnd G i)) (o.lane (boundaryEnd G i)) = none := by
  rw [turn, ← o.position, o.peer_at]
  cases i <;> rfl

theorem loop_tip {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    G.station (tip G i.val b) = v := by
  rw [station_tip, endpoint, i.property.1, i.property.2]
  cases b <;> rfl

theorem loop_turn {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    o.turn v (o.lane (tip G i.val b)) = some (o.lane (tip G i.val (!b))) := by
  simpa only [loop_tip, i.property.1, i.property.2, ite_true] using o.turn_tip i.val b

theorem loop_side {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    o.dir (v, o.lane (tip G i.val b)) = b := by
  simpa only [o.position, loop_tip, side_tip] using o.direction (tip G i.val b)

theorem retain [Field F] (i : G.End) : o.turn (G.station i) (o.lane i) = none ↔ i ∈ Set.range G.embedEnd := by
  constructor
  · intro hi
    rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
    · exact ⟨boundaryEnd G.removeLoops j, by cases j <;> rfl⟩
    · have hj : G.source j ≠ G.target j := by
        intro h
        rw [turn_tip, if_pos h] at hi
        contradiction
      exact ⟨tip G.removeLoops ⟨j, hj⟩ b, by cases b <;> rfl⟩
  · rintro ⟨j, rfl⟩
    rcases either j with ⟨k, rfl⟩|⟨k, b, rfl⟩
    · rw [show G.embedEnd (boundaryEnd G.removeLoops k) = boundaryEnd G k by cases k <;> rfl,
        turn_outer]
    · rw [show G.embedEnd (tip G.removeLoops k b) = tip G k.val b by cases b <;> rfl, turn_tip,
        if_neg k.property]

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

/-! # A source-side bit for every local self-loop -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder

open Coloring Restore Restore.Chain.Frame
open scoped Classical

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

abbrev Closed (width : B e → ℕ) (dir : B e → Bool) (turn : B e → Option (B e)) :=
  {j : Σ i, Fin (width i) // dir j.1 = false ∧ turn j.1 ≠ none}

abbrev loops (v : G.V) :=
  Closed (fun j => o.width (v, j)) (fun j => o.dir (v, j)) (o.turn v)

private def sourceBit (v : G.V) (i : G.LocalLoop v) : o.loops v :=
  let t := tip G i.val false
  ⟨⟨o.lane t, ⟨o.offset t, by
    have h := (o.place t).2.isLt
    change o.offset t < o.width (o.place t).1 at h
    simpa only [o.position, t, loop_tip] using h⟩⟩,
    o.loop_side i false, by simp [t, o.loop_turn]⟩

private theorem sourceBit_bijective (v : G.V) : Function.Bijective (o.sourceBit v) := by
  constructor
  · intro i j h
    have hl : o.lane (tip G i.val false) = o.lane (tip G j.val false) :=
      congrArg (fun b => b.val.1) h
    have hn : o.offset (tip G i.val false) = o.offset (tip G j.val false) :=
      congrArg (fun b => b.val.2.val) h
    have hp : (o.place (tip G i.val false)).1 = (o.place (tip G j.val false)).1 := by
      simp only [o.position, loop_tip, hl]
    have he := o.place.injective (Sigma.ext hp ((Fin.heq_ext_iff (congrArg o.width hp)).mpr hn))
    exact Subtype.ext (tip_inj he).1
  · rintro ⟨⟨l, n⟩, hd, ht⟩
    obtain ⟨i, hi, hn⟩ := o.fills n.isLt
    have hv : G.station i = v := (o.station i).symm.trans (congrArg Prod.fst hi)
    have hl : o.lane i = l := congrArg Prod.snd hi
    have hs : i.isRight = false := by rw [← o.direction, hi]; exact hd
    have hc : o.turn (G.station i) (o.lane i) ≠ none := by rw [hv, hl]; exact ht
    rcases either i with ⟨r, rfl⟩|⟨r, b, rfl⟩
    · exact (hc (o.turn_outer r)).elim
    have hb : b = false := (side_tip r b).symm.trans hs
    subst b
    have hr : G.source r = G.target r := by
      by_contra h
      exact hc (by rw [turn_tip, if_neg h])
    let j : G.LocalLoop v := ⟨r, hv, hr.symm.trans hv⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact Sigma.ext hl ((Fin.heq_ext_iff (congrArg (fun t => o.width (v, t)) hl)).mpr hn)

/-- Index each bit summed by loop contraction by its outgoing lane and offset. -/
def loopBits (v : G.V) : G.LocalLoop v ≃ o.loops v :=
  Equiv.ofBijective (o.sourceBit v) (o.sourceBit_bijective v)

theorem loopBits_lane (v : G.V) (i : G.LocalLoop v) :
    (o.loopBits v i).val.1 = o.lane (tip G i.val false) := rfl

theorem loopBits_offset (v : G.V) (i : G.LocalLoop v) :
    (o.loopBits v i).val.2.val = o.offset (tip G i.val false) := rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

/-! # Placement of the wire ends surviving local loop contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

/-- Removing loops either retains an entire bundle or empties it. -/
def keepWidth (p : G.V × B e) := if o.turn p.1 p.2 = none then o.width p else 0

variable [Field F]

private def keepPlace (i : G.removeLoops.End) : Σ p, Fin (o.keepWidth p) :=
  let t := o.place (G.embedEnd i)
  ⟨t.1, ⟨t.2.val, by
    have h : o.turn t.1.1 t.1.2 = none := by
      rw [show t.1.1 = G.station (G.embedEnd i) from o.station _]
      exact (o.retain _).mpr ⟨i, rfl⟩
    rw [keepWidth, if_pos h]
    exact t.2.isLt⟩⟩

private theorem keepPlace_bijective : Function.Bijective o.keepPlace := by
  constructor
  · intro i j he
    have hp := congrArg Sigma.fst he
    change (o.place (G.embedEnd i)).1 = (o.place (G.embedEnd j)).1 at hp
    have hn : (o.place (G.embedEnd i)).2.val = (o.place (G.embedEnd j)).2.val :=
      congrArg (fun t => t.2.val) he
    exact G.embedEnd.injective (o.place.injective
      (Sigma.ext hp ((Fin.heq_ext_iff (congrArg o.width hp)).mpr hn)))
  · rintro ⟨p, n⟩
    have h : o.turn p.1 p.2 = none := by
      by_contra ht
      have := n.pos
      simp [keepWidth, ht] at this
    obtain ⟨i, hi, hn⟩ := o.fills (show n.val < o.width p by simpa [keepWidth, h] using n.isLt)
    have ht : o.turn (G.station i) (o.lane i) = none := by
      rw [← hi, o.position] at h
      exact h
    obtain ⟨j, rfl⟩ := (o.retain i).mp ht
    exact ⟨j, Sigma.ext hi ((Fin.heq_ext_iff (congrArg o.keepWidth hi)).mpr hn)⟩

/-- Surviving ends retain their entire position, including the bit offset. -/
def keep : G.removeLoops.End ≃ Σ p, Fin (o.keepWidth p) :=
  Equiv.ofBijective o.keepPlace o.keepPlace_bijective

theorem keep_pos (i : G.removeLoops.End) : (o.keep i).1 = (o.place (G.embedEnd i)).1 := rfl

theorem keep_offset (i : G.removeLoops.End) :
    (o.keep i).2.val = (o.place (G.embedEnd i)).2.val := rfl

theorem keep_station (i : G.removeLoops.End) : (o.keep i).1.1 = G.removeLoops.station i :=
  (o.station _).trans (G.station_embedEnd i)

theorem keep_direction (i : G.removeLoops.End) : o.dir (o.keep i).1 = i.isRight := by
  rw [keep_pos, o.direction]
  cases i <;> rfl

theorem keep_paired (i j : G.removeLoops.End) (he : (o.keep i).1 = (o.keep j).1) :
    (opposite G.removeLoops i).map (fun t => (o.keep t).1) =
      (opposite G.removeLoops j).map (fun t => (o.keep t).1) := by
  have hm (q : G.removeLoops.End) : (opposite G.removeLoops q).map (fun t => (o.keep t).1) =
      (opposite G (G.embedEnd q)).map (fun t => (o.place t).1) := by
    rcases q with (q|q)|(q|q) <;> rfl
  rw [hm, hm]
  exact o.paired _ _ he

theorem keep_aligned (i : G.removeLoops.E) :
    (o.keep (tip G.removeLoops i false)).2.val = (o.keep (tip G.removeLoops i true)).2.val :=
  o.aligned i.val

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

/-! # Local table values after contracting self-loops -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Assembly.Restore
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) [Field F]

private def extendSide {I : Type} (v : G.V) (x : I ⊕ G.removeLoops.E → Bool)
    (z : G.LocalLoop v → Bool) : I ⊕ G.E → Bool
  | .inl i => x (.inl i)
  | .inr e => if h : G.source e ≠ G.target e then x (.inr ⟨e, h⟩)
    else if hv : G.source e = v ∧ G.target e = v then z ⟨e, hv⟩ else false

private theorem weight_remove (v : G.V) (x : slots a ⊕ G.removeLoops.E → Bool)
    (y : slots b ⊕ G.removeLoops.E → Bool) :
    G.removeLoops.weight v x y = ∑ z : G.LocalLoop v → Bool,
      G.weight v (G.extendSide v x z) (G.extendSide v y z) := by
  unfold removeLoops
  rw [weight_ofLocal]
  · rfl
  · intro w x₁ y₁ x₂ y₂ hx hy
    change (∑ z : G.LocalLoop w → Bool, G.weight w (G.extendSide w x₁ z) (G.extendSide w y₁ z)) =
      ∑ z : G.LocalLoop w → Bool, G.weight w (G.extendSide w x₂ z) (G.extendSide w y₂ z)
    apply Finset.sum_congr rfl
    intro z _
    apply G.local_weight
    · rintro (p|e) hp
      · exact hx (.inl p) hp
      · by_cases h : G.source e ≠ G.target e
        · simpa only [extendSide, dif_pos h] using hx (.inr ⟨e, h⟩) hp
        · simp only [extendSide, dif_neg h]
    · rintro (p|e) hp
      · exact hy (.inl p) hp
      · by_cases h : G.source e ≠ G.target e
        · simpa only [extendSide, dif_pos h] using hy (.inr ⟨e, h⟩) hp
        · simp only [extendSide, dif_neg h]

/-- Values on ports at other stations are immaterial. The two ends of
each removed loop share one summation bit. -/
theorem loopTable (v : G.V) (x : G.removeLoops.End → Bool)
    (y : (G.LocalLoop v → Bool) → G.End → Bool)
    (retained : ∀ z p, G.removeLoops.station p = v → y z (G.embedEnd p) = x p)
    (removed : ∀ z (e : G.LocalLoop v) d, y z (tip G e.val d) = z e) :
    Transcript.sample (G.removeLoops.table v) (fun p => x (G.removeLoops.portEquiv ⟨v, p⟩)) =
      ∑ z, Transcript.sample (G.table v) (fun p => y z (G.portEquiv ⟨v, p⟩)) := by
  change G.removeLoops.weight v (x ∘ Sum.inl) (x ∘ Sum.inr) =
    ∑ z, G.weight v (y z ∘ Sum.inl) (y z ∘ Sum.inr)
  rw [weight_remove]
  apply Finset.sum_congr rfl
  intro z _
  apply G.local_weight
  · rintro (p|e) hp
    · exact (retained z (.inl (.inl p)) hp).symm
    · by_cases h : G.source e ≠ G.target e
      · rw [extendSide, dif_pos h]
        exact (retained z (.inl (.inr ⟨e, h⟩)) hp).symm
      · have hv : G.source e = v ∧ G.target e = v := ⟨hp, (not_ne_iff.mp h).symm.trans hp⟩
        rw [extendSide, dif_neg h, dif_pos hv]
        exact (removed z ⟨e, hv⟩ false).symm
  · rintro (p|e) hp
    · exact (retained z (.inr (.inl p)) hp).symm
    · by_cases h : G.source e ≠ G.target e
      · rw [extendSide, dif_pos h]
        exact (retained z (.inr (.inr ⟨e, h⟩)) hp).symm
      · have hv : G.source e = v ∧ G.target e = v := ⟨(not_ne_iff.mp h).trans hp, hp⟩
        rw [extendSide, dif_neg h, dif_pos hv]
        exact (removed z ⟨e, hv⟩ true).symm

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-! # Restricting an ordered bundle presentation to positive-arity stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder

open Coloring Restore Restore.Chain.Frame

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

private def forget : G.prune.V × B e ↪ G.V × B e :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)

/-- An inhabited bundle already has a positive-arity owner. -/
private def prunePosition : (Σ j, Fin (o.width j)) ≃ (Σ j : G.prune.V × B e, Fin (o.width (forget j))) where
  toFun t := ⟨(⟨t.1.1, t.2.pos.trans_le (o.size _ _)⟩, t.1.2), t.2⟩
  invFun t := ⟨forget t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scalar stations have no wire ends. All remaining labels, lanes and offsets stay fixed. -/
def prune : BundleOrder G.prune read where
  label v := o.label v.val
  width j := o.width (forget j)
  dir j := o.dir (forget j)
  place := o.place.trans o.prunePosition
  station i := by
    apply Subtype.ext
    cases i <;> exact o.station _
  direction i := o.direction i
  paired i j h := by
    apply (Option.map_injective (forget (G := G) (e := e)).injective)
    have he (t : G.End) : opposite G.prune t = opposite G t := by
      rcases t with (t|t)|(t|t) <;> rfl
    rw [Option.map_map, Option.map_map, he, he]
    exact o.paired i j (congrArg forget h)
  aligned i := o.aligned i
  sample v z := by
    refine (o.sample v.val z).trans ?_
    apply congrArg (Transcript.sample (G.table v.val))
    funext i
    cases i <;> rfl

@[simp] theorem prune_label (v : G.prune.V) : o.prune.label v = o.label v.val := rfl

@[simp] theorem prune_width (v : G.prune.V) (j : B e) :
    o.prune.width (v, j) = o.width (v.val, j) := rfl

@[simp] theorem prune_dir (v : G.prune.V) (j : B e) :
    o.prune.dir (v, j) = o.dir (v.val, j) := rfl

@[simp] theorem prune_lane (i : G.End) : o.prune.lane i = o.lane i := rfl

@[simp] theorem prune_offset (i : G.End) : o.prune.offset i = o.offset i := rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Seating -/

/-!
# Products with one shared rational parameter

Principal parts and constant terms suffice to reconstruct the whole
product. The convolution uses only nonpositive total Laurent orders,
even though an individual factor may contribute a regular term.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial Finset
open scoped Classical
variable {K ι D : Type*} [Field K]

private theorem regular_prod (s : Finset ι) (z : K) (a b : ι → K[X])
    (hb : ∀ i ∈ s, (b i).eval z ≠ 0) :
    regular z (∏ i ∈ s, a i) (∏ i ∈ s, b i) = ∏ i ∈ s, regular z (a i) (b i) := by
  have ht (f : ι → K[X]) : (taylor z (∏ i ∈ s, f i) : PowerSeries K) =
      ∏ i ∈ s, (taylor z (f i) : PowerSeries K) := by
    clear hb
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [prod_insert hi, taylor_mul, Polynomial.coe_mul, ih]
  have he : (∏ i ∈ s, b i).eval z ≠ 0 := by rw [eval_prod]; exact prod_ne_zero_iff.mpr hb
  have hn : (taylor z (∏ i ∈ s, b i) : PowerSeries K) ≠ 0 := by
    intro h
    apply he
    simpa only [constantCoeff_coe, taylor_coeff_zero, map_zero] using congrArg PowerSeries.constantCoeff h
  apply mul_right_cancel₀ hn
  rw [regular_mul _ _ _ he, ht, ht, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (regular_mul _ _ _ (hb i hi)).symm

variable [Fintype ι]

private theorem prod_poles (s : Finset K) (d : ι → ℕ) :
    ∏ i, poles s (fun _ => d i) = poles s (fun _ => ∑ i, d i) := by
  unfold poles
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum]

/-- An entrywise statement for a subspace of tables. The summation
indices in the hypothesis are Laurent orders shifted by the pole bounds. -/
theorem product_mem (W : Submodule K (D → K)) (s : Finset K) (hs : s.Nonempty)
    (a : ι → D → K[X]) (d : ι → ℕ) (hd : ∀ i y, (a i y).natDegree ≤ s.card * d i)
    (h : ∀ z ∈ s, ∀ u : ι → ℕ, (∑ i, u i) ≤ ∑ i, d i →
      (fun y => ∏ i, jet z (poles (s.erase z) (fun _ => d i)) (u i) (a i y)) ∈ W) (x : K) :
    (fun y => ∏ i, (a i y).eval x / (poles s (fun _ => d i)).eval x) ∈ W := by
  let H := ∑ i, d i
  let q := poles s (fun _ => H)
  let u (z : K) := poles (s.erase z) (fun _ => H)
  let P (y : D) := ∏ i, a i y
  have deg (y : D) : (P y).natDegree ≤ s.card * H := calc
    _ ≤ ∑ i, (a i y).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, s.card * d i := sum_le_sum fun i _ => hd i y
    _ = _ := (mul_sum _ _ _).symm
  have size : s.card * H < ∑ _ ∈ s, (H + 1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self H) hs.card_pos
  obtain ⟨c, hc⟩ := reconstruct_jets s (fun _ => H + 1) u (fun z _ => poles_eval _ (notMem_erase z s))
    _ size (jet x q 0)
  have he : (fun y => ∏ i, (a i y).eval x / (poles s (fun _ => d i)).eval x) =
      ∑ v, c v • (fun y => jet v.1.val (u v.1.val) v.2.val (P y)) := by
    funext y
    rw [prod_div_distrib, ← eval_prod, ← eval_prod, prod_poles, ← jet_zero, hc _ (deg y)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine W.sum_mem (fun v _ => W.smul_mem _ ?_)
  let z := v.1.val
  let n := v.2.val
  have eqn : (fun y => jet z (u z) n (P y)) =
      ∑ l ∈ finsuppAntidiag univ n,
        (fun y => ∏ i, jet z (poles (s.erase z) (fun _ => d i)) (l i) (a i y)) := by
    funext y
    rw [Finset.sum_apply]
    change PowerSeries.coeff n (regular z _ _) = _
    unfold u H P
    rw [← prod_poles, regular_prod _ _ _ _ (fun i _ => poles_eval _ (notMem_erase z s)),
      PowerSeries.coeff_prod]
    rfl
  rw [eqn]
  exact W.sum_mem fun l hl => h z v.1.property l (by
    rw [(mem_finsuppAntidiag.mp hl).1]; exact Nat.lt_succ_iff.mp v.2.isLt)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

/-! # Products of arrays and bounds after closing an auxiliary leg -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] {n : ℕ}

theorem product_tables (X : Fin n → S → Type) [∀ i s, Fintype (X i s)]
    (V : ∀ i, (∀ s, X i s) → K) :
    (∏ i, ofRaw (Raw.ofTable (X i) (V i))) = ofRaw (Raw.ofTable (fun s => ∀ i, X i s)
      (fun x => ∏ i, V i (fun s => x s i))) := by
  classical
  induction n with
  | zero =>
    rw [Finset.prod_of_isEmpty]
    apply ofRaw_eq
    refine Raw.equiv_coeff (fun s => Equiv.ofUnique Unit (∀ i, X i s)) fun x => ?_
    erw [Raw.coeff_ofTable]
    change (∑ _ : Unit, ∏ _ : S, (1 : K)) = _
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i => X i.succ), ← ofRaw_mul]
    apply ofRaw_eq
    refine Raw.equiv_coeff (fun s => Fin.consEquiv (fun i => X i s)) fun x => ?_
    rw [Raw.coeff_mul]
    erw [Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]
    change (∀ s, X 0 s × (∀ i : Fin n, X i.succ s)) at x
    change _ = ∏ i, V i (fun s => Fin.cons (α := fun k => X k s) (x s).1 (x s).2 i)
    simp only [Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

variable {I : Type} [Fintype I]

theorem product_span_le (X : Fin n → S → Type) [∀ i s, Fintype (X i s)]
    (V : ∀ i, (∀ s, X i s) → K) (L : I → ∀ i, (∀ s, X i s) → K)
    (c : I → K) (h : ∀ x : ∀ i s, X i s, (∏ i, V i (x i)) = ∑ j, c j * ∏ i, L j i (x i)) :
    ∏ i, ofRaw (Raw.ofTable (X i) (V i)) ≤ ∑ j, ∏ i, ofRaw (Raw.ofTable (X i) (L j i)) := by
  simp_rw [product_tables]
  exact span_le _ _ _ c (fun x => h (fun i s => x s i))

variable [DecidableEq S]

/-- The auxiliary site can be placed at a different old site in each
summand without increasing the cost of any closed restriction. -/
theorem padded_sum_le (P : I → Tensor K (S ⊕ Unit)) (loc : I → S) (T : Tensor K S)
    (h : pad Unit T ≤ ∑ j, P j) :
    T ≤ ∑ j, place (Sum.elim id (fun _ => loc j)) (P j) := by
  classical
  suffices ∀ s : Finset I, ∀ T : Tensor K S, pad Unit T ≤ ∑ j ∈ s, P j →
      T ≤ ∑ j ∈ s, place (Sum.elim id (fun _ => loc j)) (P j) from this _ _ h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U hU
    rw [Finset.sum_empty, ← (padding Unit).zero] at hU
    rw [Finset.sum_empty]
    exact ((padding Unit).le_iff _ _).mp hU
  | insert j s hj ih =>
    intro U hU
    rw [Finset.sum_insert hj] at hU ⊢
    obtain ⟨A, B, hA, hB, hAB⟩ := (padding Unit).split hU

    let g : S ⊕ Unit → S := Sum.elim id (fun _ => loc j)
    have ht := place_mono g hA
    rw [← place_inl, ← place_comp, show g ∘ Sum.inl = id from rfl, place_id] at ht
    refine hAB.trans ((add_le_add_right A _ B ht).trans ?_)
    have h := add_le_add_right _ _ (place g (P j)) (ih B hB)
    rw [add_comm B, add_comm _ (place g (P j))] at h
    exact h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Printing one station from its intrinsic star

Each internal bundle has a short name shared by its two ends. Split
it into equal units, preserving the order of the bits. Two additional
spans contain all exterior bits, one per side of the station.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Coloring Classical Assembly

abbrev Band (A : Type) (c : ℕ) := Bool × Option (A × Fin c)

structure Star (F A : Type) (d : ℕ) where
  ext : Bool → ℕ
  link : Bool → A → Option (B d × ℕ)
  value : List Bool → List Bool → (Bool → A → List Bool) → F

variable {F A : Type} {d c e : ℕ}

namespace Star
variable (S : Star F A d) (ix : Band A c ↪ B e) (u : ℕ)

abbrev Port (d e : ℕ) := ℕ × Bool × Option (B d × B 0 × B e)

def spec (s : Band A c) : Port d e :=
  match s with
  | (b, none) => (S.ext b, b, none)
  | (b, some (i, j)) => match S.link b i with
    | some (q, n) => if j.val < n / u then (u, b, some (q, 0, ix (!b, some (i, j)))) else (0, b, none)
    | none => (0, b, none)

def desc : B e → Port d e := Function.extend ix (S.spec ix u) (fun _ => (0, false, none))

theorem desc_band (s : Band A c) : S.desc ix u (ix s) = S.spec ix u s :=
  ix.injective.extend_apply _ _ _

theorem desc_ext (b : Bool) : S.desc ix u (ix (b, none)) = (S.ext b, b, none) := S.desc_band ix u _

theorem desc_link {b : Bool} {i : A} {q : B d} {n : ℕ}
    (h : S.link b i = some (q, n)) (j : Fin c) (hj : j.val < n / u) :
    S.desc ix u (ix (b, some (i, j))) = (u, b, some (q, 0, ix (!b, some (i, j)))) := by
  rw [desc_band]; simp only [spec, h, if_pos hj]

def body (f : B e → ℕ → Bool) (b : Bool) (l : A) : List Bool :=
  match S.link b l with
  | none => []
  | some (_, n) => List.ofFn fun i : Fin n =>
    if h : i.val / u < c then f (ix (b, some (l, ⟨i.val / u, h⟩))) (i.val % u) else false

def output (f : B e → ℕ → Bool) : F :=
  let ext b := List.ofFn fun i : Fin (S.ext b) => f (ix (b, none)) i
  S.value (ext false) (ext true) (S.body ix u f)

def pattern : Assembly.Pattern F d 0 e where
  width _ s := (S.desc ix u s).1
  direction _ s := (S.desc ix u s).2.1
  peer _ s := (S.desc ix u s).2.2
  value _ t := S.output ix u (fun j k => if h : k < (S.desc ix u j).1 then t j ⟨k, h⟩ else false)

def vacant [One F] : Assembly.Pattern F d 0 e :=
  {width := fun _ _ => 0, direction := fun _ _ => false, peer := fun _ _ => none, value := fun _ _ => 1}

theorem active {i : B e} (h : 0 < (S.desc ix u i).1 ∨ (S.desc ix u i).2.2 ≠ none) :
    (∃ b, i = ix (b, none)) ∨
      ∃ b l j q n, i = ix (b, some (l, j)) ∧ S.link b l = some (q, n) ∧ j.val < n / u := by
  by_cases hi : ∃ s, ix s = i
  swap
  · simp [desc, Function.extend, hi] at h
  obtain ⟨⟨b, _ | ⟨l, j⟩⟩, rfl⟩ := hi
  · exact .inl ⟨b, rfl⟩
  · right
    rw [desc_band] at h
    cases hn : S.link b l with
    | none => simp [spec, hn] at h
    | some p =>
      refine ⟨b, l, j, p.1, p.2, rfl, hn, ?_⟩
      by_contra hg
      simp [spec, hn, hg] at h

end Star
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! Construct a seating by assigning addresses to global wire ends. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Assembly Classical

variable {F : Type} [Field F] {a b : Wire}
  (S : Scheme F) (r : S.format.obj) (G : Diagram F a b)

structure Seating where
  vertex : G.V ↪ S.Vtx
  ends : G.End ≃ S.Pin r
  station : ∀ p, (ends p).1.1 = vertex (G.station p)
  value : ∀ (t : S.Pin r → Bool) (v : G.V),
    S.table r (vertex v) (t ∘ S.port r (vertex v)) =
      G.weight v (t ∘ ends ∘ .inl) (t ∘ ends ∘ .inr)
  empty : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

namespace Seating
variable {S r G} (H : Seating S r G) (v : G.V)

omit [Field F] in
private theorem port_injective (u : S.Vtx) : Function.Injective (S.port r u) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have hs : s = t := congrArg (fun p => p.1.2) h
  subst t
  have : i = j := Fin.ext (congrArg (fun p => p.2.val) h)
  rw [this]

private def localSlots : S.LocalPin r (H.vertex v) ≃ {i : S.Pin r // i.1.1 = H.vertex v} :=
  Equiv.ofBijective (fun i => ⟨S.port r (H.vertex v) i, rfl⟩)
    ⟨fun _ _ h => port_injective _ (congrArg Subtype.val h), by
      rintro ⟨⟨⟨u, j⟩, l⟩, he⟩
      change u = H.vertex v at he
      subst u
      exact ⟨⟨j, l⟩, rfl⟩⟩

def pin : G.Port v ≃ S.LocalPin r (H.vertex v) :=
  (G.incident v).trans <| (H.ends.subtypeEquiv (fun _ => by
    rw [H.station, H.vertex.injective.eq_iff])).trans (H.localSlots v).symm

theorem pin_eq (i : G.Port v) :
    S.port r (H.vertex v) (H.pin v i) = H.ends (G.portEquiv ⟨v, i⟩) :=
  congrArg Subtype.val ((H.localSlots v).apply_symm_apply _)

def seat : S.Seating r G where
  vertex := H.vertex
  pin := H.pin
  cover j := by
    obtain ⟨t, rfl⟩ := H.ends.surjective j
    exact ⟨_, (H.station t).symm⟩
  vacant := H.empty
  sample v t := by
    let f := Function.extend (S.port r (H.vertex v)) t (fun _ => false)
    have hf : f ∘ S.port r (H.vertex v) = t :=
      funext fun i => (port_injective (S := S) (r := r) (H.vertex v)).extend_apply t (fun _ => false) i
    have h := H.value f v
    rw [hf] at h
    rw [h]
    change Transcript.sample (G.table v) (fun i => f (H.ends (G.portEquiv ⟨v, i⟩))) = _
    congr 1
    funext i
    rw [← H.pin_eq]
    exact congrFun hf _

theorem ends_eq : H.seat.ends = H.ends := by
  apply Equiv.ext
  intro t
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  exact (H.seat.ends_at v i).trans (H.pin_eq v i)

end Seating
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Terms in the shared-parameter expansion of a product -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Added

open Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

/-- A pole and a list of output energies. Only nonpositive total
Laurent orders are needed. -/
abbrev Choice (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) :=
  {v : A × (Fin n → Fin (2 * n * M + 1)) //
    (∑ j, (v.2 j).val) ≤ ∑ j, (e j (.inl v.1) + e j (.inr ()))}

/-- Contract the two incident inputs with a fusion map and place its
output at the pole. -/
def term (z : A → F) (e : A ⊕ Unit → ℕ) (i : A) (g : ℕ) (x : States 1 e) : F :=
  ∑ y : Level 1 g, fusion F (x (.inl i)).val.val (x (.inr ())).val.val y.val.val *
    sphereForm z (Function.update (fun j => e (.inl j)) i g)
      (Insertion.changeAt i (fun j => x (.inl j)) y)

end OAI.LinearAlgebra.MatrixExponent.Routing.Added
end

/-!
# Counting nonpositive-order choices

Weight each output energy geometrically. On the budgeted lists the
product weight is at least one half per factor, while summing over all
energies costs only a linear factor in the average energy budget.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Added

open Finset

variable {A : Type} [Fintype A] {n : ℕ}

private theorem count (q H : ℕ) (ok : A × (Fin n → Fin q) → Prop) [DecidablePred ok]
    (budget : ∀ x, ok x → (∑ j, (x.2 j).val) ≤ H * n) :
    (Fintype.card {x // ok x} : ℝ) ≤ Fintype.card A * (4 * ((H : ℝ) + 1)) ^ n := by
  classical
  let b := 2 * ((H : ℝ) + 1)
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hb' : 0 < b := by linarith
  let r := 1 - b⁻¹
  have h_inv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr : 0 ≤ r := sub_nonneg.mpr h_inv
  have hr' : r ≤ 1 := sub_le_self _ (inv_nonneg.mpr hb'.le)
  have small : (1 / 2 : ℝ) ≤ r ^ H := by
    have e := one_add_mul_le_pow (by linarith : -2 ≤ -b⁻¹) H
    have hdiv : (H : ℝ) / b ≤ 1 / 2 := (div_le_iff₀ hb').mpr (by dsimp [b]; linarith)
    rw [div_eq_mul_inv] at hdiv
    change _ ≤ (1 + -b⁻¹) ^ H
    linarith
  have series : (∑ j : Fin q, r ^ j.val) ≤ b := by
    rw [Fin.sum_univ_eq_sum_range]
    have e := geom_sum_mul_neg r q
    have h : 1 - r = b⁻¹ := by unfold r; ring
    rw [h, ← div_eq_mul_inv] at e
    exact (div_le_one hb').mp (by rw [e]; exact sub_le_self _ (pow_nonneg hr _))
  let w (x : A × (Fin n → Fin q)) := r ^ (∑ j, (x.2 j).val)
  have low (x) (hx : ok x) : (1 / 2 : ℝ) ^ n ≤ w x := calc
    _ ≤ (r ^ H) ^ n := pow_le_pow_left₀ (by norm_num) small _
    _ ≤ w x := by rw [← pow_mul]; exact pow_le_pow_of_le_one hr hr' (budget x hx)
  have high : (∑ x, w x) ≤ (Fintype.card A : ℝ) * b ^ n := by
    simp only [Fintype.sum_prod_type, w, ← prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin q) => r ^ i.val)]
    simp only [sum_const, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr _) series _) (Nat.cast_nonneg _)
  let S := univ.filter ok
  have h : (Fintype.card {x // ok x} : ℝ) * (1 / 2 : ℝ) ^ n ≤ (Fintype.card A : ℝ) * b ^ n := calc
    _ = ∑ _ ∈ S, (1 / 2 : ℝ) ^ n := by simp [S, Fintype.card_subtype]
    _ ≤ ∑ x ∈ S, w x := sum_le_sum fun x hx => low x (mem_filter.mp hx).2
    _ ≤ ∑ x, w x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hr _
    _ ≤ _ := high
  calc
    _ ≤ ((Fintype.card A : ℝ) * b ^ n) / (1 / 2 : ℝ) ^ n := (le_div_iff₀ (by positivity)).mpr h
    _ = _ := by rw [mul_div_assoc, ← div_pow]; congr 2; unfold b; ring

theorem card_choice (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) (hn : 0 < n) (he : ∀ j i, e j i ≤ M) :
    (Fintype.card (Choice e M) : ℝ) ≤ (((M : ℝ) + 2) ^ (Fintype.card A + 8)) ^ n := by
  have h : (Fintype.card (Choice e M) : ℝ) ≤ Fintype.card A * (4 * ((2 * M : ℕ) + 1 : ℝ)) ^ n := by
    apply count
    intro x hx
    apply hx.trans
    calc
      _ ≤ ∑ _ : Fin n, 2 * M := sum_le_sum fun j _ => by
        have h₁ := he j (.inl x.1)
        have h₂ := he j (.inr ())
        omega
      _ = _ := by simp [mul_comm]
  let t := (M : ℝ) + 2
  have ht : 2 ≤ t := by unfold t; linarith
  have ht' : 1 ≤ t := by linarith
  have h₁ : (Fintype.card A : ℝ) ≤ t ^ Fintype.card A :=
    le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card A)).le)
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht _)
  have h₂ : 4 * ((2 * M : ℕ) + 1 : ℝ) ≤ t ^ 8 := calc
    _ ≤ t * 2 ^ 7 := by dsimp [t]; push_cast; linarith
    _ ≤ t * t ^ 7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) (by linarith)
    _ = _ := by ring
  rw [pow_add, mul_pow]
  refine h.trans (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity))
  exact h₁.trans (le_self_pow₀ (one_le_pow₀ ht') hn.ne')

variable [DecidableEq A] {e : Fin n → A ⊕ Unit → ℕ} {M : ℕ}

def reassigned (v : Choice e M) (j : Fin n) : A → ℕ :=
  Function.update (fun i => e j (.inl i)) v.val.1 (v.val.2 j).val

/-- A common collision site allows the energy of one factor to pay for
another, even with different penalties at the different sites. -/
theorem penalty (B : ℝ) (t : A ⊕ Unit → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) (v : Choice e M) :
    (∑ j, (B + ∑ i, t (.inl i) * (reassigned v j i : ℝ))) ≤
      ∑ j, (B + ∑ i, t i * (e j i : ℝ)) := by
  let a := v.val.1
  let rest j := B + ∑ i ∈ univ.erase a, t (.inl i) * (e j (.inl i) : ℝ)
  have left (j : Fin n) : B + ∑ i, t (.inl i) * (reassigned v j i : ℝ) =
      rest j + t (.inl a) * (v.val.2 j).val := by
    rw [← sum_erase_add _ _ (mem_univ a), ← add_assoc]
    have h : reassigned v j a = (v.val.2 j).val := Function.update_self _ _ _
    rw [h]
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [reassigned, Function.update_of_ne (mem_erase.mp hi).1]
  have right (j : Fin n) :
      rest j + t (.inl a) * ((e j (.inl a) + e j (.inr ()) : ℕ) : ℝ) ≤
        B + ∑ i, t i * (e j i : ℝ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), ← sum_erase_add _ _ (mem_univ a)]
    unfold rest
    have h := mul_le_mul_of_nonneg_right (ht (.inl a)).2 (Nat.cast_nonneg (α := ℝ) (e j (.inr ())))
    push_cast
    linarith
  simp_rw [left]
  refine le_trans ?_ (sum_le_sum (fun j _ => right j))
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by simpa only [sum_add_distrib] using v.property)) (ht _).1)

end OAI.LinearAlgebra.MatrixExponent.Routing.Added
end

/-! # Locating a fusion map at the site of the collision -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Added

open Finset Sphere Spectral

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

/-- A sum ranging over one site's internal states is a local restriction
when the other sites' input coordinates are independent of that state. -/
private theorem local_sum {I : Type} [Fintype I] (U V : Raw F A) (i : A)
    (c : V.leg i → I → F) (f : ∀ j, V.leg j → I → U.leg j)
    (hi : ∀ j ≠ i, ∀ x a b, f j x a = f j x b)
    (he : ∀ x, V.coeff x = ∑ a, c (x i) a * U.coeff (fun j => f j (x j) a)) :
    U.Restricts V := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact (Raw.Restricts.zero U).trans ((Raw.zero_restricts_iff _).mpr (by simp [he]))
  | inr h =>
    let b := Classical.arbitrary I
    let L (j : A) : V.leg j → U.leg j → F :=
      Function.update (fun j x y => if y = f j x b then (1 : F) else 0) i
        (fun x y => ∑ a, if y = f i x a then c x a else 0) j
    refine ⟨L, fun x => ?_⟩
    have cent (t : U.term) :
        (∑ y, L i (x i) y * U.factor t i y) = ∑ a, c (x i) a * U.factor t i (f i (x i) a) := by
      simp only [L, Function.update_self, sum_mul]
      rw [sum_comm]
      simp [ite_mul]
    have tail (t : U.term) (a : I) :
        (∏ j ∈ univ.erase i, ∑ y, L j (x j) y * U.factor t j y) =
          ∏ j ∈ univ.erase i, U.factor t j (f j (x j) a) := by
      apply prod_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      simp [L, hn, ite_mul, hi j hn (x j) b a]
    rw [he]
    simp only [Raw.coeff, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← mul_prod_erase _ _ (mem_univ i), cent, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [tail t a, ← mul_prod_erase _ _ (mem_univ i), mul_assoc]

theorem place_term (z : A → F) (e : A ⊕ Unit → ℕ) (i : A) (g : ℕ) :
    Tensor.place (Sum.elim id (fun _ => i))
        (Tensor.ofRaw (Raw.ofTable (fun j => Level 1 (e j)) (term z e i g))) ≤
      sphereTensor z (Function.update (fun j => e (.inl j)) i g) := by
  classical
  let loc : A ⊕ Unit → A := Sum.elim id (fun _ => i)
  let e' := Function.update (fun j => e (.inl j)) i g
  let U := Raw.ofTable (fun j => Level 1 (e' j)) (sphereForm z e')
  let V := (Raw.ofTable (fun j => Level 1 (e j)) (term z e i g)).group loc
  let fromOld (j : A) (x : V.leg j) : Level 1 (e (.inl j)) := x ⟨.inl j, rfl⟩
  let fromNew (x : V.leg i) : Level 1 (e (.inr ())) := x ⟨.inr (), rfl⟩
  let c (x : V.leg i) (w : Level 1 g) :=
    fusion F (fromOld i x).val.val (fromNew x).val.val w.val.val
  let f (j : A) (x : V.leg j) (w : Level 1 g) : Level 1 (e' j) :=
    ⟨if j = i then w.val else (fromOld j x).val, by
      by_cases h : j = i
      · subst j; simpa [e'] using w.2
      · simpa [h, e'] using (fromOld j x).2⟩
  change U.Restricts V
  apply local_sum U V i c f
  · intro j hj x a b
    exact Subtype.ext (by simp [f, hj])
  · intro x
    unfold V U
    erw [Raw.coeff_group, Raw.coeff_ofTable]
    unfold term
    apply sum_congr rfl
    intro y _
    erw [Raw.coeff_ofTable]
    congr 2
    funext j
    exact Subtype.ext (Insertion.changeAt_val i (fun l => fromOld l (x l)) y j)

end OAI.LinearAlgebra.MatrixExponent.Routing.Added
end

/-!
# Principal parts of a product of sphere forms

All factors use one moving position. Nonpositive total Laurent order
at one pole implies an additive bound on the sum of fused energies.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Added

open Finset Polynomial Sphere Sphere.Motion
open scoped Classical
variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

private def word (z : A → F) (i : A) {e : A ⊕ Unit → ℕ} (x : States 1 e) :=
  triple (Insertion.mark z i) (x (.inl i)).val.val (x (.inr ())).val.val
    (Insertion.rest z i (fun j => x (.inl j)))

private def bound (e : A ⊕ Unit → ℕ) := ((∑ i, e (.inl i)) + e (.inr ())) / 2

omit [Field F] in
private theorem weight_word (z : A → F) (i : A) {e : A ⊕ Unit → ℕ} (x : States 1 e) :
    weight (word z i x) / 2 = bound e := by
  rw [word, weight_triple, (x (.inl i)).property, (x (.inr ())).property, Insertion.weight_rest]
  unfold bound
  have := Finset.sum_erase_add univ (fun j => e (.inl j)) (mem_univ i)
  omega

private theorem value_word (z : A → F) (i : A) (e : A ⊕ Unit → ℕ) :
    ∃ c : F, ∀ s x, sphereForm (Sum.elim z (fun _ => s)) e x =
      c * wick fieldKernel ((word z i x).map (atPoint s)) := by
  obtain ⟨b, m, rfl⟩ : ∃ b m, e = Insertion.energy b m := by
    refine ⟨fun i => e (.inl i), e (.inr ()), funext ?_⟩
    rintro (j|⟨⟩) <;> rfl
  obtain ⟨c, _, hc⟩ := Insertion.order_added z i b m
  refine ⟨c, fun s x => ?_⟩
  have he : Insertion.add (e := b) (g := m) (fun j => x (.inl j)) (x (.inr ())) = x := by
    funext j
    rcases j with j|⟨⟩ <;> rfl
  have h := hc s (fun j => x (.inl j)) (x (.inr ()))
  rw [he] at h
  exact h

private def level (e : A ⊕ Unit → ℕ) (i : A) (u : ℕ) : ℤ :=
  e (.inl i) + e (.inr ()) + 2 * ((u : ℤ) - bound e)

private theorem jet_term (z : A → F) (hz : Function.Injective z) (i : A)
    (e : A ⊕ Unit → ℕ) (u : ℕ) :
    let g := level e i u
    let Z := Insertion.marks z
    ∃ c : F, ∀ x : States 1 e,
      jet (z i) (poles (Z.erase (z i)) (fun _ => bound e)) u (numerator Z (word z i x)) =
        if g < 0 then 0 else c * term z e i g.toNat x := by
  intro g Z
  obtain ⟨c, hc, hf⟩ := Insertion.order_base z i (Function.update (fun j => e (.inl j)) i g.toNat)
  refine ⟨c⁻¹, fun x => ?_⟩
  have h := coeff_fusion (Insertion.mark z i) (x (.inl i)).val.val (x (.inr ())).val.val
    (Insertion.rest z i (fun j => x (.inl j))) (Insertion.rest_avoids z hz i _) ((u : ℤ) - bound e)
  dsimp only at h
  rw [(x (.inl i)).property, (x (.inr ())).property] at h
  change (laurent (z i) (numerator Z (word z i x)) (denominatorPoly Z (word z i x))).coeff _ =
    if g < 0 then 0 else _ at h
  rw [denominatorPoly, weight_word, poles_split _ (show z i ∈ Z from (Insertion.mark z i).property),
    coeff_laurent _ _ _ _ (poles_eval _ (notMem_erase _ _))] at h
  rw [h]
  split_ifs
  · rfl
  unfold term
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  erw [hf, Insertion.changeAt_val, if_pos rfl, Insertion.rest_changeAt]
  unfold outcome
  rw [mul_left_comm, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]
  rfl

variable {n : ℕ}

omit [DecidableEq A] in
private theorem choose_levels (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) (he : ∀ j i, e j i ≤ M)
    (i : A) (v : Fin n → ℕ) (hv : (∑ j, v j) ≤ ∑ j, bound (e j))
    (h : ∀ j, 0 ≤ level (e j) i (v j)) :
    ∃ y : Choice e M, y.val.1 = i ∧ ∀ j, (y.val.2 j).val = (level (e j) i (v j)).toNat := by
  let g j := (level (e j) i (v j)).toNat
  let k j := e j (.inl i) + e j (.inr ())
  have eqn (j) : (g j : ℤ) = k j + 2 * ((v j : ℤ) - bound (e j)) := by
    dsimp only [g]
    rw [Int.toNat_of_nonneg (h j)]
    simp only [k, level, Nat.cast_add]
  have lim : (∑ j, g j) ≤ ∑ j, k j := by
    have hh : (∑ j, (g j : ℤ)) ≤ ∑ j, (k j : ℤ) := by
      simp only [eqn, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← Nat.cast_sum]
      omega
    exact_mod_cast hh
  have total : (∑ j, k j) ≤ 2 * n * M := calc
    _ ≤ ∑ _ : Fin n, (M + M) := sum_le_sum fun j _ => Nat.add_le_add (he j _) (he j _)
    _ = _ := by simp; ring
  have each (j) : g j ≤ 2 * n * M :=
    (single_le_sum (fun i _ => Nat.zero_le (g i)) (mem_univ j)).trans (lim.trans total)
  exact ⟨⟨(i, fun j => ⟨g j, Nat.lt_succ_of_le (each j)⟩), lim⟩, rfl, fun _ => rfl⟩

/-- Expand a product at one common moving position, with coefficients
independent of all basis states. -/
theorem principal [Nonempty A] (z : A → F) (hz : Function.Injective z) (s : F) (hs : s ∉ Set.range z)
    (e : Fin n → A ⊕ Unit → ℕ) (M : ℕ) (he : ∀ j i, e j i ≤ M) :
    ∃ coeff : Choice e M → F, ∀ x : (j : Fin n) → States 1 (e j),
      (∏ j, sphereForm (Sum.elim z (fun _ => s)) (e j) (x j)) =
        ∑ v, coeff v * ∏ j, term z (e j) v.val.1 (v.val.2 j).val (x j) := by
  let Z := Insertion.marks z
  have hs' : s ∉ Z := by simpa [Z, Insertion.marks, Set.mem_range] using hs
  let i₀ : A := Classical.arbitrary A
  choose P hP using fun j => Insertion.order_polynomial z (e j)
  choose t ht hp using hP
  have pn (j i x) : P j x = C (t j i) * numerator Z (word z i x) := hp j i x
  let X := (j : Fin n) → States 1 (e j)
  let val (v : Choice e M) (x : X) := ∏ j, term z (e j) v.val.1 (v.val.2 j).val (x j)
  let W := Submodule.span F (Set.range val)
  have mem : (fun x : X => ∏ j, (P j (x j)).eval s / (poles Z (fun _ => bound (e j))).eval s) ∈ W := by
    apply product_mem W Z ⟨_, (Insertion.mark z i₀).property⟩
    · intro j x
      rw [pn j i₀, natDegree_C_mul (ht j i₀)]
      rw [← weight_word z i₀ (x j)]
      simpa [denominatorPoly, degree_poles] using degree_numerator Z (word z i₀ (x j))
    intro y hy u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    choose b hb using fun j => jet_term z hz i (e j) (u j)
    let Q j := poles (Z.erase (z i)) (fun _ => bound (e j))
    have key (j) (x : X) : jet (z i) (Q j) (u j) (P j (x j)) =
        if level (e j) i (u j) < 0 then 0
        else t j i * b j * term z (e j) i (level (e j) i (u j)).toNat (x j) := by
      rw [pn j i, ← Polynomial.smul_eq_C_mul, map_smul, hb j (x j)]
      simp only [smul_eq_mul, mul_ite, mul_zero, mul_assoc]
    change (fun x : X => ∏ j, jet (z i) (Q j) (u j) (P j (x j))) ∈ W
    by_cases pos : ∀ j, 0 ≤ level (e j) i (u j)
    · obtain ⟨v, hv, hv'⟩ := choose_levels e M he i u hu pos
      have hval : val v ∈ W := Submodule.subset_span ⟨v, rfl⟩
      convert W.smul_mem (∏ j, t j i * b j) hval using 1
      funext x
      simp only [key, not_lt.mpr (pos _), ite_false, Pi.smul_apply, smul_eq_mul, val, hv, hv',
        prod_mul_distrib]
    · push Not at pos
      obtain ⟨j, hj⟩ := pos
      convert W.zero_mem using 1
      funext x
      exact prod_eq_zero (mem_univ j) (by rw [key, if_pos hj])
  choose c hc using fun j => value_word z i₀ (e j)
  have target : (fun x : X => ∏ j, sphereForm (Sum.elim z (fun _ => s)) (e j) (x j)) ∈ W := by
    convert W.smul_mem (∏ j, c j / t j i₀) mem using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [hc j s (x j), ← eval_sphere Z _ s hs', pn j i₀, eval_mul, eval_C, denominatorPoly, weight_word]
    rw [mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (ht j i₀)]
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp target
  refine ⟨k, fun x => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, val] using (congrFun hk x).symm

end OAI.LinearAlgebra.MatrixExponent.Routing.Added
end

/-!
# Closing a product of spheres at a shared insertion

Expand the product in nonpositive Laurent orders at one of the original
marks. For each term, any closed restriction costs at most the product
with updated energies at that single site. The number of terms costs
only a polynomial factor per sphere.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Spectral Finset

namespace Added

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

private theorem price_product (f : Tensor F A →+* ℝ) (hf : Monotone f) (z : A → F)
    (B : ℝ) (t : A ⊕ Unit → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ()))
    (hbase : ∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ)))
    (s : F) (M : ℕ) (e : Fin n → A ⊕ Unit → ℕ) (hn : 0 < n) (he : ∀ j i, e j i ≤ M)
    (T : Tensor F A)
    (hT : Tensor.pad Unit T ≤ ∏ j, sphereTensor (Sum.elim z (fun _ => s)) (e j))
    (c : Choice e M → F)
    (hc : ∀ x : (j : Fin n) → States 1 (e j),
      (∏ j, sphereForm (Sum.elim z (fun _ => s)) (e j) (x j)) =
        ∑ v, c v * ∏ j, term z (e j) v.val.1 (v.val.2 j).val (x j)) :
    f T ≤ ∏ j, (((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e j i : ℝ))) := by
  classical
  let J := Choice e M
  let X (j : Fin n) i := Level 1 (e j i)
  let U (v : J) (j : Fin n) :=
    Tensor.ofRaw (Raw.ofTable (X j) (term z (e j) v.val.1 (v.val.2 j).val))
  let loc (v : J) : A ⊕ Unit → A := Sum.elim id (fun _ => v.val.1)
  have hp : Tensor.pad Unit T ≤ ∑ v, ∏ j, U v j :=
    hT.trans (Tensor.product_span_le X _ _ c hc)
  have bound := Tensor.padded_sum_le (fun v => ∏ j, U v j) (fun v => v.val.1) T hp
  let E := Real.exp (∑ j, (B + ∑ i, t i * (e j i : ℝ)))
  have each (v : J) : f (Tensor.place (loc v) (∏ j, U v j)) ≤ E := by
    have hs : Function.Surjective (loc v) := fun i => ⟨.inl i, rfl⟩
    rw [Tensor.place_eq_group _ hs, map_prod, map_prod]
    calc
      _ ≤ ∏ j, Real.exp (B + ∑ i, t (.inl i) * (reassigned v j i : ℝ)) := by
        apply Finset.prod_le_prod
        · intro j _
          rw [← map_zero f]
          exact hf (Tensor.zero_le _)
        · intro j _
          rw [← Tensor.place_eq_group]
          exact (hf (place_term z (e j) _ _)).trans (hbase _)
      _ ≤ E := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (penalty B t ht v)
  calc
    f T ≤ ∑ v, f (Tensor.place (loc v) (∏ j, U v j)) := by rw [← map_sum]; exact hf bound
    _ ≤ (Fintype.card J : ℝ) * E := by
      simpa using sum_le_sum (s := univ) (fun v _ => each v)
    _ ≤ (((M : ℝ) + 2) ^ (Fintype.card A + 8)) ^ n * E :=
      mul_le_mul_of_nonneg_right (card_choice e M hn he) (Real.exp_pos _).le
    _ = _ := by simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, E, Real.exp_sum]

end Added

/-- Joint closure of an arbitrary list of sphere forms at one shared
parameter. The polynomial surcharge depends only on the old site count
and the maximum incident energy. -/
theorem bounded_forms (F : Type) [Field F] : BoundedForms F := by
  intro A _ _ _ f hf z hz B t ht hbase s hs M w hw T hT
  by_cases hempty : w = []
  · subst w
    simp only [List.map_nil, List.prod_nil] at hT ⊢
    rw [← (Tensor.padding Unit).one] at hT
    rw [← map_one f]
    exact hf (((Tensor.padding Unit).le_iff _ _).mp hT)
  have hn := List.length_pos_of_ne_nil hempty
  have he : ∀ j i, w.get j i ≤ M := fun j => hw _ (w.get_mem j)
  obtain ⟨c, hc⟩ := Added.principal z hz s hs w.get M he
  rw [← List.ofFn_get w, List.map_ofFn] at hT ⊢
  erw [List.prod_ofFn] at hT ⊢
  exact Added.price_product f hf z B t ht hbase s M w.get hn he T hT c hc

end OAI.LinearAlgebra.MatrixExponent.Routing
end


