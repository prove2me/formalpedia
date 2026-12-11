-- Prove2me | Definitions.hex_ac.hex_f8.Def_SQChunk065f2
-- name    : SQChunk065f2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:05:27.675359+00:00
-- url     : https://prove2.me/theorems/acf87452-a2a0-595d-ac48-286e06cd5b6a
-- title:
--   SQChunk065f2
-- statement:
--   SQChunk065f2 is a chunk in the square_exponent development, following the published SQChunk065f1 chunk. It continues the Sphere Surface Ledger argument, importing only that published predecessor chunk.

import Definitions.hex_b2.hex_a7.Def_SQChunk065f1

set_option autoImplicit false

/-! # Lifting a seam crossing from modes to insertion tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T X E : Type} [Field F] {r t : ℕ}

def lead (z : F) (a : Wedge r) (f : Test F r t) : Test F r t :=
  fun l m => f (modes z a ++ l) m

/-- The newly created ordinary wire carries a basis state of the
mover's private leg. -/
def residue (u : Station F r t T X) (label : T) (z : F) : Station F r t T (X × Level t u.b) where
  pos := z
  a := 0
  b := u.b
  label := label
  table x _ y := if x.2 = y then 1 else 0

/-- Preserve the mover's ordinary wires and add the new private wire.
Project the transformed state to its selected energy. -/
def transfer (u : Station F r t T X) (label : T) (z : F) (S : Lower F r) (n : ℕ) :
    Station F r t T (X × Level t u.b) where
  pos := z
  a := n
  b := 0
  label := label
  table x i _ := ∑ a, u.table x.1 a x.2 * S (Finsupp.single a.val 1) i.val

private theorem front_residue (P : ℕ) (u : Station F r t T X) (k : T) (z : F)
    (x : X) (y : Level t u.b) (f : Test F r t) (a b) :
    frontOne P (x, y) (residue u k z) f a b = f a (modes z y.val ++ b) := by
  unfold frontOne residue
  rw [Fintype.sum_unique]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rfl

private theorem front_transfer (P : ℕ) (u : Station F r t T X) (k : T) (z : F)
    (S : Lower F r) (n : ℕ) (x : X) (y : Level t u.b) (f : Test F r t) (a b) :
    frontOne P (x, y) (transfer u k z S n) f a b =
      ∑ i : Level r n, (∑ j, u.table x j y * S (Finsupp.single j.val 1) i.val) *
        f (modes (z ^ P) i.val ++ a) b := by
  unfold frontOne transfer
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique]
  rfl

private theorem lift_basis {I A Y Z : Type} {D G : I → Type} [Fintype I] [Fintype A]
    [Fintype Y] [Fintype Z] [∀ i, Fintype (D i)] [∀ i, Fintype (G i)]
    (k : I → F) (K : A → Y → Z → F) (L : A → F) (N : ∀ i, D i → Z → F)
    (M : ∀ i, Y → G i → F) (O : ∀ i, D i → G i → F) (W : Y → Z → F) (H : F)
    (h : ∀ y z, (∑ a, K a y z * L a) =
      ∑ i, k i * ∑ d, N i d z * ∑ g, M i y g * O i d g) :
    (∑ a, (∑ y, ∑ z, W y z * K a y z) * (L a * H)) =
      ∑ i, k i * ∑ z, ∑ d, N i d z * ∑ g, (∑ y, W y z * M i y g) * (O i d g * H) := by
  have e : (∑ a, (∑ y, ∑ z, W y z * K a y z) * (L a * H)) =
      ∑ y, ∑ z, (W y z * H) * (∑ a, K a y z * L a) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun a _ => by ring
  rw [e, sum_comm]
  simp only [h, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun y _ => by ring

/-- Local data for a Laurent coefficient crossing a specified seam. -/
structure Passage (P : ℕ) (u : Station F r t T X) where
  z : F
  y : F
  A : Finset F
  B : Finset F
  C : Finset F
  U : Finset F
  V : Finset F
  root : V → F
  hroot : ∀ i, (root i) ^ P = i.val
  hz : z ^ P ∈ A
  hy : y ^ P ∈ C
  hb : z ∉ B
  hu : u.pos ^ P ∉ A
  hu' : u.pos ∉ B
  hU : Disjoint U B
  hV : Disjoint V C
  e : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  sizeU : B.card * ((u.b + b) / 2) < U.card
  sizeV : C.card * ((e + u.a + c) / 2) < V.card
  H : ℕ
  j : ℤ
  low : (P * u.a + u.b + 2 * P * H : ℕ) ≤ -j

namespace Passage
variable {P : ℕ} {u : Station F r t T X} (s : Passage P u)

abbrev Branch := Hop P ((s.e + u.a + s.a) / 2) s.e u.a s.j s.U s.V

def leaves (k : T) (i : s.Branch) := residue u k i.2.1.val

def arrives (k : T) (S : Lower F r) (i : s.Branch) :=
  transfer u k (s.root i.2.2.2) S i.2.2.1

def coeff : Test F r t := coefficient P s.A s.B s.z s.j

theorem energy_step (k k' : T) (S : Lower F r) (i : s.Branch) :
    energyOf P (s.leaves k i) + energyOf P (s.arrives k' S i) ≤ energyOf P u ∧
      P * i.height + (energyOf P u + 2 * P * s.H) ≤ P * s.e := by
  refine ⟨?_, Hop.drop i s.low⟩
  have h : i.2.2.1.val ≤ u.a := Nat.le_of_lt_succ i.2.2.1.isLt
  have := Nat.mul_le_mul_left P h
  simp only [energyOf, leaves, residue, arrives, transfer, mul_zero, zero_add, add_zero]
  omega

/-- The coefficients use only the local energies and positions. -/
def weights (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) : s.Branch → F := by
  subst P
  exact (hop_basis (r := r) (t := t) p l s.A s.B s.C s.U s.V s.z s.y u.pos
    s.hz s.hy s.hb s.hu s.hu' s.hU s.hV s.e u.a u.b s.H s.a s.b s.c s.sizeU s.sizeV s.j s.low).choose

theorem advance (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (k k' : T) :
    let S := lowering F r
    let f := s.weights p l hP
      ∀ x : X, ∀ (a : List (Site F r)) (b : List (Site F t))
        (c : List (Site F r)) (d : List (Site F t)),
        (∀ i ∈ a, i.1 ∈ s.A.erase (s.z ^ P)) → (∀ i ∈ b, i.1 ∈ s.B) →
        (∀ i ∈ c, i.1 ∈ s.C.erase (s.y ^ P)) → weight a = s.a → weight b = s.b → weight c = s.c →
        (∑ h : Level r s.e,
          frontOne P x u (lead (s.z ^ P) h.val s.coeff) a b * lead (s.y ^ P) h.val forms c d) =
          ∑ i : s.Branch, f i * ∑ y : Level t u.b, ∑ h : Level r i.height,
            frontOne P (x, y) (s.leaves k i) (lead (s.z ^ P) h.val forms) a b *
            frontOne P (x, y) (s.arrives k' S i) (lead (s.y ^ P) h.val forms) c d := by
  subst P
  intro S f
  have h := (hop_basis (r := r) (t := t) p l s.A s.B s.C s.U s.V s.z s.y u.pos
    s.hz s.hy s.hb s.hu s.hu' s.hU s.hV s.e u.a u.b s.H s.a s.b s.c s.sizeU s.sizeV s.j s.low).choose_spec
  intro x a b c d ha hb hc ea eb ec
  have eqn := lift_basis f
    (fun (v : Level r s.e) (x : Level r u.a) (y : Level t u.b) =>
      s.coeff (modes (s.z ^ (p ^ l)) v.val ++ modes (u.pos ^ (p ^ l)) x.val ++ a) (modes u.pos y.val ++ b))
    (fun v => wick fieldKernel (modes (s.y ^ (p ^ l)) v.val ++ c))
    (fun i (v : Level r i.height) y =>
      forms (modes (s.z ^ (p ^ l)) v.val ++ a) (modes i.2.1.val y.val ++ b))
    (fun i x (y : Level r i.2.2.1) => S (Finsupp.single x.val 1) y.val)
    (fun i v y => wick fieldKernel (modes (s.y ^ (p ^ l)) v.val ++ modes i.2.2.2.val y.val ++ c))
    (u.table x) (wick fieldKernel d) (fun x y => h x y a b c ha hb hc ea eb ec)
  simp only [leaves, arrives, front_residue, front_transfer, s.hroot, lead]
  simpa only [frontOne, lead, forms, List.append_assoc] using eqn

end Passage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Accounting -/

/-! # A crossing in two adjacent cells -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T X Y E : Type} [Field F] {r t P : ℕ}

theorem Cell.test_mul_left (P : ℕ) (x : X) (c : Cell F r t T E X) (h : E → Wedge r)
    (k : F) (f : Test F r t) :
    c.test P x h (fun a b => k * f a b) = k * c.test P x h f :=
  batch_mul_left _ _ _ _ _

theorem Cell.test_mul_right (P : ℕ) (x : X) (c : Cell F r t T E X) (h : E → Wedge r)
    (k : F) (f : Test F r t) :
    c.test P x h (fun a b => f a b * k) = c.test P x h f * k :=
  batch_mul_right _ _ _ _ _

def Unused (i : E) (l : List (E × F)) : Prop := ∀ j ∈ l, j.1 ≠ i

theorem ends_update (i : E) (h : E → Wedge r) (v : Wedge r) (l : List (E × F)) (he : Unused i l) :
    ends P (Function.update h i v) l = ends P h l := by
  apply List.flatMap_congr
  intro j hj
  rw [Function.update_of_ne (he j hj)]

theorem Cell.eval_update (c : Cell F r t T E X) (x : X) (i : E) (h : E → Wedge r)
    (v : Wedge r) (he : Unused i c.ports) :
    c.eval P x (Function.update h i v) = c.eval P x h := by
  simp only [Cell.eval, ends_update _ _ _ _ he]

/-- A cell with one designated seam temporarily removed. -/
structure Socket (F : Type) (r t : ℕ) (T E X : Type) where
  before : List (E × F)
  after : List (E × F)
  stations : List (Station F r t T X)

namespace Socket

variable (v : Socket F r t T E X)

def base : Cell F r t T E X := ⟨v.before ++ v.after, v.stations⟩
def plug (i : E) (z : F) : Cell F r t T E X := ⟨v.before ++ (i, z) :: v.after, v.stations⟩

def sign (d : E → ℕ) (e m : ℕ) : F :=
  (-1) ^ ((m + sumA v.stations + portWeight d v.before) * e)

theorem plugged {e : ℕ} (x : X) (d : E → ℕ) (i : E) (z : F) (h : E → Wedge r)
    (hh : ∀ j, j ≠ i → energy (h j).val = d j) (hi : Unused i v.base.ports)
    (a : Level r e) (f : Test F r t) (hf : Signed f) :
    (v.plug i z).test P x (Function.update h i a.val) f =
      v.sign d e 0 * v.base.test P x h (lead (z ^ P) a.val f) := by
  change Unused i (v.before ++ v.after) at hi
  have hpre : Unused i v.before := fun j hj => hi j (List.mem_append_left _ hj)
  have eq := port_front P x v.stations (Function.update h i a.val) v.before v.after (i, z) f hf
  rw [ends_update _ _ _ _ hpre, ends_update _ _ _ _ hi, Function.update_self,
    a.property, weight_ends P d h v.before (fun j hj => hh _ (hpre j hj))] at eq
  simpa only [plug, sign, base, Cell.test, lead, zero_add, List.append_assoc] using eq

theorem plugged_insert {e : ℕ} (x : Y) (π : Y → X) (u : Station F r t T Y)
    (d : E → ℕ) (i : E) (z : F) (h : E → Wedge r)
    (hh : ∀ j, j ≠ i → energy (h j).val = d j) (hi : Unused i v.base.ports)
    (a : Level r e) (f : Test F r t) (hf : Signed f) :
    (((v.plug i z).pull π id).insert u).test P x (Function.update h i a.val) f =
      v.sign d e u.a * v.base.test P (π x) h (frontOne P x u (lead (z ^ P) a.val f)) := by
  let w : Socket F r t T E Y := ⟨v.before, v.after, u :: v.stations.map (Station.pull · π id)⟩
  have eq := w.plugged x d i z h hh hi a f hf (P := P)
  have es : w.sign d e 0 = v.sign d e u.a := by simp [sign, w, sumA, Station.pull, Function.comp_def]
  have eb : w.base = (v.base.pull π id).insert u := rfl
  rw [es, eb, Cell.test_insert, Cell.test_pull] at eq
  exact eq

end Socket
namespace Passage

variable {u : Station F r t T X} (s : Passage P u)
variable (v w : Cell F r t T E X) (d : E → ℕ)

structure Fits : Prop where
  near : v.Fixed P (s.A.erase (s.z ^ P)) s.B
  far : ∃ D, w.Fixed P (s.C.erase (s.y ^ P)) D
  a : v.bigA d = s.a
  b : sumB v.stations = s.b
  c : w.bigA d = s.c

private theorem advance_cells (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hs : s.Fits v w d)
    (k k' : T) :
    let S := lowering F r
    let f := s.weights p l hP
    ∀ (x : X) (h : E → Wedge r),
      (∀ j ∈ v.ports, energy (h j.1).val = d j.1) → (∀ j ∈ w.ports, energy (h j.1).val = d j.1) →
      (∑ b : Level r s.e, v.test P x h (frontOne P x u (lead (s.z ^ P) b.val s.coeff)) *
        w.test P x h (lead (s.y ^ P) b.val forms)) =
        ∑ i : s.Branch, f i * ∑ y : Level t u.b, ∑ b : Level r i.height,
          v.test P x h (frontOne P (x, y) (s.leaves k i) (lead (s.z ^ P) b.val forms)) *
          w.test P x h (frontOne P (x, y) (s.arrives k' S i) (lead (s.y ^ P) b.val forms)) := by
  intro S f
  have hf := s.advance p l hP k k'
  obtain ⟨D, hD⟩ := hs.far
  intro x h hv hw
  have e := v.test_congr P x d h hv hs.near (fun a b ha hb wa wb =>
    w.test_congr P x d h hw hD (fun c d hc _ wc _ =>
      hf x a b c d ha hb hc (wa.trans hs.a) (wb.trans hs.b) (wc.trans hs.c)))
  simpa only [Cell.test_sum, Cell.test_mul_left, Cell.test_mul_right] using e

variable (L R : Socket F r t T E X) (j : E)

def left (k : T) (i : s.Branch) :=
  ((L.plug j s.z).pull Prod.fst id).insert (s.leaves k i)

def right (k : T) (S : Lower F r) (i : s.Branch) :=
  ((R.plug j s.y).pull Prod.fst id).insert (s.arrives k S i)

def signed (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (i : s.Branch) : F :=
  L.sign d s.e u.a * R.sign d s.e 0 * s.weights p l hP i /
    (L.sign d i.height 0 * R.sign d i.height i.2.2.1.val)

/-- Both endpoints keep their original seam order. The signs are
absorbed into the scalar weight of the branch. -/
theorem crossing (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hs : s.Fits L.base R.base d)
    (hl : Unused j L.base.ports) (hr : Unused j R.base.ports) (k k' : T) :
    let S := lowering F r
    let f := s.signed d L R p l hP
    ∀ (x : X) (h : E → Wedge r),
      (∀ i, i ≠ j → energy (h i).val = d i) →
      (∑ a : Level r s.e,
        ((L.plug j s.z).insert u).test P x (Function.update h j a.val) s.coeff *
          (R.plug j s.y).eval P x (Function.update h j a.val)) =
        ∑ i : s.Branch, f i * ∑ y : Level t u.b, ∑ a : Level r i.height,
          (s.left L j k i).eval P (x, y) (Function.update h j a.val) *
          (s.right R j k' S i).eval P (x, y) (Function.update h j a.val) := by
  intro S coeff
  let f := s.weights p l hP
  have hf := s.advance_cells L.base R.base d p l hP hs k k'
  let c := L.sign d s.e u.a * R.sign d s.e 0
  let b (i : s.Branch) := L.sign d i.height (s.leaves k i).a * R.sign d i.height (s.arrives k' S i).a
  have hb (i) : b i ≠ 0 := by simp [b, Socket.sign]
  intro x h he
  rw [show coeff = (fun i => c * f i / b i) from rfl]
  have a (v : Level r s.e) :
      ((L.plug j s.z).insert u).test P x (Function.update h j v.val) s.coeff *
          (R.plug j s.y).eval P x (Function.update h j v.val) = c *
        (L.base.test P x h (frontOne P x u (lead (s.z ^ P) v.val s.coeff)) *
          R.base.test P x h (lead (s.y ^ P) v.val forms)) := by
    have hx := L.plugged_insert x id u d j s.z h he hl v s.coeff (coefficient_signed _ _ _ _ _) (P := P)
    rw [Cell.pull_id] at hx
    have hy := R.plugged x d j s.y h he hr v forms forms_signed (P := P)
    change _ * (R.plug j s.y).test P x _ forms = _
    rw [hx, hy, mul_mul_mul_comm]
    rfl
  have b' (i : s.Branch) (y : Level t u.b) (v : Level r i.height) :
      (s.left L j k i).eval P (x, y) (Function.update h j v.val) *
          (s.right R j k' S i).eval P (x, y) (Function.update h j v.val) = b i *
        (L.base.test P x h (frontOne P (x, y) (s.leaves k i) (lead (s.z ^ P) v.val forms)) *
          R.base.test P x h (frontOne P (x, y) (s.arrives k' S i) (lead (s.y ^ P) v.val forms))) := by
    have hx := L.plugged_insert (x, y) Prod.fst (s.leaves k i) d j s.z h he hl v forms forms_signed (P := P)
    have hy := R.plugged_insert (x, y) Prod.fst (s.arrives k' S i) d j s.y h he hr v forms forms_signed (P := P)
    change (s.left L j k i).test P (x, y) _ forms * (s.right R j k' S i).test P (x, y) _ forms = _
    rw [left, right, hx, hy, mul_mul_mul_comm]
  simp only [a, b', ← mul_sum]
  rw [hf x h (fun i hi => he _ (hl i hi)) (fun i hi => he _ (hr i hi)), mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (hb i)]

end Passage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Exact local transformations inside a closed sewn surface -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function Motion
open scoped Classical

structure Scene (F : Type) (r t : ℕ) (T V E X : Type) where
  cell : V → Cell F r t T E X
  level : E → ℕ

variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P : ℕ}

namespace Scene

variable (C : Scene F r t T V E X)

def value (P : ℕ) (x : X) : F := eval P C.cell C.level x

def observe (P : ℕ) (v : V) (f : Test F r t) (x : X) : F :=
  contractGraph (update (fun i => (C.cell i).eval P x) v (fun h => (C.cell v).test P x h f)) C.level

def put (v : V) (c : Cell F r t T E X) : Scene F r t T V E X := ⟨update C.cell v c, C.level⟩

theorem observe_forms (v : V) (x : X) : C.observe P v forms x = C.value P x := by
  unfold observe
  change contractGraph (update _ _ ((C.cell v).eval P x)) _ = _
  rw [update_eq_self]
  rfl

/-- Change the local contraction while leaving all shared levels fixed. -/
theorem replace {I : Type} [Fintype I] (v : V) (f : Test F r t)
    (w : I → F) (c : I → Cell F r t T E X) (g : I → Test F r t)
    (h : ∀ (x : X) (a : E → Wedge r), (∀ e, energy (a e).val = C.level e) →
      (C.cell v).test P x a f = ∑ i, w i * (c i).test P x a (g i)) (x : X) :
    C.observe P v f x = ∑ i, w i * (C.put v (c i)).observe P v (g i) x := by
  unfold observe
  rw [contractGraph_replace _ _ v w (fun i a => (c i).test P x a (g i)) (by simpa using h x)]
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  unfold put
  simp only [update_self, update_idem]
  congr 1
  funext y
  by_cases hy : y = v
  · subst y; simp
  · simp [hy]

/-- Interpolate a cell simultaneously for all exterior assignments. -/
theorem reconstruct (p l : ℕ) [ExpChar F p] (v : V)
    (S B seams : Finset F) (hB : B ⊆ S) (hs : seams ⊆ S) (collector : F)
    (hc : collector ∈ S) (hc' : collector ∉ seams) (g L : ℕ) (hg : seams.card ≤ g)
    (z : F) (hz : z ∉ S) (st : ∀ a ∈ (C.cell v).stations, a.pos = z ∨ a.pos ∈ B)
    (pt : ∀ i ∈ (C.cell v).ports, i.2 ∈ S) :
    let P := p ^ l
    let D := poleOrder P ((C.cell v).orderA C.level) (C.cell v).orderB B
    ∃ w : (Σ y : S, Fin (orders seams collector D g L y.val)) → F, ∀ x,
      C.value P x = ∑ j, w j * C.observe P v
        (coefficient P (powered P S) B j.1.val ((j.2.val : ℤ) - D j.1.val)) x := by
  intro P D
  obtain ⟨w, hw⟩ := reconstruct_cells (r := r) (t := t) p l ((C.cell v).orderA C.level)
    (C.cell v).orderB S B seams hB hs collector hc hc' g L hg z hz
  refine ⟨w, fun x => ?_⟩
  exact contractGraph_replace _ _ v w _ (fun h hh => hw _ _ rfl rfl st pt x h (fun j _ => hh _))

/-- Rotate two blocks of stations into position for fusion. -/
theorem rotate (v : V) (f : Test F r t) (hf : Signed f)
    (a b c : List (Station F r t T X)) (h : (C.cell v).stations = a ++ b ++ c) (x : X) :
    C.observe P v f x = (-1 : F) ^ (sumA a * sumA b + sumB a * sumB b) *
      (C.put v ⟨(C.cell v).ports, b ++ a ++ c⟩).observe P v f x := by
  have e := C.replace (P := P) v f (fun _ : Unit => (-1 : F) ^ (sumA a * sumA b + sumB a * sumB b))
    (fun _ => ⟨(C.cell v).ports, b ++ a ++ c⟩) (fun _ => f) (by
      intro x h' _
      rw [Fintype.sum_unique, show C.cell v = ⟨(C.cell v).ports, a ++ b ++ c⟩ by rw [← h]]
      exact Surface.rotate P x a b c _ _ _ hf) x
  simpa using e

theorem merge (p l : ℕ) [ExpChar F p] (v : V) (c : Cell F r t T E X)
    (a b : Station F r t T X) (h : C.cell v = (c.insert b).insert a) (k : T)
    (A B : Finset F) (ha : a.pos ^ (p ^ l) ∈ A) (ha' : a.pos ∈ B) (hb : b.pos ^ (p ^ l) ∉ A)
    (hb' : b.pos ∉ B) (hc : c.Fixed (p ^ l) (A.erase (a.pos ^ (p ^ l))) (B.erase a.pos))
    (j : ℤ) (x : X) :
    let P := p ^ l
    C.observe P v (coefficient P A B a.pos j) x =
      ∑ q : merges P a b ((C.cell v).orderA C.level) (C.cell v).orderB j,
        (C.put v (c.insert (mergeAt a b k q))).value P x := by
  intro P
  let I := merges P a b ((C.cell v).orderA C.level) (C.cell v).orderB j
  have e := C.replace (P := P) v (coefficient P A B a.pos j) (fun _ : I => 1)
    (fun q => c.insert (mergeAt a b k q)) (fun _ => forms) (by
      intro x u hu
      have e := c.merge p l C.level a b k A B ha ha' hb hb' hc j x u (fun _ _ => hu _)
      rw [← h] at e
      dsimp only at e
      rw [← sum_attach] at e
      simp only [one_mul]
      exact e) x
  simpa only [one_mul, observe_forms] using e

variable {u : Station F r t T X} (s : Passage P u) (v w : V) (j : E)
variable (L R : Socket F r t T E X) (k k' : T)

/-- Replace both ends of one seam. Other cells ignore the new private wire. -/
def crossed (S : Lower F r) (i : s.Branch) : Scene F r t T V E (X × Level t u.b) where
  cell := update (update (fun z => (C.cell z).pull Prod.fst id) v (s.left L j k i)) w
    (s.right R j k' S i)
  level := update C.level j i.height

/-- The outside sum indexes orders, levels and regular evaluations. The
residue state is an ordinary wire inside each resulting network. -/
theorem cross (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hs : s.Fits L.base R.base C.level)
    (hvw : v ≠ w) (he : C.level j = s.e) (hv : C.cell v = (L.plug j s.z).insert u)
    (hw : C.cell w = R.plug j s.y) (hl : Unused j L.base.ports) (hr : Unused j R.base.ports)
    (other : ∀ z, z ≠ v → z ≠ w → Unused j (C.cell z).ports) :
    let S := lowering F r
    let f := s.signed C.level L R p l hP
    ∀ x,
      C.observe P v s.coeff x = ∑ i, f i * ∑ y : Level t u.b,
        (C.crossed s v w j L R k k' S i).value P (x, y) := by
  intro S f
  have hf := s.crossing C.level L R j p l hP hs hl hr k k'
  intro x
  let g := update (fun i => (C.cell i).eval P x) v (fun h => (C.cell v).test P x h s.coeff)
  have hg (z) (hz : z ≠ v) (hz' : z ≠ w) (h : E → Wedge r) (a) :
      g z (update h j a) = g z h := by
    simp only [g, update_of_ne hz, Cell.eval_update _ _ _ _ _ (other z hz hz')]
  let I := s.Branch × Level t u.b
  let left (i : I) := (s.left L j k i.1).eval P (x, i.2)
  let right (i : I) := (s.right R j k' S i.1).eval P (x, i.2)
  have move := contractGraph_seam g C.level v w hvw j hg
    (fun i : I => f i.1) (fun i => i.1.height) left right (by
      intro h hh
      rw [he, Fintype.sum_prod_type]
      simp only [g, update_self, update_of_ne hvw.symm, hv, hw, left, right, ← mul_sum]
      exact hf x h hh)
  change contractGraph g _ = _
  rw [move, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => congrArg (f i * ·) ?_
  let C' := C.crossed s v w j L R k k' S i
  change _ = contractGraph (fun z => (C'.cell z).eval P (x, y)) C'.level
  congr 1
  funext z h
  unfold C' crossed
  by_cases hz : z = w
  · subst z; simp [right]
  by_cases hz' : z = v
  · subst z; simp [left, hvw]
  simp [g, hz, hz', Cell.eval_pull]

end Scene
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-!
# States of the motion procedure

An active station carries its crossing count. A residue, including an
original auxiliary mark, is passive. A collector keeps its name and
position. Ordinary wires created on crossing are numbered in order
of creation and contracted separately from the seam indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function
open scoped Classical

inductive Role where
  | active (count : ℕ)
  | residue
  | collector
  deriving DecidableEq

def Role.clock : Role → ℕ
  | .active n => n
  | _ => 0

structure Tag (V T : Type) where
  role : Role
  name : Option T
  reads : Finset (V ⊕ ℕ)

variable {F T V E X : Type} [Field F] {r t : ℕ}

def Tag.join (u v : Tag V T) : Tag V T :=
  if u.role = .collector then {u with reads := u.reads ∪ v.reads}
  else {v with reads := u.reads ∪ v.reads}

def Tag.leave (j : ℕ) : Tag V T := ⟨.residue, none, {.inr j}⟩

def Tag.take (v : Tag V T) (j : ℕ) : Tag V T :=
  ⟨.active (v.role.clock + 1), v.name, insert (.inr j) v.reads⟩

abbrev Stack (X : Type) (t : ℕ) : List ℕ → Type
  | [] => X
  | n :: l => Stack X t l × Level t n

def traceStack (t : ℕ) (x : X) : (l : List ℕ) → (Stack X t l → F) → F
  | [], f => f x
  | n :: ns, f => traceStack t x ns (fun y => ∑ h : Level t n, f (y, h))

structure Stage (F : Type) (r t : ℕ) (T V E X : Type) where
  hidden : List ℕ
  scene : Scene F r t (Tag V T) V E (Stack X t hidden)
  hits : E → ℕ
  expired : ℕ
  footprint : V → Finset (V ⊕ ℕ)

namespace Stage

variable (s : Stage F r t T V E X)

abbrev St := Station F r t (Tag V T) (Stack X t s.hidden)
abbrev Ct := Cell F r t (Tag V T) E (Stack X t s.hidden)
abbrev Sock := Socket F r t (Tag V T) E (Stack X t s.hidden)

def edges (v : V) := ((s.scene.cell v).ports.map Prod.fst).toFinset

def value [Fintype V] [Fintype E] (P : ℕ) (x : X) :=
  traceStack t x s.hidden (s.scene.value P)

def put (v : V) (c : s.Ct) : Stage F r t T V E X :=
  {s with scene := s.scene.put v c}

def freeze (v : V) (c : s.Ct) (u : s.St) : Stage F r t T V E X :=
  {s.put v (c.insert {u with label := {u.label with role := .collector}}) with expired := s.expired + 1}

def advance {P : ℕ} {u : s.St} (a : Passage P u) (v w : V) (j : E) (L R : s.Sock)
    (S : Lower F r) (i : a.Branch) : Stage F r t T V E X where
  hidden := u.b :: s.hidden
  scene := s.scene.crossed a v w j L R (Tag.leave s.hidden.length) (u.label.take s.hidden.length) S i
  hits := update s.hits j (s.hits j + 1)
  expired := s.expired
  footprint k := if k = v ∨ k = w then insert (.inr s.hidden.length) (s.footprint k ∪ u.label.reads)
    else s.footprint k

/-- At most one mover is away from its initial cell. -/
def Ready (v : V) (rest : List s.St) : Prop :=
  (∀ u ∈ rest, u.label.role.clock = 0) ∧
  ∀ w, w ≠ v → ∀ u ∈ (s.scene.cell w).stations, u.label.role.clock = 0

/-- Support of one expansion step. Branch weights are separate from
the transition, so the same invariants apply to all linear combinations. -/
inductive Step (P g H U : ℕ) : Stage F r t T V E X → Stage F r t T V E X → Prop where
  | perm (s : Stage F r t T V E X) (v : V) (ls : List s.St) (hs : (s.scene.cell v).stations.Perm ls) :
      Step P g H U s (s.put v ⟨(s.scene.cell v).ports, ls⟩)
  | expire (s : Stage F r t T V E X) (v : V) (c : s.Ct) (u : s.St) (hv : s.scene.cell v = c.insert u)
      (ha : u.label.role = .active U) (ready : s.Ready v c.stations) :
      Step P g H U s (s.freeze v c u)
  | merge (s : Stage F r t T V E X) (v : V) (c : s.Ct) (a b : s.St) (n : ℕ)
      (hv : s.scene.cell v = (c.insert b).insert a) (ha : b.label.role = .active n)
      (ready : s.Ready v (a :: c.stations)) (j : ℤ) (q : ℤ × ℤ)
      (hq : q ∈ merges P a b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j)
      (bound : j ≤ if a.label.role = .collector then (g * (energyOf P b + 2 * P * H) : ℕ) else 0) :
      Step P g H U s (s.put v (c.insert (mergeAt a b (a.label.join b.label) q)))
  | cross (s : Stage F r t T V E X) (v w : V) (j : E) (L R : s.Sock) (u : s.St) (a : Passage P u)
      (S : Lower F r) (i : a.Branch) (n : ℕ) (hv : s.scene.cell v = (L.plug j a.z).insert u)
      (hw : s.scene.cell w = R.plug j a.y) (ne : v ≠ w)
      (he : s.scene.level j = a.e) (hh : a.H = H)
      (ha : u.label.role = .active n) (hn : n < U) (ready : s.Ready v L.stations)
      (fixed : S = Motion.lowering F r) :
      Step P g H U s (s.advance a v w j L R S i)

end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end


