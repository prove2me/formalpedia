-- Prove2me | Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
-- name    : BorderPhysical433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T17:07:56.830482+00:00
-- url     : https://prove2.me/theorems/e5f725fd-fb65-5910-9c5a-6db812489d5b
-- title:
--   Joint schedules and simultaneous execution budgets
-- statement:
--   A joint schedule fixes epoch scales, a physical stretch and common work budgets. Its length and receipt conditions express the depth cutoffs and resource bounds under which the selected circuit nodes realize their inputs. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSelectedSchedule.lean

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
-- OAI.Computability.VPVNP.SplitWireExtension
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.SpectralPoint

open RestrictionClass Filter
open scoped Topology

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

noncomputable def splitWireClass (a b : J) (i : Bool) : RestrictionClass k (Option J) :=
  ofTensor (wire none (some (if i then b else a)) (Fin 2))

noncomputable def splitWireTarget (l₁ l₂ : ℝ) (i : Bool) : ℝ :=
  (2 : ℝ) ^ (if i then l₂ else l₁)

theorem splitWireTarget_mul (l₁ l₂ : ℝ) (u v : ℕ) :
    splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v =
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  simp only [splitWireTarget, Bool.false_eq_true, ↓reduceIte]
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem splitClass_upper (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (u v : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ u *
        splitWireClass a b true ^ v)) ≤
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_le T a b u v h₁ h₂ hs

theorem splitClass_balanced (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) =
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_eq T a b e h₁ h₂ hs

theorem splitClass_power (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e m : ℕ) :
    F.contractionClassValue ((embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) ^ m) =
      (ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e)) ^ m := by
  simpa only [mul_pow, ← pow_mul, map_pow] using
    F.splitClass_balanced a b h₁ h₂ hs (x ^ m) (e * m)

theorem splitWireClass_ne_zero (a b : J) (i : Bool) :
    splitWireClass (k := k) a b i ≠ 0 := by
  let W := wire (k := k) none (some (if i then b else a)) (Fin 2)
  change ofTensor W ≠ 0
  intro hz
  have he := congrFun ((ofTensor_eq_zero_iff _).mp hz) (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0))
  have h : W.coeff (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)) ≠ 0 := by simp [W, wire]
  exact h he

theorem splitClass_upper_prod (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (n : Bool → ℕ) :
    F.contractionClassValue (embedOldClass x * ∏ i, splitWireClass a b i ^ n i) ≤
      ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ n i := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  exact F.splitClass_upper a b h₁ h₂ hs x (n false) (n true)

theorem splitClass_limit (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    Tendsto (fun m : ℕ ↦
      F.contractionClassValue ((embedOldClass x * ∏ i, splitWireClass a b i ^ e) ^ m) ^ (m : ℝ)⁻¹)
      atTop (𝓝 (ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ e)) := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [F.splitClass_power a b h₁ h₂ hs x e m]
  symm
  apply Real.pow_rpow_inv_natCast _ hm.ne'
  have hx : 0 ≤ ofSpectralPoint F x := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    exact NNReal.coe_nonneg _
  exact mul_nonneg hx (mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))

/-- A spectral value prescribed as a power of two fixes the corresponding wire distance. -/
theorem wireDistance_eq_of_target {J' : Type*} [Fintype J'] (H : SpectralPoint k J')
    (i j : J') (l : ℝ) (h : (H.value (wire i j (Fin 2)) : ℝ) = (2 : ℝ) ^ l) :
    H.wireDistance i j = l := by
  change Real.log (H.value (wire i j (Fin 2))) / Real.log 2 = l
  rw [h, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

omit [Nonempty J] in
/-- Theorem 2.4(1). An added party can realize prescribed nonnegative portions of
the old wire distance while preserving the value of every old tensor. -/
theorem exists_split_extension (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      H.wireDistance (some a) none = l₁ ∧ H.wireDistance none (some b) = l₂ := by
  let : Nonempty J := ⟨a⟩
  obtain ⟨H, hold, hmatch⟩ := F.exists_extension_matching_of_rank
    (flatteningRankHom (k := k) (none : Option J)) (flatteningRankHom_monotone _)
    (splitWireClass a b) (splitWireTarget l₁ l₂) (splitWireClass_ne_zero a b)
    (fun _ ↦ Real.rpow_pos_of_pos (by norm_num) _) (F.splitClass_upper_prod a b h₁ h₂ hs)
    (fun x e _ ↦ F.splitClass_limit a b h₁ h₂ hs x e)
  refine ⟨H, hold, ?_, wireDistance_eq_of_target H _ _ _ (hmatch true)⟩
  rw [H.wireDistance_comm]
  exact wireDistance_eq_of_target H _ _ _ (hmatch false)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralMidpointTower
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u

def TowerStage (J : Type) : ℕ → Type
  | 0 => J
  | n + 1 => Option (TowerStage J n)

@[instance_reducible] def stageFintype {J : Type} [Fintype J] : (n : ℕ) → Fintype (TowerStage J n)
  | 0 => inferInstanceAs (Fintype J)
  | n + 1 => @instFintypeOption _ (stageFintype n)

theorem stageNontrivial {J : Type} [Nontrivial J] : (n : ℕ) → Nontrivial (TowerStage J n)
  | 0 => inferInstanceAs (Nontrivial J)
  | n + 1 => by
    let : Nontrivial (TowerStage J n) := stageNontrivial n
    exact inferInstanceAs (Nontrivial (Option (TowerStage J n)))

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

/-- A party named by its creation time first exists at the next stage. -/
def birth : J ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr m => m + 1

open scoped Classical in
noncomputable def representative [Inhabited J] : (n : ℕ) → J ⊕ ℕ → TowerStage J n
  | 0, x => x.elim (fun j : J ↦ j) (fun _ ↦ (default : J))
  | n + 1, x => if x = Sum.inr n then none else some (representative n x)

/-- The left unpairing coordinate encodes the pair and the right coordinate
can be chosen arbitrarily large. -/
def scheduled [Encodable J] [Inhabited J] (n : ℕ) : (J ⊕ ℕ) × (J ⊕ ℕ) :=
  (Encodable.decode (α := (J ⊕ ℕ) × (J ⊕ ℕ)) n.unpair.1).getD (.inl default, .inl default)

variable {k : Type u} [Field k] [Fintype J] [Inhabited J] [Encodable J]

noncomputable def extendAt {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    SpectralPoint k (Option A) :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose

noncomputable def stagePoint (F : SpectralPoint k J) :
    (n : ℕ) → SpectralPoint k (TowerStage J n)
  | 0 => F
  | n + 1 => extendAt (stagePoint F n) (representative n (scheduled n).1) (representative n (scheduled n).2)

noncomputable def stageDist (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ) : ℝ :=
  (stagePoint F n).wireDistance (representative n x) (representative n y)

end WireTensor

namespace WireTensor.SpectralPoint

universe u

attribute [local instance] stageFintype stageNontrivial

open VPVNP.SpectralGeometry VPVNP.WireGeometry

variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nontrivial J]

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductMetadataFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Dynamic relative type and product-address input for a finite metadata table. -/
def metadataInput {T : Type*} [DecidableEq T] {q : ℕ} (l : ℕ) (t : T) (x : Fin q → Deck l) :
    T ⊕ (Fin q × Slots (width l)) → Bool :=
  Sum.elim (fun s => decide (s=t)) (fun p => deckWires l (x p.1) p.2)

theorem metadataInput_injective {T : Type*} [DecidableEq T] (q k : ℕ) :
    Function.Injective (fun p : T × (Fin q → Deck k) => metadataInput k p.1 p.2) := by
  intro a b h
  apply Prod.ext
  · have he := congrFun h (.inl a.1)
    simpa [metadataInput] using he
  · funext i
    apply deckWires_injective k
    funext j
    exact congrFun h (.inr (i,j))

/-- A polynomial-size frame performs any fixed finite lookup indexed by the
one-hot relative type and all low residues of a `q`-factor tile. All table
entries share the same actual high-to-low quotient computations. -/
theorem productMetadataFrames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I]
    (q k : ℕ) :
    ∃ C e : ℕ, ∀ (l : ℕ) (h : k ≤ l) (table : T → (Fin q → Deck k) → I → Bool),
      ∃ f : Frame (T ⊕ (Fin q × Slots (width l))) I, f.size ≤ C*(l+1)^e ∧
        ∀ (t : T) (x : Fin q → Deck l),
          f.eval (metadataInput l t x) = table t (fun i => deckReduction h (x i)) := by
  obtain ⟨D,e,hD⟩ := deckReduction_frames
  let N := Fintype.card (T × (Fin q → Deck k))
  let L := N*(3*Fintype.card (T ⊕ (Fin q × Slots (width k)))+2) + Fintype.card I*(2*N+1)
  refine ⟨1+q*D+L,e,?_⟩
  intro l h table
  obtain ⟨low,hl,hel⟩ := hD l k h
  let read (i : Fin q) (j : Slots (width l)) : T ⊕ (Fin q × Slots (width l)) := .inr (i,j)
  let factors (i : Fin q) := low.subst (Frame.initial (read i))
  obtain ⟨all,ha,hea⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin q => Slots (width k)) factors
  let joint := Crossing.parallelFrame (Frame.initial Sum.inl)
    (all.select fun z : Fin q × Slots (width k) => ⟨z.1,z.2⟩)
  have hj : joint.size ≤ 1+q*D*(l+1)^e := by
    have hb : all.size ≤ 1+q*low.size := by
      simpa [factors] using ha
    simp only [joint, Crossing.parallelFrame_size, Frame.initial_size, zero_add, Frame.select_size]
    exact hb.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hl) _)
  have hjEval (t : T) (x : Fin q → Deck l) :
      joint.eval (metadataInput l t x) = metadataInput k t (fun i => deckReduction h (x i)) := by
    funext j
    cases j with
    | inl s => simp [joint,metadataInput]
    | inr z =>
      have hr : (Frame.initial (read z.1)).eval (metadataInput l t x) = deckWires l (x z.1) :=
        funext fun i => by simp [read,metadataInput]
      simp only [joint, Crossing.parallelFrame_eval_inr, Frame.select_eval, hea, factors,
        Frame.subst_eval, hr, hel]
      rfl
  let key (p : T × (Fin q → Deck k)) := metadataInput k p.1 p.2
  obtain ⟨pick,hp,hep⟩ := lookupFrame key (metadataInput_injective q k) (fun p => table p.1 p.2)
  refine ⟨pick.subst joint, ?_, ?_⟩
  · change pick.size ≤ L at hp
    rw [Frame.subst_size]
    have hz : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    apply (Nat.add_le_add hj hp).trans
    have hL := Nat.mul_le_mul_left L hz
    simp only [Nat.mul_one] at hL
    nlinarith only [hz,hL]
  · intro t x
    funext i
    rw [Frame.subst_eval,hjEval]
    exact congrFun (hep (t,fun j => deckReduction h (x j))) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductPlacementFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- The concatenated address wires of the surface factors. -/
abbrev ProductSlots (q l : ℕ) := Fin q × Slots (width l)

/-- The canonical simultaneous address of a tuple of deck elements. -/
def productWires {q : ℕ} (l : ℕ) (x : Fin q → Deck l) : ProductSlots q l → Bool :=
  fun j => deckWires l (x j.1) j.2

/-- The product-tile output of a common pack motion with a specified permutation,
displacement table per factor, and independently supplied left translations. -/
noncomputable def translatedProductPlacement {q a d : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d)
    (perm : Equiv.Perm (Fin q)) (offset : Fin q → Deck (1+2*a) → Deck (d+2*a))
    (shift : Fin q → Deck (d+2*a)) (x : Fin q → Deck (d+2*a+2*a)) : Fin q → Deck (d+2*a) :=
  fun i => shift i * Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i))

/-- A genuine geometric table, built from the representative frame in each
factor, produces the carries of the moved frames. The left translations are
integral representatives of the output deck labels. -/
theorem translatedProductPlacement_geometric {q a d : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
    (relative : Fin q → Cover.Frame.SL) (shift x : Fin q → gamma 1) :
    translatedProductPlacement hg hd perm
      (fun i low => (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative (perm i))) :
        Deck (d+2*a))) (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a))) =
      fun i => (Cover.Frame.frameCarry (gammaSL 1 (shift i) *
        (g i * (gammaSL 1 (x (perm i)) * relative (perm i)))) : Deck (d+2*a)) := by
  funext i
  rw [Cover.Frame.frameCarry_translate, QuotientGroup.mk_mul, Cover.Frame.moved_carry_eq (hg i) hd]
  rfl

/-- Shared polynomial-size circuits for translated product placements. The
same bound works for every permutation, displacement table and input tuple. -/
theorem translatedProductPlacement_frames {q a : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)) (ProductSlots q (d+2*a)),
      f.size ≤ C*(d+1)^e ∧ ∀ shift x,
        f.eval (Sum.elim (productWires _ shift) (productWires _ x)) =
          productWires _ (translatedProductPlacement hg hd perm offset shift x) := by
  classical
  choose M m hM using fun i => placedTile_frames (hg i)
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let P := ∑ i, M i
  let e := Finset.univ.sup m
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const q * (.const P * TimeBound.variable^e + .const U * out^u)
  obtain ⟨C,k,_,_,hb⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd perm offset
  let l := d+2*a
  let z := l+2*a
  let X := ProductSlots q l ⊕ ProductSlots q z
  choose place hp he using fun i => hM i d hd (offset i)
  obtain ⟨mul,hm,hmul⟩ := hU l
  let shiftInput (i : Fin q) : Frame X (Slots (width l)) := Frame.initial (fun j => .inl (i,j))
  let permInput (i : Fin q) : Frame X (Slots (width z)) := Frame.initial (fun j => .inr (perm i,j))
  let lane (i : Fin q) := mul.subst (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i)))
  obtain ⟨p,hs,heval⟩ := Crossing.exists_parallelFrames lane
  refine ⟨p.select (fun j => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hm' (i : Fin q) : M i ≤ P := Finset.single_le_sum (f := M)
        (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
    have hlane (i : Fin q) : (lane i).size ≤ P*(d+1)^e + U*(l+1)^u := by
      simp only [lane,shiftInput,permInput,Frame.subst_size,Crossing.parallelFrame_size,
        Frame.initial_size,zero_add]
      exact Nat.add_le_add ((hp i).trans (Nat.mul_le_mul (hm' i)
        (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))) hm
    have hs' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hb' := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hb'
    exact (hs.trans (Nat.add_le_add_left hs' 1)).trans hb'
  · intro shift x
    let input := Sum.elim (productWires _ shift) (productWires _ x)
    funext ⟨i,j⟩
    rw [Frame.select_eval,heval]
    have hi : (permInput i).eval input = deckWires z (x (perm i)) :=
      funext fun b => by simp [permInput,input,productWires,z,l]
    have ha : (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i))).eval input =
        Sum.elim (deckWires l (shift i)) (deckWires l (Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i)))) := by
      funext b
      cases b with
      | inl b => simp [shiftInput,input,productWires,l]
      | inr b =>
        rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hi,Sum.elim_inr]
        exact congrFun (he i (x (perm i))) b
    change (mul.subst _).eval input j = _
    rw [Frame.subst_eval,ha]
    exact congrFun (hmul _ _) j

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDescriptorPlacementFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

noncomputable def selectBit {T X Y : Type*} [Fintype T] (j : Y) :
    Expr ((T ⊕ X) ⊕ (Σ _ : T, Y)) :=
  Expr.disjoin (Finset.univ.toList.map fun t : T =>
    .and (.input (.inl (.inl t))) (.input (.inr ⟨t,j⟩)))

theorem selectBit_size {T X Y : Type*} [Fintype T] (j : Y) :
    (selectBit (T := T) (X := X) j).size ≤ 4*Fintype.card T+1 := by
  apply (Expr.size_disjoin_le _ 3 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    rfl

/-- Dispatch a family of shared circuits on a one-hot type index. -/
theorem catalogDispatch {T X Y : Type*} [Fintype T] [DecidableEq T] [Fintype X] [Fintype Y]
    (rows : T → Frame X Y) :
    ∃ f : Frame (T ⊕ X) Y,
      f.size ≤ 1 + ∑ t, (rows t).size + Fintype.card Y*(4*Fintype.card T+1) ∧
      ∀ t x, f.eval (Sum.elim (fun u => decide (u=t)) x) = (rows t).eval x := by
  let fromRow := Frame.initial (Sum.inr : X → T ⊕ X)
  let bank (t : T) := (rows t).subst fromRow
  obtain ⟨p,hs,he⟩ := Crossing.exists_parallelFrames bank
  refine ⟨p.withInput.step selectBit, ?_, ?_⟩
  · have h := Frame.step_size_le p.withInput (selectBit (Y := Y)) _ selectBit_size
    exact h.trans (Nat.add_le_add_right (by simpa only [Frame.withInput_size,bank,
      Frame.subst_size,fromRow,Frame.initial_size,zero_add] using hs) _)
  · intro t x
    let v := Sum.elim (fun u => decide (u=t)) x
    have hi : fromRow.eval v = x := funext fun j => by simp [fromRow,v]
    have hbank (u : T) (j : Y) : p.withInput.eval v (.inr ⟨u,j⟩) = (rows u).eval x j := by
      rw [Frame.withInput_eval_inr,he,Frame.subst_eval,hi]
    have htype (u : T) : p.withInput.eval v (.inl (.inl u)) = decide (u=t) := by
      rw [Frame.withInput_eval_inl]; rfl
    funext j
    rw [Frame.step_eval]
    apply Bool.eq_iff_iff.mpr
    change (selectBit j).eval (p.withInput.eval v) = true ↔ (rows t).eval x j = true
    simp [selectBit,Expr.eval_disjoin_true,Expr.eval,htype,hbank]

/-- A finite type tag selects the displacement table dynamically in one
product-placement frame. The gate bound is uniform in the tables and the
permutation of the surface factors. -/
theorem descriptorPlacement_frames {T : Type*} [Fintype T] [DecidableEq T] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a)), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires _ shift) (productWires _ x))) =
        productWires _ (translatedProductPlacement hg hd perm (offset t) shift x) := by
  obtain ⟨M,m,hM⟩ := translatedProductPlacement_frames hg
  let A := Fintype.card T
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const (A*M) * TimeBound.variable^m +
    .const (90*q*(4*A+1)) * out
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset
  let l := d+2*a
  choose row hsize heval using fun t => hM d hd perm (offset t)
  obtain ⟨f,hf,he⟩ := catalogDispatch row
  refine ⟨f, ?_, ?_⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsize i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hh := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hh
    apply hf.trans
    calc
      _ ≤ 1 + (A * (M*(d+1)^m)) + Fintype.card (ProductSlots q l)*(4*A+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left hs _) _
      _ = 1 + (A*M)*(d+1)^m + (90*q*(4*A+1))*(l+1) := by
        simp [ProductSlots,Slots,width]; ring
      _ ≤ _ := hh
  · intro t shift x
    rw [he,heval]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverPackRowFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Input wires of a single typed pack row, with its common deck translation. -/
def rowInput {T : Type*} [DecidableEq T] {q l z : ℕ} (t : T)
    (shift : Fin q → Deck l) (x : Fin q → Deck z) : T ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires l shift) (productWires z x))

/-- One polynomial bound covers all finite displacement and metadata tables.
The output is the moved tile together with every low-residue metadata bit. -/
theorem packRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a))
      (table : T → (Fin q → Deck (1+2*a)) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (rowInput t shift x) =
        Sum.elim (productWires _ (translatedProductPlacement hg hd perm (offset t) shift x))
          (table t (fun i => deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) (x i))) := by
  obtain ⟨P,p,hP⟩ := descriptorPlacement_frames (T := T) hg
  obtain ⟨M,m,hM⟩ := productMetadataFrames (T := T) (I := I) q (1+2*a)
  let zt : TimeBound := TimeBound.variable + .const (2*a+2*a)
  let cost : TimeBound := .const P * TimeBound.variable^p + .const M * zt^m
  obtain ⟨C,e,_,_,hc⟩ := cost.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset table
  let z := d+2*a+2*a
  have hk : 1+2*a ≤ z := by dsimp [z]; omega
  obtain ⟨place,hp,hep⟩ := hP d hd perm offset
  obtain ⟨lookup,hm,hem⟩ := hM z hk table
  let pick (i : T ⊕ ProductSlots q z) : T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q z) :=
    i.elim Sum.inl (Sum.inr ∘ Sum.inr)
  let get := Frame.initial pick
  refine ⟨Crossing.parallelFrame place (lookup.subst get), ?_, ?_⟩
  · have hz : zt.eval (d+1) = z+1 := by simp [zt,z]; omega
    have h := hc (d+1) (by omega)
    simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_const,hz] at h
    simpa only [Crossing.parallelFrame_size,Frame.subst_size,get,Frame.initial_size,zero_add] using
      (Nat.add_le_add hp hm).trans h
  · intro t shift x
    have hget : get.eval (rowInput t shift x) = metadataInput z t x := by
      funext i
      cases i <;> simp [get,pick,rowInput,metadataInput,productWires]
    funext i
    cases i with
    | inl i => exact (Crossing.parallelFrame_eval_inl ..).trans (congrFun (hep t shift x) i)
    | inr i =>
      rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hget,hem]
      rfl

set_option maxHeartbeats 1200000 in
/-- The complete per-row geometric computation. The relative type supplies
the frame in each source factor, and any finite classification of the moved
relative frames (for example the segment or bin) is emitted alongside the
true translated tile. The polynomial bound is uniform in all these tables. -/
theorem geometricPackRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (_ : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (relative : T → Fin q → Cover.Frame.SL) (classify : T → (Fin q → Cover.Frame.SL) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t (shift x : Fin q → gamma 1),
        let moved (i : Fin q) := gammaSL 1 (shift i) *
          (g i * (gammaSL 1 (x (perm i)) * relative t (perm i)))
        f.eval (rowInput t (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a)))) =
          Sum.elim (productWires _ fun i => (Cover.Frame.frameCarry (moved i) : Deck (d+2*a)))
            (classify t fun i => Cover.Frame.relativeFrame (moved i)) := by
  obtain ⟨C,e,hr⟩ := packRow_frames (T := T) (I := I) hg
  refine ⟨C,e,?_⟩
  intro d hd perm relative classify
  let offset (t : T) (i : Fin q) (low : Deck (1+2*a)) : Deck (d+2*a) :=
    (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative t (perm i))) : Deck (d+2*a))
  let table (t : T) (low : Fin q → Deck (1+2*a)) := classify t (fun i =>
    Cover.Frame.relativeFrame (Cover.Frame.movedLowFrame (g i) (low (perm i)) (relative t (perm i))))
  obtain ⟨f,hs,he⟩ := hr d hd perm offset table
  refine ⟨f,hs,?_⟩
  intro t shift x
  dsimp only
  rw [he,translatedProductPlacement_geometric hg hd perm (relative t) shift x]
  congr 1
  apply congrArg (classify t)
  funext i
  rw [Cover.Frame.relativeFrame_translate,Cover.Frame.moved_relative_eq (hg i)]
  rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort ParseBatchLookup PackedHistogram
open VPVNP.VerifierNetwork (Frame)

variable {q l r w D : ℕ} {U σ : Type*} {B : Type}

/-- Fixed numerical encoding for the finite relative-bin alphabet, including an empty alphabet. -/
noncomputable def binCode (B : Type) [Fintype B] :
    B ↪ Fin (2^(Nat.clog 2 (Fintype.card B))) :=
  (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

/-- Key of a legal pair consisting of a moved tile and a relative bin. -/
noncomputable def tileBinCode (q l : ℕ) (b : B ↪ Fin (2^r)) :
    ((Fin q → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) where
  toFun a := numberWords _ (prepend (keyWord q l a.1) ((numberWords r).symm (b a.2)))
  inj' := by
    intro a c h
    have he := (numberWords _).injective h
    apply Prod.ext
    · apply (productKey q l).injective
      apply congrArg (numberWords _)
      funext j
      simpa only [prepend_high] using congrFun he (highPin r j)
    · apply b.injective
      apply (numberWords r).symm.injective
      funext j
      simpa only [prepend_low] using congrFun he (lowPin (keyWidth q l) j)

/-- Join the moved tile's actual physical slots and the relative-bin wires without gates. -/
def tilePins (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) : Pins U σ (r+keyWidth q l) w where
  active := active
  key u := prepend (tile u ∘ (keySlots q l).symm) (rel u)
  width := width

variable [Fintype U] [Fintype B] [Fintype σ]
variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) (code : B ↪ Fin (2^r))

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (flag : U → B → σ) (code : B ↪ Fin (2^r))

noncomputable def digit (u : U) (j : Fin r) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun b =>
    if (numberWords r).symm (code b) j then .input (flag u b) else .const false)

/-- Encode one-hot relative-bin tags independently for each named public row. -/
noncomputable def ordinals : Frame σ (U × Fin r) :=
  (Frame.initial id).step fun uj => digit flag code uj.1 uj.2

variable (active : U → σ) (tile : U → ProductSlots q l → σ) (width : U → Fin w → σ)

def codedPins : Pins U (σ ⊕ (U × Fin r)) (r+keyWidth q l) w :=
  tilePins (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u) (fun u j => .inr (u,j))
    (fun u => Sum.inl ∘ width u)

/-- Complete histogram from the moved tile and one-hot relative classifier. -/
noncomputable def fromRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (frame (codedPins (r := r) active tile width) (tileBinCode q l code)).subst
    (ordinals flag code).withInput

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointCharge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows SeedIntervals CombiningStep VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)

abbrev Pins := Source e B A nSites nEdges nSeeds w ⊕
  Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w

/-- Append one successor charge bit to every row while retaining its separate occupancy. -/
abbrev Charged (B : Type*) (sites edges w : ℕ) := Next B sites edges w ⊕ Fin edges

def inherited : Serializer.Row nEdges D ⊕ (A × TemplateEdge e) → Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)
  | .inr _ => .const true
  | .inl r => if r.2.2.val = 2 then .input (.inl (.inr (.inl (r,.inl .charged)))) else .const true

noncomputable def chargeBit (i : Fin (edgeCapacity e nEdges nSeeds)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w) :=
  (.input (.inr (.inr i)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)).and
    (inherited e B nSites nEdges w ((candidateEquiv e nEdges seed).symm i))

variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Charge computation using shared presence bits from the completed successor serializer. -/
noncomputable def withCharges : Frame (Source e B A nSites nEdges nSeeds w)
    (Charged B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :=
  let reads := (Frame.initial id).step (chargeBit e B nSites nEdges w seed)
  (reads.withInput.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).subst f.withInput

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Crossing Catalog Epoch Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Integral lift of the tile containing each coordinate. -/
noncomputable def carry (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => (toTile x i)⁻¹

/-- Actual lifted site after the permuted motion and the shared posttranslation. -/
noncomputable def moved (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) : HyperbolicHost I :=
  translatePoint shift (motion (p.perm n) (p.matrix n) x)

/-- Successor catalog name of the moved site. The two members of a tie use
the same normalization and the catalog is shared by all choices of profile. -/
noncomputable def movedIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (hx : normalize x ∈ S) : ↥(p.nextSites e S) :=
  ⟨normalize (moved p n shift x),Finset.mem_union_left _
    (p.mem_movedSites S n x hx shift)⟩

/-- The canonical product tile wires of a lifted point. Enumerating the
factors only numbers the wires; the tile itself is obtained by normalization. -/
noncomputable def tileWord (enum : Fin q ≃ I) (l : ℕ) (x : HyperbolicHost I) :
    ProductSlots q l → Bool :=
  productWires l (fun i => (carry x (enum i) : Deck l))

/-- Wires read by one retained record in a pack. -/
noncomputable def siteInput (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))
    (l z : ℕ) (shift : I → gamma 1) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  rowInput (⟨normalize x,hx⟩ : ↥S) (fun i => (shift (enum i) : Deck l))
    (fun i => (carry x (enum i) : Deck z))

/-- Exact semantics of a moved public site row. The two outputs are the deep
tile address and the unique one-hot index in the next round's catalog. -/
def SiteRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (d : ℕ)
    (f : Frame (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth)))
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ shift x (hx : normalize x ∈ S),
    f.eval (siteInput enum S _ _ shift x hx) =
      Sum.elim (tileWord enum _ (moved p n shift x))
        (fun t => decide (t = movedIndex p e S n shift x hx))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeRounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Semantics when the motion index is supplied on the row's input wires. -/
def MotionRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ)
    (f : Frame (Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕
      ProductSlots q (d+2*p.depth+2*p.depth)))) (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ (n : Fin p.moves) shift x (hx : normalize x ∈ S),
    f.eval (Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx)) =
      Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Fixed chart position of an inserted public site, indexed by bin and bank site. -/
noncomputable def bankPoint (p : Pattern I D) (e : PaidIdentity K D m) (t : Fin p.bins × BankSite e) :
    HyperbolicHost I := (p.chart t.1).atSite (bankPosition e t.2)

/-- The catalog index of an inserted site is chosen independently of its
seed tile, histogram and private bits. -/
noncomputable def bankIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) : ↥(p.nextSites e S) :=
  ⟨normalize (bankPoint p e t),
   Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)⟩

/-- Semantics of an inserted site descriptor. The input contains just the
one-hot seed/site key and the actual output-level tile of the seed. -/
def BankRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) (f : Frame ((Fin p.bins × BankSite e) ⊕ ProductSlots q d)
      (ProductSlots q d ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ t (shift : I → gamma 1),
    f.eval (Sum.elim (fun v => decide (v=t)) (productWires d fun i => (shift (enum i) : Deck d))) =
      Sum.elim (tileWord enum d (translatePoint shift (bankPoint p e t))) (fun v => decide (v = bankIndex p e S t))

noncomputable def zeroTileInputs (T : Type*) [Fintype T] (q d : ℕ) :
    Frame (T ⊕ ProductSlots q d) (T ⊕ (ProductSlots q d ⊕ ProductSlots q d)) :=
  (Frame.initial id).step (fun j => match j with
    | .inl t => .input (.inl t)
    | .inr (.inl s) => .input (.inr s)
    | .inr (.inr s) => .const (deckWires d 1 s.2))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Shared per-copy fields, retained per-site fields and shared per-seed fields. -/
abbrev BatchPorts (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d copies sites seeds : ℕ) :=
  (Fin copies × (Fin p.moves ⊕ ProductSlots q (d+2*p.depth))) ⊕
  (Fin sites × (↥S ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) ⊕
  (Fin seeds × (Fin p.bins ⊕ ProductSlots q (d+2*p.depth)))

/-- Numbering used by the packed site rows, including padding and all fixed bank sites. -/
noncomputable def siteOrdinal (e : PaidIdentity K D m) (sites seeds : ℕ) :
    Fin sites ⊕ (Fin seeds × BankSite e) ≃ Fin (StaticRows.siteCapacity e sites seeds) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (Fintype.equivFin (BankSite e))).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Wiring of one old site. Its selected candidate and shift are shared with
all other sites whose stable numbers belong to the same copy. -/
def oldPin (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d : ℕ)
    {copies sites seeds : ℕ} (home : Fin sites → Fin copies) (r : Fin sites) :
    Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) →
      BatchPorts q p S d copies sites seeds
  | .inl n => .inl (home r,.inl n)
  | .inr (.inl t) => .inr (.inl (r,.inl t))
  | .inr (.inr (.inl s)) => .inl (home r,.inr s)
  | .inr (.inr (.inr s)) => .inr (.inl (r,.inr s))

/-- Read the seed bin and tile and form the joint bin/site tag of this bank row. -/
noncomputable def bankRead (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    Frame (BatchPorts q p S d copies sites seeds) ((Fin p.bins × BankSite e) ⊕ ProductSlots q (d+2*p.depth)) :=
  (Frame.initial id).step fun j => match j with
    | .inl (k,u) => if u=v then .input (.inr (.inr (a,.inl k))) else .const false
    | .inr s => .input (.inr (.inr (a,.inr s)))

/-- Physical output of any occupied site row. Each premise describes just the
fields read by this row, so arbitrary padding rows never require catalog data. -/
structure BatchRows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) {copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    (f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))) : Prop where
  /-- Semantics at an occupied retained row. -/
  old : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) r n shift x (hx : normalize x ∈ S),
    z ∘ oldPin q p S d home r = Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inl r),j) =
        Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx)) j
  /-- Semantics at an occupied seed rectangle. -/
  bank : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) a v k (shift : I → gamma 1),
    (∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inr (a,v)),j) =
        Sum.elim (tileWord enum _ (translatePoint shift (bankPoint p e (k,v))))
          (fun t => decide (t = bankIndex p e S (k,v))) j

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort ParseBatchCounts
open VPVNP.VerifierNetwork (Frame)
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (row : U → Frame σ (ProductSlots q l ⊕ B))

noncomputable def classifiers : Frame σ (U × (ProductSlots q l ⊕ B)) :=
  (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose.select
    (fun uj => ⟨uj.1,uj.2⟩)

variable (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Run each row frame and form all true bin counts with a single shared sparse scan. -/
noncomputable def movedRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (fromRows (fun u b => .inr (u,.inr b)) code (Sum.inl ∘ active) (fun u j => .inr (u,.inl j))
    (fun u => Sum.inl ∘ width u)).subst (classifiers row).withInput

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationNamed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {I A B C : Type} {U σ : Type*} {q l r w D : ℕ}

/-- Packing the ordered tuple of tile factors does not identify distinct addresses. -/
def indexBins (enum : Fin q ≃ I) : ((I → Deck l) × B) ≃ ((Fin q → Deck l) × B) where
  toFun a := (a.1 ∘ enum, a.2)
  invFun a := (a.1 ∘ enum.symm, a.2)
  left_inv a := by ext j <;> simp [Function.comp_def]
  right_inv a := by ext j <;> simp [Function.comp_def]

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)

variable [Fintype U] [Fintype σ] [Fintype B] [Fintype I] [DecidableEq I]
    (enum : Fin q ≃ I) (row : U → Frame σ (ProductSlots q l ⊕ B))
    (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Return the complete moved histogram in the geometric layout's own factor order. -/
noncomputable def namedRows : Frame σ (((I → Deck l) × B) × Fin w) :=
  (movedRows row code active width).select fun aj => (indexBins enum aj.1, aj.2)

variable (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchLookup ParseBatchSort PackedHistogram
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {U σ : Type*} {I B : Type} {q l r w D : ℕ}
    (enum : Fin q ≃ I) (code : B ↪ Fin (2^r))

/-- The canonical sparse numerical address of an allocator bin in the original factor order. -/
noncomputable def addressCode : ((I → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) :=
  (indexBins enum).toEmbedding.trans (tileBinCode q l code)

variable [Fintype U] [Fintype B] [Fintype σ] (rows : Frame σ (U × (ProductSlots q l ⊕ B)))

noncomputable def encodeRows : Frame σ ((σ ⊕ (U × (ProductSlots q l ⊕ B))) ⊕ U × Fin r) :=
  ((ordinals (fun u b => Sum.inr (u,Sum.inr b)) code).withInput).subst rows.withInput

/-- Append the relative ordinal to the moved tile key and retain all original inputs. -/
noncomputable def addressFrame : Frame σ (σ ⊕ U × Fin (r+keyWidth q l)) :=
  (encodeRows code rows).select (Sum.elim (Sum.inl ∘ Sum.inl) (fun uj =>
    prepend (fun b => Sum.inl (Sum.inr (uj.1,Sum.inl ((keySlots q l).symm b))))
      (fun j => Sum.inr (uj.1,j)) uj.2))

/-- Active, numeric address and width pins directly consumable by the sparse prefix directory. -/
def addressedPins {k : ℕ} (active : U → σ) (width : U → Fin w → σ) : Pins U (σ ⊕ U × Fin k) k w where
  active := Sum.inl ∘ active
  key u j := .inr (u,j)
  width u := Sum.inl ∘ width u

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (width : U → Fin w → σ) (x : σ → Bool)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicMovedBin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing PackMotions Framed
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Integral representative of the source endpoint's tile, using the joint
lift of the relative segment in each factor. -/
noncomputable def sourceTile (t : B.types) (b : Cube D → gamma 1) (i : Cube D) : gamma 1 :=
  b i * (Catalog.toTile t.val.ends.1 i)⁻¹

/-- At every positive cover depth the source tile is the canonical address
of the projected source point, including tie-resolved boundaries. -/
theorem sourceTile_address (t : B.types) (b : Cube D → gamma 1)
    (l : ℕ) (hl : 0 < l) (i : Cube D) :
    addressAt l hl ((productProjection l (translatePoint b t.val.ends.1)) i) =
      (sourceTile B t b i : Deck l) := by
  cases l with
  | zero => omega
  | succ l =>
    change ((toBaseTile (gammaSL 1 (b i) • t.val.ends.1 i))⁻¹ : Deck (l+1)) = _
    rw [toBaseTile_smul, QuotientGroup.mk_mul, _root_.mul_inv_rev, QuotientGroup.mk_inv, inv_inv]
    rfl

noncomputable def anchoredFrame (t : B.types) (j : Cube D) : SL :=
  gammaSL 1 (Catalog.toTile t.val.ends.1 j) * frameOfTangent (t.val.center j) (t.val.direction j)

theorem source_frame (t : B.types) (b : Cube D → gamma 1) (p : Equiv.Perm (Cube D))
    (i : Cube D) :
    gammaSL 1 (sourceTile B t b (p i)) * anchoredFrame B t (p i) = sourceFrame t.val b p i := by
  simp [sourceTile, anchoredFrame, sourceFrame, mul_assoc]

/-- The deck name and relative bin of the exact whole-pack sample for this
oriented segment, prior to serialization into bits. -/
noncomputable def sampleBin {l : ℕ} (t : B.types) (b : Cube D → gamma 1)
    (p : Equiv.Perm (Cube D)) (word : ProductSample (lattice 1) elliptic (Cube D) n)
    (shift : Cube D → Deck l) : (Cube D → Deck l) × B.Bin :=
  (shiftedAddress shift (movedCarry t.val b p word), ⟨t, (B.chart t).code (configuration t.val b p word)⟩)

/-- Canonical tile bits and the one-hot relative bin of a sampled active edge. -/
noncomputable def binWires {l : ℕ} (a : (Cube D → Deck l) × B.Bin) :
    ProductSlots q l ⊕ B.Bin → Bool :=
  Sum.elim (productWires l (a.1 ∘ enum)) (fun u => decide (u=a.2))

noncomputable def relativeBin (t : B.types) (p : Equiv.Perm (Cube D))
    (u : Fin q → SL) : B.Bin :=
  let z (i : Cube D) := frameCoordinates (u (enum.symm i))
  ⟨t, (B.chart t).code (WithLp.toLp 2 (fun i => (z i).1),
    fromAngles (speed t.val) p (fun i => (z i).2 ^ 2))⟩

/-- One circuit computes the exact moved midpoint tile and relative chart
bin for all segment types, source lifts, and common posttranslations. -/
theorem movedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n)))) =
          binWires B enum (sampleBin B t b p word shift) := by
  let g (j : Fin q) := wordMatrix word (enum j)
  let perm := (enum.trans p).trans enum.symm
  let rel (t : B.types) (j : Fin q) := anchoredFrame B t (enum j)
  let code (t : B.types) (u : Fin q → SL) (i : B.Bin) := decide (i = relativeBin B enum t p u)
  obtain ⟨C,k,all⟩ := geometricPackRow_frames (T := ↥B.types) (I := B.Bin) (g := g)
    (fun j => wordMatrix_clears word (enum j))
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := all d hd perm rel code
  refine ⟨f, hs, fun t b shift => ?_⟩
  let move (j : Fin q) := gammaSL 1 (shift (enum j)).out *
    (g j * (gammaSL 1 (sourceTile B t b (enum (perm j))) * rel t (perm j)))
  have motion (j) : move j = gammaSL 1 (shift (enum j)).out *
      (wordMatrix word (enum j) * sourceFrame t.val b p (enum j)) := by
    simp only [move, rel, perm, Equiv.trans_apply, Equiv.apply_symm_apply, source_frame, g]
  have tiles (j) : (frameCarry (move j) : Deck (d+2*n)) = (sampleBin B t b p word shift).1 (enum j) := by
    rw [motion, frameCarry_translate, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl
  have frames (i : Cube D) : relativeFrame (move (enum.symm i)) =
      relativeFrame (wordMatrix word i * sourceFrame t.val b p i) := by
    rw [motion, relativeFrame_translate, Equiv.apply_symm_apply]
  have bin : relativeBin B enum t p (fun i => relativeFrame (move i)) = (sampleBin B t b p word shift).2 := by
    dsimp only [relativeBin, sampleBin]
    simp only [frames]
    rfl
  have hactual := he t (fun j => (shift (enum j)).out) (fun j => sourceTile B t b (enum j))
  simp only [QuotientGroup.out_eq'] at hactual
  rw [show shift ∘ enum = (fun j => shift (enum j)) from rfl, hactual]
  funext o
  cases o with
  | inl j =>
    change deckWires _ (frameCarry (move j.1) : Deck _) j.2 = _
    rw [tiles]
    rfl
  | inr i =>
    change decide (i = relativeBin B enum t p (fun j => relativeFrame (move j))) =
      decide (i = (sampleBin B t b p word shift).2)
    rw [bin]

/-- For an active physical cable the chart bin and midpoint tile computed
from its prepared type and lift are exactly the geometric sample tag. -/
theorem sampleBin_eq_tag {copies depth : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) depth n) :
    B.tag (d := depth) input active kind lift w.1 s w.2.val =
      some (sampleBin B (kind w) (lift w) s.1 s.2.1 s.2.2) := by
  simp only [PreparedBins.tag, sampledBin, dite_eq_left w.2.property]
  rfl

/-- The public tile address of an actual source site is the deck reduction
of the prepared segment's source lift. -/
theorem label_source_address {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (L : PreparedBins.Labels B input active sites) (w : Active input active) (hl : 0 < l) :
    (fun j => addressAt l hl ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))) =
      (fun j => (sourceTile B (L.kind w) (L.lift w) (enum j) : Deck l)) := by
  rw [← L.src w]
  exact funext (fun j => sourceTile_address B (L.kind w) (L.lift w) l hl (enum j))

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing CombiningStep Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} [NeZero D] {K : Type*} [Field K]

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] (N : Pack D P bits K)
variable (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Wire encoding of the actual quotient site, with the output depth named
separately so that the positive quotient index can be written as a successor. -/
noncomputable def quotientRow (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : SurfaceHost I (lev+1)) : ProductSlots q l ⊕ ↥S → Bool :=
  Sum.elim (productWires l (fun i => hl ▸ productAddress lev x (enum i)))
    (fun t => decide (t.val=relative lev x))

/-- The occupied old and seed rows of a physical placement. This contract
allows arbitrary bits at unused padded site names. -/
structure PlacementReads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    {d copies sites seeds lev : ℕ} (home : Fin sites → Fin copies)
    (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (oldSite : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool) : Prop where
  /-- The site's own row and the shared choice bank of its copy. -/
  old : ∀ v, z ∘ oldPin q p S d home (oldSite v) = Sum.elim (fun n => decide (n=a.copyMotion v))
    (siteInput enum S _ _ (a.oldDeck v) (a.oldLift v) (a.oldType v))
  /-- The relative seed bin and the shared seed tile. -/
  bank : ∀ s i, z (.inr (.inr (seed s,i))) = Sum.elim (fun k => decide (k=a.code s))
    (productWires _ fun j => (a.deck s (enum j) : Deck _)) i

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeSerializer
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

/-- The two raw cable-field arrays forwarded alongside the generated site payload. -/
abbrev CableFields (e : PaidIdentity K D m) (A : Type*) (edges w : ℕ) :=
  (Serializer.Row edges D × Serializer.DirectoryInput w) ⊕ (A × Option (Fin e.count) × Fin w)

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

/-- Run the geometric circuit once. All directory and histogram columns
are forwarded by wires to the shared successor serializer. -/
noncomputable def preparedSource (e : PaidIdentity K D m)
    (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    Frame (X ⊕ CableFields e A edges w) (Source e B A sites edges seeds w) :=
  parallelFrame (sf.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

/-- Reindex the row's product-address wires to the factor order used by the
oriented segment reader. The finite successor tag is already the same type. -/
def segmentField (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l lev : ℕ} (hl : lev+1=l) :
    FieldBit (↥S) I (lev+1) → ProductSlots q l ⊕ ↥S :=
  Sum.elim Sum.inr (fun s => .inl (enum.symm s.1,hl ▸ s.2))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSegmentInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Select the designated charge and the complete public cable/site table in the exact
input order used by the next epoch's geometric classifier. -/
noncomputable def segmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w)
  (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- The geometric segment table together with one independent presence bit per public cable. -/
noncomputable def occupiedSegmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (Fin (edgeCapacity e nEdges nSeeds) ⊕
      PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)))

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm)

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicMotionBin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing Framed PackMotions
open BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Reading a finite motion index in addition to the relative segment type
and deck words still has a polynomial gate bound in the cover depth. -/
theorem motionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (a : M) (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (Sum.elim (fun j => decide (j=a)) (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n))))) =
          binWires B enum (sampleBin B t b (perm a) (word a) shift) := by
  choose C k H using fun a => movedBin_frames B enum (perm a) (word a)
  let A := Finset.univ.sup C
  let e := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*n)
  let out : TimeBound := .const (90*q)*l + .const (Fintype.card B.Bin)
  let cost : TimeBound := 1 + .const (Fintype.card M*A)*TimeBound.variable^e +
    out * .const (4*Fintype.card M+1)
  obtain ⟨c,p,_,_,hc⟩ := cost.growth
  refine ⟨c,p,fun d hd => ?_⟩
  choose rows size sem using fun a => H a d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f, ?_, fun a t b shift => (he a _).trans (sem a t b shift)⟩
  have hrow (a : M) : (rows a).size ≤ A*(d+1)^e := (size a).trans
    (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ a)) (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (Finset.mem_univ a))))
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hrow a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hout : Fintype.card (ProductSlots q (d+2*n) ⊕ B.Bin) = out.eval (d+1) := by
    simp [ProductSlots, Slots, Cover.AddressCircuit.width, out, l, TimeBound.eval_add, TimeBound.eval_mul]
    ring
  have bound := hc (d+1) (by omega)
  simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
    TimeBound.eval_numeral,TimeBound.eval_variable] at bound
  rw [hout] at hf
  apply hf.trans
  rw [Nat.mul_assoc] at bound
  exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans bound

/-- A dynamic motion choice computes the exact geometric tag of the charged
edge, reading the source tile from its public endpoint row. -/
theorem activeMotionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (a : M) (shift : Cube D → Deck (d+2*n)),
          ∃ z : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (perm a,word a,shift) w.2.val = some z ∧
            f.eval (Sum.elim (fun j => decide (j=a)) (rowInput (L.kind w) (shift ∘ enum)
              (fun j => addressAt _ (by omega) ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))))) =
              binWires B enum z := by
  obtain ⟨C,k,H⟩ := motionBin_frames B enum perm word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w a shift =>
    ⟨sampleBin B (L.kind w) (L.lift w) (perm a) (word a) shift,
      sampleBin_eq_tag B input active L.kind L.lift w (perm a,word a,shift), ?_⟩⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open scoped Classical

/-- Wire references for moved-row dispatch, after the shared endpoint-table join. -/
structure JointPins (T M U σ : Type*) (q l deep w copies : ℕ) where
  /-- Pack owning a reserved row. -/
  home : U → Fin copies
  /-- Active positive segment bit. -/
  live : U → σ
  /-- Binary width of the named cable. -/
  width : U → Fin w → σ
  /-- One-hot oriented relative segment type. -/
  kind : U → T → σ
  /-- Canonical product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ
  /-- Candidate motion index, one-hot and shared by its whole pack. -/
  choice : Fin copies → M → σ
  /-- Product deck posttranslation, shared by the same pack. -/
  shift : Fin copies → ProductSlots q l → σ

variable {T M U σ : Type*} {q l deep w copies : ℕ}

/-- The row reads its own type and source, and the move and shift of its pack. -/
def JointPins.dispatch (a : JointPins T M U σ q l deep w copies) (u : U) :
    M ⊕ (T ⊕ (ProductSlots q l ⊕ ProductSlots q deep)) → σ :=
  Sum.elim (a.choice (a.home u)) (Sum.elim (a.kind u) (Sum.elim (a.shift (a.home u)) (a.source u)))

variable {D n d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)
    {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
    [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))
    (x : σ → Bool)

/-- Values read by occupied cable slots and the per-copy motion bank. -/
structure JointReads (hd : 1 ≤ d) : Prop where
  /-- The stable name retains the original pack number. -/
  owner : ∀ e, a.home (slot e) = e.1
  /-- A positive charged old cable is a live segment. -/
  live : ∀ e, x (a.live (slot e)) = active e.1 e.2
  /-- Padding is inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- The active row width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (x ∘ a.width (slot ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- Source and destination were classified jointly by this prepared catalog. -/
  kinds : ∀ z : Active input active, x ∘ a.kind (slot ⟨z.1,z.2.val⟩) = fun t => decide (t=L.kind z)
  /-- The site-table join returns the occupied edge's actual source tile. -/
  sources : ∀ z : Active input active, x ∘ a.source (slot ⟨z.1,z.2.val⟩) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))
  /-- Shared one-hot candidate selected for each input pack. -/
  choices : ∀ i, x ∘ a.choice i = fun m => decide (m = pick i)
  /-- Shared final deck translation selected for each input pack. -/
  shifts : ∀ i, x ∘ a.shift i = productWires _ (shift i ∘ enum)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D copies q V E k w d : ℕ} {Data : Type*} [Fintype Data]
variable {P : Type} {bits : P → ℕ} {K : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- The positive part of the old geometric charge flag. -/
noncomputable def positiveMask {l : ℕ} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (charged : ∀ i, (input i).layout.Edge → Bool) (i : Fin copies) (e : (input i).layout.Edge) : Bool :=
  charged i e && decide (sites i ((input i).layout.src e) ≠ sites i ((input i).layout.dst e))

/-- Width read from the cable record after the shared endpoint join. -/
def widthPin {T : Type*} (i : Fin E) (j : Fin w) : Classified Data T V E k w :=
  .inl (.inr (.inl (.inr (i,.inl j))))

/-- Tile of the joined source endpoint in the public factor ordering. -/
def sourcePin {T : Type*} {l : ℕ} (field : FieldBit (↥S) (Cube D) l → Data)
    (i : Fin E) (j : ProductSlots q l) : Classified Data T V E k w :=
  .inl (pairAt field i (true,.inr (enum j.1,j.2)))

/-- The geometric fields of a reconstructed batch, valid for all occupied
and reserved physical cable names in a common array. -/
structure PhysicalReads {l : ℕ} (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l) (L : Labels B input active sites)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (y : Classified Data (↥B.types) V E k w → Bool) : Prop where
  /-- The enable wire agrees with the physical positive charge. -/
  live : ∀ e, y (.inr (rows e,.inl ())) = active e.1 e.2
  /-- An unused padded row has zero charge. -/
  empty : ∀ u, u ∉ Set.range rows → y (.inr (u,.inl ())) = false
  /-- The stored width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (y ∘ widthPin (rows ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- The chosen type belongs to the same joint geometric lift used in the shortening step. -/
  kinds : ∀ z : Active input active, (fun t => y (.inr (rows ⟨z.1,z.2.val⟩,.inr t))) = fun t => decide (t=L.kind z)
  /-- The true source tile of the occupied cable is forwarded in its canonical wire encoding. -/
  sources : ∀ z : Active input active, y ∘ sourcePin enum field (rows ⟨z.1,z.2.val⟩) = productWires l
    (fun j => addressAt l hl ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n d w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))

/-- Tags of the disjoint-union network under the chosen whole-pack motions. -/
noncomputable def jointTags : (parallelPacks input).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  jointBin input (B.tag (d := d+2*n) input active L.kind L.lift)
    (fun i => (perm (pick i),word (pick i),shift i))

variable (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidateRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Wires of the stable cable table belonging to one pack. -/
structure CandidatePins (T U σ : Type*) (q deep w : ℕ) where
  /-- Active charged segment. -/
  live : U → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ
  /-- One-hot catalog type of the oriented segment. -/
  kind : U → T → σ
  /-- Product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ

variable {D q d n w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {U σ : Type*} (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w)
    {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (i : Fin copies)
    (slot : (input i).layout.Edge ↪ U) (x : σ → Bool)

/-- Occupied rows retain the original charge, width, type and source. -/
structure CandidateReads (hd : 1 ≤ d) : Prop where
  /-- The physical charge bit of a named old edge. -/
  live : ∀ e, x (a.live (slot e)) = active i e
  /-- Reserved names without edges are inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- Width words of the active old edges. -/
  widths : ∀ e, active i e → value (x ∘ a.width (slot e)) = (input i).layout.width e
  /-- The oriented catalog type assigned by the endpoint join. -/
  kinds : ∀ e (he : active i e), x ∘ a.kind (slot e) = fun t => decide (t=L.kind ⟨i,e,he⟩)
  /-- Tile of the source site in the deep cover. -/
  sources : ∀ e, active i e → x ∘ a.source (slot e) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j)))

noncomputable def rowOperands [Fintype σ] (u : U) :
    Frame σ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))) :=
  let literals : Frame σ Bool := (Frame.initial (id : σ → σ)).step fun b => .const b
  literals.withInput.select (Sum.elim (.inl ∘ a.kind u) (Sum.elim
    (.inr ∘ productWires _ (1 : Fin q → Deck (d+2*n))) (.inl ∘ a.source u)))

/-- Geometric tag of the old pack for a fixed candidate before any deck translation. -/
noncomputable def candidateTag (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    (input i).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  B.tag input active L.kind L.lift i (p,word,1)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q V E k w copies l n d : ℕ} {Data M : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- Catalogued relative point at an arbitrary positive depth. -/
noncomputable def relativeAt {I : Type*} : (z : ℕ) → 0 < z → SurfaceHost I z → HyperbolicHost I
  | 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | z+1, _, x => relative z x

/-- The concrete public encoding of a quotient site at any positive depth. -/
noncomputable def siteAtBits {l : ℕ} (hl : 0 < l) (x : SurfaceHost (Cube D) l)
    (hx : relativeAt l hl x ∈ S) : FieldBit (↥S) (Cube D) l → Bool :=
  Sum.elim (fun u => decide (u=(⟨relativeAt l hl x,hx⟩ : ↥S)))
    (fun z => deckWires l (addressAt l hl (x z.1)) z.2)

/-- Semantics of the raw stable-name processor at one physical depth. -/
def Reconstructs [Fintype Data] (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) : Prop :=
  ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (valid : ∀ i v, relativeAt l hl (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits hl (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e)) ≤ 2*h) →
    ∃ L : Labels B input (positiveMask input sites charged) sites, PhysicalReads B enum hl field input
      (positiveMask input sites charged) sites L rows (g.eval x)

/-- Per-pack candidate and shift bank. -/
abbrev Motion (M : Type*) (q l copies : ℕ) := Fin copies × (M ⊕ ProductSlots q l)

/-- Real data pins for the histogram, with the selection bank on the left and
the reconstructed public rows on the right. -/
def jointPins (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) :
    JointPins (↥B.types) M (Fin E)
      (Motion M q (d+2*n) copies ⊕ Classified Data (↥B.types) V E k w)
      q (d+2*n) (d+2*n+2*n) w copies where
  home := home
  live i := .inr (.inr (i,.inl ()))
  width i j := .inr (widthPin i j)
  kind i t := .inr (.inr (i,.inr t))
  source i j := .inr (sourcePin enum field i j)
  choice i m := .inl (i,.inl m)
  shift i j := .inl (i,.inr j)

/-- Encoded outputs of the common per-pack choice and translation. -/
def motionWires [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck l) :
    Motion M q l copies → Bool := fun z =>
  z.2.elim (fun m => decide (m=pick z.1)) (productWires l (shift z.1 ∘ enum))

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPreBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Cover Cover.AddressCircuit PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {M Data : Type*} {A : Type}
variable [Fintype M] [Fintype Data]

/-- The actual producer input: one selected candidate and shift per pack,
plus the raw stable site and cable fields of the preceding geometry. -/
abbrev PreInput (M Data : Type*) (q l copies sites edges k w : ℕ) :=
  Motion M q l copies ⊕ Raw Data sites edges k w

/-- Fixed seed metadata for every reserved geometric address, including seeds
whose cable population is zero. -/
noncomputable def seedBits (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {l seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck l)
    (i : Fin seeds) : Fin pat.bins ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun b => decide (b=code (seed.symm i))) (productWires l (tile (seed.symm i) ∘ enum))

/-- Wire interpretation of every prepared row column. No data-dependent
gather occurs at the old site rows. -/
noncomputable def preFields (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {d copies sites edges k w seeds : ℕ}
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (x : PreInput M Data q (d+2*pat.depth) copies sites edges k w → Bool) :
    BatchPorts q pat S d copies sites seeds → Bool
  | .inl (i,.inl u) => x (.inl (i,.inl (motion.symm u)))
  | .inl (i,.inr j) => x (.inl (i,.inr j))
  | .inr (.inl (r,.inl t)) => x (.inr (.inr (.inl (r,field (.inl t)))))
  | .inr (.inl (r,.inr (i,j))) => x (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
  | .inr (.inr (i,j)) => seedBits enum pat seed code tile i j

variable {P : Type*} {bits : P → ℕ} {K : Type*} [Field K] {m : ℕ} [NeZero D] [Fintype A]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open scoped Classical

variable {D q V E k w copies n d : ℕ} {Data : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) (home : Fin E → Fin copies) (i : Fin copies)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)

/-- Restrict the joined cable table to the stable names owned by one pack. -/
def candidatePins :
    CandidatePins (↥B.types) {u // home u=i} (Classified Data (↥B.types) V E k w) q (d+2*n+2*n) w where
  live u := .inr (u.val,.inl ())
  width u := widthPin u.val
  kind u t := .inr (u.val,.inr t)
  source u := sourcePin enum field u.val

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (owner : ∀ e, home (rows e) = e.1)

/-- Original edge names in the reserved row fiber of their pack. -/
def candidateSlot : (input i).layout.Edge ↪ {u // home u=i} where
  toFun e := ⟨rows ⟨i,e⟩,owner ⟨i,e⟩⟩
  inj' := by
    intro e f hef
    have h := rows.injective (congrArg Subtype.val hef)
    exact eq_of_heq (Sigma.mk.inj h).2

variable (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites)

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke PublicPopulation
open PublicSegments PublicEndpoints DirectoryCircuit StaticRows SeedIntervals
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Independent old occupancy plus its full raw table, alongside the motion and classified cable fields. -/
abbrev Source (Data T M : Type*) (q l copies V E w : ℕ) :=
  (Fin E ⊕ Raw Data V E w w) ⊕ (Motion M q l copies ⊕ Classified Data T V E w w)

variable {Data T M : Type*} {q l copies V E w : ℕ}

/-- Saved occupancy wire from the prior cable directory, independent of width and charge. -/
def occupied (i : Fin E) : Source Data T M q l copies V E w := .inl (.inl i)

/-- Saved input array supplying all endpoint pointers, widths and hole sites. -/
def oldField (i : PublicEndpoints.Inputs Data V E w w) : Source Data T M q l copies V E w :=
  .inl (.inr (.inr i))

noncomputable def liftKeys {L R : Type*} [Fintype L] [Fintype R] {rows k : ℕ}
    (keys : Frame R (R ⊕ Fin rows × Fin k)) : Frame (L ⊕ R) ((L ⊕ R) ⊕ Fin rows × Fin k) :=
  ((keys.select Sum.inr).subst (Frame.initial Sum.inr)).withInput

variable {D m n : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRoundInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRoundInput

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Hecke Packing PackMotions PreparedBins
open PublicSegments PublicPopulation PublicRelative Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {Data M T : Type*} [Fintype Data] [Fintype M] [Fintype T] {q l copies V E w : ℕ}

variable {D n m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {Candidates : Type} [Fintype Candidates] [DecidableEq Candidates]
variable (index : Candidates ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Read the two site-table operands directly from a shared classified source.
The numeric directory, the candidate bank, and the site mover can all consume
the same set of geometric labels. -/
def sharedSitePin : PreInput M Data q l copies V E w w → Source Data T M q l copies V E w :=
  Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)

end Shortening.PublicRoundInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseReceiptBackend
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicRoundInput PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D n m lev d copies V E w seeds : ℕ} [NeZero D]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Copy number in an evenly padded public table. -/
def copyOf {k v : ℕ} (i : Fin (k*v)) : Fin k := (finProdFinEquiv.symm i).1

/-- Count inputs are indexed by actual cover tile, relative bin and paid
term. The program reads a full binary multiplicity at each of these names. -/
abbrev Seed (lev : ℕ) := (Cube D → Deck (lev+1)) × B.Bin

/-- Shared classifier, selected motion, and the saved sparse fields. -/
noncomputable abbrev Shared (Data : Type) (d n copies V E w : ℕ) :=
  Source Data (↥B.types) (Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (Fintype.card (Cube D)) (d+2*n) copies (copies*V) (copies*E) w

/-- The site's finite catalog and exact target address on the next step. -/
noncomputable abbrev Payload (d n : ℕ) :=
  ProductSlots (Fintype.card (Cube D)) (d+2*n) ⊕ ↥((sitePattern (n := n) B).nextSites e S)

/-- All sparse successor wires and the profile check. -/
noncomputable abbrev Result (d n copies V E seeds w : ℕ) :=
  (Fin (edgeCapacity e (copies*E) seeds) ⊕
    Raw (Payload B e d n) (siteCapacity e (copies*V) seeds) (edgeCapacity e (copies*E) seeds) w w) ⊕ Unit

/-- Address width of a numeric seed name in the selected physical row table. -/
noncomputable abbrev numericWidth (d n : ℕ) :=
  Nat.clog 2 (Fintype.card B.Bin) + keyWidth (Fintype.card (Cube D)) (d+2*n)

/-- The complete classified cable table consumed by the checked dense cut. -/
noncomputable abbrev NumericTable (Data : Type) (d n copies V E w : ℕ) :=
  Table (Shared B Data d n copies V E w) (copies*E) (numericWidth B d n)

/-- Active bits, stable moved bin keys, and true widths of the attained physical cables. -/
noncomputable def numericPins {Data : Type} (d n copies V E w : ℕ) {lev : ℕ} (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) :
    PublicPopulation.Pins (Fin (copies*E)) (NumericTable B Data d n copies V E w) (numericWidth B d n) w :=
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let pins := jointPins (V := copies*V) (k := w) (w := w) B (factorEnum D) (copyOf (k := copies) (v := E))
    deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  populationPins (Sum.inr ∘ pins.live) oldField

/-- The old occupancy, orientation, endpoints and padding columns beside the numeric keys. -/
noncomputable def numericColumns (Data : Type) (d n copies V E w : ℕ) :
    Columns (NumericTable B Data d n copies V E w) (copies*E) D w := columns occupied oldField

/-- Numeric code of the absolute tile and relative bin at the actual geometric level. -/
noncomputable def numericCode {lev d n : ℕ} (level : lev+1=d+2*n) :
    Seed B lev ↪ Fin (2^numericWidth B d n) :=
  (seedLevel level).toEmbedding.trans (addressCode (factorEnum D) (binCode B.Bin))

noncomputable def retainedTable {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    Frame (X ⊕ Word) (Table ⊕ Out) :=
  (check.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).subst (withWords pre)

variable {Data : Type} [Fintype Data]

set_option maxHeartbeats 1800000 in
/-- For any geometric installation returned for the selected labels and
samples, one common circuit checks the words and saves its actual dense
successor. The old site's payload is only read at genuinely occupied IDs. -/
def BackendReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let y := f.eval (Sum.elim x z)
        (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl)

set_option maxHeartbeats 1800000 in
/-- The numeric table and the dense successor are certified together on the selected
labels, motions, placed stage, and exact same guess word. -/
def BackendTableReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let output := f.eval (Sum.elim x z)
        let y := output ∘ Sum.inr
        Ready e (numericPins B d n copies V E w level field) (numericColumns B Data d n copies V E w)
          (numericCode B level) physSeed (raw child) (B.publicBin child L ω) (fun _ => true) old slot nextHole
          (output ∘ Sum.inl) ∧
        ((y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl))

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectedFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.Frame Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open Hecke PackMotions Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Uniform coefficients for row reconstruction, candidate histograms,
exact selection and the forward quaternion correction. -/
structure FrontCosts where
  /-- Shared per-row reconstruction coefficient. -/
  reader : ℕ
  /-- Degree of the reconstruction depth bound. -/
  readerDegree : ℕ
  /-- Coefficient for the candidate histogram circuits. -/
  histogram : ℕ
  /-- Degree of the histogram word-size bound. -/
  histogramDegree : ℕ
  /-- Coefficient for the complete pack selector. -/
  selector : ℕ
  /-- Degree of the selector depth and word-size bound. -/
  selectorDegree : ℕ
  /-- Coefficient for the pullback-to-forward motion correction. -/
  inverse : ℕ
  /-- Degree of the inverse address calculation. -/
  inverseDegree : ℕ

/-- Gate budget on one node with original and merged tables. The two physical
volumes below count sites/cables in the merged layout and product-cover tiles. -/
def FrontCosts.bound (a : FrontCosts) (k V E w data kinds q l n vol T : ℕ) :=
  let rows := k*E
  let sites := k*V
  let merge := 1+rows*600*(w+1)^2
  let reader := 300*(sites+2*rows+1)*(Nat.clog 2 (sites+2*rows)+w+data+1)^3 +
    (1+rows*(a.reader*(l+2*n+1)^a.readerDegree+2*kinds+3))
  let hist := 1+(rows+k*(vol+1))*a.histogram*(Nat.clog 2 (T+vol+2)+1)^a.histogramDegree
  let select := 1+k*(vol*a.selector*(l+w+1)^a.selectorDegree)
  let inverse := 1+k*(1+q*a.inverse*(l+1)^a.inverseDegree)
  merge+(reader+((hist+select)+inverse))

/-- Wires used to identify the selector's exact finite pre-motion candidate. -/
noncomputable abbrev FrontCandidate (D n : ℕ) :=
  Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n))

def forwardAt {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : Frame X (Motion M q b k) := level ▸ f

/-- The actual saved public rows, common recovered labels, and decoded
geometric sample witnessed by a front-end circuit's outputs. -/
def SelectedFrontReads {d r k V E w : ℕ} (level : d+1=r+2*n) (hk : 0<k)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (y : Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w → Bool) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  ∃ (occ : Fin (k*E) → Bool) (raw : Raw Data (k*V) (k*E) w w → Bool)
    (cls : Classified Data (↥B.types) (k*V) (k*E) w w → Bool)
    (L : Labels B input (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
    (∀ j, occ j = true ↔ j ∈ Set.range (parallelName rows)) ∧
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => (child v.1).site v.2) field (fun a => (child a.1).charged a.2) raw ∧
    PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
      input (fun i => (child i).active) (childSites child) L (parallelName rows) cls ∧
    B.SampleDeviation child L ω hk N ∧
    y = Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires (factorEnum D) (fun i => sampledChoice (candidateEnum D n) (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) cls)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Number of whole site packs entering one epoch. -/
abbrev fan := S.fanIn^S.rounds

/-- Outer congruence depth after the specified number of epochs. -/
def depth (start t : ℕ) := start-S.drop*t

/-- Output level parameter for the epoch above the children at stage t. -/
def offset (start t : ℕ) := depth S start (t+1)-1

/-- Both boundary levels agree exactly with the prescribed outer depths. -/
theorem levels {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.floor ≤ offset S start t ∧ offset S start t+1 = depth S start (t+1) ∧
      S.high (offset S start t) = depth S start t := by
  have h := Nat.mul_le_mul_left S.drop (Nat.succ_le_of_lt ht)
  simp only [offset,depth,SiteSchedule.high,Nat.mul_succ] at *
  omega

/-- Actual physical boundary state, including the slots occupied by zero-width
cables and the entire assigned pin vector consumed by the next epoch. -/
structure State (start : ℕ) (P : Type) (bits : P → ℕ) (shape : ℕ → Shape) (W : ℕ → Type) (t : ℕ) where
  /-- Valued network on the true nested ports. -/
  pack : Pack D (Port (fan S) P t) (width bits (fan S) t) K
  /-- Integral site routing at its outer congruence level. -/
  route : SiteRoutes pack (Cube D) (depth S start t) S.budget
  /-- Stable occupied rows in the allocated rectangle. -/
  rows : Rows (shape t) pack.layout
  /-- Endpoint of the dummy loop used at a vacant cable row. -/
  dummy : Fin (shape t).edges → pack.layout.Site
  /-- All bits of the assigned outer frame. -/
  words : W t → Bool

variable {S} {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    {good : ∀ t, State S start P bits shape W t → Prop}

/-- Only physical rows satisfying the incoming invariant are used as children. -/
abbrev Admissible (good : ∀ t, State S start P bits shape W t → Prop) (t : ℕ) := {s // good t s}

variable (deep : S.floor+1+S.drop*T ≤ start)

/-- The actual child routes transported to the starting level of this inner program. -/
noncomputable def routes {t : ℕ} (ht : t<T) (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :=
  reindexRoutes (levels S deep ht).2.2.symm (c i).val.route

/-- Count pins for one inner round inside this outer epoch. -/
abbrev Count (S : SiteSchedule e) (start t : ℕ) (w : ℕ → ℕ) :=
  Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level (offset S start t)) e.count w

/-- Input assignment at the single public subdivision frame. -/
def childWords {t : ℕ} (c : Fin (fan S) → Admissible good t) : Fin (fan S) × W t → Bool :=
  fun a => (c a.1).val.words a.2

variable [∀ j, Fintype (W j)]

/-- A uniform inner program and its physical frames at this level. Every
child tuple uses the same circuits, with its own actual input assignments. -/
structure Epoch {t : ℕ} (ht : t<T) (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → Type) [∀ j, Fintype (V j)] (w : ℕ → ℕ) where
  /-- Complete admissible states used inside this epoch. -/
  Inner : ℕ → Type u
  /-- Actual placement of each complete state. -/
  view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) Inner
  /-- Program installed on these states. -/
  F : S.EnrichedProgram (offset S start t) view
  /-- The destination cable numbering and dense saved state for each inner-round histogram. -/
  saveNames : F.SaveNames
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  room : F.Fits w
  /-- All assigned bits of each stored state. -/
  pins : ∀ j, Inner j → V j → Bool
  /-- Public input subdivision, actual inner stages, and terminal placement. -/
  pre : Frame (Fin (fan S) × W t) (Fin (fan S) × V 0)
  /-- Inner-round circuits that read count pins and advance the stored state words. -/
  step : Steps S.fanIn S.rounds V (Count S start t w)
  /-- Terminal frame computing the next outer words from the original children and the final inner state. -/
  post : Frame ((Fin (fan S) × W t) ⊕ V S.rounds) (W (t+1))
  checked : LocalCorrect (F.codec room) (fun j z a => z = pins j a) step
  /-- Native enriched physical run on the supplied child packs and routes. -/
  run : ∀ c : Fin (fan S) → Admissible good t,
    SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  initial : ∀ c i, (fun j => pre.eval (childWords c) (i,j)) = pins 0 ((run c).flat i)
  /-- Stable row names of each final routed histogram. -/
  rows : ∀ c (q : F.Hist (run c).flat),
    Rows (shape (t+1)) (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout
  /-- Actual dummy loop endpoint carried by each vacant row. -/
  dummy : ∀ c (q : F.Hist (run c).flat),
    Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout.Site
  /-- The returned physical pack, names and computed pin vector meet the
  next stage's input invariant on this exact histogram. -/
  closed : ∀ c (q : F.Hist (run c).flat), good (t+1)
    ⟨flattenPack S.rounds (F.terminal (run c).flat q).pack,
      reindexRoutes (levels S deep ht).2.1 ((run c).output.out q).routes.flatten,
      rows c q,dummy c q,post.eval (Sum.elim (childWords c) (pins S.rounds ((run c).root q)))⟩

namespace Epoch

variable {deep} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch deep ht good V w) (c : Fin (fan S) → Admissible good t)

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectedOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def OperandNodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w)
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    O.OnStage e s old slot physSeed x ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

/-- The occupied cable directory and the raw table stored at one layer. -/
noncomputable abbrev Pins {D : ℕ} (S : Finset (HyperbolicHost (Cube D))) (l V E w : ℕ) :=
  Fin E ⊕ Raw (ProductSlots (Fintype.card (Cube D)) l ⊕ ↥S) V E w w

/-- Express the same native row pin using its schedule's level, catalog and rectangle sizes. -/
def outputPin {D V E V' E' l l' w : ℕ} {S S' : Finset (HyperbolicHost (Cube D))}
    (hl : l'=l) (hs : S'=S) (hv : V'=V) (he : E'=E) : Pins S' l' V' E' w → Pins S l V E w := by
  cases hl; cases hs; cases hv; cases he
  exact id

/-- Store the literal site and cable numbers in the equal schedule rectangle. -/
def directoryAt {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E) :
    Directory pack V' E' := by cases hv; cases he; exact dir

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- Relabel the physical guesses and stored rows by their scheduled public
pins. The selected physical computation and guard share their original gates. -/
noncomputable def scheduled (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    Frame (X ⊕ G) (T' ⊕ Unit) :=
  (f.subst (Frame.initial (Sum.map id guess))).select (Sum.map out id)

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {P : Type} {bits : P → ℕ}

/-- A single exact physical stage on canonical named state pins at arbitrary
scheduled levels. All child arrays and directories are supplied literally. -/
def NodeRun {old lev k V E V' E' w : ℕ} (hold : old = lev+2*src.word)
    (hk : 0 < k) (S' : Finset (HyperbolicHost (Cube D))) (widthCap : ℕ)
    (f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (Pins S' (lev+1) V' E' w ⊕ Unit)) : Prop :=
  ∃ seeds : ℕ, ∃ seed : Seed src.bins lev ≃ Fin seeds,
  ∃ O : Operands (Fin k × Pins S (old+1) V E w) (Seed src.bins lev) D (k*E) w,
    O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
  ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K old V E (Pins S (old+1) V E w) Extra),
    (∀ i, Catalog.PlacedAt S h (child i).placed) →
    (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
    (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × Pins S (old+1) V E w => (child z.1).words z.2
    let before : CableSlots (raw input) := ⟨k*E,parallelName fun i => (child i).names.cables⟩
    ∃ (sel : src.SelectionAt hold input hk) (s : Stage m src.bins.Bin lev input)
      (dir : ∀ hist : s.Index e, Directory (s.result e hist) V' E'),
      src.ReceiptAt hold input hk sel before s ∧
      (∀ hist v,
        ((dir hist).sites v).val = (siteRows e s.input (parallelName fun i => (child i).names.sites) seed.toEmbedding v).val) ∧
      (∀ hist z, ((dir hist).cables z).val = s.cableNumber e seed.toEmbedding hist z) ∧
      O.OnStage e s (parallelName fun i => (child i).names.sites) before.number seed oldWords ∧
      ∃ room : ∀ a, s.matched a < 2^w,
      (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (dir hist).dense.Reads S' (segmentField (factorEnum D) S' rfl)
        (f.eval (Sum.elim oldWords (NamedReceipt.word s room hist)) ∘ Sum.inl)

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

/-- Actual occupied public rows at each path level, with one shared word width. -/
noncomputable abbrev StatePins (j : ℕ) := Pins (p.catalog j) (p.asPath.depth last high j+1) (V j) (E j) w

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

/-- A native frame using ordinary seed/term/bit triples before reindexing
to the normalized program's histogram pins. -/
noncomputable abbrev Node (k : ℕ) (i : Fin b) :=
  Frame ((Fin k × p.StatePins last high V E w i.val) ⊕
    Shortening.PublicDenseReceipt.Words (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) e.count w)
    (p.StatePins last high V E w (i.val+1) ⊕ Unit)

/-- The single physical node family assembled using the canonical history pins. -/
noncomputable def namedKernels (nodes : ∀ i : Fin b, p.Node last high V E w k i) :
    Steps k b (p.StatePins last high V E w)
      (Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w)) :=
  fun j hj => scheduled (nodes ⟨j,hj⟩) (pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin) (depth := p.asPath.depth last high) (e := e) (fun _ => w) ⟨j,hj⟩) id

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEpochScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The number of source copies combined by the complete epoch. -/
def epochCopies (S : SiteSchedule e) := S.fanIn ^ S.rounds

/-- The multiplicative loss of tile count from the actual congruence drop. -/
def epochCoverLoss (S : SiteSchedule e) := CoverScale.factor (Cube D) ^ S.drop

/-- The row expansion including subdivision stripes and all seed rectangles. -/
noncomputable def epochRowFactor (S : SiteSchedule e) :=
  Shortening.PublicCapacity.epochFactor e S.fanIn S.rounds ⌈S.budget / S.radius⌉₊
    (Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin)

/-- The product inside the logarithm in (7.1), enlarged to cover the public
rectangular arrays and an additional fixed program multiplier. -/
noncomputable def epochGrowth (S : SiteSchedule e) (extra : ℕ) :=
  max (2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor))
    (max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)))

theorem epochCopies_pos (S : SiteSchedule e) : 1 ≤ epochCopies S :=
  Nat.one_le_pow _ _ S.positiveFanIn

theorem epochCoverLoss_pos (S : SiteSchedule e) : 1 ≤ epochCoverLoss S :=
  Nat.one_le_pow _ _ (CoverScale.one_lt_factor (Cube D)).le

theorem epochGrowth_bounds (S : SiteSchedule e) (extra : ℕ) :
    1 ≤ epochGrowth S extra ∧ epochCopies S ≤ epochGrowth S extra ∧
    epochCoverLoss S ≤ epochGrowth S extra ∧ S.recordFactor ≤ epochGrowth S extra ∧
    epochRowFactor S ≤ epochGrowth S extra ∧ extra ≤ epochGrowth S extra := by
  have hc := epochCopies_pos S
  have hq := epochCoverLoss_pos S
  have h1 : epochCopies S ≤ 2 * epochCopies S * epochCoverLoss S :=
    (show epochCopies S ≤ 2*epochCopies S by omega).trans (Nat.le_mul_of_pos_right _ hq)
  have h2 : epochCoverLoss S ≤ 2 * epochCopies S * epochCoverLoss S :=
    Nat.le_mul_of_pos_left _ (by omega)
  let M := 2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor)
  have h3 : 2 * epochCopies S * epochCoverLoss S ≤ M :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 1+S.recordFactor ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : M ≤ epochGrowth S extra := le_max_left ..
  have h6 : max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)) ≤ epochGrowth S extra := le_max_right ..
  omega

/-- Conditions on the rational parameters picked before the stretch exponents. -/
structure EpochScales (S : SiteSchedule e) (a extra : ℕ) where
  /-- Exponent of the initial pack multiplicity. -/
  α : ℚ
  /-- Epoch rate per binary logarithm of processor length. -/
  τ : ℚ
  alpha_pos : 0 < α
  alpha_cube : (α : ℝ) * a < 1 / 10^6
  alpha_small : (α : ℝ) < 1/1000
  tau_pos : 0 < τ
  tau_small : (τ : ℝ) < α/100
  growth : (τ : ℝ) * Real.logb 2 (epochGrowth S extra) < α/10

/-- The same saving applies to every fixed positive subfactor of (7.1). -/
theorem EpochScales.rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    {c : ℕ} (hc : 1 ≤ c) (bound : c ≤ epochGrowth S extra) :
    (s.τ : ℝ)*Real.logb 2 c ≤ (s.α : ℝ)/10 := by
  have hτ : 0 ≤ (s.τ : ℝ) := by exact_mod_cast s.tau_pos.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
    (by exact_mod_cast (zero_lt_one.trans_le hc) : 0 < (c:ℝ))
    (by exact_mod_cast bound : (c:ℝ) ≤ epochGrowth S extra)
  exact (mul_le_mul_of_nonneg_left hlog hτ).trans s.growth.le

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduleWorkBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit PackedHistoryCircuit.Normalized Packing TeamScales Filter
open VPVNP.VerifierNetwork Shortening.Adaptive
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Combined Boolean-frame and public-profile pin budget at the actual rounded height. -/
def historyWorkAt (k b d Q : ℕ) (α τ growth A : ℝ) (n r : ℕ) : Prop :=
  let T := epochs τ n
  let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * TeamScales.width n α) * (logWidth r n : ℝ)^d
  ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
    ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
    everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
    (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
    (∀ j < b*T, Fintype.card (G j) ≤ U) →
    ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
      r * (n : ℝ)^(92/100:ℝ)

/-- Per-cell caps after external sewing, with the pre-sewing record counts. -/
def sewnWorkAt (α τ C A : ℝ) (d n r : ℕ) : Prop :=
  ∀ pub expanded : ℕ,
    (pub : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α →
    (expanded : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
    5*TeamScales.width n α*pub ≤ TeamScales.width n (1/100) ∧ 7*expanded ≤ TeamScales.width n (1/5)

/-- The instruction count of the linked evaluator on the source number of teams. -/
def evaluatorWorkAt (a d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  let R := teams α τ copies n
  ∀ N core publicSteps localSteps : ℕ,
    core ≤ 2048*(exterior (τ/5) r n+(R+1)^3+N+r+1) →
    (N:ℝ) ≤ A*RoutingISA.Evaluator.publicWork a α r n R →
    (publicSteps:ℝ) ≤ B*RoutingISA.Evaluator.publicWork a α r n R →
    (localSteps:ℝ) ≤ B*RoutingISA.Evaluator.localWork a d α (τ/5) r n R →
    core+publicSteps+localSteps ≤ ticks (τ/5) r n

/-- All three families of budgets hold for one admissible batch-size exponent,
which precedes the constants multiplying the measured costs. -/
structure WorkBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (d Q : ℕ) (ω : ℝ) : Prop where
  history : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω
    (historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) A)
  sewn : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω (sewnWorkAt s.α s.τ (epochGrowth S extra) A d)
  evaluator : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    AdmissibleRange ω (evaluatorWorkAt a d (epochCopies S) s.α s.τ A B)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

theorem EpochScales.copy_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by
  have h := s.rate (epochCopies_pos S) (epochGrowth_bounds S extra).2.1
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  linarith

/-- Exponents and uniform runtime estimates for the same normalized epoch
and fixed machine-size choices. The fourth and fifth integer parameters
bound the packet translator, independent of the later field chart. -/
structure JointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (E d Q A B j : ℕ) where
  /-- Largest admitted batch exponent. -/
  ω : ℝ
  /-- Exponent of the actual batch size. -/
  ρ : ℝ
  /-- Exponent of the candidate circuit size. -/
  σ : ℝ
  sigma_pos : 0 < σ
  sigma_rho : σ < ρ
  rho_omega : ρ < ω
  parse_gap : 3*ρ < (s.τ:ℝ)/20
  publicWork : WorkBudget s d Q ω
  geometry : GeometryBudget E d (epochCopies S) s.α s.τ ω
  program : ProgramBudget s.α s.τ E d ω
  machine : MachineBudget.{u} s.α s.τ E d A B j ω

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- Use the actual evaluator's 64-register sorter edge type. The subtotal
and occurrence words share the chosen RAM word capacity. -/
noncomputable def JointSchedule.physical (b : JointSchedule.{u} s E d Q A B j) : StretchSchedule :=
  physicalSchedule b.sigma_pos b.sigma_rho (epochCopies S) (epochCopies_pos S)
    (by exact_mod_cast s.tau_pos.le) s.copy_rate (by linarith [s.alpha_small]) 64 (E+1) (E+1) (E+1)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedPathFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m b : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {h H ν : ℝ} (p : SourcePath b e h H ν)

/-- The seed directory at a scheduled node contains all absolute tile and
relative bin pairs. -/
noncomputable def stageSeeds (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)))

/-- The public depth and integer range conditions of one scheduled physical
node, including the exact next rectangle allocated for its full seed list. -/
structure NodeRange (last high k : ℕ) (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ)
    (i : Fin b) (den cut : ℕ) : Prop where
  /-- The positive auxiliary depth used by the prepared motion. -/
  depth : ∃ d, 1 ≤ d ∧ p.asPath.depth last high (i.val+1)+1 = d+2*(p.pattern i).word
  /-- The input pack meets the geometric floor of its preparation. -/
  floor : (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1)
  /-- The deep input address meets the decoder cutoff. -/
  cutoff : cut ≤ p.asPath.depth last high i.val+1
  /-- Site identifiers of the saved successor. -/
  sites : V (i.val+1) = siteCapacity e (k*V i.val) (p.stageSeeds last high i)
  /-- Cable identifiers of the saved successor. -/
  cables : E (i.val+1) = edgeCapacity e (k*E i.val) (p.stageSeeds last high i)
  /-- The finite candidate denominator, input width and selector score fit. -/
  counts : den < 2^w ∧ k*W i < 2^w ∧
    packRunWidth (Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))) den k (W i) ≤ w
  /-- Both public rectangles, the seed list and the multiplied cable population fit. -/
  pointers : k*V i.val ≤ 2^w ∧ p.stageSeeds last high i ≤ 2^w ∧ V (i.val+1) ≤ 2^w ∧ E (i.val+1) ≤ 2^w ∧
    Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W i)+1) ≤ w

/-- The envelope used for one complete node, including the child validity
conjunction and all guessed histogram words. -/
noncomputable def nodeRows (last high k : ℕ) (V E : ℕ → ℕ) (i : Fin b) : ℕ :=
  k*V i.val + 2*(k*E i.val) +
    k*(Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))+1) + p.stageSeeds last high i+1

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The parse network fits at the largest admitted candidate size. The
geometric estimates use the exact rounded initial and terminal covers. -/
structure LengthBudget (b : JointSchedule.{u} s E d Q A B j) (cut n : ℕ) : Prop where
  replication : (n + stretch b.σ n + 2)^24 ≤ stretch b.ρ n
  parse : ((180000000*(n*stretch b.ρ n)*(Nat.clog 2 (2*n*stretch b.ρ n)+3)^3 : ℕ):ℝ) ≤
    volume s.τ (stretch b.ρ n) n
  teams : 3 ≤ b.physical.teamsPred n+1 ∧ (b.physical.teamsPred n+1:ℕ) ≤ (n:ℝ)^(2*(s.α:ℝ))
  cover : let r := stretch b.ρ n
    let start := CoverScale.initialDepth (Cube D) r n
    let finish := start-S.drop*epochs s.τ n
    S.floor+1 ≤ finish ∧ finish+S.drop*epochs s.τ n = start ∧
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) start ∧
    (CoverScale.sites (Cube D) start:ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) ∧
    (r:ℝ)*(n:ℝ)^(9/10-(s.α:ℝ)/10)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) finish
  offsets : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
  levels : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    let word := fun i => (S.source.pattern i).word
    (∀ t i, Shortening.PublicCapacity.seedDepth word S.last start t i ≤ start+1) ∧
    ∀ t < epochs s.τ n, ∀ i, ∃ z : ℕ, 1 ≤ z ∧
      z+2*word i = Shortening.PublicCapacity.seedDepth word S.last start t i ∧
      cut ≤ z+2*word i+2*word i ∧
      z+2*word i+2*word i =
        Shortening.Adaptive.Levels.level word (Shortening.PublicCapacity.terminalDepth word S.last start t) S.last i.val+1
  localCall : PacketBudgetAt A B j n (stretch b.ρ n)
  logs : (logWidth (stretch b.ρ n) n:ℝ)^d ≤ (n:ℝ)^((s.τ:ℝ)/2000)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedHistoryWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Shortening.Adaptive Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Actual source node family at one level of the outer copy tree. -/
noncomputable abbrev Nodes (start t w : ℕ) :=
  let high := S.high (EnrichedOuter.offset S start t)
  ∀ i : Fin S.rounds, S.source.Node S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w S.fanIn i

/-- Cost of a physical combining kernel using the very pins read by the
normalized execution, including all child conjunctions and guessed bits. -/
noncomputable def kernelWork {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :=
  let high := S.high (EnrichedOuter.offset S start t)
  let steps := S.source.namedKernels S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w nodes
  (steps i.val i.isLt).size + (2*S.fanIn+4) + Fintype.card (EnrichedOuter.Count S start t (fun _ => w) i.val)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized Packing TeamScales Epoch Cover
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical

universe u v w

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m}

/-- The actual public word and row families at every chosen history level,
their verified node evaluations and the total number of gates and guess pins. -/
def selectedReceiptAt (S : SiteSchedule e) {a extra : ℕ} (s : EpochScales S a extra)
    (C p n r : ℕ) : Prop :=
  let T := epochs s.τ n
  let start := CoverScale.initialDepth (Cube D) r n
  let width := 60*logWidth r n
  ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
    ∃ nodes : ∀ t : Fin T, Nodes S start t width,
      (∀ (t : Fin T) (i : Fin S.rounds),
        let high := S.high (EnrichedOuter.offset S start t)
        SourceTemplate.NodeRun.{u,v} (P := Shortening.Adaptive.Port S.fanIn (P t) i.val)
          (bits := Shortening.Adaptive.width (bits t) S.fanIn i.val)
          (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
          ((2*n*r)^2) (nodes t i)) ∧
      (∀ t i, kernelWork S (nodes t) i ≤ PackedHistoryCircuit.rowWork C (CoverScale.sites (Cube D) start)
        (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
      (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ)

end Diagonal

end BorderVNP
end Computability
end OAI

end


