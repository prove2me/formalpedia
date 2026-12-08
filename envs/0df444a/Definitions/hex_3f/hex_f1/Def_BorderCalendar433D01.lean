-- Prove2me | Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
-- name    : BorderCalendar433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:00:53.983089+00:00
-- url     : https://prove2.me/theorems/3ff1f07b-dda3-5eec-8f7d-62031aa0495e
-- title:
--   Locations and width budgets for signed scheduling
-- statement:
--   The input and output locations encode the grid, its seed tables and its headers. The width functions specify the room needed for a computation on a field chart. Adapted from OpenAI under Apache 2.0 to Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedDirectoryRoom.lean

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Cube.Padding.Banks
end OAI.Computability.BorderVNP.Cube.Padding.Banks
namespace OAI.Computability.BorderVNP.Cube.Scatter.Assignment
end OAI.Computability.BorderVNP.Cube.Scatter.Assignment
namespace OAI.Computability.BorderVNP.Cube.TeamRowSources
end OAI.Computability.BorderVNP.Cube.TeamRowSources
namespace OAI.Computability.VPVNP.PrimedStackRAM
end OAI.Computability.VPVNP.PrimedStackRAM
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
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CoverDeckRoutingWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A word in the fixed list of right-multiplication generators with the
indicated length bound and product in the integral quaternion unit group. -/
def HasWord (S : Finset Orderˣ) (n : ℕ) (g : Orderˣ) : Prop :=
  ∃ w : List Orderˣ, (∀ s ∈ w, s ∈ S) ∧ w.length ≤ n ∧ w.prod = g

/-- Concatenating two words adds their length bounds. -/
theorem HasWord.mul {S : Finset Orderˣ} {n m : ℕ} {x y : Orderˣ}
    (hx : HasWord S n x) (hy : HasWord S m y) : HasWord S (n+m) (x*y) := by
  obtain ⟨u,hu,lu,rfl⟩ := hx
  obtain ⟨v,hv,lv,rfl⟩ := hy
  exact ⟨u++v,fun s h => (List.mem_append.mp h).elim (hu s) (hv s),
    by simpa only [List.length_append] using Nat.add_le_add lu lv, List.prod_append⟩

/-- A word over a symmetric set can be inverted at the same length. -/
theorem HasWord.inv {S : Finset Orderˣ} (hs : ∀ s ∈ S, s⁻¹ ∈ S) {n : ℕ} {x : Orderˣ}
    (hx : HasWord S n x) : HasWord S n x⁻¹ := by
  obtain ⟨u,hu,lu,rfl⟩ := hx
  refine ⟨(u.map (·⁻¹)).reverse, ?_, by simpa using lu, (List.prod_inv_reverse u).symm⟩
  intro s h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  exact hs _ (hu _ hv)

/-- Increasing a word budget preserves its witness. -/
theorem HasWord.mono {S : Finset Orderˣ} {n m : ℕ} {x : Orderˣ} (h : HasWord S n x)
    (hn : n ≤ m) : HasWord S m x := by
  obtain ⟨u,hu,lu,hx⟩ := h
  exact ⟨u,hu,lu.trans hn,hx⟩

/-- A single generator gives a word of length one. -/
theorem HasWord.single {S : Finset Orderˣ} {x : Orderˣ} (h : x ∈ S) : HasWord S 1 x :=
  ⟨[x], by simpa using h, by simp, by simp⟩

/-- A multiple of an individual basis direction in the imaginary residue module. -/
def axis (i : Fin 3) (t : ZMod 7) : Layer :=
  if i = 0 then (t,0,0) else if i = 1 then (0,t,0) else (0,0,t)

/-- The imaginary coordinates of the quaternion bracket modulo seven. -/
def bracket (x y : Layer) : Layer :=
  (-6 * (x.2.1 * y.2.2 - x.2.2 * y.2.1),
   -4 * (x.2.2 * y.1 - x.1 * y.2.2),
   2 * (x.1 * y.2.1 - x.2.1 * y.1))

theorem residues_bracket (x y : Order) :
    residues (x*y-y*x) = bracket (residues x) (residues y) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  ext <;> simp [residues, bracket, QuaternionAlgebra.mk_mul_mk] <;> ring

theorem axis_bracket : ∀ (i : Fin 3) (t : ZMod 7),
    ∃ j k : Fin 3, ∃ r s : ZMod 7, bracket (axis j r) (axis k s) = axis i t := by decide

/-- A group commutator has the bracket as its leading residue. -/
theorem commutator_lift (d e : ℕ) (x : gamma (d+2)) (y : gamma (e+2)) :
    ∃ z : gamma (d+e+4), z.val = x.val*y.val*x.val⁻¹*y.val⁻¹ ∧
      (leading (d+e+3) z).toAdd =
        bracket (leading (d+1) x).toAdd (leading (e+1) y).toAdd := by
  let a := coefficient (d+2) x
  let b := coefficient (e+2) y
  have ha : x.val.val = atDepth (d+2) a := coefficient_spec _ x
  have hb : y.val.val = atDepth (e+2) b := coefficient_spec _ y
  obtain ⟨c,hc,hr⟩ := depth_commutator (d+1) (e+1) a b (ha ▸ x.2.1) (hb ▸ y.2.1)
  rw [show d+1+(e+1)+2 = d+e+4 by omega] at hc
  let g := x.val*y.val*x.val⁻¹*y.val⁻¹
  have hg : (g : Order) = atDepth (d+e+4) c := by
    simp only [g, Units.val_mul, inverse_star _ x.2.1, inverse_star _ y.2.1, ha, hb]
    exact hc
  have hm : norm (g : Order) = 1 := by
    simp only [g, Units.val_mul, norm_mul, inverse_star _ x.2.1, inverse_star _ y.2.1,
      norm_star, x.2.1, y.2.1, one_mul]
  let z : gamma (d+e+4) := ⟨g, hm, c, hg⟩
  have hz : coefficient (d+e+4) z = c :=
    atDepth_inj _ ((coefficient_spec _ z).symm.trans hg)
  refine ⟨z,rfl,?_⟩
  change residues (coefficient (d+e+4) z) = bracket (residues a) (residues b)
  rw [hz,residues_congr hr,residues_bracket]

/-- If the fixed symmetric generating list contains one lift for each basis
multiple at depths two and three, then all higher depths have quadratic-length
words. Each recursively constructed word is in the actual congruence subgroup. -/
theorem axis_word (S : Finset Orderˣ) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (base : ∀ d ≤ 1, ∀ (i : Fin 3) (t : ZMod 7), ∃ x : gamma (d+2),
      x.val ∈ S ∧ (leading (d+1) x).toAdd = axis i t) (d : ℕ) (i : Fin 3) (t : ZMod 7) :
    ∃ x : gamma (d+2), HasWord S ((d+1)^2) x.val ∧ (leading (d+1) x).toAdd = axis i t := by
  induction d using Nat.strong_induction_on generalizing i t with
  | h d ih =>
    by_cases hd : d ≤ 1
    · obtain ⟨x,hx,hr⟩ := base d hd i t
      exact ⟨x, (HasWord.single hx).mono (Nat.one_le_pow 2 _ (by omega)), hr⟩
    · let e := (d-2)/2
      let f := (d-1)/2
      have he : e < d := by dsimp [e]; omega
      have hf : f < d := by dsimp [f]; omega
      have hsplit : d = e+f+2 := by dsimp [e,f]; omega
      obtain ⟨j,k,r,s,hbr⟩ := axis_bracket i t
      obtain ⟨x,hx,lx⟩ := ih e he j r
      obtain ⟨y,hy,ly⟩ := ih f hf k s
      obtain ⟨z,hz,lz⟩ := commutator_lift e f x y
      rw [lx,ly,hbr] at lz
      have hb : (e+1)^2 + (f+1)^2 + (e+1)^2 + (f+1)^2 ≤ (e+f+2+1)^2 := by
        have hef : e ≤ f := by dsimp [e,f]; omega
        have hfe : f ≤ e+1 := by dsimp [e,f]; omega
        have hsq := Nat.pow_le_pow_left (Nat.succ_le_succ hef) 2
        have hlarge := Nat.pow_le_pow_left (show 2*(f+1) ≤ e+f+2+1 by omega) 2
        nlinarith
      rw [hsplit]
      refine ⟨z, ?_,lz⟩
      rw [hz]
      exact (((hx.mul hy).mul (hx.inv hs)).mul (hy.inv hs)).mono hb

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckRouting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

theorem base_words (d : ℕ) (hd : d ≤ 1) (i : Fin 3) (t : ZMod 7) :
    ∃ x : gamma (d+2), x.val ∈ routingGenerators ∧ (leading (d+1) x).toAdd = axis i t := by
  classical
  let k : Fin 2 := ⟨d, by omega⟩
  let r := axis i t
  refine ⟨liftBase k r, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
  · exact Finset.mem_image.mpr ⟨(k,r), Finset.mem_univ _, rfl⟩
  · exact congrArg Multiplicative.toAdd (leading_surj d (.ofAdd r)).choose_spec

theorem correct_first (g : gamma 1) :
    ∃ s : Orderˣ, HasWord routingGenerators 1 s ∧ s⁻¹*g.val ∈ gamma 2 := by
  classical
  let r := (leading 0).rangeRestrict g
  let s := liftFirst r
  have h : leading 0 s = leading 0 g :=
    congrArg Subtype.val ((leading 0).rangeRestrict_surjective r).choose_spec
  have hn := ((leading 0).eq_iff.mp h.symm)
  rw [leading_kernel] at hn
  refine ⟨s.val, HasWord.single (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)), hn⟩
  exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

theorem correct_layer (d : ℕ) (g : gamma (d+2)) :
    ∃ x : gamma (d+2), HasWord routingGenerators (3*(d+1)^2) x.val ∧
      x.val⁻¹ * g.val ∈ gamma (d+3) := by
  let r := (leading (d+1) g).toAdd
  obtain ⟨a,ha,la⟩ := axis_word _ routingGenerators_inv base_words d 0 r.1
  obtain ⟨b,hb,lb⟩ := axis_word _ routingGenerators_inv base_words d 1 r.2.1
  obtain ⟨c,hc,lc⟩ := axis_word _ routingGenerators_inv base_words d 2 r.2.2
  refine ⟨a*b*c, ?_, ?_⟩
  · exact ((ha.mul hb).mul hc).mono (by omega)
  · have he : leading (d+1) g = leading (d+1) (a*b*c) := by
      apply Multiplicative.toAdd.injective
      simp only [(leading (d+1)).map_mul]
      change r = ((leading (d+1) a).toAdd + (leading (d+1) b).toAdd) +
        (leading (d+1) c).toAdd
      rw [la,lb,lc]
      simp [axis]
    have h := (leading (d+1)).eq_iff.mp he
    rw [leading_kernel] at h
    exact h

/-- Successive residue corrections produce a word whose product represents the
given element modulo `Γ(d+2)`, of length at most `1 + 3*d^3`. -/
theorem routing_word (d : ℕ) (g : gamma 1) :
    ∃ x : Orderˣ, HasWord routingGenerators (1+3*d^3) x ∧ x⁻¹*g.val ∈ gamma (d+2) := by
  induction d with
  | zero => simpa using correct_first g
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := ih
    let r : gamma (d+2) := ⟨x⁻¹*g.val,hr⟩
    obtain ⟨y,hy,hs⟩ := correct_layer d r
    have hb : 1 + 3*d^3 + 3*(d+1)^2 ≤ 1 + 3*(d+1)^3 := calc
      _ ≤ 1 + 3*d^3 + 3*(d+1)^2 + (6*d^2+3*d) := Nat.le_add_right ..
      _ = _ := by ring
    refine ⟨x*y.val, (hx.mul hy).mono hb, ?_⟩
    simpa only [mul_inv_rev,mul_assoc] using hs

theorem lift_word (w : List Orderˣ) (hw : ∀ s ∈ w, s ∈ routingGenerators) :
    ∃ l : List (gamma 1), (∀ s ∈ l, s.val ∈ routingGenerators) ∧
      l.length = w.length ∧ l.prod.val = w.prod := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons s w ih =>
    have hs := hw s List.mem_cons_self
    obtain ⟨l,hl,ll,pl⟩ := ih fun t ht => hw _ (List.mem_cons_of_mem s ht)
    refine ⟨(⟨s, routingGenerators_mem s hs⟩ : gamma 1) :: l, ?_, by simp [ll], ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hs
      · exact hl _ h
    · simp only [List.prod_cons, Subgroup.coe_mul,pl]

/-- Lemma 5.1, the diameter bound in the actual deck quotient. Starting at any
tile, right multiplication by at most `1 + 3*d^3` generators reaches any other
tile at level `d+2`. The same fixed symmetric alphabet serves every level. -/
theorem deck_diameter (d : ℕ) (start target : Deck (d+2)) :
    ∃ w : List (gamma 1), (∀ s ∈ w, s.val ∈ routingGenerators) ∧
      w.length ≤ 1+3*d^3 ∧ start * (w.prod : Deck (d+2)) = target := by
  let Q := QuotientGroup.mk' ((gamma (d+2)).subgroupOf (gamma 1))
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective ((gamma (d+2)).subgroupOf (gamma 1))
    (start⁻¹ * target)
  obtain ⟨x,⟨w,hw,lw,rfl⟩,h⟩ := routing_word d g
  obtain ⟨v,hv,lv,pv⟩ := lift_word w hw
  refine ⟨v,hv,lv ▸ lw,?_⟩
  have he : Q g = Q v.prod := by
    apply Q.eq_iff.mpr
    rw [QuotientGroup.ker_mk']
    change v.prod.val⁻¹*g.val ∈ gamma (d+2)
    rwa [pv]
  change start * Q v.prod = target
  rw [← he,hg,mul_inv_cancel_left]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

variable {α : Type*}

variable {cap : ℕ}

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LeafBijection
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An assignment of every terminal occurrence to a distinct query slot with its label. -/
abbrev LeafBijection {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :=
  { e : Fin l.length ≃ Fin m // ∀ i, l.get i = q (e i) }

namespace LeafBijection

theorem exists_equiv_of_perm {V : Type*} {l r : List V} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons a l r _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv r.length).symm, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap a b l =>
    let z : Fin (l.length + 2) := 0
    let o : Fin (l.length + 2) := (0 : Fin (l.length + 1)).succ
    refine ⟨Equiv.swap z o, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [show (0 : Fin (l.length + 2)) = z from rfl, Equiv.swap_apply_left]
      rfl
    · rw [show (0 : Fin (l.length + 1)).succ = o from rfl, Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [z]) (fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h))]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

/-- Assignments exist exactly for the multiset of terminals selected by the query. -/
theorem nonempty_iff {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :
    Nonempty (LeafBijection l q) ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  rw [Multiset.coe_eq_coe]
  constructor
  · rintro ⟨⟨e, he⟩⟩
    have hlen : l.length = m := by simpa using Fintype.card_congr e
    subst m
    have h : l.get = q ∘ e := funext he
    have hw : l = List.ofFn (q ∘ e) := (List.ofFn_get l).symm.trans (congrArg List.ofFn h)
    exact (congrArg (fun w => w.Perm (List.ofFn q)) hw).mpr (Equiv.Perm.ofFn_comp_perm e q)
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_perm h
    refine ⟨⟨e.trans (finCongr List.length_ofFn), fun i => ?_⟩⟩
    exact (he i).trans (List.get_ofFn q (e i))

/-- Distinct query labels determine the assignment at every terminal occurrence. -/
theorem subsingleton_of_injective {V : Type*} {m : ℕ} (l : List V)
    {q : Fin m → V} (hq : Function.Injective q) : Subsingleton (LeafBijection l q) :=
  ⟨fun a b => Subtype.ext <| Equiv.ext fun i => hq ((a.2 i).symm.trans (b.2 i))⟩

end LeafBijection
end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseGrammar
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

variable (G : ParseGrammar R V H n)

/-- Expansion of the state polynomial as a sum over the actual ordered parse trees.
The multiplicative terminal monomial reads the leaves in their left-to-right order. -/
theorem eval_eq_sum (d : Fin n) (h : H) :
    G.eval d h = ∑ p : OrderedParse V H d.val,
      C (G.weight d h p) * (p.leaves.map (X (R := R))).prod := by
  classical
  apply G.eval_eq_of_recurrence
    (fun d h ↦ ∑ p : OrderedParse V H d.val, C (G.weight d h p) * (p.leaves.map X).prod)
  · rintro ⟨d, hd⟩ h rfl
    rw [← (OrderedParse.leafEquiv (V := V) (H := H)).symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change C (G.weight ⟨0, hd⟩ h (.leaf v)) * (List.map X [v]).prod = _
    simp
  · rintro ⟨k, hk⟩ h hpos
    cases k with
    | zero => exact (hpos rfl).elim
    | succ k =>
      rw [← (OrderedParse.nodeEquiv (V := V) (H := H) k).symm.sum_comp]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change C (G.weight ⟨k+1, hk⟩ h (.node b i j l r)) *
        (List.map X (l.leaves ++ r.leaves)).prod = _
      simp only [weight_node, map_mul, List.map_append, List.prod_append]
      ac_rfl

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open TeamScales Filter

/-- A simultaneous bound for the initialization, all trial scores and the commit scans.
The alphabet factor allows the three nested loops over a candidate and an ordered bin. -/
def scanEnvelope (K cells degree Z : ℕ) : ℕ := K*(cells+1)*(degree+1)*(Z+1)^6

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeBalancing
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- The required labels at a finite set of cells. Values off that set are ignored. -/
structure Pattern (C L : Type*) where
  /-- Cells whose labels are prescribed. -/
  sites : Finset C
  /-- The prescribed label at each participating cell. -/
  value : C → L

/-- A bit's zero-or-one contribution at a given full labeling. -/
def hit (p : Pattern C L) (x : C → L) : ℝ := if ∀ c ∈ p.sites, x c = p.value c then 1 else 0

/-- Probability of hitting the specified labels under uniform independent sampling. -/
noncomputable def chance (p : Pattern C L) : ℝ := (Fintype.card L : ℝ)⁻¹ ^ p.sites.card

/-- A finite product with `k` prescribed labels has density `|L|^(-k)`. -/
theorem expect_hit (p : Pattern C L) : (𝔼 x, hit p x) = chance p := by
  classical
  let fibers (c : C) := if c ∈ p.sites then {p.value c} else (univ : Finset L)
  have mem (x : C → L) : x ∈ Fintype.piFinset fibers ↔ ∀ c ∈ p.sites, x c = p.value c := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h c hc; simpa [fibers,hc] using h c
    · intro h c; by_cases hc : c ∈ p.sites <;> simp [fibers,hc,h]
  have hcard : (Fintype.piFinset fibers).card = Fintype.card L ^ p.sitesᶜ.card := by
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ c : C, (if c ∈ p.sitesᶜ then Fintype.card L else 1) := by
        apply prod_congr rfl
        intro c _; by_cases h : c ∈ p.sites <;> simp [fibers, h]
      _ = _ := by rw [Fintype.prod_ite_mem]; simp
  have htot : p.sitesᶜ.card + p.sites.card = Fintype.card C := by
    simp
  have hpos : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [hit, ← mem, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hcard,
    Fintype.card_fun, Nat.cast_pow, chance, ← htot, pow_add, inv_pow]
  field_simp
  push_cast
  rfl

variable {E : Type*} [Fintype E]

/-- Total number of bits whose prescribed cell labels match. -/
def load (p : E → Pattern C L) (x : C → L) : ℝ := ∑ i, hit (p i) x

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L E A : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]
  [Fintype E] [Fintype A]

/-- The two endpoint prescriptions for one oriented cable bit. -/
def cable (src dst : E → C) (u v : L) (e : E) : Pattern C L :=
  ⟨{src e, dst e}, fun c ↦ if c = src e then u else v⟩

/-- The label required at the receiving cell of a single data bit. -/
def datum (recv : A → C) (u : L) (b : A) : Pattern C L := ⟨{recv b}, fun _ ↦ u⟩

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeConditioning
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Keep the labels of the fixed cells and assign the free cells using `y`. -/
def fill (s : Finset C) (x y : C → L) (c : C) : L := if c ∈ s then x c else y c

/-- Conditional probability of a bit-pattern given labels on a fixed set. -/
noncomputable def pinnedChance (p : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℝ)⁻¹ ^ (p.sites \ s).card else 0

def freePart (p : Pattern C L) (s : Finset C) : Pattern C L :=
  ⟨p.sites \ s, p.value⟩

omit [Fintype L] [Nonempty L] in
theorem split_hit (p : Pattern C L) (s : Finset C) (x y : C → L) :
    hit p (fill s x y) =
      if ∀ c ∈ p.sites ∩ s, x c = p.value c then hit (freePart p s) y else 0 := by
  have iff : (∀ c ∈ p.sites, fill s x y c = p.value c) ↔
      (∀ c ∈ p.sites ∩ s, x c = p.value c) ∧ (∀ c ∈ p.sites \ s, y c = p.value c) := by
    constructor
    · intro h
      exact ⟨fun c hc ↦ by simpa [fill,(mem_inter.mp hc).2] using h c (mem_inter.mp hc).1,
        fun c hc ↦ by simpa [fill,(mem_sdiff.mp hc).2] using h c (mem_sdiff.mp hc).1⟩
    · rintro ⟨h₁,h₂⟩ c hc
      by_cases hs : c ∈ s
      · simpa [fill,hs] using h₁ c (mem_inter.mpr ⟨hc,hs⟩)
      · simpa [fill,hs] using h₂ c (mem_sdiff.mpr ⟨hc,hs⟩)
  simp only [hit, freePart, iff]; split_ifs <;> simp_all

/-- The conditional mean uses only the pattern's own cell labels and the
number of them still unfixed. -/
theorem expect_pinned_hit (p : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y)) = pinnedChance p s x := by
  simp_rw [split_hit]
  by_cases h : ∀ c ∈ p.sites ∩ s, x c = p.value c
  · simp only [pinnedChance,ite_eq_left h,expect_hit,chance,freePart]
  · simp only [pinnedChance,ite_eq_right h,Fintype.expect_const]

variable {E : Type*} [Fintype E]

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDeclaration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {E R : Type*} [Fintype E] [Fintype R] [DecidableEq R] {n : ℕ}

/-- Pair subtotals with rows defined by the proposed coordinate. The row type
can, in particular, be the unordered pairs of alphabet symbols including repetitions. -/
def subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i : Fin (n+1)) (r : R) (j : Fin (n+1)) :=
  ∑ e : E, if row i e = r then cross e j else 0

/-- Every packet and singleton contributes to exactly one row. -/
theorem sum_subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ∑ r : R, subtotals row cross i r j = ∑ e, cross e j := by
  unfold subtotals
  rw [Finset.sum_comm]
  simp

/-- A passing declaration satisfies every local row check and the public least-minimizer rule. -/
def passes (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (decl : Fin (n+1) × (R → Fin (n+1) → ℕ)) : Prop :=
  (∀ r j, decl.2 r j = subtotals row cross decl.1 r j) ∧
    decl.1 = firstMinimum (fun j ↦ ∑ r, decl.2 r j)

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeCableChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] {z : ℕ}

/-- Individual bit positions of compressed public descriptors. -/
abbrev Bits {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)

/-- Summing over individual bits of a descriptor is multiplication by its width. -/
theorem sum_bits {I : Type*} [Fintype I] (w : I → ℕ) (f : I → ℝ) :
    (∑ i : Bits w, f i.1) = ∑ i : I, (w i : ℝ)*f i := by
  rw [Fintype.sum_sigma]; simp

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeams
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The new load vector after assigning a group to a minimum-load team. -/
def assignGroup {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) : Fin (r+1) → ℚ :=
  fun j ↦ x j + if j = firstMinimum x then w else 0

/-- Traverse the group weights in the declared order. -/
def assignGroups {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) : Fin (r+1) → ℚ :=
  ws.foldl assignGroup x

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Section 8.2's joint group weight, expressed in millionths of one word. -/
def scaledWeight (shared data raw : ℕ) : ℕ := 1000000*(shared+data)+raw

/-- Interpret the stored integer in the original rational units. -/
def unscale (x : ℕ) : ℚ := (x : ℚ)/1000000

/-- Team loads after the first `k` groups, measured in millionths of a word. -/
def loads (r : ℕ) (ws : ℕ → ℕ) : ℕ → Fin (r+1) → ℕ
  | 0 => fun _ => 0
  | k+1 => let x := loads r ws k; let team := firstMinimum x
           Function.update x team (x team + ws k)

/-- Public owner recorded when group `k` enters the schedule. -/
def owner (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) := firstMinimum (loads r ws k)

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedDigits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Insert a digit at the place with weight `place`, retaining both parts of the old address. -/
def insertDigit (radix place digit tail : ℕ) : ℕ :=
  tail % place + place * (digit + radix * (tail / place))

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingParallel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Independent tensor contraction is multiplication on disjoint external slots. -/
theorem parallel_value (N : I → Network D P bits) (T : ∀ i, (N i).Tables K)
    (x : Ports (fun ip : I × P => bits ip.2)) :
    (parallel N).value (parallelTables N T) x = ∏ i, (N i).value (T i) (fun p => x (i,p)) := by
  classical
  let e : (parallel N).Assignment ≃ (∀ i, (N i).Assignment) := Equiv.piCurry fun i (b : (N i).Edge) => Fin ((N i).width b) → Bool
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.prod_sigma

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

variable {R : Type*} [CommSemiring R]

/-- Assignments on the wires that remain exposed in the cell network. -/
abbrev CrossingAssignment := ∀ e : N.CrossingEdge cell, Fin (N.width e.val) → Bool

/-- Splitting all cable assignments into the public cables and the private cables of each
cell is a bijection, including loops and zero-width cables. -/
noncomputable def cellAssignmentEquiv :
    N.Assignment ≃ N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun pair e :=
    if h : cell (N.src e) = cell (N.dst e) then pair.2 _ ⟨e, rfl, h.symm⟩ else pair.1 ⟨e,h⟩
  left_inv a := by
    funext e
    dsimp only
    split <;> rfl
  right_inv pair := by
    apply Prod.ext
    · funext e; simp only [dite_eq_right e.property]
    · funext c e
      have he := e.property.1.trans e.property.2.symm
      dsimp only
      rw [dite_eq_left he]
      obtain ⟨e, hsrc, hdst⟩ := e
      subst c
      rfl

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCellEntries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {Param Gadget E : Type*} [CommSemiring E]

/-- Each used gadget position contributes one to its own counter, even if
the entry at that position is zero in the chosen field. -/
noncomputable def gadget (g : Gadget) : Entry Param Gadget := passed 0 (Finsupp.single g 1)

/-- Entry of the unary polynomial table on its supplied input bit. -/
noncomputable def unary (p : Param) (j : ℕ) (b : Bool) : Entry Param Gadget :=
  if b then passed (Finsupp.single p (2 ^ j)) 0 else 1

/-- Multiply entries after reconstructing the gadget coefficient. No
parameter need have a value in the field at the boundary. -/
noncomputable def interpret (value : Gadget → E) : Entry Param Gadget →*₀ MvPolynomial Param E :=
  WithZero.lift' {
    toFun := fun z => monomial z.toAdd.1 (z.toAdd.2.prod (fun g n => value g ^ n))
    map_one' := by change monomial 0 _ = _; simp
    map_mul' := by
      intro a b
      change monomial (a.toAdd.1 + b.toAdd.1)
        ((a.toAdd.2 + b.toAdd.2).prod (fun g n => value g ^ n)) = _
      rw [monomial_mul, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add ..)] }

/-- Reading a passing tag recovers exactly the reconstructed formal monomial. -/
theorem interpret_passed (value : Gadget → E) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    interpret value (passed μ δ) = monomial μ (δ.prod fun g n => value g ^ n) := rfl

/-- The tagged version of an original polynomial unary table. -/
theorem interpret_unary (value : Gadget → E) (p : Param) (j : ℕ) (b : Bool) :
    interpret value (unary p j b) = if b then X p ^ (2 ^ j) else 1 := by
  cases b <;> simp [unary, interpret_passed, X_pow_eq_monomial]

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Read and multiply all local tagged factors at their actual incidences. -/
noncomputable def assignmentEntry (tags : N.Tables (Entry Param Gadget))
    (inside : N.Assignment) (outside : Ports bits) : Entry Param Gadget :=
  ∏ v, N.read tags inside outside v

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The tagged product read by one cell, with local wire variables supplied
once via the split of its private and public edge names. -/
noncomputable def cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c},
    N.read tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x v.val

/-- Multiplying the per-cell counter records recovers the complete assignment
record. No bit on an edge internal to one cell is counted in another. -/
theorem prod_cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) :
    (∏ c, cellEntry N cell tags exterior interior x c) =
      assignmentEntry N tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x := by
  exact Fintype.prod_fiberwise cell _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Q : Type} [Fintype Q] (source target : Q → N.Site) (H : ℕ)

variable {N source target H}

namespace ChannelPacking

variable (c : N.ChannelPacking source target H)

/-- Fill used addresses from the private assignment, and all other addresses with zero. -/
noncomputable def pack (a : N.Assignment) : (N.uniformGrid source target H).Assignment :=
  fun q i => Function.extend c.address (fun p => a p.1 p.2) (fun _ => false) (q,i)

/-- Read every private wire word at its address on the assigned public cable. -/
noncomputable def unpack (z : (N.uniformGrid source target H).Assignment) : N.Assignment :=
  fun e i => z (c.channel e) (c.address ⟨e,i⟩).2

/-- Packing and then reading a private wire recovers its entire word. -/
theorem unpack_pack (a : N.Assignment) : c.unpack (c.pack a) = a := by
  funext e i
  exact c.address.injective.extend_apply (fun p => a p.1 p.2) (fun _ => false) ⟨e,i⟩

/-- The unused positions of this channel must carry zero. -/
def ZeroPad (q : Q) (word : Fin H → Bool) : Prop :=
  ∀ i, (q,i) ∉ Set.range c.address → word i = false

/-- A padded global assignment is precisely the packed version of its private words. -/
theorem zeroPad_iff (z : (N.uniformGrid source target H).Assignment) :
    (∀ q, c.ZeroPad q (z q)) ↔ z = c.pack (c.unpack z) := by
  constructor
  · intro hz
    funext q i
    by_cases h : (q,i) ∈ Set.range c.address
    · obtain ⟨p, hp⟩ := h
      change Function.uncurry z (q,i) = Function.extend c.address _ _ (q,i)
      rw [← hp, c.address.injective.extend_apply]
      rfl
    · exact (hz q i h).trans (Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) h).symm
  · intro hz q i hi
    rw [show z q i = c.pack (c.unpack z) q i from congrFun (congrFun hz q) i]
    exact Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) hi

variable {R : Type*} [CommSemiring R]

/-- At a cell each incident cable is checked for zero padding. The cell then evaluates
its original table on its incident subwords and its own external ports. -/
noncomputable def tables (table : N.Tables R) : (N.uniformGrid source target H).Tables R :=
  fun v a x =>
    if ∀ q : {q : Q // source q = v ∨ target q = v}, c.ZeroPad q.val (a q) then
      table v (fun e i => a ⟨c.channel e.val,
        e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x
    else 0

theorem prod_tables (table : N.Tables R) (z : (N.uniformGrid source target H).Assignment)
    (x : Ports bits) :
    (∏ v, (N.uniformGrid source target H).read (c.tables table) z x v) =
      if ∀ q, c.ZeroPad q (z q) then ∏ v, N.read table (c.unpack z) x v else 0 := by
  classical
  by_cases h : ∀ q, c.ZeroPad q (z q)
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro v _
    exact ite_eq_left (fun q : {q : Q // source q = v ∨ target q = v} => h q.val)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨q,hq⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (source q))
    exact ite_eq_right (fun hall => hq (hall ⟨q, Or.inl rfl⟩))

/-- Bundling parallel fine wires into one padded cable per allowed directed neighbor
preserves every tensor entry, in particular over any polynomial semiring of private entries. -/
theorem value_uniformGrid (table : N.Tables R) (x : Ports bits) :
    (N.uniformGrid source target H).value (c.tables table) x = N.value table x := by
  classical
  unfold value
  simp_rw [c.prod_tables]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun z => ∀ q, c.ZeroPad q (z q)) =
      Finset.univ.image c.pack := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨c.unpack z, ((c.zeroPad_iff z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact (c.zeroPad_iff _).mpr (congrArg c.pack (c.unpack_pack a).symm)
  have inj : Function.Injective c.pack := fun a b hab =>
    (c.unpack_pack a).symm.trans ((congrArg c.unpack hab).trans (c.unpack_pack b))
  rw [himg, Finset.sum_image inj.injOn]
  simp_rw [c.unpack_pack]

end ChannelPacking

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

variable {K : Type*} [CommSemiring K]

theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseFanout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open scoped BigOperators Classical
open Crossing

namespace Layout

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]
variable (L : Layout X W T)

variable {R : Type*} [CommSemiring R]

/-- The original contraction, summed over the private variables only. -/
noncomputable def contract (f : L.Factors R) (x : X → Bool) : R :=
  ∑ w : W → Bool, ∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1

/-- The unique wire assignment induced by the original variable values. -/
def wires (x : X → Bool) (w : W → Bool) : L.network.Assignment :=
  fun e _ => Sum.elim (fun j : L.Spine => Sum.elim x w j.1)
    (fun j : L.Use => Sum.elim x w j.1) e

noncomputable def extract (a : L.network.Assignment) (j : W) : Bool :=
  a (.inl ⟨.inr j, 0⟩) 0

def Consistent (x : X → Bool) (a : L.network.Assignment) : Prop :=
  (∀ i : X, a (.inl ⟨.inl i,0⟩) 0 = x i) ∧ ∀ j : L.Use,
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inl ⟨j.1,j.2.succ⟩) 0 ∧
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inr j) 0

theorem consistent_wires (x : X → Bool) (w : W → Bool) :
    L.Consistent x (L.wires x w) := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem wires_extract (x : X → Bool) (a : L.network.Assignment)
    (h : L.Consistent x a) : L.wires x (L.extract a) = a := by
  have hc (u : X ⊕ W) (i : Fin (L.fanout u + 1)) :
      Sum.elim x (L.extract a) u = a (.inl ⟨u,i⟩) 0 := by
    induction i using Fin.induction with
    | zero => cases u with
      | inl j => exact (h.1 j).symm
      | inr j => rfl
    | succ i ih => exact ih.trans (h.2 ⟨u,i⟩).1
  funext e b
  have hb : b = 0 := Subsingleton.elim ..
  subst b
  cases e with
  | inl j => exact hc j.1 j.2
  | inr j => exact (hc j.1 j.2.castSucc).trans (h.2 j).2

theorem product_read (f : L.Factors R) (x : X → Bool) (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if L.Consistent x a then ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0 := by
  classical
  simp only [network, Network.read, Fintype.prod_sum_type, tables, Finset.prod_const_one,
    mul_one, Consistent]
  simp [Finset.prod_boole, ← ite_and, mul_ite]
  congr 1
  exact propext and_comm

/-- Summing the network wires gives exactly the original contraction, over any commutative
semiring. Copying a variable adds no multiplicity. -/
theorem network_value (f : L.Factors R) (x : X → Bool) :
    L.network.value (L.tables f) (fun i _ => x i) = L.contract f x := by
  classical
  trans ∑ a : L.network.Assignment, if L.Consistent x a then
    ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0
  · unfold Network.value
    apply Finset.sum_congr _ fun a _ => L.product_read f x a
    ext
    simp
  unfold contract
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => L.extract a) (fun w _ => L.wires x w)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.consistent_wires ..⟩
  · intro a h; exact L.wires_extract x a (Finset.mem_filter.mp h).2
  · intro _ _; rfl
  · intro a h
    have hw := L.wires_extract x a (Finset.mem_filter.mp h).2
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg (f t)
    funext i
    exact (congrFun (congrFun hw (.inr (L.slots.symm ⟨t,i⟩))) 0).symm

end Layout
end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseFanoutBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Layout

open scoped Classical

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]

variable (L : Layout X W T)

/-- An external pin or one of the two ends of an internal edge. -/
abbrev Endpoint := X ⊕ (L.Edge × Bool)

/-- Vertex incident to an endpoint; `true` denotes the destination. -/
noncomputable def incident : L.Endpoint → L.Site
  | .inl x => .inr (.inl (.inl x))
  | .inr (e,b) => if b then L.network.dst e else L.network.src e

/-- The candidate endpoints of a site, including the first and last link of each chain. -/
noncomputable def sitePorts : L.Site → Finset L.Endpoint
  | .inl t => Finset.univ.image (fun i : Fin (L.arity t) => .inr (.inr (L.slots.symm ⟨t,i⟩), true))
  | .inr (.inl (.inl x)) => {.inl x, .inr (.inl ⟨.inl x, 0⟩, false)}
  | .inr (.inl (.inr w)) => {.inr (.inl ⟨.inr w, 0⟩, false)}
  | .inr (.inr (.inl ⟨u,i⟩)) => {
      .inr (.inl ⟨u,i.castSucc⟩,true), .inr (.inl ⟨u,i.succ⟩,false), .inr (.inr ⟨u,i⟩,false)}
  | .inr (.inr (.inr u)) => {.inr (.inl ⟨u,Fin.last (L.fanout u)⟩,true)}

theorem mem_sitePorts (e : L.Endpoint) : e ∈ L.sitePorts (L.incident e) := by
  rcases e with x | ⟨e,b⟩
  · simp [incident, sitePorts]
  rcases e with ⟨u,i⟩ | j
  · cases b
    · induction i using Fin.cases with
      | zero => cases u <;> simp [incident, sitePorts]
      | succ i => simp [incident, sitePorts]
    · induction i using Fin.lastCases with
      | last => simp [incident, sitePorts]
      | cast i => simp [incident, sitePorts]
  · cases b
    · obtain ⟨u,i⟩ := j
      simp [incident, sitePorts]
    · change Sum.inr (Sum.inr j, true) ∈ L.sitePorts (.inl (L.slots j).1)
      apply Finset.mem_image.mpr
      exact ⟨(L.slots j).2, Finset.mem_univ _, by rw [Sigma.eta, L.slots.symm_apply_apply]⟩

/-- Every vertex has degree at most three when every original factor has at most three slots. -/
theorem degree_le_three (harity : ∀ t, L.arity t ≤ 3) (v : L.Site) :
    (Finset.univ.filter (fun e : L.Endpoint => L.incident e = v)).card ≤ 3 := by
  classical
  apply (Finset.card_le_card (t := L.sitePorts v) _).trans
  · rcases v with t | (u | (j | u))
    · exact (Finset.card_image_le.trans (by simpa using harity t))
    · cases u with
      | inl x => exact Finset.card_insert_le .. |>.trans (by simp)
      | inr w => simp [sitePorts]
    · rcases j with ⟨u,i⟩
      apply (Finset.card_insert_le ..).trans
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le ..).trans (by simp)
    · simp [sitePorts]
  · intro e he
    exact (Finset.mem_filter.mp he).2 ▸ L.mem_sitePorts e

/-- The number of vertices plus all internal wires and external ports grows linearly in the
numbers of factors, variables and argument occurrences. -/
theorem volume_eq :
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card X =
      Fintype.card T + 3 * Fintype.card L.Use + 3 * Fintype.card (X ⊕ W) + Fintype.card X := by
  simp only [Site, Edge, Use, Spine, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The number of uses is the sum of the original factor arities. -/
theorem uses_eq : Fintype.card L.Use = ∑ t, L.arity t := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr L.slots

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BitVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Each index carries a single bit, and no site has more than three ports. -/
def Trivalent (N : Network D P (fun _ => 1)) : Prop :=
  (∀ e, N.width e = 1) ∧ ∀ v, N.bitDegree v ≤ 3

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchScalarExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open Crossing

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Apply a coefficient map to each local table entry, preserving the physical wiring. -/
def mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) : N.Tables S :=
  fun v a x => f (t v a x)

/-- The equality of formal query polynomials from Lemma 2.3 specializes in every
characteristic. Scalar extensions and parameter substitutions commute with the
full finite contraction, including shared-index summation. -/
theorem value_mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) (x : Ports bits) :
    N.value (N.mapTables f t) x = f (N.value t x) := by
  classical
  simp only [Network.value, Network.read, mapTables, map_sum, map_prod]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanRows

open VPVNP.BooleanTranscript

variable {σ : Type*}

/-- The values of the wires before `i`. -/
def before {n : ℕ} (v : Fin n → Bool) (i : Fin n) (j : Fin i.val) : Bool :=
  v ⟨j.val, j.isLt.trans i.isLt⟩

theorem before_cast {n : ℕ} (v : Fin (n+1) → Bool) (i : Fin n) :
    before v i.castSucc = before (Fin.init v) i := rfl

theorem before_last {n : ℕ} (v : Fin (n+1) → Bool) :
    before v (Fin.last n) = Fin.init v := rfl

/-- The product of the local constraints has a single satisfying gate transcript. -/
theorem rows_iff {n : ℕ} (p : Program σ n) (x : σ → Bool) (v : Fin n → Bool) :
    (∀ i, (row p i).eval x (before v i) = v i) ↔ v = p.run x := by
  induction p with
  | nil => simp [Subsingleton.elim v (Program.nil.run x)]
  | @snoc k p g ih =>
    constructor
    · intro h
      have prev : Fin.init v = p.run x := (ih (Fin.init v)).mp fun i => by
        simpa only [row, Fin.lastCases_castSucc, before_cast, Fin.init] using h i.castSucc
      have last : g.eval x (Fin.init v) = v (Fin.last k) := by
        simpa only [row, Fin.lastCases_last, before_last] using h (Fin.last k)
      funext i
      induction i using Fin.lastCases with
      | last => simpa [Program.run, ← prev] using last.symm
      | cast i => simpa only [Program.run, Fin.snoc_castSucc, Fin.init] using congrFun prev i
    · rintro rfl i
      induction i using Fin.lastCases with
      | last => simp [row, before_last, Program.run]
      | cast i =>
        simpa only [row, Fin.lastCases_castSucc, before_cast, Program.run, Fin.init_snoc,
          Fin.snoc_castSucc] using (ih (p.run x)).mpr rfl i

end ParseBatch.BooleanRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeliveries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Every index in an interval of length at most one block lies in its first or second block. -/
theorem interval_two_blocks (start len block : ℕ) (hlen : len ≤ block) (i : Fin len) :
    (start + i) / block = start / block ∨ (start + i) / block = start / block + 1 := by
  have hlo := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have hhi : (start + i) / block ≤ start / block + 1 := by
    rw [← Nat.add_div_right start (Nat.zero_lt_of_lt (i.isLt.trans_le hlen))]
    exact Nat.div_le_div_right (Nat.add_le_add_left (i.isLt.le.trans hlen) start)
  omega

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The actual occupied positions are exactly the positions common to field and block. -/
theorem mem_slice_iff (start len block step i : ℕ) :
    let p := slice start len block step
    (p.1 ≤ i ∧ i < p.1 + p.2) ↔
      (start ≤ i ∧ i < start + len ∧
        (start / block + step)*block ≤ i ∧ i < (start / block + step)*block + block) := by
  dsimp [slice]
  omega

/-- Order used by the wire router's seven-word ABI. -/
def Row.words (row : Row) : List ℕ :=
  [row.team, row.processor, row.field, row.offset, row.cell, row.slot, row.width]

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- The two site blocks containing offset `j` of a paired field. -/
def blockPair (f : F) (j : Fin link) : ℕ × ℕ :=
  ((start f false + j.val) / g, (start f true + j.val) / g)

/-- Only occupied pairs of site blocks receive a cable. -/
def Pieces (link : ℕ) := Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))

instance [Fintype F] : Fintype (Pieces start g link) :=
  inferInstanceAs (Fintype (Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))))

/-- Offsets in one cable, measured in the original ordered link field. -/
def pieceOffsets (c : Pieces start g link) : Finset (Fin link) :=
  univ.filter fun j => blockPair start g c.1 j = c.2.val

/-- Number of actual bit wires represented by one public cable. -/
def pieceWidth (c : Pieces start g link) : ℕ := (pieceOffsets start g c).card

/-- Every public cable contains at least one bit. -/
theorem pieceWidth_pos (c : Pieces start g link) : 0 < pieceWidth start g c := by
  obtain ⟨j, _, hj⟩ := mem_image.mp c.2.property
  exact card_pos.mpr ⟨j, by simp [pieceOffsets,hj]⟩

/-- Original ordered offset of a particular cable bit. -/
def pieceOffset (c : Pieces start g link) (j : Fin (pieceWidth start g c)) : Fin link :=
  ((pieceOffsets start g c).orderIsoOfFin rfl j).val

/-- Both block addresses are constant throughout an ordered cable. -/
theorem pieceOffset_blocks (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    blockPair start g c.1 (pieceOffset start g c j) = c.2.val :=
  (mem_filter.mp (((pieceOffsets start g c).orderIsoOfFin rfl j).property)).2

/-- Grouping by both endpoint blocks preserves every bit of every field exactly once. -/
noncomputable def pieceBits : (Σ c : Pieces start g link, Fin (pieceWidth start g c)) ≃ F × Fin link where
  toFun x := (x.1.1, pieceOffset start g x.1 x.2)
  invFun x :=
    let c : Pieces start g link := ⟨x.1, ⟨blockPair start g x.1 x.2, mem_image_of_mem _ (mem_univ _)⟩⟩
    ⟨c, ((pieceOffsets start g c).orderIsoOfFin rfl).symm ⟨x.2, by simp [pieceOffsets,c]⟩⟩
  left_inv := by
    rintro ⟨⟨f,⟨p,hp⟩⟩,j⟩
    have he := pieceOffset_blocks start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j
    dsimp only at he ⊢
    generalize hz : pieceOffset start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j = z at he ⊢
    subst p
    congr 1
    apply ((pieceOffsets start g _).orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext hz.symm
  right_inv := by
    rintro ⟨f,j⟩
    simp [pieceOffset]

/-- Clipped field-relative start and exclusive end for a pair of block records. -/
def pieceBounds (c : Pieces start g link) : ℕ × ℕ :=
  let a := c.2.val.1 * g
  let b := c.2.val.2 * g
  (max (a - start c.1 false) (b - start c.1 true),
    min link (min (a + g - start c.1 false) (b + g - start c.1 true)))

/-- The two endpoint block numbers determine the interval by elementary address
arithmetic, including partial blocks at both ends. -/
theorem mem_pieceBounds (hg : 0 < g) (c : Pieces start g link) (j : Fin link) :
    j ∈ pieceOffsets start g c ↔ (pieceBounds start g c).1 ≤ j.val ∧ j.val < (pieceBounds start g c).2 := by
  simp only [pieceOffsets,mem_filter,mem_univ,true_and,blockPair,Prod.ext_iff,
    Nat.div_eq_iff hg,pieceBounds, max_le_iff,lt_min_iff]
  have := j.isLt
  omega

def intervalBit (c : Pieces start g link) (j : Fin ((pieceBounds start g c).2 - (pieceBounds start g c).1)) :
    Fin link :=
  ⟨(pieceBounds start g c).1+j.val, by
    have hj := j.isLt
    have h : (pieceBounds start g c).2 ≤ link := Nat.min_le_left _ _
    omega⟩

/-- The public interval width is the difference of its two clipped endpoints. -/
theorem pieceWidth_eq_bounds (hg : 0 < g) (c : Pieces start g link) :
    pieceWidth start g c = (pieceBounds start g c).2 - (pieceBounds start g c).1 := by
  let lo := (pieceBounds start g c).1
  let hi := (pieceBounds start g c).2
  let E : Fin (hi-lo) ≃ ↥(pieceOffsets start g c) := {
    toFun j := ⟨intervalBit start g c j,(mem_pieceBounds _ _ hg _ _).mpr (by
      change lo ≤ lo+j.val ∧ lo+j.val < hi
      have := j.isLt
      omega)⟩
    invFun j := ⟨j.val.val-lo,by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ j.val.val < hi at h
      omega⟩
    left_inv j := Fin.ext (by change lo+j.val-lo = j.val; omega)
    right_inv j := Subtype.ext (Fin.ext (by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ _ at h
      change lo + (j.val.val-lo) = j.val.val
      omega)) }
  simpa only [pieceWidth,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr E).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F T : Type} {r R : ℕ} (ends : Bool × F ↪ T × (Fin r × Fin R))
variable (literal stride link g : ℕ)

/-- Absolute start of the exterior field, in processor and partner-rank order. -/
def endStart (f : F) (s : Bool) : ℕ :=
  (ends (s,f)).2.1.val * stride + literal + (ends (s,f)).2.2.val * link

/-- One cable descriptor at the indicated end, including the team name of its block. -/
def endBlock (c : Pieces (endStart ends literal stride link) g link) (s : Bool) : T × ℕ :=
  ((ends (s,c.1)).1, if s then c.2.val.2 else c.2.val.1)

/-- Lexicographic processor and partner-rank ordinal. -/
def fieldOrdinal (v : Fin r × Fin R) : ℕ := v.1.val*R + v.2.val

def sample (c : Pieces (endStart ends literal stride link) g link) : Fin link :=
  pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩

variable {ends literal stride link g}

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- Numerical fields for one position in the fixed four-slot exterior directory. -/
structure Row where
  /-- Only live candidates represent a shared cable. -/
  live : Bool
  /-- Processor owning both field ends. -/
  proc : ℕ
  /-- Rank of the other team in the low team's exterior field list. -/
  rank : ℕ
  /-- High team at the opposite end. -/
  partner : ℕ
  /-- Public site block at the high-team end. -/
  remote : ℕ
  /-- First bit in the shared field. -/
  first : ℕ
  /-- Length of the shared interval. -/
  width : ℕ
  deriving DecidableEq

/-- Field-relative bounds of the intersection of the two site blocks. -/
def bounds (A B g link site remote : ℕ) : ℕ × ℕ :=
  (max (site*g-A) (remote*g-B),min link (min (site*g+g-A) (remote*g+g-B)))

/-- Produce one sparse candidate without visiting any individual field bits
or enumerating the set of live cables. A repeated first/last field is emitted
only by the first probe. -/
def row (R r literal stride link g team site : ℕ) (right next : Bool) : Row :=
  let base := site*g
  let pos := base + if right then g-1 else 0
  let proc := pos/stride
  let col := pos%stride
  let rank := (col-literal)/link
  let A := proc*stride + literal + rank*link
  let B := proc*stride + literal + team*link
  let remote := (B+(base-A))/g + next.toNat
  let cut := bounds A B g link site remote
  let live := proc<r ∧ literal≤col ∧ rank<R ∧ team≤rank ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2
  ⟨decide live,proc,rank,rank+1,remote,cut.1,cut.2-cut.1⟩

/-- Closed expression for an actual cable's clipped endpoints. -/
theorem bounds_piece {F : Type} {start : F → Bool → ℕ} {g link : ℕ} (c : Pieces start g link) :
    bounds (start c.1 false) (start c.1 true) g link c.2.val.1 c.2.val.2 = pieceBounds start g c := rfl

/-- A block containing a field bit meets the field at one of its two probe positions. -/
theorem probe_mem {A g link site i : ℕ} (hg : 0 < g) (small : g ≤ link) (hi : i < link)
    (hit : (A+i)/g = site) :
    let base := site*g
    let right := decide (¬ (A≤base ∧ base<A+link))
    let x := base + if right then g-1 else 0
    A ≤ x ∧ x < A+link := by
  have h := (Nat.div_eq_iff hg).mp hit
  dsimp only
  split <;> rename_i hside
  · simp only [decide_eq_true_eq] at hside
    omega
  · simp only [decide_eq_true_eq,not_not] at hside
    omega

/-- Decoding the processor and exterior partner rank at a probe in its true
field returns the original ordinals. -/
theorem decode_probe {R r literal stride link : ℕ} (p : Fin r) (k : Fin R) (x : ℕ)
    (positive : 0 < link) (fit : literal+R*link ≤ stride)
    (mem : p.val*stride+literal+k.val*link ≤ x ∧ x < p.val*stride+literal+k.val*link+link) :
    x/stride = p.val ∧ literal ≤ x%stride ∧ (x%stride-literal)/link = k.val := by
  have hk := Nat.mul_le_mul_right link (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at hk
  have hs : 0 < stride := by omega
  have hp : x/stride = p.val := (Nat.div_eq_iff hs).mpr (by omega)
  have hx := Nat.div_add_mod' x stride
  rw [hp] at hx
  refine ⟨hp,by omega,(Nat.div_eq_iff positive).mpr ?_⟩
  omega

/-- At a clipped local field the partner block is either the first or the next. -/
theorem remote_eq {A B g site i : ℕ} (hg : 0 < g) (hit : (A+i)/g = site) :
    (B+i)/g = (B+(site*g-A))/g ∨ (B+i)/g = (B+(site*g-A))/g+1 := by
  have ha := (Nat.div_eq_iff hg).mp hit
  let lo := site*g-A
  have low : lo ≤ i := by dsimp [lo]; omega
  have high : i < lo+g := by dsimp [lo]; omega
  have hd : i-lo < g := by omega
  have h := Packing.interval_two_blocks (B+lo) g g le_rfl ⟨i-lo,hd⟩
  dsimp only at h
  rwa [show B+lo+(i-lo) = B+i by omega] at h

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]

/-- Whether the path from `source` to `middle` visits `site`, as a natural number. -/
def legVisit (path : G → Finset G) (source site middle : G) : ℕ :=
  if source⁻¹ * site ∈ path (source⁻¹ * middle) then 1 else 0

/-- The two legs of a wire contribute separately at their common intermediate vertex. -/
def routeVisit (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) : ℕ :=
  legVisit path (left w) site middle + legVisit path (right w) site middle

omit [Fintype G] [Fintype W] in
/-- A wire visits a specified site at most twice. -/
theorem routeVisit_le_two (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) :
    routeVisit path left right w site middle ≤ 2 := by
  unfold routeVisit legVisit
  split <;> split <;> decide

theorem leg_sum (path : G → Finset G) (site : G) :
    ∑ x : G, ∑ m : G, legVisit path x site m = ∑ u : G, (path u).card := by
  calc
    _ = ∑ x : G, ∑ u : G, if x⁻¹ * site ∈ path u then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun u => if x⁻¹ * site ∈ path u then (1 : ℕ) else 0)
    _ = ∑ u : G, ∑ x : G, if x⁻¹ * site ∈ path u then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply Eq.trans (((Equiv.inv G).trans (Equiv.mulRight site)).sum_comp
        (fun y => if y ∈ path u then (1 : ℕ) else 0))
      simp

omit [Group G] in
theorem endpoint_sum_le (endpoint : W → G) (k : ℕ)
    (h : ∀ x, (univ.filter fun w => endpoint w = x).card ≤ k) (cost : G → ℕ) :
    ∑ w, cost (endpoint w) ≤ k * ∑ x, cost x := by
  classical
  rw [← univ.sum_fiberwise endpoint (fun w => cost (endpoint w)), mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ = ∑ _w ∈ univ.filter (fun w => endpoint w = x), cost x := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ = _ * cost x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (h x)

/-- Averaging the two translated paths gives a per-site load at most `2*k*h`.
Here `k` bounds the multiplicity of each endpoint and `h` bounds the number of sites on a path. -/
theorem routeVisit_mean_le (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w => left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w => right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) (site : G) :
    (∑ w : W, (∑ m : G, (routeVisit path left right w site m : ℝ)) / Fintype.card G)
      ≤ (2 * k * h : ℕ) := by
  have hp : ∑ u, (path u).card ≤ Fintype.card G * h := by
    simpa using (sum_le_sum (s := univ) (fun u _ => hpath u))
  have hs (endpt : W → G) (he : ∀ x, (univ.filter fun w => endpt w = x).card ≤ k) :
      ∑ w, ∑ m, legVisit path (endpt w) site m ≤ k * (Fintype.card G * h) := by
    exact (endpoint_sum_le endpt k he (fun x => ∑ m, legVisit path x site m)).trans
      (by rw [leg_sum path site]; exact Nat.mul_le_mul_left k hp)
  have hb : ∑ w, ∑ m, routeVisit path left right w site m ≤ 2 * k * h * Fintype.card G := by
    simp only [routeVisit, sum_add_distrib]
    have hl := hs left hleft
    have hr := hs right hright
    nlinarith
  rw [← sum_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast hb

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCongestion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

theorem exp_visit_le (a : ℕ) (ha : a ≤ 2) :
    Real.exp (a : ℝ) ≤ 1 + 4 * a := by
  interval_cases a
  · simp
  · norm_num
    linarith [Real.exp_one_lt_three]
  · norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]

theorem site_moment_bound {W I : Type*} [Fintype W] [Fintype I] [Nonempty I]
    (a : W → I → ℕ) (ha : ∀ w i, a w i ≤ 2) (μ : ℝ)
    (hmean : (∑ w, (∑ i, (a w i : ℝ)) / Fintype.card I) ≤ μ) :
    (∑ c : W → I, Real.exp (∑ w, (a w (c w) : ℝ))) ≤
      (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
  classical
  let m (w : W) := (∑ i, (a w i : ℝ)) / Fintype.card I
  have hcard : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm (w : W) : 0 ≤ m w := by dsimp [m]; positivity
  have hsum (w : W) :
      (∑ i, Real.exp (a w i : ℝ)) ≤ Fintype.card I * (1 + 4 * m w) := by
    calc
      _ ≤ ∑ i, (1 + 4 * (a w i : ℝ)) := sum_le_sum fun i _ ↦ exp_visit_le _ (ha w i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        dsimp [m]
        field_simp
  calc
    _ = ∏ w, ∑ i, Real.exp (a w i : ℝ) := by
      simp only [Real.exp_sum, Fintype.prod_sum]
    _ ≤ ∏ w, (Fintype.card I * (1 + 4 * m w)) :=
      prod_le_prod (fun w _ ↦ sum_nonneg fun i _ ↦ (Real.exp_pos _).le) (fun w _ ↦ hsum w)
    _ = (Fintype.card (W → I) : ℝ) * ∏ w, (1 + 4 * m w) := by
      simp [prod_mul_distrib]
    _ ≤ (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Real.prod_one_add_le_exp_sum univ (fun w ↦ mul_nonneg (by norm_num) (hm w))).trans
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- Independent intermediate choices can be fixed so all sites simultaneously have load
at most four times the largest expected load plus the natural logarithm of the site count. -/
theorem exists_low_congestion {W S I : Type*} [Fintype W] [Fintype S] [Fintype I]
    [Nonempty S] [Nonempty I] (load : W → S → I → ℕ) (μ : ℝ)
    (htwo : ∀ w s i, load w s i ≤ 2)
    (hmean : ∀ s, (∑ w, (∑ i, (load w s i : ℝ)) / Fintype.card I) ≤ μ) :
    ∃ choice : W → I, ∀ s, (∑ w, (load w s (choice w) : ℝ)) ≤
      4 * μ + Real.log (Fintype.card S) := by
  classical
  let moment (c : W → I) (s : S) := Real.exp (∑ w, (load w s (c w) : ℝ))
  let bound := (Fintype.card S : ℝ) * Real.exp (4 * μ)
  have htot : (∑ c, ∑ s, moment c s) ≤ ∑ _c : W → I, bound := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _s : S, (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) :=
        sum_le_sum fun s _ ↦ site_moment_bound (fun w i ↦ load w s i)
          (fun w i ↦ htwo w s i) μ (hmean s)
      _ = _ := by simp [bound, mul_left_comm]
  obtain ⟨choice, _, hchoice⟩ := exists_le_of_sum_le univ_nonempty htot
  refine ⟨choice, fun s ↦ Real.exp_le_exp.mp ?_⟩
  calc
    _ = moment choice s := rfl
    _ ≤ ∑ j, moment choice j := single_le_sum (f := moment choice) (fun j _ ↦ (Real.exp_pos _).le) (mem_univ s)
    _ ≤ bound := hchoice
    _ = _ := by rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]

/-- The two translated simple paths of every wire admit a simultaneous choice of intermediate
sites. The bound uses the per-endpoint multiplicity and the maximum number of sites per leg. -/
theorem exists_low_congestion_routes {G W : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype W] (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w ↦ left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w ↦ right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) :
    ∃ middle : W → G, ∀ site : G, (∑ w, (routeVisit path left right w site (middle w) : ℝ))
      ≤ 8 * k * h + Real.log (Fintype.card G) := by
  obtain ⟨middle, hm⟩ := exists_low_congestion (routeVisit path left right) (2 * k * h : ℕ)
    (routeVisit_le_two path left right) (routeVisit_mean_le path left right k h hleft hright hpath)
  refine ⟨middle, fun site ↦ (hm site).trans_eq ?_⟩
  push_cast
  ring

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CayleyPaths

open SimpleGraph
open scoped Classical
variable {G J : Type} [Group G] (step : J → G)
variable (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)

/-- A generator word determines an actual walk no longer than the word, even when a
generator acts trivially at this quotient level. -/
theorem word_walk (w : List J) (s : G) :
    ∃ p : (graph step invStep).Walk s (s * (w.map step).prod), p.length ≤ w.length := by
  induction w generalizing s with
  | nil => exact ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | cons j w ih =>
    obtain ⟨p,hp⟩ := ih (s * step j)
    have last : s * step j * (w.map step).prod = s * ((j::w).map step).prod := by simp [mul_assoc]
    by_cases he : s = s * step j
    · exact ⟨p.copy he.symm last, by simpa using hp.trans (Nat.le_succ _)⟩
    · have ha : (graph step invStep).Adj s (s * step j) := ⟨he,j,rfl⟩
      exact ⟨(Walk.cons ha p).copy rfl last, by simpa using Nat.succ_le_succ hp⟩

/-- Choose simple paths from the identity for all displacements under a word-diameter bound. -/
theorem simple_paths (h : ℕ) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ path : ∀ u : G, (graph step invStep).Path 1 u,
      ∀ u, ((path u).val).length ≤ h := by
  choose w hw hp using short
  choose p hl using fun u => word_walk step invStep (w u) 1
  let target (u : G) : 1 * ((w u).map step).prod = u := by simp [hp]
  refine ⟨fun u => ((p u).copy rfl (target u)).toPath, fun u => ?_⟩
  exact ((p u).copy rfl (target u)).length_bypass_le_length.trans
    ((Walk.length_copy ..).le.trans ((hl u).trans (hw u)))

/-- Left translation carries Cayley adjacency to adjacency with the same generator. -/
def translate (x : G) : graph step invStep →g graph step invStep where
  toFun y := x * y
  map_rel' := by
    rintro y z ⟨hne,j,he⟩
    exact ⟨fun hz => hne (mul_left_cancel hz),j,by simp [mul_assoc,he]⟩

variable (path : ∀ u : G, (graph step invStep).Path 1 u)

/-- Ordered left translate of the chosen simple displacement path. -/
def leg (x m : G) : (graph step invStep).Walk x m :=
  ((path (x⁻¹*m)).val.map (translate step invStep x)).copy (mul_one x) (mul_inv_cancel_left ..)

/-- The support of the chosen displacement path, as used by the mean congestion calculation. -/
noncomputable def sites (u : G) : Finset G := (path u).val.support.toFinset

/-- Simplicity of the translated leg identifies its ordered visit multiplicity with the
Boolean visit in the congestion bound. -/
theorem count_leg (x m g : G) :
    (leg step invStep path x m).support.count g = legVisit (sites step invStep path) x g m := by
  let p := path (x⁻¹*m)
  have hs : (leg step invStep path x m).support = p.val.support.map (fun s => x*s) := by
    simp [leg,p,translate]
  have hd := p.nodup_support.map (Equiv.mulLeft x).injective
  have hm : g ∈ p.val.support.map (fun s => x*s) ↔ x⁻¹*g ∈ p.val.support := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,hg⟩
      simpa [← hg] using hs
    · exact fun h => ⟨_,h,mul_inv_cancel_left ..⟩
  rw [hs]
  unfold legVisit sites
  by_cases h : x⁻¹*g ∈ p.val.support
  · rw [ite_eq_left (List.mem_toFinset.mpr h)]
    exact List.count_eq_one_of_mem hd (hm.mpr h)
  · rw [ite_eq_right (fun hf => h (List.mem_toFinset.mp hf))]
    exact List.count_eq_zero.mpr (fun hh => h (hm.mp hh))

/-- Concatenate the first translated leg with the reverse of the second one. -/
def route (x y m : G) : (graph step invStep).Walk x y :=
  (leg step invStep path x m).append (leg step invStep path y m).reverse

/-- Counting the middle tile on both legs only enlarges the actual ordered visit count. -/
theorem count_route {W : Type*} (left right : W → G) (w : W) (m g : G) :
    (route step invStep path (left w) (right w) m).support.count g ≤
      routeVisit (sites step invStep path) left right w g m := by
  unfold route routeVisit
  rw [Walk.support_append, List.count_append, ← count_leg, ← count_leg]
  apply Nat.add_le_add_left
  rw [Walk.support_reverse, ← List.count_reverse (l := (leg step invStep path (right w) m).support)]
  exact List.Sublist.count_le g (List.tail_sublist _)

end Packing.CayleyPaths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

variable {U P : Type*} [Fintype U] [Fintype P] {k L : ℕ}

/-- Uses precede their marker; all padding lies at the end. -/
def key (label : U → Fin k) : Rows U k P → ℕ
  | .inl u => 2 * (label u).val
  | .inr (.inl i) => 2 * i.val + 1
  | .inr (.inr _) => 2 * k

/-- Number of uses of a given parameter label. -/
def useCount (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u = i)).card

/-- The required position of a given end marker. -/
def markerRank (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u ≤ i)).card + i.val

theorem filter_lt {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
  ext i
  simp

/-- A sorted bijection of all the records places each marker at its prescribed
rank. There is no choice of order within an equal run that can alter this rank. -/
theorem marker_rank_eq (label : U → Fin k) (order : Fin L ≃ Rows U k P)
    (hm : Monotone (fun j => key label (order j))) (i : Fin k) :
    (order.symm (.inr (.inl i))).val = markerRank label i := by
  classical
  let m := order.symm (.inr (.inl i))
  have atMarker : key label (order m) = 2 * i.val + 1 := by simp [m, key]
  have only {z : Rows U k P} (hz : key label z = 2 * i.val + 1) : z = .inr (.inl i) := by
    rcases z with u | j | p
    · simp only [key] at hz; omega
    · simp only [key] at hz
      have : j = i := Fin.ext (by omega)
      simp [this]
    · simp only [key] at hz; omega
  have comp (j : Fin L) : j < m ↔ key label (order j) < 2 * i.val + 1 := by
    constructor
    · intro h
      have hle := (hm h.le).trans (le_of_eq atMarker)
      apply lt_of_le_of_ne hle
      intro he
      exact h.ne (order.injective ((only he).trans (order.apply_symm_apply _).symm))
    · intro h
      by_contra! hj
      exact (not_lt_of_ge ((le_of_eq atMarker.symm).trans (hm hj))) h
  have left : (Finset.Iio m).card =
      ∑ j : Fin L, if key label (order j) < 2 * i.val + 1 then 1 else 0 := by
    simp_rw [← comp]
    simp [filter_lt]
  rw [Fin.card_Iio] at left
  change m.val = _
  rw [left, order.sum_comp (fun z => if key label z < 2 * i.val + 1 then 1 else 0),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have uses (u : U) : 2 * (label u).val < 2 * i.val + 1 ↔ label u ≤ i := by
    change _ ↔ (label u).val ≤ i.val
    omega
  have markers (j : Fin k) : 2 * j.val + 1 < 2 * i.val + 1 ↔ j < i := by
    change _ ↔ j.val < i.val
    omega
  have pad : ¬ (2 * k < 2 * i.val + 1) := by omega
  simp [key, uses, markers, pad, markerRank, filter_lt]

/-- The first marker has no preceding marker; its position is the first count. -/
theorem markerRank_zero {k : ℕ} (label : U → Fin (k + 1)) :
    markerRank label 0 = useCount label 0 := by
  simp [markerRank, useCount]

/-- Adjacent end markers have one position of their own between the two cumulative counts. -/
theorem markerRank_succ {k : ℕ} (label : U → Fin (k + 1)) (i : Fin k) :
    markerRank label i.succ = markerRank label i.castSucc + 1 + useCount label i.succ := by
  classical
  let s := Finset.univ.filter (fun u => label u ≤ i.castSucc)
  let t := Finset.univ.filter (fun u => label u = i.succ)
  have hset : Finset.univ.filter (fun u => label u ≤ i.succ) = s ∪ t := by
    ext u
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (label u).val ≤ i.val + 1 ↔ (label u).val ≤ i.val ∨ label u = i.succ
    rw [Fin.ext_iff]
    simp only [Fin.val_succ]
    omega
  have disj : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun u hu ht => ?_
    have hle : label u ≤ i.castSucc := (Finset.mem_filter.mp hu).2
    have he : label u = i.succ := (Finset.mem_filter.mp ht).2
    rw [he] at hle
    exact Fin.castSucc_lt_succ.not_ge hle
  simp only [markerRank, useCount, hset, Finset.card_union_of_disjoint disj, Fin.val_succ, Fin.val_castSucc]
  change s.card + t.card + (i.val + 1) = s.card + i.val + 1 + t.card
  omega

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPaddingRank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {P : Type*} [DecidableEq P] {m : ℕ}

/-- Width contributed by a cable to a specified bin. -/
def binWidth (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m) : ℕ :=
  if pair e = u then width e else 0

/-- Total live bit width in one ordered-label bin. -/
def load (pair : Fin m → P) (width : Fin m → ℕ) (u : P) : ℕ :=
  ∑ e, binWidth pair width u e

theorem has_bin (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m)
    (j : Fin (binWidth pair width u e)) : pair e = u := by
  by_contra h
  have hj := j.isLt
  simp [binWidth,h] at hj

def binEquiv (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × (e : Fin m) × Fin (binWidth pair width u e)) where
  toFun x := ⟨pair x.1, x.1, ⟨x.2.val, by simp [binWidth]⟩⟩
  invFun x := ⟨x.2.1, ⟨x.2.2.val, by
    have he := has_bin pair width x.1 x.2.1 x.2.2
    simpa [binWidth, he] using x.2.2.isLt⟩⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨u,e,j⟩
    obtain rfl := has_bin pair width u e j
    rfl

/-- Assign a live bit its bin and within-bin ordinal, bijectively. -/
def liveOrdinal (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × Fin (load pair width u)) :=
  (binEquiv pair width).trans (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- Embed the occupied prefix of each bin into its padded physical interval. -/
def slotEmbedding (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) :
    ((e : Fin m) × Fin (width e)) ↪ P × Fin (blocks*bc) where
  toFun x := let y := liveOrdinal pair width x
             (y.1, Fin.castLE (hload y.1) y.2)
  inj' := by
    intro x y eqn
    apply (liveOrdinal pair width).injective
    rcases hx : liveOrdinal pair width x with ⟨a,i⟩
    rcases hy : liveOrdinal pair width y with ⟨b,j⟩
    dsimp only at eqn
    rw [hx,hy] at eqn
    obtain rfl : a = b := congrArg Prod.fst eqn
    have hij : i = j := Fin.ext (congrArg (fun q => q.2.val) eqn)
    subst j
    rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- The layer of a record is one less than its number of terminal descendants. -/
def depth : GrammarLabel V H n → ℕ
  | .inl _ => 0
  | .inr ⟨d, _⟩ => d.val

/-- The grammar state required at this node. -/
def state : GrammarLabel V H n → H
  | .inl (h, _) => h
  | .inr ⟨_, h, _⟩ => h

/-- A terminal contributes its query variable, and an internal production contributes none. -/
def terminal : GrammarLabel V H n → Option V
  | .inl (_, v) => some v
  | .inr _ => none

/-- Encode an ordered parse in preorder, retaining every table label exactly once. -/
def encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) : List (GrammarLabel V H n) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k+1, hk⟩, .node b i j l r =>
    .inr ⟨⟨k+1, hk⟩, h, b, i, j⟩ ::
      (encode (leftDegree ⟨k+1, hk⟩ b) i l ++ encode (rightDegree ⟨k+1, hk⟩ b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The layer-`k` block contains exactly `2k+1` records, including its root. -/
theorem encode_length (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).length = 2*d.val+1 := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.length_cons, List.length_append, ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l,
          ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        dsimp [leftDegree, rightDegree]
        have := b.isLt
        omega

/-- The parameter exponents are exactly the counts of the corresponding records. -/
theorem encode_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((encode d h p).map (fun r => Finsupp.single r 1)).sum = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode, histogram]; simp
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, histogram, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r, add_assoc]

/-- A bounded-address read checks the layer and state of one record. -/
def RootAt (rs : List (GrammarLabel V H n)) (u k : ℕ) (h : H) : Prop :=
  ∃ r, rs[u]? = some r ∧ depth r = k ∧ state r = h

/-- A local check requires the entire declared interval to fit and the two child addresses
to carry their prescribed layer and state. A terminal has no child requests. -/
def Local (rs : List (GrammarLabel V H n)) (u : ℕ) (r : GrammarLabel V H n) : Prop :=
  u + 2*depth r < rs.length ∧ match r with
  | .inl _ => True
  | .inr ⟨d, _, b, i, j⟩ =>
      RootAt rs (u+1) b.val i ∧ RootAt rs (u+2*(b.val+1)) (d.val-1-b.val) j

/-- These simultaneous per-record checks constitute the preorder block verifier. -/
def Valid (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Prop :=
  rs.length = 2*d.val+1 ∧ RootAt rs 0 d.val h ∧ ∀ u r, rs[u]? = some r → Local rs u r

/-- The preorder block starts with the requested state and degree. -/
theorem encode_root (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    RootAt (encode d h p) 0 d.val h := by
  obtain ⟨k, hk⟩ := d
  cases k with
  | zero => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩
  | succ k => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1)))

def childMax {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α) : α :=
  univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ x

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

/-- Candidate numbers retained by the positive-width compacting writer. -/
def Layout.populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) : List ℕ :=
  (List.range d.candidates).filter fun i => 0 < (d.row pp lp i).width

/-- The concrete demand directory preserves the exact increasing order of the
selected candidate numbers. -/
theorem Layout.directory_eq_populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    d.directory pp lp = (d.populated pp lp).map (d.row pp lp) := by
  simp [Layout.directory,Layout.populated,List.filter_map,Function.comp_def]

/-- Candidate number of each actual populated row. Filtering never identifies two
indices, including when two records have the same source or target team. -/
def Layout.populatedIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Fin (d.directory pp lp).length ↪ Fin d.candidates where
  toFun i :=
    let h : i.val < (d.populated pp lp).length := by simpa only [d.directory_eq_populated,List.length_map] using i.isLt
    let n := (d.populated pp lp)[i.val]'h
    ⟨n, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h)).1⟩
  inj' := by
    intro i j e
    have same := congrArg Fin.val e
    have nd : (d.populated pp lp).Nodup := List.nodup_range.filter _
    exact Fin.ext (nd.getElem_inj_iff.mp same)

/-- Reading a compacted input record is the candidate evaluated at its true public number. -/
theorem Layout.populatedRow (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin (d.directory pp lp).length) :
    (d.directory pp lp)[i.val] = d.row pp lp (d.populatedIndex pp lp i) := by
  simp only [d.directory_eq_populated,List.getElem_map]
  rfl

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- Within-cell displacement of the first bit of a supplied private description or
live input block. Only the widths of earlier supplied words belonging to this cell
contribute. -/
noncomputable def base (a : A) : ℕ :=
  start row (fun t => if cell t = cell a then width t else 0) a

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementSupplied
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses Function

open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- All supplied words of all cells, including each oriented crossing incidence and
each actual attached external port. -/
abbrev SuppliedWord := (c : Fin C) × Supplied N cell c

noncomputable def rowBounded (c : Fin C) : Supplied N cell c ↪ Fin ((m+m)+n) :=
  (((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding

/-- Number supplied words first by their cell and then by the native sparse cable and
port row inside that cell. -/
noncomputable def suppliedID : SuppliedWord N cell ↪ Fin (C*((m+m)+n)) where
  toFun x := finProdFinEquiv (x.1,rowBounded N cell edgeID portID x.1 x.2)
  inj' := by
    rintro ⟨c,a⟩ ⟨c',b⟩ eq
    have parts := finProdFinEquiv.injective eq
    obtain rfl : c = c' := congrArg Prod.fst parts
    exact congrArg (Sigma.mk c) ((rowBounded N cell edgeID portID c).injective (congrArg Prod.snd parts))

/-- Width of a supplied network word, on its actual owning cell. -/
def supplyWidth (x : SuppliedWord N cell) := suppliedWidth N cell x.1 x.2

/-- The attached external port is an actual supplied word. Distinct port indices
remain distinct even when their sites are packed into the same cell. -/
def suppliedPort : P ↪ SuppliedWord N cell where
  toFun p := ⟨cell (N.attach p),.inr ⟨p,rfl⟩⟩
  inj' := by
    intro p q h
    let port? : SuppliedWord N cell → Option P := fun x => x.2.elim (fun _ => none) (fun a => some a.val)
    exact Option.some.inj (congrArg port? h)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Arithmetic index of one private bundle/site and one of its two tail pieces. -/
def privateIndex (j k : ℕ) := 2*j+k

/-- Arithmetic index of a live delivery piece in team, processor, field and site order. -/
def Layout.liveIndex (d : Layout) (t p f k : ℕ) :=
  2*d.entries + (d.literal/d.block+2)*(d.fields*(d.processors*t+p)+f)+k

theorem pair_index_lt {n m i j : ℕ} (hi : i < n) (hj : j < m) : m*i+j < n*m := by
  have h := Nat.mul_le_mul_left m (show i+1 ≤ n from hi)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm n m]
  omega

/-- Every private pair of indices decodes to its actual candidate, in its prefix of
the table. -/
theorem Layout.row_privateIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries) (k : Fin 2) :
    privateIndex j k < d.candidates ∧ d.row pp lp (privateIndex j k) = d.privateRow pp j k := by
  have h := pair_index_lt j.isLt k.isLt
  rw [Nat.mul_comm d.entries 2] at h
  refine ⟨h.trans_le (Nat.le_add_right ..),?_⟩
  simp only [Layout.row,privateIndex,h,ite_true,Nat.mul_add_div (by decide : 0 < 2),
    Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- Every legal team, processor, field and intersected-site step decodes to that same
live-field candidate in the public directory. -/
theorem Layout.row_liveIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) :
    d.liveIndex t p f k < d.candidates ∧ d.row pp lp (d.liveIndex t p f k) = d.liveRow lp t p f k := by
  have h₁ := pair_index_lt t.isLt p.isLt
  have h₂ := pair_index_lt h₁ f.isLt
  have h₃ := pair_index_lt h₂ k.isLt
  refine ⟨?_,?_⟩
  · unfold liveIndex candidates
    omega
  · have hn : ¬ d.liveIndex t p f k < 2*d.entries := by unfold liveIndex; omega
    rw [Layout.row,ite_eq_right hn]
    simp only [liveIndex,Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt),Nat.mul_add_div (Nat.zero_lt_of_lt f.isLt),
      Nat.mul_add_div (Nat.zero_lt_of_lt p.isLt),Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt f.isLt,
      Nat.div_eq_of_lt p.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt,
      Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt p.isLt]

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordsPacked
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {m g n : ℕ}

/-- Decode a guessed record, rejecting out-of-range fields and nonzero padding. -/
def unpack (m g n : ℕ) (a : Fields) : Option (GrammarLabel (Fin m × Bool) (Fin g) n) :=
  if hh : a.parent < g then
    if a.binary then
      if h : a.layer < n ∧ a.split < a.layer ∧ a.left < g ∧ a.right < g ∧
          a.pos = 0 ∧ a.bit = false then
        some (.inr ⟨⟨a.layer, h.1⟩, ⟨a.parent, hh⟩, ⟨a.split, h.2.1⟩,
          ⟨a.left, h.2.2.1⟩, ⟨a.right, h.2.2.2.1⟩⟩)
      else none
    else
      if h : a.pos < m ∧ a.layer = 0 ∧ a.split = 0 ∧ a.left = 0 ∧ a.right = 0 then
        some (.inl (⟨a.parent, hh⟩, ⟨a.pos, h.1⟩, a.bit))
      else none
  else none

/-- Every table label survives its range and padding checks. -/
theorem unpack_pack (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    unpack m g n (pack t) = some t := by
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩ <;> simp [pack, unpack]

/-- Every accepted encoding is canonical, including fields that its record type does not use. -/
theorem pack_of_unpack {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    (ha : unpack m g n a = some t) : pack t = a := by
  cases a with
  | mk tag h d b i j v bit =>
    cases tag <;> simp only [unpack, Bool.false_eq_true, ↓reduceIte] at ha
    all_goals
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      have he := Option.some.inj ha
      subst t
      simp_all [pack]

/-- The range-check accepts a record exactly when its words are those of the decoded label. -/
theorem unpack_eq_some_iff {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n} :
    unpack m g n a = some t ↔ a = pack t :=
  ⟨fun h => (pack_of_unpack h).symm, fun h => h ▸ unpack_pack t⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordsCheck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n : ℕ}

/-- One addressed layer/state check. A missing table row causes rejection. -/
structure ChildRequest (H : Type*) where
  /-- Row index inside this tree's block. -/
  address : ℕ
  /-- Required layer (number of leaves minus one). -/
  layer : ℕ
  /-- Required grammar state. -/
  parent : H

/-- A production at `u` emits its two child reads. A terminal emits none. -/
def childRequests (u : ℕ) : GrammarLabel V H n → List (ChildRequest H)
  | .inl _ => []
  | .inr ⟨d, _, b, i, j⟩ => [⟨u + 1, b.val, i⟩, ⟨u + 2*(b.val+1), d.val-1-b.val, j⟩]

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

theorem quotient {x i block : ℕ} (hb : 0 < block) (lo : i*block ≤ x)
    (hi : x < i*block+block) : x/block = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa only [Nat.succ_mul] using hi))) ((Nat.le_div_iff_mul_le hb).mpr lo)

theorem inside {start len block k e : ℕ} (h : e < (slice start len block k).2) :
    let x := (slice start len block k).1+e
    start ≤ x ∧ x < start+len ∧ (start/block+k)*block ≤ x ∧ x < (start/block+k)*block+block :=
  (mem_slice_iff ..).mp ⟨Nat.le_add_right ..,Nat.add_lt_add_left h _⟩

/-- Reconstruct the originating candidate and its local bit offset from a physical
processor and a bit of its private literal tail. -/
def Layout.recoverPrivate (d : Layout) (team proc off : ℕ) : ℕ × ℕ :=
  let tail := d.literal/2
  let procNum := team*d.processors+proc
  let x := procNum*tail+off
  let j := x/d.description
  let k := procNum-(j*d.description/tail)
  (privateIndex j k,x-(slice (j*d.description) d.description tail k).1)

/-- Reconstruct the originating candidate and offset from a processor's literal or
additional pinned field. -/
def Layout.recoverLive (d : Layout) (team proc field off : ℕ) : ℕ × ℕ :=
  let start := proc*d.stride+field*(d.literal+(d.teams-1)*d.link)
  let pos := start+off
  let k := pos/d.block-start/d.block
  (d.liveIndex team proc field k,pos-(slice start d.literal d.block k).1)

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueDiagonalRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype β] [Fintype ι]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]

/-- Parameters of the full parse table for the paired signed family. -/
abbrev PairedParameters (k s : ℕ) :=
  VPVNP.GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) s) (k+1)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEquiv
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

variable {S : System k b A} (C : Codec S G)

/-- The full transcript of an adaptive history. No fields are required at a bottom bundle. -/
def encode : (n : ℕ) → (h : n ≤ b) → (a : Leaves k (A 0) n) →
    (S.histories n h a).Index → Slot k G n → Bool
  | 0, _, _, _, j => j.elim
  | n+1, h, a, q, .inl (i,j) => encode n (by omega) (a i) (q.1 i) j
  | n+1, h, a, q, .inr j => C.word n (by omega) (fun i => state n (by omega) (a i) (q.1 i)) q.2 j

/-- Distinct adaptive histories have distinct complete public bit strings, even when some
choices lead to equal final layouts. -/
theorem encode_injective (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) :
    Function.Injective (encode C n hn a) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c=d := by
      funext i
      apply ih (by omega) (a i)
      exact funext (fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := C.injective n (by omega) (fun i => state n (by omega) (a i) (c i))
      (show C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) u =
          C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) v from
        funext (fun j => congrFun eq (.inr j)))
    subst v
    rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- The physical input tape is the row-major concatenation of fixed-width fields. -/
theorem raw_eq_flatten {α : Type*} {k w : ℕ} (b : Fin (k * w) → α) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      List.ofFn fun j : Fin w => b (finProdFinEquiv (i, j))).flatten := by
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm w, Nat.add_comm] using List.ofFn_mul b

open RAMLayout

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {Param Gadget Team E : Type*}

theorem passed_counters {z : Entry Param Gadget} (hz : z ≠ 0) :
    passed (counters z).1 (counters z).2 = z := by
  induction z using WithZero.recZeroCoe with
  | zero => contradiction
  | coe z => rfl

/-- A product of passing entries retains the sum of both independent tallies. -/
theorem counters_prod {A : Type*} [Fintype A] (f : A → Entry Param Gadget)
    (hp : ∀ i, f i ≠ 0) :
    (∏ i, f i) = passed (∑ i, (counters (f i)).1) (∑ i, (counters (f i)).2) := by
  let g := fun i => Multiplicative.ofAdd (counters (f i))
  have hfg (i) : f i = WithZero.coeMonoidHom (g i) := (passed_counters (hp i)).symm
  simp_rw [hfg]
  rw [← map_prod, ← ofAdd_sum]
  change WithZero.coeMonoidHom (Multiplicative.ofAdd (∑ i, counters (f i))) = _
  apply congrArg (fun z : (Param →₀ ℕ) × (Gadget →₀ ℕ) => WithZero.coeMonoidHom (Multiplicative.ofAdd z))
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst _ _) _ _
  · exact map_sum (AddMonoidHom.snd _ _) _ _

variable {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
variable (sites : PowerSites Team Param Gadget b N tags)

variable [Fintype Param] [Fintype Team]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocalTallies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- The independent incident cable words read by every original site. -/
abbrev LocalEdges (N : Network D P bits) :=
  (v : N.Site) → (e : {e : N.Edge // N.src e = v ∨ N.dst e = v}) → Fin (N.width e.val) → Bool

/-- The external port words read by every original site. -/
abbrev LocalPorts (N : Network D P bits) :=
  (v : N.Site) → (i : {i : P // N.attach i = v}) → Fin (bits i.val) → Bool

variable (edges : LocalEdges N) (ports : LocalPorts N)

variable [Fintype Team] [Fintype Param]

variable {Extra E : Type*} [Fintype Extra]
    (extra : Extra → Entry Param Gadget) (owner : N.Site ⊕ Extra → Team)

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}

/-- Boolean factors carry no powers of the parse parameters. -/
theorem guard_noPower (ok : Prop) [Decidable ok] :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).1 = 0 := by
  split <;> rfl

namespace PowerSites

variable (sites : PowerSites Team Param Gadget b N tags)

/-- Adding intermediate sites on routed cables creates only equality guards. -/
noncomputable def subdivision (routes : Network.WireRoutes N) :
    PowerSites Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact guard_noPower _

end PowerSites

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineCook
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

theorem next_size_le (b : Builder σ) (i : ℕ) (g : CookLevin.Gate) :
    (next b i g).size ≤ b.size + 4 := by
  cases g <;> simp only [next, emit] <;> omega

theorem compile_size_le (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ) :
    (compile start b gs).size ≤ b.size + 4 * gs.length := by
  induction gs generalizing start b with
  | nil => simp [compile]
  | cons g gs ih =>
    have h := ih (start + 1) (next b start g)
    have h' := next_size_le b start g
    simp only [compile, List.length_cons]
    omega

theorem toTranscript_size_le (C : CookLevin.Circuit) : transcriptSize C ≤ 4 * C.gates.length := by
  simpa [transcriptSize, initial] using
    compile_size_le C.gates C.inputs (initial (fun i : Fin C.inputs => Sum.inl i))

end CookCircuit

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A unary power occurrence, indexed by its original batch, parameter, and bit. -/
abbrev PowerSlot (Team Param : Type*) (b : ℕ) := Team × Param × Fin b

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)}

/-- Formal exponent contributed by one unary use bit. -/
noncomputable def slotPower (w : PowerSlot Team Param b) (bit : Bool) : Param →₀ ℕ :=
  Finsupp.single w.2.1 (if bit then 2 ^ w.2.2.val else 0)

omit [Fintype Team] [Fintype Param] in
@[simp] theorem slotPower_false (w : PowerSlot Team Param b) : slotPower w false = 0 := by
  simp [slotPower]

/-- Selected powers at a cell, with one unique physical owner for every
original occurrence. The owner map need not be injective. -/
structure PowerWords (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) (tags : N.Tables (Entry Param Gadget)) where
  /-- Current host site of each original unary factor. -/
  site : PowerSlot Team Param b → N.Site
  /-- Read the selected original bits from the current local words. -/
  selected : N.Tables (PowerSlot Team Param b → Bool)
  /-- Only the owning host can activate an occurrence. -/
  located : ∀ v z x w, selected v z x w = true → site w = v
  /-- The sum of all recorded contributions is the local parameter exponent. -/
  exact : ∀ v z x, (counters (tags v z x)).1 = ∑ w, slotPower w (selected v z x w)

namespace PowerWords

variable (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N)

variable {Extra E : Type*} [Fintype Extra] (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (H : ℕ)

/-- The directed cable numbered `(g,j)` runs from `g` to `g * step j`. -/
noncomputable abbrev cayleyGrid : Network D P bits :=
  (N.cellNetwork cell position).uniformGrid (fun q : G × J => q.1) (fun q => q.1 * step q.2) H

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateClock

open Filter TeamPrivateTape
open VPVNP.BurstRAM (Word)

variable {Q Γ : Type} {m g w n k : ℕ}

/-- One native path on the fixed-width words read by the team RAM. The table and its
entry may vary between calls on the same processor. -/
structure Path (Q Γ : Type) (m g w : ℕ) where
  /-- Native alphabet and its fixed bit-plane width. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each supplied binary digit. -/
  digit : Bool → Γ
  /-- Tape receiving the word interval. -/
  inputTape : Fin m
  /-- The private machine selected at this call. -/
  table : TapeTable Q Γ m
  /-- Entry state of the native call. -/
  start : Q
  /-- Words read from the burst interval in increasing address order. -/
  words : List (Word w)
  /-- Number of continuing native transitions on this path. -/
  time : ℕ
  /-- Choices taken at native nondeterministic branches. -/
  choices : List Bool
  /-- Signed terminal result. -/
  sign : Option Bool
  /-- The occupied tape cells at return, before cleanup. -/
  finalTapes : Fin (m*g) → Track
  /-- The actual path of the machine starting from these read words. -/
  run : TeamPrivateFragment.Run (trackTable alphabet table) time start
    (tracks alphabet (input alphabet.blank digit inputTape (TeamPrivateCall.inputBits words)))
    choices sign finalTapes

end TeamPrivateClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LiveHeaderBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

end LiveHeader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- The actual `n`-bit layout starts with the common program and delivers
exactly the displayed literal tail to the stack interpreter. -/
theorem ofFn_slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) :
    List.ofFn (slots programBits tailBits interior d link fit site) =
      programBits.map InputSlot.literal ++ tail programBits tailBits interior d link
        (n - (2 * (programBits.length + t) + R * link + inner)) site.1 site.2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_raw]
    omega
  · intros
    rw [List.getElem_ofFn]
    rfl

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

/-- A group with symbol `s` at coordinate `i` counts exactly the padded wires
having at least one endpoint in that group. -/
def groupRaw {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ u : Label (n+1) d, ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalEnds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- Read one original end from the local bits of a cube or its retained singleton. -/
def readEnd {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool)
    (dst : Bool) (slot : Slot n d blocks width) : Bool :=
  match splitSlot n d blocks width slot with
  | .inl (p, i, j) => ends p (i, dst) j
  | .inr s => single s

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubeNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing VPVNP.WireTensor VPVNP.MotifBase VPVNP.RAMSerialization
open Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {n b h K s D : ℕ}

/-- In a selected term the only internal cables are the cube edges. Width zero
still has one possible word and contributes no communication cost. -/
def packetNetwork (D b s : ℕ) (u : Selector n K h) :
    Network D (Ends n) (fun _ => h*b) where
  Site := Vertex (n+1)
  Edge := Edge (n+1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst := head
  width := payload (onEdge s) u.2
  attach := fun p => if p.2 then stop p.1 else start p.1
  position := fun _ => 0
  in_ball := by simp

/-- Read the matrix entry identified by the external antipodal words and
the local incident cube cables. -/
def packetTables {A : Type*} (label : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) : (packetNetwork D b s u).Tables A := fun v y x =>
  label ⟨u, v,
    ⟨fun e hv => (wordBits _).symm (x ⟨(e,false), hv.symm⟩),
      fun e hv => (wordBits _).symm (x ⟨(e,true), hv.symm⟩)⟩,
    ⟨fun e hv => (wordBits _).symm (y ⟨e, Or.inl hv.symm⟩),
      fun e hv => (wordBits _).symm (y ⟨e, Or.inr hv.symm⟩)⟩⟩

variable {E : Type*} [CommRing E]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalVertices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {n d blocks width : ℕ}

/-- The symbol choices of an abstract packet vertex in its concrete cube. -/
def cornerBits (p : Packet n d blocks) (v : Vertex (n+1)) : Fin (n+1) → Bool :=
  fun j => if j = 0 then xor (finTwoEquiv (v j)) p.1.2 else finTwoEquiv (v j)

/-- The product-alphabet label of an actual packet vertex. -/
def vertexLabel (p : Packet n d blocks) (v : Vertex (n+1)) : Label (n+1) d :=
  fun j => if cornerBits p v j then (p.1.1 j).val.2 else (p.1.1 j).val.1

theorem bit_flip (x : ZMod 2) : finTwoEquiv ((x + (1 : ZMod 2)) : ZMod 2) = !(finTwoEquiv x) := by
  decide +revert

/-- An actual internal cube edge changes its label only in its own coordinate.
That bit therefore crosses exactly one of the candidate grouping cuts. -/
theorem vertexLabel_head_eq_iff (p : Packet n d blocks) (e : Edge (n+1)) (j : Fin (n+1)) :
    vertexLabel p (head e) j = vertexLabel p e.1 j ↔ j ≠ e.2 := by
  have distinct := (p.1.1 j).property.ne
  by_cases h : j = e.2
  · subst j
    have hflip : cornerBits p (head e) e.2 = !(cornerBits p e.1 e.2) := by
      have he : head e e.2 = e.1 e.2 + (1 : ZMod 2) := by simp [head, step]
      simp only [cornerBits, he, bit_flip]
      split <;> first | rfl | (cases finTwoEquiv (e.1 e.2) <;> cases p.1.2 <;> rfl)
    simp only [vertexLabel, hflip, ne_self_iff_false, iff_false]
    cases cornerBits p e.1 e.2 <;> simp [distinct, Ne.symm distinct]
  · have he : head e j = e.1 j := by simp [head, step, Pi.single_eq_of_ne h]
    have bits : cornerBits p (head e) j = cornerBits p e.1 j := by
      simp only [cornerBits, he]
    simp [vertexLabel, bits, h]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalDeclaration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- The unordered pair of groups for a packet or singleton. The diagonal
rows retain the singleton wires with co-located endpoint groups. -/
def itemRow {width : ℕ} (i : Fin (n+1)) : Item n d blocks width → Sym2 (Fin d)
  | .inl p => Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
  | .inr z => Sym2.mk (z.1.val.1 i) (z.1.val.2 i)

/-- Counting all internal cube edges whose placed labels differ gives the
packet's declared directional contribution. -/
theorem packet_crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ e : Edge (n+1),
      if vertexLabel p (head e) j ≠ vertexLabel p e.1 j then payload (onEdge s) (select p).2 e else 0 := by
  simp [crossCount, vertexLabel_head_eq_iff, Fintype.sum_prod_type]

/-- The actual public checks for a profile's selected packet summands. -/
def passesLengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) : Prop :=
  passes itemRow (crossCount b s select) D

/-- The column totals of any proposed coordinate are independent of that
proposal and equal the actual number of crossing bits. -/
theorem sum_pair_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) :
    (∑ r : Sym2 (Fin d), subtotals itemRow (crossCount b s select) i r j) =
      cutWidth b s select j :=
  sum_subtotals _ _ _ _

/-- The passing declaration has exactly the first minimum and the local rows
computed from the selected summands, including all same-symbol rows. -/
theorem passesLengths_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) :
    passesLengths b s select D ↔
      D = (chosen b s select, subtotals itemRow (crossCount b s select) (chosen b s select)) := by
  constructor
  · rintro ⟨hrows,hmin⟩
    have hi : D.1 = chosen b s select := by
      simpa only [hrows,sum_pair_lengths,chosen] using hmin
    exact Prod.ext hi (by ext r j; rw [hrows,hi])
  · rintro rfl
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [sum_pair_lengths, chosen]

/-- The length of the selector prefix in a pair's shared list. This depends on
the grouping coordinate and packet family but not on the actual selector words. -/
def rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d)) : ℕ :=
  ∑ p : Packet n d blocks, if itemRow i (.inl p : Item n d blocks 0) = r
    then VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h else 0

/-- All local checks force every advertised row entry to fit inside its
physical column width. -/
theorem declared_entry_le (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) (r : Sym2 (Fin d)) (j : Fin (n+1)) :
    D.2 r j ≤ cutWidth b s select j := by
  rw [hp.1 r j, ← sum_pair_lengths b s select D.1 j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) D.1 row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPackets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Valid counter positions correspond bijectively to packets whose grouping
coordinate is the designated strict pair. The inverse removes that coordinate
and encodes the remaining digits. -/
def packetRowEquiv (i : Fin (n+1)) (s : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃
      {p : Packet n d blocks // p.1.1 i = s} where
  toFun t :=
    let x := packetDigits n d blocks t.val
    ⟨((i.insertNth (α := fun _ => Symbols d) s (fun j => ⟨x.1.1 j, t.property j⟩), x.1.2), x.2),
      by simp only [Fin.insertNth_apply_same]⟩
  invFun p :=
    let x := (((fun j => (p.val.1.1 (i.succAbove j)).val), p.val.1.2), p.val.2)
    ⟨(packetDigits n d blocks).symm x, by
      intro j
      simp only [Equiv.apply_symm_apply]
      exact (p.val.1.1 (i.succAbove j)).property⟩
  left_inv t := by
    apply Subtype.ext
    apply (packetDigits n d blocks).injective
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]
  right_inv p := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change i.insertNth (α := fun _ => Symbols d) s (i.removeNth p.val.1.1) = p.val.1.1
    exact (Fin.insertNth_eq_iff (α := fun _ => Symbols d)).mpr ⟨p.property.symm, rfl⟩

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalHost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Every individual bit of the original cross-cell cables. -/
abbrev LiveBit := (e : N.CrossingEdge cell) × Fin (N.width e.val)

/-- Read a cable word at one specified site. The two ends of a private
wire refer to the same private assignment. -/
noncomputable def siteWord (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (publicBit : Bool → LiveBit N cell → Bool) (j : Fin (N.width i.val)) : Bool :=
  if hc : cell (N.src i.val) = cell (N.dst i.val) then
    privateBits _ ⟨i.val, rfl, hc.symm⟩ j
  else
    publicBit (decide (N.src i.val ≠ v)) ⟨⟨i.val, hc⟩, j⟩

variable {Param Gadget : Type*}

/-- The local entries read in one cell, with independently supplied exterior
ends. This retains every occurrence of a tagged unary or gadget position. -/
noncomputable def cellTag (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (pub : Bool → LiveBit N cell → Bool)
    (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c}, tags v.val (fun i => siteWord N cell v.val i privateBits pub)
    (fun p => x p.val)

/-- Tag the original sites and enforce the two physical zero pins on every
padded position missing from the crossing-edge directory. -/
noncomputable def host (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool) : Entry Param Gadget :=
  if ∀ i ∉ Set.range slot, readEnd single ends false i = false ∧ readEnd single ends true i = false then
    ∏ c, cellTag N cell tags x privateBits (fun dir i => readEnd single ends dir (slot i)) c
  else 0

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Address of the beginning of the interval in the row-major triple table. -/
def tripleIndex (base teams a b c : ℕ) : ℕ := ((a*teams+b)*teams+c)+base

/-- Address of an ordered block total in the row-major pair table. -/
def pairIndex (base teams a b : ℕ) : ℕ := (a*teams+b)+base

/-- Position within the concatenated partner block of a bit with local quotient
`q`. The first positions are the common broadcast. The reverse-oriented data
follow the whole forward-oriented leg. -/
def legPosition (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let R := frameField pub mem 1
  let front := mem (tripleIndex (frameField pub mem 17) R endpoint relay other)
  let total := mem (pairIndex (frameField pub mem 18) R relay endpoint)
  (front + q + frameField pub mem 5) + (if relay < endpoint then total else 0)

/-- Address calculated at either end of an oriented physical leg. -/
def routedAddress (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let team := frameField pub mem 0
  physicalBitAddress team (frameField pub mem 1) (frameField pub mem 3) (frameField pub mem 4)
    (if team = endpoint then relay else endpoint) (legPosition pub mem endpoint relay other q)

variable {w : ℕ}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryFrameEncoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

/-- The scalar circuit used by the RAM's gate-table reader. -/
def Table.circuit (t : Table σ o w) : BooleanTranscript.Circuit σ t.size :=
  ⟨t.program, t.valid⟩

variable [Fintype σ]

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Number of increasing coordinate pairs of alphabet symbols. -/
theorem card_symbols (d : ℕ) : Fintype.card (Symbols d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
    using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketRank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Global packet index in the row-major cube, orientation and block bank. -/
def packetIndex (p : Packet n d blocks) : ℕ :=
  ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    p.1.2.toNat) * blocks + p.2.val

/-- Arithmetic address computed on a packet trial. -/
def trialPacketIndex (d place blocks lo hi trial : ℕ) : ℕ :=
  (insertDigit (d*d) place (lo*d+hi) (trial / blocks / 2) * 2 +
    trial / blocks % 2) * blocks + trial % blocks

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- Chronological stores at consecutive natural addresses. -/
def putWords (m : Memory w) (atWord : ℕ) : List (Word w) → Memory w
  | [] => m
  | x::xs => putWords (Function.update m atWord x) (atWord+1) xs

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- A table row or a request, carrying an address and its value. -/
structure Row (α : Type*) where
  /-- The table address used by the row. -/
  address : ℕ
  /-- Table rows have the zero tag and requests have the one tag. -/
  request : Bool
  /-- Supplied table data or a proposed read result. -/
  payload : α

/-- Address-major sorting puts a table row before all reads of its address. -/
def Row.key {α : Type*} (r : Row α) : ℕ := 2 * r.address + r.request.toNat

/-- All table entries are present, and the provided table rows have their true values. -/
def TableSpec {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α) : Prop :=
  (∀ i, (rows i).request = false → table (rows i).address = some (rows i).payload) ∧
  (∀ a v, table a = some v → ∃ i, (rows i).request = false ∧ (rows i).address = a)

/-- A read must immediately follow a row of the same address and value. This local check
also excludes a first-position request, since that position has no predecessor. -/
def Adjacent {k : ℕ} {α : Type*} (rows : Fin k → Row α) : Prop :=
  ∀ i, (rows i).request = true → ∃ j : Fin k, j.val + 1 = i.val ∧
    (rows j).address = (rows i).address ∧ (rows j).payload = (rows i).payload

theorem address_mono {k : ℕ} {α : Type*} {rows : Fin k → Row α}
    (hs : Monotone (fun i => (rows i).key)) : Monotone (fun i => (rows i).address) := by
  intro i j hij
  change (rows i).address ≤ (rows j).address
  have h := hs hij
  cases ha : (rows i).request <;> cases hb : (rows j).request <;>
    simp only [Row.key, ha, hb, Bool.toNat_true, Bool.toNat_false] at h <;> omega

/-- The adjacent checks accept exactly the true values of all simultaneous reads.
No injectivity of the requested addresses is required. -/
theorem adjacent_iff {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α)
    (ht : TableSpec table rows) (hs : Monotone (fun i => (rows i).key)) :
    Adjacent rows ↔ ∀ i, table (rows i).address = some (rows i).payload := by
  constructor
  · intro h i
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      cases hr : (rows i).request with
      | false => exact ht.1 i hr
      | true =>
        obtain ⟨j, hj, ha, hv⟩ := h i hr
        rw [← ha, ← hv]
        exact ih j.val (by omega) j rfl
  · intro h i hi
    obtain ⟨j, hj, ha⟩ := ht.2 _ _ (h i)
    have hji : j < i := by
      by_contra! hn
      have hh := hs hn
      simp only [Row.key, hi, hj, ha, Bool.toNat_true, Bool.toNat_false] at hh
      omega
    let prev : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hjprev : j ≤ prev := by change j.val ≤ i.val - 1; change j.val < i.val at hji; omega
    have hprevi : prev ≤ i := by change i.val - 1 ≤ i.val; omega
    have hp : (rows prev).address = (rows i).address := le_antisymm (address_mono hs hprevi)
      (ha ▸ address_mono hs hjprev)
    refine ⟨prev, ?_, hp, Option.some.inj ?_⟩
    · change i.val - 1 + 1 = i.val
      change j.val < i.val at hji
      omega
    · rw [← h prev, ← h i, hp]

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

theorem value_cat {a w : ℕ} (v : Fin a → Bool) (t : Fin w → Bool) :
    value (cat v t) = value v * 2^w + value t := by
  induction a with
  | zero => simp [value, cat]
  | succ a ih =>
    simp only [value, cat, Fin.cons_zero, Fin.cons_succ]
    change (v 0).toNat * 2^(w+a) + value (cat (fun i => v i.succ) t) = _
    rw [ih, pow_add]; ring

theorem cat_map {T E : Type*} (f : T → E) {a w : ℕ} (v : Fin a → T) (t : Fin w → T) :
    f ∘ cat v t = cat (f ∘ v) (f ∘ t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [cat, Function.comp_def] using congrFun (ih (fun i => v i.succ)) j

/-- Reading a symbolic record through a pin assignment reads each of its fields. -/
theorem word_map {T E : Type*} (f : T → E) {a b : ℕ} (p : T) (l : Fin a → T)
    (m : T) (v : Fin b → T) : f ∘ word p l m v = word (f p) (f ∘ l) (f m) (f ∘ v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have e := cat_map f l (Fin.cons m v)
  rw [Fin.comp_cons] at e
  exact congrFun e j

/-- Discarding the position field leaves the lexicographic label and row kind. -/
theorem word_key {a b : ℕ} (p : Bool) (l : Fin a → Bool) (m : Bool) (v : Fin b → Bool) :
    value (word p l m v) / 2^b = 2*(p.toNat * 2^a + value l) + m.toNat := by
  have h : value (word p l m v) =
      value v + (2*(p.toNat * 2^a + value l) + m.toNat) * 2^b := by
    simp only [word, value, Fin.cons_zero, Fin.cons_succ, value_cat, pow_add, pow_one]
    ring
  rw [h, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

/-- The three fields come from the live shared memory named by public operand zero. -/
def Frame.ofMemory {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Frame :=
  ⟨(m (pub 0).val).val, (m ((pub 0).val + 14)).val, (m ((pub 0).val + 15)).val⟩

/-- Chronological record of a genuine read from a directory word. -/
def loadEvent {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  ⟨.ordinary (some (a, none)), [m a], [], .plus⟩

/-- The native event carries the actual arguments as well as the choice string and sign. -/
def Frame.callEvent {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) (o : Outcome) : TeamRAM.Event w :=
  ⟨f.burst m i, TeamRAM.previous m (f.burst m i), o.1, o.2⟩

/-- The row has either its owner's exact private path or the unique skipped outcome. -/
def Frame.Valid {w : ℕ} (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (result : Option Outcome) : Prop :=
  if (m (f.address i)).val = f.team then
    ∃ o, result = some o ∧ (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
      macros 0 (TeamRAM.previous m (f.burst m i)) o.1 = some o.2
  else result = none

/-- The exact directory history of one loop iteration, including its true guard. -/
def Frame.rowTrace {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ)
    (result : Option Outcome) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, loadEvent m (f.address i), tick w] ++
    (match result with
    | none => [tick w]
    | some o => [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2),
        f.callEvent m i o]) ++ [tick w]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallAccounting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Consecutive directory indices whose recorded owner is the team running the scan. -/
def Frame.ownedRows (f : Frame) (m : Memory w) (i n : ℕ) : List ℕ :=
  (List.range' i n).filter fun j => (m (f.address j)).val = f.team

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

/-- Increment an unsigned record using one carry into an all-zero second operand. -/
def incWord (a : Fin w → Expr σ) : Fin w → Expr σ := sumWord true a (fun _ => .const false)

theorem zero_value (z : σ → Bool) : wordValue z (fun _ : Fin w => .const false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [wordValue, value, StatementCircuit.Expr.eval] using ih

/-- Increment computes successor whenever the result fits. -/
theorem incWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : wordValue z a + 1 < 2^w) :
    wordValue z (incWord a) = wordValue z a + 1 := by
  have hs := sumWord_value_carry z true a (fun _ => .const false)
  rw [zero_value] at hs
  cases he : (carryWord true a (fun _ => .const false)).eval z <;>
    simp only [he, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add, add_zero] at hs
  all_goals dsimp only [incWord]; omega

theorem double_value_carry (z : σ → Bool) (a : Fin w → Expr σ) :
    ((firstBit a).eval z).toNat * 2^w + wordValue z (doubleWord a) = 2 * wordValue z a := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    change ((a 0).eval z).toNat * 2^(w+1) + (((firstBit (fun i => a i.succ)).eval z).toNat * 2^w +
      wordValue z (doubleWord fun i => a i.succ)) =
      2 * (((a 0).eval z).toNat * 2^w + wordValue z (fun i => a i.succ))
    rw [ht, pow_succ]
    ring

/-- Doubling is exact when its high bit stays within the word. -/
theorem doubleWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : 2 * wordValue z a < 2^w) :
    wordValue z (doubleWord a) = 2 * wordValue z a := by
  have hd := double_value_carry z a
  cases he : (firstBit a).eval z <;> simp [he] at hd <;> omega

/-- Shifting only selects existing input bits or a single zero constant. -/
theorem doubleWord_size_le (a : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (i : Fin w) : (doubleWord a i).size ≤ max D 1 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [doubleWord, Fin.cons_zero]
      cases w with
      | zero => exact Nat.le_max_right _ _
      | succ w => exact (ha (Fin.succ 0)).trans (Nat.le_max_left _ _)
    · simpa only [doubleWord, Fin.cons_succ] using ih (fun i => a i.succ) (fun i => ha i.succ) j

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k b : ℕ}

/-- Read a rank or a count from the physical input pins. -/
def pinValue (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) : ℕ :=
  value fun j => z (i, count, j)

/-- Natural-number consistency of all guessed ranks and counts. -/
def RankEquations (rank count : Fin k → ℕ) : Prop :=
  ∀ i, rank i = if i.val = 0 then count i else rank (previousKey i) + 1 + count i

/-- On a nonempty key range the equations split into the first rank and the successive ranks. -/
theorem rankEquations_succ_iff (rank count : Fin (k + 1) → ℕ) :
    RankEquations rank count ↔
      rank 0 = count 0 ∧ ∀ j : Fin k, rank j.succ = rank j.castSucc + 1 + count j.succ := by
  have hp (j : Fin k) : previousKey j.succ = j.castSucc := Fin.ext (by simp [previousKey])
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun j => by simpa [hp] using h j.succ⟩
  · rintro ⟨h₀, hs⟩ i
    exact Fin.cases (by simpa using h₀) (fun j => by simpa [hp] using hs j) i

theorem extendedWord_value (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) :
    wordValue z (extendedWord i count) = pinValue z i count := by
  simp only [wordValue, extendedWord, value, Fin.cons_zero, Fin.cons_succ, StatementCircuit.Expr.eval,
    Bool.toNat_false, zero_mul, zero_add, pinValue]

theorem extendedWord_size (i : Fin k) (count : Bool) (j : Fin (b + 1)) :
    (extendedWord i count j).size ≤ 1 :=
  Fin.cases (by rfl) (fun _ => by rfl) j

theorem expected_value (z : ArithmeticPin k b → Bool) (i : Fin k) :
    wordValue z (expected i) =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  unfold expected
  split
  · exact extendedWord_value z i true
  · have ha := value_lt fun j : Fin b => z (previousKey i, false, j)
    have hb := value_lt fun j : Fin b => z (i, true, j)
    change pinValue z (previousKey i) false < 2 ^ b at ha
    change pinValue z i true < 2 ^ b at hb
    have hs := sumWord_value_carry z true (extendedWord (previousKey i) false) (extendedWord i true)
    rw [extendedWord_value, extendedWord_value, Bool.toNat_true, pow_succ] at hs
    cases hc : (carryWord true (extendedWord (previousKey i) false) (extendedWord i true)).eval z <;>
      simp only [hc, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] at hs <;> omega

theorem expected_size (i : Fin k) (j : Fin (b + 1)) :
    (expected i j).size ≤ 16 * (b + 1) + 22 := by
  unfold expected
  split
  · exact (extendedWord_size i true j).trans (by omega)
  · exact sumWord_size_le true _ _ 1 (extendedWord_size (previousKey i) false)
      (extendedWord_size i true) j

theorem checkKey_eval (z : ArithmeticPin k b → Bool) (i : Fin k) :
    (checkKey i).eval z = true ↔ pinValue z i false =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  simp only [checkKey, StatementCircuit.Expr.eval, Bool.and_eq_true, wordLE_eval, decide_eq_true_eq,
    extendedWord_value, expected_value]
  exact le_antisymm_iff.symm

theorem checkKey_size (i : Fin k) :
    (checkKey (b := b) i).size ≤ 1280 * (b + 1) ^ 2 := by
  let D := 16 * (b + 1) + 22
  have hd : 1 ≤ D := by dsimp [D]; omega
  have hr (j : Fin (b + 1)) : (extendedWord i false j).size ≤ D :=
    (extendedWord_size i false j).trans hd
  have h₁ := wordLE_size (extendedWord i false) (expected i) hd hr (expected_size i)
  have h₂ := wordLE_size (expected i) (extendedWord i false) hd (expected_size i) hr
  change _ + _ + 1 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1).trans
  dsimp only [D]
  ring_nf
  omega

theorem allKeys_eval (z : ArithmeticPin k b → Bool) :
    (allKeys k b).eval z = true ↔ RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  rw [allKeys, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval, RankEquations, ← checkKey_eval]

theorem allKeys_size (k b : ℕ) : (allKeys k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (checkKey (b := b) i)) (1280 * (b + 1) ^ 2 + 1) (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact Nat.add_le_add_right (checkKey_size i) 1)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  apply (Nat.add_le_add_right h 1).trans
  ring_nf
  omega

/-- The physical output accepts exactly the nonwrapping rank equations. -/
theorem countArithmeticFrame_eval (z : ArithmeticPin k b → Bool) :
    (countArithmeticFrame k b).eval z () = true ↔
      RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  have h : (Frame.initial (id : ArithmeticPin k b → ArithmeticPin k b)).eval z = z :=
    funext fun j => Frame.initial_eval id z j
  simpa only [countArithmeticFrame, Frame.step_eval, h] using allKeys_eval z

/-- The gate count is linear in the number of keys and quadratic in the guessed bit width. -/
theorem countArithmeticFrame_size (k b : ℕ) :
    (countArithmeticFrame k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  simpa only [countArithmeticFrame, Frame.initial_size, Fintype.card_unit, one_mul, zero_add] using
    Frame.step_size_le (Frame.initial id) (fun _ : Unit => allKeys k b) _ (fun _ => allKeys_size k b)

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- Layout loaded from the common frame and declaration header. -/
structure Layout where
  /-- Native frame base. -/
  frame : ℕ
  /-- Declaration-header address from frame word 63. -/
  header : ℕ
  /-- Symbol count per coordinate. -/
  d : ℕ
  /-- Number of product coordinates. -/
  axes : ℕ
  /-- Blocks in each ordered pair. -/
  blocks : ℕ
  /-- First word of the three-field directory. -/
  table : ℕ

/-- Number of product labels. -/
def Layout.Z (l : Layout) := l.d^l.axes

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.Z*l.Z

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory intervals occupied by the scheduler. -/
inductive TableArray where
  | frame | records | widths | offsets | used | ordinals
  deriving DecidableEq

/-- Initial address of an allocated interval. -/
def TableLayout.base (l : TableLayout) : TableArray → ℕ
  | .frame => l.frame
  | .records => l.records
  | .widths => l.widths
  | .offsets => l.offsets
  | .used => l.used
  | .ordinals => l.ordinals

/-- Number of words occupied by the corresponding interval. -/
def TableLayout.length (l : TableLayout) : TableArray → ℕ
  | .frame => 21
  | .records => 7*l.count
  | .widths | .used => l.teams^2
  | .offsets => l.teams^3
  | .ordinals => l.count

/-- Membership in the allocated half-open interval, using ordinary word addresses. -/
def TableLayout.contains (l : TableLayout) (a : TableArray) (i : ℕ) : Prop :=
  l.base a ≤ i ∧ i < l.base a+l.length a

/-- The six intervals are disjoint and addressable, including the square loop bound
stored as a word and the positive relay period `teams-2`. -/
structure TableLayout.Allocated (l : TableLayout) (w : ℕ) : Prop where
  /-- At least three teams are available. -/
  teamCount : 2 < l.teams
  /-- The squared team count itself fits a register. -/
  square : l.teams^2 < 2^w
  /-- Every occupied address fits an unsigned word. -/
  fits : ∀ a, l.base a + l.length a ≤ 2^w
  /-- Distinct arrays occupy disjoint intervals. -/
  separate : ∀ a b i, a ≠ b → l.contains a i → ¬ l.contains b i

/-- Register values shared by the setup and the scheduling loops. -/
def TableLayout.regValue (l : TableLayout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.teams | 4 => l.teams*l.teams | 5 => l.teams-2
  | 6 => l.records | 7 => l.count | 8 => l.widths | 9 => l.offsets | 10 => l.used
  | 11 => l.ordinals | 12 => 7 | _ => 0

/-- The thirteen persistent configuration registers have their declared contents. -/
def TableLayout.ready (l : TableLayout) (s : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → s.reg j = l.regValue j.val

/-- Contents of the four columns of the transmission record used by the public pass. -/
def TableLayout.recordsMatch (l : TableLayout) (row : ℕ → TableRow) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.count, let b := 7*i+l.records
    mem b = (row i).kind ∧ mem (b+1) = (row i).first ∧
      mem (b+2) = (row i).second ∧ mem (b+3) = (row i).width

/-- The starting ordinal assigned to a transmission interval by the public pass. -/
def TableLayout.ordinal (l : TableLayout) (row : ℕ → TableRow) (i : ℕ) : ℕ :=
  if (row i).first = (row i).second then 0 else l.pairWidth row i (l.pairKey (row i).first (row i).second)

/-- One partner's length on an oriented leg, from the actual round-robin schedule. -/
def TableLayout.partnerLength (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  if h : u < l.teams ∧ v < l.teams ∧ j < l.teams then
    Routing.scheduledLength ⟨u,h.1⟩ ⟨j,h.2.2⟩ ⟨v,h.2.1⟩ (l.pairWidth row l.count (l.pairKey u j))
  else 0

/-- Offset of partner `j`, or total length at the terminal index `j=teams`. -/
def TableLayout.legPrefix (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  ∑ k ∈ range j, l.partnerLength row u v k

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Decode the words used by the reconstruction and chooser. -/
def layout (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let f j := m (frame+j)
  ⟨f 6,f 7,f 8,f 9,f 11,f 49,f 50,f 51,f 52,f 53,f 56⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISANodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Oriented incident cable, viewed from the cell being fixed. -/
structure Incident where
  /-- Zero for an outgoing cable, one for an incoming cable. -/
  dir : ℕ
  /-- Ordinal of the opposite cell. -/
  other : ℕ
  /-- Number of bit wires carried by this cable. -/
  width : ℕ
deriving DecidableEq

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The ten statements preceding the inner padding scan in the non-self branch. -/
def paddingStartSteps : List Code := [
  pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
  .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
  .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop]

/-- Execute the two table reads and all three capacity checks. -/
def paddingStartBlock : Code := .block paddingStartSteps

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

/-- Tick allowance of one cell, including its loop guard. Only the incidence
costs for the current cell enter this expression. -/
def cellTicks (z : ℕ) (trialCost commitCost : ℕ → ℕ) (c : ℕ) : ℕ :=
  (z+1)*(trialCost c+5)+4 + commitCost c + 5

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISATicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Finset

/-- Allowance for scoring one candidate on the cache and its incident lists. -/
def scoreTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+3

/-- Allowance for committing the least minimizing candidate on the same bins. -/
def commitTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+2

/-- Complete allowance for the setup, ordinal loop, and terminating guard. -/
def assignmentTicks (setupSlots z cells : ℕ) (degree : ℕ → ℕ) : ℕ :=
  setupSlots + ((∑ c ∈ Ico 0 cells,
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c)+1)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderInstall

open VPVNP.BurstRAM

/-- The width calculation executes only ordinary deterministic instructions. -/
theorem width_deterministic : width.deterministic = true := by decide

end RoutingISA.HeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- The exact upper bound from the loop guards, arithmetic, probes, and stores. -/
def cost (dim rows : ℕ) : ℕ := 3+dim*(7*rows+7)

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

/-- An interval in the directory. The type tag distinguishes data delivery from a
wire shared by two substituted tables. -/
structure Range (w : ℕ) where
  /-- Zero for a shared wire, one for delivery. -/
  kind : Word w
  /-- Origin or first wire endpoint. -/
  teamA : Word w
  /-- Recipient or second endpoint. -/
  teamB : Word w
  /-- Number of bits in this interval. -/
  width : Word w
  /-- Absolute address of the first source bit. -/
  source : Word w
  /-- Absolute address of the first endpoint slot. -/
  dstA : Word w
  /-- Absolute address of the second endpoint slot. -/
  dstB : Word w
  /-- First ordinal within the physical team pair. -/
  ordinal : Word w

variable {w : ℕ}

/-- Interpret seven successive directory words and the single base-ordinal word. -/
def rangeAt (m : Memory w) (base ord : Word w) : Range w :=
  ⟨m base.val, m (base+1).val, m (base+2).val, m (base+3).val, m (base+4).val,
    m (base+5).val, m (base+6).val, m ord.val⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The exterior fields occupy a consecutive array of link-width blocks. -/
theorem exterior_length (i : Fin L.processors) : (r.exterior i).flatten.length = (L.teams-1) * L.link := by
  have lengths : (r.exterior i).map List.length = (r.exterior i).map (fun _ => L.link) :=
    List.map_congr_left (r.link_length i)
  simp [List.length_flatten, lengths, r.exterior_count]

/-- Every physical processor segment occupies exactly one stride. -/
theorem row_length (i : Fin L.processors) : (r.row i).length = L.stride := by
  simp [row, TeamTapeInput.inputData, r.literal_length, r.exterior_length, r.pins_length,
    Layout.stride, Layout.offset, Nat.add_assoc]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceStripe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public scalar arguments are actual shared-memory words in the extended frame. -/
def Stripe.At (a : Stripe) (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 96 = a.offset ∧ frameField pub mem 97 = a.width ∧
    frameField pub mem 98 = a.dense ∧ frameField pub mem 100 = a.words ∧ frameField pub mem 101 = w

/-- Source and destination fit the real physical processor fields and memory word. -/
structure Stripe.Fits (a : Stripe) (f : BroadcastFrame) (w frame : ℕ) : Prop where
  /-- Nonempty stripe for Euclidean division. -/
  positive : 0 < a.width
  /-- The literal prefix of each processor contains its assigned stripe. -/
  literal : a.offset+a.width ≤ f.literal
  /-- Only initialized source bits are read. -/
  capacity : a.words*w ≤ f.processors*a.width
  /-- Dense storage is disjoint from physical input and the extended frame. -/
  afterFrame : frame+112 ≤ a.dense
  /-- The dense end sentinel fits the machine word. -/
  denseFit : a.dense+a.words*w < 2^w

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedInterval
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Addresses of the processed geometry, chosen cell labels and the two public output arrays. -/
structure Layout where
  /-- The address of the shared frame. -/
  frame : ℕ
  /-- Base of the three-word processed cable rows. -/
  cables : ℕ
  /-- Number of processed cable rows. -/
  count : ℕ
  /-- Base of the per-cell label array. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Base of the directed square width table. -/
  widths : ℕ
  /-- Base of the cable-order interval start table. -/
  ordinals : ℕ

/-- The three processed columns and their label codes are read directly from the caller's RAM. -/
def Layout.src (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i)

/-- Destination cell number in the processed cable row. -/
def Layout.dst (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+1)

/-- Public width of the processed cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Triangular numbering reserves precisely the distinct symbol pairs before each outer group. -/
theorem choose_succ_two (t : ℕ) : (t+1).choose 2 = t.choose 2 + t := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeAssignment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Total tick bound, including the setup and both terminating guards. -/
def assignmentTicks (l : Layout) : ℕ :=
  loadTeamLayout.slots + (4*(l.r+1)+2 + (l.groups*(12*(l.r+1)+9)+2))

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamBudgetFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of teams, crossing scale from (7.2), and the team-total array. -/
structure Layout where
  /-- Physical team count. -/
  teams : ℕ
  /-- Public length-dependent scale, frame 31. -/
  X₀ : ℕ
  /-- Pointer to the total weight of each team. -/
  totals : ℕ

/-- Maximum integer team weight in millionths. -/
def Layout.teamLimit (l : Layout) := 1000000*l.X₀/256

/-- Maximum aggregate integer weight in millionths. -/
def Layout.totalLimit (l : Layout) := 1000000*l.X₀*l.teams/1024

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- The exact scratch-memory updates, retaining the true physical live word at active positions. -/
def nextMemory (L : Layout) (x : ℕ) (m : Memory w) (b : Bool) : Memory w :=
  if L.active x then
    Function.update (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)))
      (L.ibase+x) (Fin.ofNat _ b.toNat)
  else Function.update m (L.ibase+x) 0

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w k : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w}

/-- One possible return of the preparation code, recording the whole trace and both
the actual final register bank and the actual final memory. -/
def Return (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros preparePins s m z.1 z.2.1 z.2.2}

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsComplete
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Number of real private guesses made by this team. -/
def Layout.guessWidth (L : Layout) := if L.team = 0 then L.width else 0

/-- Extend the true fixed-length assignment by zero on the unused pin positions. -/
def extendGuess {k : ℕ} (b : Fin k → Bool) (x : ℕ) : Bool := if h : x < k then b ⟨x,h⟩ else false

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The small decision tree at the entry to a range. An unrelated team skips its payload. -/
inductive Decision where
  | skip | invalid
  | active (mode : Role)
  | test (x y : Reg) (yes no : Decision)

/-- Compile the decisions to physical comparison instructions. -/
def Decision.code : Decision → Code
  | .skip => .nop
  | .invalid => .reject
  | .active m => scan m.bitCode
  | .test x y a b => .ifEq x y a.code b.code

/-- Interpret the same decisions on the current team, tag, and endpoint words.
The outer option rejects malformed tags; the inner option omits nonincident ranges. -/
def Decision.role (s : Bank w) : Decision → Option (Option Role)
  | .skip => some none
  | .invalid => none
  | .active m => some (some m)
  | .test x y a b => if s x = s y then a.role s else b.role s

/-- Maximum number of comparisons before reaching the selected role. -/
def Decision.depth : Decision → ℕ
  | .test _ _ a b => 1+max a.depth b.depth
  | _ => 0

/-- The actual team-side tests for shared and data intervals. -/
def decision : Decision :=
  .test 8 2
    (.test 0 9 (.test 9 10 (.active .sharedHere) (.active .receiveA))
      (.test 0 10 (.active .receiveB) .skip))
    (.test 8 1
      (.test 0 9 (.test 9 10 (.active .dataHere) (.active .sendData))
        (.test 0 10 (.active .receiveB) .skip))
      .invalid)

/-- The bit-dependent cost is charged to the selected endpoint only. -/
def payloadCost (role : Option Role) (len : ℕ) : ℕ :=
  role.elim 0 fun mode => len*(mode.bitCode.slots+2)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- The chooser's input table describes one oriented cable per public row. -/
structure Cable where
  /-- Source cell in the public order. -/
  src : ℕ
  /-- Destination cell in the public order. -/
  dst : ℕ
  /-- Bit width of the compressed cable. -/
  width : ℕ

/-- The three words of a processed cable. -/
def cableAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Cable :=
  let b := l.cables+i*3
  ⟨m b,m (b+1),m (b+2)⟩

/-- A live row contributes one node per endpoint; absorbed cables are skipped. -/
def Cable.prepend (e : Cable) (c : ℕ) (xs : List Incident) : List Incident :=
  if e.src = e.dst then xs else
    let ys := if c = e.src then ⟨0,e.dst,e.width⟩ :: xs else xs
    if c = e.dst then ⟨1,e.src,e.width⟩ :: ys else ys

/-- Reverse cable order at each cell, as obtained by linked prepend. -/
def incidents (rows : ℕ → Cable) (c : ℕ) : ℕ → List Incident
  | 0 => []
  | i+1 => (rows i).prepend c (incidents rows c i)

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function
open scoped Classical

variable {A : Type*} [Fintype A] {entries cells M : ℕ}

/-- Concatenated public numbering, with the bounded IDs of genuine supplied words
before every original private metadata row. -/
def numbered (id : A ↪ Fin M) : (A ⊕ Fin entries) ↪ ℕ where
  toFun := Sum.elim (fun a => (id a).val) (fun j => M+j.val)
  inj' := by
    rintro (a|i) (b|j) h
    · exact congrArg Sum.inl (id.injective (Fin.ext h))
    · change (id a).val = M+j.val at h; have := (id a).isLt; omega
    · change M+i.val = (id b).val at h; have := (id b).isLt; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

variable (supplyCell : A → Fin cells) (originalCell : Fin entries → Fin cells)
    (id : A ↪ Fin M) (width : A → ℕ) (desc : ℕ)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Each repeated arithmetic instruction is deterministic. -/
theorem repeatOp_deterministic (op : BinaryOp) (x y : Reg) (k : ℕ) :
    (repeatOp op x y k).deterministic = true := by
  induction k <;> simp [repeatOp,Code.deterministic, *]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- Wire encoding of the populated seven-word demand rows. -/
def encodeRows (w : ℕ) (rows : List Row) : List (Word w) :=
  rows.flatMap fun r => r.words.map (word w)

/-- The final word memory is the compact row directory together with its true populated
count. The output base remains in frame word 8. -/
def publish {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row) : Memory w :=
  Function.update (putWords m base (encodeRows w rows)) (frame+9) (word w rows.length)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

/-- A common polynomial in the public scalar bounds for all intermediate words. -/
def wordBound (B : ℕ) : ℕ := 32*(B+1)^4

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierLeavesSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {τ : Type*} [Fintype τ]

def different (i : τ) : Expr (τ ⊕ τ) :=
  .or (.and (.input (.inl i)) (.not (.input (.inr i))))
    (.and (.not (.input (.inl i))) (.input (.inr i)))

noncomputable def same : Expr (τ ⊕ τ) :=
  .not (StatementCircuit.Expr.disjoin (Finset.univ.toList.map different))

theorem same_eval (z : τ ⊕ τ → Bool) :
    same.eval z = true ↔ ∀ i, z (.inl i) = z (.inr i) := by
  have hd (i : τ) : (different i).eval z = true ↔ z (.inl i) ≠ z (.inr i) := by
    cases hl : z (.inl i) <;> cases hr : z (.inr i) <;> simp [different, StatementCircuit.Expr.eval, hl, hr]
  simp only [same, StatementCircuit.Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  simp only [StatementCircuit.Expr.eval_disjoin_true]
  simp [hd]

theorem same_size : (same (τ := τ)).size ≤ 10 * Fintype.card τ + 2 := by
  have hd := StatementCircuit.Expr.size_disjoin_le (Finset.univ.toList.map (different (τ := τ))) 9
    (by rintro _ hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (show 9 ≤ 9 from le_rfl))
  simp only [same, StatementCircuit.Expr.size]
  simp at hd
  omega

variable {b w : ℕ}

/-- Input wires of the two arrays, each padded to a power-of-two row count. -/
abbrev SortInputs (b w : ℕ) := Pins b w ⊕ Pins b w

noncomputable def sortLeft (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inl)

noncomputable def sortRight (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inr)

/-- Concrete Boolean network comparing the multisets of two word arrays. -/
noncomputable def compareFrame (b w : ℕ) : Frame (SortInputs b w) Unit :=
  (Crossing.parallelFrame (sortLeft b w) (sortRight b w)).step fun _ => same

theorem sort_eq_iff (a c : Fin (2^b) → ℕ) :
    RAMSort.sort b true a = RAMSort.sort b true c ↔ (List.ofFn a).Perm (List.ofFn c) := by
  have ha := RAMSort.sort_perm b true a
  have hc := RAMSort.sort_perm b true c
  constructor
  · intro e
    rw [← e] at hc
    exact ha.symm.trans hc
  · intro e
    apply List.ofFn_injective
    apply ((ha.trans e).trans hc.symm).eq_of_pairwise' (r := (· ≤ ·))
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le

/-- The frame accepts precisely equal multisets of the actual fixed-width words. -/
theorem compareFrame_eval (z : SortInputs b w → Bool) :
    (compareFrame b w).eval z () = true ↔
      (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inl (i,j)))).Perm
        (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inr (i,j)))) := by
  rw [compareFrame, Frame.step_eval, same_eval]
  simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr]
  have ha := phases_correct (Frame.initial (Sum.inl : Pins b w → SortInputs b w)) z
  have hc := phases_correct (Frame.initial (Sum.inr : Pins b w → SortInputs b w)) z
  simp only [Frame.initial_eval] at ha hc
  rw [← sort_eq_iff, ← ha, ← hc]
  constructor
  · intro h
    funext i
    exact congrArg value (funext fun j => h (i,j))
  · intro h i
    exact congrFun (value_injective w (congrFun h i.1)) i.2

/-- Two quadratic-depth sorting networks and a single linear scan suffice. -/
theorem compareFrame_size (b w : ℕ) : (compareFrame b w).size ≤
    2 * (b^2 * (2^b * (24*w+1))) + 10 * (2^b * w) + 2 := by
  have h₁ := phases_size b le_rfl (Frame.initial (Sum.inl : Pins b w → SortInputs b w))
  have h₂ := phases_size b le_rfl (Frame.initial (Sum.inr : Pins b w → SortInputs b w))
  have h₃ := Frame.step_size_le (Crossing.parallelFrame (sortLeft b w) (sortRight b w))
    (fun _ : Unit => same) (10 * Fintype.card (Pins b w) + 2) (fun _ => same_size)
  simp only [Crossing.parallelFrame_size, Fintype.card_unit, one_mul, Pins, Fintype.card_prod, Fintype.card_fin] at h₃
  simp only [Frame.initial_size, zero_add] at h₁ h₂
  change (sortLeft b w).size ≤ _ at h₁
  change (sortRight b w).size ≤ _ at h₂
  change (compareFrame b w).size ≤ _ at h₃
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

theorem node_state (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) (v : V) :
    (node f).eval z (.inl v) = f.eval (z ∘ statePin) (.inl v) := by
  have he : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp [node,post,he]

theorem node_flag (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) :
    (node f).eval z (.inr ()) = true ↔
      (∀ i, z (.inl (i,.inr ())) = true) ∧ f.eval (z ∘ statePin) (.inr ()) = true := by
  let u := (f.subst (Frame.initial statePin)).withInput.eval z
  have hi : (Frame.initial (id : NodePins k U G ⊕ Result V → _)).eval u = u := funext (Frame.initial_eval id u)
  have hf : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp only [node, Frame.subst_eval]
  change post.eval u (.inr ()) = true ↔ _
  simp [post,hi,validExpr,StatementCircuit.Expr.eval,every_eval,u,hf,and_comm]

theorem gather_eval (children : Fin k → Frame σ (Result U)) (x : σ → Bool) (p : Fin k × Result U) :
    (gather children).eval x p = (children p.1).eval x p.2 := by
  rw [gather,Frame.select_eval]
  exact (Crossing.exists_parallelFrames children).choose_spec.2 x p.1 p.2

theorem sources_state (children : Fin k → Frame σ (Result U)) (guess : G → σ) (x : σ → Bool) :
    (sources children guess).eval x ∘ statePin =
      Sum.elim (fun p : Fin k × U => (children p.1).eval x (.inl p.2)) (x ∘ guess) := by
  funext j
  cases j <;> simp [sources,statePin,Function.comp_def,gather_eval]

theorem combine_state (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) (u : V) :
    (combine f children guess).eval x (.inl u) =
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inl u) := by
  rw [combine, Frame.subst_eval, node_state, sources_state]

theorem combine_flag (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) :
    (combine f children guess).eval x (.inr ()) = true ↔
      (∀ i, (children i).eval x (.inr ()) = true) ∧
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inr ()) = true := by
  rw [combine, Frame.subst_eval, node_flag, sources_state]
  simp [sources,gather_eval]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

theorem bitsAt_of_get (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = bs[i.val].toNat) : BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨by simpa using h ⟨0,by simp⟩,ih (p+1) ?_⟩
    intro i
    simpa [Nat.add_assoc,Nat.add_comm 1] using h ⟨i.val+1,by simp⟩

/-- Width, address, and non-overlap requirements for the two output loops. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Requested output bits fit one native word. -/
  width : l.width ≤ w
  /-- The source-list sentinel is a valid address. -/
  refsEnd : l.refs+1+l.count*l.width < 2^w
  /-- The temporary output stream precedes the address list. -/
  tempEnd : l.temp+l.count*l.width ≤ l.refs+1
  /-- The result-array sentinel is a valid address. -/
  destEnd : l.dest+l.count < 2^w
  /-- Packing leaves all unread bits intact. -/
  separated : l.temp+l.count*l.width ≤ l.dest ∨ l.dest+l.count ≤ l.temp

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A finite, canonical Boolean serialization of the descriptor words in low-bit-first
order, as expected by the ordinary physical word decoder. -/
def serialized {w : ℕ} (xs : List (Word w)) : List Bool := (xs.map wordBits).flatten

/-- Fill the occupied part of a processor's literal stripe, retaining the original
literal outside that part. This permits the validator, public header, residue advice
and the private tail to be chosen independently. -/
def Stripe.literal (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) : List Bool :=
  List.ofFn fun j : Fin old.length =>
    let i := p*a.width+(j.val-a.offset)
    if h : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ i < bits.length then bits[i]'h.2.2 else old[j.val]

/-- Updating the geometry stripe preserves every processor's fixed literal length. -/
theorem Stripe.literal_length (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) :
    (a.literal bits p old).length = old.length := List.length_ofFn

/-- The physical geometry payload installs a literal of the same size on every actual
processor, preserving the separate exterior and secondary pin fields. -/
def Stripe.install (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L) (bits : List Bool) :
    Pins.ProcessorFields L :=
  { P with literal := fun p => a.literal bits p.val (P.literal p)
           literal_length := fun p => (a.literal_length ..).trans (P.literal_length p) }

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Each square-matrix read or packed-cell read occurs only once in its pass. -/
def Phase.count (p : Phase) (l : Layout) := match p with
  | .init => l.groups | .shared => l.groups*l.groups | .data => l.cells

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Cube.MeanChoice TeamScales Filter

/-- A single polynomial bound covers the number of bins, each incident sum, and
the entire accumulated trial score, also for empty source arrays. -/
def wordEnvelope (Z volume : ℕ) := 4*(volume+1)^2*(Z+1)^6

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Geometry advice directory fields for dense bits, packed words, word count and width. -/
def frame98 (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+98) = word w dense ∧ m (b+99) = word w start ∧
    m (b+100) = word w count ∧ m (b+101) = word w w

/-- Memory layout for the whole packet and the gate valuation, including each query source. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (k w count : ℕ) : Prop where
  /-- The gate valuation ends before the packed advice starts. -/
  valuation : gateBase base u 0 + k ≤ start
  /-- One past the packed advice fits in an address word. -/
  packed : start+count < 2^w
  /-- One past the source stream fits in an address word. -/
  denseFit : dense+count*w < 2^w
  /-- Packed stores preserve every unread advice bit. -/
  denseSeparate : dense+count*w ≤ start ∨ start+count ≤ dense
  /-- The public query addresses fit. -/
  sourceFit : ∀ i, src i < 2^w
  /-- Gathering query bits preserves the remaining query sources. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- Unpacking the packet preserves all query sources. -/
  sourcePacked : ∀ i, src i < start ∨ start+count ≤ src i

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryOccupiedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open scoped Classical

/-- A common bound formed from public scalar dimensions, the true placement bases, and the
maximum occupied receiving offset. -/
def placementBound (d : Layout) (pb lb extent : ℕ) :=
  d.candidates+d.literal+d.description+d.block+d.sites+d.stride+
    (d.literal+(d.teams-1)*d.link)+pb+lb+extent

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Opcode tick allowance, including every loop test in both binary-width computations. -/
def Inputs.cost (l : Inputs) (n bits : ℕ) : ℕ :=
  95+n+bits+4*Nat.clog 2 l.a+4*Nat.clog 2 (l.cap+1)

/-- Static installation has a unique physical execution. -/
theorem install_deterministic (n bits : ℕ) : (install n bits).deterministic = true := by
  simp only [install,volumeCode,Code.deterministic,repeatOp_deterministic,HeaderInstall.width_deterministic,
    show setup.deterministic = true by decide,show nextWidth.deterministic = true by decide,
    show (pushWords columns).deterministic = true by decide,Bool.and_true]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Exact instruction allowance including both loop boundary guards. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.body.slots+1)+2

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsEmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clock for setup, quadratic symbol-pair traversal, and the count commit. -/
def budget (groups : ℕ) :=
  setup.slots + (3+groups*(3+groups*(loadFields.slots+storeFields.slots+1)+1) + commit.slots)

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The order of the six native arrays, allowing gaps between them. -/
structure TableLayout.Ordered (l : TableLayout) : Prop where
  /-- All 31 boot fields precede the transmission records. -/
  frame : l.frame + 31 ≤ l.records
  /-- All seven-word records precede the square width table. -/
  records : l.records + 7*l.count ≤ l.widths
  /-- The width table precedes the cubic offset table. -/
  widths : l.widths + l.teams^2 ≤ l.offsets
  /-- The offset table precedes the oriented total table. -/
  offsets : l.offsets + l.teams^3 ≤ l.used
  /-- The oriented total table precedes the ordinal table. -/
  used : l.used + l.teams^2 ≤ l.ordinals

/-- Place the six routing arrays in their native order. The row count can be
chosen after the public record capacity and all directory pointers are fixed. -/
def TableLayout.reserve (frame records R maxRows count : ℕ) : TableLayout :=
  let widths := records + 7*maxRows
  let offsets := widths + R^2
  let used := offsets + R^3
  let ordinals := used + R^2
  ⟨frame,R,count,records,widths,offsets,used,ordinals⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- A finite prefix of the outer profile expansion in Proposition 7.2. -/
def outerSystem (T : ℕ) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) : System K T A :=
  ⟨fun t _ => epoch t⟩

def project {X Y : Type*} (p : ProfileSum X) (f : X → Y) : ProfileSum Y :=
  ⟨p.Index,p.finite,fun q => f (p.term q)⟩

/-- Forgetting only the bookkeeping name gives literally the same dependent profile sum,
including its term map, as the manuscript's recursive packHistory. -/
theorem outer_profiles (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) :
    let S := outerSystem T epoch
    project (S.histories d hd (repeatLeaf K bottom d)) (S.layer d).state = packHistory bottom epoch d := by
  intro S
  induction d with
  | zero => rfl
  | succ d ih =>
    change combineProfiles (fun _ : Fin K => project (S.histories d (by omega) (repeatLeaf K bottom d))
      (S.layer d).state) (epoch d) = combineProfiles (fun _ => packHistory bottom epoch d) (epoch d)
    rw [ih (by omega)]

/-- Index equivalence for the true outer pack history after all finite shortening epochs. -/
def outerEquiv (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) (d : ℕ) (hd : d ≤ T) :
    ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index ≃ (packHistory bottom epoch d).Index :=
  Equiv.cast (congrArg ProfileSum.Index (outer_profiles bottom epoch d hd))

theorem term_cast {U : Type*} {p q : ProfileSum U} (h : p=q) (i : p.Index) :
    q.term ((Equiv.cast (congrArg ProfileSum.Index h)) i) = p.term i := by subst q; rfl

/-- The index equivalence preserves the actual physical pack, even when many profile choices
lead to the same pack. -/
theorem outerEquiv_state (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) (q : ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index) :
    (packHistory bottom epoch d).term (outerEquiv bottom epoch d hd q) = state d hd (repeatLeaf K bottom d) q :=
  term_cast (outer_profiles bottom epoch d hd) q

variable {σ : Type*} [Fintype σ]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryAdapters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

theorem inputStage_eval (x : X → Bool) (g : Slot k G b → Bool) :
    (inputStage (G := G) pre).eval (Sum.elim x g) = Sum.elim (pre.eval x) g := by
  have hx : (Frame.initial (Sum.inl : X → X ⊕ Slot k G b)).eval (Sum.elim x g) = x :=
    funext fun i => Frame.initial_eval _ _ _
  funext j
  cases j <;> simp [inputStage,hx]

/-- The returned validity bit is exactly the inner tree's validity bit. -/
theorem wrappedEpoch_flag (x : X → Bool) (g : Slot k G b → Bool) :
    (wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) =
      (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inr ()) := by
  simp [wrappedEpoch,outputStage,inputStage_eval]

/-- The public placement procedure sees the computed root state and the original child pins. -/
theorem wrappedEpoch_state (x : X → Bool) (g : Slot k G b → Bool) :
    (fun j => (wrappedEpoch pre step post).eval (Sum.elim x g) (.inl j)) =
      post.eval (Sum.elim x (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j))) := by
  funext j
  simp only [wrappedEpoch,outputStage,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [inputStage_eval]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputStaged
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- The concrete placements used by the two stages. -/
structure Placement (pub : Arg → Word w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) : Prop where
  /-- All input and program bytes fit the staging layout. -/
  input : GeometryAdvicePrepare.Layout base start dense src t.size w (packetCount u t.size o b)
  /-- Output packing uses a bounded and disjoint workspace. -/
  output : l.Fits w
  /-- One result word for each requested output. -/
  count : l.count = o
  /-- The declared word width is the geometry pin width. -/
  width : l.width = b
  /-- The output references follow the ordinary gate and input packet. -/
  directory : l.refs = start+(6+3*t.size+u)
  /-- The temporary gather cannot overwrite any output source. -/
  temporary : l.temp+o*b ≤ base ∨ gateBase base u 0+t.size ≤ l.temp
  /-- The complete geometry header fits in physical address space. -/
  frameFit : (pub 0).val+108 < 2^w
  /-- Each output header field survives packet materialization and gate evaluation. -/
  frameOutside : ∀ i, 104 ≤ i → i ≤ 108 →
    ((pub 0).val+i < base ∨ gateBase base u 0+t.size ≤ (pub 0).val+i) ∧
    ((pub 0).val+i < start ∨ start+packetCount u t.size o b ≤ (pub 0).val+i)

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBroadcast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Packing VPVNP.VerifierNetwork

/-- Length of the concatenation of the child transcripts and local pin words. -/
def broadcastWidth (k : ℕ) (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => k*broadcastWidth k width n + width n

variable {α : Type*} {active reserve : ℕ}

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierTreesPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open BorderVNP.ParseRecords

/-- Arithmetic work per raw row, the batch sort of requests, and final flag tests. -/
def childWork (J a b : ℕ) : ℕ :=
  J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1)

/-- The power-of-two padding and widened address words give a linear-in-degree,
cubic-logarithmic bound for the structure verifier. -/
theorem childWork_le {m g n r : ℕ} (d : Fin n) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n)+1 ≤ 2*m*r) :
    let J := 2*d.val+1
    childWork J (recordWidth m g n+3) (Nat.clog 2 (3*J)) ≤
      100*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let J := 2*d.val+1
  let L := Nat.clog 2 (2*m*r)
  let b := Nat.clog 2 (3*J)
  let a := recordWidth m g n+3
  have hJ : J ≤ 2*m := by dsimp [J]; omega
  have hJpos : 0 < J := Nat.succ_pos _
  have hcap : 2^b ≤ 12*m :=
    (TeamSorting.padding_lt_twice (Nat.mul_pos (by decide : 0 < 3) hJpos)).le.trans (by omega)
  have hmr : 2*m ≤ 2*m*r := Nat.le_mul_of_pos_right _ hr
  have hblog : b ≤ L+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have hL : 2*m*r ≤ 2^L := Nat.le_pow_clog (by decide) _
    omega
  have halog : a+1 ≤ 2*(L+3) := by
    have hh : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hw
    dsimp only [a]; omega
  change J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1) ≤ 100*m*(L+3)^3
  calc
    _ ≤ (2*m)*(2*(L+3))^3 + (12*m)*(L+3)^2*(2*(L+3)) + (2*m+1) := by
      have hb₁ : b+1 ≤ L+3 := by omega
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul hJ (Nat.pow_le_pow_left halog 3))
        (Nat.mul_le_mul (Nat.mul_le_mul hcap (Nat.pow_le_pow_left hb₁ 2)) halog))
        (Nat.add_le_add_right hJ 1)
    _ ≤ 100*m*(L+3)^3 := by ring_nf; omega

/-- The two row frames, input preparation, sorting phases and adjacency scan fit
a common constant times the three terms of the child-verifier work bound. -/
theorem child_layout_le (J a b : ℕ) :
    let p := a+a
    2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 ≤ 10000 * childWork J a b := by
  dsimp [childWork]
  ring_nf
  omega

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Fixed scalar and array layout, before looking at any candidate bits. -/
structure Layout where
  /-- Address of the secondary declaration header. -/
  header : ℕ
  /-- First source bit address, after the branch and epoch profile. -/
  source : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of candidate directions. -/
  a : ℕ
  /-- Width of the grouping coordinate word. -/
  cw : ℕ
  /-- Width of one declared row entry. -/
  rw : ℕ
  /-- Largest legal row entry. -/
  cap : ℕ
  /-- Base of the dense claimed rows. -/
  dense : ℕ
  /-- Base of the public directional totals. -/
  totals : ℕ

/-- Number of physical dense entries, including the zero lower triangle. -/
def Layout.entries (l : Layout) := l.d*l.d*l.a

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterCableAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open PairDirectory Physical Tally VPVNP.MotifBase

variable {n d blocks width : ℕ}

/-- Little-endian code of a product-alphabet label. -/
def code {a : ℕ} (x : Label a d) : ℕ := (finFunctionFinEquiv x).val

end Cube.HostAddress

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSuppliedOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressViews
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

abbrev Joint (s m n C k w : ℕ) := (View s m n C × Fin w) ⊕ (End m n × Fin k)
abbrev Pins (s m n C k w : ℕ) := Joint s m n C k w ⊕ (End m n × Fin w)

noncomputable def joint : Frame σ (Joint s m n C k w) := parallelFrame (CellAddressViews.frame F) (labels F)

def marker (r : Fin 3) (c : Fin C) (j : Fin w) : Expr (Joint s m n C k w) :=
  .input (.inl (.inr (.inr (r,c)),j))

def query (e : End m n) (j : Fin k) : Expr (Joint s m n C k w) := .input (.inr (e,j))

noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) :
    Frame (Joint s m n C k w) (End m n × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (End m n)) codes (marker 1) query

noncomputable def prepared : Frame σ (Pins s m n C k w) :=
  ((fetch F.cells).withInput).subst (joint F)

/-- Output numbers are endpoint-relative slots followed by per-cell supplied sizes. -/
abbrev Result (m n C : ℕ) := End m n ⊕ Fin C

def operand (i : Result m n C) : Fin w ⊕ Fin w → Expr (Pins s m n C k w)
  | .inl j => .input (.inl (.inl (i.elim Sum.inl (fun c => .inr (.inr (2,c))),j)))
  | .inr j => .input (i.elim (fun e => .inr (e,j)) (fun c => .inl (.inl (.inr (.inr (1,c)),j))))

def relative (i : Result m n C × Fin w) : Expr (Pins s m n C k w) :=
  plugExpr (operand i.1) (OAI.Computability.BorderVNP.Packing.Word.formula w Word.Op.sub i.2)

/-- Fixed shared Boolean program for every requested supplied slot and cell size. -/
noncomputable def frame : Frame σ (Result m n C × Fin w) := (prepared F).step relative

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

def core (j : Reg) : Prop := j=20 ∨ j=21 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=29 ∨
  j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- A uniform physical allowance for one dense entry. It bounds both a zero
write to a padding row and a genuine binary field read. -/
def entryCost (rw : ℕ) := classify.slots + (Cube.SelectorRead.init.slots+rw*(Cube.SelectorRead.step.slots+1)+
  1+(requireLt 43 42).slots+1+1) + writeValue.slots

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Cost of the coordinate reader and every entry in the rectangular scan. -/
def cost (l : Layout) := setup.slots + (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+
  (requireLt 43 42).slots + (beginRows.slots + (l.entries*(entryCost l.rw+1)+1)))

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduledSizes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeEvaluate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction Pins DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Stages between the fresh index guess and the final residue reader, in execution order. -/
def expansionStages (epochs groups arguments occurrences : Code) : List Code :=
  [epochs, Packing.Directory.ISA.program, groups, route, arguments, callOwnedCells, occurrences,
    DiagonalTallyRAM.complete]

variable (epochs groups arguments occurrences : Code) (s : Bank w) (m : Memory w)

/-- The contiguous native table handling all expansion, cell and tally stages. -/
abbrev expansionBody := Code.block (expansionStages epochs groups arguments occurrences)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstantArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- An input-length-independent bound on every immediate table value. -/
noncomputable def valueBound (id : TableEntry n b h K s → ℕ) :=
  (recipes n b h K s).sum+(ids id).sum

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

/-- Successful replay performs at most the paper's stated number of transitions. -/
theorem time_le_of_lt_nativeClock {n t : ℕ} (h : t < nativeClock n) : t ≤ n^25 := Nat.le_of_lt_succ h

/-- Clocked replay on the actual private guesses, on the selected signed tape table. -/
noncomputable def execute {w : ℕ} (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate))
    (nativeClock n) (entry generate) (inputTracks generate words) bits).map
    (fun p => TeamPrivateCall.sign p.1)

/-- Install the compact, clocked private cell machine at the directory dispatch entry point. -/
noncomputable def install {w : ℕ} (generate : Fragment IO) (n : ℕ)
    (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 (execute generate n)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingOutputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Five successive routing subarrays. The last two carry pairs per original or live site. -/
abbrev Column (m C J A : ℕ) := ((((Fin m × Fin 2) ⊕ Fin C) ⊕ Fin C) ⊕ (Fin J × Fin 2)) ⊕ (Fin A × Fin 2)

/-- Public order agrees with the native pointer arithmetic. -/
def order : Column m C J A ≃ Fin (count m C J A) :=
  (((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv

/-- Choose source on column zero and destination on column one. -/
def endpoint (i : Fin m) (c : Fin 2) : End m n := .inl (if c=0 then .inl i else .inr i)

/-- Numerical interpretation of the native routing suffix. -/
noncomputable def entry (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) :
    Column m C J A → ℕ
  | .inl (.inl (.inl (.inl (i,c)))) => value fun j => (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j)
  | .inl (.inl (.inl (.inr c))) => value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)
  | .inl (.inl (.inr _)) => 0
  | .inl (.inr (i,c)) => if c=0 then (data F x).owner (old i) else 0
  | .inr (i,c) => if c=0 then (data F x).loc (.inr (ports i))
    else value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointHeaderBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Pins ProcessorSlots

/-- The actual executed instruction prefix before selecting either signed branch. -/
def bootHeader : Code := .seq Evaluator.unitStartup readBroadcast

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- Place the cube's secondary header after every geometry gate, gathered
output, deinterleaved bit, and packed program word. -/
def geometryInputs (fresh profile gates outputs width w d n blocks b h s : ℕ) : Inputs :=
  ⟨GeometryAdvice.Allocation.stop fresh profile gates outputs width w, d, n+1, blocks,
    profile, Cube.Physical.declarationCap n d blocks b h s⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

/-- The finite subdivision table computes the actual quotient tile of each segment endpoint or
midpoint by a single right multiplication. -/
theorem hopAddress {L h : ℝ} (t : Hop I L h) (f : ℝ) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (hopPosition t f))) =
      reduceMove d a * reduceMove d (hopCarry t f) := productAddress_translate _ _ _

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Bounded initial load per tile implies bounded load at every fixed slot type. -/
theorem slotMass_le_max (rows : G → S → ℝ) (offset : S × J → G) {M : ℝ}
    (hpos : ∀ g s, 0 ≤ rows g s) (hM : ∀ g, sourceMass rows g ≤ M) (b : G) :
    slotMass rows offset b ≤ Fintype.card (S × J) * M := by
  calc
    _ ≤ ∑ _t : S × J, M := by
      apply sum_le_sum
      intro t _
      exact (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)).trans (hM _)
    _ = _ := by simp

variable {E : Type*} [Fintype E]

omit [Group G] [Fintype S] [Fintype J] in
/-- Nonnegative wire charges give nonnegative public rows. -/
theorem sourceRows_nonneg (atTile : E → G) (move : E → S) {charge : E → ℝ} (hc : ∀ e, 0 ≤ charge e) :
    ∀ a s, 0 ≤ sourceRows atTile move charge a s := by
  classical
  exact fun _ _ => sum_nonneg fun e _ => by split_ifs <;> simp_all

omit [Group G] [Fintype J] in
/-- Grouping by move preserves the source count. -/
theorem sourceMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) :
    sourceMass (sourceRows atTile move charge) a = ∑ e, if atTile e = a then charge e else 0 := by
  classical
  simp only [sourceMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : atTile e = a <;> simp [h]

/-- The histogram with carries counts exactly the wires whose actual slot lands at the
specified tile. -/
theorem slotMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ)
    (offset : S × J → G) (b : G) :
    slotMass (sourceRows atTile move charge) offset b =
      ∑ e, ∑ j : J, if atTile e * offset (move e,j) = b then charge e else 0 := by
  classical
  simp only [slotMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (move e)]
  · simp [eq_mul_inv_iff_mul_eq]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSitePack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Subdivision preserves the complete tensor on all external port assignments. -/
theorem tensor_subdivided [CommSemiring R] (h : ℝ) : (r.subdivided h).tensor = p.tensor := by
  funext x
  exact p.layout.value_subdivide (r.routes h) p.table x

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFineView
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Give each real lane a width-one port at the host of the containing word. -/
def layout : Network D P (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach p := N.attach (lane p).1
  position := N.position
  in_ball := N.in_ball

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSew
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable]

/-- The public partition of stored input slots into free bits and the two
ordered ends of each interval of exterior wires. -/
structure Bundle (N : Network D P (fun _ => 1)) (Free Cable : Type) (width : Cable → ℕ) where
  /-- The physical port for each remaining input and each linked endpoint bit. -/
  ports : Free ⊕ (Bool × (Σ c, Fin (width c))) ≃ P
  /-- Actual stored host of the low-team or high-team end of a cable. -/
  endpoint : Cable → Bool → N.Site
  atEnd : ∀ c side j, N.attach (ports (.inr (side,⟨c,j⟩))) = endpoint c side

namespace Bundle

variable {width : Cable → ℕ} {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The exterior cable goes directly between its two stored attachments.
Coincident attachments retain the same cable assignment at both occurrences. -/
def layout : Network D Free (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge ⊕ Cable
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src (fun c => B.endpoint c false)
  dst := Sum.elim N.dst (fun c => B.endpoint c true)
  width := Sum.elim N.width width
  attach f := N.attach (B.ports (.inl f))
  position := N.position
  in_ball := N.in_ball

end Bundle
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- Global output order consists of the two public word banks, then the two chunk
descriptor banks. Each pair holds sorted payload and inverse position. -/
abbrev Total (p d : ℕ) := (2^p+2^p)+(2^d+2^d)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Exact public and expanded counts at arbitrary tested sites after equality subdivision. -/
theorem subdivision_records_eq (N : Network D P bits) (routes : Network.WireRoutes N)
    (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : (N.subdivide routes).Site → Prop) :
    localRecords (N.subdivide routes) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) test =
      localRecords N expanded prior payload (fun v => test (.inl v)) +
        ∑ e : N.Edge, ∑ j : Fin (routes.interior e), if test (.inr ⟨e,j⟩) then
          1+2*recordCost expanded (N.width e) else 0 := by
  let endCost (e : N.Edge) := recordCost expanded (N.width e)
  let eqCount (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then 1 else 0
  let ends (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then endCost e else 0
  have hs (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) =
      (if test (.inl (N.src e)) then endCost e else 0) + ∑ j, ends e j := by
    rw [Fin.sum_univ_succ]; rfl
  have hd (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) =
      (∑ j, ends e j) + (if test (.inl (N.dst e)) then endCost e else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp [Network.subdivide,ends]
  have hbox :
      testedWidth (fun v : (N.subdivide routes).Site =>
        boxCost expanded (Sum.elim prior (fun _ => 0) v) (Sum.elim payload (fun _ => 0) v)) test =
      testedWidth (fun v : N.Site => boxCost expanded (prior v) (payload v)) (fun v => test (.inl v)) +
        ∑ e, ∑ j, eqCount e j := by
    unfold testedWidth
    erw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma]
    simp [eqCount,boxCost,recordCost]
  have hsrc : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).src f)) =
      testedWidth (fun e => endCost e) (fun e => test (.inl (N.src e))) + ∑ e, ∑ j, ends e j := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hs]; rw [sum_add_distrib]
  have hdst : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).dst f)) =
      (∑ e, ∑ j, ends e j) + testedWidth (fun e => endCost e) (fun e => test (.inl (N.dst e))) := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hd]; rw [sum_add_distrib]
  have hlocal (e : N.Edge) (j : Fin (routes.interior e)) :
      (if test (.inr ⟨e,j⟩) then 1+2*recordCost expanded (N.width e) else 0) =
      eqCount e j + (ends e j + ends e j) := by
    by_cases h : test (.inr ⟨e,j⟩) <;> simp [eqCount,ends,endCost,h,two_mul]
  unfold localRecords
  rw [hbox,hsrc,hdst]
  simp_rw [hlocal,sum_add_distrib]
  change _ = _ + _
  dsimp only [endCost,Network.subdivide]
  omega

/-- The distinguished center is itself the selected representative of its base-tile address. -/
theorem baseTile_origin : Frame.toBaseTile UpperHalfPlane.I = 1 := by
  let o := UpperHalfPlane.I
  have hd : o ∈ dirichlet 1 := fun u => (dist_self o).le.trans dist_nonneg
  have hm : o ∈ planeTile 0 := by
    refine ⟨hd,?_⟩
    intro u hu
    have hh := hu u
    rw [dist_self] at hh
    have h := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
    rw [h]
  have h1 : gammaSL 1 1 • o ∈ planeTile 0 := by simpa using hm
  exact (existsUnique_mem_planeTile 0 o).unique (Frame.toBaseTile_mem _) h1

variable {I : Type*} [Fintype I] {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

namespace SiteRoutes

omit [Fintype P] in
/-- Site representatives reconstruct the original deck address, including at the base site. -/
theorem address_site (r : SiteRoutes p I d L) (v : p.layout.Site) :
    productAddress d (r.site v) = reduceMove d (r.origin v) := by
  rw [site,productAddress_translate]
  have h1 : productAddress d (productProjection (d+1) (productOrigin I)) = 1 := by
    funext i
    change (↑(Frame.toBaseTile UpperHalfPlane.I)⁻¹ : Deck (d+1)) = 1
    simp [baseTile_origin]
  rw [h1,mul_one]

omit [Fintype P] in
/-- Each inserted equality site is the end of its preceding charged hop. -/
theorem physical_equality (r : SiteRoutes p I d L) {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e)) :
    r.physical h (.inr ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he,⟨j.val,r.hop_index he j.castSucc⟩) 1)) := by
  simp only [physical,Sum.elim_inr,he,reduceDIte,hopPosition]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeExpansionValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction CellDispatch
open scoped BigOperators Classical

variable {w : ℕ}

/-- All stages that prepare the true cell-call arguments, including the complete route. -/
def prepareExpansion (epochs groups arguments : Code) : Code :=
  .block [epochs,Packing.Directory.ISA.program,groups,route,arguments]

/-- Populate the selected occurrence records and turn their checked subtotals into query bits. -/
def finishExpansion (occurrences : Code) : Code := .seq occurrences DiagonalTallyRAM.complete

variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (epochs groups arguments occurrences : Code)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySidecar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord DiagonalResidueRAM

/-- An original weighted position, with no field for a placement-dependent address. -/
structure Position where
  /-- Parameter number in the batch coefficient map. -/
  parameter : ℕ
  /-- Binary place of the corresponding unary power. -/
  place : ℕ
  /-- One-copy lane tied to the external use report by the cell's public equality record. -/
  stagedReportRel : ℕ
  deriving DecidableEq

end TallySidecar

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGeometrySpace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- All fixed scalar template words that must fit regardless of the length-dependent geometry. -/
def templateLimit (n b h K s : ℕ) : ℕ :=
  max (max (n+1) s) (max (bankWidth n b h K s) (max (Fintype.card (Selector n K h)) (Fintype.card (Edge (n+1)))))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

variable {ι : Type*}

namespace Directory

/-- Nodes in the one-copy factor sweeps before adding their final terminator. -/
def blockNodes (bs : List BoxBlock) :=
  (bs.map fun b => 4+b.factors.length+(b.factors.map fun f => 10000*f.staticMass).sum).sum

/-- Private table mass includes every stored box, even a table with no references. -/
def tableNodes (bs : List (List Factor)) :=
  bs.length + (bs.map fun fs => (fs.map Factor.staticMass).sum).sum

end Directory

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Static upper coefficient for any nonnegative value computed by a word expression. -/
def coefficient {I : Type*} : WidthExpr I → ℕ
  | .field _ => 1
  | .const k => k
  | .binary _ a b => coefficient a + coefficient b

/-- Uniform coefficient for all arithmetic subexpressions of a frozen physical site tape. -/
noncomputable def wordCoefficient (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  ((tape (format e first v).2).map coefficient).sum

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Physical rows in chronological order, as expected by the factor sweep. -/
def Site.rows (s : Site) : List Record := s.layers.reverse.flatten

/-- The actual unmerged site directory. Count reports are aggregated at the final cell. -/
def Site.directory (s : Site) : Directory := ⟨s.boxes,s.rows,[]⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Capacity

open Shortening Shortening.Adaptive Packing

variable {k b : ℕ} {A : ℕ → Type*}

/-- The next physical state satisfies its bound for every term above bounded children. -/
def Closed (S : System k b A) (good : ∀ n, A n → Prop) : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j), (∀ i, good j (c i)) →
    ∀ u, good (j+1) ((S.choose j hj c).term u)

/-- Restrict only the states. Every local profile index, including multiplicities
of equal output states, is retained. -/
def restrict (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good) :
    System k b (fun n => {x // good n x}) where
  choose j hj c :=
    let old := S.choose j hj (fun i => (c i).val)
    ⟨old.Index,old.finite,fun u => ⟨old.term u,closed j hj _ (fun i => (c i).property) u⟩⟩

/-- Forget the capacity proofs on the original input leaves. -/
def eraseLeaves {X : Type*} {p : X → Prop} : (n : ℕ) → Leaves k {x // p x} n → Leaves k X n
  | 0, x => x.val
  | n+1, x => fun i => eraseLeaves n (x i)

def transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') :
    (S.choose j hj c).Index ≃ (S.choose j hj c').Index :=
  h ▸ Equiv.refl _

theorem term_transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') (u : (S.choose j hj c).Index) :
    (S.choose j hj c').term (transport S hj h u) = (S.choose j hj c).term u := by
  subst c'
  rfl

/-- The restricted histories are in bijection with the original histories on these leaves.
Corresponding profiles retain exactly the same physical state at the root. -/
theorem history_equiv (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good)
    (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    ∃ E : ((restrict S good closed).histories n hn x).Index ≃
        (S.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state n hn (eraseLeaves n x) (E q) =
        (state (S := restrict S good closed) n hn x q).val := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ n ih =>
    let H := restrict S good closed
    have hj : n ≤ b := by omega
    have hl : n < b := by omega
    choose f hf using fun i : Fin k => ih hj (x i)
    let children := Equiv.piCongrRight f
    let old (p : ∀ i, (H.histories n hj (x i)).Index) :=
      fun i => (state (S := H) n hj (x i) (p i)).val
    let new (p : ∀ i, (S.histories n hj (eraseLeaves n (x i))).Index) :=
      fun i => state (S := S) n hj (eraseLeaves n (x i)) (p i)
    have childEq (p : ∀ i, (H.histories n hj (x i)).Index) : old p = new (children p) :=
      funext fun i => (hf i (p i)).symm
    let fiber (p : ∀ i, (H.histories n hj (x i)).Index) :=
      transport S hl (childEq p)
    let E := Equiv.sigmaCongr (β₁ := fun p => (S.choose n hl (old p)).Index) (β₂ := fun p => (S.choose n hl (new p)).Index) children fiber
    exact ⟨E,fun ⟨p,u⟩ => term_transport S hl (childEq p) u⟩

section Physical

open Crossing PackedHistoryCircuit.Physical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (good : ∀ n, A n → Prop) (closed : Closed F.system good)

end Physical
end PackedHistoryCircuit.Capacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

namespace Storage

variable {N M L : Network D P bits}

/-- A node that retains the just-computed pack at its original addresses. -/
def id (N : Network D P bits) : Storage N N where
  site := Equiv.refl _
  edge := Function.Embedding.refl _
  src _ := rfl
  dst _ := rfl
  width _ := rfl
  attach _ := rfl
  position _ := rfl
  assignment := Equiv.refl _
  bit _ _ _ := rfl

variable (s : Storage N M)

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable] {width : Cable → ℕ}
variable {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The cost of the stored site histories and internal network before charging external ports. -/
noncomputable def boxCableRecords {P : Type} {bits : P → ℕ} (G : Network D P bits) (expanded : Bool)
    (prior payload : G.Site → ℕ) (test : G.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.src e)) +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.dst e))

/-- The cost at the two ends of all the new exterior intervals. -/
noncomputable def Bundle.endRecords (expanded : Bool) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun x : Bool × Cable => recordCost expanded (width x.2))
    (fun x => test (B.endpoint x.2 x.1))

/-- Width carried by cables whose endpoints have different cell addresses. -/
noncomputable def intercellWidth {P : Type} {bits : P → ℕ} {C : Type*} (G : Network D P bits)
    (cell : G.Site → C) : ℕ := testedWidth G.width (fun e => cell (G.src e) ≠ cell (G.dst e))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] (place : N.Site → G)
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (k h : ℕ)

/-- The host and integer parameters determine the cap using only binary lengths. -/
theorem real_bound_le_cableWidth (G : Type) [Fintype G] [Nonempty G] (k h : ℕ) :
    8*(k:ℝ)*(h+1) + Real.log (Fintype.card G) ≤ cableWidth G k h := by
  simp only [cableWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply add_le_add_right
  let m := Nat.clog 2 (Fintype.card G)
  have hh : (Fintype.card G : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card G)
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.log ((2:ℝ)^m) := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hh
    _ = m * Real.log 2 := Real.log_pow ..
    _ ≤ m := by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

variable {N place step invStep k h} (r : Routed N place step invStep k h)

variable [Fintype J]
include r

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Packing.GridPlacement Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The leaf numbering on each external port is exactly its specified public ordinal. -/
theorem siteOrder_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) (p : P) :
    N.siteOrder input inject (N.attach p) = Sum.inl (input p) := by
  simp [siteOrder,Equiv.Set.sumCompl_symm_apply_of_mem]

variable {G : Type} [Group G] [Fintype G]

end Crossing.Network

namespace ParseBatch.Layout

open Finset
open scoped Classical
variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Static word input, public guard nodes, stored one-copy table and resolved
one-copy sweeps of the actual site-local sparse directory. -/
def Site.staticNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length +
    Directory.recordNodes s.rows + Directory.tableNodes s.boxes + Directory.blockNodes s.directory.blocks

/-- Private site bits and individual visits of the expanded repeated boxes. -/
def Site.expandedLoad (s : Site) : ℕ := s.work + s.directory.visitCount

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G_C247 e p bin perm positive first q).Edge ↪ Fin next)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSlotBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- The public upper vertex budget and the slot budget bound the actual number of old
sites in every padded block. -/
theorem occupancy_slots {s : ℕ} (hv : Fintype.card N.Site ≤ s) (g : G) :
    (univ.filter fun v => N.slotPlace input inject order slots fit v = g).card ≤
      blockWidth slots (Fintype.card G) + blockWidth s (Fintype.card G) := by
  let addr := (N.slotIndex input inject slots fit).trans
    (initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite))
  let offset (v : {v : N.Site // N.slotPlace input inject order slots fit v = g}) := (addr v.val).2
  have hi : Function.Injective offset := by
    intro a b he
    exact Subtype.ext (addr.injective (Prod.ext (order.injective (a.property.trans b.property.symm)) he))
  have hcard := Fintype.card_le_of_injective offset hi
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  apply le_trans _ (Nat.add_le_add_left ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  simp only [Fintype.card_subtype,Fintype.card_sum,Fintype.card_fin] at hcard
  convert! hcard using 2
  simp only [blockWidth,Network.OtherSite,Fintype.card_subtype]

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹}
variable {place : N.Site → G} {k h : ℕ} (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (r : Routed N place step invStep k h)

/-- The number of fine factors stored in a routed cell is the number of original sites
there plus the exact number of added equality sites along all the ordered walks. -/
theorem routed_site_count (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // cell position r v = g} =
      (univ.filter fun v => place v = g).card + ∑ e, (r.walk e).support.count g := by
  rw [Fintype.card_subtype]
  simp only [card_eq_sum_ones,sum_filter]
  erw [Fintype.sum_sum_type]
  congr 1
  erw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  exact WalkLayout.sum_vertex_hits _ (r.walk e) g

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewOrdinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- The two probe bits are stored in high/low order. -/
def bitPair : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Row-major ordering with the team varying slowest and the probe bits fastest. -/
def slotOrdinal (teams sites : ℕ) : (Fin teams × Fin sites × (Bool×Bool)) ≃ Fin (4*teams*sites) :=
  (((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) bitPair).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by ring)))

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM PackedHistoryCircuit TeamContraction.ProcessorSlots

/-- Decoder layout read from the static cube header and the copied common broadcast. -/
def Inputs.decoder (l : Inputs) (broadcast : ℕ) : HeaderDecode.Layout :=
  ⟨l.header,broadcast+1+l.profile,l.d,l.a,Nat.clog 2 l.a,Nat.clog 2 (l.cap+1),l.cap,
    l.header+13+l.entries,l.header+13+2*l.entries⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundFlatSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- All descriptor and expanded record counts agree, even for an arbitrary set of sites. -/
theorem flatten_records [Fintype P] [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (ex : Bool) (prior payload : p.layout.Site → ℕ) (test : p.layout.Site → Prop) :
    localRecords (flattenPack b p).layout ex prior payload test = localRecords p.layout ex prior payload test := by
  classical
  unfold localRecords testedWidth
  apply congrArg₂ Nat.add rfl
  rw [← Equiv.sum_comp (portEquiv k P b) (fun z => if test ((flattenPack b p).layout.attach z)
    then recordCost ex (bits z.2) else 0)]
  apply sum_congr rfl
  intro z _
  change (if test (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) then
      recordCost ex (bits ((portEquiv k P b z).2)) else 0) = _
  rw [Equiv.symm_apply_apply,← width_portEquiv bits k b z]

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridRoutedFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an original site, find the incident endpoint hop of each original lane. A
loop reads its source hop, as in the physical subdivision table. -/
noncomputable def endpointLane (v : N.Site) :
    CellBox.Lane N v → CellBox.Lane (N.subdivide routes) (.inl v)
  | .inl ⟨e,k⟩ =>
    if h : N.src e.val = v then .inl ⟨⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩,k⟩
    else .inl ⟨⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩,k⟩
  | .inr ⟨p,k⟩ => .inr ⟨⟨p.val, congrArg Sum.inl p.property⟩,k⟩

/-- The unchanged original descriptor follows its endpoint hops. At an inserted site
a truth table compares the two adjacent hop words bit for bit. -/
noncomputable def routedRule (original : ∀ v, Rule N v) :
    ∀ v, Rule (N.subdivide routes) v
  | .inl v =>
    match original v with
    | .truth f => .truth (fun b => f (b ∘ endpointLane N routes v))
    | .unary l report => .unary (endpointLane N routes v l) report
  | .inr j => .truth (fun b => decide (∀ k : Fin (N.width j.1),
      b (.inl ⟨⟨⟨j.1,j.2.castSucc⟩,Or.inr (by simp [Network.subdivide])⟩,k⟩) =
        b (.inl ⟨⟨⟨j.1,j.2.succ⟩,Or.inl (by simp [Network.subdivide])⟩,k⟩)))

variable {R : Type*} [Zero R] [One R]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridVerifierFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BorderVNP.ParseBatch VPVNP.BooleanTranscript
open scoped Classical

variable {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
variable {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W)
variable (weight : J → Bool → R) (report : J → Port)

/-- The descriptor classifies a site of any prewired weighted Boolean verifier. -/
noncomputable def verifierRule (v : (BooleanLayout.layout c weighted).Site) :
    Rule (BooleanLayout.layout c weighted).network v :=
  if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge c weighted j
    .unary (.inl ⟨⟨edge,Or.inr ((BooleanLayout.weightEdge_dst c weighted j).trans hw.choose_spec)⟩,0⟩)
      (report j)
  else
    .truth (fun read => decide (CellBox.localRow (BooleanLayout.layout c weighted).network
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read = 1))

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

/-- The integral lift of a public directed neighbor, in the physical factor ordering. -/
noncomputable def liftDirection (a : Direction q) : I → gamma 1 :=
  fun i => if enum.symm i = a.1 then ⟨a.2.val,routingGenerators_mem _ a.2.property⟩ else 1

omit [Fintype I] in
/-- Each integral letter reduces to its actual deck-grid channel. -/
theorem liftDirection_reduce (a : Direction q) (d : ℕ) (i : I) :
    (liftDirection enum a i : Deck d) = DeckGrid.step q d a (enum.symm i) := by
  by_cases h : enum.symm i = a.1 <;> simp [liftDirection,DeckGrid.step,productStep,h]

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedResourceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Sparse ABI parameters of the exterior fields. -/
structure Params where
  /-- One fewer than the number of teams. -/
  R : ℕ
  /-- Processors per team. -/
  processors : ℕ
  /-- Number of bits in one literal or pinned field. -/
  literal : ℕ
  /-- Width of the pair field. -/
  link : ℕ
  /-- Initial site-block width. -/
  g : ℕ
  /-- Number of initial grid sites. -/
  sites : ℕ

/-- Size of the four-slot rectangle appended after the internal cable rows. -/
def Params.slots (p : Params) := 4*(p.R+1)*p.sites

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedReplaySetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows
open TeamRowSources Scatter Assignment Padding.Banks Tally

/-- Numeric resource bounds of the concrete post-geometry arena. -/
structure Layout.ReplayRoom (ar : Layout) (w frame : ℕ) : Prop where
  axes : ar.header.a = ar.n+1
  alphabet : 0 < ar.header.d
  payload : 0 < ar.header.blocks*(ar.h*ar.b)
  positive : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  primary : frame+112 ≤ ar.header.header
  stopFit : ar.stop < 2^w
  fixedFit : LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s < 2^w
  capFit : declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s < 2^w

variable {Team : Type*}
variable (ar : Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)

end RoutingISA.CubeArena

namespace Cube.TeamRows

open RoutingISA

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FinitePrewireGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch Prewire Packing Packing.GridPlacement Cover TeamContraction
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {G : Type} [Group G] [Fintype G] {J : Type} [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ j', step j' = (step j)⁻¹} {load h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (route : Routed N place step invStep load h) (unit : ∀ e, N.width e ≤ 1)

section Actual
variable {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge)
    (B : Network D (Fin r × Fin n) (fun _ => 1))
    (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (pos : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The visible fields use their processor-major addresses in the full r*n
leaf capacity; the private tensor realization has at most the proposed
volume plus the linear sewing overhead. -/
noncomputable def fieldGrid (volume : ℕ) :
    Network D (Fin r × Fin (publicWidth T)) (fun _ => 1) :=
  publicGridSlots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (r*n) (Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits))
    (volume + 15*(r*n)) (q*(1+3*depth^3))

end Actual
end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomReportSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- An original report label carrying two immutable source names. -/
def sourceTag (parameter place : ℕ) : Port := ⟨parameter,place,0⟩

/-- The private serialized sidecar, in the same order as the compact report records. -/
def positions (next : ℕ) (fs : List Factor) : List TallySidecar.Position :=
  (sidecar next fs).map (fun x => ⟨x.1.base,x.1.copyStride,x.2⟩)

/-- The actual packet stores one three-word sidecar position per designated unary row. -/
@[simp] theorem positions_length (next : ℕ) (fs : List Factor) :
    (positions next fs).length = count fs := by simp [positions]

open VPVNP VPVNP.BooleanTranscript ParseBatch ParseBatchTrees ParseBatchVerifier

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)

/-- A sparse padding list requires at most one factor per local bit; every copy reuses
this list. A loop's two endpoint occurrences may share the same zero condition. -/
theorem factors_length_le (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) :
    (factors packing v addr).length ≤ Fintype.card {q : Q // src q = v ∨ dst q = v} * H := by
  unfold factors
  rw [List.length_map,Finset.length_toList]
  exact Finset.card_filter_le .. |>.trans_eq (by simp [LocalLane])

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPaddingBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse Finset
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)
variable (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)

/-- An actual Cayley cell sees no more than one outgoing and one incoming bit word
per generator. The private padding list costs at most that many full cable widths. -/
theorem cayley_ends {G J : Type} [Group G] [Fintype G] [Fintype J] (step : J → G) (g : G) :
    Fintype.card {q : G × J // q.1 = g ∨ q.1 * step q.2 = g} ≤ 2 * Fintype.card J := by
  simp only [Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  apply le_trans (b := ∑ q : G × J, ((if q.1 = g then 1 else 0)+(if q.1*step q.2 = g then 1 else 0)))
  · apply sum_le_sum
    intro q _
    by_cases h : q.1 = g <;> by_cases h' : q.1*step q.2 = g <;> simp [h,h']
  rw [sum_add_distrib,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  have ht (j : J) : (∑ x : G, if x*step j = g then 1 else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight (step j)) (fun x => if x = g then 1 else 0)
      _ = _ := by simp
  simp [ht, two_mul]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSiteEpochs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

namespace Factory

variable (F : Factory D K)

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

/-- The complete dependent history retains all physical routes of the final branch. -/
noncomputable def histories (bottom : F.State bits start 0) (t : ℕ) :=
  packHistory bottom (F.epoch deep) t

end Factory

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundTrackedRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- A relabelling by pack equality preserves every record-cap test. -/
theorem recordsWithin_transfer [Fintype P] {p y : PlacedPack D P bits K I d} (h : p = y)
    (data : RecordData p.pack.layout) (ex : Bool) (T : ℕ) :
    RecordsWithin y (transferData h data) ex T ↔ RecordsWithin p data ex T := by cases h; rfl

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthScalarLimits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile BankSite BankJoint BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed maximum arithmetic coefficient of the frozen record tape, over every
first spoke and every physical site of the paid identity. -/
noncomputable def birthWordCoefficient :=
  Finset.univ.sup fun t : Fin D × Bool => Finset.univ.sup fun v : TemplateSite e => wordCoefficient e t v

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)


end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicNodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Words and guards of the public records and one public name per opaque box. -/
def Site.publicNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

noncomputable abbrev L_C301 := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L_C301 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C301 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomGridSite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner



/-- The actual persistent bottom birth site, with one local work slab per copy.
The public layer has no information about the privately selected fine routes. -/
noncomputable def born (copies capFine capReport : ℕ) : Site :=
  let orig := capFine+incoming G v
  let stride := bottomStride orig capReport
  ⟨copies*stride, incoming (BottomRepeat.wide G copies) v,
    [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    [[.box 0 0 copies stride] ++ BottomRepeat.ties G channelID groupID v copies capFine stride]⟩

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteDataLayouts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Three words per ordered pair of product labels in the public pair directory. -/
def Layout.pairWriter (a : Layout) (frame : ℕ) : PairDirectory.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,a.header.blocks,a.pairDirectory⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGroupLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally

/-- Read the histogram on the physical product labels, incoming demands, and decoded dense rows. -/
def weightLayout (a : CubeArena.Layout) (frame axis : ℕ) : GroupWeights.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,axis,a.header.header+13+a.header.entries,
    a.header.volume a.n (selectorWidth a.n a.K a.h),a.groupWeights,a.cells,a.publicBase,
    a.demands,a.powerBase,a.alphabet,a.h*a.b,a.header.blocks⟩

/-- The group histogram, team totals, and ownership table share the length-only arena. -/
def teamLayout (a : CubeArena.Layout) (r : ℕ) : TeamNative.Layout :=
  ⟨r,a.header.d,a.groupWeights,a.teamTotals,a.ownerBase⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCompleteRoutes
section

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Shortening
open scoped Classical BigOperators

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L : ℝ}

/-- Every cable with different reduced endpoint addresses is active on this route. -/
def Cover.SiteRoutes.CoversCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c)) → s.active c

/-- The active mask is precisely the set of cables between different reduced endpoint addresses. -/
def Cover.SiteRoutes.ExactCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, s.active c ↔ reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))

/-- All cables with distinct surface endpoints belong to the physical charge mask. -/
def Shortening.PlacedPack.CoversCrossings (p : PlacedPack D P bits K I d) : Prop :=
  ∀ c, p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) → p.charged c

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSiteGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch Finset
open scoped Classical

variable {D q d : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- The vertex and channel numbering of a public directed Cayley grid. This
description applies also after grouping its exterior slots into intervals. -/
structure GridShape (N : Network D P bits) (q d : ℕ) where
  /-- All physical vertices, indexed by the product deck. -/
  vertex : N.Site ≃ (Fin q → Deck (d+1))
  /-- One physical cable for every site and every direction. -/
  channel : N.Edge ≃ ((Fin q → Deck (d+1)) × DeckGrid.Direction q)
  /-- The site component of the channel is its source. -/
  source : ∀ e, vertex (N.src e) = (channel e).1
  /-- The target is the source translated by the public direction letter. -/
  target : ∀ e, vertex (N.dst e) = (channel e).1 * DeckGrid.step q (d+1) (channel e).2

namespace GridShape

/-- Reindexing the deck coordinates from the finite numbered grid to the cube. -/
def coordinate (ord : Cube D ≃ Fin q) : (Fin q → Deck (d+1)) ≃ (Cube D → Deck (d+1)) :=
  ord.symm.arrowCongr (Equiv.refl _)

noncomputable def representative (d : ℕ) (g : Deck (d+1)) : gamma 1 :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose

theorem representative_eq (g : Deck (d+1)) : (representative d g : Deck (d+1)) = g :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose_spec

variable {N : Network D P bits} (S : GridShape N q d) (ord : Cube D ≃ Fin q)
variable [Field K] (F : Factory D K) (table : N.Tables K)

/-- Integral lifts of every public grid vertex. Their reductions are the
numbered grid sites in the cube coordinate convention. -/
noncomputable def origin (v : N.Site) : Cube D → gamma 1 :=
  fun i => representative d (S.vertex v (ord i))

/-- Reducing a vertex lift recovers its exact public physical site. -/
theorem origin_reduction (v : N.Site) :
    reduceMove d (S.origin ord v) = coordinate ord (S.vertex v) :=
  funext fun i => representative_eq (S.vertex v (ord i))

end GridShape
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFactoryRetention
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs

variable {D : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (F : Factory D K) {start T : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Each actual local epoch retains the child boxes at the vertices of its
own chosen profile. Both a direct and an input-sorted crossing can supply
this address map. -/
abbrev FactoryStepHosts := ∀ (n : ℕ) (_ : n < T) (c : Fin F.fan → F.State bits start n)
    (q : (F.epoch deep n c).Index), Retains (parallelPacks fun i => (c i).pack).layout
      ((F.epoch deep n c).term q).pack.layout

variable (step : FactoryStepHosts (bits := bits) F deep) (bottom : F.State bits start 0)

/-- Compose the true per-epoch site maps on the nested history, prefixing
each branch by its own child number. -/
noncomputable def factoryNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (F.histories deep bottom n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.pack) n (leavesEquiv F.fan Unit n fun _ => ())).layout
      ((F.histories deep bottom n).term q).pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := F.histories deep bottom n
    let c := fun i : Fin F.fan => H.term (q.1 i)
    exact (Retains.parallel fun i => factoryNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (step n (Nat.lt_of_succ_le hn) c q.2)

/-- Original vertex addresses for the true flattened outputs of the whole
factory, with the leaf number in the outer row-major order. -/
noncomputable def factoryOuterHosts (q : (F.histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.pack) T (fun _ => ())).trans
    (factoryNestedHosts F deep step bottom T le_rfl q).flat

end Diagonal.ExternalSew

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

variable {S} {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    {good : ∀ t, State S start P bits shape W t → Prop}

variable (deep : S.floor+1+S.drop*T ≤ start)

variable [∀ j, Fintype (W j)]

namespace Epoch

variable {deep} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch deep ht good V w) (c : Fin (fan S) → Admissible good t)

/-- The local tensor equality uses the very native histogram index of the circuit. -/
theorem epochTensor (x : Ports (width bits (fan S) (t+1))) :
    (parallelPacks (fun i => (c i).val.pack)).tensor x =
      ∑ q : E.F.Hist (E.run c).flat, ((E.term c q).val.pack).tensor x := by
  have h := (E.run c).output.tensor x
  rwa [funext (E.run c).originalPack] at h

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRetainedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit.Normalized
open scoped Classical
attribute [local instance] portFintype

section Abstract

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m}

/-- The old descriptor and private payload at a particular site. -/
def boxFields {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (data : RecordData N) (v : N.Site) : ℕ × ℕ := (data.prior v,data.payload v)

variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames)

end Abstract

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
variable {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view) (names : F.SaveNames)
variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
variable (flat : Fin (S.fanIn^S.rounds) → A 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
variable (original : ∀ i, (initial i).pack = input i) (fields : ∀ i, RecordData (input i).layout)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedCellRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement
open Shortening Finset Diagonal.ExternalSew Inherited InheritedBank
open scoped Classical

variable {R r t pins link inner n D : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (q depth : ℕ)
    (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedCellDeckEq
variable (copies : ℕ)
local notation "N" => seedBundle G q depth order position copies
local notation "H" => seedChannelWidth n r q depth
local notation "g" => GridHosts.inputBlockWidth r n q depth
local notation "J" => Direction q

theorem src_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1 = c then z else 0) = Fintype.card J*z := by
  rw [Fintype.sum_prod_type_right]; simp

theorem dst_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2 = c then z else 0) =
      Fintype.card J*z := by
  have one (j : J) : (∑ x : Fin q → Deck (depth+2), if x*step q (depth+2) j = c then z else 0) = z := by
    calc
      _ = ∑ x : Fin q → Deck (depth+2), if x = c then z else 0 := Equiv.sum_comp (Equiv.mulRight _) _
      _ = z := by simp
  rw [Fintype.sum_prod_type_right]; simp [one]

theorem attach_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ i : Fin (GridHosts.tileCount q depth), if order i = c then z else 0) = z := by
  calc
    _ = ∑ v : Fin q → Deck (depth+2), if v=c then z else 0 := Equiv.sum_comp order _
    _ = _ := by simp

/-- Exact source, target, port and box charges, including self-loops and all
zero-filled unused public channels. -/
theorem seed_localRecords (ex : Bool) (prior payload : (N).Site → ℕ) (c : Fin q → Deck (depth+2)) :
    localRecords N ex prior payload (fun v => v=c) =
      boxCost ex (prior c) (payload c) + 2*Fintype.card J*recordCost ex (copies*H) + recordCost ex (copies*g) := by
  let W := recordCost ex (copies*H)
  let Z := recordCost ex (copies*g)
  unfold localRecords testedWidth
  change (∑ v : Fin q → Deck (depth+2), if v=c then boxCost ex (prior v) (payload v) else 0) +
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1=c then W else 0) +
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2 = c then W else 0) +
    (∑ i : Fin (GridHosts.tileCount q depth), if order i = c then Z else 0) = _
  rw [src_sum,dst_sum,attach_sum]
  simp only [sum_ite_eq',mem_univ,ite_true,W,Z]
  ring

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

/-- Routed input, retained site widths, decoded cell ordinals, and the two constant references. -/
abbrev Wires (Move : Type*) (q d V E w b : ℕ) :=
  ((RouteRows.Pins Move q (d+1) V E w ⊕ (Fin V × Fin w)) ⊕ (Fin V × Fin b)) ⊕ Bool

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGridRoutes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew TeamContraction Shortening.PreparedBins Shortening.PublicCapacity
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (d : ℕ)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies

/-- Each grouped seed tile and directed channel retains its numbered deck-grid coordinates. -/
noncomputable def seedGeometry : GridShape N axes (d+1) :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

local notation "geom" => seedGeometry G d order position copies

/-- The integral lifts of the numbered tiles and the schedule's allowed generator on each
nonlocal directed channel. Grouping the external word retains this physical placement. -/
noncomputable def seedRoutes (table : (N).Tables K) : SiteRoutes (Pack.mk N table) (Cube D) (d+1) S.budget where
  origin := (geom).origin (factorEnum D).symm
  active a := decide ((geom).vertex ((N).src a) ≠ (geom).vertex ((N).dst a))
  step a ha := by
    refine ⟨liftDirection (factorEnum D) a.2,S.generators _ ?_ ?_⟩
    · intro one
      have reduced : DeckGrid.step axes (d+2) a.2 = 1 := by
        funext j
        have h := liftDirection_reduce (factorEnum D) a.2 (d+2) ((factorEnum D) j)
        simpa [one] using h.symm
      have h := of_decide_eq_true ha
      change a.1 ≠ a.1 * DeckGrid.step axes (d+2) a.2 at h
      exact h (by rw [reduced,mul_one])
    · intro i
      by_cases hi : (factorEnum D).symm i = a.2.1
      · right; simpa only [liftDirection,ite_eq_left hi] using a.2.2.property
      · left; simp only [liftDirection,ite_eq_right hi]
  aligned a _ := by
    rw [(geom).origin_reduction,(geom).origin_reduction]
    funext i
    change a.1 ((factorEnum D).symm i) * DeckGrid.step axes (d+2) a.2 ((factorEnum D).symm i) =
      a.1 ((factorEnum D).symm i) * (liftDirection (factorEnum D) a.2 i : Deck (d+2))
    rw [liftDirection_reduce]

/-- The reduced site on every stored route is the original grouped tile in the cube's factor order. -/
theorem seed_origin (table : (N).Tables K) (v : (N).Site) :
    reduceMove (d+1) ((seedRoutes S G d order position copies table).origin v) = GridShape.coordinate (factorEnum D).symm v :=
  (geom).origin_reduction (factorEnum D).symm v

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedRecordRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Packing Shortening Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The initial rectangle uses exactly the starting tile's assigned budget. -/
theorem boundary_zero (base : ℕ) : boundaryBudget S base 0 = base := by simp [boundaryBudget]

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateScalarHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The number of nearby tile names needed by any one inner stage, fixed by the schedule. -/
noncomputable def SiteSchedule.populationFactor : ℕ :=
  ∑ i : Fin S.rounds, (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w)

variable (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedSiteWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP

variable {pc reg operands routines R r w a : ℕ}

/-- The original literal field after the two compact cut lengths. It contains
the startup row's actual address, sorter block size, program-specific registers,
public operands, packet advice and all remaining literal bits. -/
def SiteData.enrichedFree (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (n ec link : ℕ) :
    Fin (R+1) → Fin r → Fin (setupWidth (w+1) n+(prefixCapacity r operands reg w n+1+a)) → Bool :=
  fun u j => entryTail (w+1) n
    (j.val*entryStride physical (w+1) n (prefixCapacity r operands reg w n+1+a) R link)
    (2^ec) (data.siteBits P n ec u j)

end TeamContraction.ProcessorSlots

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

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

/-- Current public fields, the final private staging extent per site, and the
original shared Boolean constants of the terminal geometry. -/
abbrev StagedWires (σ : Type) (s w : ℕ) := (σ ⊕ (Fin s × Fin w)) ⊕ Bool

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockTotal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Exact ordinary allowances for private placement, demand generation,
six-word bottom bundle publication and the two owned task directory scans. -/
def directoryWork (R V entries cells bundles : ℕ) :=
  PrivatePlacement.setup.slots+entries*15+1+
    (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)+
    (Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1)+
    (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedReceivedScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The scalar cap for the full signed directory, after adding its actual
zero and equality intervals to the complete named history. -/
def signedMarkedLimit (copies initialCap coefficient mass : ℕ) :=
  max (max 2 (max copies initialCap)) (max (coefficient*(mass+1)) (max 1 (15*mass)))

/-- The joint source range used by the physically prepared report array. -/
structure SignedReceivedScale (M ext w gadgets mass low Z digitBound : ℕ) : Prop where
  program : 1042*mass ≤ M
  publicWord : 0 < w
  wordFit : w ≤ M
  digitFit : M < 2^w
  gadgetsFit : gadgets ≤ M+1
  space : 3*M+gadgets*w ≤ ext
  digits : w ≤ digitBound
  marked : 3*M+Z ≤ 4*(M+ext+1)^3
  relative : low ≤ 4*(M+ext+1)^3

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockPhases
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

/-- The initial placement and populated demand directory before routing. -/
def beforeDirectory (R V entries : ℕ) := PrivatePlacement.setup.slots+entries*15+1+
  (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)

/-- The six-word bundle, cell-control and typed-task directories after routing. -/
def argumentDirectory (cells bundles : ℕ) := Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1+
  (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
    (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- The measured outer work of cell reports, supplemental placement, typed
packet staging and all private argument probes. -/
def cellWork (w publicWords powerSlots exterior : ℕ) :=
  5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots

/-- Split the finite allowances at the semantic cut points. Each of the
two independent cube windows can use its full fixed-format coefficient. -/
def phaseCharges (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) : PhaseCharges :=
  ⟨core,geometry+beforeDirectory R V entries+desc+decl,
    fixed+argumentDirectory cells bundles+32*desc+(82*cables+F*cubeUnits)+cellWork w publicWords powerSlots exterior,
    F*cubeUnits+64*(publicWords+powerSlots+H*cubeUnits)+rectangle,reader⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedScheduleCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Packing TeamScales Shortening Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {extra a E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A constant depending only on the initial deck dimension, accounting for all
initial directed cables, the four sewn cable slots, and every data candidate. -/
noncomputable def signedRowConstant (D : ℕ) := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))+18

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPacketNumerals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch TeamScales Packing DeckGrid Packing.Inherited FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open EnrichedOuter ExternalSew CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords
open CellPacketGeometry.SiteWords CellSparse.Packet GeometryAdvice TerminalCells
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

/-- The printed scalar widths of the signed packet on a chosen length. Here
`header` is the bit width used by the original opaque factor descriptors. -/
structure FrozenPacketNumerals (e : PaidIdentity K D m) (number : e.Entry → ℕ)
    (gadgets header word scalar mass : ℕ) : Prop where
  operands : scalar < 2^word
  counts : 15*mass+gadgets*word ≤ 2^word
  tags : ProgramSchemas.signedTagCapacity (e:=e) < 2^word
  paid : BoxRoster.paidWordLimit e < 2^word
  three : 3 < 2^word
  scalarIDs : ∀ t, number t < 2^word
  gadgetCount : gadgets < 2^word
  headerWidth : header < 2^word

variable {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

variable {start T cells live short native H E₁ A₁ hooks : ℕ}
    {seed : Format} {dir : Directory.Layout} {count : dir.entries=(fan S)^T*dir.sites}
    {number : e.Entry → ℕ} {scalar mass head : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLocatedFrozenTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- A public table and its real startup receipt. The task can be recovered
from the directory and output arity before filling any original assignment. -/
structure LocatedFrozenTable (reserve word ceiling n r teams tiles origins : ℕ)
    (installation : ℕ → ℕ → Prop) where
  /-- Total native words in the 37-control packet and its two appended sort banks. -/
  outputs : ℕ
  /-- Absolute addresses of the descriptor rows and the two original-bundle banks. -/
  directories : SignedTaskArena.GeometryDirectories
  /-- Lowered gate table before padding to the selected gate ceiling. -/
  raw : Table (Fin reserve ⊕ Fin 0) outputs word
  /-- The reader can install precisely this gate count and emitted word count. -/
  startup : installation raw.size outputs
  /-- The measured lowering fits its reserved gate block. -/
  raw_bound : raw.size ≤ ceiling
  /-- Padding the original lowering consumes exactly the reserved block. -/
  reserved_size : (raw.reserve ceiling).size = ceiling
  /-- Geometry evaluation, packet movement and the directory scan fit their common clock. -/
  timed : (GeometryAdviceRate.ticks ceiling reserve outputs word word+
    packetWords ceiling reserve outputs word*word+reserve+deliveryScanTicks origins teams tiles : ℕ) <
    (r:ℝ)*(n:ℝ)^(93/100:ℝ)
  /-- Both geometry evaluation and the serialized packet fit the batch budget. -/
  packet_bound : GeometryAdviceRate.ticks ceiling reserve outputs word word+
    packetWords ceiling reserve outputs word*word ≤ r*TeamScales.width n (95/100:ℝ)

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)






















end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCalendarPostRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open VPVNP TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.SignedTaskArena
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E dlog Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c charge : ℕ)

/-- The original parameter exponent slots and the complete positive reader fit
one batch at this length, simultaneously for every admissible chart. -/
def CalendarPostRateAt (n : ℕ) : Prop :=
  ∀ l, n=l+1 →
    let r := stretch b.ρ n
    let teams := b.physical.teamsPred n+1
    let w := b.physical.word n
    let limit := adv (adviceScale b.σ b.ρ n)
    ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField paid (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart teams r w w w (limit+6)), reader.charge≤c*(limit+1)^charge →
      let par := pairedTableParameters (l+1) size
      let scalars := Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
      teams*(par*Nat.clog 2 (r*(2*l+1)+1))≤r ∧
        512*(teams+1)*(par+scalars+1)*(w+1)+(7+reader.charge)≤r

end Diagonal

end BorderVNP
end Computability
end OAI

end


