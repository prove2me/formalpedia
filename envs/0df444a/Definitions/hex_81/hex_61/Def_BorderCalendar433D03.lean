-- Prove2me | Definitions.hex_81.hex_61.Def_BorderCalendar433D03
-- name    : BorderCalendar433D03
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:11:13.928208+00:00
-- url     : https://prove2.me/theorems/81615bc3-3ee3-503e-8ba5-1e1150b87473
-- title:
--   Simultaneous execution windows for the signed grid and reserved tables
-- statement:
--   At a fixed length the execution conditions give the grid and routing capacities, order of table operations, processor rates, private-work funding and the bounds for scanning, sorting and reporting. Adapted from OpenAI under Apache 2.0 to Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalLocatedTableFront.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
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
-- OAI.Computability.BorderVNP.ParseBooleanPowerSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {X W Param Gadget : Type} {s b : ℕ} [Fintype X] [Fintype W] [Fintype Param]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- Integral formal-polynomial entry of each selected binary exponent position. -/
noncomputable def powerWeight (j : Param × Fin b) (z : Bool) : MvPolynomial Param ℤ :=
  if z then MvPolynomial.X j.1 ^ (2^j.2.val) else 1

/-- Named unary factors read the supplying wire. All other physical entries are Boolean checks. -/
noncomputable def powerTags : (layout c weighted).network.Tables (Entry Param Gadget) :=
  fun v a x => if hj : ∃ j, weightSite c weighted j = v then
    let j := hj.choose
    unary j.1 j.2.val (a ⟨weightEdge c weighted j,Or.inr ((weightEdge_dst ..).trans hj.choose_spec)⟩ 0)
  else if (layout c weighted).tables (factor c powerWeight) v a x = 1 then 1 else 0

/-- The tagged entry of the indicated site reads exactly its original count bit. -/
theorem powerTags_at (j : Param × Fin b) (a x) :
    powerTags (Gadget := Gadget) c weighted (weightSite c weighted j) a x =
      unary j.1 j.2.val (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst ..)⟩ 0) := by
  have h : ∃ t, weightSite c weighted t = weightSite c weighted j := ⟨j,rfl⟩
  have he := (weightSite c weighted).injective h.choose_spec
  simp only [powerTags, dite_eq_left h, he]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (weightEdge c weighted) he)

/-- All fine weight occurrences remain distinct after replacing the visible inputs
with public slots, private interior edges and Boolean constants. -/
noncomputable def powerSites : PowerSites Unit Param Gadget b (layout c weighted).network (powerTags c weighted) where
  site := { toFun := fun w => weightSite c weighted w.2
            inj' := fun _ _ h => Prod.ext (Subsingleton.elim ..) ((weightSite c weighted).injective h) }
  named := by
    rintro ⟨_,p,j⟩ a x
    change (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 = 0 ∨
      (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 =
        Finsupp.single p (2^j.val)
    rw [powerTags_at]
    cases a ⟨weightEdge c weighted (p,j),Or.inr (weightEdge_dst ..)⟩ 0
    · exact Or.inl rfl
    · exact Or.inr rfl
  other := by
    intro v hv a x
    have h : ¬ ∃ j, weightSite c weighted j = v := fun ⟨j,hj⟩ => hv ⟨((),j),hj⟩
    simp only [powerTags,dite_eq_right h]
    split <;> rfl

/-- The tagged table interpreted over any coefficient ring is exactly the
scalar extension of the corresponding Boolean verifier with integral weights. -/
theorem powerTags_interpret {E : Type*} [CommRing E] (values : Gadget → E) (v a x) :
    interpret values (powerTags c weighted v a x) =
      map (Int.castRingHom E) ((layout c weighted).tables (factor c powerWeight) v a x) := by
  by_cases h : ∃ j, weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := h
    rw [powerTags_at,interpret_unary,weight_table]
    cases a ⟨weightEdge c weighted j,Or.inr (weightEdge_dst ..)⟩ 0 <;> simp [powerWeight]
  · rcases other_tables_zero_one c weighted powerWeight v (fun j he => h ⟨j,he.symm⟩) a x with hv | hv <;>
      simp [powerTags,h,hv]

/-- Interpretation specializes the entire physical network, summing every private bit. -/
theorem powerTags_value {E : Type*} [CommRing E] (values : Gadget → E) (x : X → Bool) :
    (layout c weighted).network.value (fun v z y => interpret values (powerTags c weighted v z y)) (fun i _ => x i) =
      map (Int.castRingHom E) ((layout c weighted).network.value
        ((layout c weighted).tables (factor c powerWeight)) (fun i _ => x i)) := by
  simp_rw [powerTags_interpret]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- An actual bit of the compacted output of the public placement scan. -/
abbrev Layout.PopulatedBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin (d.directory pp lp).length) × Fin ((d.directory pp lp)[i.val]).width

/-- Forget only the compression of empty rows. The bit number within the row
is retained unchanged. -/
def Layout.rawBit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (b : d.PopulatedBit pp lp) : d.CandidateBit pp lp :=
  ⟨d.populatedIndex pp lp b.1, ⟨b.2.val, by simpa only [← d.populatedRow pp lp] using b.2.isLt⟩⟩

theorem rawBit_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Injective (d.rawBit pp lp) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain rfl : i = i' := (d.populatedIndex pp lp).injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x : d.CandidateBit pp lp => x.2.val) e))

/-- The frame's private and live placement entries refer to distinct logical words
of the full supplied-input bank. Its prefix offsets may include other supplied words
that do not occur in this delivery directory. -/
structure BankPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (A : Type*) [Fintype A]
    {cells : ℕ} (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) where
  /-- Public supplied-word index corresponding to each private description or live-site word. -/
  key : d.DestinationKey ↪ A
  /-- The true number of private or live slots at each supplied word. -/
  width_eq : ∀ k, width (key k) = d.keyWidth k
  /-- The addressed physical placement table gives its actual owner and prefix displacement. -/
  entry : ∀ k, d.keyPlacement pp lp k =
    ((cell (key k)).val, DataSlabs.base cell id width (key k))

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

include place

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset Balancing
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

def cableInc (src dst : E → C) (c : C) : ℕ := (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card

def dataInc (recv : A → C) (c : C) : ℕ := (univ.filter fun a => c = recv a).card

theorem cable_total (src dst : E → C) (hne : ∀ e, src e ≠ dst e) :
    ∑ c, cableInc src dst c = 2*Fintype.card E := by
  simp only [cableInc,card_filter]
  rw [sum_comm]
  have each (e : E) : (∑ c : C, if c ∈ ({src e,dst e} : Finset C) then 1 else 0 : ℕ) = 2 := by
    rw [Fintype.sum_ite_mem, Finset.sum_const, Finset.card_pair (hne e)]
    rfl
  simp only [each, sum_const, card_univ, smul_eq_mul]; omega

theorem data_total (recv : A → C) : ∑ c, dataInc recv c = Fintype.card A := by
  simp only [dataInc,card_filter]
  rw [sum_comm]; simp

omit [DecidableEq C] in
theorem charge_le (inc : C → ℕ) (M : ℕ) (h : ∀ c, inc c ≤ M) :
    (∑ c, (inc c : ℝ)^2) ≤ (M : ℝ)*(∑ c, inc c : ℕ) := by
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum; intro c _
  rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h c) (Nat.cast_nonneg _)

/-- The full squared-incidence charge uses each endpoint of each cable and exactly one
receiving cell for each delivered bit. -/
theorem incidence_budget (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M) :
    (∑ c, ∑ j : Bins z, (limits src dst recv c j)^2) ≤
      (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) := by
  have hE := charge_le (cableInc src dst) M hm
  have hA := charge_le (dataInc recv) M hd
  rw [cable_total src dst hne, Nat.cast_mul, Nat.cast_ofNat] at hE
  rw [data_total recv] at hA
  have ec : (∑ c, (cableInc src dst c : ℝ)^2) ≤ 4*W*M := calc
    _ ≤ (M:ℝ)*(2*Fintype.card E) := hE
    _ ≤ (M:ℝ)*(2*(2*W)) := by gcongr
    _ = _ := by ring
  have ac : (∑ c, (dataInc recv c : ℝ)^2) ≤ W*M := calc
    _ ≤ (M:ℝ)*Fintype.card A := hA
    _ ≤ (M:ℝ)*W := by gcongr
    _ = _ := mul_comm _ _
  have hrow (c : C) : (∑ j : Bins z, (limits src dst recv c j)^2) =
      (z+1 : ℝ)^2*(cableInc src dst c : ℝ)^2+(z+1 : ℝ)*(dataInc recv c : ℝ)^2 := by
    rw [Fintype.sum_sum_type]
    simp [limits, cableInc, dataInc, sq]
  simp_rw [hrow]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ec (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ac (by positivity))

/-- The mean-increment algorithm satisfies Lemma 8.2 on any duplicate-free visiting order
covering the cells, with precisely the manuscript's volume and variance slack. -/
theorem balanced (src dst : E → C) (recv : A → C) (cs : List C) (nodup : cs.Nodup)
    (cover : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M)
    (slack : (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let label := follow (loads (z := z) src dst recv) cs ∅ (fun _ => 0)
    (∀ u v, Balancing.load (cable src dst u v) label ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, Balancing.load (datum recv u) label ≤ 4*W/(z+1 : ℝ) := by
  intro label
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans ha
  have hr := follow_le (loads (z := z) src dst recv) cs ∅ (fun _ => 0) (target E A z)
    (limits src dst recv) (conserve src dst recv hne) (mean_jump src dst recv)
  rw [← List.sum_toFinset _ nodup,cover,union_empty,mean_univ,mean_empty src dst recv hne] at hr
  have budget := incidence_budget (z:=z) src dst recv W M hne he ha hm hd
  have herr : energy (fun j => loads src dst recv j label) (target E A z) ≤ (W/(z+1 : ℝ)^2)^2 := by
    have hz : energy (target E A z) (target E A z) = 0 := by simp [energy]
    rw [hz,zero_add] at hr
    exact hr.trans (budget.trans slack)
  have one (j : Bins z) : loads src dst recv j label ≤ target E A z j + W/(z+1 : ℝ)^2 := by
    have hs := Finset.single_le_sum (f := fun k => (loads src dst recv k label-target E A z k)^2)
      (fun k _ => sq_nonneg _) (mem_univ j)
    have hsq := hs.trans herr
    have habs : |loads src dst recv j label-target E A z j| ≤ W/(z+1 : ℝ)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (div_nonneg hW (sq_nonneg _))).mp (by simpa using hsq)
    linarith only [le_abs_self (loads src dst recv j label-target E A z j), habs]
  constructor
  · intro u v
    have h := one (.inl (u,v))
    change Balancing.load (cable src dst u v) label ≤ Fintype.card E/(z+1 : ℝ)^2 + W/(z+1 : ℝ)^2 at h
    have hdiv := div_le_div_of_nonneg_right he (sq_nonneg (z+1:ℝ))
    rw [mul_div_assoc] at hdiv ⊢
    linarith only [h,hdiv,div_nonneg hW (sq_nonneg (z+1:ℝ))]
  · intro u
    have h := one (.inr u)
    change Balancing.load (datum recv u) label ≤ Fintype.card A/(z+1 : ℝ)+W/(z+1 : ℝ)^2 at h
    have hz : 1 ≤ (z+1:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) z]
    have hzpos : 0 < (z+1:ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right ha hzpos.le
    have hw : W/(z+1 : ℝ)^2 ≤ W/(z+1:ℝ) := div_le_div_of_nonneg_left hW hzpos
      (by nlinarith only [hz,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hz])
    rw [mul_div_assoc]
    linarith only [h,hdiv,hw,div_nonneg hW hzpos.le]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchBitSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords
open scoped Classical

variable {m g n r : ℕ}

/-- The bit-guess domain for `r` fixed-size blocks, before imposing any range, child,
or leaf constraints. -/
abbrev Guess (m g n r : ℕ) (d : Fin n) :=
  Fin r → Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool

/-- All the range, structure, and leaf conditions at once. -/
def Accepted (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) (bs : Guess m g n r d) : Prop :=
  ∀ i, CheckedBits d h (x i) (bs i)

/-- Count uses of one parameter by comparing its canonical record bits with the guessed
record at every slot. Sorting the same keys and counting each run yields this count. -/
noncomputable def uses (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) : ℕ :=
  ∑ i, (List.ofFn (bs i)).count (packBits t)

theorem count_packed (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n))
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    (rs.map packBits).count (packBits t) = (rs.map (fun z => Finsupp.single z (1 : ℕ))).sum t := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons, beq_iff_eq, packBits_injective.eq_iff]
    omega

/-- The count obtained from the raw record bits agrees with the grammar's occurrence
histogram for every tuple of accepted parses. -/
theorem uses_treeBits (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice (Fin g) d (x i)) (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d (fun i => treeBits d h (p i).1) t = counts d h x p t := by
  rw [uses, counts, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofFn_treeBits, count_packed, encode_histogram]

/-- A guessed batch is weighted by at most one unary polynomial factor for every
parameter and bit position in its total occurrence count. -/
noncomputable def bitWeight (d : Fin n) (bs : Guess m g n r d) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r*(2*d.val+1)+1)),
    if (uses d bs t).testBit j.val then X t ^ (2^j.val) else 1

/-- Contracting all raw record bits, rejecting malformed guesses and applying the unary
count-bit factors, gives exactly the product of the queried coefficients over the integers. -/
theorem product_eq_bit_sum (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
  let e : (∀ i, ParseChoice (Fin g) d (x i)) ≃ {bs // Accepted d h x bs} :=
    (Equiv.piCongrRight fun i => queryBitsEquiv d h (x i)).trans Equiv.subtypePiEquivPi.symm
  rw [product_eq_binary_weights]
  calc
    _ = ∑ p, bitWeight d (e p).val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = bitWeight d (fun i => treeBits d h (p i).1)
      simp only [bitWeight, uses_treeBits d h x p]
    _ = ∑ bs : {bs // Accepted d h x bs}, bitWeight d bs.val :=
      e.sum_comp (fun bs => bitWeight d bs.val)
    _ = ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp

end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanPacked
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Integer labels selected using the two sets of actual bits. -/
noncomputable def meanPackedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  MeanChoice.follow (MeanChoice.loads (fun b : LiveBit N cell => crossSrc N cell b.1)
    (fun b : LiveBit N cell => crossDst N cell b.1) (fun b : Balancing.Bits dataWidth => recv b.1))
    cs ∅ (fun _ => 0)

/-- Product labels decoded from the chosen numeric codes. -/
noncomputable def meanPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ meanPackedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- The incident-row chooser satisfies both capacity inequalities on the packed network. -/
theorem meanPackedLoads (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ)
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have slack := h.variance
  change (Z : ℝ)^2*(4*W*M)+Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at slack
  rw [← hzR] at slack
  obtain ⟨hc,ha⟩ := MeanChoice.balanced (z := z)
    (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
    (fun b : Balancing.Bits dataWidth => recv b.1) cs nodup cover W M (fun b => b.1.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence slack
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (meanPackedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    meanPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, meanPackedCodes, z, Z] using hx

/-- The physical crossing-bit embedding obtained by the incident-row chooser. -/
noncomputable def meanPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (meanPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (meanPackedLoads N cell recv dataWidth
      cs nodup cover n d hd h).1

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierLeavesEncoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchSort

variable {α : Type*} {m g n rows cap : ℕ}

/-- Fill unused sorting lanes with one fixed value. -/
def pad (rows : Fin rows → α) (dummy : α) (i : Fin cap) : α :=
  if h : i.val < _ then rows ⟨i.val,h⟩ else dummy

theorem ofFn_pad (a : Fin rows → α) (z : α) (h : rows ≤ cap) :
    List.ofFn (pad (cap := cap) a z) = List.ofFn a ++ List.replicate (cap-rows) z := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj hk
    simp only [List.getElem_ofFn, pad, List.getElem_append, List.length_ofFn]
    split <;> simp_all

/-- The numeric position in a canonical record fits the word width. -/
theorem position_lt (g n : ℕ) (i : Fin m) : i.val < 2 ^ recordWidth m g n :=
  i.isLt.trans_le ((le_max_left ..).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

/-- The prefix discriminates dummy keys and the selected bit. The position field
retains the same bit order as the physical record. -/
def keyBits (g n : ℕ) : Option (Fin m × Bool) → Fin (recordWidth m g n + 2) → Bool
  | none => Fin.cons true (fun _ => false)
  | some (i, b) => Fin.cons false (Fin.cons b (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩))

/-- Distinct labels, including the dummy, have distinct binary keys. -/
theorem keyBits_injective (m g n : ℕ) : Function.Injective (@keyBits m g n) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) e
  · rfl
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := Fin.cons_inj.mp e
    have ht := Fin.cons_inj.mp h.2
    have hij : i = j := Fin.ext (congrArg (fun z : Fin (2 ^ recordWidth m g n) => z.val) ((RAMSerialization.wordBits _).injective ht.2))
    rw [hij, ht.1]

/-- The two sorting arrays contain the same padded words exactly when the queried
variables have the multiset prescribed by the actual leaf records. -/
theorem padded_keys_iff (d : Fin n) (q : Fin m → Fin m × Bool)
    (records : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ cap) :
    (List.ofFn fun i : Fin cap => value (keyBits g n (pad (terminal ∘ records) none i))).Perm
      (List.ofFn fun i : Fin cap => value (keyBits g n (pad (some ∘ q) none i))) ↔
        Matches d q (List.ofFn records) := by
  let K := value ∘ (@keyBits m g n)
  have hK : Function.Injective K := (value_injective _).comp (keyBits_injective m g n)
  have hrep : Multiset.replicate (cap - m) (none : Option (Fin m × Bool)) =
      Multiset.replicate d.val none + Multiset.replicate (cap - rows) none := by
    rw [← Multiset.replicate_add]
    congr 1; omega
  change (List.ofFn (K ∘ pad (cap := cap) (terminal ∘ records) none)).Perm
    (List.ofFn (K ∘ pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [← List.map_ofFn, ← List.map_ofFn, ← Multiset.coe_eq_coe]
  change Multiset.map K (List.ofFn (pad (cap := cap) (terminal ∘ records) none)) =
    Multiset.map K (List.ofFn (pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [(Multiset.map_injective hK).eq_iff, ofFn_pad _ _ hcap, ofFn_pad _ _ (by omega : m ≤ cap)]
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  change _ ↔ (List.map terminal (List.ofFn records) : Multiset (Option (Fin m × Bool))) =
    Multiset.replicate d.val none + Multiset.map some (List.ofFn q)
  rw [hrep, ← add_assoc, add_left_inj]
  simp [List.map_ofFn, Function.comp_def, add_comm]

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchTwoReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TwoReads

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort BorderVNP.ParseBatchLookup
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {ι : Type*} {J a p : ℕ}

/-- Live fields for the table value and two requested address/value pairs per row. -/
structure Columns (ι : Type*) (J a p : ℕ) where
  /-- Table row payload. -/
  table : Fin J → Fin p → Expr ι
  /-- Only binary productions issue child reads. -/
  active : Fin J → Expr ι
  /-- The two child addresses, encoded most significant bit first. -/
  address : Fin J → Bool → Fin a → Expr ι
  /-- The depth and state requested at each child. -/
  payload : Fin J → Bool → Fin p → Expr ι

/-- The payload returned by a simultaneous read must equal the proposed payload.
An out-of-range address has no row that could satisfy this condition. -/
def Checks (c : Columns ι J a p) (z : ι → Bool) : Prop :=
  ∀ u side, (c.active u).eval z = true → ∃ v : Fin J,
    v.val = value (fun k => (c.address u side k).eval z) ∧
      (fun k => (c.table v k).eval z) = fun k => (c.payload u side k).eval z

/-- Number of Batcher address bits needed for the table and both reads. -/
def sortBits (J : ℕ) := Nat.clog 2 (3*J)

def index (hJ : 0 < J) (lane : Fin (2^(sortBits J))) : Fin J :=
  ⟨lane.val % J, Nat.mod_lt _ hJ⟩

def side (J : ℕ) (lane : Fin (2^(sortBits J))) : Option Bool :=
  if lane.val / J = 1 then some false else if lane.val / J = 2 then some true else none

def position (u : Fin J) (t : Fin 3) : Fin (2^(sortBits J)) :=
  ⟨t.val*J+u.val, lt_of_lt_of_le (by have := t.isLt; have := u.isLt; nlinarith) (Nat.le_pow_clog (by decide) _)⟩

theorem index_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) : index hJ (position u t) = u := by
  apply Fin.ext
  simp only [index, position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]

theorem side_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) :
    side J (position u t) = if t.val = 1 then some false else if t.val = 2 then some true else none := by
  simp [side, position, Nat.mul_comm t.val J, Nat.mul_add_div hJ, Nat.div_eq_of_lt u.isLt]

def tableAt (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) : Option (Fin p → Bool) :=
  if h : k < J then some (fun j => (c.table ⟨k,h⟩ j).eval z) else none

theorem tableAt_iff (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) (out : Fin p → Bool) :
    tableAt c z k = some out ↔ ∃ v : Fin J, v.val = k ∧ (fun j => (c.table v j).eval z) = out := by
  constructor
  · unfold tableAt
    split
    · intro he; exact ⟨_,rfl,Option.some.inj he⟩
    · simp
  · rintro ⟨v,rfl,rfl⟩
    simp [tableAt, v.isLt]

def tableRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) : Row (Fin p → Bool) :=
  ⟨u.val, false, fun k => (c.table u k).eval z⟩

def childRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) (s : Bool) : Row (Fin p → Bool) :=
  ⟨value (fun k => (c.address u s k).eval z), true, fun k => (c.payload u s k).eval z⟩

def row (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) (lane : Fin (2^(sortBits J))) :
    Row (Fin p → Bool) :=
  let u := index hJ lane
  match side J lane with
  | none => tableRow c z u
  | some s => if (c.active u).eval z then childRow c z u s else tableRow c z u

theorem spec (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    TableSpec (tableAt c z) (row hJ c z) := by
  constructor
  · intro lane
    cases hs : side J lane with
    | none => simp [row, hs, tableAt, tableRow, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z <;>
        simp [row, hs, ha, tableAt, tableRow, childRow, (index hJ lane).isLt]
  · intro k val hv
    obtain ⟨u,hu,_⟩ := (tableAt_iff c z k val).mp hv
    refine ⟨position u 0, ?_⟩
    simpa [row, index_position, side_position hJ, tableRow] using hu

theorem rows_check_iff (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    (∀ lane, tableAt c z (row hJ c z lane).address = some (row hJ c z lane).payload) ↔ Checks c z := by
  constructor
  · intro h u s ha
    let t : Fin 3 := if s then 2 else 1
    have hh := h (position u t)
    cases s <;> simpa [row, index_position, side_position hJ, t, ha, childRow, tableAt_iff] using hh
  · intro h lane
    cases hs : side J lane with
    | none => simp [row, hs, tableRow, tableAt, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z with
      | false => simp [row, hs, ha, tableRow, tableAt, (index hJ lane).isLt]
      | true =>
        simpa [row, hs, ha, childRow, tableAt_iff] using h (index hJ lane) s ha

def tableKey (c : Columns ι J a p) (u : Fin J) :=
  bits (ParseRecords.constWord a u.val) (.const false) (c.table u)

def requestKey (c : Columns ι J a p) (u : Fin J) (s : Bool) :=
  bits (c.address u s) (.const true) (c.payload u s)

/-- Pack the table and both conditional read requests into a power-of-two block. -/
def expr (hJ : 0 < J) (c : Columns ι J a p) (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) :
    Expr ι :=
  let u := index hJ lane
  match side J lane with
  | none => tableKey c u k
  | some s => mux (c.active u) (requestKey c u s k) (tableKey c u k)

theorem decoded (hJ : 0 < J) (hwidth : J ≤ 2^a) (c : Columns ι J a p) (z : ι → Bool)
    (lane : Fin (2^(sortBits J))) :
    fromWord p (selectedPayload a id) (fun k => (expr hJ c lane k).eval z) = row hJ c z lane := by
  let E := fun e : Expr ι => e.eval z
  have tableDecoded (u : Fin J) : fromWord p (selectedPayload a id) (E ∘ tableKey c u) = tableRow c z u := by
    simp only [tableKey, map_bits, fromWord_bits, selectedPayload_bits]
    have h := ParseRecords.constWord_value z a u.val (u.isLt.trans_le hwidth)
    exact congrArg (fun v => Row.mk v false (E ∘ c.table u)) h
  have requestDecoded (u : Fin J) (s : Bool) :
      fromWord p (selectedPayload a id) (E ∘ requestKey c u s) = childRow c z u s := by
    simp only [requestKey, map_bits, fromWord_bits, selectedPayload_bits]
    rfl
  cases hs : side J lane with
  | none => simpa [expr, row, hs, E, Function.comp_def] using tableDecoded (index hJ lane)
  | some s =>
    cases ha : (c.active (index hJ lane)).eval z with
    | false => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using tableDecoded (index hJ lane)
    | true => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using requestDecoded (index hJ lane) s

/-- Compile simultaneous child lookups into a Boolean frame after any preceding shared gates. -/
noncomputable def frame {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι)
    (hJ : 0 < J) (c : Columns ι J a p) : Frame σ Unit :=
  lookupFrame (f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) id

/-- The emitted gates check both child requests at every active row. -/
theorem frame_eval {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (hwidth : J ≤ 2^a) (c : Columns ι J a p) (x : σ → Bool) :
    (frame f hJ c).eval x () = true ↔ Checks c (f.eval x) := by
  let g := f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2
  let z := f.eval x
  have dec (i) : fromWord p (selectedPayload a id) (fun k => g.eval x (i,k)) = row hJ c z i := by
    simpa only [g, z, Frame.step_eval] using decoded hJ hwidth c z i
  have htable : TableSpec (tableAt c z) (fun i => fromWord p (selectedPayload a id) (fun k => g.eval x (i,k))) := by
    simpa only [dec] using spec hJ c z
  change (lookupFrame g id).eval x () = true ↔ _
  rw [lookupFrame_eval g id x (tableAt c z) htable, ← rows_check_iff hJ c z]
  apply forall_congr'
  intro i
  rw [← dec i, row_from_pins]
  rfl

/-- Each primitive field bit is a wire selection or constant in a packed child lookup. -/
def UnitFields (c : Columns ι J a p) : Prop :=
  (∀ u j, (c.table u j).size ≤ 1) ∧ (∀ u, (c.active u).size ≤ 1) ∧
  (∀ u s j, (c.address u s j).size ≤ 1) ∧ (∀ u s j, (c.payload u s j).size ≤ 1)

theorem expr_size (c : Columns ι J a p) (h : UnitFields c) (hJ : 0 < J)
    (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) : (expr hJ c lane k).size ≤ 8 := by
  have hh (u : Fin J) : ∀ k, (tableKey c u k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (ParseRecords.constWord a u.val)
      (Fin.cons (.const false) (c.table u)) (fun _ => le_rfl) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.1 u j)
  have hq (u : Fin J) (s : Bool) : ∀ k, (requestKey c u s k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (c.address u s)
      (Fin.cons (.const true) (c.payload u s)) (h.2.2.1 u s) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.2.2.2 u s j)
  cases hs : side J lane with
  | none => simpa only [expr, hs] using (hh (index hJ lane) k).trans (by decide : 1 ≤ 8)
  | some s =>
    simp only [expr, hs, mux, StatementCircuit.Expr.size]
    have ha := h.2.1 (index hJ lane)
    have ht := hh (index hJ lane) k
    have hr := hq (index hJ lane) s k
    omega

/-- Gate cost including table packing, both reads, sorting, and the adjacent checks. -/
theorem frame_size {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (c : Columns ι J a p) (h : UnitFields c) :
    let b := sortBits J
    (frame f hJ c).size ≤ f.size + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11)+2 := by
  have hs := Frame.step_size_le f (fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) 8
    (fun i => expr_size c h hJ i.1 i.2)
  simp only [Pins, Fintype.card_prod, Fintype.card_fin] at hs
  exact (lookupFrame_size _ _).trans (by gcongr)

end TwoReads

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRowFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Actual AND/OR/NOT check on one raw row, including the fixed state at index zero. -/
def localFlag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let root := if u.val = 0 then
    (eqWord (rawWord w 1) (constWord w d.val)).and (eqWord (rawWord w 0) (constWord w h.val))
    else .const true
  let inside := wordLE (rawWord w 1) (constWord w ((2*d.val - u.val)/2))
  (rawFormat m g n).and (inside.and root)

/-- The three local tests hold exactly when this row is a canonical label, fits in
its interval, and has the prescribed layer and state if it is at the root. -/
theorem localFlag_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : BitSlot (recordWidth m g n) → Bool) :
    (localFlag m d h u).eval z = true ↔
      ∃ t, unpack m g n (fieldsOfBits z) = some t ∧ u.val + 2*depth t < 2*d.val+1 ∧
        (u.val = 0 → depth t = d.val ∧ state t = h) := by
  let w := workingWidth m g n
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have hW := workingWidth_bound m g n
  have hidx := u.isLt
  have hd := d.isLt
  have hg := h.isLt
  have layer := rawWord_value hw 1 z
  have parent := rawWord_value hw 0 z
  change wordValue z (rawWord w 1) = (fieldsOfBits z).layer at layer
  change wordValue z (rawWord w 0) = (fieldsOfBits z).parent at parent
  have cb := constWord_value z w ((2*d.val-u.val)/2) (by dsimp [w]; omega)
  have cd := constWord_value z w d.val (by dsimp [w]; omega)
  have ch := constWord_value z w h.val (by dsimp [w]; omega)
  have payload {t : GrammarLabel (Fin m × Bool) (Fin g) n} (ht : unpack m g n (fieldsOfBits z) = some t) :
      (fieldsOfBits z).layer = depth t ∧ (fieldsOfBits z).parent = (state t).val := by
    rw [unpack_eq_some_iff.mp ht]
    rcases t with t | ⟨a,i,b,j,k⟩ <;> exact ⟨rfl,rfl⟩
  change ((rawFormat m g n).and ((wordLE (rawWord w 1) (constWord w ((2*d.val-u.val)/2))).and
    (if u.val = 0 then (eqWord (rawWord w 1) (constWord w d.val)).and
      (eqWord (rawWord w 0) (constWord w h.val)) else .const true))).eval z = true ↔ _
  by_cases hu : u.val = 0
  · simp only [hu, ite_true, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, eqWord_eval, layer, parent, cd, ch, true_implies,
      Nat.sub_zero, Nat.zero_add] at cb ⊢
    rw [cb]
    constructor
    · rintro ⟨⟨t,ht⟩, hl, he, hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨t,ht,by omega, by omega, Fin.ext (hS.symm.trans hs)⟩
    · rintro ⟨t,ht,hl,he,hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨⟨t,ht⟩, by omega, hL.trans he, hS.trans (congrArg Fin.val hs)⟩
  · simp only [hu, ite_false, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, layer, cb, and_true, false_implies]
    constructor
    · rintro ⟨⟨t, ht⟩, hle⟩
      have hh := (payload ht).1
      exact ⟨t, ht, by omega⟩
    · rintro ⟨t, ht, hle⟩
      have hh := (payload ht).1
      exact ⟨⟨t,ht⟩, by omega⟩

theorem localFlag_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    (localFlag m d h u).size ≤ 300*(workingWidth m g n + 1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have hf : (rawFormat m g n).size ≤ 165*w+40 := rawFormat_size ..
  have hi := wordLE_size _ _ (by decide : 1 ≤ 1) (raw 1) (con ((2*d.val-u.val)/2))
  have hd := eqWord_size _ _ (raw 1) (con d.val)
  have hh := eqWord_size _ _ (raw 0) (con h.val)
  change _ ≤ 300*(w+1)^2
  unfold localFlag
  split <;> simp only [StatementCircuit.Expr.size] <;> nlinarith

/-- The outputs for one row. Words are ordered as left and right address/layer/state
triples, with the most significant bit first. -/
def rowExpressions {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    BitSlot (workingWidth m g n) → Expr (BitSlot (recordWidth m g n))
  | .inl false => localFlag m d h u
  | .inl true => .input (.inl false)
  | .inr (k,j) => requestWordExpr m g n u.val k j

/-- Parallel local frame over one tree's entire block, taking the raw record bits as its inputs. -/
noncomputable def rowFrame {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (Fin (2*d.val+1) × BitSlot (recordWidth m g n))
      (Fin (2*d.val+1) × BitSlot (workingWidth m g n)) :=
  (Frame.initial id).step fun (t : Fin (2*d.val+1) × BitSlot (workingWidth m g n)) =>
    (rowExpressions m d h t.1 t.2).rename (fun i => (t.1,i))

/-- Each row is read directly from its own physical bits. -/
theorem rowFrame_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) (i : BitSlot (workingWidth m g n)) :
    (rowFrame m d h).eval z (u,i) = (rowExpressions m d h u i).eval (fun j => z (u,j)) := by
  simp [rowFrame]

/-- The frame's format/interval/root output is equivalent to the exact local conditions. -/
theorem rowFrame_valid {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl false) = true ↔
      ∃ t, unpack m g n (fieldsOfBits fun j => z (u,j)) = some t ∧
        u.val + 2*depth t < 2*d.val+1 ∧ (u.val = 0 → depth t = d.val ∧ state t = h) := by
  rw [rowFrame_eval]
  exact localFlag_eval ..

/-- The second flag is the raw row's binary-production tag. -/
theorem rowFrame_tag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl true) = z (u,.inl false) :=
  rowFrame_eval ..

/-- The selected word on a checked production has the exact address, layer, or state
of the appropriate child. -/
theorem rowFrame_requestWords {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool)
    (a : Fin n) (v i j : Fin g) (b : Fin a.val)
    (hz : unpack m g n (fieldsOfBits fun k => z (u,k)) = some (.inr ⟨a,v,b,i,j⟩)) (k : Fin 6) :
    value (fun t => (rowFrame m d h).eval z (u,.inr (k,t))) = requestValues u.val a b i j k := by
  simp only [rowFrame_eval]
  exact requestWordExpr_eval u.val (by have := u.isLt; have := d.isLt; omega) a v i j b _
    (unpack_eq_some_iff.mp hz) k

/-- The total AND/OR/NOT gate count is linear in the number of rows times a cubic
polynomial in the working width. -/
theorem rowFrame_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    let w := workingWidth m g n
    (rowFrame m d h).size ≤ (2*d.val+1) * (2+6*w) * (300*(w+1)^2) := by
  let w := workingWidth m g n
  apply (Frame.step_size_le _ _ (300*(w+1)^2) ?_).trans
  · simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, card_bitSlot]
    rfl
  · rintro ⟨u, flag | ⟨k,j⟩⟩ <;> rw [StatementCircuit.Expr.size_rename]
    · cases flag
      · exact localFlag_size ..
      · exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos w) _))
    · exact requestWordExpr_size ..

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierLeaves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n rows b : ℕ}

def rowExpr (m g n rows : ℕ) (i : Fin rows) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.input (.inr (i, .inl false)))
    (Fin.cons (.input (.inr (i, .inl true))) fun j => .input (.inr (i, .inr (5, j))))

def queryExpr (g n rows : ℕ) (i : Fin m) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.const false) (Fin.cons (.input (.inl i)) fun j =>
    .const (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩ j))

def dummyExpr (m g n rows : ℕ) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  fun j => .const (keyBits (m := m) g n none j)

def prepare (m g n rows b : ℕ) :
    SortInputs b (recordWidth m g n + 2) → Expr (Inputs m g n rows)
  | .inl (i, j) => if h : i.val < rows then rowExpr m g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j
  | .inr (i, j) => if h : i.val < m then queryExpr g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j

/-- The shared-gate Boolean verifier for the leaf multiset. Its two sort arrays
are filled deterministically with record labels and the external query. -/
noncomputable def frame (m g n rows b : ℕ) : Frame (Inputs m g n rows) Unit :=
  (compareFrame b (recordWidth m g n + 2)).subst ((Frame.initial id).step (prepare m g n rows b))

/-- Canonical input values used to state the correspondence with typed records. -/
def inputBits (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) : Inputs m g n rows → Bool :=
  Sum.elim q (fun a => packBits (r a.1) a.2)

theorem rowExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin rows) :
    (fun j => (rowExpr m g n rows i j).eval (inputBits q r)) = keyBits g n (terminal (r i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
  all_goals
    rcases hr : r i with ⟨a,v,bit⟩ | ⟨d,a,l,u,v⟩ <;>
      simp [rowExpr, StatementCircuit.Expr.eval, inputBits, hr, packBits, terminal, pack, keyBits,
        Fields.word, RAMSerialization.wordBits_zero]

theorem queryExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin m) :
    (fun j => (queryExpr g n rows i j).eval (inputBits q r)) = keyBits g n (some (i, q i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
    simp [queryExpr, StatementCircuit.Expr.eval, inputBits, keyBits]

theorem prepare_left (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inl (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (terminal ∘ r) none i) := by
  by_cases h : i.val < rows
  · simpa only [prepare, h, ↓reduceDIte, pad, Function.comp_apply] using rowExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

theorem prepare_right (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inr (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (fun t => some (t, q t)) none i) := by
  by_cases h : i.val < m
  · simpa only [prepare, h, ↓reduceDIte, pad] using queryExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

/-- On canonical preorder records the concrete Boolean circuit accepts exactly the
multiset of leaves requested by the external query, with all multiplicities. -/
theorem frame_eval (d : Fin n) (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval (inputBits q r) () = true ↔
      Matches d (fun i => (i, q i)) (List.ofFn r) := by
  have hinput : (Frame.initial id).eval (inputBits q r) = inputBits q r := by
    funext t
    simp
  simp only [frame, Frame.subst_eval, compareFrame_eval, Frame.step_eval, hinput]
  simp_rw [prepare_left, prepare_right]
  exact padded_keys_iff d (fun i => (i, q i)) r hd hm hcap

/-- Arbitrary guessed bit strings that pass the format checks agree with the
canonical input. In particular, unused bits create no extra accepting encodings. -/
theorem frame_eval_of_unpacked (d : Fin n) (x : Inputs m g n rows → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hr : ∀ i, unpack m g n (fieldsOfBits (fun j => x (.inr (i,j)))) = some (r i))
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval x () = true ↔
      Matches d (fun i => (i, x (.inl i))) (List.ofFn r) := by
  have hx : x = inputBits (fun i => x (.inl i)) r := by
    funext i
    rcases i with t | ⟨i,j⟩
    · rfl
    · exact congrFun (unpack_bits_iff.mp (hr i)) j
  conv_lhs => rw [hx]
  exact frame_eval d _ r hd hm hcap

theorem prepare_size (t : SortInputs b (recordWidth m g n + 2)) :
    (prepare m g n rows b t).size ≤ 1 := by
  rcases t with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [prepare] <;> split
  all_goals
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
      simp [rowExpr, queryExpr, dummyExpr, StatementCircuit.Expr.size]

/-- Near-linear gate count at a power-of-two row bound. The additive cost is
the wiring of the two key blocks and the scan after sorting. -/
theorem frame_size (m g n rows b : ℕ) :
    let w := recordWidth m g n + 2
    (frame m g n rows b).size ≤ 2 * (b^2 * (2^b * (24*w+1))) + 12 * (2^b * w) + 2 := by
  let w := recordWidth m g n + 2
  have h := Frame.step_size_le (Frame.initial (id : Inputs m g n rows → Inputs m g n rows))
    (prepare m g n rows b) 1 (fun t => prepare_size t)
  simp only [Frame.initial_size, zero_add, mul_one, SortInputs, Pins, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at h
  have hs := compareFrame_size b w
  dsimp only
  rw [frame, Frame.subst_size]
  dsimp only [w] at hs
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Distinct binary records have distinct complete keys. -/
theorem recordKey_injective (m g n : ℕ) : Function.Injective (@recordKey m g n) := by
  intro v w e
  have h := (numberWords _).injective e
  funext i
  simpa [Function.comp_apply] using congrFun h ((labelPins m g n).symm i)

/-- All occurrence bits in their sorting positions. -/
noncomputable def occurrenceBits {m g n r : ℕ} {d : Fin n} (bs : Guess m g n r d) :
    Use r d × Fin (labelWidth m g n) → Bool :=
  fun p => bs p.1.1 p.1.2 (labelPins m g n p.2)

theorem count_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) (a : α) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- The marker keyed by a grammar label reads exactly its total number of uses,
including all repetitions in the same tree or in different batch queries. -/
theorem label_uses {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    useCount (useLabel (occurrenceBits bs)) (recordKey (packBits t)) = uses d bs t := by
  classical
  simp only [useCount, Finset.card_filter, Use, Fintype.sum_prod_type, uses, count_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if recordKey (bs i j) = recordKey (packBits t) then 1 else 0) = _
  simp only [(recordKey_injective m g n).eq_iff]

/-- A canonical histogram guess fixes the bit of every unary parameter weight. -/
theorem canonical_weightPin {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) (weightPin d t j) =
      (uses d bs t).testBit j.val := by
  let g' := canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)
  let k := recordKey (packBits t)
  have h : pinValue g' k true = uses d bs t := by
    rw [canonicalGuess_value, ite_eq_left rfl, label_uses]
  exact (value_testBit (fun i => g' (k,true,i)) (j.castLE (countWidth_le m g r d))).symm.trans
    (congrArg (fun q : ℕ => q.testBit j.val) h)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier
open VPVNP ParseRecords ParseBatchCounts

/-- Numerical bounds on the actual label and histogram word layouts. -/
structure HistogramBudget (m g r : ℕ) (d : Fin m) : Prop where
  /-- The complete binary-label alphabet fits in the number of copies. -/
  keys : 2 ^ labelWidth m g m ≤ r
  /-- Every raw field fits the common size used for the logarithms. -/
  fieldRange : max m (max g m) + 1 ≤ 2 * m * r
  /-- Each use belongs to one of `r` trees with at most `2m` nodes. -/
  uses : r * (2 * d.val + 1) ≤ 2 * m * r
  /-- All use rows, key markers, and padding fit this many sorting lanes. -/
  lanes : 2 ^ histogramWidth m g r d ≤ 6 * m * r
  /-- The complete raw record has logarithmic width. -/
  labelBits : labelWidth m g m ≤ 6 * Nat.clog 2 (2 * m * r) + 2
  /-- The rank/count and sorting address words have logarithmic width. -/
  histogramBits : histogramWidth m g r d ≤ Nat.clog 2 (2 * m * r) + 2

/-- The absolute replication exponent 24 suffices for every smaller grammar and
all parse degrees below the matrix order. -/
theorem histogramBudget_of_replication {m g s r : ℕ} (d : Fin m)
    (hg : g ≤ 2 * m + s + 1) (hr : (m + s + 2) ^ 24 ≤ r) : HistogramBudget m g r d := by
  let z := m + s + 2
  let x := max m (max g m) + 1
  let a := labelWidth m g m
  let u := r * (2 * d.val + 1)
  have hm : 1 ≤ m := (Nat.zero_le d.val).trans_lt d.isLt
  have hx : 0 < x := Nat.succ_pos _
  have hz : 2 ≤ z := by dsimp [z]; omega
  have hxz : x ≤ 2 * z := by dsimp [x, z]; omega
  have hroot : 2 ^ Nat.clog 2 x ≤ 4 * z := (TeamSorting.padding_lt_twice hx).le.trans (by omega)
  have hkeys : 2 ^ a ≤ r := calc
    2 ^ a = 4 * (2 ^ Nat.clog 2 x) ^ 6 := by
      change 2 ^ (2 + 6 * Nat.clog 2 x) = _
      rw [pow_add, Nat.mul_comm 6 _, pow_mul]
      rfl
    _ ≤ 4 * (4 * z) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
    _ = 4 ^ 7 * z ^ 6 := by ring
    _ ≤ z ^ 18 * z ^ 6 := by
      apply Nat.mul_le_mul_right
      exact (by decide : 4 ^ 7 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left hz 18)
    _ = z ^ 24 := (pow_add z 18 6).symm
    _ ≤ r := hr
  have hzr : z ≤ r := (Nat.le_self_pow (by decide : 24 ≠ 0) z).trans hr
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have hrange : x ≤ 2 * m * r := hxz.trans (by nlinarith only [hzr, hmr])
  have huses : u ≤ 2 * m * r := by
    have hd := d.isLt
    change r * (2 * d.val + 1) ≤ _
    exact (Nat.mul_le_mul_left r (show 2 * d.val + 1 ≤ 2 * m by omega)).trans_eq (mul_comm ..)
  have hpos : 0 < u + 2 ^ a := Nat.add_pos_right _ (Nat.two_pow_pos a)
  have hpad := (TeamSorting.padding_lt_twice hpos).le
  have hbits : Nat.clog 2 (u + 2 ^ a) ≤ Nat.clog 2 (2 * m * r) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add 2 (Nat.clog 2 (2 * m * r)) 2]
    have hcap := Nat.le_pow_clog (by decide : 1 < 2) (2 * m * r)
    change u + 2 ^ a ≤ 2 ^ Nat.clog 2 (2 * m * r) * 4
    nlinarith only [huses, hkeys, hmr, hcap]
  refine ⟨hkeys, hrange, huses, ?_, ?_, hbits⟩
  · change 2 ^ Nat.clog 2 (u + 2 ^ a) ≤ _
    exact hpad.trans (by nlinarith only [huses, hkeys, hmr])
  · change 2 + 6 * Nat.clog 2 x ≤ _
    have h := Nat.clog_mono_right 2 hrange
    omega

/-- The actual canonical grammar labels inject into the histogram keys, so the
number of unary-weight wires is bounded by the number of keys times the count width. -/
theorem grammarWeightCount_le {m g r : ℕ} (d : Fin m) :
    Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 2 ^ labelWidth m g m * histogramWidth m g r d := by
  have h := Fintype.card_le_of_injective (recordKey ∘ packBits :
    GrammarLabel (Fin m × Bool) (Fin g) m → Fin (2 ^ labelWidth m g m))
    ((recordKey_injective m g m).comp packBits_injective)
  rw [Fintype.card_fin] at h
  exact Nat.mul_le_mul h (countWidth_le m g r d)

/-- The histogram circuit, on the padded use/marker array with its actual widths,
costs at most a constant times `m*r` times the cube of the binary logarithm. -/
theorem HistogramBudget.gates {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    (histogramFrame (histogramLayout m g r d)).size ≤
      1152000 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) ^ 3 := by
  apply (histogramFrame_size_per_row _).trans
  have hw : histogramWidth m g r d + 2 ≤ 4 * (Nat.clog 2 (2 * m * r) + 1) := by
    have := h.histogramBits
    omega
  calc
    _ ≤ 3000 * (6 * m * r) * (4 * (Nat.clog 2 (2 * m * r) + 1)) ^ 3 := by gcongr; exact h.lanes
    _ = _ := by ring

/-- Total raw input, parse guess, auxiliary rank/count and unary-weight wire budget.
The first summand is the free query and the others are counted separately. -/
theorem HistogramBudget.wires {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    m * r + r * (2 * d.val + 1) * labelWidth m g m +
      2 * 2 ^ labelWidth m g m * histogramWidth m g r d +
      Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 20 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) := by
  let l := Nat.clog 2 (2 * m * r)
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left _ ((Nat.zero_le d.val).trans_lt d.isLt)
  have hk := h.keys.trans hmr
  have hraw := Nat.mul_le_mul h.uses h.labelBits
  have haux := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) h.histogramBits
  have hweights := (grammarWeightCount_le (g := g) (r := r) d).trans (Nat.mul_le_mul hk h.histogramBits)
  change _ ≤ 20 * (m * r) * (l + 1)
  change _ ≤ 2 * m * r * (6 * l + 2) at hraw
  change _ ≤ 2 * (m * r) * (l + 2) at haux
  change _ ≤ m * r * (l + 2) at hweights
  nlinarith only [hraw, haux, hweights, Nat.zero_le (m * r * l), Nat.zero_le (m * r)]

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierLeavesQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords

variable {m g n b : ℕ}

/-- After the raw records are decoded, the circuit tests the leaf predicate on their
actual decoded list. -/
theorem frame_eval_of_readBlock (d : Fin n) (q : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool)
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)}
    (hread : readBlock m g n (List.ofFn bs) = some rs)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true ↔
      Matches d (fun i => (i,q i)) rs := by
  have hc := readBlock_eq_some_iff.mp hread
  have hl : 2*d.val+1 = rs.length := by simpa using congrArg List.length hc
  let a (i : Fin (2*d.val+1)) := rs[i.val]'(hl ▸ i.isLt)
  have ha : List.ofFn a = rs := by
    apply List.ext_getElem
    · simpa using hl
    · intro j hj hk; simp only [List.getElem_ofFn, a]
  rw [← ha, List.map_ofFn] at hc
  have hraw : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := fun i =>
    unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)
  simpa only [ha, Sum.elim_inl] using frame_eval_of_unpacked d (Sum.elim q (fun ij => bs ij.1 ij.2))
    a hraw rfl hm hcap

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierLeavesBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords

variable {m g n r : ℕ}

/-- The one-tree gate bound when the sorting lanes and record words fit the logarithmic
width of the query batch. -/
theorem frame_size_per_query (d : Fin n) (hm : m = d.val + 1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    (frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let rows := 2*d.val+1
  let b := Nat.clog 2 rows
  let L := Nat.clog 2 (2*m*r)
  have hrows : rows ≤ 2*m := by dsimp [rows]; omega
  have hcap : 2^b ≤ 4*m :=
    (TeamSorting.padding_lt_twice (show 0 < rows by dsimp [rows]; omega)).le.trans
      ((Nat.mul_le_mul_left 2 hrows).trans_eq (by ring))
  have hb : b ≤ L := Nat.clog_mono_right 2 (hrows.trans (Nat.le_mul_of_pos_right _ hr))
  have hw : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hwidth
  apply (frame_size m g n rows b).trans
  change 2 * (b^2 * (2^b * (24*(recordWidth m g n + 2)+1))) +
    12*(2^b*(recordWidth m g n + 2))+2 ≤ 600*m*(L+3)^3
  calc
    _ ≤ 2 * (L^2 * (4*m * (24*(L+2)+1))) + 12*(4*m*(L+2))+2 := by gcongr
    _ ≤ 600*m*(L+3)^3 := by ring_nf; omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierTreesAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords
open BorderVNP.ParseBatchLeaves (Inputs)
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n r : ℕ}

/-- A single query and its raw preorder guesses. -/
abbrev TreePins (m g n : ℕ) (d : Fin n) := Inputs m g n (2*d.val+1)

/-- Apply the record-only verifier and the leaf multiset circuit to the same raw
bits, and conjoin their Boolean results. -/
noncomputable def checkTree (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    Frame (TreePins m g n d) Unit :=
  (Crossing.parallelFrame (shape.subst (Frame.initial Sum.inr))
    (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1)))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- A raw assignment is structure-valid when its fields decode to a valid preorder block. -/
def Structure (d : Fin n) (h : Fin g) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Prop := ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs

/-- The entire one-tree test on arbitrary raw guesses. -/
theorem checkTree_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (x : Fin m → Bool) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (checkTree d shape).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs := by
  let z : TreePins m g n d → Bool := Sum.elim x (fun ij => bs ij.1 ij.2)
  have hz : (Frame.initial (Sum.inr : RowPins m g n d → TreePins m g n d)).eval z =
      fun ij => bs ij.1 ij.2 := by funext ij; simp [z]
  change (checkTree d shape).eval z () = true ↔ _
  simp only [checkTree, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, hz, hs]
  constructor
  · rintro ⟨⟨rs, hd, hv⟩, hleaf⟩
    exact ⟨rs, hd, hv, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mp hleaf⟩
  · rintro ⟨rs, hd, hv, hl⟩
    exact ⟨⟨rs, hd, hv⟩, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mpr hl⟩

/-- The shared gates of the structure and leaf circuits are each charged once. -/
theorem checkTree_size (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    (checkTree d shape).size ≤ shape.size +
      (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size + 3 := by
  unfold checkTree
  apply (Frame.step_size_le _ _ 3 (by intro i; exact le_rfl)).trans
  simp

/-- Boolean assignment to all external and private ports. -/
def batchInput (d : Fin n) (x : Fin r → Fin m → Bool) (bs : ParseBatch.Guess m g n r d) :
    BatchPins m g n r d → Bool :=
  Sum.elim (fun ij => x ij.1 ij.2) (fun ij => bs ij.1 ij.2.1 ij.2.2)

def treeWire (d : Fin n) (i : Fin r) : TreePins m g n d → BatchPins m g n r d :=
  Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))

/-- Assemble one copy of the verifier per tree and conjoin all result bits. No new
private guesses are introduced. -/
theorem exists_batch_of_tree (d : Fin n) (h : Fin g)
    (tree : Frame (TreePins m g n d) Unit)
    (he : ∀ x bs, tree.eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 2 + r*(tree.size+2) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let one (i : Fin r) := tree.subst (Frame.initial (treeWire d i))
  obtain ⟨p, hp, hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  let all (_ : Unit) := ParseBatchVerifier.every fun i : Fin r =>
    (.input ⟨i,()⟩ : Expr (Σ _ : Fin r, Unit))
  refine ⟨p.step all, ?_, ?_⟩
  · have ha : ∀ i, (all i).size ≤ 2*r+1 := fun _ =>
      ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl)
    have ht := Frame.step_size_le p all (2*r+1) ha
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    simp only [Fintype.card_unit, one_mul] at ht
    rw [Nat.mul_add, Nat.mul_comm r 2]
    omega
  · intro x bs
    simp only [Frame.step_eval, all, ParseBatchVerifier.every_eval]
    change (∀ i, p.eval (batchInput d x bs) ⟨i,()⟩ = true) ↔ _
    simp_rw [hv]
    have hraw (i : Fin r) : (Frame.initial (treeWire (m := m) (g := g) d i)).eval (batchInput d x bs) =
        Sum.elim (x i) (fun ij => bs i ij.1 ij.2) := by
      funext j; cases j <;> simp [treeWire, batchInput]
    simp only [one, Frame.subst_eval, hraw, he, ParseBatch.Accepted]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierTreesStructure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP BorderVNP.ParseRecords

variable {m g n rows : ℕ}

/-- The typed array produced by successful per-row decoding agrees with the decoded
record list in the same physical order. -/
theorem readBlock_of_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (ha : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) :
    readBlock m g n (List.ofFn bs) = some (List.ofFn a) := by
  rw [readBlock_eq_some_iff, List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i => unpack_bits_iff.mp (ha i)))

/-- Reading the raw bit block gives exactly the decoded typed array and its
per-slot canonical format checks. -/
theorem readBlock_iff_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)) :
    readBlock m g n (List.ofFn bs) = some rs ↔
      ∃ a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n,
        rs = List.ofFn a ∧ ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := by
  constructor
  · intro h
    have hc := readBlock_eq_some_iff.mp h
    have hl : rows = rs.length := by simpa using congrArg List.length hc
    let a (i : Fin rows) := rs[i.val]'(hl ▸ i.isLt)
    have he : rs = List.ofFn a := by
      symm
      apply List.ext_getElem
      · simpa using hl
      · intro j hj hk; simp only [List.getElem_ofFn, a]
    rw [he, List.map_ofFn] at hc
    exact ⟨a, he, fun i => unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)⟩
  · rintro ⟨a, rfl, ha⟩
    exact readBlock_of_rows bs a ha

/-- The same structure predicate using an array of labels and explicit local
decoding instead of the list decoder. -/
theorem structure_iff_rows (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔
      ∃ a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n,
        (∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) ∧ Valid d h (List.ofFn a) := by
  constructor
  · rintro ⟨rs, hd, hv⟩
    obtain ⟨a, rfl, ha⟩ := (readBlock_iff_rows bs rs).mp hd
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨List.ofFn a, readBlock_of_rows bs a ha, hv⟩

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierJoined
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork ParseBatchCounts ParseBatchTrees ParseBatch
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n r : ℕ}

/-- The assembled circuit accepts exactly one histogram transcript for each
valid raw parse tuple. Malformed record tuples are always rejected. -/
theorem joined_eval (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) (raw : Fin r × RowPins m g n d → Bool)
    (aux : ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d) → Bool) :
    let bs : Guess m g n r d := fun i j k => raw (i,j,k)
    (joined d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) () = true ↔
      Accepted d h x bs ∧ aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) := by
  let bs : Guess m g n r d := fun i j k => raw (i,j,k)
  let z : Pins m g n r d → Bool := Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)
  have ht : (Frame.initial (treeInput (m := m) (g := g) (r := r) d)).eval z = batchInput d x bs := by
    funext v
    cases v <;> simp [treeInput, batchInput, z, bs]
  have hh : (Frame.initial (histogramInput (m := m) (g := g) (r := r) d)).eval z =
      Sum.elim (occurrenceBits bs) aux := by
    funext v
    cases v <;> simp [histogramInput, occurrenceBits, z, bs]
  change (joined d trees).eval z () = true ↔ _
  simp only [joined, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, ht, hh, he,
    histogramFrame_eval_iff_eq_canonicalGuess, bs]

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierWeightedSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open MvPolynomial VPVNP VPVNP.ParseGrammar ParseRecords ParseBatch ParseBatchCounts
open scoped Classical

variable {m g n r : ℕ}

/-- Regard a flat raw-bit array as a tuple of query blocks. -/
def decodeRaw (d : Fin n) (raw : RawPin m g r d → Bool) : Guess m g n r d :=
  fun i j s => raw (i, j, s)

def rawEquiv (d : Fin n) : (RawPin m g r d → Bool) ≃ Guess m g n r d where
  toFun := decodeRaw d
  invFun := fun bs ij => bs ij.1 ij.2.1 ij.2.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Unary parameter factors selected by the actual guessed count wires. -/
noncomputable def guessedWeight (d : Fin n) (aux : AuxPin m g r d → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r * (2 * d.val + 1) + 1)),
    if aux (weightPin d t j) then X t ^ (2 ^ j.val) else 1

/-- The unique accepted auxiliary words apply the factors for the actual multiplicities. -/
theorem guessedWeight_canonical (d : Fin n) (bs : Guess m g n r d) :
    guessedWeight d (canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)) = bitWeight d bs := by
  simp only [guessedWeight, bitWeight, canonical_weightPin]

/-- Splitting a physical witness on disjoint pin types into independent Boolean guesses
introduces no change to the sum. -/
theorem sum_split_pins {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq (A ⊕ B)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    ∑ z, f z = ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
  calc
    _ = ∑ p : (A → Bool) × (B → Bool), f (Sum.elim p.1 p.2) :=
      ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The checked Boolean acceptance condition and the prescribed unary factors contract to
the product of the original coefficient queries, with every physical guessed bit summed. -/
theorem weighted_sum_of_accept (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (test : ((Fin r × Fin m) ⊕ (RawPin m g r d ⊕ AuxPin m g r d) → Bool) → Bool)
    (ht : ∀ (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool),
      test (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw))) :
    (∑ z : RawPin m g r d ⊕ AuxPin m g r d → Bool,
      if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0) =
      ∏ i, labelQuery d h (x i) := by
  rw [product_eq_bit_sum]
  refine (sum_split_pins (A := RawPin m g r d) (B := AuxPin m g r d) (fun z =>
    if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0)).trans ?_
  calc
    _ = ∑ raw : RawPin m g r d → Bool,
        if Accepted d h x (decodeRaw d raw) then bitWeight d (decodeRaw d raw) else 0 := by
      apply Finset.sum_congr rfl
      intro raw _
      simp only [ht, Sum.elim_comp_inr]
      by_cases accepted : Accepted d h x (decodeRaw d raw)
      · simp [accepted, guessedWeight_canonical]
      · simp [accepted]
    _ = _ := (rawEquiv d).sum_comp fun bs =>
      if Accepted d h x bs then bitWeight d bs else 0

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatchTrees ParseBatch ParseBatchCounts MvPolynomial

variable {m g n r : ℕ}

/-- Contracting all of the internal wires gives the original product over all `r`
paired-monomial queries as a formal polynomial in the grammar parameters. -/
theorem queryLayout_value (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) :
    let L := queryLayout d trees
    L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i) := by
  apply (BooleanLayout.value_eq (verifier d trees) (weightedPin (d := d)) unaryWeight (fun ij => x ij.1 ij.2)).trans
  have accept (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool) :
      (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw)) := by
    rw [verifier, Frame.circuit_eval]
    exact joined_eval d h trees he x raw aux
  classical
  trans ∑ w : RawPin m g r d ⊕ AuxPin m g r d → Bool,
    if (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) then guessedWeight d (w ∘ Sum.inr) else 0
  · apply Finset.sum_congr (Finset.ext fun w => by simp)
    intro w _
    by_cases hw : (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) = true
    · simp only [hw, ite_true, Fintype.prod_prod_type, WeightSites, guessedWeight, unaryWeight, weightedPin, Function.comp_apply]
      apply Finset.prod_congr (Finset.ext fun t => by simp)
      intro t _
      apply Finset.prod_congr (Finset.ext fun j => by simp)
      intro j _
      rfl
    · simp [hw]
  · exact weighted_sum_of_accept d h x (verifier d trees).eval accept

/-- The budget for the compiled query network includes all gate, histogram, fanout,
input and unary sites. Constants are absolute. -/
theorem queryLayout_volume (d : Fin m) (trees : Frame (BatchPins m g m r d) Unit)
    (hb : HistogramBudget m g r d) (hr : 0 < r)
    (ht : trees.size ≤ 1000607 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) :
    let L := queryLayout d trees
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
      180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3 := by
  let l := Nat.clog 2 (2*m*r)+3
  let T := m*r*l^3
  have hT : 1 ≤ T := Nat.mul_pos (Nat.mul_pos ((Nat.zero_le d.val).trans_lt d.isLt) hr) (Nat.pow_pos (by dsimp [l]; omega : 0 < l))
  have bound := BooleanLayout.volume_bound (verifier d trees) (weightedPin (d := d))
  apply bound.trans
  have hgate : (joined d trees).size ≤ trees.size + (histogramFrame (histogramLayout m g r d)).size + 3 := by
    unfold joined
    apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
    simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_unit, one_mul, le_refl]
  have hh := hb.gates
  have lift : (Nat.clog 2 (2*m*r)+1)^3 ≤ l^3 := Nat.pow_le_pow_left (by dsimp [l]; omega) 3
  have hhist : (histogramFrame (histogramLayout m g r d)).size ≤ 1152000*T := by
    exact hh.trans ((Nat.mul_le_mul_left _ lift).trans_eq (by dsimp [T]; ring))
  have htree : trees.size ≤ 1000607*T := ht.trans_eq (by dsimp [T,l]; ring)
  have hc := Frame.circuitSize_le (joined d trees) ()
  have hw := hb.wires
  have hw' : Fintype.card (Fin r × Fin m) + Fintype.card (RawPin m g r d ⊕ AuxPin m g r d) +
      Fintype.card (WeightSites m g r d) ≤ 20*T := by
    have hl : Nat.clog 2 (2*m*r)+1 ≤ l^3 := (show Nat.clog 2 (2*m*r)+1 ≤ l by dsimp [l]; omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) l)
    calc
      _ = m*r + r*(2*d.val+1)*labelWidth m g m + 2*2^labelWidth m g m*histogramWidth m g r d +
          Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m)*Nat.clog 2 (r*(2*d.val+1)+1)  := by
          simp only [RawPin, AuxPin, ArithmeticPin, WeightSites, Fintype.card_prod, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_bool, labelWidth, ParseRecords.BitSlot]
          ring
      _ ≤ _ := hw.trans ((Nat.mul_le_mul_left _ hl).trans_eq (by dsimp [T]; ring))
  change 20 * (_ + (joined d trees).circuitSize () + 1) ≤ _
  rw [Nat.mul_assoc 180000000 (m*r)]
  change Fintype.card (Fin r × Fin m) + Fintype.card (Fin r × RowPins m g m d ⊕
    ArithmeticPin (2^labelWidth m g m) (histogramWidth m g r d)) + Fintype.card (WeightSites m g r d) ≤ 20*T at hw'
  change _ ≤ 180000000*T
  omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchChildren
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchChildren

open VPVNP VPVNP.VerifierNetwork ParseRecords ParseBatchSort ParseBatchLookup ParseBatchTrees
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n : ℕ}

/-- Physical input and output fields available after running the local row verifier. -/
abbrev Live (m g n : ℕ) (d : Fin n) := RowPins m g n d ⊕ (Fin (2*d.val+1) × BitSlot (workingWidth m g n))

def tabWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j =>
  (rawWord (workingWidth m g n) k j).rename (fun t => .inl (u,t))

def reqWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j => .input (.inr (u,.inr (k,j)))

/-- Each table payload and requested payload consists of a layer word and a state word. -/
def columns (m g : ℕ) (d : Fin n) : TwoReads.Columns (Live m g n d) (2*d.val+1)
    (workingWidth m g n) (workingWidth m g n + workingWidth m g n) where
  table u := prepend (tabWord m g d u 1) (tabWord m g d u 0)
  active u := .input (.inr (u,.inl true))
  address u s := reqWord m g d u (if s then 3 else 0)
  payload u s := prepend (reqWord m g d u (if s then 4 else 1))
    (reqWord m g d u (if s then 5 else 2))

theorem columns_size (m g : ℕ) (d : Fin n) : TwoReads.UnitFields (columns m g d) := by
  have ht (u : Fin (2*d.val+1)) (k : Fin 6) (j) : (tabWord m g d u k j).size ≤ 1 := by
    simp [tabWord, rawWord_size]
  refine ⟨fun u => forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
    (tabWord m g d u 1) (tabWord m g d u 0) (ht u 1) (ht u 0), fun _ => le_rfl,
    fun _ _ _ => le_rfl, ?_⟩
  intro u s
  apply forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl

theorem prepend_eq_iff {w a : ℕ} {u v : Fin a → Bool} {x y : Fin w → Bool} :
    prepend u x = prepend v y ↔ value u = value v ∧ value x = value y := by
  constructor
  · intro h
    have hi := congrArg (· ∘ highPin w) h
    have lo := congrArg (· ∘ lowPin a) h
    rw [high_prepend, high_prepend] at hi
    rw [low_prepend, low_prepend] at lo
    exact ⟨congrArg value hi, congrArg value lo⟩
  · rintro ⟨hi,lo⟩
    rw [value_injective _ hi, value_injective _ lo]

theorem child_checks_iff (d : Fin n) (h : Fin g)
    (z : RowPins m g n d → Bool)
    (rs : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hz : ∀ u, unpack m g n (fieldsOfBits fun j => z (u,j)) = some (rs u)) :
    TwoReads.Checks (columns m g d) ((rowFrame m d h).withInput.eval z) ↔
      ∀ u, ∀ q ∈ childRequests u.val (rs u), ∃ t : Fin (2*d.val+1),
        t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  let E := fun e : Expr (Live m g n d) => e.eval ((rowFrame m d h).withInput.eval z)
  have tab (u : Fin (2*d.val+1)) (k : Fin 6) :
      value (E ∘ tabWord m g d u k) = (pack (rs u)).word k := by
    have he : E ∘ tabWord m g d u k = fun j =>
        (rawWord (workingWidth m g n) k j).eval (fun t => z (u,t)) := by
      funext j
      simp [E, tabWord]
    rw [he, ← unpack_eq_some_iff.mp (hz u)]
    exact rawWord_value (by dsimp [workingWidth]; omega) k (fun t => z (u,t))
  have td (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 1) = depth (rs u) := by
    rw [tab]
    cases rs u <;> rfl
  have ts (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 0) = (state (rs u)).val := by
    rw [tab]
    cases rs u <;> rfl
  have tag (u : Fin (2*d.val+1)) : E ((columns m g d).active u) = (pack (rs u)).binary := by
    change (rowFrame m d h).withInput.eval z (.inr (u,.inl true)) = _
    rw [Frame.withInput_eval_inr, rowFrame_tag, ← unpack_eq_some_iff.mp (hz u)]
    rfl
  unfold TwoReads.Checks
  apply forall_congr'
  intro u
  rcases hr : rs u with t | ⟨a,v,b,i,j⟩
  · have ha := tag u
    rw [hr] at ha
    change (∀ s, E ((columns m g d).active u) = true → _) ↔ _
    simp [ha, pack, childRequests]
  · have hp := hz u
    rw [hr] at hp
    have ha := tag u
    rw [hr] at ha
    have hc (k : Fin 6) :
        value (E ∘ reqWord m g d u k) = requestValues u.val a b i j k := by
      have he : E ∘ reqWord m g d u k = fun t => (rowFrame m d h).eval z (u,.inr (k,t)) := by
        funext t
        exact Frame.withInput_eval_inr ..
      rw [he]
      exact rowFrame_requestWords m d h u z a v i j b hp k
    change (∀ s, E ((columns m g d).active u) = true → ∃ t : Fin (2*d.val+1),
      t.val = value (E ∘ (columns m g d).address u s) ∧
      E ∘ (columns m g d).table t = E ∘ (columns m g d).payload u s) ↔ _
    change E ((columns m g d).active u) = true at ha
    rw [ha]
    simp only [true_implies, Bool.forall_bool, columns, Bool.false_eq_true, ite_false, ite_true,
      map_prepend, prepend_eq_iff, td, ts, hc, childRequests, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    change ((∃ t : Fin (2*d.val+1), t.val = u.val+1 ∧ depth (rs t) = b.val ∧ (state (rs t)).val = i.val) ∧
      ∃ t : Fin (2*d.val+1), t.val = u.val+2*(b.val+1) ∧ depth (rs t) = a.val-1-b.val ∧
        (state (rs t)).val = j.val) ↔ _
    simp only [Fin.val_eq_val]

noncomputable def localChecks (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (RowPins m g n d) Unit :=
  (rowFrame m d h).step fun _ => ParseBatchVerifier.every
    (fun u : Fin (2*d.val+1) => .input (u,.inl false))

noncomputable def reads (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  TwoReads.frame (rowFrame m d h).withInput (by omega) (columns m g d)

/-- The one-tree shared-gate child verifier. Its inputs are precisely the physical
raw rows, with no additional guessed answers. -/
noncomputable def childFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  (Crossing.parallelFrame (localChecks m d h) (reads m d h)).step fun _ =>
    .and (.input (.inl ())) (.input (.inr ()))

/-- Acceptance on arbitrary raw bits is equivalent to canonical decoding and all
typed preorder structure tests. -/
theorem childFrame_eval (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (childFrame m d h).eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs := by
  let z : RowPins m g n d → Bool := fun ij => bs ij.1 ij.2
  have hwidth : 2*d.val+1 ≤ 2^workingWidth m g n := by
    have hw := workingWidth_bound m g n
    have hn : n ≤ max m (max g n) := (le_max_right g n).trans (le_max_right m _)
    have hd := d.isLt
    omega
  change (childFrame m d h).eval z () = true ↔ _
  rw [structure_iff_rows]
  simp only [childFrame, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, localChecks,
    ParseBatchVerifier.every_eval, reads, TwoReads.frame_eval _ _ hwidth, rowFrame_valid]
  constructor
  · rintro ⟨hl,hc⟩
    choose rs hu hk hr using hl
    refine ⟨rs, hu, (valid_ofFn_iff d h rs).mpr ⟨fun u => ⟨hk u, hr u⟩, ?_⟩⟩
    exact (child_checks_iff d h z rs hu).mp hc
  · rintro ⟨rs, hu, hv⟩
    obtain ⟨hrow, hc⟩ := (valid_ofFn_iff d h rs).mp hv
    exact ⟨fun u => ⟨rs u, hu u, hrow u⟩, (child_checks_iff d h z rs hu).mpr hc⟩

/-- Explicit one-tree gate bound before replacing all widths by a common logarithm. -/
theorem childFrame_size (m : ℕ) (d : Fin n) (h : Fin g) :
    let J := 2*d.val+1
    let a := workingWidth m g n
    let b := TwoReads.sortBits J
    let p := a+a
    (childFrame m d h).size ≤
      2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
        b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  have hrow := rowFrame_size m d h
  have hl : (localChecks m d h).size ≤ (rowFrame m d h).size + (2*J+1) := by
    apply (Frame.step_size_le _ _ _ (fun _ => ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl))).trans
    simp [J]
  have hr := TwoReads.frame_size (rowFrame m d h).withInput (by omega) (columns m g d) (columns_size m g d)
  change (reads m d h).size ≤ _ at hr
  have hall : (childFrame m d h).size ≤ (localChecks m d h).size + (reads m d h).size + 3 := by
    apply (Frame.step_size_le _ _ 3 (by intro _; exact le_rfl)).trans
    simp
  simp only [Frame.withInput_size] at hr
  dsimp only [J,a] at *
  omega

end ParseBatchChildren

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierTreesCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork

variable {m g n r : ℕ}

/-- A structure test of cost A m L^E, where L is the batch word width,
gives a complete circuit of cost (A+607) m r L^max(E,3).
The constant covers the two leaf sorts and the final conjunction. -/
theorem exists_acceptFrame_of_shape (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n) + 1 ≤ 2*m*r)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (A E : ℕ) (hc : shape.size ≤ A*m*(Nat.clog 2 (2*m*r)+3)^E) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ (A+607)*(m*r)*(Nat.clog 2 (2*m*r)+3)^(max E 3) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let L := Nat.clog 2 (2*m*r)+3
  let M := max E 3
  let P := m * L^M
  have hp : 1 ≤ P := Nat.mul_pos (by omega : 0 < m) (Nat.pow_pos (by dsimp [L]; omega : 0 < L))
  have hl : 0 < L := by dsimp [L]; omega
  have hshape : shape.size ≤ A*P := hc.trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_left ..))
  have hleaf : (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*P := (ParseBatchLeaves.frame_size_per_query d hm hr hw).trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..))
  have ht : (checkTree d shape).size+2 ≤ (A+605)*P := by
    have h₁ := checkTree_size d shape
    rw [Nat.add_mul]
    omega
  obtain ⟨f, hf, he⟩ := exists_batch_of_tree (r := r) d h (checkTree d shape) (checkTree_eval d h hm shape hs)
  refine ⟨f, hf.trans ?_, he⟩
  calc
    2 + r*((checkTree d shape).size+2) ≤ 2 + r*((A+605)*P) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left r ht) 2
    _ ≤ (A+607)*(r*P) := by
      have hpos : 1 ≤ r*P := Nat.mul_pos hr hp
      calc
        _ ≤ 2*(r*P) + (A+605)*(r*P) :=
          Nat.add_le_add (by omega) (le_of_eq (by ring))
        _ = _ := by ring
    _ = _ := by dsimp [P,M,L]; ring

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierTrees
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchChildren

variable {m g n r : ℕ}

/-- The complete, unconditional batched tree-verification circuit. The external query
ports and raw record guesses are its only inputs. The gate bound is linear in the
number of query bits times a cubic logarithm. -/
theorem exists_acceptFrame (d : Fin n) (h : Fin g) (hm : m = d.val+1) (hr : 0 < r)
    (hw : max m (max g n)+1 ≤ 2*m*r) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 1000607*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  let b := TwoReads.sortBits J
  have hc : (childFrame m d h).size ≤ 10000 * childWork J a b :=
    (childFrame_size m d h).trans (child_layout_le J a b)
  have hcap : (childFrame m d h).size ≤ 1000000*m*(Nat.clog 2 (2*m*r)+3)^3 :=
    hc.trans ((Nat.mul_le_mul_left 10000 (childWork_le d hm hr hw)).trans_eq (by ring))
  exact exists_acceptFrame_of_shape d h hm hr hw _ (childFrame_eval d h) 1000000 3 hcap

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatch ParseBatchTrees
open scoped Classical

/-- Lemma 2.3. One shared degree-three bit network over the integer parameter
polynomial ring computes a batch of coefficient queries. Its only weighted
sites are the fixed `WeightSites`, one per grammar parameter and count bit.
The bound counts vertices, edges, and even the external ports. -/
theorem batched_queries {m g s r : ℕ} (d : Fin m) (h : Fin g) (hm : m = d.val+1)
    (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r) :
    ∃ trees : Frame (BatchPins m g m r d) Unit,
      (∀ x : Fin r → Fin m → Bool, let L := queryLayout d trees
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i)) ∧
      (let L := queryLayout d trees
       Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
         180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ∧
      (∀ v : (queryLayout d trees).Site,
        (Finset.univ.filter (fun e : (queryLayout d trees).Endpoint =>
          (queryLayout d trees).incident e = v)).card ≤ 3) := by
  have hb := histogramBudget_of_replication d hg hr
  have hpos : 0 < r := (Nat.pow_pos (by omega : 0 < m+s+2)).trans_le hr
  obtain ⟨trees, ht, he⟩ := exists_acceptFrame d h hm hpos hb.fieldRange
  refine ⟨trees, queryLayout_value d h trees he, queryLayout_volume d trees hb hpos ht, ?_⟩
  exact BooleanLayout.degree_bound (verifier d trees) (weightedPin (d := d))

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAEvalCoreTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Finset Filter
open TeamContraction.ProcessorSlots

/-- The concrete clock allowances of the linked startup, branch, pin and
transmission instructions on one evaluating team. -/
def coreTicks {w : ℕ} (count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Transmission.Range w) (self : Word w) : ℕ :=
  jointBudget count w + 2 + (pinSetup.slots+17*(f.processors*f.literal)+1) +
  routingCheckTicks f l row +
  (Transmission.setup.slots + (20+Transmission.decision.depth)*l.count +
    (∑ i ∈ range l.count, (actual i).teamCost self) + 1)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryIncoming
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Crossing Shortening Finset
open scoped Classical

theorem sum_lanes {I : Type*} [Fintype I] (width : I → ℕ) (test : I → Prop) [DecidablePred test] :
    (∑ b : (i : I) × Fin (width i), if test b.1 then 1 else 0) = testedWidth width test := by
  rw [Fintype.sum_sigma, testedWidth]
  apply sum_congr rfl
  intro i _
  by_cases hi : test i <;> simp [hi]

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalAssignments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial BorderVNP.Cube BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 900

variable {D n d b h K s exp : ℕ} {Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
    {P : Type} {bits : P → ℕ}

/-- Public layout for the cube packets of one attained history. -/
structure PacketPlacement (Team : Type) (n d b h K : ℕ) (N : Network D P bits) where
  /-- Cell names on the final site cover. -/
  Cell : Type
  [finiteCell : Fintype Cell]
  [decCell : DecidableEq Cell]
  /-- Assignment of every true host vertex to its cell. -/
  cell : N.Site → Cell
  /-- Number of padded cube blocks per label pair. -/
  blocks : ℕ
  /-- The occupied crossing-bit positions. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)
  /-- Actual cell labels from the chosen public scan. -/
  label : Cell → Label (n+1) d
  /-- Team assigned to each symbol after the declared selector and crossing
  lengths fix the group weights. -/
  team : (Packet n d blocks → Selector n K h) → Fin d → Team

attribute [instance] PacketPlacement.finiteCell PacketPlacement.decCell

namespace PacketPlacement

/-- Select the true packed intervals using the deterministic conditional
mean label algorithm executed by the native public scan. -/
noncomputable def ofMean {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (dataWidth : A → ℕ) {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hn : cs.Nodup) (hc : cs.toFinset = Finset.univ)
    (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (team : (Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h) → Fin d → Team) :
    PacketPlacement Team n d b h K N :=
  ⟨Cell,cell,blocksFor W (h*b) (d^(n+1)),
    meanPackedEmbedding N cell recv dataWidth ord cs hn hc n d hd hb budget,
    meanPackedLabel N cell recv dataWidth cs n d hd,team⟩

variable {N : Network D P bits} (packet : PacketPlacement Team n d b h K N)
    (t : Tracked Team Param Gadget exp N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget)

/-- A complete assignment with its actual zero-one and padding checks. -/
abbrev Passing := {a : Physical.Path N packet.cell n d packet.blocks b h K s //
  pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a ≠ 0}

/-- Enumerate the exact subset of assigned bits that pass the local tests. -/
@[instance_reducible] noncomputable def passingFintype : Fintype (packet.Passing t x pos) := by
  unfold Passing
  infer_instance

end PacketPlacement

namespace Assigned

variable {History Hidden Pin : Type} [Fintype History] [Fintype Hidden]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team Param Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)

/-- The index of one monomial occurrence in a complete substituted row.
Distinct paths remain distinct even when their gadget values coincide. -/
abbrev Path (i : Pin) := Σ q : History, Σ z : Hidden, (packet q).Passing (tags q z) (pin i q) pos

noncomputable instance pathFintype (i : Pin) : Fintype (Path N packet tags pin pos i) := by
  letI (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  unfold Path
  infer_instance

end Assigned
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- The private descriptor prefix follows genuine supplied slots and the report gap.
Live destinations use the original supplied-port row ordinal. -/
noncomputable def destination (k : dir.DestinationKey) : Fin C × ℕ :=
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let si := PrivateBank.reserveID (C:=C) (suppliedID N cell edgeID portID)
  let owner := Sum.elim sc (cell ∘ old)
  let widths := Sum.elim sw (fun _ : Fin dir.entries => dir.description)
  let key := Sum.elim Sum.inr (fun u => Sum.inl (Sum.inl (suppliedPort N cell (live u)))) k
  (owner key,DataSlabs.base owner (PrivateBank.numbered si) widths key)

def pair {I : Type} (f : I → Fin C × ℕ) (i : I) := ((f i).1.val,(f i).2)

local notation "coords" => destination N cell edgeID portID dir old live gap
/-- Fully defined address table, with zero in inaccessible private slots. -/
noncomputable def privatePair (j : ℕ) : ℕ × ℕ := if h : j < dir.entries then pair coords (.inl ⟨j,h⟩) else (0,0)
/-- Fully defined team-major address table for live grouped words. -/
noncomputable def livePair (j : ℕ) : ℕ × ℕ :=
  if h : j < dir.teams*dir.sites then pair coords (.inr (finProdFinEquiv.symm ⟨j,h⟩)) else (0,0)

local notation "pp" => privatePair N cell edgeID portID dir old live gap
local notation "lp" => livePair N cell edgeID portID dir old live gap

/-- The complete positive-length seven-word directory determined by the sewn network. -/
noncomputable def rows := dir.directory pp lp

local notation "rows₀" => rows N cell edgeID portID dir old live gap

theorem positive_width (i : Fin (rows₀).length) : 0 < rows₀[i.val].width := by
  have h : rows₀[i.val] ∈ rows₀ := List.getElem_mem i.isLt
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- The native cell ordinal for each occupied delivery. -/
noncomputable def receiver (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) : Fin C :=
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  (coords (dir.destinationKey pp lp bounds (dir.rawBit pp lp lane)).1).1

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K : ℕ} {Team C A P : Type} {bits : P → ℕ}
variable [Fintype C] [DecidableEq C] [Fintype A]

/-- The public placement selects its actual padded wire slots and its first-minimum
team for every possible selector tuple. The equivalence numbers physical teams
in exactly the order in which the native assignment scans them. -/
noncomputable def ofNativeMean {r : ℕ} (number : Fin (r+1) ≃ Team) (s : ℕ)
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (w : A → ℕ)
    {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1))) : PacketPlacement Team n d b h K N :=
  ofMean N cell recv w ord cs hn cover hd hb budget
    (fun u g => number (greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w u g))

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical

/-- Order occupied directed edges by the actual sparse physical RAM slot. -/
noncomputable def cableOrder {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)) :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalInitialGridRouted
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)

/-- A fine hidden assignment in each *actual routed* private box. -/
abbrev PrivateAssignments :=
  ∀ i, (N.subdivide (wireRoutes position r)).InsideAssignment (cell position r) i

variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)

/-- Each fixed private assignment gives one tagged grid table. -/
noncomputable def privateGridTags (tags : N.Tables (Entry Param Gadget)) (z : PrivateAssignments position r) :
    (N.cayleyGrid place position step (cableWidth G k h)).Tables (Entry Param Gadget) :=
  conditionedGridTags (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) z

/-- The placement supplies the true coarse owners and fine selected bits. -/
noncomputable def privateGridWords (z : PrivateAssignments position r) :
    PowerWords Team Param Gadget b (N.cayleyGrid place position step (cableWidth G k h))
      (privateGridTags position r unit tags z) :=
  ((sites.subdivision (wireRoutes position r)).toWords).gridWords (cell position r) position z
    (routedPacking position r unit)

variable [CommSemiring E] (values : Gadget → E)

omit [Fintype Param] in
theorem interpret_subdivide (routes : N.WireRoutes) (v : (N.subdivide routes).Site) (a x) :
    interpret values (N.subdivideTables routes tags v a x) =
      N.subdivideTables routes (fun i z y => interpret values (tags i z y)) v a x := by
  rcases v with old | new
  · rfl
  · simp only [Network.subdivideTables]
    split <;> simp

omit [Fintype Param] in
/-- Summing the conditioned private tables on the real public grid recovers
the fine contraction, including every equality introduced along the private routes. -/
theorem sum_privateGrid_value (x : Ports bits) :
    (∑ z : PrivateAssignments position r, (N.cayleyGrid place position step (cableWidth G k h)).value
      (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) x) =
      N.value (fun v a y => interpret values (tags v a y)) x := by
  have hs := sum_conditioned_grid_value (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) values x
  simp_rw [interpret_subdivide] at hs
  exact hs.trans (N.value_subdivide (wireRoutes position r) _ x)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge)

/-- On the actual physical field values the rewired batch factor is the
substituted query product with each interior edge summed exactly once. -/
theorem wired_queries_actual {g : ℕ} (d : Fin n) (state : Fin g)
    (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ int : Edge → Bool, ∏ j, labelQuery d state (fun l =>
      readInput (Function.uncurry (source G)) (publicBits G team pin ext) int (j,l))) =
      ∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j) := by
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (labelQuery d state) (funext (source_read G team pin ext z j))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D C ne np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The selected packet uses physical sparse-cable order and the native ascending
cell scan. Its greedy scheduling sees exactly the certified delivery list. -/
noncomputable def packet
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    PacketPlacement Team cube.pred d cube.b cube.h cube.copies N :=
  PacketPlacement.ofNativeMean teams cube.width N cell recv cost (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) hd cube.block_pos budget

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFourSlot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open scoped Classical

variable {R r literal stride link g : ℕ}
abbrev C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link

/-- The first probe owns a repeated local field. -/
def rightProbe (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  let A := fieldStart literal stride link c.1 false
  decide (¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link))

/-- The first block at the partner is measured from the local clipped field start. -/
def remoteBase (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : ℕ :=
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  (B+(c.2.val.1*g-A))/g

/-- The other selector distinguishes the two possible blocks at the partner. -/
def nextBlock (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  decide (c.2.val.2 ≠ remoteBase c)

/-- Addresses are allocated at the low team and at the initial block of that end. -/
def index (V : ℕ) (hg : 0 < g) (fit : literal+R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) :
    Fin (R+1) × Fin V × (Bool × Bool) :=
  (c.1.1.val.1,⟨c.2.val.1,fieldBlock_lt _ _ _ _ V hg fit room c false⟩,rightProbe c,nextBlock c)

theorem lowRanks (b : Routing.Block (R+1)) :
    b.val.1.val ≤ (fieldRank b false).val ∧
      (fieldRank b false).val+1 = b.val.2.val ∧ (fieldRank b true).val = b.val.1.val := by
  have h : b.val.1.val < b.val.2.val := b.property
  change b.val.1.val ≤ (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1) ∧
    (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1)+1 = b.val.2.val ∧
    (if b.val.1.val < b.val.2.val then b.val.1.val else b.val.1.val-1) = b.val.1.val
  rw [ite_eq_right (not_lt_of_gt h),ite_eq_left h]
  omega

variable (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g))

/-- Reading the inverse address gives exactly the nonempty, ordered physical
cable interval, including its two actual endpoint names. -/
theorem row_index (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride) :
    row R r literal stride link g c.1.1.val.1.val c.2.val.1 (rightProbe c) (nextBlock c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,pieceWidth _ _ c⟩ := by
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  let i := pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change (A+i.val)/g = c.2.val.1 at hl
  change (B+i.val)/g = c.2.val.2 at hr
  let x := c.2.val.1*g + if rightProbe c then g-1 else 0
  have hm : A ≤ x ∧ x < A+link := probe_mem hg small i.isLt hl
  have hd := decode_probe c.1.2 (fieldRank c.1.1 false) x (hg.trans_le small) fit hm
  have ho := remote_eq (B := B) hg hl
  rw [hr] at ho
  change c.2.val.2 = remoteBase c ∨ c.2.val.2 = remoteBase c+1 at ho
  have hnext : remoteBase c+(nextBlock c).toNat = c.2.val.2 := by
    rcases ho with h | h
    · simp [nextBlock,h]
    · simp [nextBlock,h]
  obtain ⟨hu,hpartner,hother⟩ := lowRanks c.1.1
  have hA : c.1.2.val*stride+literal+(fieldRank c.1.1 false).val*link = A := rfl
  have hB : c.1.2.val*stride+literal+c.1.1.val.1.val*link = B := by
    change _ = c.1.2.val*stride+literal+(fieldRank c.1.1 true).val*link
    rw [hother]
  have dup : rightProbe c = false ∨ ¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link) := by
    by_cases hit : A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link
    · exact Or.inl (decide_eq_false (not_not_intro hit))
    · exact Or.inr hit
  have hremote : (B+(c.2.val.1*g-A))/g + (nextBlock c).toNat = c.2.val.2 := hnext
  have hcut := bounds_piece c
  change bounds A B g link c.2.val.1 c.2.val.2 = pieceBounds _ _ c at hcut
  have hwidth := pieceWidth_eq_bounds _ _ hg c
  have hpos := pieceWidth_pos _ _ c
  have hlt : (pieceBounds _ _ c).1 < (pieceBounds _ _ c).2 := by omega
  dsimp only [x] at hd
  dsimp only [row]
  simp only [hd.1,hd.2.2,hA,hB,hremote,hcut,hd.2.1,hu,dup,hlt,c.1.2.isLt,(fieldRank c.1.1 false).isLt,
    hpartner,← hwidth,true_and,decide_true]

/-- Two live intervals cannot occupy the same address, even when some of the
four padded candidates are empty. -/
theorem index_injective (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Function.Injective (index (R := R) (r := r) V hg fit room) := by
  intro a b h
  have ht := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.1) h
  have hs := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.2.1.val) h
  have he := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) =>
    row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2) h
  change row _ _ _ _ _ _ a.1.1.val.1.val a.2.val.1 (rightProbe a) (nextBlock a) =
    row _ _ _ _ _ _ b.1.1.val.1.val b.2.val.1 (rightProbe b) (nextBlock b) at he
  rw [row_index a hg small fit,row_index b hg small fit] at he
  have hproc := congrArg Row.proc he
  have hpartner := congrArg Row.partner he
  have hremote := congrArg Row.remote he
  rcases a with ⟨⟨⟨⟨u,v⟩,hu⟩,i⟩,⟨⟨s,t⟩,h₁⟩⟩
  rcases b with ⟨⟨⟨⟨u',v'⟩,hv⟩,j⟩,⟨⟨s',t'⟩,h₂⟩⟩
  change u = u' at ht
  change s = s' at hs
  change t = t' at hremote
  change v.val = v'.val at hpartner
  change i.val = j.val at hproc
  obtain rfl := Fin.ext hpartner
  obtain rfl := Fin.ext hproc
  subst u'; subst s'; subst t'
  rfl

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier ParseBatchTrees Prewire VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge) (d : Fin n)

variable (D q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)

/-- Its raw integral table identity on every input. -/
theorem computes : RawQueries d state W.trees := W.property.1

/-- The volume of its actual internally wired graph. -/
theorem volume : (wiredFine G d D W.trees).bitVolume ≤ batchVolume n r := W.property.2

end WiredWitness

open Crossing.Network (degree_eq)

theorem trivalent_degree {P : Type} [Fintype P] {D : ℕ} (N : Network D P (fun _ => 1)) (tri : N.Trivalent)
    (v : N.Site) : (Finset.univ.filter fun e => N.src e = v).card + (Finset.univ.filter fun e => N.dst e = v).card ≤ 3 := by
  apply le_trans _ (tri.2 v)
  rw [degree_eq N v]
  exact Nat.le_add_right _ _

/-- The prewired mathematical template admits the concrete fine checker and
ordered routes with the full literal slot capacity and the certified volume. -/
theorem exists_wiredWitness (state : Fin g) (s : ℕ) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1)
    (hr : (n+s+2)^24 ≤ r) (hedge : Fintype.card Edge ≤ r*inner) :
    Nonempty (WiredWitness G d D q depth order state) := by
  obtain ⟨trees,compute,size,_⟩ := batched_queries d state hn hg hr
  let M := wiredFine G d D trees
  have hvol : M.bitVolume ≤ batchVolume n r :=
    (rewire_volume (Function.uncurry (source G)) (verifier d trees) (weightedPin (d := d))
      (card_public_private_le G hedge)).trans size
  have hs : Fintype.card M.Site ≤ batchVolume n r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol)
  have ht : M.Trivalent := BooleanLayout.trivalent (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)
  obtain ⟨rt⟩ := routed_public_slots (step q (depth+2)) finProdFinEquiv order M
    (wiredLayout G d trees).distinct_input_leaves (r*n) (slotFit G) (inverse_letter q (depth+2))
    hs (trivalent_degree M ht) (short_words q depth)
  exact ⟨⟨⟨trees,rt⟩,compute,hvol⟩⟩

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- The hidden fine bits of this witness, one bundle of private routed wires per cell. -/
abbrev Hidden := PrivateAssignments position W.route

/-- The canonical private unary entries of the named fine verifier. -/
noncomputable abbrev fineTags :
    (wiredFine G d D W.trees).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  BooleanLayout.powerTags (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)

/-- The distinct fine weight vertices, with their true incoming occurrence wire. -/
noncomputable def finePowerSites : PowerSites Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredFine G d D W.trees) W.fineTags :=
  let p := BooleanLayout.powerSites (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  ⟨p.site,p.named,p.other⟩

/-- The actual public grid of the fixed private route. -/
noncomputable abbrev seedGrid :=
  (wiredFine G d D W.trees).cayleyGrid (finePlace G d D q depth order W.trees) position (step q (depth+2))
    (cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2))))
      (q*(1+3*depth^3)))

/-- Its layout equals the public field and cable directory on the fixed full slot stride. -/
theorem seedGrid_eq : W.seedGrid position = wiredGrid G q depth order position :=
  grid_eq_public_slots position (step q (depth+2)) finProdFinEquiv order (wiredFine G d D W.trees)
    (wiredLayout G d W.trees).distinct_input_leaves (r*n) (slotFit G) _ _

/-- At fixed hidden bits, the cell reads precisely the subdivided, conditioned
fine tags on its actual padded crossing channels. -/
noncomputable abbrev seedTags (z : W.Hidden position) :
    (W.seedGrid position).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  privateGridTags position W.route (fun _ => le_rfl) W.fineTags z

/-- One named exponent occurrence at its actual host cell, read from that cell's
private wires or crossing slices as prescribed by the specific route. -/
noncomputable abbrev seedWords (z : W.Hidden position) :
    PowerWords Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1)) (W.seedGrid position) (W.seedTags position z) :=
  privateGridWords position W.route (fun _ => le_rfl) W.finePowerSites z

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalGridHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

/-- Total lookup of an ordinal in the actual tile order. Out-of-range addresses
select the first tile, including for a block with no occupied input slots. -/
def baseHost {S : Type} [Fintype S] [Nonempty S] (order : Fin (Fintype.card S) ≃ S)
    (i : ℕ) : S :=
  if h : i < Fintype.card S then order ⟨i,h⟩ else order ⟨0,Fintype.card_pos⟩

/-- An actual tile number is read directly from the given physical ordering. -/
theorem baseHost_val {S : Type} [Fintype S] [Nonempty S]
    (order : Fin (Fintype.card S) ≃ S) (i : Fin (Fintype.card S)) :
    baseHost order i.val = order i := by simp [baseHost]

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The installed input port of the actual wired deck grid is at the tile
containing its live ordinal. -/
theorem wired_attach (p : Fin r × Fin (publicWidth G)) :
    (wiredGrid G q depth order position).attach p =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  (baseHost_val order (wiredLane G _ Fintype.card_pos p).1).symm

/-- The actual owner used when packing the input into one word per deck tile. -/
theorem wired_aligned (p : Fin r × Fin (publicWidth G)) :
    order (wiredLane G _ Fintype.card_pos p).1 = (wiredGrid G q depth order position).attach p := rfl

/-- Every bottom copy uses the same original tile for a processor ordinal. -/
theorem repeat_attach (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  wired_attach G q depth order position p

/-- Split a team into its outer pack and bottom copy in physical row-major order. -/
def teamBlocks (groups copies : ℕ) (h : groups*copies = R+1) :
    Fin (R+1) ≃ Fin groups × Fin copies :=
  (finCongr h.symm).trans finProdFinEquiv.symm

/-- In the initial parallel array the team-major index selects one outer grid.
Within that grid the bottom copy has the processor's physical block host. -/
theorem parallel_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (u : Fin (R+1)) (p : Fin r × Fin (publicWidth G)) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let z := teamBlocks groups copies h u
    (Network.parallel (fun _ : Fin groups => M)).attach (z.1,(z.2,p)) =
      ⟨z.1,baseHost (S := Fin q → Deck (depth+2)) order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))⟩ :=
  congrArg (Sigma.mk (teamBlocks groups copies h u).1) (repeat_attach G q depth order position copies _ p)

def groupAddress (groups V W : ℕ) :
    Fin groups × (Σ _ : Fin V, Fin W) ≃ (Σ _ : Fin groups × Fin V, Fin W) where
  toFun a := ⟨(a.1,a.2.1),a.2.2⟩
  invFun a := (a.1.1,⟨a.1.2,a.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real team, processor and bit input embedded in the public words of
the entire flat array of grouped bottom packs. -/
def groupedLane (V : ℕ) (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1) :
    PublicPort R r (G.program.length+t) link ↪
      (Σ _ : Fin groups × Fin V, Fin (copies * blockWidth (r*n) V)) :=
  let row := Fin r × Fin (publicWidth G)
  let lanes := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies
  ((((teamBlocks groups copies h).prodCongr (Equiv.refl row)).trans
    (Equiv.prodAssoc (Fin groups) (Fin copies) row)).toEmbedding.trans
    ((Function.Embedding.refl _).prodMap lanes)).trans (groupAddress groups V _).toEmbedding

/-- The actual parallel grouped networks attach the address of each real
public lane to its outer pack and its original deck tile. -/
theorem grouped_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (p : PublicPort R r (G.program.length+t) link) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let N := (wiredGrid G q depth order position).groupedRepeat (fun _ : Fin V => blockWidth (r*n) V) order copies
    let a := groupedLane G V Fintype.card_pos groups copies h p
    (Network.parallel (fun _ : Fin groups => N)).attach a.1 =
      ⟨(teamBlocks groups copies h p.1).1,baseHost (S := Fin q → Deck (depth+2)) order
        ((teamOrdinal p).val / blockWidth (r*n) V)⟩ :=
  parallel_attach G q depth order position groups copies h p.1 p.2

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalGridBlockHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch CellEntries
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (h : groups*copies = R+1)

variable (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies * inputBlockWidth r n q depth))
    (retain : Retains (groupedBottom G q depth order position groups copies) L)

/-- The exterior blocks of a compressed grouped pack are hosted at the images
of their actual bottom grid tiles under the history's retained-site map. -/
noncomputable def blockHosts
    (retain : Retains (groupedBottom G q depth order position groups copies) L) :
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth) := by
  refine ⟨fun z => retain.site ⟨(teamBlocks groups copies h z.1).1,
    baseHost (S := Fin q → Deck (depth+2)) order z.2⟩,?_⟩
  intro p
  change L.attach (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h p).1 = _
  rw [retain.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) (inputBlockWidth r n q depth) p =
      (p.1,(teamOrdinal p).val / inputBlockWidth r n q depth) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg retain.site (grouped_attach G q depth order position groups copies h p)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreeNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries
open scoped Classical BigOperators

variable {D R r w link V g : ℕ} {P Cable : Type} [Fintype Cable] {width : Cable → ℕ}
    {N : Network D P (fun _ => 1)} (B : Bundle N (FreePort R r w) Cable width)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Terminal grouped network in the physical team-major grid-site order. -/
abbrev Bundle.freeGroups (hosts : FreeBlock R V → N.Site) :=
  B.layout.packExternal (fun _ : FreeBlock R V => g) hosts

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Select the actual stored host of a named original grid block. -/
def BlockHosts.groupOwner (a : FreeBlock R V) : N.Site := h.host (a.1,a.2.val)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewCellBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

def originKey (c : Bool × Cables R r w link g) : FreeBlock R V :=
  let a := fieldBlock w (2*w+R*link) link g c.2 c.1
  (a.1,⟨a.2,fieldBlock_lt _ _ _ _ V hg (by omega) room c.2 c.1⟩)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWitnessBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

namespace WiredWitness

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] witnessBudgetDeckEq

/-- All old verifier vertices and all equality hops stored in the named cell fit
in the published one-copy factor capacity. -/
theorem seed_sites_le (c : Fin q → Deck (depth+2)) :
    Fintype.card {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site //
      cell position W.route v = c} ≤ seedSiteCapacity n r q depth :=
  routed_capacity (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

/-- The actual guessed and supplied per-copy bit lanes of the sparse box fit in
three times the same public capacity, independent of private route choices. -/
theorem seed_stride_le (c : Fin q → Deck (depth+2)) :
    GridBoxes.stride ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)) (cell position W.route) c ≤
      3*seedSiteCapacity n r q depth :=
  routed_stride (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Reindexing the input level and the underlying pack transports a site-cap hypothesis
through the exact heterogeneous equality of the original integral route records. -/
theorem RecordData.transfer_site_cap {D d₁ d₂ : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {K : Type*} {bits : P → ℕ} {L : ℝ} {p y : Pack D P bits K} {r₁ : SiteRoutes p I d₁ L}
    {r₂ : SiteRoutes y I d₂ L} (hd : d₁ = d₂) (hp : p = y) (hr : HEq r₁ r₂)
    (data : RecordData y.layout) (ex : Bool) (M : ℕ)
    (hm : ∀ t, localRecords y.layout ex data.prior data.payload (fun v => reduceMove d₂ (r₂.origin v) = t) ≤ M) :
    let stored := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) hp.symm) data
    ∀ t, localRecords p.layout ex stored.prior stored.payload (fun v => reduceMove d₁ (r₁.origin v) = t) ≤ M := by
  subst d₂; subst y
  obtain rfl := eq_of_heq hr
  exact hm

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Every retained input record remains controlled after the actual site subdivision. -/
theorem installedData_within [Fintype P] (s : InitialSites p L hδ) (data : RecordData s.pack.layout) (ex : Bool)
    (M : ℕ) (hM : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (s.installedData data) ex
      ((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)) := by
  rcases s with ⟨input,r,rfl⟩
  exact (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hM

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

omit [NeZero D] [Field K] in
/-- The same physical output, flattened to ordinary row-major free ports, satisfies the
per-tile bound after the final motion. This estimate works for every public or expanded
record field carried by the terminal tree. -/
theorem flat_output_record_bound {l d : ℕ} {L A Cout : ℝ} {H T : ℕ}
    (p : PlacedPack D (Port k P b) (width bits k b) K I l)
    (out : SiteOutput p d L A Cout H) (data : RecordData p.pack.layout) (ex : Bool)
    (hT : 0 < T) (cap : RecordsWithin p data ex T) :
    ∀ t, 1+localRecords (flattenPack b p.pack).layout ex data.prior data.payload
      (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ (1+H)*T := by
  intro t
  have hflat := SiteRoutes.flatten_records p.pack ex data.prior data.payload
    (fun v => reduceMove d (out.routes.origin v) = t)
  have hb := out.records_le ex data.prior data.payload T (fun u => (Nat.le_add_left _ _).trans (cap u)) t
  calc
    _ = 1+localRecords p.pack.layout ex data.prior data.payload
        (fun v => reduceMove d (out.routes.origin v) = t) := by
      convert! congrArg (1+·) hflat using 1
    _ ≤ (1+H)*T := (Nat.add_le_add (show 1 ≤ T from hT) hb).trans_eq (by ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWitnessUse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- Changing embedding dimension preserves every truth table and unary lane. -/
def Rule.inDimension (D' : ℕ) {v : N.Site} : Rule N v → Rule (N.inDimension D') v
  | .truth f => .truth f
  | .unary l p => .unary l p

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

variable {b : ℕ} {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessUseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The sparse rule at an original site of the actual prewired witness. -/
noncomputable def originalRule (v : (wiredFine G d D W.trees).Site) : Rule (wiredFine G d D W.trees) v :=
  (verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v).inDimension D

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockFiniteIncidence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.RouteRecords Transmission TeamContraction Finset Packing.Directory

/-- Number of data or shared bits processed by a team in one scheduled row. -/
def endpointWidth (r : TableRow) (team : ℕ) := if r.first=team ∨ r.second=team then r.width else 0

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredWitnessValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r t pins link inner n g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {E : Type*} [CommRing E] (values : Gadget → E)

/-- Sum the actual privately conditioned routed terms, in the public graph of
this specific named witness. Only the team's physical interior variables are
summed in the resulting query polynomial. -/
theorem seed_value (y : (Fin r × Fin (publicWidth G)) → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => y p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
      ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) y int (j,l))) := by
  have hv := sum_privateGrid_value (tags := W.fineTags) position W.route
    (fun _ => le_rfl) values (fun p _ => y p)
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans (hv.trans ?_)
  refine (BooleanLayout.powerTags_value (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) values y).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  let f := Function.uncurry (source G)
  refine (rewire_value f (verifier d W.trees) weightedPin BooleanLayout.powerWeight y).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  exact W.computes (fun j l => readInput f y h (j,l))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBottomSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The true private assignments and local tables of the named fine
verifier installed in the public zero-literal directory. -/
noncomputable def seed (z : W.Hidden position) : Tracked Unit
    (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredGrid G q depth order position) :=
  Tracked.castLayout (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩

/-- The actual table in a repeated, grouped public tile. The named original
seed, route and private choices are kept as data. -/
noncomputable def bundle (copies : ℕ) (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget
      (Nat.clog 2 (r*(2*d.val+1)+1))
      ((wiredGrid G q depth order position).groupedRepeat
        (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))
        order copies) :=
  Tracked.groupedCopies _ (wiredLane G _ Fintype.card_pos) order (wired_aligned G q depth order position)
    (W.seed position) z

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredWitnessTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r pins link k a regs w e width : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+
      Wires.innerWidth r regs w e width ≤ k+1)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The real degree-component table and its designated root slot on the
fixed zero-tail tape wiring. A witness can be selected before any literal installation. -/
theorem exists_tapeWitness (s : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    Nonempty (WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s)) := by
  have hr₀ : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  exact exists_wiredWitness _ _ _ _ _ _ _ s rfl (by simp [Nat.mul_comm]) hr
    (tape_edges_le r regs w e width hr₀)

namespace WiredWitness

variable {s : ℕ} {order}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- After the private literal tail is installed, the *original named* zero-template
witness has the desired physical team contraction. Its site names, private routes,
hidden assignments and tagged local table functions are retained. -/
theorem tape_seed_value {Gadget : Type} {E : Type*} [CommRing E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (team : Fin (R+1))
    (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v b x => interpret values (W.seedTags position z v b x)) (fun j _ => publicBits G team pin ext j)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Wires.Edge r regs w e width → Bool,
      ∏ j, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  intro G
  refine (W.seed_value position values (publicBits G team pin ext)).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (wired_queries_actual G (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) team pin ext).trans ?_
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridOwnerBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

attribute [local instance] ownerBankDeckEq

/-- The exact sparse Boolean and unary rules on the retained physical fine vertices. -/
noncomputable abbrev routedRules (report : WeightSites n g r d → Port) :=
  routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseSiteRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- The actual per-tile record certificate on the original terminal dense ordinal, for the
same final site motion as the length estimate and the same row-major flat port relabelling. -/
theorem siteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {d : ℕ} {L δ W X : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (q : F.Hist flat) (out : SiteOutput (F.terminal flat q) d L W X H) :
    let r := F.siteRecords S flat sites fields q
    ∀ t, 1+localRecords (flattenPack b (F.terminal flat q).pack).layout ex r.prior r.payload
        (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ (fun i => C i*k) H*(1+M) := by
  intro r t
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have old := fun i => (sites i).installedData_within (fields i) ex M (hin i)
  have replay := F.replayRecords_bound S C cert ex init hinit b le_rfl flat (fun i => (sites i).installedData (fields i)) old q
  have hpos : 0 < factor^b*init := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hinit
  exact (flat_output_record_bound (F.terminal flat q) out r ex hpos replay t).trans_eq
    (by unfold epochRecordFactor; dsimp only [init,factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort
open scoped Classical

/-- Positive block width, the two-probe property, and capacity of the initial site directory. -/
structure Params.Valid (p : Params) : Prop where
  /-- The site block is nonempty. -/
  block : 0 < p.g
  /-- A site block meets at most two exterior fields. -/
  small : p.g ≤ p.link
  /-- All processor slots fit the initial site blocks. -/
  room : p.processors*(2*p.literal+p.R*p.link) ≤ p.sites*p.g

/-- The physical nonempty exterior wires. -/
abbrev Params.Wires (p : Params) := Cables p.R p.processors p.literal p.link p.g

/-- Stable injection of true physical wires into the entire four-slot rectangle. -/
def Params.ordinal (p : Params) (h : p.Valid) : p.Wires ↪ Fin p.slots :=
  (⟨FourSlot.index p.sites h.block (by omega) h.room,
    FourSlot.index_injective p.sites h.block h.small (by omega) h.room⟩ :
    p.Wires ↪ Fin (p.R+1) × Fin p.sites × (Bool×Bool)).trans (FourSlot.slotOrdinal _ _).toEmbedding

/-- Physical embedding of the union of old cables and sewn exterior cables. -/
def mergedEdges {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old) :
    (E ⊕ p.Wires) ↪ Fin (old+p.slots) :=
  (prev.sumMap (p.ordinal h)).trans finSumFinEquiv.toEmbedding

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicBottomFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Packing Cover Cover.AddressCircuit Crossing Epoch Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D q d w : ℕ} {P K I : Type*} {bits : P → ℕ} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L)
    {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A routed public layout can be installed at the bottom of the history by
two shared constant gates. All vacant route names stay inactive. -/
theorem ready_constant_frames (σ : Type*) [Fintype σ]
    (fit : s.sites ≤ 2^w) (small : ∀ e, p.layout.width e < 2^w) :
    ∃ f : Frame σ (Pins (allowedMoves I L) q (d+1) s.sites s.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready enum p r row dummy (f.eval x) := by
  let org (v : p.layout.Site) := productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))
  let data := Function.extend row.site org (fun _ _ => false)
  let names := layoutInput p.layout row.site row.edge dummy w w data
  let act := Function.extend row.edge r.active (fun _ => false)
  let chosen (e : p.layout.Edge) (t : allowedMoves I L) :=
    if he : r.active e then decide (t = r.step e he) else false
  let move := Function.extend row.edge chosen (fun _ _ => false)
  let fixed : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool :=
    Sum.elim (fun j => Sum.elim (fun _ => decide (j.1 ∈ Set.range row.edge)) (move j.1) j.2)
      (Sum.elim act names)
  let f := (constants σ).select fun j => Sum.inr (fixed j)
  refine ⟨f,by simpa [f] using constants_size σ,?_⟩
  intro x
  have eq : f.eval x = fixed := by
    funext j
    rw [show f.eval x j = (constants σ).eval x (Sum.inr (fixed j)) from Frame.select_eval _ _ _ _,constants_eval]
    rfl
  rw [eq]
  refine ⟨represents_layoutInput p.layout row.site row.edge dummy data fit small,?_,?_,?_,?_,?_⟩
  · intro v j
    change data (row.site v) j = org v j
    exact congrFun (row.site.injective.extend_apply org (fun _ _ => false) v) j
  · intro i
    change decide (i ∈ Set.range row.edge) = true ↔ i ∈ Set.range row.edge
    simp
  · intro e
    change act (row.edge e) = r.active e
    exact row.edge.injective.extend_apply r.active (fun _ => false) e
  · intro i hi
    change act i = false
    exact Function.extend_apply' r.active (fun _ => false) i hi
  · intro e he t
    change move (row.edge e) t = decide (t = r.step e he)
    exact (congrFun (row.edge.injective.extend_apply chosen (fun _ _ => false) e) t).trans (by simp only [chosen,dite_eq_left he])

variable {J : Type} [Fintype J] (coords : Fin q ≃ J)
variable {z leaves copies lanes hops : ℕ} {Port : Type} {width : Port → ℕ}
    (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (input : Port ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedEnriched
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget)

namespace EnrichedExecution

variable {F input route} (run : EnrichedExecution F input route)

/-- The exact branch count fields, with no conversion through another machine's
choice type. -/
noncomputable def word {w : ℕ → ℕ} (room : F.Fits w) (q : F.Hist run.flat) :=
  flatWord (F.codec room) run.flat q

/-- An accepted branch specifies one actual enriched histogram. -/
theorem word_injective {w : ℕ → ℕ} (room : F.Fits w) : Function.Injective (run.word room) :=
  flatWord_injective (F.codec room) run.flat

variable {w : ℕ → ℕ} (room : F.Fits w) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (rep : Represents A W) (step : Steps S.fanIn S.rounds W
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w))
    (ok : LocalCorrect (F.codec room) rep step) {X V : Type} [Fintype X] [Fintype V]
    (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0)) (post : Frame (X ⊕ W S.rounds) V)
    (x : X → Bool) (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (run.flat i))

end EnrichedExecution
end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] (deep : S.floor+1+S.drop*T ≤ start)
    (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)] (w : ℕ → ℕ → ℕ)

namespace Machine

variable {deep good V w} (M : Machine deep good V w)

/-- The exact native finite branching system, including the actual returned arrays. -/
noncomputable def system : System (fan S) T (Admissible good) :=
  ⟨fun t ht c => (M t ht).choice c⟩

/-- The two outer-history presentations use the same native local enumeration. -/
theorem system_eq : M.system = outerSystem T M.epoch := by
  unfold system outerSystem
  congr 1
  funext t ht c
  rw [epoch,dite_eq_left ht]

/-- Encode each native outer choice by the canonical inner histogram count fields. -/
noncomputable def codec : Codec M.system (Guess S start w) where
  word t ht c := ((M t ht).run c).word (M t ht).room
  injective t ht c := ((M t ht).run c).word_injective (M t ht).room

/-- Every represented outer state carries exactly the complete bit vector produced at that node. -/
def represents : Represents (Admissible good) W := fun _ z a => z = a.val.words

/-- Each accepted outer word returns the actual post-frame assignment on the
enriched terminal state of that same physical branch. -/
theorem correct : LocalCorrect (A := Admissible good) (W := W) (G := Guess S start w)
    (k := fan S) (b := T) (S := M.system) M.codec (represents (good := good)) M.steps := by
  constructor
  · intro t ht c y g hy
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inr ()) = true ↔
      ∃ q, g = (E.run c).word E.room q
    rw [wrappedEpoch_flag]
    exact (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).1
  · intro t ht c y g q hy hg
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change g = (E.run c).word E.room q at hg
    change (fun j => (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inl j)) =
      E.post.eval (Sum.elim (childWords c) (E.pins S.rounds ((E.run c).root q)))
    have hroot := (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).2 q hg
    exact (wrappedEpoch_state E.pre E.step E.post (childWords c) g).trans
      (congrArg (fun z => E.post.eval (Sum.elim (childWords c) z)) hroot)

/-- The checked native choice system preserves every external tensor entry at each level. -/
theorem exact : M.system.Exact (fun _ a => a.val.pack) :=
  fun t ht c x => (M t ht).epochTensor c x

/-- All genuine profiles on arbitrary inputs reproduce their full parallel
tensor, flattened back onto the row-major exterior port names. -/
theorem flat_tensor (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admissible good 0)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun i => (flat i).val.pack)).tensor x =
      ∑ q, (flattenPack n ((state (S := M.system) n hn (leavesEquiv (fan S) _ n flat) q).val.pack)).tensor x :=
  M.system.tensor_flatHistories (fun _ a => a.val.pack) M.exact n hn flat x

/-- The public packing history on repeated bottom inputs has the same physical
tensor sum on its exact native terminals, with every branch multiplicity. -/
theorem repeated_tensor (bottom : Admissible good 0) (n : ℕ) (hn : n ≤ T)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun _ : Fin ((fan S)^n) => bottom.val.pack)).tensor x =
      ∑ q, (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x := by
  have h := M.flat_tensor n hn (fun _ => bottom) x
  rw [flat_repeat bottom n,M.system_eq] at h
  let E := outerEquiv bottom M.epoch n hn
  let f (q : (packHistory bottom M.epoch n).Index) :=
    (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x
  apply h.trans
  exact (Finset.sum_congr rfl (fun q _ => congrArg (fun a : Admissible good n => (flattenPack n a.val.pack).tensor x)
    (outerEquiv_state bottom M.epoch n hn q).symm)).trans (E.sum_comp f)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedEpochRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (fields : ∀ i, RecordData (input i).layout)

/-- The corresponding initial local bounds hold at the real input cover depth. -/
theorem inputFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- Both modes of the local cap use the same named histories and the same
public terminal motions, including when child sidecar fields differ. -/
theorem recordCertificate (names : F.SaveNames)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ q t, 1+localRecords (flattenPack S.rounds (F.terminal run.flat q).pack).layout ex
      (run.recordFields fields names q).prior (run.recordFields fields names q).payload
      (fun v => reduceMove (d+1) ((run.output.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun q t => F.siteRecords_bound names (fun i => (S.source.pattern i).record) cert
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.output.out q) t

end PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedHistoryRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}

/-- Metadata returned at each true histogram and its two physical tile cap
estimates. The record factor and the selected geometry refer to the same run. -/
structure ReturnedFields {t : ℕ} (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) (Z : ProfileSum (Admissible good (t+1))) where
  /-- Inherited data and newly installed profile records. -/
  field : ∀ j, RecordData (Z.term j).val.pack.layout
  /-- Both record modes use the same field maps on these branches. -/
  bound : ∀ ex B, (∀ i, SiteCap (c i).val.route (fields i) ex B) →
    ∀ j, SiteCap (Z.term j).val.route (field j) ex (S.recordFactor*B)

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)

set_option maxHeartbeats 1200000 in
/-- Actual fields of every output of this one named epoch. The source may
distinguish copies with the same unlabelled tensor and different sidecars. -/
noncomputable def returnedFields (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (E.choice c) := by
  let run := E.run c
  refine ⟨fun q => run.recordFields fields E.saveNames q,?_⟩
  intro ex B hc j
  have hchild (i) := (OAI.Computability.BorderVNP.Packing.PhysicalEpochs.cap_reindex (c i).val.route (levels S deep ht).2.2.symm (fields i) ex B).mpr (hc i)
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hpos := hchild ⟨0,hfan⟩ 1
  have hB : 1+(B-1) = B := by omega
  let state := (E.term c j).val
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _
    state.pack state.route (run.recordFields fields E.saveNames j) ex (S.recordFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (OAI.Computability.BorderVNP.Packing.PhysicalEpochs.cap_reindex (run.output.out j).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  have bound := run.recordCertificate fields E.saveNames E.records ex (B-1) (fun i x => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact hchild i x) j tile
  rwa [hB] at bound

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w)

/-- Fields and cap for the actual branch index used by the outer profile tree. -/
noncomputable def nodeRecords (t : ℕ) (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (M.epoch t c) := by
  by_cases ht : t<T
  · rw [show M.epoch t c = (M t ht).choice c from dite_eq_left ht]
    exact (M t ht).returnedFields c fields
  · let empty : ProfileSum (Admissible good (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch t c = empty from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

/-- Recover the true accumulated box records from one selected complete
outer history, preserving the geometry and words of each chosen child. -/
noncomputable def historyFields : (t : ℕ) → (j : (packHistory bottom M.epoch t).Index) →
    RecordData ((packHistory bottom M.epoch t).term j).val.pack.layout
  | 0, _ => base
  | t+1, j => (M.nodeRecords t (fun i => (packHistory bottom M.epoch t).term (j.1 i))
      (fun i => historyFields t (j.1 i))).field j.2

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The original grid block hosts on the actual routed terminal of this
enriched histogram, before connecting the shared exterior wires. -/
noncomputable def enrichedBlockHosts (q : (packHistory bottom M.epoch T).Index) :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  GridHosts.blockHosts G axes gridDepth order position ((fan S)^T) copies count L retained

/-- The sewn physical layout with one grouped word per team and initial tile,
and one cable for each paired interval of its original partner fields. -/
noncomputable abbrev enrichedSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  h.bundle.freeGroups h.groupOwner

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedProfile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

theorem transfer_correct {k t : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    {s p : System k t A} (h : s = p) (codec : Codec s G) (rep : Represents A W) (steps : Steps k t W G)
    (proof : LocalCorrect codec rep steps) : LocalCorrect (h ▸ codec) rep steps := by cases h; exact proof

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

/-- Every state of the calibrated machine already carries its boundary certificate. -/
theorem closed : Capacity.Closed (outerSystem T M.epoch) (fun _ _ => True) := fun _ _ _ _ _ => trivial

/-- The machine's local count-word table in the repeated-pack presentation. -/
noncomputable def outerCodec : Codec (outerSystem T M.epoch) (Guess S start w) := M.system_eq ▸ M.codec

/-- Restriction to the certified native states keeps the original histogram index and its word. -/
noncomputable def profileCodec : Codec (Capacity.restrict (outerSystem T M.epoch) (fun _ _ => True) M.closed)
    (Guess S start w) where
  word j hj c := M.outerCodec.word j hj (fun i => (c i).val)
  injective j hj c := M.outerCodec.injective j hj (fun i => (c i).val)

/-- Each compiled local guard and all output bits have their actual machine semantics.
This discharges the verifier premise of the signed and finite physical profile entry points. -/
theorem profileCorrect : LocalCorrect M.profileCodec (fun j z a => represents (good := good) j z a.val) M.steps := by
  have h := transfer_correct M.system_eq M.codec (represents (good := good)) M.steps M.correct
  constructor
  · exact fun j hj c y g hy => h.valid j hj (fun i => (c i).val) y g hy
  · exact fun j hj c y g q hy eq => h.next j hj (fun i => (c i).val) y g q hy eq

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteCandidateSewHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The stored cable endpoints on a genuine selected terminal with the
finite candidate's own original channel capacity. -/
noncomputable def fieldBlockHosts (q : (packHistory bottom M.epoch T).Index) :
    let terminal := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
      ((fan S)^T) copies count
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout terminal lane) (Equiv.refl (PublicPort R r (G.program.length+t) link))
      (GridHosts.inputBlockWidth r n axes gridDepth) := by
  intro terminal lane
  let groups := (fan S)^T
  let g := GridHosts.inputBlockWidth r n axes gridDepth
  let ret := (Retains.parallel fun _ : Fin groups => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  refine ⟨fun z => ret.site ⟨(GridHosts.teamBlocks groups copies count z.1).1,
    GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order z.2⟩,?_⟩
  intro p
  change terminal.attach (lane p).1 = _
  rw [ret.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) g p =
      (p.1,(teamOrdinal p).val / g) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg ret.site (GridHosts.grouped_attach G axes gridDepth order position groups copies count p)

/-- The true sewn finite candidate terminal, using its own physical interval hosts. -/
noncomputable abbrev fieldSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  h.bundle.freeGroups h.groupOwner

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSeedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedTapeDeckEq
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))


/-- Each true grouped external lane belongs to the same cell as the physically
routed original attached leaf. -/
theorem seedLane_aligned (p : Fin r × Fin (publicWidth G)) :
    order (lane₀ p).1 = cell position W.route ((W.routedFine position).attach p) := by
  exact ((wiredFine G d D W.trees).slotPlace_attach finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves order (r*n) _ p).symm

/-- A public group contributes exactly one input word, and the wire bits come
from at most two cable endpoints per Cayley direction. -/
theorem seedIncoming_le (c : Fin q → Deck (depth+2)) :
    incoming (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ + GridHosts.inputBlockWidth r n q depth := by
  rw [incoming_eq_widths]
  have hi : incidentWidth (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ := by
    change (∑ _ : {e : (Fin q → Deck (depth+2)) × Direction q // e.1 = c ∨ e.1*step q (depth+2) e.2 = c}, H₀) ≤ _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (GridPadding.cayley_ends (step q (depth+2)) c)
  have hp : portWidth (W.seedGrouped position) c = GridHosts.inputBlockWidth r n q depth := by
    change (∑ _ : {i : Fin V₀ // order i = c}, GridHosts.inputBlockWidth r n q depth) = _
    have ht : Fintype.card {i : Fin V₀ // order i = c} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩
    simp [ht]
  rw [hp]
  exact Nat.add_le_add_right hi _

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The complete private factor tape, including the staged source rows, actual
public-boundary ties, every zero constraint, and report suffix padding. -/
noncomputable abbrev seedStored : List Factor :=
  BottomGridBank.stored (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀ (W.seedLane_aligned position)
    siteID edgeID portID channelID groupID c (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀

/-- The initial physical site record repeats the same complete stored box in
each copy and ties its live external words to the one grouped tile input. -/
noncomputable abbrev seedBorn (copies : ℕ) : Inherited.Site :=
  BottomGridBank.born (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*S₀) S₀

theorem seedDegree (v : (W.routedFine position).Site) : Fintype.card (CellBox.Lane (W.routedFine position) v) ≤ 3 :=
  let tri := (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)) (wireRoutes position W.route)
  ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)

/-- Number of true fine-site records and full staged one-copy bank fit the published uniform capacity. -/
theorem seedBorn_room :
    Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} +
      bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀ ≤ K₀ := by
  have hs : Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} ≤ S₀ := W.seed_sites_le position c
  have hi := W.seedIncoming_le position c
  unfold bottomStride seedBoxCapacity
  omega

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBaseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedBaseDeckEq
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

local notation "site" => W.seedBorn position code siteID edgeID portID channelID groupID

set_option maxHeartbeats 1800000 in
/-- The genuine private birth program pays the fixed public row count and
the complete one-copy static and repeated dynamic cost on its original tile. -/
theorem seedBirth_metrics (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    (site c copies).publicNodes ≤ 1036*(2*deg+2) ∧
    (site c copies).staticNodes ≤ 1036*(2*deg+2)+12+810487*K₀ ∧
    (site c copies).expandedLoad ≤ copies*(2*K₀) := by
  let fine := W.routedFine position
  let b := W.seedStored position code siteID edgeID portID channelID groupID c
  let stride := bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀
  let N := W.seedGrouped position
  let factors := fun v : {v : fine.Site // cell position W.route v=c} => W.routedRules position (sidecarReport code) v.val
  have hroom := W.seedBorn_room position c
  have hcount : Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+1 := by
    have hinc : Fintype.card (Incident N c) ≤ 2*deg := GridPadding.cayley_ends (step q (depth+2)) c
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm),fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    have hport : Fintype.card (Attached N c) = 1 := (Fintype.card_congr eqv).trans Fintype.card_unique
    change Fintype.card (Incident N c ⊕ Attached N c) ≤ _
    rw [Fintype.card_sum,hport]
    exact Nat.add_le_add_right hinc 1
  have hlen : b.length ≤ K₀ := (stored_length_le fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀
    (W.seed_stride_le position c)).trans hroom
  have hh := born_charges fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀ copies
    (W.seed_stride_le position c) (seedDegree W position)
  have hm := hh.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 1)
  have hs := hh.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 5)
  have bound := BottomRepeat.bornWith_static_charge N channelID groupID c copies (3*S₀) stride b K₀ hm hs
  have pub := BottomRepeat.bornWith_publicNodes N channelID groupID c copies (3*S₀) stride b
  have row : 1+Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+2 := by omega
  refine ⟨pub.trans (Nat.mul_le_mul_left _ row),bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ row) _) _),?_⟩
  exact BottomRepeat.bornWith_expandedLoad N channelID groupID c copies (3*S₀) stride b K₀
    ((Nat.le_add_left _ _).trans hroom) hlen

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

/-- The two physical accounting modes share the true birth program. The
sparse account omits delivered private tables, while the expanded one
charges every factor, sweep, work lane, visit and padded private bit. -/
noncomputable def seedFields (expanded : Bool) : RecordData N₀ :=
  ⟨fun v => if expanded then (site v copies).staticNodes else (site v copies).publicNodes,
    fun v => (site v copies).expandedLoad + copies*dB⟩

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

/-- Both local bounds at the original physical tile of each verifier birth
program. All unused channel positions have their true declared widths. -/
theorem seedFields_cell (c : Fin q → Deck (depth+2)) :
    1+localRecords N₀ false (fields false).prior (fields false).payload (fun v => v=c) ≤ seedPublicBase deg ∧
    1+localRecords N₀ true (fields true).prior (fields true).payload (fun v => v=c) ≤ baseMass deg K₀ H₀ copies dB := by
  have hm := W.seedBirth_metrics position code siteID edgeID portID channelID groupID c copies
  rw [seed_localRecords G q depth order position copies false,seed_localRecords G q depth order position copies true]
  simp only [seedFields,boxCost,recordCost,Bool.false_eq_true,ite_false,ite_true,add_zero]
  refine ⟨?_,?_⟩
  · dsimp only [seedPublicBase]
    omega
  · have hg := Nat.mul_le_mul_left copies (seed_capacity_le n r q depth).1
    have bound := Nat.add_le_add hm.2.1 hm.2.2
    dsimp only [baseMass,seedPublicBase]
    nlinarith only [bound,hg]

/-- The original route bank, using any integral lifts of the same numbered
tiles, satisfies the exact sparse and expanded geometric input caps. -/
theorem seedFields_siteCap {K : Type*} (table : (N₀).Tables K) {I : Type} [Fintype I] {L : ℝ}
    (route : SiteRoutes (Pack.mk N₀ table) I (depth+1) L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (depth+2)))
    (origins : ∀ v, reduceMove (depth+1) (route.origin v) = coord v) :
    SiteCap route (fields false) false (seedPublicBase deg) ∧
      SiteCap route (fields true) true (baseMass deg K₀ H₀ copies dB) := by
  have test (c : I → Deck (depth+2)) : (fun v => reduceMove (depth+1) (route.origin v) = c) =
      (fun v => v=coord.symm c) := by
    funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
  constructor
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedInstalledCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedInstallDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _




variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

variable {K : Type*} {p : Pack D (Fin (GridHosts.tileCount q depth)) (fun _ => copies*GridHosts.inputBlockWidth r n q depth) K}

/-- The true initialized fields on a pack whose installed physical layout is
the published grouped wired grid. -/
noncomputable def installedSeedFields (installed : p.layout = N₀) (expanded : Bool) : RecordData p.layout :=
  cast (congrArg RecordData installed.symm) (fields expanded)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewDenseFactory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Cover Epoch Epoch.Round CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Installation in the dense site machine keeps each original vertex
through the measured equality subdivision of that particular input pack. -/
noncomputable def denseInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans stored)

/-- The complete dense site epoch keeps the original flat tuple's host
addresses on each of its actual sorted and stored output networks. -/
noncomputable def denseEpochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (denseInstalledHosts run)).trans
    (normalizedHosts M.F (DenseSiteReplay.storage M) run.flat (run.enum j))

variable (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The chosen active outer profile is the finite output of the physical
dense machine on that tuple. -/
noncomputable def denseFactoryStepHosts : FactoryStepHosts (bits := bits) (Factory.ofDenseSchedule program) deep := by
  intro n hn child
  unfold Factory.epoch
  rw [dite_eq_left hn]
  let F := Factory.ofDenseSchedule program
  let actual := program.run _ (F.levels deep hn).1 _ _ (fun i => (child i).pack)
    (fun i => reindexRoutes (F.levels deep hn).2.2.symm (child i).route)
  exact denseEpochHosts actual

/-- The retained vertex map for every attained profile history of the
actual dense factory, on its true flattened terminal network. -/
noncomputable def denseOuterHosts (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin ((Factory.ofDenseSchedule program).fan^T) => bottom.pack)).layout
      (flattenPack T (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack).layout :=
  factoryOuterHosts (Factory.ofDenseSchedule program) deep (denseFactoryStepHosts program deep) bottom q

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
variable (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSewnTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

attribute [local instance] batchFinite

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- Cast the actual zero-literal conditioned table to the public bottom
state selected by the site compiler. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The compressed physical network, sewn at its retained exterior hosts.
It depends only on the public history and the original port layout. -/
noncomputable def network (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index) :
    Network D (FreeBlock R (tileCount axes gridDepth)) (fun _ => inputBlockWidth r (k+1) axes gridDepth) :=
  let L := (flattenPack T (((Factory.ofDenseSchedule U).histories deep bottom T).term q).pack).layout
  let keep := (Retains.parallel (fun _ : Fin ((Factory.ofDenseSchedule U).fan^T) =>
    Retains.ofEq installed.symm)).trans (denseOuterHosts U deep bottom q)
  let h := blockHosts (wiring p fit free pins) axes gridDepth order position
    ((Factory.ofDenseSchedule U).fan^T) copies count L keep
  h.bundle.layout.packExternal (fun _ : FreeBlock R (tileCount axes gridDepth) =>
    inputBlockWidth r (k+1) axes gridDepth) h.groupOwner

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNumberedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance numberedBatchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- Original exponent-word teams in the row-major order of the physical machine. -/
def teamNumber (fan T copies R : ℕ) (count : fan^T*copies = R+1) :
    Port fan (Fin copies × Unit) T ≃ Fin (R+1) :=
  (portEquiv fan (Fin copies × Unit) T).trans
    (((Equiv.refl (Fin (fan^T))).prodCongr (Equiv.prodUnique (Fin copies) Unit)).trans
      (teamBlocks (fan^T) copies count).symm)

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T)
      cn cd cb ch cK (network U p fit position free deep count bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "O" => Pins S (d+1) B w

/-- The assigned bottom pack carries the exact public grid routes, tile and direction
numbers, arbitrary private field tables, and the words computed by the initializer. -/
noncomputable def seedState (table : (N).Tables K) (words : O 0 → Bool) :
    State S (d+1) (Fin (GridHosts.tileCount axes d)) (fun _ => copies*tileWidth) B O 0 :=
  ⟨⟨N,table⟩,seedRoutes S G d order position copies table,
    returnedRows (p := Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies),
    fun _ => (1 : Fin axes → Deck (d+2)),words⟩

set_option maxHeartbeats 1200000 in
/-- A single two-gate initializer supplies every physical row on all private tables of
the grouped seed. Its expanded budget is the measured box, cable, and external cost on
each original tile, with the supplied retained descriptor and payload fields. -/
theorem exists_seed_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies * seedChannelWidth n r axes d < 2^w) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ (table : (N).Tables K) (x : σ → Bool) (budget : ℕ → ℕ) (prior payload : (N).Site → ℕ),
      (∀ v, boxCost true (prior v) (payload v) +
        2*Fintype.card (Direction axes)*recordCost true (copies*seedChannelWidth n r axes d) +
        recordCost true (copies*tileWidth) ≤ budget 0) →
      Good budget 0 (seedState S G d order position copies table (base.eval x)) := by
  let zero : (N).Tables K := fun _ _ _ => 0
  let p := Pack.mk N zero
  let row := returnedRows (p := p) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  let route := seedRoutes S G d order position copies zero
  have fit' : (B 0).sites ≤ 2^w := by rw [gridShape_zero]; exact fit
  obtain ⟨base,cost,ready⟩ := RouteRows.ready_constant_frames (factorEnum D) p route row (fun _ => (1 : Fin axes → Deck (d+2))) σ fit' (fun _ => small)
  refine ⟨base,cost,?_⟩
  intro table x budget prior payload within
  constructor
  · obtain ⟨names,origins,present,active,hole,move⟩ := ready x
    exact ⟨names,origins,present,active,hole,move⟩
  · refine ⟨⟨prior,payload⟩,?_⟩
    intro tile
    let orderCube := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let v := orderCube.symm tile
    have same : (fun y : (N).Site => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile)
        = (· = v) := by
      funext y
      rw [seed_origin]
      exact propext orderCube.eq_symm_apply.symm
    change @localRecords D _ (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0)) _
      N true prior payload (fun y => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile) ≤ budget 0
    rw [same,show portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0) =
        Fin.fintype (GridHosts.tileCount axes d) from Subsingleton.elim _ _]
    exact (seed_localRecords G axes d order position copies true prior payload v).trans_le (within v)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGridBirth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (copies dB : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "O" => Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w
local notation "degree" => Fintype.card (Direction axes)
local notation "H" => seedChannelWidth n r axes d
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "expanded" => baseMass degree cap H copies dB

/-- The actual birth fields, with the grouped grid's channel row numbers and block ordinals. -/
noncomputable def seedBirthFields : Bool → RecordData N :=
  W.seedFields position code siteID edgeID portID (groupedGridRows G axes d order position copies).edge
    (Equiv.refl _).toEmbedding copies dB

set_option maxHeartbeats 1500000 in
/-- Install the true wired verifier's grouped seed and its sparse and expanded physical
birth fields. The same two-gate frame works for every private witness, descriptor
code, fine row numbering, factor table and input. -/
theorem exists_seed_birth_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies*H < 2^w) (budget : ℕ → ℕ) (mass : expanded ≤ 1+budget 0) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
      (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
      {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
      (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
      (table : (N).Tables K) (x : σ → Bool),
      let fields := seedBirthFields W position code siteID edgeID portID copies dB
      let bottom := seedState S G d order position copies table (base.eval x)
      Good budget 0 bottom ∧ SiteCap bottom.route (fields false) false (seedPublicBase degree) ∧
        SiteCap bottom.route (fields true) true expanded := by
  let channels := (groupedGridRows G axes d order position copies).edge
  let groups := (Equiv.refl (Fin (GridHosts.tileCount axes d))).toEmbedding
  obtain ⟨base,cost,ready⟩ := exists_seed_frame S G d order position copies σ fit small
  refine ⟨base,cost,?_⟩
  intro g len state W code ns ne np siteID edgeID portID table x fields bottom
  constructor
  · apply ready table x budget (fields true).prior (fields true).payload
    intro v
    have h := (W.seedFields_cell position code siteID edgeID portID channels groups copies dB v).2.trans mass
    exact (seed_localRecords G axes d order position copies true (fields true).prior (fields true).payload v).ge.trans
      (Nat.le_of_add_le_add_left h)
  · let native := seedRoutes S G d order position copies table
    let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let ht := W.seedFields_siteCap position code siteID edgeID portID channels groups copies dB table native coord
      (seed_origin S G d order position copies table)
    let tested (f : Fintype (Fin (GridHosts.tileCount axes d))) :=
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields false) false (seedPublicBase degree) ∧
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields true) true expanded
    exact (congrArg tested (Subsingleton.elim (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0))
      (Fin.fintype (GridHosts.tileCount axes d)))).mpr ht

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySeedExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Packing.PhysicalEpochs
open Packing.DeckGrid Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams t pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r t pins link inner n Edge)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (Direction axes)
local notation "W" => 60*logWidth r n
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "budget" => boundaryBudget S mass
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "outerPins" => Boundary.Pins S (d+1) (boundaryShape S (d+1)) W
local notation "proc" => Compiled.machine (SeedPlan.compiled plan)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- A single seed initializer and a single sparse history circuit work
simultaneously for every private verifier, row assignment and coefficient
table. Their accepted profile words are in bijection with the genuine
physical branches, with exactly the assigned terminal words and tensor sum. -/
theorem execute :
    ∃ f : Frame σ (outerPins 0), f.size≤2 ∧
      ((Q*(compile (proc).steps T le_rfl (repeatLeaf (fan S) f T)).size+
        Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) ∧
      ∀ {g : ℕ} {len : Fin n} {state : Fin g} (privateInput : WiredWitness G len D axes d order state)
        (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
        (siteID : (privateInput.routedFine position).Site ↪ Fin ns)
        (edgeID : (privateInput.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
        (table : (seedBundle G axes d order position copies).Tables K) (x : σ → Bool),
        let a := Boundary.seedState S G d order position copies table (f.eval x)
        let fields := Boundary.seedBirthFields privateInput position tag siteID edgeID portID copies dB
        ∃ h : Boundary.Good budget 0 a,
          let leaf : Admissible (Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
              (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget) 0 := ⟨a,h⟩
          let history := packHistory leaf (proc).epoch T
          SiteCap a.route (fields false) false (seedPublicBase degree) ∧ SiteCap a.route (fields true) true mass ∧
          (∃ code : history.Index ≃ {y : Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T → Bool //
              flag (proc).steps T le_rfl (repeatLeaf (fan S) f T) x y = true},
            ∀ q, output (proc).steps T le_rfl (repeatLeaf (fan S) f T) x (code q).val = (history.term q).val.words) ∧
          ∀ y, (parallelPacks (fun _ : Fin ((fan S)^T) => a.pack)).tensor y =
            ∑ q, (flattenPack T (history.term q).val.pack).tensor y := by
  have hmass : mass ≤ 1+budget 0 := by rw [boundary_zero]; omega
  obtain ⟨f,cost,prepare⟩ := Boundary.exists_seed_birth_frame (d:=d) (G:=G) (order:=order) (w:=W)
    S position copies dB σ plan.fits plan.small budget hmass
  refine ⟨f,cost,plan.within f cost,?_⟩
  intro g len state privateInput tag ns ne np siteID edgeID portID table x a fields
  obtain ⟨ready,sparse,expanded⟩ := prepare privateInput tag siteID edgeID portID table x
  refine ⟨ready,?_⟩
  intro leaf history
  have initial : f.eval x = leaf.val.words := rfl
  let rep := Machine.represents (good := Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
    (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget)
  let code := acceptedOuterBounded (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial
  refine ⟨sparse,expanded,⟨code,?_⟩,fun y => (proc).repeated_tensor leaf T le_rfl y⟩
  intro q
  exact acceptedOuterBounded_state (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteCandidateSewnRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The rectangle of four potential exterior intervals per original team and tile. -/
noncomputable abbrev fieldSewParams : FieldExport.Params :=
  ⟨R,r,G.program.length+t,link,GridHosts.inputBlockWidth r n axes gridDepth,GridHosts.tileCount axes gridDepth⟩





local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "sewn" q => fieldSewnLayout G axes gridDepth order position count M bottom volume installed q
local notation "hosts" q => fieldBlockHosts G axes gridDepth order position count M bottom volume installed q

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Filter TeamScales

/-- Charges for the descriptor scans in `scheduleGroups`, in native execution
order, excluding the two compact binary header passes. -/
def descriptorTicks (l : LabelIndex.Layout) (m : ℕ → ℕ) (z axes : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :=
  LabelIndex.directoryTicks l z m +
    (NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1))) +
    (16+5*axes) +
    (CubeLengths.minSetup.slots+CubeLengths.pivot.slots+axes*(CubeLengths.minBody.slots+1)+2) +
    GroupWeights.checkedTicks g t + (CellBanks.setup.slots+l.cells*15+1) +
    (30+(l.labels*l.labels)*(24+27*axes)) +
    (Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5) +
    SharedRows.budget g.groups

/-- The native scalar header installer, compact field decoder and dense column
totals use these two binary widths of the physical header. -/
def declarationTicks (p : HeaderDecode.Layout) (dimension selectorBits : ℕ) :=
  (95+dimension+selectorBits+4*p.cw+4*p.rw) +
    (HeaderDecode.cost p+HeaderTotals.cost p.a (p.d*p.d))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSewnWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R ell : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "seedBits" => fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
local notation "admitBoundarySeed" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))

namespace SeedPlan

variable (plan : SeedPlan S n r d T copies headerFactor Q)

/-- Widths of both the actual flattened and the sewn terminal at the exact signed seed state.
The public words, factor tables, admissibility witness and selected history may all vary. -/
def SewnWidths (count : (fan S)^T*copies = R+1) (ell X : ℕ) (δ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} (G : Wiring R r t pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admitBoundarySeed 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admitBoundarySeed 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index,
    let state := ((packHistory bottom M.epoch T).term q).val
    let cell (v : state.pack.layout.Site) := reduceMove (depth S (d+1) T) (state.route.origin v)
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    (intercellWidth (flattenPack T state.pack).layout cell : ℝ) ≤ δ*(R+1:ℕ)*X ∧
      (intercellWidth sewn cell : ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X ∧
      (δ ≤ 1/2 → intercellWidth sewn cell ≤ (R+1)*X)

end SeedPlan
end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {scales : EpochScales S a extra}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admitBoundarySeed" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- For each native profile, the physical row table determines the label
scan input and the width of every individual charged row before any pin bits. -/
def SignedLabelRows (count : (fan S)^T*copies = R+1) (ell a : ℕ) (α ξ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  G.program.length+t = literal α n →
  ∀ (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admitBoundarySeed 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    ∃ bounds : dir.DestinationBounds,
    let bottom : Admissible admitBoundarySeed 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      ∀ {ce cp : ℕ} (edge : N.Edge ↪ Fin ce) (port : FreeBlock R tiles ↪ Fin cp) (gap : ℕ),
        let list := NativeDemands.rows N cell edge port dir old live gap
        let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
        BorderVNP.Cube.Physical.PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width)
          ((R+1)*exterior ξ r n : ℕ) (TeamScales.width n (1/4)) (BorderVNP.Cube.labelCount α a n)

variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admitBoundarySeed 0)
local notation "M" => plan.compiled.machine
local notation "dir" => freeDirectory R r (G.program.length+time) ell tiles block ((fan S)^T*tiles) desc

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) (lit : G.program.length+time = literal α n)
    (hd : 0 < BorderVNP.Cube.alphabet α n)
    (hp : (fieldSewParams G (Fintype.card (Cube D)) d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
local notation3 (prettyPrint := false) "validRows" => calibrated G lit order pos W tag sites edges ports table words ready
local notation3 (prettyPrint := false) "net" q => enrichedSewnLayout G axes d order pos count M bottom rfl q

/-- The one packet family indexed only by the native public history. On
each history the real geometry assigns the final cells, sorted sparse cable
addresses, immutable description receivers, and native first-minimum teams. -/
noncomputable def signedPackets (q : (packHistory bottom (M).epoch T).Index) :
    PacketPlacement (Port (fan S) (Fin copies × Unit) T) cube.pred (BorderVNP.Cube.alphabet α n)
      cube.b cube.h cube.copies (net q) := by
  let a := ((packHistory bottom (M).epoch T).term q).val
  let cell := fun v : (net q).Site => number (reduceMove (depth S (d+1) T) (a.route.origin v))
  let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp a.rows.edge
  let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
  let old := originalDescriptionRows M bottom q dir rfl order
  let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
  let bounds := (validRows).choose
  have bud := (validRows).choose_spec q number edge port gap
  exact RoutingOutputs.NativeDemands.packet (net q) cell edge port dir old live gap bounds cube
    (SewnTape.teamNumber (fan S) T copies R count).symm hd bud

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]


local notation "w" => 60*logWidth r n




local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "geometric" => (plan.execute G order position σ).choose

/-- One public augmented leaf, selected from the same geometry witness used
by the accepted history machine and shared by all private factor tables. -/
noncomputable def frozenStart : Frame σ (ProgramSchemas.outerPins S (d+1) w fmt 0) :=
  Boundary.seedTapeFrame S plan G order position geometric

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor

local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d




local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom




/-- The same admissible physical leaf chosen by the geometry execution.
The new public record and width wires use precisely its geometry inputs. -/
noncomputable def frozenLeaf :
    Admissible (Boundary.Good (S:=S) (start:=d+1) («w»:=w) (shape:=boundaryShape S (d+1))
      (bits:=fun _ : Fin tiles => extent) (boundaryBudget S mass)) 0 :=
  ⟨a₀,((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose⟩



end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSewnCellLoads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "g₀" => GridHosts.inputBlockWidth r n axes d
local notation "seedBits" => fun _ : Fin tiles => copies*g₀
local notation "admitBoundarySeed" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))
local notation "degree" => Fintype.card (DeckGrid.Direction axes)
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- On every reachable signed branch, the public records and expanded work of its wired
birth metadata meet the two prescribed thresholds on each final reduced tile after sewing. -/
def SewnCellLoads (count : (fan S)^T*copies = R+1) (ell : ℕ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge)
    (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admitBoundarySeed 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admitBoundarySeed 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index, ∀ tile : Cube D → Deck (depth S (d+1) T+1),
    let output := ((packHistory bottom M.epoch T).term q).val
    let data := Boundary.seedBirthFields W pos tag sites edges ports copies dB
    let records := fun ex => M.historyFields bottom (data ex) T q
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    let load := fun ex => localRecords sewn ex (records ex).prior (records ex).payload
      (fun v => reduceMove (depth S (d+1) T) (output.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFixedSignedWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Packing Packing.DeckGrid Cover TeamScales TeamContraction ProcessorSlots
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open RoutingISA RoutingISA.Evaluator CellEntries PackedHistoryCircuit.Normalized
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

/-- A single named verifier reads all later literal data of this native site
table on its original registered interior and exterior wiring. -/
def PrewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) : Prop :=
    ∃ witness : WiredWitness
      (tapeTemplate (R := R) (r := r) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
        (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit pins)
      (Fin.last k) D axes depth order (0 : ParseTable.State (Fin (k+1) × Bool) size),
    ∀ (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
      (L Gadget : Type) [CommRing L] (values : Gadget → L)
      (data : SiteData R r 64 32 w a) (team : Fin (R+1)) (pin : Fin pins → Bool)
      (ext : Exterior R r link → Bool),
      let installed := wiringWith physical P data pins link (k+1) ec fit
      (∑ z : witness.Hidden position, (witness.seedGrid position).value
        (fun v wires x => interpret values (witness.seedTags position z v wires x))
        (fun t _ => publicBits installed team pin ext t)) =
      MvPolynomial.map (Int.castRingHom L) (∑ int : Wires.Edge r 64 w ec (w+1) → Bool,
        ∏ t, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) size) (installed.word pin ext int team t))

set_option maxHeartbeats 1400000 in
/-- Polynomially many requested coefficient slots can be wired before
any literal or pin choice on this actual program. -/
theorem prewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2)))
    (hr : (k+1+size+2)^24 ≤ r) : PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P fit order := by
  obtain ⟨witness⟩ := exists_tapeWitness (R := R) (r := r) (link := link) (k := k)
    (regs := 64) (w := w) (e := ec) (width := w+1) (D := D) (pins := pins)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit order size hr
  refine ⟨witness,?_⟩
  intro position L Gadget _ values data team pin ext
  exact WiredWitness.tape_seed_value (D := D) (q := axes) (depth := depth) (R := R) (r := r)
    (pins := pins) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a))
    (order := order) (s := size) (Gadget := Gadget) (E := L)
    physical fit witness position values (data.enrichedFree physical P (k+1) ec link) team pin ext

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    (cube : FixedCube K) {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule scales (E+1) d Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- Choose the named private verifier for the actual signed table, sorter and
selected team geometry before the field-specific reader packet, the machine's
literal contents, or either pin is known. All those later choices use its
original site names, routed fine assignments and degree-component query. -/
theorem LengthBudget.fixed_signed_query {cut k : ℕ} (bound : LengthBudget b cut (k+1))
    (axes depth pins : ℕ) (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) :
    let n := k+1
    let r := stretch b.ρ n
    let size := stretch b.σ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let P := (withStartup eval).program
    let physical := cube.signedSiteProgram G
    let a := freeWidth physical scales.α 32 64 r w n
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
    PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order := by
  intro n r size R w ξ link ec eval P physical a geo
  exact prewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order bound.replication

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalPinStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube

/-- The booted hardware and its actual pin substitution. These data precede
authentication of other teams' messages and therefore exist even on shared
exteriors that cannot complete their joint route. -/
structure PinStart (gen : Fragment IO) (n w : ℕ) where
  /-- Public argument words from the team’s processor header. -/
  pub : Arg → Word w
  /-- The routine table in which `install` places the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register bank at entry to pin preparation. -/
  bank : Bank w
  /-- Post-boot memory at entry to pin preparation. -/
  memory : Memory w
  /-- Number of independent bits substituted at the team’s pins. -/
  guessWidth : ℕ
  /-- Bijection between pin bit vectors and native pin-preparation returns from this state. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}

/-- An initially unchecked returning pre-call path. -/
abbrev PinStart.Prefix (T : PinStart gen n w) (id : TableEntry axes b h K s → ℕ) :=
  Σ x : Fin T.guessWidth → Bool, SignedPreps id T.pub T.routines gen n T.bank T.memory T.pins x

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockFinitePrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical LocalRow Transmission TeamScales Filter Finset

/-- The precise clock returned by the real pinned schedule on a candidate declaration. -/
def rawScheduleTicks (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ) :=
  ((labelPrefixCost frame before+publicBootCost a saved)+(minimumCost a.n+
    (GroupWeights.ticks (weightLayout a frame index)+TeamNative.assignmentTicks (teamLayout a R)+
      (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame+writerTicks dataCount a.header.d

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeBootPinStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

local notation3 (prettyPrint := false) "loc" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Actual incoming RAM, header trace and complete pin-return dictionary of one team. -/
structure BootedPinStart where
  /-- Trace of the executed scalar and packet startup and the common-header copy. -/
  trace : List (TeamRAM.Event w)
  /-- Registers after the copy. -/
  out : Bank w
  /-- Memory after the copy. -/
  memory : Memory w
  /-- Execution begins at the actual tape and native initial registers. -/
  boot : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out memory
  /-- Copy registers identify the physical partner and source. -/
  stable : (f).Stable (readings out)
  /-- The first copied word selects evaluation. -/
  positive : (memory (f).dst).val ≠ 0
  /-- The physical mask selects the positive branch. -/
  tagged : modeTag (w := w) G args pin ext u ≠ 0
  /-- The native dispatch prefix's addresses fit the processor word. -/
  frameFit : (pub u 0).val+15 < 2^w
  /-- Pin choices and all native pin returns correspond in both directions. -/
  pins : (Fin (loc).guessWidth → Bool) ≃
    Pins.Return (pub u) (install gen n mac) (Function.update out 10 (memory (f).dst)) memory
  /-- Each pin's actual prepared memory, trace spelling and cost. -/
  outputs : PositivePinOutputs loc pins

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

/-- The pre-call pin state on the original shared exterior. -/
noncomputable def BootedPinStart.start : PinStart gen n w :=
  ⟨pub u,mac,Function.update B.out 10 (B.memory (f).dst),B.memory,(loc).guessWidth,B.pins⟩

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

variable (gen G pub reg args pin ext u)

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSparseWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube.Tally
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines



/-- The complete joint input before the private calls. The independent report choices
need not agree with the subtotals that will be checked later. -/
abbrev JointPrefix := (u : Fin (R+1)) → (U u).Prefix id

local notation3 (prettyPrint := false) "logicalCells(" d ")" => fun i =>
  SparseExterior.logicalCell ((SparseSource.arguments d).placed i)
    ((SparseSource.arguments d).extra i) ((SparseSource.arguments d).field i)
local notation3 (prettyPrint := false) "packetBytes(" d ")" => fun i =>
  CellSparse.Packet.input ((logicalCells(d) i).directory) ((SparseSource.arguments d).placed i).privateWires
    ((SparseSource.arguments d).field i).bytes

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBootedJointClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

/-- The route estimate at one length, uniform over all choices of the actual
row range, width, packet, mutable memory and team at that length. -/
def CoreAt (α ξ : ℝ) (n : ℕ) : Prop :=
  ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → (f).teams=l.teams → f.link=TeamScales.link ξ (f).teams n →
      (f).literal ≤ literal α n → w≤count → count≤(f).processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*(f).processors*literal α n+exterior ξ (f).processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ (f).processors n+(l.teams+1)^3+l.count+(f).processors+1)

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)





end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenIntervalBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- Quantities consumed by the original report-directory traversal. All
bounds apply to the same word width, exponent and physical cell stride. -/
structure FrozenIntervalBudget (S : SiteSchedule e) (n r d T copies header link w exponent : ℕ)
    (p : SignedTaskArena.Parameters) : Prop where
  batch : 1 ≤ r
  short : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link
  word : 60*logWidth r n ≤ w
  gap : p.privateGap = n^2
  gadgets : 0<p.report.gadgets
  scale :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) p.report.countWidth
      p.report.gadgets mass (max (tableLimit e) (max 8 cap)) (signedMarkedLimit copies cap coeff mass)
      ((logWidth r n+1)^exponent)
  storage :
    let axes := Fintype.card (Cube D)
    let count := (epochCopies S)^T*GridHosts.tileCount axes d
    let size := seedDescriptionWidth n r axes d (header*logWidth r n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
    ∀ {cells : ℕ} (home : Fin count → Fin cells) (c : Fin cells) (g x : ℕ), g≤n^2 →
      x≤TeamScales.width n (1/5) → x+g+(∑ i, if home i=c then size else 0) ≤ 3*(r*n)^2+1

end Diagonal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)





variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)







variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)




end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPrivateFunding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- Simultaneous funding for each frozen task and each original sewn grid at length `n`. -/
def FrozenPrivateFundingAt (b : JointSchedule.{0} s (E+1) dlog Q A B j) (header n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs s.τ n
  let copies := TeamScales.width n s.α
  let w := b.physical.word n
  let link := b.physical.link n
  (∀ work (plan : SeedPlan S n r d T copies header work)
    (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
    ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
      (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
        (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
        (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
          cube.cubeID e z ≤ task.p.report.gadgets-1)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenCalendarWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))


local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)

local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

/-- The chosen physical scale and original named query are fixed even before
the finite field chart is supplied. Its slot count already uses the true
coefficient-reader input length of this batch. -/
noncomputable def SignedCalendarAt.frozenWitness :
    WiredWitness (tape₁) (Fin.last l) D axes (d₁) (order₁)
      (0 : ParseTable.State (Fin (l+1) × Bool) (size₁)) :=
  (cal.length.fixed_signed_query cube b axes (d₁) (pins₁) (order₁) (geo₁)).choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "blank₀" => (cal.blank chart reader chargeFit).choose

theorem signed_link_length : b.physical.link (l+1) = ℓ₁ := by
  have sizes := b.sizes (Nat.succ_pos l)
  rw [sizes.1]
  exact sizes.2.1

/-- One header-only wire layout on the actual processor link serves all
original histories of this reader. -/
noncomputable def SignedCalendarAt.frozenLayout : Routing.WireLayout (R₁+1) (r₁) (ℓ₁) :=
  (signed_link_length (b:=b) (l:=l)) ▸ (blank₀)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedFrozenRouting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP Filter Branch Crossing Cover Packing TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots RoutingISA
open GeometryAdvice GeometryAdviceRate _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k n : ℕ)

local notation "r" => stretch b.ρ n
local notation "R" => b.physical.teamsPred n
local notation "W" => b.physical.word n
local notation "ξ" => (s.τ:ℝ)/5
local notation "X" => exterior ξ r n
local notation "lim" => adv (adviceScale b.σ b.ρ n)
local notation "reserve" => SeedPlan.profileReserve r n
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) r n
local notation "T" => epochs s.τ n

local notation "symbols" => alphabet s.α n
local notation "cap" => declarationCap cube.pred symbols (blocksFor ((R+1)*X : ℕ)
  (cube.h*cube.b) (symbols^(cube.pred+1))) cube.b cube.h cube.width
local notation "entries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- At this batch the original sewn paths and the concrete located table use the same
per-link exterior budget. Table allocation precedes both the live placement and route rows. -/
structure LocatedFrozenRoutingAt : Prop where
  /-- Every history on a selected signed plan uses the calibrated crossing width. -/
  sewn : ∀ header work, ∀ plan : SeedPlan S n r (start-1) T (width n s.α) header work,
    ∃ count : (fan S)^T*width n s.α=R+1, plan.SewnWidths count (b.physical.link n) X (1/2)
  /-- The actual reserved table and the task built from its directory accept every ordered route table. -/
  table : ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let initial : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    let gates := (t.raw.reserve ceiling).size
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame (b.physical.link n)

variable {cube b φ q adv c k n}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedTableFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The before-and-route estimate on the chosen gate table at one admitted
length, before selecting its rows, declaration, chart or physical memory. -/
def LocatedTableFrontAt (degree fixed emitted H n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start (epochs s.τ n))
  let reserve := SeedPlan.profileReserve r n
  let windows := s.signedWindows degree (512*((cube.pred+1)+Tally.selectorWidth cube.pred cube.copies cube.h+1)) fixed emitted H n r
  ∀ (initial : StartupArena) (desc ceiling l size headerFactor tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling t.outputs w t.directories
    cells≤t.outputs → dir.entries≤t.outputs →
    ∀ pp lp, ∀ axis : ℕ, ∀ after : ℕ → ℕ, let rows := dir.directory pp lp
      let ar := task.cube
      let table := ar.table initial.frame (rows.length+ar.header.d.choose 2)
      let labels := LabelIndex.layout initial.frame after
      ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables → labels.deliveryCount=rows.length → labels.labels=ar.alphabet →
      2048*(exterior ((s.τ:ℝ)/5) r n+(teams+1+1)^3+table.count+r+1)≤windows.core ∧
        GeometryAdviceRate.ticks ceiling reserve t.outputs w w+beforeDirectory (teams+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis teams rows.length after ≤ windows.before

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedTableArgument
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit.TerminalCells

/-- The selected table pays the real installer's instruction count and all
argument and private-directory work of a native row image. These estimates
precede the choice of declaration, placement, local row data and pin. -/
def LocatedTableArgumentAt (n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  let ext := exterior ((s.τ:ℝ)/5) r n
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let coeff := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let budget := (s.chosenSignedWindows cube E n r).argumentsCalls
  ∀ (initial : StartupArena) (desc ceiling l size head tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size head initial dir reserve ceiling t.outputs w t.directories
    let ar := task.cube
    ∀ (p d live controls powers : ℕ),
      t.outputs=signedGridOutputCount ar.cables ar.cells dir.entries live controls (CellPacketGeometry.Total p d) →
      powers≤r →
      ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
        let labels := LabelIndex.layout frame after
        let groups := LocalRow.weightLayout ar frame axis
        let allocation := LocalRow.teamLayout ar teams
        ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables →
        labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
        fixed+argumentDirectory ar.cells dir.entries+
          32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups allocation+
          (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
          cellWork w (2^p+2^d) powers ext ≤ budget

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCalendarFrontRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Epoch Packing Diagonal.ExternalSew PackedHistoryCircuit.Normalized
open Filter TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator.ScheduleClock
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar Cover

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) {hm : 0 < m} {adv : ℕ → ℕ}

/-- The actual common-header width and the native path estimate for all readers of this batch. -/
def CalendarPrefixRatesAt (c charge n : ℕ) : Prop :=
  CoreAt scales.α ((scales.τ:ℝ)/5) n ∧
      ∀ {l : ℕ}, n=l+1 → ∀ {header C A₀ a B₀ b₀ J j coeff addr power cut factor : ℕ}
        (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
        {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
          (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
          (adv (adviceScale b.σ b.ρ (l+1))+6))
        (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge),
        ((cal.frozenLayout chart reader chargeFit).header:ℝ) ≤ stretch b.ρ (l+1)*((l+1:ℕ):ℝ)^(24/25:ℝ)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPacketAdmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admitBoundarySeed" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- The eligible header test on the one packet per attained history, with
the actual receiver and width of every delivered private or exterior field. -/
def AdmitsSignedPackets {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (count : (fan S)^T*copies=R+1)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  ∀ (lit : G.program.length+t = literal α n) (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admitBoundarySeed 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    let bounds := (calibrated G lit order pos W tag sites edges ports table words ready).choose
    let bottom : Admissible admitBoundarySeed 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (hd : 0 < BorderVNP.Cube.alphabet α n) (hp : (fieldSewParams G axes d).Valid)
      (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp state.rows.edge
      let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
      let list := NativeDemands.rows N cell edge port dir old live gap
      let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
      let packet := plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ
        calibrated lit hd hp number gap q
      ∀ select : BorderVNP.Cube.Packet cube.pred (BorderVNP.Cube.alphabet α n) packet.blocks →
          BorderVNP.Cube.Selector cube.pred cube.copies cube.h,
        BorderVNP.Cube.Physical.broadcastAllowed R (exterior ξ r n) packet.blocks cube.b cube.copies cube.h
          packet.label recv (fun i : Fin list.length => list[i.val].width) (BorderVNP.Cube.Physical.broadcast cube.b cube.width select)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open TeamScales Filter ExternalSew ParseBatch ParseBatchVerifier Prewire
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedSignedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q A B j)
    (header n : ℕ)

local notation "batch" => stretch b.ρ n
local notation "axes" => Fintype.card (Epoch.Cube D)
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) batch n
local notation "depth₀" => start-1
local notation "tileCount₀" => GridHosts.tileCount axes depth₀
local notation "tileBlock" => GridHosts.inputBlockWidth batch n axes depth₀
local notation "epochs₀" => epochs scales.τ n
local notation "copies₀" => width n scales.α
local notation "teams₀" => b.physical.teamsPred n
local notation "link₀" => b.physical.link n
local notation "word₀" => b.physical.word n
local notation "xi" => (scales.τ:ℝ)/5

/-- Public dimensions, source-storage ceilings and the two compatible
packet admissions on the same rounded signed grid, before any input pin. -/
structure LocatedSignedGridAt : Prop where
  /-- Reinsert the initial frozen-grid layer. -/
  depth_eq : depth₀+1 = start
  /-- The deck index enumerates precisely the initial sites. -/
  tiles_eq : tileCount₀ = CoverScale.sites (Epoch.Cube D) start
  /-- The replicated output teams fill the physical processor array. -/
  count : (fan S)^epochs₀*copies₀ = teams₀+1
  /-- Each input block has a physical address. -/
  block_pos : 0 < tileBlock
  /-- The unrounded input ports fit the chosen physical link. -/
  block_le : tileBlock ≤ link₀
  /-- At least one bit is available per public logarithm. -/
  log_pos : 1 ≤ logWidth batch n
  /-- Public word width is the phase-degree power used by the packet budget. -/
  word_eq : word₀ = (logWidth batch n)^(E+2)
  /-- The arithmetic link length agrees with the physical processor scale. -/
  link_eq : link₀ = TeamScales.link xi (teams₀+1) n
  /-- The final shape still contains a port of the initial grid. -/
  sites_pos : 0 < (boundaryShape S (depth₀+1) epochs₀).sites
  /-- The seed description and record fields fit the storage ceiling. -/
  geometricStorage : SeedStorage axes n batch depth₀ copies₀ epochs₀ (fan S) S.recordFactor header scales.α
  /-- The public seed program fits the same storage ceiling. -/
  programStorage : SeedStorage axes n batch depth₀ copies₀ epochs₀ (fan S) S.publicProgramFactor header scales.α
  /-- Original descriptor words, body capacities and the complete
  retransmitted literal volume fit the actual processor tail. -/
  literalRanges :
    let capacity := seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth n batch axes depth₀ (header*logWidth batch n) (BottomGridBank.bodyBudget capacity)
    let tail := literal scales.α n/2
    0<tail ∧ capacity≤n ∧ desc≤n ∧ desc≤tail ∧
      ((fan S)^epochs₀*tileCount₀)*desc≤(teams₀+1)*batch*tail
  /-- The native field, count vector and factor header fit on the actual
  paid/cube scalar numbering. The chosen hardware word extends the short
  chronology width in the packet input certificate. -/
  packetNumerals :
    let mass := S.publicProgramFactor^epochs₀*initialMass (D:=D) n batch depth₀ copies₀ header
    let birth := max 2 (max copies₀ (seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))))
    let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
    let scalar := max (15*mass) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (depth₀+1) epochs₀).sites +
      max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1
    let hooks := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∀ w ≥ 60*logWidth batch n,
      FrozenPacketNumerals G (fun z => cube.scalarNumber G (.inl z)) hooks (header*logWidth batch n) w scalar mass

  /-- The same label rows admit the boundary packets for this physical team count. -/
  packets : ∀ work, ∀ plan : SeedPlan S n batch depth₀ epochs₀ copies₀ header work,
    ∃ labels : plan.SignedLabelRows count link₀ (cube.pred+1) scales.α xi,
      plan.AdmitsSignedPackets cube scales.α xi count labels

  /-- The actual sewn private grid bounds every cell's supplied words. -/
  cellLoads : ∀ work, ∀ plan : SeedPlan S n batch depth₀ epochs₀ copies₀ header work,
    plan.SewnCellLoads count link₀
  /-- The real per-cell stride includes the original descriptors, supplied
  words, report gap and the final one-word sentinel. -/
  placementSpan :
    let bytes := seedDescriptionWidth n batch axes depth₀ (header*logWidth batch n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))))
    ∀ gap supplied, gap≤n^2 → supplied≤TeamScales.width n (1/5:ℝ) →
      supplied+gap+((fan S)^epochs₀*tileCount₀)*bytes≤3*(batch*n)^2+1

  /-- Each actual processor has a distinct slot among the initial grid tiles. -/
  processors_le_tiles : batch≤tileCount₀
  /-- The enlarged phase degree gives enough room for every actual report
  source, counted with the selected grid depth and copy multiplicity. -/
  issuedReportScale : E+2 ≤ deg → GridReportScaleAt cube b header n
  /-- The numbered grammar labels of this very batch fit its physical word. -/
  labelFit : Branch.pairedTableParameters n (stretch b.σ n) ≤ 2^word₀

variable {cube b header n}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenExecutionRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover ExternalSew PackedHistoryCircuit.Normalized SelectedSchedule VPVNP TeamScales
open Packing.DeckGrid Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Packing TeamContraction.ProcessorSlots
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k header : ℕ) {hm : 0 < m}

local notation3 (prettyPrint := false) "slots₁" => (CubeConstants.install (cube.cubeID G)).slots
local notation3 (prettyPrint := false) "arguments₁" =>
  Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "finish₁" =>
  ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width arguments₁
local notation3 (prettyPrint := false) "reader₁" =>
  Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

/-- The same length serves the original signed grid, the two marked sort
banks, the actual argument construction and every charged residue reader. -/
structure FrozenExecutionAt (n : ℕ) : Prop where
  grid : LocatedSignedGridAt cube b header n
  front : LocatedTableFrontAt cube b (E+2) slots₁ finish₁ reader₁ n
  routing : LocatedFrozenRoutingAt cube b φ q adv c k n
  arguments : LocatedTableArgumentAt cube b n
  startup : CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c k n
  post : CalendarPostRateAt cube b φ q adv c k n
  dictionary : CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n)
  funding : FrozenPrivateFundingAt cube b header n
  scanner : ∀ l size (initial : StartupArena) (dir : Directory.Layout)
        (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      task.p.siteWidth ≤ b.physical.word n ∧ task.p.siteWidth + task.p.bodyCap < 2^b.physical.word n

  bundleSortRoom : let r := stretch b.ρ n
      let T := epochs scales.τ n
      let d := CoverScale.initialDepth (Epoch.Cube D) r n-1
      let axes := Fintype.card (Epoch.Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n scales.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w

end Diagonal

end BorderVNP
end Computability
end OAI

end


