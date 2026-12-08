-- Prove2me | Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
-- name    : BorderCalendar433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:05:22.058478+00:00
-- url     : https://prove2.me/theorems/1e405cd7-011f-5a40-8109-698d98dc94e4
-- title:
--   Routing data for frozen source tables
-- statement:
--   The data describe physical contractions, routing images and signed public preparation from numbered sources. They also specify the matching conditions for coupled circuit and tape inputs. Adapted from OpenAI under Apache 2.0 to Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/RoutingISASignedPrepPublic.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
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
-- OAI.Computability.BorderVNP.CoverDeckProductRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

theorem block_value (q l : ℕ) (i j : Fin q) (w : List (gamma 1)) :
    ((w.map (fun s => productStep q l (j,s))).prod) i =
      if i = j then (w.prod : Deck l) else 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, productStep, ih]
    by_cases h : i = j <;> simp [h]

theorem blocks_value (q l : ℕ) (ws : Fin q → List (gamma 1))
    (factors : List (Fin q)) (hd : factors.Nodup) (i : Fin q) :
    (((factors.flatMap fun j => (ws j).map fun s => (j,s)).map (productStep q l)).prod) i =
      if i ∈ factors then ((ws i).prod : Deck l) else 1 := by
  induction factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, Pi.mul_apply,
      List.map_map,Function.comp_def, block_value, ih hd.of_cons]
    by_cases h : i = j
    · subst i
      simp [(List.nodup_cons.mp hd).1]
    · simp [h]

/-- In the product of `q` covers at level `d+2`, a path of at most
`q*(1+3*d³)` fixed one-coordinate generators joins any two tiles. -/
theorem product_deck_diameter (q d : ℕ) (start target : Fin q → Deck (d+2)) :
    ∃ w : List (Fin q × gamma 1), (∀ s ∈ w, s.2.val ∈ routingGenerators) ∧
      w.length ≤ q*(1+3*d^3) ∧ start * (w.map (productStep q (d+2))).prod = target := by
  classical
  choose ws hgen hlen hprod using (fun i => deck_diameter d (start i) (target i))
  let factors := (Finset.univ : Finset (Fin q)).toList
  refine ⟨factors.flatMap (fun j => (ws j).map fun s => (j,s)), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
    exact hgen _ _ hs
  · rw [List.length_flatMap]
    simp only [List.length_map]
    have hh := List.sum_le_sum (l := factors) (g := Function.const _ (1+3*d^3))
      (fun i _ => hlen i)
    simpa only [List.map_const,List.sum_replicate,factors,Finset.length_toList,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using hh
  · funext i
    rw [Pi.mul_apply, blocks_value q (d+2) ws factors Finset.univ.nodup_toList]
    simpa [factors] using hprod i

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGreedy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The result of the scan has value no greater than any other index. -/
theorem firstMinimum_le {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β)
    (i : Fin (n+1)) : f (firstMinimum f) ≤ f i := by
  cases h : (List.finRange (n+1)).argmin f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp h] at hm
    contradiction
  | some j =>
    simpa only [firstMinimum,h,Option.getD_some] using
      List.le_of_mem_argmin (List.mem_finRange i) (show j ∈ (List.finRange (n+1)).argmin f from h)

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

/-- Conditional mean of an arbitrary score, given the current fixed labels. -/
noncomputable def conditioned (f : (C → L) → ℝ) (s : Finset C) (x : C → L) : ℝ :=
  𝔼 y, f (fill s x y)

def coordinateSwap (c : C) : L × (C → L) ≃ (C → L) × L where
  toFun p := (Function.update p.2 c p.1,p.2 c)
  invFun p := (p.1 c,Function.update p.1 c p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product univ univ f

/-- Averaging the possible values for one fresh cell recovers the parent score. -/
theorem conditioned_insert (f : (C → L) → ℝ) (s : Finset C) (x : C → L) {c : C}
    (hc : c ∉ s) : (𝔼 v, conditioned f (insert c s) (Function.update x c v)) =
      conditioned f s x := by
  let g (p : L × (C → L)) := f (fill (insert c s) (Function.update x c p.1) p.2)
  let h (p : (C → L) × L) := f (fill s x p.1)
  have same (p : L × (C → L)) : g p = h (coordinateSwap c p) := by
    apply congrArg f; funext j
    by_cases hj : j = c
    · subst j; simp [fill,coordinateSwap,hc]
    · simp [fill,coordinateSwap,hj]
  calc
    _ = 𝔼 p, g p := (mean_product g).symm
    _ = 𝔼 p, h p := Fintype.expect_equiv (coordinateSwap c) g h same
    _ = _ := by rw [mean_product]; simp only [h,Fintype.expect_const,conditioned]

/-- Fix labels in the supplied cell order, each time using the first minimizing symbol. -/
noncomputable def chooseLabels {z : ℕ} (f : (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x =>
    if c ∈ s then chooseLabels f cs s x else
      let score v := conditioned f (insert c s) (Function.update x c v)
      chooseLabels f cs (insert c s) (Function.update x c (firstMinimum score))

end Balancing
end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSparseRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype E] [DecidableEq E]

omit [Nonempty L] in
/-- An unaffected descriptor keeps its exact pinned chance during a trial assignment. -/
theorem pinnedChance_unchanged (p : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites) (v : L) :
    pinnedChance p (insert c s) (Function.update x c v) = pinnedChance p s x := by
  have hsites : p.sites ∩ insert c s = p.sites ∩ s := by ext; simp; grind
  have condition : (∀ i ∈ p.sites ∩ s, Function.update x c v i = p.value i) ↔
      ∀ i ∈ p.sites ∩ s, x i = p.value i := by
    have eq (i : C) (hi : i ∈ p.sites ∩ s) : Function.update x c v i = x i :=
      Function.update_of_ne (show i ≠ c from fun h ↦ hc (h ▸ (mem_inter.mp hi).1)) _ _
    exact ⟨fun h i hi ↦ (eq i hi).symm.trans (h i hi), fun h i hi ↦ (eq i hi).trans (h i hi)⟩
  simp only [pinnedChance,hsites,condition,Finset.sdiff_insert_of_notMem hc]

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] {z : ℕ}

/-- Scalar product on the list of cable and delivery bins. -/
def dot (x y : J → ℝ) : ℝ := ∑ j, x j * y j

/-- Squared distance of the conditional mean vector from its initial value. -/
def energy (x target : J → ℝ) : ℝ := ∑ j, (x j - target j)^2

/-- The vector of actual conditional means of the load in each bin. -/
noncomputable def mean (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) : J → ℝ := fun j => conditioned (load j) s x

/-- Full candidate score. Subtracting the contribution of unaffected rows preserves its
least minimizer and gives the incident-row implementation. -/
noncomputable def trial (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℝ :=
  dot (mean load s x) (mean load (insert c s) (Function.update x c v))

/-- Process cells in public order, choosing the first minimizing label at every fresh cell. -/
noncomputable def follow (load : J → (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x => if c ∈ s then follow load cs s x else
    follow load cs (insert c s) (Function.update x c (firstMinimum (trial load s x c)))

theorem dot_expected (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (hc : c ∉ s) :
    (𝔼 v, trial load s x c v) = dot (mean load s x) (mean load s x) := by
  unfold trial dot mean
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_expect, conditioned_insert _ _ _ hc]

/-- Choosing the minimum guarantees a nonpositive scalar product of the mean change with
the old loads, since averaging the candidate means gives back the old means. -/
theorem trial_le_self (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) : trial load s x c (firstMinimum (trial load s x c)) ≤
      dot (mean load s x) (mean load s x) := by
  rw [← dot_expected load s x c hc]
  exact Finset.le_expect Finset.univ_nonempty fun v _ => firstMinimum_le _ v

/-- The exact algebraic change of squared distance. -/
theorem energy_change (x y target : J → ℝ) :
    energy y target = energy x target + 2*(dot x y-dot x x) -
      2*(dot target y-dot target x) + ∑ j, (y j-x j)^2 := by
  unfold energy dot
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

/-- The candidate update increases the squared error by at most the sum of squared
per-bin incidence bounds, including when a neighboring endpoint was already fixed. -/
theorem energy_step (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) (target bound : J → ℝ)
    (conserve : ∀ v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound j) :
    let next := mean load (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
    energy next target ≤ energy (mean load s x) target + ∑ j, (bound j)^2 := by
  intro next
  have hmin := trial_le_self load s x c hc
  change dot (mean load s x) next ≤ dot (mean load s x) (mean load s x) at hmin
  have htarget := conserve (firstMinimum (trial load s x c))
  change dot target next = _ at htarget
  have hsq : (∑ j, (next j-mean load s x j)^2) ≤ ∑ j, (bound j)^2 := by
    apply sum_le_sum
    intro j _
    have h := jump (firstMinimum (trial load s x c)) j
    change |next j-mean load s x j| ≤ bound j at h
    nlinarith only [sq_abs (next j-mean load s x j), mul_self_le_mul_self (abs_nonneg _) h]
  rw [energy_change (mean load s x) next target, htarget]
  linarith

/-- Accumulate the charges for each visited cell. Repeated names are skipped. -/
theorem follow_le (load : J → (C → Fin (z+1)) → ℝ) (cs : List C) (s : Finset C)
    (x : C → Fin (z+1)) (target : J → ℝ) (bound : C → J → ℝ)
    (conserve : ∀ s x c v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ s x c v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound c j) :
    energy (mean load (cs.toFinset ∪ s) (follow load cs s x)) target ≤
      energy (mean load s x) target + (cs.map (fun c => ∑ j, (bound c j)^2)).sum := by
  induction cs generalizing s x with
  | nil => simp [follow]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      rw [he, follow, ite_eq_left hc, List.map_cons, List.sum_cons]
      have hn : 0 ≤ ∑ j, (bound c j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith only [ih s x, hn]
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [he, follow, ite_eq_right hc, List.map_cons, List.sum_cons]
      have h₁ := energy_step load s x c hc target (bound c) (conserve s x c) (jump s x c)
      have h₂ := ih (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
      dsimp only at h₁
      linarith

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanLoads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Ordered cable bins and single-symbol data-delivery bins. -/
abbrev Bins (z : ℕ) := (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1)

/-- Load functions for the two kinds of bins, on individual cable bits and data bits. -/
def loads (src dst : E → C) (recv : A → C) : Bins z → (C → Fin (z+1)) → ℝ
  | .inl (u,v) => Balancing.load (cable src dst u v)
  | .inr u => Balancing.load (datum recv u)

/-- Uniform target in each bin, before the first cell is pinned. -/
noncomputable def target (E A : Type*) [Fintype E] [Fintype A] (z : ℕ) : Bins z → ℝ
  | .inl _ => Fintype.card E/(z+1 : ℝ)^2
  | .inr _ => Fintype.card A/(z+1 : ℝ)

/-- Width of the cables or deliveries incident to the current cell. -/
def limits (src dst : E → C) (recv : A → C) (c : C) : Bins z → ℝ
  | .inl _ => (univ.filter (fun e => c ∈ ({src e,dst e} : Finset C))).card
  | .inr _ => (univ.filter (fun a => c = recv a)).card

omit [Fintype E] in
/-- A cable between distinct cells contributes precisely to the bin of the ordered pair of
its endpoint labels, also when those labels coincide. -/
theorem cable_hit {L : Type*} [DecidableEq L] (src dst : E → C) (h : ∀ e, src e ≠ dst e)
    (x : C → L) (e : E) (u v : L) :
    hit (cable src dst u v e) x = if (x (src e),x (dst e)) = (u,v) then 1 else 0 := by
  simp [hit,cable,(h e).symm, Prod.ext_iff]

omit [Fintype A] in
/-- A delivery contributes once, in the bin of its receiving cell. -/
theorem datum_hit {L : Type*} [DecidableEq L] (recv : A → C) (x : C → L) (a : A) (u : L) :
    hit (datum recv u a) x = if x (recv a) = u then 1 else 0 := by simp [hit,datum]

theorem totals (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) :
    (∑ j : Fin (z+1) × Fin (z+1), loads src dst recv (.inl j) x) = Fintype.card E ∧
    (∑ j : Fin (z+1), loads src dst recv (.inr j) x) = Fintype.card A := by
  constructor
  · change (∑ j : Fin (z+1) × Fin (z+1), ∑ e, hit (cable src dst j.1 j.2 e) x) = _
    rw [sum_comm]
    simp [cable_hit src dst h]
  · change (∑ j : Fin (z+1), ∑ a, hit (datum recv j a) x) = _
    rw [sum_comm]
    simp [datum_hit]

theorem constant_target (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) : dot (target E A z) (fun j => loads src dst recv j x) =
      (Fintype.card E/(z+1 : ℝ)^2) * Fintype.card E + (Fintype.card A/(z+1 : ℝ))* Fintype.card A := by
  obtain ⟨he, ha⟩ := totals src dst recv h x
  rw [dot,Fintype.sum_sum_type]
  dsimp only [target]
  rw [← mul_sum, ← mul_sum, he, ha]

/-- The scalar product with the uniform target stays constant under every pinning,
because each cable still has one ordered label pair and each datum one receiving label. -/
theorem conserve (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    dot (target E A z) (mean (loads src dst recv) (insert c s) (Function.update x c v)) =
      dot (target E A z) (mean (loads src dst recv) s x) := by
  have fixed (s : Finset C) (x : C → Fin (z+1)) : dot (target E A z) (mean (loads src dst recv) s x) =
      (Fintype.card E/(z+1 : ℝ)^2)*Fintype.card E+(Fintype.card A/(z+1 : ℝ))*Fintype.card A := by
    unfold dot mean conditioned
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    change (𝔼 y, dot (target E A z) (fun j => loads src dst recv j (fill s x y))) = _
    simp_rw [constant_target src dst recv h]
    exact Fintype.expect_const _
  rw [fixed, fixed]

theorem prob_bound {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (p : Pattern C L) (s : Finset C)
    (x : C → L) : 0 ≤ pinnedChance p s x ∧ pinnedChance p s x ≤ 1 := by
  have hz : 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hzinv : (Fintype.card L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  unfold pinnedChance
  split
  · exact ⟨by positivity, pow_le_one₀ (by positivity) hzinv⟩
  · norm_num

theorem mean_count {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {I : Type*} [Fintype I]
    (p : I → Pattern C L) (s : Finset C) (x : C → L) :
    conditioned (Balancing.load p) s x = ∑ i, pinnedChance (p i) s x := by
  unfold conditioned Balancing.load
  rw [Finset.expect_sum_comm]; simp_rw [expect_pinned_hit]

theorem jump_count {I : Type*} [Fintype I] (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    |conditioned (Balancing.load p) (insert c s) (Function.update x c v) -
      conditioned (Balancing.load p) s x| ≤ (univ.filter fun i => c ∈ (p i).sites).card := by
  classical
  rw [mean_count,mean_count,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : c ∈ (p i).sites
  · simp only [hc,ite_true,Nat.cast_one]
    have h₁ := prob_bound (p i) (insert c s) (Function.update x c v)
    have h₂ := prob_bound (p i) s x
    rw [abs_le]; constructor <;> linarith
  · simp [hc,pinnedChance_unchanged (p i) s x c hc v]

/-- Fixing one cell changes a bin by at most the total incident width. Other cells'
already pinned labels are arbitrary. -/
theorem mean_jump (src dst : E → C) (recv : A → C) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (v : Fin (z+1)) (j : Bins z) :
    |mean (loads src dst recv) (insert c s) (Function.update x c v) j -
      mean (loads src dst recv) s x j| ≤ limits src dst recv c j := by
  cases j with
  | inl j => exact jump_count (cable src dst j.1 j.2) s x c v
  | inr j => simpa [mean, loads, limits, datum] using jump_count (datum recv j) s x c v

/-- With no pinned cells, the mean vector is the uniform target, also for equal-label bins. -/
theorem mean_empty (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e) (x : C → Fin (z+1)) :
    mean (loads src dst recv) ∅ x = target E A z := by
  funext j
  cases j with
  | inl p =>
    change conditioned (Balancing.load (cable src dst p.1 p.2)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,cable,target,Finset.card_pair (h _),div_eq_mul_inv,inv_pow]
  | inr u =>
    change conditioned (Balancing.load (datum recv u)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,datum,target,div_eq_mul_inv]

/-- With every cell pinned the cached mean is exactly the actual bit load. -/
theorem mean_univ (src dst : E → C) (recv : A → C) (x : C → Fin (z+1)) :
    mean (loads src dst recv) univ x = fun j => loads src dst recv j x := by
  funext j
  have hf (y : C → Fin (z+1)) : fill univ x y = x := by funext c; simp [fill]
  simp [mean,conditioned,hf]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInitialLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

/-- The number of vertices at any initial site, with both public block widths rounded up. -/
theorem initial_occupancy {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) (s : Fin sites) :
    (univ.filter fun v => (initialAddress hs leaves other v).1 = s).card ≤
      blockWidth leaves sites + blockWidth other sites := by
  let e := initialAddress hs leaves other
  let slot (v : {v // (e v).1 = s}) := (e v.val).2
  have hinj : Function.Injective slot := by
    intro i j h
    exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) h))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot hinj

theorem placed_endpoints_le {G V W : Type*} [DecidableEq G] [DecidableEq V] [Fintype V] [Fintype W]
    (place : V → G) (endpt : W → V) {occupancy degree : ℕ} (g : G)
    (ho : (univ.filter fun v => place v = g).card ≤ occupancy)
    (hd : ∀ v, (univ.filter fun e => endpt e = v).card ≤ degree) :
    (univ.filter fun e => place (endpt e) = g).card ≤ degree * occupancy := by
  classical
  let atSite := univ.filter fun v => place v = g
  calc
    _ = ∑ v ∈ atSite, (univ.filter fun e => endpt e = v).card := by
      simpa [atSite] using (sum_card_fiberwise_eq_card_filter univ atSite endpt).symm
    _ ≤ ∑ _ ∈ atSite, degree := sum_le_sum (fun v _ => hd v)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left degree ho

/-- The private routes for a degree-three bit network can all be chosen after the public leaf
and internal-vertex layout has been fixed. The bound depends only on the numbers of vertices,
sites and path length, independently of the contents of the local tables. -/
theorem exists_initial_routing {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]
    (order : Fin (Fintype.card G) ≃ G) {leaves other h : ℕ} (path : G → Finset G)
    (left right : W → Fin leaves ⊕ Fin other)
    (degree : ∀ v, (univ.filter fun w => left w = v).card +
      (univ.filter fun w => right w = v).card ≤ 3)
    (hpath : ∀ g, (path g).card ≤ h) :
    let place := fun v => order ((initialAddress (Fintype.card_pos (α := G)) leaves other v).1)
    let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
    ∃ middle : W → G, ∀ s : G,
      (∑ w : W, (routeVisit path (place ∘ left) (place ∘ right) w s (middle w) : ℝ)) ≤
        8 * (3 * m : ℕ) * h + Real.log (Fintype.card G) := by
  classical
  let a := initialAddress (Fintype.card_pos (α := G)) leaves other
  let place := fun v => order (a v).1
  let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
  have ho (g : G) : (univ.filter fun v => place v = g).card ≤ m := by
    simp only [place, ← Equiv.eq_symm_apply]
    exact initial_occupancy (Fintype.card_pos (α := G)) leaves other _
  have hl (g : G) := placed_endpoints_le (degree := 3) place left g (ho g)
    (fun v => by have := degree v; omega)
  have hr (g : G) := placed_endpoints_le (degree := 3) place right g (ho g)
    (fun v => by have := degree v; omega)
  exact exists_low_congestion_routes path (place ∘ left) (place ∘ right) (3 * m) h hl hr hpath

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {V H R : Type*} {n m : ℕ}

variable [Fintype V] [Fintype H]

omit [Fintype V] [Fintype H] in
/-- Each tree uses one label per terminal leaf and one per binary internal vertex. -/
theorem universalGrammar_weight_isHomogeneous (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((universalGrammar V H n).weight d h p).IsHomogeneous (2 * d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [weight_leaf]
        exact isHomogeneous_X ℤ (.inl (h, v) : GrammarLabel V H n)
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [weight_node]
        have hl := ih (leftDegree d b) (leftDegree_lt d b) i l
        have hr := ih (rightDegree d b) (rightDegree_lt d b) j r
        have hb := isHomogeneous_X ℤ (.inr ⟨d, h, b, i, j⟩ : GrammarLabel V H n)
        convert (hb.mul hl).mul hr using 1
        · rfl
        · have := split_degrees d b
          change 2 * d.val + 1 = _
          omega

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseQuery
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial
variable {V R H : Type*} {n m : ℕ} [CommSemiring R]

/-- A list of terminals contributes one copy of each listed variable. -/
theorem list_prod_X_eq_monomial (l : List V) :
    (l.map (X (R := R))).prod =
      monomial ((l.map (fun v ↦ Finsupp.single v 1)).sum) 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, X, MvPolynomial.monomial_mul, one_mul]

theorem terminalExponents_eq_multiset [DecidableEq V] (l : List V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = (l : Multiset V).toFinsupp := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Multiset.toFinsupp_singleton, ← map_add]
    rfl

/-- The terminal exponent vector matches the queried monomial exactly when the two
words have the same multiset of variables. -/
theorem terminalExponents_eq_query_iff (l : List V) (q : Fin m → V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = ∑ i, Finsupp.single (q i) 1 ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  classical
  have he : ∑ i, Finsupp.single (q i) 1 =
      ((List.ofFn q).map (fun v ↦ Finsupp.single v (1 : ℕ))).sum := by
    simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [he]
  rw [terminalExponents_eq_multiset, terminalExponents_eq_multiset]
  exact Multiset.toFinsupp.injective.eq_iff

variable [Fintype V] [Fintype H]
open scoped Classical

/-- Extract the coefficient by comparing multisets of terminal variables. -/
theorem coeff_eval_query_multiset (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves : Multiset V) = (List.ofFn q : Multiset V) then G.weight d h p else 0 := by
  rw [G.eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [list_prod_X_eq_monomial, C_mul_monomial, coeff_monomial]
  simp [terminalExponents_eq_query_iff]

/-- For an injective query this coefficient counts one weight for each parse and each
bijective, label-preserving assignment of its leaves to the queried positions. -/
theorem coeff_eval_query_bijections (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) (hq : Function.Injective q) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val, ∑ _ : LeafBijection p.leaves q, G.weight d h p := by
  rw [G.coeff_eval_query_multiset]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let := LeafBijection.subsingleton_of_injective p.leaves hq
  by_cases hmatch : (p.leaves : Multiset V) = (List.ofFn q : Multiset V)
  · obtain ⟨e⟩ := (LeafBijection.nonempty_iff _ _).mpr hmatch
    let : Unique (LeafBijection p.leaves q) := ⟨⟨e⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp [hmatch]
  · have : IsEmpty (LeafBijection p.leaves q) :=
      not_nonempty_iff.mp (fun he ↦ hmatch ((LeafBijection.nonempty_iff _ _).mp he))
    simp [hmatch]

/-- The query of (8.1) pairs the position index with the requested bit.
Distinct first coordinates make the query injective over every coefficient semiring. -/
theorem coeff_eval_paired_bijections (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    (G.eval d h).coeff (pairedExponent x) =
      ∑ p : OrderedParse (Fin m × Bool) H d.val,
        ∑ _ : LeafBijection p.leaves (fun i ↦ (i, x i)), G.weight d h p := by
  refine (G.coeff_eval_query_bijections d h (fun i ↦ (i, x i)) fun _ _ e ↦
    congrArg Prod.fst e).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseHistogram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {V H : Type*} {n m : ℕ}

/-- Every occurrence contributes its own label, and multiplication adds the occurrences. -/
theorem universalGrammar_weight_eq_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (universalGrammar V H n).weight d h p = monomial (histogram d h p) (1 : ℤ) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [histogram, weight_leaf]
        rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [histogram, weight_node,
          ih (leftDegree d b) (leftDegree_lt d b) i l,
          ih (rightDegree d b) (rightDegree_lt d b) j r]
        simp [universalGrammar, X, d]

/-- A parse with `d.val + 1` leaves uses `d.val` internal labels and one terminal label per leaf. -/
theorem histogram_degree (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (histogram d h p).degree = 2 * d.val + 1 := by
  classical
  have hom := universalGrammar_weight_isHomogeneous d h p
  rw [universalGrammar_weight_eq_histogram] at hom
  apply (hom.degree_eq_sum_deg_support (s := histogram d h p) ?_).symm
  simp

theorem histogram_sum [Fintype V] [Fintype H] (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ∑ label, histogram d h p label = 2 * d.val + 1 := by
  rw [← Finsupp.degree_eq_sum, histogram_degree]

/-- One of the choices counted in the coefficient query, retaining the ordered tree
and its bijective assignment to the paired bit positions. -/
abbrev ParseChoice (H : Type*) (d : Fin n) (x : Fin m → Bool) :=
  Σ p : OrderedParse (Fin m × Bool) H d.val, LeafBijection p.leaves (fun i => (i, x i))

/-- The query polynomial `Bₓ` is the integer sum of the histogram monomials of its parses. -/
theorem labelQuery_eq_sum_histogram [Fintype H] (d : Fin n) (h : H) (x : Fin m → Bool) :
    labelQuery d h x = ∑ a : ParseChoice H d x, monomial (histogram d h a.1) 1 := by
  rw [labelQuery, coeff_eval_paired_bijections, Fintype.sum_sigma]
  simp_rw [universalGrammar_weight_eq_histogram]

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

set_option maxHeartbeats 1200000 in
/-- For every arbitrary input leaf tuple, the sum on the actual dependent
profile histories gives its full independent tensor product. -/
theorem tensor_histories (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (x : Ports (width bits k n)) :
    (parallelLeaves (pack 0) n a).tensor x =
      ∑ q, (pack n ((S.layer n).state ((S.histories n hn a).term q))).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (pack 0 a).tensor x)).symm
  | succ n ih =>
    let H := fun i : Fin k => S.histories n (by omega) (a i)
    let z := fun (i : Fin k) (t : (H i).Index) => (S.layer n).state ((H i).term t)
    refine (Network.parallel_value (fun i => (parallelLeaves (pack 0) n (a i)).layout)
      (fun i => (parallelLeaves (pack 0) n (a i)).table) x).trans ?_
    trans ∏ i : Fin k, ∑ h : (H i).Index, (pack n (z i h)).tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (a i) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ i, (H i).Index, (S.choose n (by omega) (fun i => z i (c i))).Index,
      (pack (n+1) ((S.choose n (by omega) (fun i => z i (y.1 i))).term y.2)).tensor x
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (pack n (z i (c i))).layout)
      (fun i => (pack n (z i (c i))).table) x).symm.trans (exact n (by omega) (fun i => z i (c i)) x)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP (Ref)
open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ}

variable {R : Type*} [CommSemiring R]

/-- A particular truth assignment before splitting variables across their occurrences. -/
def assignment (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    X ⊕ Hidden W s → Bool := Sum.elim x (Sum.elim w (Sum.elim v k))

theorem read_wire {k : ℕ} (emb : Fin k → Fin s) (r : Ref Bool (X ⊕ W) k)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    assignment x w v id (wire emb r) = r.read id (Sum.elim x w) (v ∘ emb) := by
  cases r with
  | var a => cases a <;> rfl
  | gate i => rfl
  | const b => rfl

theorem check_gate (i : Fin s) (g : Gate (X ⊕ W) i.val)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    gateOk g (assignment x w v id ∘ gateArgs i g) =
      decide (g.eval (Sum.elim x w) (BooleanRows.before v i) = v i) := by
  cases g with
  | and a b =>
    change ((assignment x w v id (wire (earlier i) a) &&
      assignment x w v id (wire (earlier i) b)) == v i) = _
    rw [read_wire, read_wire]
    rfl
  | not a =>
    change ((!assignment x w v id (wire (earlier i) a)) == v i) = _
    rw [read_wire]
    rfl

/-- Multiplying all local factors enforces the Boolean transcript and its accepted output. -/
theorem factors_eq [Fintype J] (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
      if k = id then if v = c.program.run (Sum.elim x w) then
        (if c.eval (Sum.elim x w) then 1 else 0) * ∏ j, weight j (w (weighted j))
      else 0 else 0 := by
  classical
  let test (i : Fin s) := gateOk (BooleanRows.row c.program i)
    (assignment x w v k ∘ gateArgs i (BooleanRows.row c.program i))
  have expand :
      (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
        (∏ i : Fin s, (if test i then 1 else 0 : R)) *
        ((∏ b : Bool, (if k b = b then 1 else 0 : R)) *
        ((if assignment x w v k (wire id c.output) then 1 else 0) *
          ∏ j, weight j (w (weighted j)))) := by
    simp only [test, Fintype.prod_sum_type, Fintype.prod_unique, factor, args,
      Function.comp_apply, assignment, Sum.elim_inl, Sum.elim_inr]
    rfl
  have constCheck : (∏ b : Bool, (if k b = b then 1 else 0 : R)) =
      if k = id then 1 else 0 := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => funext h, fun h b => congrFun h b⟩
  rw [expand, constCheck]
  by_cases hk : k = id
  · subst k
    have good : (∀ i, test i = true) ↔ v = c.program.run (Sum.elim x w) := by
      simpa only [test, check_gate, decide_eq_true_eq] using
        (BooleanRows.rows_iff c.program (Sum.elim x w) v)
    simp only [Fintype.prod_boole, good]
    by_cases hv : v = c.program.run (Sum.elim x w)
    · subst v
      have out : assignment x w (c.program.run (Sum.elim x w)) id (wire id c.output) =
          c.eval (Sum.elim x w) := read_wire id c.output x w _
      simp [out]
    · simp [hv]
  · simp [hk]

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]

theorem sum_split {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_split_with {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    [Fintype (α ⊕ β → Bool)] [Fintype (α → Bool)] [Fintype (β → Bool)]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  convert (sum_split f) using 1
  · apply Finset.sum_congr (Finset.ext fun z => by simp)
    intros; rfl
  · apply Finset.sum_congr (Finset.ext fun a => by simp)
    intro a _
    apply Finset.sum_congr (Finset.ext fun b => by simp)
    intros; rfl

variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Each accepted original guess contributes its product of unary weights. -/
theorem value_eq {R : Type*} [CommSemiring R] (weight : J → Bool → R) (x : X → Bool) :
    (layout c weighted).network.value ((layout c weighted).tables (factor c weight))
        (fun i _ => x i) =
      ∑ w : W → Bool, if c.eval (Sum.elim x w) then ∏ j, weight j (w (weighted j)) else 0 := by
  refine ((layout c weighted).network_value (factor c weight) x).trans ?_
  trans ∑ h : Hidden W s → Bool, ∏ t, factor c weight t (Sum.elim x h ∘ args c weighted t)
  · unfold Layout.contract
    apply Finset.sum_congr (Finset.ext fun h => by simp)
    intro h _
    apply Finset.prod_congr (Finset.ext fun t => by simp)
    intro t _
    rfl
  let contribution (h : Hidden W s → Bool) := ∏ t, factor c weight t
    (Sum.elim x h ∘ args c weighted t)
  refine (sum_split_with (α := W) (β := Fin s ⊕ Bool) contribution).trans ?_
  apply Finset.sum_congr (Finset.ext fun w => by simp)
  intro w _
  refine (sum_split_with (α := Fin s) (β := Bool) (fun h => contribution (Sum.elim w h))).trans ?_
  change (∑ v : Fin s → Bool, ∑ k : Bool → Bool, ∏ t, factor c weight t
    (assignment x w v k ∘ args c weighted t)) = _
  simp only [factors_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split <;> simp_all

/-- All vertices in the physical network have at most three incident endpoints. -/
theorem degree_bound (v : (layout c weighted).Site) :
    (Finset.univ.filter (fun e : (layout c weighted).Endpoint =>
      (layout c weighted).incident e = v)).card ≤ 3 := by
  have ht (t : Tests J s) : (layout c weighted).arity t ≤ 3 := by
    rcases t with i | t
    · exact le_rfl
    · exact Nat.le_add_right 1 2
  convert (layout c weighted).degree_le_three ht v using 2
  ext e
  simp

/-- Vertices, wires and external pins together have linear size. -/
theorem volume_bound :
    Fintype.card (layout c weighted).Site + Fintype.card (layout c weighted).Edge + Fintype.card X ≤
      20 * (Fintype.card X + Fintype.card W + Fintype.card J + s + 1) := by
  rw [Layout.volume_eq, Layout.uses_eq]
  change Fintype.card (Tests J s) + 3 * (∑ t : Tests J s, arity t) +
    3 * Fintype.card (X ⊕ Hidden W s) + Fintype.card X ≤ _
  simp [Tests, Hidden, arity, Fintype.sum_sum_type]
  omega

omit [Fintype X] [Fintype W] [Fintype J] in
/-- Every original table except the specified unary weight tables has Boolean entries. -/
theorem factor_zero_one {R : Type*} [CommSemiring R] (weight : J → Bool → R) (t : Tests J s)
    (h : ∀ j : J, t ≠ .inr (.inr (.inr j))) (z : Fin (arity t) → Bool) :
    factor c weight t z = 0 ∨ factor c weight t z = 1 := by
  rcases t with i | (b | (u | j))
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · exact (h j rfl).elim

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]
variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Every wire carries a single bit and every physical site has degree at most three. -/
theorem trivalent : (layout c weighted).network.Trivalent := by
  refine ⟨fun _ => rfl, fun v => ?_⟩
  unfold Crossing.Network.bitDegree
  convert degree_bound c weighted v using 2
  ext e
  rcases e with i | ⟨e,b⟩
  · simp [Layout.incident]
  · cases b <;> simp [Layout.incident]

variable {R : Type*} [CommSemiring R] (weight : J → Bool → R)

/-- The only value at a weighted site is its weight applied to its single incident bit. -/
theorem weight_table (j : J) (a p) :
    (layout c weighted).tables (factor c weight) (weightSite c weighted j) a p =
      weight j (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst c weighted j)⟩ 0) := rfl

/-- Every entry at every other physical vertex is zero or one. -/
theorem other_tables_zero_one (v : (layout c weighted).Site)
    (hv : ∀ j, v ≠ weightSite c weighted j) (a p) :
    (layout c weighted).tables (factor c weight) v a p = 0 ∨
      (layout c weighted).tables (factor c weight) v a p = 1 := by
  rcases v with t | (u | (i | u))
  · exact factor_zero_one c weight t (fun j h => hv j (congrArg Sum.inl h)) _
  · cases u with
    | inl x => simp only [Layout.tables]; split <;> simp
    | inr w => exact Or.inr rfl
  · rcases i with ⟨u,i⟩
    simp only [Layout.tables]
    split <;> simp
  · exact Or.inr rfl

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Decode each fixed-width unsigned word from its bit positions. -/
def fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) : Fields :=
  let val := fun i => ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val
  ⟨bs (.inl false), val 0, val 1, val 2, val 3, val 4, val 5, bs (.inl true)⟩

/-- Parsing the words of a canonical bit assignment recovers all of its fields. -/
theorem fieldsOfBits_packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    fieldsOfBits (packBits t) = pack t := by
  simp only [fieldsOfBits, packBits, Equiv.symm_apply_apply]
  rfl

/-- Reading an indexed numerical field recovers its word value. -/
theorem word_fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) (i : Fin 6) :
    (fieldsOfBits bs).word i =
      ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val := by
  fin_cases i <;> rfl

/-- A guessed bit assignment is accepted as the given label precisely when it equals
that label's one canonical encoding. Thus guessing the padding adds no multiplicity. -/
theorem unpack_bits_iff {m g n : ℕ} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    {bs : BitSlot (recordWidth m g n) → Bool} :
    unpack m g n (fieldsOfBits bs) = some t ↔ bs = packBits t := by
  rw [unpack_eq_some_iff]
  constructor
  · intro h
    funext s
    rcases s with tag | ⟨i,j⟩
    · cases tag with
      | false => exact congrArg Fields.binary h
      | true => exact congrArg Fields.bit h
    · have e : (RAMSerialization.wordBits _).symm (fun j => bs (.inr (i,j))) =
          (⟨(pack t).word i, word_lt t i⟩ : Fin (2^recordWidth m g n)) :=
        Fin.ext ((word_fieldsOfBits bs i).symm.trans (congrArg (fun a : Fields => a.word i) h))
      exact ((congrFun ((RAMSerialization.wordBits _).apply_symm_apply
        (fun j => bs (.inr (i,j)))) j).symm).trans (congrFun (congrArg (RAMSerialization.wordBits _) e) j)
  · rintro rfl
    exact fieldsOfBits_packBits t

/-- Distinct table labels have distinct fixed-width bit patterns. -/
theorem packBits_injective {m g n : ℕ} : Function.Injective (packBits (m := m) (g := g) (n := n)) := by
  intro a b he
  have ha := (unpack_bits_iff (t := a) (bs := packBits a)).mpr rfl
  have hb := (unpack_bits_iff (t := b) (bs := packBits a)).mpr he
  exact Option.some.inj (ha.symm.trans hb)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchChildValidity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n J : ℕ}

/-- An addressed read of a finite table succeeds precisely when a physical row with the
given index and label exists. This includes rejection beyond the last row. -/
theorem rootAt_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u k : ℕ) (h : H) :
    RootAt (List.ofFn rs) u k h ↔
      ∃ t : Fin J, t.val = u ∧ depth (rs t) = k ∧ state (rs t) = h := by
  constructor
  · rintro ⟨a, ha, hd, hs⟩
    obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp ha
    let t : Fin J := ⟨u, by simpa using hu⟩
    have he' : rs t = a := by simpa only [List.getElem_ofFn] using he
    exact ⟨t, rfl, he' ▸ hd, he' ▸ hs⟩
  · rintro ⟨t, rfl, hd, hs⟩
    refine ⟨rs t, ?_, hd, hs⟩
    exact List.getElem?_eq_some_iff.mpr ⟨by simp, by simp⟩

theorem local_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u : Fin J) :
    Local (List.ofFn rs) u.val (rs u) ↔ u.val+2*depth (rs u) < J ∧
      ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin J, t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  rcases hr : rs u with v | ⟨d,h,b,i,j⟩ <;>
    simp only [Local, List.length_ofFn, childRequests, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, and_true, forall_eq_or_imp, forall_eq, rootAt_ofFn_iff]
  simp

/-- The abstract preorder verifier on a fixed-length physical block is equivalent to the
pointwise format/interval/root checks and the batched lookup relation. -/
theorem valid_ofFn_iff (d : Fin n) (h : H) (rs : Fin (2*d.val+1) → GrammarLabel V H n) :
    Valid d h (List.ofFn rs) ↔
      (∀ u : Fin (2*d.val+1), u.val + 2*depth (rs u) < 2*d.val+1 ∧
        (u.val = 0 → depth (rs u) = d.val ∧ state (rs u) = h)) ∧
      ∀ u : Fin (2*d.val+1), ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin (2*d.val+1), t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  have hlocal : (∀ u r, (List.ofFn rs)[u]? = some r → Local (List.ofFn rs) u r) ↔
      ∀ u : Fin (2*d.val+1), Local (List.ofFn rs) u.val (rs u) := by
    constructor
    · intro all u
      exact all _ _ (List.getElem?_eq_some_iff.mpr
        ⟨by simpa only [List.length_ofFn] using u.isLt, by simp only [List.getElem_ofFn]⟩)
    · intro all u r hr
      obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp hr
      let i : Fin (2*d.val+1) := ⟨u, by simpa using hu⟩
      have hi : rs i = r := by simpa only [List.getElem_ofFn] using he
      exact hi ▸ all i
  simp only [Valid, List.length_ofFn, true_and, hlocal, rootAt_ofFn_iff, local_ofFn_iff]
  constructor
  · rintro ⟨⟨root, hroot, hd, hs⟩, all⟩
    refine ⟨fun u => ⟨(all u).1, fun hu => ?_⟩, fun u => (all u).2⟩
    have he : u = root := Fin.ext (hu.trans hroot.symm)
    exact he ▸ ⟨hd, hs⟩
  · rintro ⟨rows, children⟩
    let z : Fin (2*d.val+1) := ⟨0, Nat.succ_pos _⟩
    exact ⟨⟨z, rfl, (rows z).2 rfl⟩, fun u => ⟨(rows u).1, children u⟩⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordsDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- Preorder records determine the tree: the split fixes the exact length of each child block. -/
theorem encode_injective (d : Fin n) (h : H) : Function.Injective (encode (V := V) d h) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      intro p q e
      cases p with
      | leaf v =>
        cases q with
        | leaf w =>
          rw [encode, encode] at e
          simpa using e
    | succ k =>
      intro p q e
      cases p with
      | node b i j l r =>
        cases q with
        | node b' i' j' l' r' =>
          rw [encode, encode] at e
          obtain ⟨he, ht⟩ := List.cons.inj e
          have es : (i, b, j) = (i', b', j') := by
            have hp := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
            simpa using congrArg (fun x => (x.2.2.1, x.2.1, x.2.2.2)) hp
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj es |>.imp_right Prod.mk.inj
          let d : Fin n := ⟨k+1,hk⟩
          obtain ⟨hl, hr⟩ := List.append_inj ht
            ((encode_length (leftDegree d b) i l).trans (encode_length (leftDegree d b) i l').symm)
          have el := ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i hl
          have er := ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j hr
          cases el
          cases er
          rfl

theorem decode_at (rs : List (GrammarLabel V H n))
    (loc : ∀ u r, rs[u]? = some r → Local rs u r) (d : Fin n) (h : H) (u : ℕ)
    (root : RootAt rs u d.val h) :
    ∃ p : OrderedParse V H d.val, ∀ t < (encode d h p).length,
      rs[u+t]? = (encode d h p)[t]? := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h u with
  | h d ih =>
    obtain ⟨record, hread, hd, hs⟩ := root
    rcases record with ⟨a, v⟩ | ⟨e, a, b, i, j⟩
    · obtain ⟨k,hk⟩ := d
      change 0 = k at hd
      subst k
      change a = h at hs
      subst a
      refine ⟨.leaf v, ?_⟩
      rw [encode]
      intro t ht
      have : t = 0 := by simpa using ht
      subst t
      simpa using hread
    · have de : e = d := Fin.ext hd
      subst e
      change a = h at hs
      subst a
      obtain ⟨k, hk⟩ := d
      cases k with
      | zero => exact Fin.elim0 b
      | succ k =>
        let d : Fin n := ⟨k+1,hk⟩
        have check := loc _ _ hread
        obtain ⟨l, hl⟩ := ih _ (leftDegree_lt d b) i (u+1) check.2.1
        obtain ⟨r, hr⟩ := ih _ (rightDegree_lt d b) j (u+2*(b.val+1)) check.2.2
        refine ⟨.node b i j l r, ?_⟩
        rw [encode.eq_2 h k hk b i j l r]
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d, h, b, i, j⟩
        change ∀ t < (row :: (L ++ R)).length, rs[u+t]? = (row :: (L ++ R))[t]?
        have hL : L.length = 2*b.val+1 := encode_length ..
        intro t ht
        cases t with
        | zero => simpa using hread
        | succ t =>
          rw [List.getElem?_cons_succ]
          by_cases small : t < L.length
          · rw [List.getElem?_append_left small, show u + (t+1) = (u+1) + t by omega]
            exact hl t small
          · rw [List.getElem?_append_right (Nat.le_of_not_gt small)]
            have bound : t-L.length < R.length := by
              simp only [List.length_cons, List.length_append] at ht
              omega
            rw [show u + (t+1) = (u + 2*(b.val+1)) + (t-L.length) by omega]
            exact hr _ bound

/-- A locally valid block encodes exactly one ordered parse of the prescribed layer and state. -/
theorem existsUnique_encode_of_valid {d : Fin n} {h : H} {rs : List (GrammarLabel V H n)}
    (valid : Valid d h rs) : ∃! p : OrderedParse V H d.val, encode d h p = rs := by
  obtain ⟨p, hp⟩ := decode_at rs valid.2.2 d h 0 valid.2.1
  have e : encode d h p = rs := by
    apply List.ext_getElem
    · exact (encode_length ..).trans valid.1.symm
    · intro i hi hi'
      have hi_eq := hp i hi
      simpa only [Nat.zero_add, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.some.injEq] using hi_eq.symm
  exact ⟨p, e, fun q hq => encode_injective d h (hq.trans e.symm)⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordsValid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

def Slice {α : Type*} (xs ys : List α) (offset : ℕ) : Prop :=
  offset + xs.length ≤ ys.length ∧ ∀ i < xs.length, ys[offset+i]? = xs[i]?

theorem slice_left {α : Type*} (a : α) (xs ys : List α) :
    Slice xs (a :: (xs ++ ys)) 1 := by
  constructor
  · simp; omega
  · intro i hi
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hi]

theorem slice_right {α : Type*} (a : α) (xs ys : List α) :
    Slice ys (a :: (xs ++ ys)) (xs.length+1) := by
  constructor
  · simp; omega
  · intro i _
    rw [show xs.length + 1 + i = (xs.length + i) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem root_shift {xs ys : List (GrammarLabel V H n)} {v u k : ℕ} {h : H}
    (hs : Slice xs ys v) (hx : RootAt xs u k h) : RootAt ys (v+u) k h := by
  obtain ⟨r, hread, hdepth, hstate⟩ := hx
  exact ⟨r, (hs.2 u (List.getElem?_eq_some_iff.mp hread).choose).trans hread, hdepth, hstate⟩

theorem local_shift {xs ys : List (GrammarLabel V H n)} {v u : ℕ} {r : GrammarLabel V H n}
    (hs : Slice xs ys v) (hx : Local xs u r) : Local ys (v+u) r := by
  refine ⟨by have := hx.1; have := hs.1; omega, ?_⟩
  rcases r with r | ⟨d, h, b, i, j⟩
  · trivial
  · exact ⟨by simpa only [Nat.add_assoc] using root_shift hs hx.2.1,
           by simpa only [Nat.add_assoc] using root_shift hs hx.2.2⟩

/-- Every preorder certificate emitted by an ordered tree passes all interval, label,
and child-address checks simultaneously. -/
theorem encode_valid (d : Fin n) (h : H) (p : OrderedParse V H d.val) : Valid d h (encode d h p) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    refine ⟨encode_length .., encode_root .., ?_⟩
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [encode]
        intro u r hr
        obtain ⟨hu, hval⟩ := List.getElem?_eq_some_iff.mp hr
        have : u = 0 := by simpa using hu
        subst u; subst r
        exact ⟨by simp [depth], trivial⟩
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d,h,b,i,j⟩
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        have hlLen : L.length = 2*b.val+1 := hl.1
        have hrLen : R.length = 2*(k-b.val)+1 := hr.1
        have sl := slice_left row L R
        have sr := slice_right row L R
        rw [encode]
        change ∀ u t, (row :: (L ++ R))[u]? = some t → Local (row :: (L ++ R)) u t
        intro u t ht
        cases u with
        | zero =>
          have ht' : row = t := Option.some.inj ht
          subst t
          refine ⟨?_, ?_, ?_⟩
          · simp only [row, depth, d, List.length_cons, List.length_append, hlLen, hrLen]
            have := b.isLt; omega
          · have hh := root_shift sl hl.2.1
            exact hh
          · have e : 0+2*(b.val+1) = (L.length+1)+0 := by omega
            rw [e]
            exact root_shift sr hr.2.1
        | succ u =>
          by_cases hu : u < L.length
          · have eq : L[u]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_left hu] using ht
            simpa only [Nat.add_comm 1 u] using local_shift sl (hl.2.2 u t eq)
          · have hu' : L.length ≤ u := by omega
            have eq : R[u-L.length]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_right hu'] using ht
            have e : u+1 = (L.length+1)+(u-L.length) := by omega
            rw [e]
            exact local_shift sr (hr.2.2 _ t eq)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordsQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n m : ℕ}

/-- The list of records emits one key per slot, with a single dummy key for every
internal node. -/
def keys (rs : List (GrammarLabel V H n)) : Multiset (Option V) :=
  (rs.map terminal : List (Option V))

/-- The preorder encoding produces exactly one dummy for each internal node and the
multiset of the actual terminal variables with all repetitions. -/
theorem keys_encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    keys (encode d h p) =
      Multiset.replicate d.val none + (p.leaves : Multiset V).map some := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        rw [encode]
        simp only [keys, List.map_cons, List.map_append, terminal, OrderedParse.leaves]
        change none ::ₘ (keys L + keys R) =
          Multiset.replicate (k+1) none + ((l.leaves : Multiset V) + r.leaves).map some
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        change keys L = Multiset.replicate b.val none + _ at hl
        change keys R = Multiset.replicate (k-b.val) none + _ at hr
        have split : b.val + (k-b.val) = k := by have := b.isLt; omega
        have hrep : Multiset.replicate k (none : Option V) =
            Multiset.replicate b.val none + Multiset.replicate (k-b.val) none :=
          (congrArg (fun z => Multiset.replicate z none) split.symm).trans
            (Multiset.replicate_add ..)
        rw [hl, hr, Multiset.replicate_succ, Multiset.cons_add, Multiset.map_add, hrep]
        congr 1
        ac_rfl

/-- Padded comparison against the requested variables. Both sides contain one key for
each of the `2m−1` slots when the query has the prescribed degree. -/
def Matches (d : Fin n) (q : Fin m → V) (rs : List (GrammarLabel V H n)) : Prop :=
  keys rs = Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some

/-- For an encoded tree the padded-key comparison is exactly the leaf assignment
condition of the coefficient query. -/
theorem matches_encode_iff (d : Fin n) (h : H) (p : OrderedParse V H d.val) (q : Fin m → V) :
    Matches d q (encode d h p) ↔ Nonempty (LeafBijection p.leaves q) := by
  rw [Matches, keys_encode, add_right_inj, LeafBijection.nonempty_iff]
  exact (Multiset.map_injective (Option.some_injective _)).eq_iff

/-- Ordered parse choices for a paired variable query are in bijection with the accepted
preorder blocks. Equality of variables includes the queried position, making the assignment
of the leaves to positions unique. -/
noncomputable def queryEquiv (d : Fin n) (h : H) (x : Fin m → Bool) :
    ParseChoice H d x ≃ {rs : List (GrammarLabel (Fin m × Bool) H n) //
      Valid d h rs ∧ Matches d (fun i => (i, x i)) rs} := by
  classical
  let f := fun a : ParseChoice H d x =>
    (⟨encode d h a.1, encode_valid d h a.1,
      (matches_encode_iff ..).mpr ⟨a.2⟩⟩ :
      {rs : List (GrammarLabel (Fin m × Bool) H n) //
        Valid d h rs ∧ Matches d (fun i => (i, x i)) rs})
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, bp⟩ ⟨q, bq⟩ he
    have hpq := encode_injective d h (congrArg Subtype.val he)
    change p = q at hpq
    subst q
    have := LeafBijection.subsingleton_of_injective p.leaves (q := fun i => (i, x i))
      fun _ _ he => congrArg Prod.fst he
    rw [Subsingleton.elim bp bq]
  · rintro ⟨rs, hvalid, hmatch⟩
    obtain ⟨p, rfl, _⟩ := existsUnique_encode_of_valid hvalid
    obtain ⟨b⟩ := (matches_encode_iff ..).mp hmatch
    exact ⟨⟨p, b⟩, rfl⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchBitsQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {m g n : ℕ}

/-- Decode each fixed-size record in a guessed list. A malformed record rejects the entire
list. -/
def readBlock (m g n : ℕ) (bs : List (BitSlot (recordWidth m g n) → Bool)) :
    Option (List (GrammarLabel (Fin m × Bool) (Fin g) n)) :=
  bs.mapM (fun b => unpack m g n (fieldsOfBits b))

/-- Successful word decoding permits precisely the canonical bit encodings, slot by slot. -/
theorem readBlock_eq_some_iff {bs : List (BitSlot (recordWidth m g n) → Bool)}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    readBlock m g n bs = some rs ↔ bs = rs.map packBits := by
  induction bs generalizing rs with
  | nil => cases rs <;> simp [readBlock]
  | cons b bs ih =>
    rw [readBlock, List.mapM_cons]
    change ((unpack m g n (fieldsOfBits b)).bind (fun t =>
      (readBlock m g n bs).bind (fun ts => some (t :: ts)))) = some rs ↔ _
    simp only [Option.bind_eq_some_iff, unpack_bits_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨t, rfl, ts, rfl, rfl⟩
      rfl
    · cases rs with
      | nil => simp
      | cons t ts =>
        rintro he
        obtain ⟨hb, hbs⟩ := List.cons.inj he
        exact ⟨t, hb, ts, hbs, rfl⟩

/-- The complete test on a fixed-length block of bit guesses. The same dummy-padded
multiset comparison is used for all tree shapes. -/
def CheckedBits (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) : Prop :=
  ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
    Matches d (fun i => (i,x i)) rs

/-- The raw bits in the physical slot of an ordered tree. -/
def treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool :=
  fun i => packBits ((encode d h p)[i.val]'((encode_length d h p).symm ▸ i.isLt))

/-- As a list the guessed block has exactly the bits of the preorder records. -/
theorem ofFn_treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    List.ofFn (treeBits d h p) = (encode d h p).map packBits := by
  apply List.ext_getElem
  · simp [encode_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, treeBits]

/-- Guessing all `(2d−1)(2+6w)` node bits and enforcing the local and padded-leaf checks
counts each parse choice exactly once, including in positive characteristic. Here the
degree is one more than the layer `d.val`. -/
noncomputable def queryBitsEquiv (d : Fin n) (h : Fin g) (x : Fin m → Bool) :
    ParseChoice (Fin g) d x ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} := by
  classical
  let f (a : ParseChoice (Fin g) d x) :
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} :=
    ⟨treeBits d h a.1, encode d h a.1, readBlock_eq_some_iff.mpr (ofFn_treeBits d h a.1),
      (queryEquiv d h x a).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply (queryEquiv d h x).injective
    apply Subtype.ext
    have he : treeBits d h a.1 = treeBits d h b.1 := congrArg Subtype.val e
    have hl : List.ofFn (treeBits d h a.1) = List.ofFn (treeBits d h b.1) := congrArg _ he
    rw [ofFn_treeBits, ofFn_treeBits] at hl
    exact Option.some.inj ((readBlock_eq_some_iff.mpr rfl).symm.trans (readBlock_eq_some_iff.mpr hl))
  · rintro ⟨bs, rs, hread, hvalid, hmatch⟩
    obtain ⟨a, ha⟩ := (queryEquiv d h x).surjective ⟨rs, hvalid, hmatch⟩
    have he : encode d h a.1 = rs := congrArg Subtype.val ha
    refine ⟨a, Subtype.ext ?_⟩
    apply List.ofFn_injective
    change List.ofFn (treeBits d h a.1) = List.ofFn bs
    rw [ofFn_treeBits, he, readBlock_eq_some_iff.mp hread]

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Bits of the compact directory classified by their original candidate and source team.
Empty intersections have empty fibers, exactly as in the compacting writer. -/
abbrev SourceBits (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ) :=
  (i : Fin d.candidates) × Fin (if (d.row pp lp i).team = team then (d.row pp lp i).width else 0)

/-- Each private-tail bit may be sourced once in addition to its occurrence among the
ordinary literal pins. Additional-field bits occupy their own addresses. -/
abbrev SourceSlots (d : Layout) :=
  (Fin d.processors × Fin (d.literal/2)) ⊕ (Fin d.processors × Fin d.fields × Fin d.literal)

def decode (d : Layout) (team : ℕ) : SourceSlots d → ℕ × ℕ
  | .inl (p,a) => d.recoverPrivate team p a
  | .inr (p,f,a) => d.recoverLive team p f a

theorem liveReencode (d : Layout) (i : ℕ) (hi : 2*d.entries ≤ i) :
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    d.liveIndex (a/d.processors) (a%d.processors) (u%d.fields) (j%k) = i := by
  simp only [Layout.liveIndex,Nat.div_add_mod]
  rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_sub_of_le hi]

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- A destination word names a private description, or a site in a team's live copy. -/
abbrev Layout.DestinationKey (d : Layout) := Fin d.entries ⊕ (Fin d.teams × Fin d.sites)

/-- Number of genuine lanes in the destination word. -/
def Layout.keyWidth (d : Layout) : d.DestinationKey → ℕ
  | .inl _ => d.description
  | .inr _ => d.block

/-- The two physical placement directories interpreted at the typed destination word. -/
def Layout.keyPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) : d.DestinationKey → ℕ × ℕ
  | .inl j => pp j.val
  | .inr (t,s) => lp (t.val*d.sites+s.val)

/-- A placement-independent word together with a lane strictly within that word. -/
abbrev Layout.DestinationSlot (d : Layout) := (key : d.DestinationKey) × Fin (d.keyWidth key)

/-- A bit in the raw public candidate enumeration. Empty slices contribute no bits. -/
abbrev Layout.CandidateBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin d.candidates) × Fin (d.row pp lp i).width

/-- Bounds for recovering a source processor and field from its destination site and lane. -/
structure Layout.DestinationBounds (d : Layout) : Prop where
  /-- Nonempty processor tails for private data. -/
  tail : 0 < d.literal/2
  /-- Nonempty site blocks. -/
  block : 0 < d.block
  /-- At least one processor per team. -/
  processors : 0 < d.processors
  /-- An ordinary literal and at most one extra pin field per processor. -/
  fields : d.fields ≤ 2
  /-- A team's processor slots fit its sequence of site blocks. -/
  room : d.processors*d.stride ≤ d.sites*d.block

/-- Recover the raw candidate and within-row offset from the logical destination word
and its lane. No final cell number or slot base is consulted. -/
def Layout.recoverDestination (d : Layout) : d.DestinationSlot → ℕ × ℕ
  | ⟨.inl j, lane⟩ =>
    let start := j.val*d.description
    let pos := start+lane.val
    let k := pos/(d.literal/2)-start/(d.literal/2)
    (privateIndex j k,pos-(slice start d.description (d.literal/2) k).1)
  | ⟨.inr (t,site), lane⟩ =>
    let pos := site.val*d.block+lane.val
    let p := pos/d.stride
    let spacing := d.literal+(d.teams-1)*d.link
    let f := (pos%d.stride)/spacing
    let start := p*d.stride+f*spacing
    let k := site.val-start/d.block
    (d.liveIndex t p f k,pos-(slice start d.literal d.block k).1)

theorem private_slot (d : Layout) (bounds : d.DestinationBounds) (j : Fin d.entries)
    (k : Fin 2) (e : ℕ) (he : e < (slice (j.val*d.description) d.description (d.literal/2) k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (privateIndex j k,e) ∧ ∀ pp lp,
      (d.privateRow pp j k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.privateRow pp j k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let start := j.val*d.description
  let sl := slice start d.description (d.literal/2) k
  let pos := sl.1+e
  obtain ⟨lo,hi,blo,bhi⟩ := inside he
  have le : start ≤ sl.1 := le_max_left ..
  have lane : pos-start < d.description := by change pos < start+d.description at hi; omega
  let x : d.DestinationSlot := ⟨.inl j,⟨pos-start,lane⟩⟩
  have back : start+(pos-start) = pos := by change start ≤ pos at lo; omega
  have block : pos/(d.literal/2) = start/(d.literal/2)+k.val := quotient bounds.tail blo bhi
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := start+(pos-start)
    let step := raw/(d.literal/2)-start/(d.literal/2)
    have hs : step = k.val := by simp only [step,raw,back,block,Nat.add_sub_cancel_left]
    change (privateIndex j step,raw-(slice start d.description (d.literal/2) step).1) = _
    rw [hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (pp j).2+(sl.1-start)+e = (pp j).2+(pos-start)
    dsimp only [pos]; omega

theorem live_slot (d : Layout) (bounds : d.DestinationBounds) (t : Fin d.teams)
    (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) (e : ℕ)
    (he : e < (slice (p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)) d.literal d.block k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (d.liveIndex t p f k,e) ∧ ∀ pp lp,
      (d.liveRow lp t p f k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.liveRow lp t p f k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let spacing := d.literal+(d.teams-1)*d.link
  let start := p.val*d.stride+f.val*spacing
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  let site := start/d.block+k.val
  have ⟨lo,hi,blo,bhi⟩ : start ≤ pos ∧ pos < start+d.literal ∧
      site*d.block ≤ pos ∧ pos < site*d.block+d.block := inside he
  have span : f.val*spacing+d.literal ≤ d.stride := by
    have hf := f.isLt
    have lim := bounds.fields
    have cases : f.val = 0 ∧ (d.fields = 1 ∨ d.fields = 2) ∨ f.val = 1 ∧ d.fields = 2 := by omega
    rcases cases with ⟨h,h'|h'⟩ | ⟨h,h'⟩ <;> simp only [h,h',Layout.stride,spacing,zero_mul,zero_add,
      one_mul,Nat.two_mul] <;> omega
  change p.val*d.stride+f.val*spacing ≤ pos at lo
  change pos < p.val*d.stride+f.val*spacing+d.literal at hi
  change site*d.block ≤ pos at blo
  change pos < site*d.block+d.block at bhi
  have pHi : pos < p.val*d.stride+d.stride := by omega
  have pLo : p.val*d.stride ≤ pos := (Nat.le_add_right ..).trans lo
  have pIdx : pos/d.stride = p.val := quotient (by omega) pLo pHi
  have offset : pos % d.stride = pos-p.val*d.stride := by
    have h := Nat.div_add_mod' pos d.stride
    rw [pIdx] at h
    omega
  have fIdx : pos % d.stride / spacing = f.val := by
    rw [offset]
    apply quotient (by dsimp only [spacing]; have := bounds.tail; omega)
    · omega
    · have : d.literal ≤ spacing := Nat.le_add_right ..
      omega
  have extent : pos < d.sites*d.block :=
    (pHi.trans_le (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d.stride p.isLt)).trans_le bounds.room
  have siteFit : site < d.sites := (Nat.mul_lt_mul_right bounds.block).mp (blo.trans_lt extent)
  have lane : pos-site*d.block < d.block := by omega
  let x : d.DestinationSlot := ⟨.inr (t,⟨site,siteFit⟩),⟨pos-site*d.block,lane⟩⟩
  have back : site*d.block+(pos-site*d.block) = pos := by omega
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := site*d.block+(pos-site*d.block)
    let proc := raw/d.stride
    let field := (raw%d.stride)/spacing
    let start' := proc*d.stride+field*spacing
    let step := site-start'/d.block
    have hp : proc = p.val := by simp only [proc,raw,back,pIdx]
    have hf : field = f.val := by simp only [field,raw,back,fIdx]
    have hstart : start' = start := by simp only [start',hp,hf,start]
    have hs : step = k.val := by simp only [step,hstart,site,Nat.add_sub_cancel_left]
    change (d.liveIndex t proc field step,raw-(slice start' d.literal d.block step).1) = _
    rw [hp,hf,hstart,hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (lp (t.val*d.sites+site)).2+(sl.1-site*d.block)+e = (lp (t.val*d.sites+site)).2+(pos-site*d.block)
    have lb : site*d.block ≤ sl.1 := le_max_right ..
    dsimp only [pos]; omega

theorem width_eq (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : ℕ) :
    (d.row pp lp i).width = (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width := by
  unfold Layout.row
  split <;> rfl

theorem slot_exists (d : Layout) (bounds : d.DestinationBounds) (i : Fin d.candidates) (e : ℕ)
    (he : e < (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (i.val,e) ∧ ∀ pp lp,
      (d.row pp lp i).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp i).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  by_cases privateRow : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2, Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    rw [← eq,(d.row_privateIndex _ _ j k).2] at he
    obtain ⟨x,hx,hh⟩ := private_slot d bounds j k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_privateIndex pp lp j k).2]
    exact hh pp lp
  · let n := i.val-2*d.entries
    let pieces := d.literal/d.block+2
    let u := n/pieces
    let a := u/d.fields
    have hn : n < d.teams*d.processors*d.fields*pieces := by
      have hi := i.isLt
      change i.val < 2*d.entries + d.teams*d.processors*d.fields*pieces at hi
      dsimp only [n]; omega
    have hp : 0 < pieces := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! hz
      rw [show d.fields = 0 from by omega, Nat.mul_zero, Nat.zero_mul] at hn
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hp).mpr hn
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul bounds.processors).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ bounds.processors⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin pieces := ⟨n%pieces,Nat.mod_lt _ hp⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i (by omega)
    rw [← eq,(d.row_liveIndex _ _ t p f k).2] at he
    obtain ⟨x,hx,hh⟩ := live_slot d bounds t p f k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_liveIndex pp lp t p f k).2]
    exact hh pp lp

/-- Classify a genuine candidate bit by its logical word and lane. The defining choice
uses the raw candidate index and bit, and the witness works for every placement. -/
noncomputable def Layout.destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) : d.DestinationSlot :=
  Classical.choose (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- The actual cubic diameter bound holds over the public finite alphabet. -/
theorem short_words (q d : ℕ) (u : Fin q → Deck (d+2)) :
    ∃ w : List (Direction q), w.length ≤ q*(1+3*d^3) ∧ (w.map (step q (d+2))).prod = u := by
  obtain ⟨w,hg,hl,hp⟩ := product_deck_diameter q d 1 u
  let encode (x : {a // a ∈ w}) : Direction q := (x.val.1,⟨x.val.2.val,hg _ x.property⟩)
  refine ⟨w.attach.map encode,by simpa using hl,?_⟩
  have he : (w.attach.map encode).map (step q (d+2)) = w.map (productStep q (d+2)) := by
    rw [List.map_map]
    change w.attach.map (fun x => productStep q (d+2) x.val) = _
    exact List.attach_map_val
  simpa [he] using hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

theorem flat_product [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (parallelLeaves leaf b (leavesEquiv k A b flat)).tensor (nestedPorts bits k b x) =
      ∏ i, (leaf (flat i)).tensor (fun p => x (i,p)) := by
  induction b with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => (leaf (flat i)).tensor (fun p => x (i,p)))).symm
  | succ b ih =>
    let N := fun i : Fin k => parallelLeaves leaf b (leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))))
    have hprod := Network.parallel_value (fun i => (N i).layout) (fun i => (N i).table) (nestedPorts bits k (b+1) x)
    refine hprod.trans ?_
    let f (z : Fin (k^(b+1))) := (leaf (flat z)).tensor (fun p => x (z,p))
    have he := (copyIndex k b).prod_comp f
    rw [Fintype.prod_prod_type] at he
    apply Eq.trans _ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => flat (copyIndex k b (i,j)))
      (fun q => x (copyIndex k b (i,q.1),q.2))

/-- For every flat array of arbitrary input packs, nested parallel grouping has the same
tensor as their ordinary flat parallel union, with the exact free-port relabelling. -/
theorem tensor_parallelLeaves [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b (parallelLeaves leaf b (leavesEquiv k A b flat))).tensor x =
      (parallelPacks (fun i => leaf (flat i))).tensor x :=
  (flat_product leaf b flat x).trans (Network.parallel_value (fun i => (leaf (flat i)).layout)
    (fun i => (leaf (flat i)).table) x).symm

/-- The full dependent histogram sum for one inner epoch, exposed on the flat external ports
required by the next placement or sewing operation. -/
theorem System.tensor_flatHistories [CommSemiring R] {b : ℕ} {A : ℕ → Type*} (S : System k b A)
    (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R) (exact : S.Exact pack)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    (parallelPacks (fun i => pack 0 (flat i))).tensor x =
      ∑ q, (flattenPack n (pack n ((S.layer n).state ((S.histories n hn (leavesEquiv k (A 0) n flat)).term q)))).tensor x :=
  (tensor_parallelLeaves (pack 0) n flat x).symm.trans
    (S.tensor_histories pack exact n hn (leavesEquiv k (A 0) n flat) (nestedPorts bits k n x))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWeights
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- The contribution of the low `w` bits of a natural number to its binary value. -/
theorem low_sum (a w : ℕ) :
    (∑ j ∈ Finset.range w, if a.testBit j then 2 ^ j else 0) = a % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have expand := Nat.mod_add_div (a % (2^w * 2)) (2^w)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at expand
    have bound := Nat.mod_lt (a / 2^w) (by decide : 0 < 2)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : a / 2^w % 2 = 1
    · simpa [he] using expand
    · have hz : a / 2^w % 2 = 0 := by omega
      simpa [hz] using expand

/-- The product of unary weights for a fixed parameter reads exactly its count. -/
theorem prod_unary {R : Type*} [CommMonoid R] (z : R) {w a : ℕ} (ha : a < 2 ^ w) :
    (∏ j : Fin w, if a.testBit j.val then z ^ (2 ^ j.val) else 1) = z ^ a := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if a.testBit j then z ^ (2^j) else 1)]
  convert (Finset.prod_pow_eq_pow_sum (Finset.range w)
    (fun j => if a.testBit j then 2^j else 0) z) using 1
  · apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  · rw [low_sum, Nat.mod_eq_of_lt ha]

variable {H : Type*} [Fintype H] {m n r : ℕ}

/-- Histogram of the parameter uses in the whole ordered batch. -/
noncomputable def counts (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) : GrammarLabel (Fin m × Bool) H n →₀ ℕ :=
  ∑ i, histogram d h (p i).1

/-- No count exceeds the total number of parse nodes in the batch. -/
theorem count_le (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) (j : GrammarLabel (Fin m × Bool) H n) :
    counts d h x p j ≤ r * (2*d.val + 1) := by
  classical
  rw [counts, Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin r, (2*d.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← histogram_sum d h (p i).1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = _ := by simp

/-- Multiplying full-batch query polynomials and expanding gives one monomial for each
ordered tuple of valid parses, with its original multiplicity. -/
theorem product_eq_sum (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), monomial (counts d h x p) (1 : ℤ) := by
  classical
  simp only [labelQuery_eq_sum_histogram, Fintype.prod_sum, counts, monomial_sum_one]

/-- Lemma 2.3's parameter weights: each pair of a parameter and count bit appears at a
single fixed position, irrespective of how many occurrences chose that parameter. -/
theorem product_eq_binary_weights (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    let w := Nat.clog 2 (r * (2*d.val + 1) + 1)
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), ∏ j : GrammarLabel (Fin m × Bool) H n, ∏ b : Fin w,
        if (counts d h x p j).testBit b.val then
          (X j : MvPolynomial _ ℤ) ^ (2 ^ b.val) else 1 := by
  classical
  dsimp only
  rw [product_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => (prod_unary _ ?_).symm
  exact (Nat.lt_succ_of_le (count_le d h x p j)).trans_le (Nat.le_pow_clog (by decide) _)

end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalInitialSiteWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- Before any boxes are merged, each named site selects only its unique
occurrence, exactly when its fine parameter tally is nonzero. -/
noncomputable def toWords : PowerWords Team Param Gadget b N tags where
  site := sites.site
  selected v z x w := decide (sites.site w = v ∧ (counters (tags v z x)).1 ≠ 0)
  located v z x w h := (of_decide_eq_true h).1
  exact v z x := by
    by_cases hz : (counters (tags v z x)).1 = 0
    · simp [hz]
    obtain ⟨w,rfl⟩ : v ∈ Set.range sites.site :=
      by_contra fun hv => hz (sites.other v hv z x)
    have hw := (sites.named w z x).resolve_left hz
    conv_lhs => rw [hw]
    symm
    calc
      _ = slotPower w (decide (sites.site w = sites.site w ∧ (counters (tags (sites.site w) z x)).1 ≠ 0)) := by
        apply Finset.sum_eq_single w
        · intro u _ hu
          have hne : sites.site u ≠ sites.site w := sites.site.injective.ne hu
          simp [hne]
        · simp
      _ = Finsupp.single w.2.1 (2 ^ w.2.2.val) := by simp [hz, slotPower]

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

variable (G : Wiring R r t d link inner n Edge)

/-- Reading the actual physical slots only uses the selected team's interior assignment.
Both endpoints of an exterior bit read the same global exterior variable. -/
theorem Wiring.read_bits (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (fun i => (G.slot (u,j) i).read pin (assignments ext int)) =
      G.input pin ext (int u) u j := by
  have hp (i : Fin (G.program.length+t)) : (pinSlot (Edge := Edge) (link := link) d u j i).read pin
      (assignments ext int) = pinBit pin u j i := by
    by_cases hu : u = 0
    · simp only [pinSlot,pinBit,hu,ite_true]; split <;> rfl
    · simp only [pinSlot,pinBit,hu,ite_false]; rfl
  have hi (i : Fin inner) : ((G.interior j i).elim (.literal false) (fun e => .link (.inl (u,e))) :
      InputSlot (Fin d) (Wire R r link Edge)).read pin (assignments ext int) =
      (G.interior j i).elim false (int u) := by cases G.interior j i <;> rfl
  have he (i : Fin (R*link)) : (exteriorSlot (Edge := Edge) (d := d) u j i).read pin (assignments ext int) =
      exteriorBit ext u j i := rfl
  have hl (b : Bool) : (InputSlot.literal b).read pin (assignments ext int) = b := rfl
  change List.ofFn (InputSlot.read pin (assignments ext int) ∘ G.slot (u,j)) = _
  rw [← List.map_ofFn, Wiring.slot, ofFn_slots, Layout.tail]
  simp only [List.map_append, List.map_ofFn, List.map_replicate, List.map_map,
    Function.comp_def, he, hp, hi, hl, Wiring.input, List.append_assoc]
  rw [show (fun b : Bool => b) = id from rfl, List.map_id]

variable [Fintype Edge]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPaddingBalance
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {E C L : Type*} {m : ℕ}

/-- Public ordered pair of labels of a numbered cable. -/
def cablePair (ord : E ≃ Fin m) (src dst : E → C) (label : C → L) (i : Fin m) : L × L :=
  (label (src (ord.symm i)), label (dst (ord.symm i)))

/-- The balancing scan counts precisely the occupied interval positions. -/
theorem load_eq_balancing [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) (u v : L) :
    (load (cablePair ord src dst label) (width ∘ ord.symm) (u,v) : ℝ) =
      Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v) label := by
  let f (e : E) : ℝ := if label (src e) = u ∧ label (dst e) = v then 1 else 0
  have hh (b : Balancing.Bits width) :
      Balancing.hit (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v b) label = f b.1 := by
    simp [Balancing.hit, Balancing.cable, f, (distinct b.1).symm]
  rw [Balancing.load]
  simp only [hh]
  rw [Balancing.sum_bits width f]
  unfold load
  rw [Nat.cast_sum]
  apply Fintype.sum_equiv ord.symm
  intro i
  by_cases h : label (src (ord.symm i)) = u ∧ label (dst (ord.symm i)) = v <;>
    simp [binWidth, cablePair, f, h]

/-- Rounding the public upper bound on the count provides the exact common
physical capacity needed by the interval embedding. -/
theorem load_le_blocks [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ}
    (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      label ≤ 4*W/(Z : ℝ)^2) (p : L × L) :
    load (cablePair ord src dst label) (width ∘ ord.symm) p ≤ blocksFor W bc Z * bc := by
  rcases p with ⟨u,v⟩
  have hcap : 4*W/(Z:ℝ)^2 ≤ (pairWidth W bc Z : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pairWidth_bounds hW hb hZ).1
  have h := (load_eq_balancing ord src dst width label distinct u v).le.trans ((balanced u v).trans hcap)
  rw [pairWidth, Nat.mul_comm bc] at h
  exact_mod_cast h

/-- The load bound survives decoding integer label codes into their product
alphabet. Distinctness is required of the cells, not of their assigned labels. -/
theorem balanced_decode [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    {A : Type*} [DecidableEq A] (decode : A ≃ L) (src dst : E → C) (width : E → ℕ)
    (code : C → A) (distinct : ∀ e, src e ≠ dst e) (bound : ℝ)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      code ≤ bound) (u v : L) :
    Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
      (fun b : Balancing.Bits width => dst b.1) u v) (decode ∘ code) ≤ bound := by
  have ord := Fintype.equivFin E
  rw [← load_eq_balancing ord _ _ _ _ distinct]
  have h := balanced (decode.symm u) (decode.symm v)
  rw [← load_eq_balancing ord _ _ _ _ distinct] at h
  simpa only [load, binWidth, cablePair, Function.comp_apply, Prod.mk.injEq,
    ← Equiv.eq_symm_apply] using h

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGlobalExpansion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {I Sing Param Gadget E : Type*} {n b h K s : ℕ}

/-- The tagged global product records the host and the multiplicities of every
gadget position selected by every packet. A failed host check propagates zero. -/
noncomputable def globalEntry [Fintype I] (pos : I → TableEntry n b h K s → Gadget) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget)
    (w : Sing → Bool) (x : I → Ports (fun _ : Ends n => h*b)) (u : I → Selector n K h)
    (z : ∀ i, (packetNetwork D b s (u i)).Assignment) : Entry Param Gadget :=
  host w x * ∏ i, assignmentEntry (packetNetwork D b s (u i))
    (packetTables (fun p => gadget (Param := Param) (pos i p)) D (u i)) (z i) (x i)

variable [Fintype I] [CommRing E]

variable [Fintype Sing]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalInitialGridCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Restriction of a fine table to one fine site in one public box, with
its private wires fixed and its crossing wires read from the public boundary. -/
noncomputable def fineFactor {A : Type*} (table : N.Tables A) (c : Cell)
    (z : N.InsideAssignment cell c) (v : {v : N.Site // cell v = c}) :
    (∀ e : {e : N.CrossingEdge cell //
      cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}, Fin (N.width e.val.val) → Bool) →
    (∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) → A :=
  fun a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      z ⟨e.val, by
        rcases e.property with hs | ht
        · have hs' := (congrArg cell hs).trans v.property
          exact ⟨hs', h.symm.trans hs'⟩
        · have ht' := (congrArg cell ht).trans v.property
          exact ⟨h.trans ht', ht'⟩⟩
    else
      a ⟨⟨e.val,h⟩, e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun ht => (congrArg cell ht).trans v.property)⟩)
    (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))

/-- The local term before summing the hidden assignments of the fine edges. -/
noncomputable def conditionedCellTags (hidden : ∀ c, N.InsideAssignment cell c) :
    (N.cellNetwork cell position).Tables (Entry Param Gadget) :=
  fun c a x => ∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c (hidden c) v a x

omit [Fintype Cell] [DecidableEq Cell] in
theorem hidden_read (h : ∀ c, N.InsideAssignment cell c) (e : N.Edge)
    {c d : Cell} (he : c = d) (hc : cell (N.src e) = c ∧ cell (N.dst e) = c)
    (hd : cell (N.src e) = d ∧ cell (N.dst e) = d) :
    h c ⟨e,hc⟩ = h d ⟨e,hd⟩ := by subst d; rfl

/-- The fixed fine assignments give the same local product read using the
physical reassembly of the private wires and the actual crossing assignment. -/
theorem conditionedCellTags_read (z : N.CrossingAssignment cell)
    (h : ∀ c, N.InsideAssignment cell c) (x : Ports bits) (c : Cell) :
    (N.cellNetwork cell position).read (conditionedCellTags cell position tags h) z x c =
      cellEntry N cell tags z h x c := by
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (fun a => tags v.val a (fun p => x p.val))
  funext e
  by_cases same : cell (N.src e.val) = cell (N.dst e.val)
  · have hc : cell (N.src e.val) = c := by
      rcases e.property with hsrc | hdst
      · exact (congrArg cell hsrc).trans v.property
      · exact same.trans ((congrArg cell hdst).trans v.property)
    simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_left same]
    exact hidden_read cell h _ hc.symm _ _
  · simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_right same]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalInitialGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

section Uniform
variable {M : Network D P bits} {origin finish : Q → M.Site} {S : ℕ}
    (c : M.ChannelPacking origin finish S)

/-- Restrict a local public cable word to the private subword used by each
incident edge. The site reads only its own ends, even at a loop. -/
noncomputable def unpackFactor {A : Type*} (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => f v (fun e i => a ⟨c.channel e.val,
    e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x

/-- The per-box padding check at its actual public channel incidences. -/
def padOK : (M.uniformGrid origin finish S).Tables Prop :=
  fun _ a _ => ∀ q, c.ZeroPad q.val (a q)

/-- A private tagged term read from the public padded words, or zero at a failed pad check. -/
noncomputable def paddedFactor {A : Type*} [Zero A] (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => if padOK c v a x then unpackFactor c f v a x else 0

variable {Param Gadget E : Type*} [CommSemiring E] (values : Gadget → E)

/-- Interpreting a single padded tagged term commutes with the public channel decoder. -/
theorem interpret_paddedFactor (f : M.Tables (Entry Param Gadget)) (v a x) :
    interpret values (paddedFactor c f v a x) =
      c.tables (fun i z y => interpret values (f i z y)) v a x := by
  by_cases h : padOK c v a x
  · rw [paddedFactor, ite_eq_left h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_left h]
    rfl
  · rw [paddedFactor, ite_eq_right h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_right h, map_zero]

end Uniform

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))
    (values : Gadget → E)

/-- For a whole vector of fixed private assignments the retained cell table
is one tagged local term in the actual physical, uniformly padded grid. -/
noncomputable def conditionedGridTags (hidden : ∀ i, N.InsideAssignment cell i) :
    ((N.cellNetwork cell position).uniformGrid src dst H).Tables (Entry Param Gadget) :=
  paddedFactor packing (conditionedCellTags cell position tags hidden)

/-- Sum over the independent fine assignments of each box after fixing all
crossing words. There is one fine assignment for each such vector and boundary. -/
theorem sum_conditioned_cell_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, (N.cellNetwork cell position).value
      (fun v z y => interpret values (conditionedCellTags cell position tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  unfold Network.value
  rw [Finset.sum_comm]
  let term (q : N.CrossingAssignment cell × (∀ i, N.InsideAssignment cell i)) :=
    ∏ v, (N.cellNetwork cell position).read
      (fun u z y => interpret values (conditionedCellTags cell position tags q.2 u z y)) q.1 x v
  trans ∑ q, term q
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  symm
  apply Fintype.sum_equiv (N.cellAssignmentEquiv cell)
  intro a
  change (∏ v, interpret values (N.read tags a x v)) = _
  rw [← map_prod (interpret values)]
  trans interpret values (∏ c, cellEntry N cell tags ((N.cellAssignmentEquiv cell a).1)
    ((N.cellAssignmentEquiv cell a).2) x c)
  · rw [prod_cellEntry, Equiv.symm_apply_apply]
    rfl
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro c _
    exact congrArg (interpret values) (conditionedCellTags_read cell position tags _ _ x c).symm

/-- Expanding all private cell assignments gives exactly the fine polynomial
network, with every public channel read from its assigned slot and every
unused position forced to zero. -/
theorem sum_conditioned_grid_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, ((N.cellNetwork cell position).uniformGrid src dst H).value
      (fun v z y => interpret values (conditionedGridTags cell position packing tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.value_uniformGrid]
  exact sum_conditioned_cell_value cell position tags values x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalInitialGridWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i)

/-- At the hosting cell read this occurrence at its original fine vertex.
At a different cell the same occurrence contributes zero. -/
noncomputable def hosted : (N.cellNetwork cell position).Tables (PowerSlot Team Param b → Bool) :=
  fun v a x w => if hw : cell (words.site w) = v then
    fineFactor cell words.selected v (hidden v) ⟨words.site w,hw⟩ a x w else false

omit [Fintype Cell] in
theorem fine_false (v : Cell) (u : {i : N.Site // cell i = v}) (a x w)
    (hne : u.val ≠ words.site w) :
    fineFactor cell words.selected v (hidden v) u a x w = false := by
  cases hb : fineFactor cell words.selected v (hidden v) u a x w with
  | false => rfl
  | true => exact False.elim (hne (words.located u.val _ _ w hb).symm)

theorem sum_hosted (v : Cell) (a x w) :
    (∑ u : {i : N.Site // cell i = v},
      slotPower w (fineFactor cell words.selected v (hidden v) u a x w)) =
    slotPower w (words.hosted cell position hidden v a x w) := by
  by_cases hw : cell (words.site w) = v
  · rw [hosted, dite_eq_left hw]
    apply Finset.sum_eq_single (⟨words.site w,hw⟩ : {i : N.Site // cell i = v})
    · intro u _ hne
      rw [words.fine_false cell hidden v u a x w (fun h => hne (Subtype.ext h)), slotPower_false]
    · simp
  · rw [hosted, dite_eq_right hw, slotPower_false]
    apply Finset.sum_eq_zero
    intro u _
    exact (congrArg (slotPower w) (words.fine_false cell hidden v u a x w
      (fun he => hw (he ▸ u.property)))).trans (slotPower_false _)

/-- Fixing one hidden assignment per cell yields a grouped power-word table.
The current public owner is the host cell of the original fine owner. -/
noncomputable def cellWords : PowerWords Team Param Gadget b
    (N.cellNetwork cell position) (conditionedCellTags cell position tags hidden) where
  site w := cell (words.site w)
  selected v a x w := if conditionedCellTags cell position tags hidden v a x ≠ 0 then
    words.hosted cell position hidden v a x w else false
  located v a x w h := by
    by_contra hn
    simp [hn, hosted] at h
  exact v a x := by
    by_cases hp : conditionedCellTags cell position tags hidden v a x ≠ 0
    · simp only [ite_eq_left hp]
      change (counters (∏ u : {i : N.Site // cell i = v}, fineFactor cell tags v (hidden v) u a x)).1 = _
      rw [counters_prod _ (fun u => Finset.prod_ne_zero_iff.mp hp u (Finset.mem_univ _)), counters_passed]
      have each (u : {i : N.Site // cell i = v}) :
          (counters (fineFactor cell tags v (hidden v) u a x)).1 =
            ∑ w, slotPower w (fineFactor cell words.selected v (hidden v) u a x w) :=
        words.exact u.val _ _
      simp_rw [each]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => words.sum_hosted cell position hidden v a x w
    · have hz := not_ne_iff.mp hp
      simp [hz, show counters (0 : Entry Param Gadget) = 0 from rfl]

section Uniform
variable {Q : Type} [Fintype Q] {origin finish : Q → N.Site} {S : ℕ}
    (packing : N.ChannelPacking origin finish S)

/-- Public channel addressing preserves every old owner. Failed padding resets
every selected occurrence at the affected box. -/
noncomputable def paddedWords : PowerWords Team Param Gadget b
    (N.uniformGrid origin finish S) (paddedFactor packing tags) where
  site := words.site
  selected v a x := if padOK packing v a x then unpackFactor packing words.selected v a x
    else fun _ => false
  located v a x w h := by
    by_cases hp : padOK packing v a x
    · rw [ite_eq_left hp] at h
      exact words.located v _ _ w h
    · simp [hp] at h
  exact v a x := by
    by_cases hp : padOK packing v a x
    · simp only [paddedFactor, ite_eq_left hp]
      exact words.exact v _ _
    · simp [paddedFactor, hp, show counters (0 : Entry Param Gadget) = 0 from rfl]

end Uniform

variable {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- The public grid of conditioned private boxes carries every original
unary position, including coincident host cells and shared padded channels. -/
noncomputable def gridWords : PowerWords Team Param Gadget b
    ((N.cellNetwork cell position).uniformGrid src dst H)
    (conditionedGridTags cell position packing tags hidden) :=
  (words.cellWords cell position hidden).paddedWords packing

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerCopies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing Shortening MvPolynomial
open scoped Classical BigOperators

variable {D b c : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]

/-- One slice of the incident words at a repeated public grid box. Hidden
private variables can differ among the copies, so each slice has its own table. -/
def gridSlice {N : Network D P bits} {V : Type*} (i : Fin c) (table : N.Tables V) :
    (N.repeatGrid c).Tables V :=
  fun v z x => table v (fun e => Profile.blocks (z e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- A public bottom site multiplies all conditioned copy terms in one box. -/
noncomputable def repeatedTags {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget)) : (N.repeatGrid c).Tables (Entry Param Gadget) :=
  fun v z x => ∏ i, gridSlice i (tags i) v z x

namespace PowerWords

/-- Keeping all copy numbers as part of the original batch labels makes
the single, repeated grid site account for each unary word precisely once. -/
noncomputable def repeated {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b N (tags i)) :
    PowerWords (Fin c × Team) Param Gadget b (N.repeatGrid c) (repeatedTags tags) where
  site w := (words w.1.1).site (w.1.2, w.2)
  selected v z x w := if repeatedTags tags v z x = 0 then false else
    gridSlice w.1.1 (words w.1.1).selected v z x (w.1.2, w.2)
  located v z x w hb := by
    split at hb
    · contradiction
    · exact (words w.1.1).located v _ _ _ hb
  exact v z x := by
    by_cases hz : repeatedTags tags v z x = 0
    · simp only [hz, ite_true, slotPower_false, Finset.sum_const_zero]
      rfl
    · simp only [hz, ite_false]
      have allp := Finset.prod_ne_zero_iff.mp hz
      rw [repeatedTags, counters_prod (fun i => gridSlice i (tags i) v z x)
        (fun i => allp i (Finset.mem_univ i)), counters_passed]
      change (∑ i, (counters (tags i v _ _)).1) = _
      simp_rw [(words _).exact]
      simp only [PowerSlot, Fintype.sum_prod_type, gridSlice, slotPower]
      rfl

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalDeclarationWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase VPVNP.RAMSerialization
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Every directional width is bounded by the sum of all selected supply-edge
widths and all retained singleton slots. The latter upper bound is public. -/
theorem cutWidth_le_cap (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    cutWidth b s select j ≤ declarationCap n d blocks b h s := by
  have packet (p : Packet n d blocks) : crossCount b s select (.inl p) j ≤ h*s := by
    rw [packet_crossCount]
    calc
      _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
        Finset.sum_le_sum fun _ _ => by split <;> omega
      _ = h*s := by unfold payload; rw [Finset.sum_comm]; simp [onEdge]
  have single (z : SingleSlot n d blocks (h*b)) : crossCount b s select (.inr z) j ≤ 1 :=
    Bool.toNat_le _
  rw [cutWidth, Fintype.sum_sum_type]
  simpa only [declarationCap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using
    Nat.add_le_add (Finset.sum_le_sum (s := (Finset.univ : Finset (Packet n d blocks))) (fun p _ => packet p))
      (Finset.sum_le_sum (s := (Finset.univ : Finset (SingleSlot n d blocks (h*b)))) (fun z _ => single z))

/-- Decode a raw public word, including the integers outside the intended range. -/
def readCode (limit : ℕ) (a : Code limit) : ℕ := ((wordBits _).symm a).val

/-- Encode an in-range integer in the fixed number of binary places. -/
def writeCode (limit x : ℕ) (hx : x < limit) : Code limit :=
  wordBits _ ⟨x, hx.trans_le (Nat.le_pow_clog (by decide : 1 < 2) limit)⟩

/-- Check the coordinate's range, decode all row entries, and run the genuine
physical declaration checks. Those checks reject surplus row codes as well. -/
def passesBroadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) : Prop :=
  ∃ i : Fin (n+1), readCode _ a.1 = i.val ∧
    passesLengths b s select (i,fun r j => readCode _ (a.2 r j))

/-- The unique candidate that the local row checks and least-minimizer check
accept. The width and position of every field are fixed before the selectors. -/
def broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Broadcast n d (declarationCap n d blocks b h s) :=
  let i := chosen b s select
  let D : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  have hp : passesLengths b s select D := (passesLengths_iff ..).mpr rfl
  (writeCode _ i.val i.isLt, fun r j => writeCode _ (D.2 r j)
    (Nat.lt_succ_of_le ((declared_entry_le b s select D hp r j).trans (cutWidth_le_cap b s select j))))

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupRawExact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

namespace Physical

variable {n d blocks width : ℕ}

abbrev Pieces (n d blocks width : ℕ) :=
  (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width

def pieceRow (i : Fin (n+1)) : Pieces n d blocks width → Sym2 (Fin d)
  | .inl (p, _, _) => itemRow i (.inl p : Item n d blocks width)
  | .inr z => itemRow i (.inr z)

end Physical

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalGroupLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The shared lists incident to a symbol. A same-symbol row has no shared list. -/
def incidentWidth {n d : ℕ} (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :=
  ∑ t : Fin d, if s = t then 0 else
    D.2 (Sym2.mk s t) D.1 + rowSelectorBits n d blocks K h D.1 (Sym2.mk s t)

/-- All delivery bits whose receiving cell is in a specified symbol group. -/
def incomingWidth {n d : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ a, if label (recv a) i = s then w a else 0

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing
open scoped Classical

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Source cell of a surviving, oriented crossing cable. -/
abbrev crossSrc (e : N.CrossingEdge cell) : Cell := cell (N.src e.val)

/-- Destination cell of a surviving, oriented crossing cable. -/
abbrev crossDst (e : N.CrossingEdge cell) : Cell := cell (N.dst e.val)

/-- Public bit width of the surviving cable. -/
abbrev crossWidth (e : N.CrossingEdge cell) : ℕ := N.width e.val

/-- Number the crossing cables without changing any within-cable bit ordinal. -/
def numberedBits (ord : N.CrossingEdge cell ≃ Fin m) :
    LiveBit N cell ≃ ((i : Fin m) × Fin (crossWidth N cell (ord.symm i))) :=
  Equiv.sigmaCongr ord fun e => finCongr (by rw [ord.symm_apply_apply])

/-- Embed each actual crossing bit in its interval. The interval's bin is the
ordered pair of the two cells' public product labels. -/
def packedSlotEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*bc) :
    LiveBit N cell ↪ Slot n d blocks bc :=
  (numberedBits N cell ord).toEmbedding.trans (slotEmbedding _ _ blocks bc cap)

variable [Fintype Cell] [DecidableEq Cell]

/-- The capacity follows from the actual bit-load inequalities at the chosen
cells, and uses the same block-rounded width as the paper. -/
noncomputable def balancedPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ} (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
      u v) label ≤ 4*W/(Z : ℝ)^2) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc Z) bc :=
  packedSlotEmbedding N cell ord label _ _ (load_le_blocks ord (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) label (fun e => e.property) hW hb hZ balanced)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPaddingPublic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Volume, incidence, and variance bounds on the live crossing and incoming
bits. The bound `M` is on bit incidence at a cell, while the algorithm itself
operates on cable and data descriptors. -/
structure PackedLabelBudget (W : ℝ) (M Z : ℕ) : Prop where
  /-- Total live crossing width is at most twice the volume budget. -/
  cableVolume : (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W
  /-- Total incoming bit volume is at most the volume budget. -/
  dataVolume : (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W
  /-- Live bits incident at either end of a given cell. -/
  cableIncidence : ∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
    c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M
  /-- Incoming bits delivered to a given cell. -/
  dataIncidence : ∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M
  /-- The sum of variance bounds is within the squared slack in Lemma 8.2. -/
  variance : (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2

/-- Decode a label code into its base-`d` digits. -/
def decodeProduct (n d : ℕ) (hd : 0 < d) : Fin (d^(n+1)-1+1) ≃ Label (n+1) d :=
  (finCongr (by have := pow_pos hd (n+1); omega)).trans finFunctionFinEquiv.symm

variable [DecidableEq A] [DecidableEq N.Edge]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalContraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial

open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {Param Gadget E : Type*} [CommRing E]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- One complete path after expanding all ordered label pairs at the
publicly chosen block width. Supply assignments depend on their actual selectors. -/
abbrev Path (n d blocks b h K s : ℕ) :=
  (∀ c, N.InsideAssignment cell c) × (SingleSlot n d blocks (h*b) → Bool) ×
    (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
    ((u : Packet n d blocks → Selector n K h) × (∀ i, (packetNetwork D b s (u i)).Assignment))

/-- Multiply every cell and cube table event for this path. This includes
tagged unary factors and distinguishes a failed check from a zero scalar. -/
noncomputable def pathTag (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (a : Path N cell n d blocks b h K s) : Entry Param Gadget :=
  globalEntry pos D (host N cell slot tags x a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

theorem circuitSize_le (f : Frame σ τ) (out : τ) : f.circuitSize out ≤ 4 * f.size :=
  CookCircuit.toTranscript_size_le _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookupSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Decode the sort key of an actual row. The payload is any selected group of
bits, so a caller may also reserve an identifier in the low field. -/
def fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : Row α where
  address := value x / 2^low / 2
  request := decide (value x / 2^low % 2 = 1)
  payload := get x

/-- Extracting the combined address/tag key drops the low bits. -/
theorem key_fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : (fromWord low get x).key = value x / 2 ^ low := by
  unfold fromWord Row.key
  let k := value x / 2 ^ low
  change 2*(k/2) + (decide (k % 2 = 1)).toNat = k
  by_cases hk : k%2 = 1 <;> simp [hk] <;> omega

/-- The address and request flag of a packed record decode without consulting its suffix. -/
theorem fromWord_bits {α : Type*} {a w : ℕ} (get : (Fin ((w + 1) + a) → Bool) → α)
    (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    fromWord w get (bits address request tail) =
      ⟨value address, request, get (bits address request tail)⟩ := by
  unfold fromWord
  rw [bits_key]
  cases request <;> simp
  omega

/-- Local comparisons on the outputs of the actual Boolean DAG accept precisely
the true answers on its original table and request ports. A failed read is rejected
on every internal assignment. -/
theorem checks_after_sort_iff {α σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) (low : ℕ) (get : (Fin w → Bool) → α) (table : ℕ → Option α)
    (ht : TableSpec table (fun i => fromWord low get (fun k => f.eval x (i,k)))) :
    Adjacent (fun i => fromWord low get (fun k => (phases b le_rfl f).eval x (i,k))) ↔
      ∀ i, table (fromWord low get (fun k => f.eval x (i,k))).address =
        some (get (fun k => f.eval x (i,k))) := by
  let before := fun i : Fin (2^b) => fun k => f.eval x (i,k)
  let after := fun i : Fin (2^b) => fun k => (phases b le_rfl f).eval x (i,k)
  have perm : (List.ofFn after).Perm (List.ofFn before) := phases_perm f x
  have forward (i) : ∃ j, after i = before j := by
    have hi : after i ∈ List.ofFn after := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hi)
    exact ⟨j,hj.symm⟩
  have backward (i) : ∃ j, before i = after j := by
    have hi : before i ∈ List.ofFn before := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mpr hi)
    exact ⟨j,hj.symm⟩
  have htable : TableSpec table (fun i => fromWord low get (after i)) := by
    constructor
    · intro i
      obtain ⟨j,hj⟩ := forward i
      dsimp only
      rw [hj]
      exact ht.1 j
    · intro a v hv
      obtain ⟨i,hi,ha⟩ := ht.2 a v hv
      obtain ⟨j,hj⟩ := backward i
      refine ⟨j, ?_⟩
      dsimp only
      rw [← hj]
      exact ⟨hi,ha⟩
  have hs : Monotone (fun i => (fromWord low get (after i)).key) := by
    intro i j hij
    change (fromWord low get (after i)).key ≤ (fromWord low get (after j)).key
    rw [key_fromWord, key_fromWord]
    exact Nat.div_le_div_right (phases_monotone f x hij)
  rw [adjacent_iff table _ htable hs]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := backward i
    change table (fromWord low get (before i)).address = some (get (before i))
    rw [hj]
    exact h j
  · intro h i
    obtain ⟨j,hj⟩ := forward i
    change table (fromWord low get (after i)).address = some (get (after i))
    rw [hj]
    exact h j

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierAdjacent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup
open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {τ : Type*} {k a w : ℕ}

def mismatch (u v : τ) : Expr τ :=
  StatementCircuit.Expr.mux (.input u) (.not (.input v)) (.input v)

theorem mismatch_eval (z : τ → Bool) (u v : τ) :
    (mismatch u v).eval z = true ↔ z u ≠ z v := by
  cases h : z u <;> cases h' : z v <;> simp [mismatch, StatementCircuit.Expr.eval, h, h']

def sameWord (u v : Fin w → τ) : Expr τ :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i => mismatch (u i) (v i)))

theorem sameWord_eval (z : τ → Bool) (u v : Fin w → τ) :
    (sameWord u v).eval z = true ↔ z ∘ u = z ∘ v := by
  rw [sameWord, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, mismatch_eval, funext_iff, Function.comp_def]

theorem sameWord_size (u v : Fin w → τ) : (sameWord u v).size ≤ 10 * w + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i => mismatch (u i) (v i)) 9 (by
    rintro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

def predecessor (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Interpret the indicated live pins as an addressed batch of words. -/
def pinRows (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (z : τ → Bool) : Fin k → Row (Fin w → Bool) :=
  fun i => ⟨value (z ∘ address i), z (request i), z ∘ payload i⟩

/-- The local test at one sorted position, including the special first position. -/
def adjacentExpr (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) : Expr τ :=
  let noRead : Expr τ := .not (.input (request i))
  if i.val = 0 then noRead
  else .or noRead (.and (sameWord (address (predecessor i)) (address i))
    (sameWord (payload (predecessor i)) (payload i)))

/-- Each row check implements exactly its local implication in `Adjacent`. -/
theorem adjacentExpr_eval (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) (z : τ → Bool) :
    (adjacentExpr address request payload i).eval z = true ↔
      (pinRows address request payload z i).request = true →
        ∃ j : Fin k, j.val + 1 = i.val ∧
          (pinRows address request payload z j).address = (pinRows address request payload z i).address ∧
          (pinRows address request payload z j).payload = (pinRows address request payload z i).payload := by
  by_cases hi : i.val = 0
  · cases htag : z (request i) <;> simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
  · have hpred : (predecessor i).val + 1 = i.val := by dsimp [predecessor]; omega
    cases htag : z (request i) with
    | false => simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
    | true =>
      simp only [adjacentExpr, ite_eq_right hi, pinRows, StatementCircuit.Expr.eval, htag,
        Bool.not_true, Bool.false_or, Bool.and_eq_true, sameWord_eval, true_implies]
      constructor
      · rintro ⟨ha, hp⟩
        exact ⟨predecessor i, hpred, congrArg value ha, hp⟩
      · rintro ⟨j, hj, ha, hp⟩
        have hji : j = predecessor i := Fin.ext (by omega)
        subst j
        exact ⟨value_injective a ha, hp⟩

/-- Linear cost of one local adjacency test in the widths of the two compared fields. -/
theorem adjacentExpr_size (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) :
    (adjacentExpr address request payload i).size ≤ 10 * (a + w) + 8 := by
  have ha := sameWord_size (address (predecessor i)) (address i)
  have hp := sameWord_size (payload (predecessor i)) (payload i)
  unfold adjacentExpr
  split <;> simp only [StatementCircuit.Expr.size] <;> omega

def allRows (k : ℕ) : Expr (Fin k) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (.input i)))

theorem allRows_eval (z : Fin k → Bool) :
    (allRows k).eval z = true ↔ ∀ i, z i = true := by
  rw [allRows, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval]

theorem allRows_size (k : ℕ) : (allRows k).size ≤ 3 * k + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (.input i)) 2 (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

variable {σ : Type*} [Fintype σ] [Fintype τ]

/-- Append the per-row comparisons and the accepting conjunction to the incoming frame. -/
noncomputable def adjacentFrame (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) : Frame σ Unit :=
  (f.step (adjacentExpr address request payload)).step (fun _ => allRows k)

/-- The physical Boolean frame accepts exactly the sorted batch's adjacent-read predicate. -/
theorem adjacentFrame_eval (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) (x : σ → Bool) :
    (adjacentFrame f address request payload).eval x () = true ↔
      Adjacent (pinRows address request payload (f.eval x)) := by
  simp only [adjacentFrame, Frame.step_eval, allRows_eval, adjacentExpr_eval, Adjacent]

/-- The added gates are linear in the number of rows times their bit width, including
a constant final gate budget for an empty batch. -/
theorem adjacentFrame_size (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) :
    (adjacentFrame f address request payload).size ≤ f.size + k * (10 * (a + w) + 11) + 2 := by
  have h₁ := Frame.step_size_le f (adjacentExpr address request payload) _ (adjacentExpr_size address request payload)
  have h₂ := Frame.step_size_le (f.step (adjacentExpr address request payload))
    (fun _ : Unit => allRows k) _ (fun _ => allRows_size k)
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₁ h₂
  apply h₂.trans
  nlinarith

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Physical word-space assumptions for a single two-hop table lookup. -/
structure LegRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop where
  /-- The frame contains the ordered-leg total directory field. -/
  frame : pub 0 + 18 < 2^w
  /-- At least one team. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive processor exterior width. -/
  linkPos : 0 < frameField pub mem 4
  /-- The partner computed for this call differs from the local team. -/
  distinct : (if frameField pub mem 0 = u then v else u) ≠ frameField pub mem 0
  /-- The two literal-width fields and all exterior fields fit in one word. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w
  /-- Address of the accessed prefix table entry. -/
  triple : tripleIndex (frameField pub mem 17) (frameField pub mem 1) u v y < 2^w
  /-- Address of the accessed reverse total if this is the reverse orientation. -/
  pair : v < u → pairIndex (frameField pub mem 18) (frameField pub mem 1) v u < 2^w
  /-- The bit offset including broadcast, direction and preceding partners. -/
  position : legPosition pub mem u v y q < 2^w
  /-- The final word address in actual processor initialization memory. -/
  address : routedAddress pub mem u v y q < 2^w

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallTrace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A complete choice of outcomes accepted by the indicated consecutive directory rows. -/
def Frame.Admitted (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8) :
    ℕ → List (Option Outcome) → Prop
  | _, [] => True
  | i, x :: xs => f.Valid m macros i x ∧ f.Admitted m macros (i+1) xs

/-- The complete loop history consists of row traces followed by a final false guard. -/
def Frame.scanTrace (f : Frame) (m : Memory w) :
    ℕ → List (Option Outcome) → List (TeamRAM.Event w)
  | _, [] => [tick w]
  | i, x :: xs => f.rowTrace m i x ++ f.scanTrace m (i+1) xs

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRawWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

/-- A constant word has its prescribed value when the width is sufficient. -/
theorem constWord_value {ι : Type*} (z : ι → Bool) (w a : ℕ) (ha : a < 2^w) :
    wordValue z (constWord w a) = a :=
  (bigValue_testBit w a).trans (Nat.mod_eq_of_lt ha)

/-- Each constant output bit uses a single constant formula node. -/
theorem constWord_size {ι : Type*} (w a : ℕ) (i : Fin w) :
    ((constWord w a i : Expr ι)).size = 1 := rfl

/-- Reverse the bit order of one raw word and zero-pad it to the working width. -/
def rawWord {v : ℕ} (w : ℕ) (f : Fin 6) (i : Fin w) : Expr (BitSlot v) :=
  if h : w-1-i.val < v then .input (.inr (f, ⟨w-1-i.val,h⟩)) else .const false

/-- Extending a raw physical word preserves its unsigned value exactly. -/
theorem rawWord_value {v w : ℕ} (hw : v ≤ w) (f : Fin 6) (z : BitSlot v → Bool) :
    wordValue z (rawWord w f) = (fieldsOfBits z).word f := by
  let a := (RAMSerialization.wordBits v).symm (fun j => z (.inr (f,j)))
  have he (i : Fin w) : (rawWord w f i).eval z = a.val.testBit (w-1-i.val) := by
    by_cases hi : w-1-i.val < v
    · simp only [rawWord, hi, dite_eq_left, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
      exact (congrFun ((RAMSerialization.wordBits v).apply_symm_apply (fun j => z (.inr (f,j))))
        ⟨w-1-i.val, hi⟩).symm.trans (LiveHeader.testBit_wordBits a _).symm
    · have hlt := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
      simp [rawWord, hi, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        Nat.testBit_eq_false_of_lt hlt]
  simp only [wordValue, he, bigValue_testBit, word_fieldsOfBits]
  exact Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))

/-- Every bit of an extended field costs exactly one node. -/
theorem rawWord_size {v w : ℕ} (f : Fin 6) (i : Fin w) :
    ((rawWord w f i : Expr (BitSlot v))).size = 1 := by
  unfold rawWord
  split <;> rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchFormatCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Word operands used by a local field check, including the fixed bounds. -/
inductive FormatWord
  | parent | layer | split | left | right | position | variables | states | layers | zero
  deriving DecidableEq

instance : Fintype FormatWord := Fintype.ofList
  [.parent, .layer, .split, .left, .right, .position, .variables, .states, .layers, .zero]
  (by intro a; cases a <;> simp)

/-- Two single bits (the production tag and terminal bit) and fixed-width word operands. -/
abbrev FormatPin (w : ℕ) := Bool ⊕ (FormatWord × Fin w)

/-- Read one high-bit-first word. -/
def formatWord {w : ℕ} (z : FormatPin w → Bool) (f : FormatWord) : ℕ :=
  value (fun k => z (.inr (f, k)))

/-- Interpret the eight guessed fields of a local record. -/
def fieldsFromPins {w : ℕ} (z : FormatPin w → Bool) : Fields :=
  ⟨z (.inl false), formatWord z .parent, formatWord z .layer, formatWord z .split,
    formatWord z .left, formatWord z .right, formatWord z .position, z (.inl true)⟩

def leWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  leExpr (fun i => .inr (a, i)) (fun i => .inr (b, i))

def ltWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  .not (leWord w b a)

/-- Boolean expression checking precisely the canonical range and unused-field constraints
of `unpack` for a single record. -/
def formatExpr (w : ℕ) : Expr (FormatPin w) :=
  let bin := (ltWord w .layer .layers).and ((ltWord w .split .layer).and
    ((ltWord w .left .states).and ((ltWord w .right .states).and
    ((leWord w .position .zero).and (.not (.input (.inl true)))))))
  let leaf := (ltWord w .position .variables).and ((leWord w .layer .zero).and
    ((leWord w .split .zero).and ((leWord w .left .zero).and (leWord w .right .zero))))
  (ltWord w .parent .states).and (mux (.input (.inl false)) bin leaf)

/-- Exact size of the per-row range and canonical-padding test. -/
theorem formatExpr_size (w : ℕ) : (formatExpr w).size ≤ 165*w + 40 := by
  simp [formatExpr, leWord, ltWord, mux, StatementCircuit.Expr.size, leExpr_size]
  omega

/-- The local bit test accepts precisely when the decoded row is a canonical in-range record. -/
theorem formatExpr_eval {w : ℕ} (z : FormatPin w → Bool) (hzero : formatWord z .zero = 0) :
    (formatExpr w).eval z = true ↔
      ∃ t, unpack (formatWord z .variables) (formatWord z .states) (formatWord z .layers)
        (fieldsFromPins z) = some t := by
  have cmp (a b : FormatWord) : (leWord w a b).eval z = decide (formatWord z a ≤ formatWord z b) :=
    leExpr_eval _ _ _
  rw [← Option.isSome_iff_exists]
  simp only [formatExpr, ltWord, mux_eval, StatementCircuit.Expr.eval, cmp, fieldsFromPins]
  cases z (.inl false) <;> cases z (.inl true) <;>
    simp [hzero, unpack, apply_dite]

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRawFormat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

def operand (m g n w v : ℕ) : FormatWord → Fin w → Expr (BitSlot v)
  | .parent => rawWord w 0
  | .layer => rawWord w 1
  | .split => rawWord w 2
  | .left => rawWord w 3
  | .right => rawWord w 4
  | .position => rawWord w 5
  | .variables => constWord w m
  | .states => constWord w g
  | .layers => constWord w n
  | .zero => constWord w 0

def pins (m g n : ℕ) :
    FormatPin (recordWidth m g n + 3) → Expr (BitSlot (recordWidth m g n))
  | .inl t => .input (.inl t)
  | .inr (f,i) => operand m g n _ _ f i

/-- Evaluate the range and padding tests on the actual guessed record, supplying the
bounds as constants and converting its six numerical fields to the working bit order. -/
def rawFormat (m g n : ℕ) : Expr (BitSlot (recordWidth m g n)) :=
  plugExpr (pins m g n) (formatExpr (recordWidth m g n+3))

/-- Acceptance of the physical expression is precisely successful canonical decoding. -/
theorem rawFormat_eval (m g n : ℕ) (z : BitSlot (recordWidth m g n) → Bool) :
    (rawFormat m g n).eval z = true ↔ ∃ t, unpack m g n (fieldsOfBits z) = some t := by
  let w := recordWidth m g n + 3
  let y (i : FormatPin w) := (pins m g n i).eval z
  have hmax : max m (max g n) < 2^w := by
    have h : max m (max g n) + 1 ≤ 2^recordWidth m g n := Nat.le_pow_clog (by decide) _
    exact (Nat.lt_of_succ_le h).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hf (f : FormatWord) : formatWord y f = wordValue z (operand m g n w _ f) := rfl
  have hz : formatWord y .zero = 0 := (hf _).trans (constWord_value z w 0 (by positivity))
  have hm : formatWord y .variables = m := (hf _).trans (constWord_value z w m (by omega))
  have hg : formatWord y .states = g := (hf _).trans (constWord_value z w g (by omega))
  have hn : formatWord y .layers = n := (hf _).trans (constWord_value z w n (by omega))
  have hw : recordWidth m g n ≤ w := by dsimp [w]; omega
  have hfields : fieldsFromPins y = fieldsOfBits z := by
    simp only [fieldsFromPins, hf, operand, rawWord_value hw, Fields.word]
    rfl
  rw [rawFormat, plugExpr_eval]
  exact (formatExpr_eval y hz).trans (by rw [hm, hg, hn, hfields])

/-- Physical bit selection and fixed bounds retain the original linear size estimate. -/
theorem rawFormat_size (m g n : ℕ) : (rawFormat m g n).size ≤ 165*(recordWidth m g n+3)+40 := by
  have hs (i : FormatPin (recordWidth m g n+3)) : (pins m g n i).size ≤ 1 := by
    rcases i with t | ⟨f,i⟩
    · exact le_rfl
    · cases f <;> simp [pins, operand, rawWord_size, constWord_size]
  exact (plugExpr_size _ _ le_rfl hs).trans (by simpa only [Nat.mul_one] using formatExpr_size _)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchChildWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Three extra address bits suffice for all intermediate calculations on a whole tree. -/
def workingWidth (m g n : ℕ) := recordWidth m g n + 3

/-- The widened word range contains all input bounds and all addresses up to four
times the largest field bound. -/
theorem workingWidth_bound (m g n : ℕ) :
    4*max m (max g n) + 2 < 2 ^ workingWidth m g n := by
  have h : max m (max g n)+1 ≤ 2^recordWidth m g n :=
    Nat.le_pow_clog (by decide) _
  simp only [workingWidth, pow_add]
  omega

/-- Six most-significant-bit-first output words: left address, layer, state and then
right address, layer, state. These outputs are consumed only on a binary record. -/
def requestWordExpr (m g n u : ℕ) :
    Fin 6 → Fin (workingWidth m g n) → Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let b := rawWord w 2
  ![constWord w (u+1), b, rawWord w 3,
    addWord (constWord w (u+2)) (doubleWord b),
    subWord (rawWord w 1) (incWord b), rawWord w 4]

/-- Mathematical payload of the six words from one binary production. -/
def requestValues {g n : ℕ} (u : ℕ) (d : Fin n) (b : Fin d.val) (i j : Fin g) : Fin 6 → ℕ :=
  ![u+1, b.val, i.val, u+2*(b.val+1), d.val-1-b.val, j.val]

/-- Every word of the two requests decodes to its unbounded natural number. In particular
no wrapping address or borrow changes a lookup in a valid block. -/
theorem requestWordExpr_eval {m g n : ℕ} (u : ℕ) (hu : u < 2*n)
    (a : Fin n) (h i j : Fin g) (b : Fin a.val)
    (z : BitSlot (recordWidth m g n) → Bool)
    (hz : fieldsOfBits z = pack (.inr ⟨a, h, b, i, j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n))
    (k : Fin 6) :
    wordValue z (requestWordExpr m g n u k) = requestValues u a b i j k := by
  let w := workingWidth m g n
  have hh := workingWidth_bound m g n
  have ha := a.isLt
  have hb := b.isLt
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have val (l : Fin 6) : wordValue z (rawWord w l) =
      (pack (.inr ⟨a,h,b,i,j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n)).word l := by
    rw [rawWord_value hw, hz]
  have hsplit : wordValue z (rawWord w 2) = b.val := val 2
  have hlayer : wordValue z (rawWord w 1) = a.val := val 1
  have hdouble := doubleWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hinc := incWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hc := constWord_value z w (u+2) (by dsimp [w]; omega)
  have hadd := addWord_value z (constWord w (u+2)) (doubleWord (rawWord w 2))
    (by rw [hc, hdouble, hsplit]; dsimp [w]; omega)
  have hsub := subWord_value z (rawWord w 1) (incWord (rawWord w 2)) (by rw [hinc, hlayer, hsplit]; omega)
  fin_cases k
  · exact constWord_value z w _ (by dsimp [w]; omega)
  · exact val 2
  · exact val 3
  · change wordValue z (addWord (constWord w (u+2)) (doubleWord (rawWord w 2))) = u+2*(b.val+1)
    rw [hadd, hc, hdouble, hsplit]
    omega
  · change wordValue z (subWord (rawWord w 1) (incWord (rawWord w 2))) = a.val-1-b.val
    rw [hsub, hlayer, hinc, hsplit]
    omega
  · exact val 4

/-- Every request bit has quadratic formula size even if its ripple carry is copied.
There are six words of these bits per row. -/
theorem requestWordExpr_size (m g n u : ℕ) (k : Fin 6) (j : Fin (workingWidth m g n)) :
    (requestWordExpr m g n u k j).size ≤ 300*(workingWidth m g n+1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have inc (i : Fin w) : ((incWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 16*w+22 :=
    sumWord_size_le true _ _ 1 (raw 2) (fun _ => le_rfl) i
  have hd (i : Fin w) : ((doubleWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 1 :=
    doubleWord_size_le _ 1 (raw 2) i
  have hsum := sumWord_size_le false _ _ 1 (con (u+2)) hd j
  have hsub := subWord_size_le (rawWord w 1) (incWord (rawWord w 2)) (16*w+22)
    (fun i => (raw 1 i).trans (by omega)) inc j
  change _ ≤ 300*(w+1)^2
  fin_cases k
  · change 1 ≤ _; nlinarith
  · exact (raw 2 j).trans (by nlinarith)
  · exact (raw 3 j).trans (by nlinarith)
  · exact hsum.trans (by nlinarith)
  · exact hsub.trans (by nlinarith)
  · exact (raw 4 j).trans (by nlinarith)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableAddressImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The four constructed arrays and the complement of their allocated workspace. -/
structure TableLayout.Image (l : TableLayout) (row : ℕ → TableRow) (before after : ℕ → ℕ) : Prop where
  /-- The square width table includes the unused lower triangle. -/
  widths : ∀ k < l.teams^2, after (l.widths+k) = l.pairWidth row l.count k
  /-- Record ordinals agree with the prefix before that record. -/
  ordinals : ∀ i < l.count, after (l.ordinals+i) = l.ordinal row i
  /-- Every oriented partner prefix is present. -/
  offsets : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
    after (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All oriented totals are present. -/
  totals : ∀ u < l.teams, ∀ v < l.teams,
    after (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- No memory outside the four output arrays was written. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x →
    ¬ l.contains .offsets x → ¬ l.contains .used x → after x = before x

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Concatenating the exterior strings gives exactly the exterior part of
the evaluated symbolic input tape, in its original order. -/
theorem flatten_exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (pins : Fin d → Bool) :
    (exteriorRows u j links).flatten =
      (List.ofFn fun off : Fin (R * link) => (exteriorSlot u j off).read pins links) := by
  rw [RAMTape.SuccessorFields.raw_eq_flatten]
  simp only [exteriorRows, exteriorSlot, Equiv.symm_apply_apply, InputSlot.read]

/-- The public skipped-rank formula is the inverse of the input layout's team omission. -/
theorem succAbove_partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) :
    u.succAbove (partnerRank u v hd) = v := by
  have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
  by_cases hv : v.val < u.val
  · have hs : (partnerRank u v hd).castSucc < u := by
      simpa only [Fin.lt_def, Fin.val_castSucc, partnerRank, ite_eq_left hv] using hv
    rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    exact Fin.ext (by simp [partnerRank, hv])
  · have hs : u ≤ (partnerRank u v hd).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, partnerRank, ite_eq_right hv]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hs]
    apply Fin.ext
    simp only [Fin.val_succ, partnerRank, ite_eq_right hv]
    omega

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Memory after the first `k` concrete write steps. -/
def preparedMemory (L : Layout) (guess : ℕ → Bool) (m : Memory w) : ℕ → Memory w
  | 0 => m
  | k+1 => nextMemory L k (preparedMemory L guess m k) (guess k)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Normalize the scratch and directory registers, retaining just the fields needed for
an interval. The table interpreter need not actually initialize these scratch words. -/
def Range.bank (r : Range w) (self : Word w) : Bank w := fun i =>
  match i.val with
  | 0 => self
  | 1 => 1
  | 8 => r.kind
  | 9 => r.teamA
  | 10 => r.teamB
  | 11 => r.width
  | 12 => r.source
  | 13 => r.dstA
  | 14 => r.dstB
  | 15 => r.ordinal
  | 16 => 0
  | _ => 0

/-- Selecting the team-side role only requires the public descriptor and the team number. -/
def Range.selected (r : Range w) (self : Word w) : Option (Option Role) :=
  decision.role (r.bank self)

/-- The number of payload bits handled by this team. -/
def Range.teamCost (r : Range w) (self : Word w) : ℕ :=
  (r.selected self).elim 0 (fun role => payloadCost role r.width.val)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Public directory address after consuming `i` rows with the indicated stride. -/
def cursorAt (base stride : Word w) (i : ℕ) : Word w :=
  base + i • stride

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARelayLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- Registers and memory retained between adjacent endpoint pairs. -/
def RelayState (l : TableLayout) (mem : ℕ → ℕ) (relay u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.mem = mem ∧ z.reg 21 = u ∧ z.reg 22 = relay

/-- The positive natural length used for each local quotient loop is computed
by the fixed scheduler code on the caller's own public width table. -/
def RelayLengthRuns {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (l : TableLayout)
    (mem : ℕ → ℕ) (relay : ℕ) (len : ℕ → ℕ → ℕ) : Prop :=
  ∀ u < l.teams, ∀ y < l.teams, ∀ s m, RelayState l mem relay u (.ofWords s m) → readings s 23 = y →
    BoundedRun pub macros scheduledLengthWord s m scheduledLengthWord.slots
      (fun z => RelayState l mem relay u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y)

/-- Cost of one iteration at a pair of endpoints. -/
def relayPairCost (n : ℕ) : ℕ := scheduledLengthWord.slots + (n * (relayBody.slots+1) + 2) + 1

/-- Cost of processing all upper-triangular pairs with the same first endpoint. -/
def relayRowCost (R : ℕ) (len : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  1 + ((∑ y ∈ Ico (u+1) R, (relayPairCost (len u y) + 1)) + 1) + 1

/-- Physical trace allowance including setup, both endpoint counters, all loop
guards and the actual quotient comparisons. -/
def relayCheckCost (R : ℕ) (len : ℕ → ℕ → ℕ) : ℕ :=
  tableSetup.slots + 4 + 1 + ((∑ u ∈ Ico 0 R, (relayRowCost R len u + 1)) + 1)

/-- Space for the two addresses actually accessed at each occupied quotient. -/
def RelayRooms (w R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y,
    LegRoom w pub mem u v y q ∧ LegRoom w pub mem y v u q

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    {l : TableLayout} (al : l.Allocated w) {mem : ℕ → ℕ} {v : ℕ} {len : ℕ → ℕ → ℕ}
    (lengths : RelayLengthRuns pub macros l mem v len) (room : RelayRooms w l.teams len (readings pub) mem v)

include al lengths room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookupFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

theorem repack {w a : ℕ} (z : Fin (w+a) → Bool) :
    prepend (z ∘ highPin w) (z ∘ lowPin a) = z := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prepend, highPin]
    · change (Fin.cons (α := fun _ => Bool) _ (prepend (fun j => z ((highPin w j).succ))
        (fun j => z ((lowPin a j).succ)))) j.succ = _
      rw [Fin.cons_succ]
      exact congrFun (ih (z ∘ Fin.succ)) j

/-- Decode a designated subset of the low-field pins after the address and tag. -/
def selectedPayload {p w : ℕ} (a : ℕ) (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    Fin p → Bool := fun j => z (lowPin a (pick j).succ)

/-- Reading the physical slice pins recovers the decoder used to prove lookup correctness. -/
theorem row_from_pins {a p w : ℕ} (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    fromWord w (selectedPayload a pick) z =
      ⟨value (z ∘ highPin (w+1)), z (lowPin a 0), selectedPayload a pick z⟩ := by
  let tag := z (lowPin a 0)
  let address := z ∘ highPin (w+1)
  let tail := fun j : Fin w => z (lowPin a j.succ)
  have hz : bits address tag tail = z := by
    have ht : Fin.cons tag tail = z ∘ lowPin a := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [bits, ht]
    exact repack z
  simpa only [hz] using fromWord_bits (selectedPayload a pick) address tag tail

variable {σ : Type*} [Fintype σ] {b a w p : ℕ}

/-- Sort and check all rows, selecting payload pins inside the low field. -/
noncomputable def lookupFrame (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    Frame σ Unit :=
  adjacentFrame (phases b le_rfl f) (fun i j => (i, highPin (w+1) j))
    (fun i => (i, lowPin a 0)) (fun i j => (i, lowPin a (pick j).succ))

/-- The actual sorted circuit accepts exactly the prescribed table reads, in their original
positions. The only inputs are the table data and requests, including proposed values. -/
theorem lookupFrame_eval (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w)
    (x : σ → Bool) (table : ℕ → Option (Fin p → Bool))
    (ht : TableSpec table (fun i => fromWord w (selectedPayload a pick) (fun j => f.eval x (i,j)))) :
    (lookupFrame f pick).eval x () = true ↔ ∀ i,
      table (value (fun j => f.eval x (i,highPin (w+1) j))) =
        some (fun j => f.eval x (i,lowPin a (pick j).succ)) := by
  rw [lookupFrame, adjacentFrame_eval]
  have hrows : pinRows (fun i j => (i, highPin (w+1) j)) (fun i => (i, lowPin a 0))
      (fun i j => (i, lowPin a (pick j).succ)) ((phases b le_rfl f).eval x) =
      fun i => fromWord w (selectedPayload a pick) (fun j => (phases b le_rfl f).eval x (i,j)) := by
    funext i
    rw [row_from_pins]
    rfl
  rw [hrows, checks_after_sort_iff f x w (selectedPayload a pick) table ht]
  simp only [row_from_pins, Function.comp_def]
  rfl

/-- Explicit gate cost of the complete sort, physical slice comparisons, and final conjunction. -/
theorem lookupFrame_size (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    (lookupFrame f pick).size ≤ f.size + b^2 * (2^b*(24*((w+1)+a)+1)) +
      2^b*(10*(a+p)+11)+2 := by
  apply (adjacentFrame_size _ _ _ _).trans
  have h := phases_size b le_rfl f
  omega

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchKeyPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

/-- Pointwise functions commute with binary field concatenation. -/
theorem map_prepend {α β : Type*} {a w : ℕ} (f : α → β)
    (high : Fin a → α) (low : Fin w → α) :
    f ∘ prepend high low = prepend (f ∘ high) (f ∘ low) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- Pointwise evaluation commutes with packing all three fields. -/
theorem map_bits {α β : Type*} {a w : ℕ} (f : α → β) (high : Fin a → α) (tag : α)
    (low : Fin w → α) : f ∘ bits high tag low = bits (f ∘ high) (f tag) (f ∘ low) := by
  simp only [bits, map_prepend]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The physical high-field pins are a left inverse to packing the high field. -/
theorem high_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ highPin w = high := by
  induction a with
  | zero => exact Subsingleton.elim ..
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- The physical low-field pins are a left inverse to packing the low field. -/
theorem low_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ lowPin a = low := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    exact congrFun (ih (fun k => high k.succ)) j

/-- All payload pins of a packed record read its original payload. -/
theorem selectedPayload_bits {a w : ℕ} (address : Fin a → Bool) (tag : Bool)
    (payload : Fin w → Bool) : selectedPayload a id (bits address tag payload) = payload := by
  funext j
  exact congrFun (low_prepend address (Fin.cons tag payload)) j.succ

/-- Every position of a concatenation has either a high-field or a low-field source. -/
theorem forall_prepend {α : Type*} {a w : ℕ} (P : α → Prop)
    (high : Fin a → α) (low : Fin w → α) (hh : ∀ i, P (high i)) (hl : ∀ j, P (low j)) :
    ∀ k, P (prepend high low k) := by
  induction a with
  | zero => exact hl
  | succ a ih => exact Fin.cases (hh 0) (ih (fun k => high k.succ) (fun k => hh k.succ))

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountEquations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

/-- When the ranks are the true positions of the sorted end markers, their arithmetic
equations determine the histogram uniquely, including keys with no occurrences. -/
theorem rankEquations_markerRank_iff {U : Type*} [Fintype U] {k : ℕ}
    (label : U → Fin k) (count : Fin k → ℕ) :
    RankEquations (markerRank label) count ↔ count = useCount label := by
  cases k with
  | zero =>
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  | succ k =>
    rw [rankEquations_succ_iff]
    simp only [markerRank_zero, markerRank_succ, Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨h₀, hs⟩
      funext i
      exact Fin.cases h₀.symm (fun j => (hs j).symm) i
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierMarkerSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {U P : Type*} {a b : ℕ}

/-- The numerical label obtained by reading the bits of one occurrence. -/
noncomputable def readLabel (z : MarkerPins U a b → Bool) (u : U) : Fin (2^a) :=
  numberWords a (fun j => z (.inl (u,j)))

noncomputable def rowWord (z : MarkerPins U a b → Bool) :
    Rows U (2^a) P → Fin ((b+1+a)+1) → Bool
  | .inl u => word false (fun j => z (.inl (u,j))) false (fun _ => false)
  | .inr (.inl i) => word false ((numberWords a).symm i) true (fun j => z (.inr (i,j)))
  | .inr (.inr _) => word true ((numberWords a).symm (zeroCode a)) false (fun _ => false)

theorem prepare_eval (row : Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (fun j => (prepare row j).eval z) = rowWord z row := by
  rcases row with u | i | p <;> exact word_map (StatementCircuit.Expr.eval z) ..

theorem word_size {σ : Type*} {a b : ℕ} (p m : Expr σ) (l : Fin a → Expr σ)
    (v : Fin b → Expr σ) (hp : p.size = 1) (hm : m.size = 1) (hl : ∀ i, (l i).size = 1)
    (hv : ∀ i, (v i).size = 1) (j : Fin ((b+1+a)+1)) : (word p l m v j).size = 1 := by
  have he := word_map StatementCircuit.Expr.size p l m v
  have hc : word (1 : ℕ) (fun _ : Fin a => 1) 1 (fun _ : Fin b => 1) = fun _ => 1 := by
    have hz := word_map (fun _ : Unit => (1 : ℕ)) () (fun _ : Fin a => ()) () (fun _ : Fin b => ())
    exact hz.symm
  change (StatementCircuit.Expr.size ∘ word p l m v) j = _
  rw [he, hp, hm, show StatementCircuit.Expr.size ∘ l = fun _ => 1 from funext hl,
    show StatementCircuit.Expr.size ∘ v = fun _ => 1 from funext hv, hc]

theorem prepare_size (row : Rows U (2^a) P) (j : Fin ((b+1+a)+1)) :
    (prepare row j).size = 1 := by
  rcases row with u | i | p <;> exact word_size _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl) j

theorem row_key (z : MarkerPins U a b → Bool) (row : Rows U (2^a) P) :
    value (rowWord z row) / 2^b = key (readLabel z) row := by
  rcases row with u | i | p
  · simp [rowWord, word_key, key, readLabel, numberWords]
  · simp [rowWord, word_key, key]
  · simp [rowWord, word_key, key, zeroCode]

theorem positionCheck_eval (i : Fin (2^b)) (z : Pins b ((b+1+a)+1) → Bool) :
    (positionCheck i).eval z = true ↔
      z (i,tagPin a b) = true → value (fun j => z (i,positionPin a b j)) = i.val := by
  have bitCheck (j : Fin b) :
      (if (numberWords b).symm i j then (.input (i,positionPin a b j) : Expr _)
        else .not (.input (i,positionPin a b j))).eval z = true ↔
        z (i,positionPin a b j) = (numberWords b).symm i j := by
    cases (numberWords b).symm i j <;> simp [StatementCircuit.Expr.eval]
  have whole : (∀ j, z (i,positionPin a b j) = (numberWords b).symm i j) ↔
      value (fun j => z (i,positionPin a b j)) = i.val := by
    rw [← value_encode i, (value_injective b).eq_iff, funext_iff]
  cases h : z (i,tagPin a b) <;> simp [positionCheck, StatementCircuit.Expr.eval, every_eval, h, bitCheck, whole]

theorem positionCheck_size (i : Fin (2^b)) : (positionCheck (a := a) i).size ≤ 3*b+4 := by
  apply Nat.le_trans ?_ (Nat.le_refl _)
  have hs := every_size (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i,positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit) 2 (fun j => by split <;> simp [StatementCircuit.Expr.size])
  dsimp [positionCheck, StatementCircuit.Expr.size] at *
  omega

variable [Fintype U] [Fintype P]

omit [Fintype P] in
theorem rowFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool)
    (i : Fin (2^b)) (j : Fin ((b+1+a)+1)) :
    ((Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)).eval z (i,j) =
      rowWord z (layout i) j := by
  have hi : (Frame.initial (id : MarkerPins U a b → MarkerPins U a b)).eval z = z :=
    funext fun v => Frame.initial_eval id z v
  simpa only [Frame.step_eval, hi] using congrFun (prepare_eval (layout i) z) j

/-- The guessed words passing the sorted-row checks are exactly the true marker ranks.
The permutation argument includes every copy of a repeated use row. -/
theorem markerFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (markerFrame layout).eval z () = true ↔
      ∀ i : Fin (2^a), value (fun j => z (.inr (i,j))) = markerRank (readLabel z) i := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  let s := phases b le_rfl f
  obtain ⟨π, hπ⟩ := phases_order f z
  let e := π.trans layout
  have wire (i j) : s.eval z (i,j) = rowWord z (e i) j :=
    (hπ i j).trans (rowFrame_eval layout z (π i) j)
  have hs : Monotone (fun i => key (readLabel z) (e i)) := by
    intro i j hij
    change key (readLabel z) (e i) ≤ key (readLabel z) (e j)
    rw [← row_key z (e i), ← row_key z (e j)]
    apply Nat.div_le_div_right
    have ei : rowWord z (e i) = fun v => s.eval z (i,v) := (funext (wire i)).symm
    have ej : rowWord z (e j) = fun v => s.eval z (j,v) := (funext (wire j)).symm
    rw [ei, ej]
    exact phases_monotone f z hij
  change ((s.step positionCheck).step (fun _ : Unit => every fun i => .input i)).eval z () = true ↔ _
  simp only [Frame.step_eval, every_eval, StatementCircuit.Expr.eval, positionCheck_eval]
  constructor
  · intro h i
    let u := e.symm (.inr (.inl i))
    have hu : e u = .inr (.inl i) := e.apply_symm_apply _
    have step := h u
    simp only [wire, hu, rowWord, word_tag, true_implies, word_position] at step
    exact step.trans (marker_rank_eq (readLabel z) e hs i)
  · intro h i
    rcases hi : e i with u | l | p
    · simp [wire, hi, rowWord]
    · simp only [wire, hi, rowWord, word_tag, true_implies, word_position]
      exact (h l).trans ((marker_rank_eq (readLabel z) e hs l).symm.trans
        (congrArg Fin.val (e.symm_apply_eq.mpr hi.symm)))
    · simp [wire, hi, rowWord]

omit [Fintype P] in
/-- The sole sort and all surrounding scans charge a polynomial in word width
per row. No loop over all parameters is performed for any occurrence. -/
theorem markerFrame_size (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    (markerFrame layout).size ≤ 2^b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) + 1 := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  have h₁ := Frame.step_size_le (Frame.initial id) (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2) 1
    (fun ij => (prepare_size _ _).le)
  change f.size ≤ _ at h₁
  simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, mul_one] at h₁
  have h₂ := phases_size b le_rfl f
  have h₃ := Frame.step_size_le (phases b le_rfl f) positionCheck (3*b+4) (fun i => positionCheck_size i)
  have h₄ := Frame.step_size_le ((phases b le_rfl f).step positionCheck) (fun _ : Unit => every fun i => .input i)
    (2 * 2^b + 1) (fun _ => every_size _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₃ h₄
  change _ ≤ _ at h₄
  exact h₄.trans (by nlinarith only [h₁,h₂,h₃])

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- The complete signed input word splits into the actual parser initialization segment,
interior bits and canonical trailing zero padding. -/
theorem Wiring.word_processorFields (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    List.ofFn (G.word pin ext int u j) =
      (G.processorFields u pin ext ibase hbase starbase).row j ++
        List.ofFn (fun i => (G.interior j i).elim false int) ++
        List.replicate (n-(2*(G.program.length+t) + R*link + inner)) false := by
  calc
    _ = G.input pin ext int u j := G.read_bits pin ext (fun _ => int) u j
    _ = _ := ?_
  have he := flatten_exteriorRows u j (assignments ext (fun _ (_ : Edge) => false)) pin
  change (exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))).flatten =
    List.ofFn (OAI.Computability.BorderVNP.TeamContraction.exteriorBit ext u j) at he
  simp only [Wiring.input, ProcessorFields.row, Wiring.processorFields, TeamTapeInput.inputData,
    List.append_assoc]
  rw [← he]
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScheduled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The actual row popped at the two word cursors, before any payload writes. -/
def tableRange {w : ℕ} (l : TableLayout) (m : Memory w) (i : ℕ) : Range w :=
  rangeAt m (cursorAt (Fin.ofNat _ l.records) 7 i) (cursorAt (Fin.ofNat _ l.ordinals) 1 i)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U P : Type*} {a b : ℕ}

/-- Decode a bit string for each occurrence as its numerical label. -/
noncomputable def useLabel (x : U × Fin a → Bool) (u : U) : Fin (2 ^ a) :=
  numberWords a (fun j => x (u, j))

variable [Fintype U] [Fintype P]

/-- The physical histogram test accepts exactly the true ranks and counts of the input labels. -/
theorem histogramFrame_eval (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (z : HistogramPin U a b → Bool) :
    (histogramFrame layout).eval z () = true ↔
      (∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
      (∀ i, pinValue (z ∘ Sum.inr) i true = useCount (useLabel (z ∘ Sum.inl)) i) := by
  have h₁ : (Frame.initial (rankPin : MarkerPins U a b → HistogramPin U a b)).eval z = z ∘ rankPin :=
    funext fun i => Frame.initial_eval rankPin z i
  have h₂ : (Frame.initial (Sum.inr : ArithmeticPin (2 ^ a) b → HistogramPin U a b)).eval z =
      z ∘ Sum.inr := funext fun i => Frame.initial_eval Sum.inr z i
  rw [histogramFrame, Frame.step_eval]
  simp only [StatementCircuit.Expr.eval, Bool.and_eq_true, Crossing.parallelFrame_eval_inl,
    Crossing.parallelFrame_eval_inr, Frame.subst_eval, h₁, h₂, markerFrame_eval, countArithmeticFrame_eval]
  change ((∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
    RankEquations (fun i => pinValue (z ∘ Sum.inr) i false) (fun i => pinValue (z ∘ Sum.inr) i true)) ↔ _
  apply and_congr_right
  intro h
  rw [funext h, rankEquations_markerRank_iff, funext_iff]

omit [Fintype P] in
/-- Explicit gate budget for one sort, one arithmetic pass, and the final conjunction. -/
theorem histogramFrame_size (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤
      2 ^ b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) +
        1300 * (2 ^ a + 1) * (b + 1) ^ 2 + 4 := by
  unfold histogramFrame
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Frame.subst_size, Frame.initial_size, zero_add, Crossing.parallelFrame_size,
    Fintype.card_unit, one_mul]
  have h₁ := markerFrame_size layout
  have h₂ := countArithmeticFrame_size (2 ^ a) b
  omega

theorem capacity (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Fintype.card U + 2 ^ a ≤ 2 ^ b := by
  have h := Fintype.card_congr layout
  simp only [Rows, Fintype.card_fin, Fintype.card_sum] at h
  omega

/-- In a valid padded layout there are at least as many slots as distinct labels.
Consequently the gate count is linear in the padded length times the cube of its bit width. -/
theorem histogramFrame_size_per_row (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤ 3000 * 2 ^ b * (b + 2) ^ 3 := by
  have hcap := capacity layout
  have hpow : 2 ^ a ≤ 2 ^ b := by omega
  have hab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hrows := Nat.two_pow_pos b
  have htwice : 2 ^ a + 1 ≤ 2 * 2 ^ b := by omega
  apply (histogramFrame_size layout).trans
  calc
    _ ≤ 2 ^ b * ((b+1+b+1) + b^2*(24*(b+1+b+1)+1) + (3*b+4)+2) +
        1300 * (2 * 2 ^ b) * (b+1)^2 + 4 := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem fits (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (label : U → Fin (2 ^ a))
    (i : Fin (2 ^ a)) (isCount : Bool) :
    (if isCount then useCount label i else markerRank label i) < 2 ^ b := by
  have h := capacity layout
  have rank : (Finset.univ.filter fun u => label u ≤ i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have count : (Finset.univ.filter fun u => label u = i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have := i.isLt
  cases isCount <;> simp only [Bool.false_eq_true, ite_false, ite_true, useCount, markerRank] <;> omega

/-- Unique numerical guess for fixed use-label pins, written in the same MSB-first
encoding read by the verifier. -/
noncomputable def canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) : ArithmeticPin (2 ^ a) b → Bool :=
  fun (i, isCount, j) => (numberWords b).symm
    ⟨if isCount then useCount (useLabel x) i else markerRank (useLabel x) i,
      fits layout (useLabel x) i isCount⟩ j

/-- Decoding either word of the canonical guess recovers the prescribed natural number. -/
theorem canonicalGuess_value (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (x : U × Fin a → Bool)
    (i : Fin (2 ^ a)) (isCount : Bool) :
    pinValue (canonicalGuess layout x) i isCount =
      if isCount then useCount (useLabel x) i else markerRank (useLabel x) i := by
  unfold pinValue canonicalGuess
  exact value_encode _

/-- Once the occurrence label bits are fixed, the whole circuit accepts precisely one
assignment to the guessed rank and count bits. -/
theorem histogramFrame_eval_iff_eq_canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) (g : ArithmeticPin (2 ^ a) b → Bool) :
    (histogramFrame layout).eval (Sum.elim x g) () = true ↔ g = canonicalGuess layout x := by
  rw [histogramFrame_eval]
  change ((∀ i, pinValue g i false = markerRank (useLabel x) i) ∧
    (∀ i, pinValue g i true = useCount (useLabel x) i)) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    funext ⟨i, s, j⟩
    have hv : pinValue g i s = pinValue (canonicalGuess layout x) i s := by
      rw [canonicalGuess_value]
      cases s
      · exact hr i
      · exact hc i
    exact congrFun (value_injective b hv) j
  · rintro rfl
    exact ⟨fun i => canonicalGuess_value layout x i false, fun i => canonicalGuess_value layout x i true⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- A child node reads its own disjoint profile slots. -/
def childGuess (g : Slot k G (n+1) → Bool) (i : Fin k) (j : Slot k G n) : Bool := g (.inl (i,j))

/-- Guesses at the current node are shared inputs to its physical layout transform. -/
def nodeGuess (g : Slot k G (n+1) → Bool) (j : G n) : Bool := g (.inr j)

variable (step : Steps k b W G)

/-- Read a compiled subtree's physical output state. -/
noncomputable def output (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) (w : W n) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inl w)

/-- Read a compiled subtree's single validity flag. -/
noncomputable def flag (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inr ())

theorem output_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    output step 0 (Nat.zero_le b) f x g = f.eval x := by
  have h : (Frame.initial (Sum.inl : σ → σ ⊕ Slot k G 0)).eval (Sum.elim x g) = x := funext fun j => Frame.initial_eval _ _ j
  funext j
  simp [output,compile,leaf,h]

theorem flag_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    flag step 0 (Nat.zero_le b) f x g = true := by
  simp [flag,compile,leaf,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

theorem restrict_eval (n : ℕ) (i : Fin k) (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    (Frame.initial (restrict n i)).eval (Sum.elim x g) = Sum.elim x (childGuess g i) := by
  funext p
  cases p <;> simp [restrict, childGuess]
  rfl

/-- Live local inputs at a nonleaf, expressed in terms of its already computed child outputs. -/
noncomputable def localInput (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) : LocalPins k (W n) (G n) → Bool :=
  Sum.elim (fun p => output step n (by omega) (fs p.1) x (childGuess g p.1) p.2) (nodeGuess g)

theorem output_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) (w : W (n+1)) :
    output step (n+1) hn fs x g w = (step n hn).eval (localInput step n hn fs x g) (.inl w) := by
  simp only [output,compile,combine_state,Frame.subst_eval,restrict_eval,localInput]
  rfl

theorem flag_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    flag step (n+1) hn fs x g = true ↔
      (∀ i, flag step n (by omega) (fs i) x (childGuess g i) = true) ∧
      (step n hn).eval (localInput step n hn fs x g) (.inr ()) = true := by
  simp only [flag,compile,combine_flag,Frame.subst_eval,restrict_eval,localInput,output]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical RoutingISA.CubeLengths VPVNP.MotifBase

variable {n d blocks K h : ℕ}

/-- The physical selector prefix followed by the checked crossing bits of a distinct pair. -/
def reserved (blocks K h : ℕ) (D : LengthDeclaration n d) (p : Symbols d) : ℕ :=
  rowSelectorBits n d blocks K h D.1 (Sym2.mk p.val.1 p.val.2) + D.2 (Sym2.mk p.val.1 p.val.2) D.1

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Exact bound for initialization from the occupied source and destination arrays. -/
def initTicks (l : Layout) := 63+6*l.cells+40*l.cableCount+13*l.deliveryCount+4*l.labels^2+5*l.labels

/-- Per-cell incident lists extracted from the actual initial cable triples. -/
def directoryRows (l : Layout) (m : ℕ → ℕ) (c : ℕ) : List LabelTrial.Incident :=
  incidents (cableAt l m) c l.cableCount

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelDirectoryTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Total cost of the fixed initializer followed by all candidate and commit passes. -/
def directoryTicks (l : Layout) (z : ℕ) (m : ℕ → ℕ) :=
  initTicks l + assignmentTicks RoutingISA.LabelTrial.setup.slots z l.cells
    (fun c => (directoryRows l m c).length)

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing

/-- Enumerate the occupied rows of a padded directory in increasing address order. -/
theorem exists_ordered_rows {E : Type*} [Fintype E] {c : ℕ} (addr : E ↪ Fin c) :
    ∃ (ord : E ≃ Fin (Fintype.card E)) (row : Fin (Fintype.card E) ↪o Fin c),
      ∀ e, row (ord e) = addr e := by
  classical
  let s := Finset.univ.map addr
  have hcard : s.card = Fintype.card E := by simp [s]
  let loc (e : E) : s := ⟨addr e, Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  have hloc : Function.Bijective loc := by
    constructor
    · intro e f h
      exact addr.injective (congrArg Subtype.val h)
    · rintro ⟨r, hr⟩
      obtain ⟨e, _, he⟩ := Finset.mem_map.mp hr
      exact ⟨e, Subtype.ext he⟩
  refine ⟨(Equiv.ofBijective loc hloc).trans (s.orderIsoOfFin hcard).symm.toEquiv,
    s.orderEmbOfFin hcard, fun e => ?_⟩
  change ((s.orderIsoOfFin hcard) ((s.orderIsoOfFin hcard).symm (loc e))).val = addr e
  rw [OrderIso.apply_symm_apply]

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell}
variable {l : Layout} {before mem : ℕ → ℕ}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
variable {code : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {enc : Label (n+1) d ↪ Fin l.alphabet}

/-- Physical interpretation of the input columns. Rows outside the crossings may
be internal to a cell or zero-width padding. -/
structure PhysicalRows (N : Network D P bits) (cell : N.Site → Cell) (l : Layout)
    (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m) (row : Fin m ↪o Fin l.count)
    (code : Cell ↪ ℕ) (label : Cell → Label (n+1) d) (enc : Label (n+1) d ↪ Fin l.alphabet) : Prop where
  /-- The live row retains both cell names and its width. A zero-width cable
  may instead occupy an internal or empty dummy row. -/
  cable : ∀ i,
    (l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
      l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
      l.width before (row i) = crossWidth N cell (ord.symm i)) ∨
    ((l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0) ∧
      crossWidth N cell (ord.symm i) = 0)
  /-- The cell table contains the chosen product-label code. -/
  labels : ∀ c, before (l.labels + code c) = (enc (label c)).val
  /-- All positive-width cables between distinct cells occur in the enumeration. -/
  holes : ∀ r : Fin l.count, r ∉ Set.range row →
    l.src before r = l.dst before r ∨ l.width before r = 0

variable (h : PhysicalRows N cell l before ord row code label enc)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPortIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

variable {R : ℕ}

/-- The low team occupies the false end and the high team occupies the true end. -/
def fieldTeam (b : Routing.Block (R+1)) : Bool → Fin (R+1)
  | false => b.val.1
  | true => b.val.2

/-- Each end is distinct from its partner. -/
theorem fieldTeam_ne (b : Routing.Block (R+1)) (s : Bool) :
    fieldTeam b s ≠ fieldTeam b (!s) := by
  cases s
  · exact b.property.ne
  · exact b.property.ne.symm

/-- The partner's local field rank, skipping the current team. -/
def fieldRank (b : Routing.Block (R+1)) (s : Bool) : Fin R :=
  Layout.partnerRank (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s)

/-- Decoding the rank reads the opposite end of the same physical field. -/
theorem succAbove_fieldRank (b : Routing.Block (R+1)) (s : Bool) :
    (fieldTeam b s).succAbove (fieldRank b s) = fieldTeam b (!s) :=
  Layout.succAbove_partnerRank ..

/-- Sorting the teams named by a field end recovers the original unordered block. -/
theorem blockOf_fieldTeam (b : Routing.Block (R+1)) (s : Bool) :
    Layout.blockOf (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s) = b := by
  cases s <;> apply Subtype.ext <;> simp [Layout.blockOf,fieldTeam,b.property,not_lt_of_gt b.property]

/-- Ordered cable ends are exactly the fields in the team-local partner order. -/
def endpointEquiv (R : ℕ) : Bool × Routing.Block (R+1) ≃ Fin (R+1) × Fin R where
  toFun x := (fieldTeam x.2 x.1, fieldRank x.2 x.1)
  invFun x :=
    let u := x.1
    let v := u.succAbove x.2
    (decide (v < u), Layout.blockOf u v (u.ne_succAbove x.2))
  left_inv := by
    rintro ⟨s,b⟩
    dsimp only
    simp only [succAbove_fieldRank]
    apply Prod.ext
    · cases s <;> simp [fieldTeam,b.property,not_lt_of_gt b.property]
    · exact blockOf_fieldTeam b s
  right_inv := by
    rintro ⟨u,k⟩
    let v := u.succAbove k
    have hne : u ≠ v := u.ne_succAbove k
    have hr : Layout.partnerRank u v hne = k := by
      apply Fin.succAbove_right_injective
      exact Layout.succAbove_partnerRank ..
    change (fieldTeam (Layout.blockOf u v hne) (decide (v < u)),
      fieldRank (Layout.blockOf u v hne) (decide (v < u))) = (u,k)
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewBlockAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

/-- Both named ends of a processor's physical direct link, in the local field order. -/
def physicalEnds (R r : ℕ) : Bool × (Routing.Block (R+1) × Fin r) ↪ Fin (R+1) × (Fin r × Fin R) where
  toFun x := (fieldTeam x.2.1 x.1, x.2.2, fieldRank x.2.1 x.1)
  inj' := by
    rintro ⟨s,b,i⟩ ⟨t,c,j⟩ h
    have hr := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => (x.1,x.2.2)) h
    have hp := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => x.2.1) h
    have hs : (s,b) = (t,c) := (endpointEquiv R).injective hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact congrArg (fun k => (s,b,k)) hp

variable {R r : ℕ}

/-- The address of offset zero of the field for the other team. -/
abbrev fieldStart (literal stride link : ℕ) :=
  endStart (physicalEnds R r) literal stride link

/-- The initial team and block hosting the indicated end of an occupied interval. -/
abbrev fieldBlock (literal stride link g : ℕ) :=
  endBlock (physicalEnds R r) literal stride link g

variable (literal stride link g : ℕ)

/-- Both original addresses use the same ordered offset within the physical field. -/
theorem fieldBlock_bit (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (s : Bool)
    (j : Fin (pieceWidth _ _ c)) :
    fieldBlock literal stride link g c s =
      (fieldTeam c.1.1 s, (c.1.2.val*stride + literal + (fieldRank c.1.1 s).val*link +
        (pieceOffset _ _ c j).val)/g) := by
  have h := pieceOffset_blocks _ _ c j
  cases s
  · exact Prod.ext rfl (congrArg Prod.fst h).symm
  · exact Prod.ext rfl (congrArg Prod.snd h).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATickBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Sum of the four native time bounds consumed by broadcast, public schedule,
zero padding, and the actual occupied relay comparisons. -/
def routingCheckTicks (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow) : ℕ :=
  f.readTicks + 256*((l.teams+1)^3+l.count+1) +
    f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses RoutingISA Function
open scoped Classical

/-- Extend bounded supplied IDs by one reserved report region per cell. -/
def reserveID {A : Type*} {M C : ℕ} (id : A ↪ Fin M) : (A ⊕ Fin C) ↪ Fin (M+C) where
  toFun a := ⟨numbered id a, by
    cases a with
    | inl a => change (id a).val < M+C; have := (id a).isLt; omega
    | inr c => change M+c.val < M+C; exact Nat.add_lt_add_left c.isLt _⟩
  inj' := fun _ _ e => (numbered id).injective (congrArg Fin.val e)

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Each group, ordered declaration pair and packed cell is visited once. -/
def ticks (l : Layout) := setup.slots + (Phase.init.ticks l + (Phase.shared.ticks l + Phase.data.ticks l))

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowLabelPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM

/-- Combined tick bound on the original sparse frame. -/
def labelPrefixCost (base : ℕ) (before : ℕ → ℕ) : ℕ :=
  let t := LabelIndex.layout base before
  LabelIndex.directoryTicks t (t.labels-1) before +
    (NativeIntervals.setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(NativeIntervals.cableStep.slots+1)))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableTriples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)
def label (e : Fin m) (left : Bool) (j : Fin k) : Expr (Work σ m n k) :=
  .input (.inr (.inl (if left then .inl e else .inr e),j))
def width (e : Fin m) (j : Fin w) : Expr (Work σ m n k) := .input (.inl (F.edgeWidth e j))

def column (hk : k ≤ b) (hw : w ≤ b) (i : Fin m) (c : Fin 3) : Fin b → Expr (Work σ m n k) :=
  if c = 0 then pad hk (label i true) else if c = 1 then pad hk (label i false) else pad hw (width F i)

/-- Decode the numerical triple from the genuine physical cell lookup and width column. -/
noncomputable def row (x : σ → Bool) (i : Fin m) : Cube.LabelIndex.Cable :=
  let a := data F x
  let l := a.loc (.inl (.inl i))
  let r := a.loc (.inl (.inr i))
  if l = r ∨ a.edge i = 0 then ⟨0,0,0⟩ else ⟨l,r,a.edge i⟩

/-- Interpret each of the three output words in the native ABI. -/
def get (r : Cube.LabelIndex.Cable) (c : Fin 3) := if c=0 then r.src else if c=1 then r.dst else r.width

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCorrect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

variable {σ : Type*} [Fintype σ] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)

/-- The actual circuits preparing the bottom bundles compute their respective leaf states. -/
def LeafState (x : σ → Bool) : (n : ℕ) → Leaves k (A 0) n → Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, f => rep 0 (f.eval x) a
  | n+1, a, fs => ∀ i, LeafState x n (a i) (fs i)

/-- Soundness and completeness together with the state at every node. In particular an invalid
ancestor cannot certify a transcript containing a malformed profile further down the tree. -/
theorem semantics (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (g : Slot k G n → Bool) :
    (flag step n hn fs x g = true ↔ ∃ q, g = encode C n hn a q) ∧
      ∀ q, g = encode C n hn a q → rep n (output step n hn fs x g) (state n hn a q) := by
  induction n with
  | zero =>
    constructor
    · exact ⟨fun _ => ⟨PUnit.unit, funext fun z => z.elim⟩, fun _ => flag_zero step fs x g⟩
    · intro q _
      rw [show output step 0 hn fs x g = fs.eval x from output_zero step fs x g]
      exact hl
  | succ n ih =>
    have hs (i : Fin k) := ih (by omega) (a i) (fs i) (hl i) (childGuess g i)
    let H (i : Fin k) := S.histories n (by omega) (a i)
    let y (i : Fin k) := output step n (by omega) (fs i) x (childGuess g i)
    let vals (c : ∀ i, (H i).Index) (i : Fin k) := state n (by omega) (a i) (c i)
    have splitC (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) (i : Fin k) :
        childGuess g i = encode C n (by omega) (a i) (q.1 i) := funext (fun j => congrFun he (.inl (i,j)))
    have splitG (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) :
        nodeGuess g = C.word n hn (vals q.1) q.2 := funext (fun j => congrFun he (.inr j))
    constructor
    · rw [flag_succ]
      constructor
      · rintro ⟨children,root⟩
        choose c hc using fun i => (hs i).1.mp (children i)
        have reps (i) : rep n (y i) (vals c i) := (hs i).2 (c i) (hc i)
        obtain ⟨q,hq⟩ := (correct.valid n hn (vals c) y (nodeGuess g) reps).mp root
        refine ⟨⟨c,q⟩,?_⟩
        funext j
        rcases j with ⟨i,l⟩ | l
        · exact congrFun (hc i) l
        · exact congrFun hq l
      · rintro ⟨q,he⟩
        have hchild (i) := splitC q he i
        have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (hchild i)
        exact ⟨fun i => (hs i).1.mpr ⟨q.1 i, hchild i⟩,
          (correct.valid n hn (vals q.1) y (nodeGuess g) reps).mpr ⟨q.2,splitG q he⟩⟩
    · intro q he
      have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (splitC q he i)
      have hout : output step (n+1) hn fs x g = fun j =>
          (step n hn).eval (Sum.elim (fun p => y p.1 p.2) (nodeGuess g)) (.inl j) := funext (output_succ step n hn fs x g)
      rw [hout]
      exact correct.next n hn (vals q.1) y (nodeGuess g) q.2 reps (splitG q he)

/-- Bijection from the genuine dependent histories to exactly the accepted static guesses. -/
noncomputable def acceptedEquiv (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) :
    (S.histories n hn a).Index ≃ {g : Slot k G n → Bool // flag step n hn fs x g = true} :=
  let f := fun q : (S.histories n hn a).Index => (⟨encode C n hn a q,
    (semantics C rep step correct n hn a fs x hl _).1.mpr ⟨q,rfl⟩⟩ :
      {g : Slot k G n → Bool // flag step n hn fs x g = true})
  Equiv.ofBijective f ⟨fun _ _ he => encode_injective C n hn a (congrArg Subtype.val he),
    fun g => by
      obtain ⟨q,hq⟩ := (semantics C rep step correct n hn a fs x hl g.val).1.mp g.property
      exact ⟨q,Subtype.ext hq.symm⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- The local word of an outer epoch is exactly its full inner profile bit tree. -/
def flatWord (C : Codec S G) (c : Fin (k^b) → A 0) (q : (flatChoice S c).Index) : Slot k G b → Bool :=
  encode C b le_rfl (leavesEquiv k (A 0) b c) q

omit [∀ j, Fintype (G j)] in
theorem flatWord_injective (C : Codec S G) (c : Fin (k^b) → A 0) : Function.Injective (flatWord C c) :=
  encode_injective C b le_rfl _

theorem flat_leaf_state {σ : Type*} [Fintype σ] (rep : Represents A W) (n : ℕ)
    (x : σ → Bool) (c : Fin (k^n) → A 0) (f : Fin (k^n) → Frame σ (W 0))
    (hr : ∀ i, rep 0 ((f i).eval x) (c i)) :
    LeafState rep x n (leavesEquiv k (A 0) n c) (leavesEquiv k (Frame σ (W 0)) n f) := by
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    exact fun i => ih (fun j => c (copyIndex k n (i,j))) (fun j => f (copyIndex k n (i,j))) (fun j => hr _)

/-- Guard and successor specification for the outer traversal, derived from its actual inner
node frames. The guess bits encode precisely one summand of the complete adaptive epoch. -/
theorem flatEpoch_correct (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (c : Fin (k^b) → A 0) (y : Fin (k^b) → W 0 → Bool)
    (hy : ∀ i, rep 0 (y i) (c i)) (g : Slot k G b → Bool) :
    let raw := Sum.elim (fun p : Fin (k^b) × W 0 => y p.1 p.2) g
    ((flatEpoch step).eval raw (.inr ()) = true ↔ ∃ q, g = flatWord C c q) ∧
    ∀ q, g = flatWord C c q → rep b (fun j => (flatEpoch step).eval raw (.inl j)) ((flatChoice S c).term q) := by
  intro raw
  let x := fun p : Fin (k^b) × W 0 => y p.1 p.2
  let f := fun i : Fin (k^b) => Frame.initial (fun j : W 0 => (i,j))
  have hs (i) : (f i).eval x = y i := funext (Frame.initial_eval _ _)
  have hl := flat_leaf_state rep b x c f (fun i => (hs i).symm ▸ hy i)
  exact semantics C rep step correct b le_rfl _ _ x hl g

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightPhysicalSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- Rational joint cost of a symbol, using its actual incident shared lists,
incoming deliveries and original padded wire slots. -/
def jointCost (blocks b K h : ℕ) (D : LengthDeclaration n l.groups)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ) (s : Fin l.groups) : ℚ :=
  (incidentWidth blocks K h D s : ℚ) + (incomingWidth label recv w D.1 s : ℚ) +
    (groupRaw (blocks*(h*b)) D.1 s : ℚ)/1000000

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalGreedyTally
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks b h K s B D r : ℕ} {Cell A : Type*} [Fintype A]

/-- The integral weight word charged to the group entering the first-minimum schedule.
Addresses outside the group list have zero weight. -/
def declarationWeight (blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ) (k : ℕ) : ℕ :=
  if hk : k < d then TeamNative.scaledWeight (incidentWidth blocks K h decl ⟨k,hk⟩)
    (incomingWidth label recv dataWidth decl.1 ⟨k,hk⟩) (groupRaw (blocks*(h*b)) decl.1 ⟨k,hk⟩)
  else 0

/-- Group ownership in the physical schedule generated from the unique passing declaration. -/
def greedyOwner (r b s : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ)
    (select : Packet n d blocks → Selector n K h) (g : Fin d) : Fin (r+1) :=
  let i := chosen b s select
  let decl : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  TeamNative.owner r (declarationWeight blocks b K h decl label recv dataWidth) g.val

theorem loads_congr (r k : ℕ) (f g : ℕ → ℕ) (he : ∀ j < k, f j = g j) :
    TeamNative.loads r f k = TeamNative.loads r g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TeamNative.loads,ih (fun j hj => he j (by omega)),he k (by omega)]

section Network
variable {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {Param Gadget E : Type*} [Fintype Param] [Fintype Gadget] [Field E]

end Network
end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchPrewire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- The visible values of the actual physical team, including the designated pin bits. -/
def publicBits (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin r × Fin (publicWidth G)) : Bool :=
  ((G.processorFields team pin ext 0 0 0).row u.1)[u.2.val]'(by
    rw [(G.processorFields team pin ext 0 0 0).row_length u.1]
    simpa [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm, two_mul] using u.2.isLt)

/-- The rewired Boolean input recovers the signed processor word on every
combination of actual private links, global exterior links and pin. -/
theorem source_read (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (privateBits : Edge → Bool) (j : Fin r) (i : Fin n) :
    (source G j i).elim (Sum.elim (publicBits G team pin ext) privateBits) id =
      G.word pin ext privateBits team j i := by
  let row := (G.processorFields team pin ext 0 0 0).row j
  have len : row.length = publicWidth G := by
    change ((G.processorFields team pin ext 0 0 0).row j).length = _
    rw [(G.processorFields team pin ext 0 0 0).row_length j]
    simp [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset]
    omega
  have h := G.word_processorFields team j pin ext privateBits 0 0 0
  change List.ofFn (G.word pin ext privateBits team j) = row ++ _ ++ _ at h
  have hi := congrArg (fun l : List Bool => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hi
  change some (G.word pin ext privateBits team j i) = _ at hi
  by_cases hv : i.val < publicWidth G
  · simp only [source, dite_eq_left hv, Sum.elim_inl, publicBits]
    rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hi
    exact (Option.some.inj hi).symm
  · by_cases he : i.val-publicWidth G < inner
    · simp only [source, dite_eq_right hv, dite_eq_left he]
      rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.getElem?_append_right (by omega), len, List.getElem?_eq_getElem (by simpa using he),
        List.getElem_ofFn] at hi
      cases heq : G.interior j ⟨i.val-publicWidth G,he⟩ <;> simpa [heq] using (Option.some.inj hi).symm
    · simp only [source, dite_eq_right hv, dite_eq_right he, Sum.elim_inr, id_eq]
      rw [List.getElem?_append_right (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.length_append, len, List.length_ofFn, List.getElem?_eq_getElem (by
          simp only [List.length_replicate]
          change i.val - (publicWidth G+inner) < n-(publicWidth G+inner)
          have := i.isLt; omega), List.getElem_replicate] at hi
      exact (Option.some.inj hi).symm

variable {X Y W I : Type} {s : ℕ}

theorem read_ref (f : Projection Bool X Y) (a : Y → Bool) (w : Fin s → Bool) (v : Ref Bool X s) :
    (v.subst f id).read id a w = v.read id (fun i => (f i).elim a id) w := by
  cases v with
  | var i => cases h : f i <;> simp [Ref.read,Ref.subst,h]
  | const | gate => rfl

theorem run_gates (f : Projection Bool X Y) (p : BooleanTranscript.Program X s) (a : Y → Bool) :
    (gates f p).run a = p.run (fun i => (f i).elim a id) := by
  induction p with
  | nil => rfl
  | snoc p g ih => cases g <;> simp [gates, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, read_ref]

/-- Evaluation of the physical gate table uses the actual substituted bits. -/
theorem circuit_eval (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) (a : Y → Bool) :
    (circuit f c).eval a = c.eval (fun i => (f i).elim a id) := by
  simp [circuit,BooleanTranscript.Circuit.eval,run_gates,read_ref]

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction

/-- Each processor keeps two distinct fields of width `w`, for the literal
(left summand) and the additional pin input (right summand). -/
abbrev FreePort (R r w : ℕ) := Fin (R+1) × Fin r × (Fin w ⊕ Fin w)

/-- Team, processor and bit position of the physical public input. -/
abbrev PublicPort (R r w link : ℕ) := Fin (R+1) × Fin r × Fin (2*w+R*link)

abbrev RowField (R w link : ℕ) := Fin w ⊕ ((Fin R × Fin link) ⊕ Fin w)

def rowFieldEquiv (R w link : ℕ) : RowField R w link ≃ Fin (2*w+R*link) :=
  ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

def portFields (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ Fin (R+1) × Fin r × RowField R w link where
  toFun
    | .inl (u,j,.inl a) => (u,j,.inl a)
    | .inl (u,j,.inr a) => (u,j,.inr (.inr a))
    | .inr (s,b,j,z) =>
      let ends := endpointEquiv R (s,b)
      (ends.1,j,.inr (.inl (ends.2,z)))
  invFun
    | (u,j,.inl a) => .inl (u,j,.inl a)
    | (u,j,.inr (.inr a)) => .inl (u,j,.inr a)
    | (u,j,.inr (.inl (k,z))) =>
      let ends := (endpointEquiv R).symm (u,k)
      .inr (ends.1,ends.2,j,z)
  left_inv := by
    rintro (⟨u,j,a | a⟩ | ⟨s,b,j,z⟩)
    · rfl
    · rfl
    · dsimp only
      simp
  right_inv := by
    rintro ⟨u,j,a | (⟨k,z⟩ | a)⟩
    · rfl
    · dsimp only
      simp
    · rfl

/-- Every public port is either a free literal/pin slot or one of the two
ordered ends of a bit of the original global exterior assignment. -/
def publicPortEquiv (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ PublicPort R r w link :=
  (portFields R r w link).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (rowFieldEquiv R w link)))

variable {R r w link : ℕ}

/-- The two physical occurrences of an exterior bit share their processor
index and their offset within the partner field. -/
theorem publicPortEquiv_exterior (s : Bool) (b : Routing.Block (R+1)) (j : Fin r) (z : Fin link) :
    publicPortEquiv R r w link (.inr (s,b,j,z)) = (fieldTeam b s,j,
      ⟨w+((fieldRank b s).val*link+z.val),by
        have h := (finProdFinEquiv (fieldRank b s,z)).isLt
        change z.val + link*(fieldRank b s).val < R*link at h
        rw [Nat.mul_comm link, Nat.add_comm z.val] at h
        omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (z.val + link*(fieldRank b s).val) = w + ((fieldRank b s).val*link+z.val)
  rw [Nat.mul_comm link, Nat.add_comm z.val]

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreeGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- One surviving input word per team and original site, in team-major order. -/
abbrev FreeBlock (R V : ℕ) := Fin (R+1) × Fin V

/-- Original public row and slot within the team, including exterior fields. -/
def teamOrdinal (p : PublicPort R r w link) : Fin (r*(2*w+R*link)) := finProdFinEquiv p.2

/-- The numerical slot in a team's processor array. -/
theorem teamOrdinal_val (p : PublicPort R r w link) :
    (teamOrdinal p).val = p.2.1.val*(2*w+R*link)+p.2.2.val := by
  simp only [teamOrdinal,finProdFinEquiv_apply_val]
  ac_rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchPrewireBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {X Y I W J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J] {s : ℕ}

/-- Rewiring keeps all gate and weight sites. When private edge names and public
slots fit in the original input count, the physical bit volume can only decrease. -/
theorem rewire_volume (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (w : J → W) (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (BooleanLayout.layout (circuit (projection f) c) (fun j => Sum.inr (w j))).network.bitVolume ≤
      (BooleanLayout.layout c w).network.bitVolume := by
  unfold Crossing.Network.bitVolume
  rw [Layout.volume_eq,Layout.volume_eq, Layout.uses_eq, Layout.uses_eq]
  simp only [BooleanLayout.layout, Layout.ofArguments, BooleanLayout.Hidden, Fintype.card_sum]
  omega

/-- The actual frame, boundary and comparator variables of one physical team
fit in its interior slot budget. No edge is introduced for a zero clamp. -/
theorem tape_edges_le (r k w e W : ℕ) (hr : 0 < r) :
    Fintype.card (Wires.Edge r k w e W) ≤ r * Wires.innerWidth r k w e W := by
  let d := Nat.clog 2 r
  have hc := (TeamSorting.padding_lt_twice hr).le
  change 2^d ≤ 2*r at hc
  have h₁ := Nat.mul_le_mul_right (Wires.frameWidth k w) (Nat.sub_le r 1)
  have h₂ := Nat.mul_le_mul_right (5*W) ((Nat.sub_le (2^d) 1).trans hc)
  have h₃ := Nat.mul_le_mul_left (RAMLayout.layerCount d)
    (Nat.mul_le_mul_right (RAMLayout.blockBits (2^e) W) hc)
  simp only [Wires.Edge, Wires.SortEdge, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  change (r-1)*Wires.frameWidth k w +
    ((2^d-1)*(5*W) + Fintype.card (RAMLayout.Layer d)*(2^d*RAMLayout.blockBits (2^e) W)) ≤ _
  rw [Fintype.card_congr (RAMLayout.layerEquiv d), Fintype.card_fin]
  refine (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)).trans ?_
  change r*Wires.frameWidth k w + (2*r*(5*W) + RAMLayout.layerCount d*(2*r*RAMLayout.blockBits (2^e) W)) ≤
    r*(2*Wires.frameWidth k w + 2*(10*W + TeamTapeInputRoute.comparisonSize d e W))
  simp only [RAMLayout.layerCount, RAMLayout.blockBits, TeamTapeInputRoute.comparisonSize]
  nlinarith [Nat.zero_le (r * Wires.frameWidth k w),
    Nat.zero_le ((d+1).choose 2 * r * 2^e * W), Nat.zero_le (r * W)]

/-- The original slot count covers the active public leaves and all shared
private variables before any routing, with the actual padded input width. -/
theorem card_public_private_le {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t d link inner n Edge) (he : Fintype.card Edge ≤ r*inner) :
    Fintype.card (Fin r × Fin (publicWidth G)) + Fintype.card Edge ≤ Fintype.card (Fin r × Fin n) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.add_le_add_left he _).trans ((Nat.mul_add ..).symm.le.trans
    (Nat.mul_le_mul_left r G.fits))

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchPrewireValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript
open scoped BigOperators Classical

variable {X Y I W J A : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J]
    [CommSemiring A] {s : ℕ} (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (weighted : J → W) (weight : J → Bool → A)

/-- Free public slots, private team links and clamps assign each original query bit. -/
def readInput (y : Y → Bool) (privateBits : I → Bool) (x : X) : Bool :=
  (f x).elim (Sum.elim y privateBits) id

/-- The rewired physical network sums each interior wire assignment exactly once.
Repeated uses in the old query refer to the same bit of that assignment. -/
theorem rewire_value (y : Y → Bool) :
    let c' := circuit (projection f) c
    let w' : J → I ⊕ W := fun j => Sum.inr (weighted j)
    (BooleanLayout.layout c' w').network.value
      ((BooleanLayout.layout c' w').tables (BooleanLayout.factor c' weight)) (fun i _ => y i) =
    ∑ h : I → Bool, (BooleanLayout.layout c weighted).network.value
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight))
      (fun i _ => readInput f y h i) := by
  dsimp only
  rw [BooleanLayout.value_eq]
  simp_rw [BooleanLayout.value_eq]
  let term (p : (I → Bool) × (W → Bool)) :=
    if c.eval (Sum.elim (readInput f y p.1) p.2) then ∏ j, weight j (p.2 (weighted j)) else 0
  trans ∑ p, term p
  · apply Finset.sum_equiv (Equiv.sumArrowEquivProdArrow I W Bool) (fun _ => by simp)
    intro z _
    rw [circuit_eval]
    have he : (fun i : X ⊕ W => (projection f i).elim (Sum.elim y z) id) =
        Sum.elim (readInput f y (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
      funext i
      rcases i with x | w
      · rcases h : f x with yi | b
        · rcases yi with y' | p <;> simp [projection,readInput,h]
        · simp [projection,readInput,h]
      · rfl
    rw [he]
    rfl
  · rw [Fintype.sum_prod_type]

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Filter

/-- Tick allowance of the histogram, first-minimum assignment and capacity check. -/
def checkedTicks (l : Layout) (teams : TeamNative.Layout) :=
  ticks l + TeamNative.assignmentTicks teams +
    (TeamBudget.setup.slots+(teams.r+1)*(TeamBudget.row.slots+1)+1)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexFold
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Bank address of the actual packet at its globally stable ordinal. -/
def bankAt (base stride : ℕ) (p : Packet n d blocks) := base + packetIndex p * stride

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

/-- Canonical serialization of site data, stable endpoint IDs, and cable widths. -/
noncomputable def layoutInput (k w : ℕ) (data : Fin S → B → Bool) : Inputs B S E k w → Bool
  | .inl (s,b) => data s b
  | .inr (i,.inl j) => (storedWidth N rows dummy i).testBit (w-1-j.val)
  | .inr (i,.inr (side,j)) => (storedSite N site rows dummy i side).val.testBit (k-1-j.val)

/-- It suffices to bound the widths of occupied rows when serializing the padded network. -/
theorem represents_layoutInput (data : Fin S → B → Bool) (fit : S ≤ 2^k)
    (hwidth : ∀ e, N.width e < 2^w) :
    Represents N site rows dummy (layoutInput N site rows dummy k w data) := by
  constructor
  · intro i side
    exact (ParseRecords.bigValue_testBit k _).trans (Nat.mod_eq_of_lt ((storedSite N site rows dummy i side).isLt.trans_le fit))
  · intro i
    refine (ParseRecords.bigValue_testBit w _).trans (Nat.mod_eq_of_lt ?_)
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      change (Packing.Names.layout N rows dummy).width (slot N rows e) < 2^w
      rw [width_slot]
      exact hwidth e
    · rw [storedWidth, (unused_row N rows dummy i hi).2.2]
      exact Nat.two_pow_pos _

variable [Fintype B]

variable {x : Inputs B S E k w → Bool}

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePipeline
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {u o b w : ℕ}

/-- The gate program, input addresses, validity address, and row-major output addresses. -/
def packet (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) : List (Word w) :=
  payload w base start t.circuit src ++ GeometryOutput.referenceWords w base t

/-- The physical start state of the reconstruction table. The circuit description is
present in actual literal fields and the profile inputs are read through the public
source-address list. This precondition places no decoded advice in scratch. -/
structure PhysicalInput (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The parser's field sizes agree with the broadcast program. -/
  dimensions : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride
  /-- Actual time-zero words for the processor fields with geometry stripes installed. -/
  literal : (a.install P (serialized (packet (w := w) base start t src))).ContainsInput m
  /-- The physical input frame. -/
  broadcast : f.At (readings pub) (readings m)
  /-- The geometry stripe's start, per-processor length, dense base, word count and width. -/
  stripe : a.At w (readings pub) (readings m)
  /-- The count agrees with the serialized gate and output-address payload. -/
  count : a.words = GeometryOutput.packetCount u t.size o b
  /-- The unpacker's true directory (frame words 98–101). -/
  pack : GeometryAdvicePrepare.frame98 pub m a.dense start (GeometryOutput.packetCount u t.size o b)
  /-- Output array directory (frame words 104–108). -/
  output : l.loaded pub m
  /-- The circuit's actual public inputs. -/
  sources : ∀ i, m (src i) = wordBit w (x i)
  /-- Copying geometry advice preserves every profile input. -/
  disjoint : ∀ i, src i < a.dense ∨ a.dense+a.words*w ≤ src i

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator CellDispatch TeamPrivateTape VPVNP.BurstRAM

variable {w : ℕ}

/-- A path of the private compiler on the tape dimensions of the installed generator. -/
abbrev CompilerPath (generate : Fragment IO) (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate))
    (Option Bool) (tapeCount generate) PrivateCell.symbolWidth w

/-- Exact machine, input and output fields required of a clocked path on a compact burst. -/
structure PathSpec (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (p : CompilerPath generate w) : Prop where
  /-- The private tape symbols have the fixed blank/bit representation. -/
  alphabet : p.alphabet = PrivateCell.alphabet
  /-- Input words are loaded as binary digits. -/
  digit : p.digit = some
  /-- The decoder starts with the burst in the environment stack. -/
  inputTape : p.inputTape = tapePorts generate (.inl .env)
  /-- The fixed program contains the decoder, generator and signed evaluator. -/
  table : p.table = tapeTable generate
  /-- The first instruction enters the decoder. -/
  start : p.start = entry generate
  /-- The path is loaded from the live burst. -/
  inputWords : p.words = words
  /-- The run consumes the complete private choice string. -/
  choices : p.choices = bits
  /-- Rejecting halts have sign zero. -/
  sign : TeamPrivateCall.sign p.sign = s
  /-- One native clock tick remains for the final halt check. -/
  within : p.time < nativeClock n

theorem spec_unique {generate : Fragment IO} {n words bits s}
    {a b : CompilerPath generate w} (ha : PathSpec generate n words bits s a)
    (hb : PathSpec generate n words bits s b) : a = b := by
  cases a with
  | mk aa ad ai atb ast aw an ab az au ar =>
    cases b with
    | mk ba bd bi btb bst bw bn bb bz bu br =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := ha
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := hb
      obtain ⟨rfl,rfl,rfl⟩ := CellDispatch.unique_run ar br
      rfl

/-- The machine returns a sign exactly when there is a unique replayable physical
path on the supplied burst, within the installed native clock. -/
theorem execute_iff_unique_path (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) :
    execute generate n words bits = some s ↔
      ∃! p : CompilerPath generate w, PathSpec generate n words bits s p := by
  constructor
  · intro result
    unfold execute at result
    cases ev : TeamPrivateCall.evaluate (trackTable PrivateCell.alphabet (tapeTable generate))
        (nativeClock n) (entry generate) (inputTracks generate words) bits with
    | none => simp [ev] at result
    | some o =>
      obtain ⟨z, u⟩ := o
      have hs : TeamPrivateCall.sign z = s := by simpa only [ev, Option.map_some, Option.some.injEq] using result
      obtain ⟨t, ht, r⟩ := TeamPrivateCall.evaluate_spec ev
      let p : CompilerPath generate w :=
        ⟨PrivateCell.alphabet, some, tapePorts generate (.inl .env), tapeTable generate, entry generate,
          words, t, bits, z, u, r⟩
      have h : PathSpec generate n words bits s p := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hs,ht⟩
      exact ⟨p,h,fun q hq => spec_unique hq h⟩
  · rintro ⟨p,h,_⟩
    have run := p.run
    rw [h.alphabet, h.digit, h.inputTape, h.table, h.start, h.inputWords, h.choices] at run
    have ev := TeamPrivateCall.evaluate_of_run run h.within
    change TeamPrivateCall.evaluate _ _ _ (inputTracks generate words) bits = some _ at ev
    simp only [execute, ev, Option.map_some, h.sign]

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open ParseBatchSort CellAddressCircuit VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Starting addresses for the geometry result ABI at frame words 6, 87, 64 and 65. -/
structure Bases where
  /-- Cable triples. -/
  cables : ℕ
  /-- Source and destination relative offsets. -/
  ends : ℕ
  /-- Canonical supplied sizes. -/
  supplied : ℕ
  /-- Scratch counters initialized to zero. -/
  counters : ℕ
  /-- Private original-site placement pairs. -/
  privatePairs : ℕ
  /-- Live grouped-port placement pairs. -/
  livePairs : ℕ

/-- All addresses are public offsets from the output allocation. -/
def bases (origin m C J : ℕ) : Bases :=
  let ends := origin+m*3
  let sizes := ends+m*2
  let counters := sizes+C
  let pp := counters+C
  ⟨origin,ends,sizes,counters,pp,pp+J*2⟩

/-- Values exported by the complete public geometry program at its actual native addresses. -/
structure Image (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) (origin : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Original cable order and normalized columns. -/
  cable : ∀ (i : Fin m) (c : Fin 3), mem (origin+i.val*3+c.val) = CableTriples.get (CableTriples.row F x i) c
  /-- The routing suffix's explicit physical word addressing. -/
  columns : ∀ (i : Column m C J A), mem ((bases origin m C J).ends+(order i).val) = entry F old ports x i

variable {F} {old : Fin J → Fin s} {ports : Fin A → Fin n} {x : σ → Bool} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image F old ports x origin mem)

include h

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

/-- Global assignment, packet bank and singleton reservation as seen by this team. -/
structure Data (n d blocks b h K s : ℕ) where
  /-- Chosen grouping coordinate. -/
  axis : Fin (n+1)
  /-- Absolute packet-bank base. -/
  packetBase : ℕ
  /-- Absolute singleton-bank base. -/
  singleBase : ℕ
  /-- Selector of each globally indexed packet. -/
  select : Packet n d blocks → Selector n K h
  /-- Packet demand words in the physical assignment. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Packet supply words in the physical assignment. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool
  /-- Singleton words indexed by their actual label pair and ordinal. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

variable (A : Data n d blocks b h K s)

/-- Address of a real singleton slot in the linear product-label-pair bank. -/
def Data.singleAddr (q : SingleSlot n d blocks (h*b)) :=
  A.singleBase+(code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val

/-- Address of the packet bank used by this team's vertex lookups. -/
def Data.packetAddr (p : Packet n d blocks) := bankAt A.packetBase (bankWidth n b h K s) p

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type} {bits : P → ℕ} {Team Param Gadget E : Type*}
    [Fintype Team] [Fintype Param]

/-- The conditioned table and its original power words, on a prescribed
public network. The choice of the underlying network is external to the
private entries and is fixed by the adaptive geometry. -/
structure Tracked (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) where
  /-- The passing or rejection record and scalar counts at every local input. -/
  tags : N.Tables (Entry Param Gadget)
  /-- Individual original power positions remain available at their owning boxes. -/
  words : PowerWords Team Param Gadget b N tags

namespace Tracked

variable {N : Network D P bits}

variable {k : ℕ} {I : Type} [Fintype I] {B : Type} [Fintype B] {l l' : ℕ}
    [Field E] [NeZero D] (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    {child : Fin k → PlacedPack D P bits E I l} (step : PlacedStep m B l' child)
    (input : ∀ i, Tracked Team Param Gadget b (child i).pack.layout)

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridExternal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- A site may read each of its old external bits at its numbered location in a
public word owned by that same site. -/
def externalTables (aligned : ∀ p, owner (lane p).1 = N.attach p) {R : Type*} (t : N.Tables R) :
    (N.packExternal width owner).Tables R := fun v a x =>
  t v a (fun p _ => x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2)

/-- Put copy-number slices side by side in each physical group word. -/
def externalCopyEquiv (b : ℕ) : Fin b × ((a : A) × Fin (width a)) ≃
    ((a : A) × Fin (b*width a)) where
  toFun p := ⟨p.2.1,finProdFinEquiv (p.1,p.2.2)⟩
  invFun p := ((finProdFinEquiv.symm p.2).1,⟨p.1,(finProdFinEquiv.symm p.2).2⟩)
  left_inv := by rintro ⟨i,a,k⟩; simp
  right_inv := by rintro ⟨a,k⟩; exact congrArg (Sigma.mk a) (finProdFinEquiv.apply_symm_apply k)

/-- Live fine ports in all copies are still injected, even with partially empty groups. -/
def repeatLane (b : ℕ) : Fin b × P ↪ ((a : A) × Fin (b*width a)) :=
  ((Function.Embedding.refl _).prodMap lane).trans (externalCopyEquiv width b).toEmbedding

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- External interval grouping only changes the argument reader of the same local
tables. Every selected power retains its original host site and fine bit value. -/
def PowerWords.packExternal {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (N.packExternal width owner)
      (N.externalTables width lane owner aligned tags) where
  site := words.site
  selected := N.externalTables width lane owner aligned words.selected
  located := fun v a _ w hw => words.located v a _ w hw
  exact := fun v a _ => words.exact v a _

/-- Transport the tagged physical term with its original named uses to the interval
port layout. -/
def Tracked.packExternal (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (N.packExternal width owner) :=
  ⟨N.externalTables width lane owner aligned t.tags,t.words.packExternal width lane owner aligned⟩

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSiteLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

omit [Fintype P] in
/-- Each real equality box and its two ends are charged at a true endpoint of the preceding
hop. The terminal hop in the upper bound may contribute an additional record. -/
theorem equality_load (r : SiteRoutes p I d L) (expanded : Bool) (b : I → Deck (d+1))
    (e : p.layout.Edge) :
    (∑ j : Fin ((r.routes h).interior e), if productAddress d (r.physical h (.inr ⟨e,j⟩)) = b then
      1+2*recordCost expanded (p.layout.width e) else 0) ≤
    3 * ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      recordCost expanded (p.layout.width e) else 0 := by
  by_cases he : r.active e
  · let n := (r.routes h).interior e
    have hn : n+1 = hopCount L h := by simp [n,routes,he,hopCount]
    let F (i : Fin (hopCount L h)) :=
      if r.sourceAddress e * endCarry d (r.moveCode e,i) = b then recordCost expanded (p.layout.width e) else 0
    have hf (j : Fin n) : productAddress d (r.physical h (.inr ⟨e,j⟩)) =
        r.sourceAddress e * endCarry d (r.moveCode e,(finCongr hn) j.castSucc) := by
      rw [r.physical_equality he,hopAddress]
      simp [moveCode,he,endCarry,sourceAddress]
      rfl
    calc
      _ ≤ ∑ j : Fin n, 3*F (finCongr hn j.castSucc) := by
        apply sum_le_sum
        intro j _
        rw [hf j]
        dsimp only [F]
        split_ifs
        · unfold recordCost; omega
        · simp
      _ ≤ ∑ i : Fin (n+1), 3*F (finCongr hn i) := by rw [Fin.sum_univ_castSucc]; omega
      _ = ∑ i : Fin (hopCount L h), 3*F i := Equiv.sum_comp (finCongr hn) (fun i => 3*F i)
      _ = _ := (mul_sum _ _ _).symm
  · have : IsEmpty (Fin ((r.routes h).interior e)) := by
      have hz : (r.routes h).interior e = 0 := by simp [routes,he]
      rw [hz]
      infer_instance
    rw [Finset.sum_of_isEmpty]
    exact Nat.zero_le _

/-- The actual `localRecords` for both modes of §6, retaining all old payloads and
histories, satisfies a bound independent of level and pack size. -/
theorem localRecords_subdivided_le (r : SiteRoutes p I d L) (expanded : Bool)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (old : ∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (r.origin v) = a) ≤ M) (b : I → Deck (d+1)) :
    localRecords (p.layout.subdivide (r.routes h)) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) (fun v => productAddress d (r.physical h v) = b) ≤
      (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*M := by
  classical
  let w (e : p.layout.Edge) := recordCost expanded (p.layout.width e)
  let rows := sourceRows r.sourceAddress r.moveCode (fun e => (w e : ℝ))
  have hpos := sourceRows_nonneg r.sourceAddress r.moveCode (fun e => Nat.cast_nonneg (w e))
  have hrow (a : I → Deck (d+1)) : sourceMass rows a ≤ (M:ℝ) := by
    rw [show rows = _ by rfl,sourceMass_rows]
    have he : testedWidth w (fun e => r.sourceAddress e = a) ≤ M := by
      apply le_trans _ (old a)
      unfold localRecords
      change testedWidth w (fun e => r.sourceAddress e = a) ≤
        _ + testedWidth w (fun e => r.sourceAddress e = a) + _ + _
      omega
    unfold testedWidth at he
    have he' : (∑ e, if r.sourceAddress e = a then w e else 0) ≤ M := by
      convert! he using 2 with e
      split_ifs <;> rfl
    exact_mod_cast he'
  have hz := slotMass_le_max rows (endCarry (h := h) d) hpos hrow b
  change slotMass (sourceRows r.sourceAddress r.moveCode (fun e => (w e:ℝ))) _ b ≤ _ at hz
  rw [slotMass_rows] at hz
  have hZ : (∑ e, ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      w e else 0) ≤ Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h))*M := by
    exact_mod_cast hz
  rw [subdivision_records_eq]
  have horig : (fun v => productAddress d (r.physical h (.inl v)) = b) =
      fun v => reduceMove d (r.origin v) = b := by
    funext v
    change (productAddress d (r.site v) = b) = _
    rw [r.address_site]
  rw [horig]
  have hadd := sum_le_sum (s := (univ : Finset p.layout.Edge)) (fun e _ => r.equality_load (h := h) expanded b e)
  rw [← mul_sum] at hadd
  rw [add_mul,one_mul,mul_assoc]
  have final := Nat.add_le_add (old b) (hadd.trans (Nat.mul_le_mul_left 3 hZ))
  convert! final using 2
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryOuterCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open scoped Classical

variable {k T : ℕ} {A : ℕ → Type*}
    (epoch : ∀ t, (Fin k → A t) → ProfileSum (A (t+1)))
    (good : ∀ t, A t → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (bottom : {a // good 0 a})

theorem erase_repeat {X : Type*} {p : X → Prop} (x : {a // p a}) (n : ℕ) :
    Capacity.eraseLeaves n (repeatLeaf k x n) = repeatLeaf k x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public bounded-state verifier retains the entire original outer pack expansion.
The equivalence preserves the computed pack including its routing records. -/
theorem outer_bounded_indices :
    let S := Capacity.restrict (outerSystem T epoch) good closed
    let a := repeatLeaf k bottom T
    ∃ idx : (S.histories T le_rfl a).Index ≃ (packHistory bottom.val epoch T).Index,
      ∀ q, (packHistory bottom.val epoch T).term (idx q) = (state (S := S) T le_rfl a q).val := by
  intro S a
  have he := Capacity.history_equiv (outerSystem T epoch) good closed T le_rfl a
  rw [show Capacity.eraseLeaves T a = _ from erase_repeat bottom T] at he
  obtain ⟨f,hf⟩ := he
  exact ⟨f.trans (outerEquiv bottom.val epoch T le_rfl),fun q =>
    (outerEquiv_state bottom.val epoch T le_rfl (f q)).trans (hf q)⟩

variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {σ : Type*} [Fintype σ]
    (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (step : Steps k T W G)
    (ok : LocalCorrect C (fun j z a => rep j z a.val) step)
    (f : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (f.eval x) bottom.val)

include base in
theorem leaf_repeated (n : ℕ) : LeafState (fun j z a => rep j z (a : {s // good j s}).val) x n
    (repeatLeaf k bottom n) (repeatLeaf k f n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact fun _ => ih

/-- Fixed guessed bits above admissible leaves encode every original physical branch exactly
once, even when the mathematical factory accepts arbitrarily large packs on other inputs. -/
noncomputable def acceptedOuterBounded :
    (packHistory bottom.val epoch T).Index ≃
      {g : Slot k G T → Bool // flag step T le_rfl (repeatLeaf k f T) x g = true} :=
  (outer_bounded_indices epoch good closed bottom).choose.symm.trans
    (acceptedEquiv C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x (leaf_repeated good bottom rep f x base T))

/-- On the accepted word for a genuine branch the circuit yields its original routed pack. -/
theorem acceptedOuterBounded_state (q : (packHistory bottom.val epoch T).Index) :
    rep T (output step T le_rfl (repeatLeaf k f T) x
      ((acceptedOuterBounded epoch good closed bottom C rep step ok f x base q).val))
      ((packHistory bottom.val epoch T).term q) := by
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  have he := (outer_bounded_indices epoch good closed bottom).choose_spec (idx.symm q)
  change (packHistory bottom.val epoch T).term (idx (idx.symm q)) = _ at he
  rw [idx.apply_symm_apply q] at he
  rw [he]
  exact (semantics C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) _).2 (idx.symm q) rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewGlobalRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- The site block of each stored end exists inside the public array of sites. -/
theorem fieldBlock_lt (V : ℕ) (hg : 0 < g) (fit : literal + R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (a : Bool) :
    (fieldBlock literal stride link g c a).2 < V := by
  let j : Fin (pieceWidth _ _ c) := ⟨0,pieceWidth_pos _ _ c⟩
  rw [fieldBlock_bit literal stride link g c a j]
  apply (Nat.div_lt_iff_lt_mul hg).mpr
  have h₁ := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 a).isLt)
  have h₂ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt c.1.2.isLt)
  have h₃ := (pieceOffset _ _ c j).isLt
  rw [Nat.succ_mul] at h₁ h₂
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Subdivision preserves the exact tensor and bounds both modes of the physical record count
with one catalog-dependent constant. -/
theorem initial_tensor_records [Fintype P] [CommSemiring R] (prior payload : p.layout.Site → ℕ) :
    (s.subdivided h).tensor = p.tensor ∧
    ∀ (expanded : Bool) (M : ℕ), (∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (s.origin v) = a) ≤ M) →
      ∀ b, 1 + localRecords (s.subdivided h).layout expanded
        (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => productAddress d (s.physical h v) = b) ≤
        (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*(1+M) := by
  refine ⟨s.tensor_subdivided h,?_⟩
  intro ex M hold b
  have hr := s.localRecords_subdivided_le (h := h) ex prior payload M hold b
  apply (Nat.add_le_add_left hr 1).trans
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalGroupedCopies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing
open scoped Classical BigOperators

variable {D copies exp : ℕ} {Team Param Gadget P A H : Type}
    [Fintype Team] [Fintype Param] [Fintype H]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Install named tables on a public directory proved to be the same network. -/
def castLayout (eqn : N = M) (t : Tracked Team Param Gadget exp N) :
    Tracked Team Param Gadget exp M := eqn ▸ t

variable {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Each bottom copy has its own fine private assignment. The public directory
groups its lanes with all other copies belonging to the same physical tile. -/
noncomputable def groupedCopies (hidden : Fin copies → H) :
    Tracked (Fin copies × Team) Param Gadget exp (N.groupedRepeat width owner copies) :=
  let tags := fun i => (base (hidden i)).tags
  let pack : Tracked (Fin copies × Team) Param Gadget exp (N.repeatGrid copies) :=
    ⟨repeatedTags tags,PowerWords.repeated tags (fun i => (base (hidden i)).words)⟩
  pack.packExternal _ (Network.repeatLane width lane copies) owner (fun p => aligned p.2)

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- For every live port, the public slot address uses the full block width
`ceil(slots / card G)` and the original live ordinal. -/
theorem slotPlace_attach (p : P) :
    N.slotPlace input inject order slots fit (N.attach p) =
      order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1 := by
  unfold slotPlace slotIndex
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,siteOrder_attach]
  rfl

end Crossing.Network

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G J : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

variable (N : Network D P bits) (inject : Function.Injective N.attach) (slots : ℕ) (fit : n ≤ slots)

/-- A sparse initial segment of live leaves has exactly the same route guarantee as
the full initial slot layout. The vertex budget also bounds all nonleaf blocks. -/
theorem routed_public_slots (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.slotIndex input inject slots fit
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    by_cases used : v ∈ Set.range idx
    · obtain ⟨w,rfl⟩ := used
      simpa only [idx.injective.eq_iff] using degree w
    · have missing (w : N.Site) : idx w ≠ v := fun eq => used ⟨w,eq⟩
      simp [missing]
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.slotPlace input inject order slots fit
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e),fun g => ?_⟩
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  have hcap : 3*(blockWidth slots (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G)) ≤
      endpointBudget slots s (Fintype.card G) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route step invStep p left right e (mid e) g)).trans
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (endpointBudget slots s (Fintype.card G)) h)
  simp only [Nat.cast_add,Nat.cast_one]
  gcongr

/-- The final geometry, port directory and neighbor widths have precisely their
publicly prescribed values after all the choices of private paths. -/
theorem grid_eq_public_slots [Fintype J] (s h : ℕ) :
    N.cayleyGrid (N.slotPlace input inject order slots fit) position step
      (cableWidth G (endpointBudget slots s (Fintype.card G)) h) =
        publicGridSlots position step input order bits slots fit s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGridSlots
  congr 1
  funext p
  exact N.slotPlace_attach input inject order slots fit p

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- View of the actual routing table at a particular realized row count. -/
def Layout.table (l : Layout) (frame count : ℕ) :=
  TableLayout.reserve frame l.records l.teams l.maxRows count

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteWrittenRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA RoutingISA.Transmission TeamContraction VPVNP.BurstRAM
open Packing.Directory (Row)

variable {q a R : ℕ}

/-- Rank by increasing upper endpoint and then lower endpoint, as in the physical suffix. -/
def rank (p : Symbols q) : Fin (q.choose 2) :=
  ⟨p.val.2.val.choose 2+p.val.1.val,by
    have next := Nat.choose_le_choose 2 p.val.2.isLt
    rw [SharedRows.choose_succ_two] at next
    have lt : p.val.1.val < p.val.2.val := p.property
    omega⟩

theorem rank_injective : Function.Injective (rank (q := q)) := by
  intro p r h
  have eqn : p.val.2.val.choose 2+p.val.1.val = r.val.2.val.choose 2+r.val.1.val := congrArg Fin.val h
  have hp : p.val.1.val < p.val.2.val := p.property
  have hr : r.val.1.val < r.val.2.val := r.property
  have right : p.val.2.val = r.val.2.val := by
    rcases lt_trichotomy p.val.2.val r.val.2.val with hl|he|hg
    · have next := Nat.choose_le_choose 2 hl
      rw [SharedRows.choose_succ_two] at next
      omega
    · exact he
    · have next := Nat.choose_le_choose 2 hg
      rw [SharedRows.choose_succ_two] at next
      omega
  rw [right] at eqn
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel eqn)) (Fin.ext right))

/-- Public ordinals of the two consecutive types of records. -/
noncomputable def ordinal (dataCount q : ℕ) :
    Fin dataCount ⊕ Symbols q ≃ Fin (dataCount+q.choose 2) :=
  let pairs := Equiv.ofBijective (rank (q := q)) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rank_injective,(Owned.card_symbols q).trans (Fintype.card_fin _).symm⟩)
  ((Equiv.refl _).sumCongr pairs).trans finSumFinEquiv

/-- The four common scheduling columns of one populated data row. -/
def dataRow (owner : ℕ → Fin (R+1)) (r : Row) : TableRow := ⟨1,r.team,(owner r.cell).val,r.width⟩

/-- A real shared row has the two greedy group owners and the full reserved length. -/
def sharedRow (blocks K h : ℕ) (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (p : Symbols q) :
    TableRow := ⟨0,(group p.val.1).val,(group p.val.2).val,SharedRows.reserved blocks K h D p⟩

/-- Common semantic table at every physical team; ordinals beyond the published count are unused. -/
noncomputable def combinedRow (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (i : ℕ) : TableRow :=
  if hi : i < data.length+q.choose 2 then
    ((ordinal data.length q).symm ⟨i,hi⟩).elim (fun k => dataRow owner data[k.val]) (sharedRow blocks K h D group)
  else ⟨0,0,0,0⟩

variable (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
variable (D : LengthDeclaration a q) (group : Fin q → Fin (R+1))

theorem atOrdinal (e : Fin data.length ⊕ Symbols q) :
    combinedRow data owner blocks K h D group (ordinal data.length q e).val =
      e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group) := by
  simp only [combinedRow,dite_eq_left (ordinal data.length q e).isLt,Fin.eta,Equiv.symm_apply_apply]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridLanes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))

theorem local_records_one (v : N.Site) :
    localRecords N false (fun _ => 0) (fun _ => 0) (· = v) = 1+N.bitDegree v := by
  rw [degree_eq]
  simp only [localRecords,testedWidth,boxCost,recordCost, Bool.false_eq_true, ite_false,
    Nat.add_zero,Nat.zero_add,card_eq_sum_ones,sum_filter]
  simp only [sum_ite_eq',mem_univ,ite_true]
  omega

/-- A loop has two port incidences and only one shared tensor argument. Thus the number
of one-bit input lanes of a table is at most the incidence degree used by Lemma 2.3. -/
theorem lane_count_le (unit : ∀ e, N.width e = 1) (v : N.Site) :
    Fintype.card (CellBox.Lane N v) ≤ N.bitDegree v := by
  rw [degree_eq]
  simp only [CellBox.Lane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,unit,
    sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,Fintype.card_subtype]
  apply Nat.add_le_add_right
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hs : N.src e = v <;> by_cases hd : N.dst e = v <;> simp [hs,hd]

/-- Every physical cable of a routed trivalent batch is still a bit cable, and every
equality box has two port incidences. The incidence count of an old site is preserved. -/
theorem trivalent_subdivide (tri : N.Trivalent) (routes : N.WireRoutes) :
    (N.subdivide routes).Trivalent := by
  refine ⟨fun e => tri.1 e.1, fun v => ?_⟩
  have hr := BorderVNP.Cover.subdivision_records_eq N routes false (fun _ => 0)
    (fun _ => 0) (· = v)
  have hs := (N.subdivide routes).local_records_one v
  have hz : (Sum.elim (fun _ : N.Site => 0) (fun _ : (e : N.Edge) × Fin (routes.interior e) => 0)) =
      (fun _ => (0:ℕ)) := by funext i; cases i <;> rfl
  rw [hz] at hr
  replace hr := hs.symm.trans hr
  cases v with
  | inl a =>
    have he : (fun i : N.Site => (Sum.inl i : (N.subdivide routes).Site) = .inl a) = (· = a) := by
      funext i; simp
    erw [he,local_records_one] at hr
    simp only [reduceCtorEq,ite_false,sum_const_zero,Nat.add_zero] at hr
    have hd := tri.2 a
    omega
  | inr p =>
    have hs : localRecords N false (fun _ => 0) (fun _ => 0)
        (fun i => (Sum.inl i : (N.subdivide routes).Site) = .inr p) = 0 := by
      simp [localRecords,testedWidth]
    erw [hs,Nat.zero_add] at hr
    have hh : (∑ q : (e : N.Edge) × Fin (routes.interior e), if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0) = 3 := by
      simp [recordCost]
    let cost (q : (e : N.Edge) × Fin (routes.interior e)) := if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0
    have htot := (Fintype.sum_sigma cost).symm.trans hh
    have h3 : 1 + (N.subdivide routes).bitDegree (.inr p) = 3 := by
      apply hr.trans
      apply Eq.trans _ htot
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro j _
      dsimp only [cost]
      split <;> split <;> simp_all [recordCost]
      exact ‹¬_› rfl
    omega

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {R r w link g D : ℕ} {P : Type}
    {N M : Network D P (fun _ => 1)} {physical : PublicPort R r w link ≃ P}

/-- The initial block of a fine public processor slot, in team-local order. -/
def rawBlock (g : ℕ) (p : PublicPort R r w link) : Fin (R+1) × ℕ :=
  (p.1, (p.2.1.val*(2*w+R*link) + p.2.2.val)/g)

/-- The real final vertex occupied by each original input block. -/
structure BlockHosts (N : Network D P (fun _ => 1)) (physical : PublicPort R r w link ≃ P) (g : ℕ) where
  /-- Vertex where the original team and block are read. -/
  host : Fin (R+1) × ℕ → N.Site
  attach : ∀ p, N.attach (physical p) = host (rawBlock g p)

/-- Actual live cable intervals, obtained by cutting each processor's
partner field at the site-block boundaries at both ends. -/
abbrev Cables (R r w link g : ℕ) :=
  Pieces (fieldStart (R := R) (r := r) w (2*w+R*link) link) g link

/-- Number of ordered bit positions in the physical cable interval. -/
abbrev cableWidth (c : Cables R r w link g) := pieceWidth _ _ c

/-- The exterior bit named by each physical cable and offset. -/
noncomputable def cableBits (R r w link g : ℕ) :
    (Σ c : Cables R r w link g, Fin (cableWidth c)) ≃ Exterior R r link :=
  (pieceBits _ g).trans (Equiv.prodAssoc _ _ _)

/-- The actual pairing at the terminal host, with literals and pins still free. -/
noncomputable def BlockHosts.bundle (h : BlockHosts N physical g) :
    Bundle N (FreePort R r w) (Cables R r w link g) cableWidth where
  ports := ((Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)).trans physical
  endpoint c side := h.host (fieldBlock w (2*w+R*link) link g c side)
  atEnd c side j := by
    change N.attach (physical (publicPortEquiv R r w link
      (.inr (side,c.1.1,c.1.2,pieceOffset _ _ c j)))) = _
    rw [h.attach, publicPortEquiv_exterior, fieldBlock_bit w (2*w+R*link) link g c side j]
    simp only [rawBlock, Nat.add_assoc]

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridFineCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))
variable {C : Type} (cell : N.Site → C) (c : C)

abbrev Endpoint := P ⊕ N.Edge × Bool

def endpoint : Endpoint N → N.Site :=
  Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1)

noncomputable def endpointAt :
    N.InsideEdge cell c ⊕ Supplied N cell c → {e : Endpoint N // cell (endpoint N e) = c}
  | .inl e => ⟨.inr (e.val,false),e.property.1⟩
  | .inr (.inl e) =>
    if hs : cell (N.src e.val.val) = c then ⟨.inr (e.val.val,false),hs⟩
    else ⟨.inr (e.val.val,true),e.property.resolve_left hs⟩
  | .inr (.inr p) => ⟨.inl p.val,p.property⟩

omit [Fintype P] in
theorem endpointAt_inj : Function.Injective (endpointAt N cell c) := by
  let key : Endpoint N → P ⊕ N.Edge := Sum.elim Sum.inl (fun e => Sum.inr e.1)
  have hk (z : N.InsideEdge cell c ⊕ Supplied N cell c) :
      key (endpointAt N cell c z).val = (match z with
        | .inl e => .inr e.val
        | .inr (.inl e) => .inr e.val.val
        | .inr (.inr p) => .inl p.val) := by
    rcases z with z | (z | z)
    · rfl
    · by_cases hs : cell (N.src z.val.val) = c <;> simp [endpointAt,hs,key]
    · rfl
  rintro (a | (a | a)) (b | (b | b)) h <;> have he := congrArg (key ∘ Subtype.val) h <;>
    simp only [Function.comp_apply,hk,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at he ⊢
  · exact Subtype.ext he
  · exact False.elim (b.val.property (he ▸ a.property.1.trans a.property.2.symm))
  · exact False.elim (a.val.property (he.symm ▸ b.property.1.trans b.property.2.symm))
  · exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext he

/-- The fine cell bank stores each guessed and supplied bit at most once per actual
incident endpoint. Thus every trivalent routed cell fits into three words per fine site. -/
theorem stride_le_sites (tri : N.Trivalent) :
    GridBoxes.stride N cell c ≤ 3 * Fintype.card {v : N.Site // cell v = c} := by
  let S := univ.filter fun v => cell v = c
  have hu (p : Supplied N cell c) : suppliedWidth N cell c p = 1 := by
    rcases p with e | p
    · exact tri.1 _
    · rfl
  have hsize : GridBoxes.stride N cell c = Fintype.card (N.InsideEdge cell c ⊕ Supplied N cell c) := by
    simp only [GridBoxes.stride,guessedSize,suppliedSize,tri.1,hu,sum_const,card_univ,nsmul_eq_mul,
      mul_one,Fintype.card_sum,Nat.cast_id]
  rw [hsize]
  apply (Fintype.card_le_of_injective _ (endpointAt_inj N cell c)).trans
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset (Endpoint N)) S (endpoint N)
  simp only [S,mem_filter,mem_univ,true_and] at hf
  rw [Fintype.card_subtype,← hf]
  have hdeg (v : N.Site) : (univ.filter fun e => endpoint N e = v).card ≤ 3 := tri.2 v
  calc
    _ ≤ ∑ _v ∈ S, 3 := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp [S,Fintype.card_subtype,Nat.mul_comm]

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ i, step i = (step j)⁻¹}
    {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) {s h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h)

omit [Fintype P] in
/-- Ordered initial placement and all private route choices meet the same integral cap. -/
theorem routed_capacity (hv : Fintype.card N.Site ≤ s) (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // GridPlacement.cell position r v = g} ≤
      siteCapacity (Fintype.card G) slots s h := by
  rw [routed_site_count]
  apply Nat.add_le_add (occupancy_slots N input inject order slots fit hv g) (r.visits g)

/-- The complete live per-copy bank fits in this public capacity before private staging
or reported-use suffixes are attached. -/
theorem routed_stride (tri : N.Trivalent) (hv : Fintype.card N.Site ≤ s) (g : G) :
    GridBoxes.stride (N.subdivide (wireRoutes position r)) (GridPlacement.cell position r) g ≤
      3*siteCapacity (Fintype.card G) slots s h :=
  (stride_le_sites _ _ g (N.trivalent_subdivide tri _)).trans (Nat.mul_le_mul_left 3
    (routed_capacity N input inject order slots fit position r hv g))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- Native clock for the powers, static header, compact decoder and aggregation. -/
def publicBootCost (a : CubeArena.Layout) (saved : ℕ) :=
  (16+5*(a.n+1))+(a.header.cost a.n (selectorWidth a.n a.K a.h)+
    (HeaderDecode.cost (a.header.decoder saved) + HeaderTotals.cost (a.n+1) (a.header.d*a.header.d)))

/-- Binary coordinate and row-field checks on a possibly malformed declaration. -/
def declarationInRange {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (decl.2 pair j) < cap+1

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedHistoryBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CellMacro.Generator CompactMachine

theorem choice_length {Q : Type*} {d : ℕ} {P : TeamPrivateTape.Table Q d}
    {n q t bs out u} (run : TeamPrivateFragment.Run P n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => exact le_rfl
  | one _ _ ih => exact Nat.le_succ_of_le ih
  | two _ _ _ ih => exact Nat.succ_le_succ ih

theorem scan_bounds {w n : ℕ} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (f : Frame) (m : Memory w) (cap : ∀ i < f.count, (m (f.address i)).val=f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2)) (i : ℕ) (xs : List (Option Outcome))
    (span : i+xs.length ≤ f.count) (ad : f.Admitted m (install gen n routines) i xs) :
    ∀ e ∈ f.scanTrace m i xs, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
  induction xs generalizing i with
  | nil => simp [Frame.scanTrace,tick,TeamTranscript.Action.extra]
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := ad
    have hi : i < f.count := by simp at span; omega
    have tail := ih (i+1) (by simp at span; omega) rest
    have head : ∀ e ∈ f.rowTrace m i x, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      by_cases own : (m (f.address i)).val = f.team
      · rw [Frame.Valid,ite_eq_left own] at valid
        obtain ⟨o,rfl,_,ok⟩ := valid
        rw [install,Function.update_self] at ok
        obtain ⟨p,hp,_⟩ := (execute_iff_unique_path ..).mp ok
        have b : o.1.length ≤ n^25 := by
          rw [← hp.choices]
          exact (choice_length p.run).trans (time_le_of_lt_nativeClock hp.within)
        simp [Frame.rowTrace,tick,loadEvent,Frame.callEvent,Frame.burst,TeamTranscript.Action.extra,b]
        simpa using cap i hi own
      · have empty : x = none := by simpa [Frame.Valid,own] using valid
        subst x
        simp [Frame.rowTrace,tick,loadEvent,TeamTranscript.Action.extra]
    exact fun e he => (List.mem_append.mp he).elim (head e) (tail e)

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePhaseLimits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Within

variable {w : ℕ} {es fs : List (TeamRAM.Event w)} {t u b c : ℕ}

end TeamContraction.Within

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

end RoutingISA

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator
open OAI.Computability.BorderVNP.RoutingISA.TypedBatch (scan_bounds)
open scoped BigOperators Classical
variable {w : ℕ}

/-- The actual cost of traversing the cell directory, with the real burst length in each owned row. -/
def privateDirectoryTicks (pub : Arg → Word w) (m : Memory w) : ℕ :=
  let f := Frame.ofMemory pub m
  let owned := f.ownedRows m 0 f.count
  17+7*f.count+4*owned.length+(owned.map fun j => (m (f.address j+2)).val).sum

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSiteExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube

def sameStorage {D : ℕ} {P : Type*} {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) : Storage N M := eqn ▸ Storage.id N

variable {D m rounds k : ℕ} [NeZero D] {E Team Param Gadget P : Type} [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

namespace SiteReplay

variable (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

end SiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay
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

set_option maxHeartbeats 2000000 in
/-- One selected dense step, including the actual second row sort on its saved result,
inherits the per-tile cap with its prepared record factor times the fan-in. -/
theorem savedRecordFactor (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (r j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveData S i c q r) ex (C*k*T) := by
  let result := (F.stage i c).result e q
  let prior := (F.stage i c).resultPrior e q (fun j => (r j).prior)
  let payload := (F.stage i c).resultPayload e q (fun j => (r j).payload)
  have cap := cert q ex (fun j => (r j).prior) (fun j => (r j).payload) (T-1) (fun j t => by
    have ht := old j t
    have he : localRecords (view i.val (c j)).pack.layout ex (r j).prior (r j).payload
        (fun v => productAddress (depth i.val) ((view i.val (c j)).site v) = t) ≤ T-1 := by omega
    convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  let test (v : result.pack.layout.Site) := productAddress (depth (i.val+1)) (result.site v) = t
  let f := portFintype (P := P) (k := k) (b := i.val+1)
  let counts (inst : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ inst _ result.pack.layout ex prior payload test
  have same := congrArg counts (Subsingleton.elim f (instFintypeProd (Fin k) (Port k P i.val)))
  have raw : counts f ≤ C*k*T := same.le.trans (cap t)
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) f ex prior payload test
  exact (congrArg (1+·) sorted).le.trans raw

set_option maxHeartbeats 2000000 in
/-- The actual record fields on every normalized histogram, including its saved second
sort, satisfy the finite tree bound in either counting mode. -/
theorem replayRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayRecords S n hn flat fields q) ex
      ((1+∑ i, C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,replayRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let A := 1+∑ i, C i*k
    have hchild (j : Fin k) : RecordsWithin (view n (c j)) (r j) ex (A^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have next := F.savedRecordFactor S i c q.2 r ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT)
      (cert i c) hchild
    have hci : C i*k ≤ A := (single_le_sum (f := fun j => C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
    intro t
    apply (next t).trans
    exact (Nat.mul_le_mul_right (A^n*T) hci).trans_eq (by dsimp only [A]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTableBoundGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Bound every stored factor in every actual one-copy site table. -/
def Site.TableBound (s : Site) (M : ℕ) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.TableBound M

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

theorem compare_bound (a b : ℕ) : (compareUse a b).TableBound 8 := by simp [compareUse,Factor.TableBound]
theorem zero_bound (a : ℕ) : (GridPadding.zeroFactor a).TableBound 8 := by simp [GridPadding.zeroFactor,Factor.TableBound]

theorem stage_bound (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.TableBound 8) :
    ∀ f ∈ stage n rows, f.TableBound 8 := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨by first | exact hf | apply compare_bound,ih _ ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every factor in the actual repeated bottom-site box has at most eight rows and
key entries. This includes the source gates, both staged inputs of each weighted
unary, every padded incidence word and every unused report word. -/
theorem born_tableBound (copies capFine capReport : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).TableBound 8 := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport], ∀ f ∈ fs, Factor.TableBound f 8
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_bound _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u with
    | truth table =>
      simp only [ruleFactor,Factor.TableBound,boolRows,List.length_ofFn]
      exact ⟨(degree u.val).trans (by decide),Nat.pow_le_pow_right (by decide) (degree u.val)⟩
    | unary => trivial
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact compare_bound _ _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowBootMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall

/-- The claimed coordinate equals the first minimizer of the actual declared column sums. -/
def declaredMinimum {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 = (firstMinimum (fun j => ∑ p, readCode (cap+1) (decl.2 p j))).val

/-- Clock of the native least-coordinate verifier for a cube of dimension `n+1`. -/
def minimumCost (n : ℕ) :=
  CubeLengths.minSetup.slots+CubeLengths.pivot.slots+(n+1)*(CubeLengths.minBody.slots+1)+2

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseExecutionRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- The input stage occupies exactly the prescribed higher congruence level. -/
theorem start_level (S : SiteSchedule e) (d : ℕ) : S.level d 0 = S.high d := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last 0 = _
  rw [Levels.start]
  change S.high d-S.drop+S.drop = S.high d
  unfold high
  omega

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSidecar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Diagonal.CellEntries TallySidecar

end Packing.BottomReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The stored source name and exponent bit place, in the same order as the
formal weighted input of the actual parse verifier. -/
def sidecarReport (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) (j : WeightSites n g r d) : Port :=
  sourceTag (code j.1) j.2.val

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (c : Fin q → Deck (depth+2)) (next : ℕ)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBoxCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Only the public box reference creates a factor-sweep block. -/
theorem bornWith_blocks : (s).directory.blocks = [⟨0,copies,stride,box⟩] := by
  simp only [Site.directory,Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,Directory.blocks,List.filterMap_cons,List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero,Option.getD_some]
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- Every copy causes one visit to each factor, including all padding tests. -/
theorem bornWith_visits : (s).directory.visitCount = copies*box.length := by
  simp [Directory.visitCount,bornWith_blocks]

/-- One one-copy factor table and its header are stored for the whole bundle. -/
theorem bornWith_storedMass : Packet.storedMass (s).directory = 1+(box.map Factor.staticMass).sum := by
  simp [Packet.storedMass,Site.directory,bornWith]

/-- Exact sweep syntax mass of the sole repeat block. -/
theorem bornWith_boxMass : (s).directory.boxMass =
    5+box.length+(box.map (fun f => 10000*f.staticMass)).sum := by
  simp [Directory.boxMass,bornWith_blocks,sweepMass]
  omega

/-- The box reference and each real cable or port equality consume constant public syntax. -/
theorem bornWith_recordMass : (s).directory.recordMass = 1+1025*(1+Fintype.card (Row N v)) := by
  have hr : (ties N edges ports v copies capFine stride).map Record.guardMassBound =
      List.replicate (Fintype.card (Row N v)) 1024 := by
    simp [ties,List.map_map,Function.comp_def,tie,Record.guardMassBound]
  simp [Directory.recordMass,Site.directory,Site.rows,bornWith,Record.guardMassBound,hr,Nat.mul_add,Nat.mul_comm]
  omega

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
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
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}
local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules

include channelID groupID in
omit [Fintype P] in
theorem channelVolume :
    Fintype.card {q : Q // src q = v ∨ dst q = v} * H ≤ incoming G v := by
  let tag (l : GridPadding.LocalLane (N := N.cellNetwork cell position) (src := src) (dst := dst) (H := H) v) :
      InputLane G v := .inl ⟨l.1,l.2⟩
  have hinj : Function.Injective tag := by
    rintro ⟨q,i⟩ ⟨r,k⟩ e
    dsimp only [tag] at e
    cases Sum.inl.inj e
    rfl
  have h := Fintype.card_le_of_injective _ ((sourceOrder G channelID groupID v).injective.comp hinj)
  simpa only [GridPadding.LocalLane,Fintype.card_prod,Fintype.card_fin] using h

/-- Every fine site, including a selected source, occupies one factor. The
additional private rows fit within the copy capacity and its incident words. -/
theorem stored_length_le (hf : GridBoxes.stride N cell v ≤ capFine) :
    (box).length ≤ sites+sz := by
  have hp := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [stored,wiring,List.length_append,stage_length,factors,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range,reportZeros,bottomStride]
  change guessedSize N cell v + suppliedSize N cell v ≤ capFine at hf
  unfold GridBoxes.stride
  omega

theorem stage_truth (next : ℕ) (rows : List Factor)
    (h : ∀ f ∈ rows, (∃ ws rs, f = .truth ws rs) ∨ ∃ i t, f = .unary i t) :
    ∀ f ∈ stage next rows, ∃ ws rs, f = .truth ws rs := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := List.forall_mem_cons.mp h
    rcases hf with ⟨ws,rs,rfl⟩ | ⟨i,t,rfl⟩
    · exact List.forall_mem_cons.mpr ⟨⟨ws,rs,rfl⟩,ih _ hs⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_,_,rfl⟩,ih _ hs⟩

/-- Even the originally weighted source is represented here by a relative
Boolean comparison against its separately reported use bit. -/
theorem stored_truth : ∀ f ∈ box, ∃ ws rs, f = .truth ws rs := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_truth _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases h : rules u
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩
  · intro f hf; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf; exact ⟨_,_,rfl⟩
  all_goals intro f hf; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf; exact ⟨_,_,rfl⟩

theorem bound_sum {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih fun a ha => h a (.tail _ ha)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Actual one-copy storage mass, expanded visit count, and private sweep mass,
charged to the same trivalent fine sites and their true work stride. -/
theorem born_charges (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    let site := s copies capFine capReport
    Packet.storedMass site.directory ≤ 1+81*(sites+sz) ∧
      site.directory.boxMass ≤ 5+810001*(sites+sz) ∧ site.directory.visitCount ≤ copies*(sites+sz) := by
  have htable := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport degree
  have hl := stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf
  have hmass (f) (h : f ∈ box) : f.staticMass ≤ 81 := by
    have ht := htable box List.mem_cons_self f h
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact Nat.mul_le_mul (Nat.succ_le_succ ht.1) (Nat.succ_le_succ ht.2)
  have h1 := bound_sum box Factor.staticMass 81 hmass
  have h2 := bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left 10000 (hmass f h))
  dsimp only
  change Packet.storedMass (bornWith G channelID groupID v copies capFine sz box).directory ≤ _ ∧ _
  rw [bornWith_storedMass]
  refine ⟨by omega,?_,?_⟩
  · change (bornWith G channelID groupID v copies capFine sz box).directory.boxMass ≤ _
    rw [bornWith_boxMass]
    omega
  · exact (bornWith_visits G channelID groupID v copies capFine sz box).le.trans (Nat.mul_le_mul_left _ hl)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBirthMass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Separating the public rows from the private table and sweep mass keeps
every word and syntax node of the actual site program in the expanded count. -/
theorem Site.static_le_masses (s : Site) :
    s.staticNodes ≤ s.publicNodes + 6*Packet.storedMass s.directory + s.directory.boxMass + 1 := by
  have h := OAI.Computability.BorderVNP.CellSparse.Packet.boxes_words_le s.boxes
  unfold staticNodes publicNodes
  simp only [Packet.fieldList,List.length_cons,Packet.storedMass,Site.directory,
    Directory.tableNodes,Directory.boxMass,sweepMass] at *
  change _ ≤ _ at h
  change _ ≤ _ + (Directory.blockNodes s.directory.blocks+1) + 1
  dsimp only [Site.directory]
  omega

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Actual public words, guards and opaque box name are bounded solely by
the number of grouped incidences, independent of the private table and stride. -/
theorem bornWith_publicNodes : (s).publicNodes ≤ 1036*(1+Fintype.card (Row N v)) := by
  have hc : (s).rows.length = 1+Fintype.card (Row N v) := by
    simp [Site.rows,bornWith,ties_length,Nat.add_comm]
  have hf : ((s).rows.flatMap Packet.record).length ≤ 9*(s).rows.length := by
    have words (z : Record) (hz : z ∈ (s).rows) : (Packet.record z).length ≤ 9 := by
      simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.singleton_append,List.mem_cons] at hz
      rcases hz with rfl | hz
      · change 5 ≤ 9; decide
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
        rfl
    have aux (rs : List Record) (h : ∀ z ∈ rs, (Packet.record z).length ≤ 9) :
        (rs.flatMap Packet.record).length ≤ 9*rs.length := by
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hh := h r List.mem_cons_self
        have ht := ih fun u hu => h u (.tail _ hu)
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega
    exact aux _ words
  have hm := bornWith_recordMass N edges ports v copies capFine stride box
  change Directory.recordNodes (s).rows + 1 = _ at hm
  change ((s).rows.flatMap Packet.record).length+1+Directory.recordNodes (s).rows+1 ≤ _
  omega

/-- The actual repeated work slab and expanded factor visits are both
bounded by the common capacity for the fine sites and the copy stride. -/
theorem bornWith_expandedLoad (cap : ℕ) (hstride : stride ≤ cap) (hbox : box.length ≤ cap) :
    (s).expandedLoad ≤ copies*(2*cap) := by
  unfold Site.expandedLoad
  rw [bornWith_visits]
  change copies*stride + copies*box.length ≤ _
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

/-- The one-copy static interpreter cost uses only public incidence rows and
the genuine trivalent factor table and sweep bounds. -/
theorem bornWith_static_charge (cap : ℕ)
    (stored : Packet.storedMass (s).directory ≤ 1+81*cap)
    (sweep : (s).directory.boxMass ≤ 5+810001*cap) :
    (s).staticNodes ≤ 1036*(1+Fintype.card (Row N v)) + 12 + 810487*cap := by
  have h := (s).static_le_masses
  have hp := bornWith_publicNodes N edges ports v copies capFine stride box
  omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingControls
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

/-- Only constant output references depend on the control-word values. -/
noncomputable def controlWords (controls : Fin v → Fin (2^w)) : Frame (σ ⊕ Bool) (Fin v × Fin w) :=
  Frame.initial fun ij => .inr ((numberWords w).symm (controls ij.1) ij.2)

/-- Prefix the caller's remaining results with the control words without adding gates. -/
noncomputable def withControls (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    Frame (σ ⊕ Bool) (Outputs (v+o) w) :=
  rest.withInput.select (Sum.elim
    (fun p => Fin.addCases (fun i => Sum.inl (.inr ((numberWords w).symm (controls i) p.2)))
      (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem withControls_first (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin v) (j : Fin w) :
    (withControls controls rest).eval y (.inl (i.castAdd o,j)) = (controlWords controls).eval y (i,j) := by
  simp [withControls,controlWords]

@[simp] theorem withControls_rest (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin o) (j : Fin w) :
    (withControls controls rest).eval y (.inl (Fin.natAdd v i,j)) = rest.eval y (.inl (i,j)) := by simp [withControls]

@[simp] theorem withControls_valid (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) : (withControls controls rest).eval y (.inr ()) = rest.eval y (.inr ()) := by
  simp [withControls]

@[simp] theorem withControls_size (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    (withControls controls rest).size = rest.size := rfl

/-- Canonical address for frame 92, after the live placement and the three marker arrays. -/
def controlsBase (origin m C J A : ℕ) := (bases origin m C J).livePairs+2*A+C+J+C

open BinPackingGames.Foundations.Complexity.CookLevin
open OAI.Computability.VPVNP.VerifierNetwork (spliceCore)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSpecializedDenseSiteEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m d exp : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
  [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- The public stage sends each edge to the dense rank of its actual stored row number. -/
noncomputable def storage (M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits) : DenseReplay.Saved M.F :=
  fun i c q => by
    change Storage ((M.F.stage i c).result e q).pack.layout (M.F.advance i c q).val.pack.layout
    rw [M.stored i c q]
    exact Storage.dense _ (M.after i c (M.F.stage i c) q).number

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

variable (values : Gadget → E)

end Diagonal.CellEntries.DenseSiteReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePinnedEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader

/-- Charge for the two native directories between group assignment and the compiler for data demands. -/
def directoryTicks (a : CubeArena.Layout) (frame : ℕ) :=
  (CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter frame).count*(24+27*(a.n+1)))

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedRouteTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open RoutingISA RoutingISA.Evaluator
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- Address and throughput guarantees for the complete signed cube arena, including
the exact number of newly published data rows at any placement. -/
structure RouteTableInputs (arena : RoutingISA.CubeArena.Layout) (dir : Directory.Layout)
    (α ξ : ℝ) (n w frame link : ℕ) : Prop where
  /-- The paper's calibrated per-link traffic estimate. -/
  links : Cube.RouteRecords.FitsLinksAt α ξ n
  /-- At least three distinct teams can take the three routing roles. -/
  teams : 2 < arena.teams
  /-- The final public processor count at the selected scale. -/
  teamBound : (arena.teams:ℝ) ≤ (n:ℝ)^(2*α)
  /-- Actual exterior link width in processor words. -/
  physicalLink : link = TeamScales.link ξ arena.teams n
  /-- No router interval overwrites the bootstrap frame. -/
  frameBefore : frame+112 ≤ arena.header.header
  /-- The end sentinel is representable at the selected word width. -/
  ceiling : arena.stop < 2^w
  /-- Ordered table, ordinal and receiving array bounds on all demanded rows. -/
  tables : ∀ pp lp, let count := (dir.directory pp lp).length+arena.header.d.choose 2
    let tab := arena.table frame count
    count ≤ arena.maxRows ∧ tab.Allocated w ∧ tab.Ordered ∧
      tab.ordinals+tab.count ≤ arena.pairBase ∧ tab.ordinals+tab.count ≤ arena.cellBank

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSignedWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical
variable {w dim box lanes selectors symbols : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "prepare" => prepareExpansion epochPlacement groups args
local notation "expand" => expansionBody epochPlacement groups args signedOccurrences
local notation "finish" => finishExpansion signedOccurrences
variable {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
/-- Returning public and private-input preparation for one actual guessed column. -/
abbrev SignedPreps (b : Fin k → Bool) := Returns prepare pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "preps" => SignedPreps id pub routines gen n s m pins
/-- Returning preparation, owned private cells and checked tally for one guessed column. -/
abbrev SignedExpansions (b : Fin k → Bool) := Returns expand pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "expansions" => SignedExpansions id pub routines gen n s m pins

/-- Actual tick charges needed by the public preparation, the native cell calls, the occurrence
scan and the final reader. The cell charge is determined by its physical directory. -/
structure SignedStageWindow (used limit : ℕ) where
  /-- The physical allowance for all post-cell occurrence and tally scans. -/
  tallyTicks : ℕ
  /-- The physical allowance for the final team's reader, including its guard. -/
  readerTicks : ℕ
  /-- Startup and all ordinary and private phases fit the available logical clock. -/
  fitted : ∀ b (p : preps b), used+traceCost (pins b).val.1+traceCost p.val.1+
    privateDirectoryTicks pub p.val.2.2+tallyTicks+readerTicks ≤ limit
  /-- Charge of a returning actual tally stage on a true post-call image. -/
  tally : ∀ b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (t : Returns finish pub mac c.val.2.1 c.val.2.2), traceCost t.val.1 ≤ tallyTicks
  /-- Charge of a returning actual lead/nonlead reader after the true expansion. -/
  reader : ∀ b (x : expansions b) (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2),
    traceCost y.val.1 ≤ readerTicks

variable {used limit : ℕ} (A : SignedStageWindow id pub routines gen n s m pins used limit)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePositivePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube CellMacro.Generator

variable {dim box lanes selectors symbols w d : ℕ}

/-- Exact cost, choice spelling and scratch memory of every true substituted pin
return used for the positive team's prefix dictionary. -/
def PositivePinOutputs {k : ℕ} (L : Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (E : (Fin k → Bool) ≃ Pins.Return pub mac s m) : Prop :=
  ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
    traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
    (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
    (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepPublic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally GeometryFrameEncoding

variable {w dim K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

theorem groups_deterministic (n bits : ℕ) : (scheduleGroups n bits).deterministic=true := by
  simp only [scheduleGroups,Code.block,Code.deterministic,CubeHeaderInstall.install_deterministic,
    show LabelIndex.directoryProgram.deterministic=true by decide,show NativeIntervals.prepare.deterministic=true by decide,
    show CubePowers.install.deterministic=true by decide,show HeaderDecode.program.deterministic=true by decide,
    show CubeLengths.minimum.deterministic=true by decide,show GroupWeights.checkedSchedule.deterministic=true by decide,
    show CellBanks.install.deterministic=true by decide,show PairDirectory.directory.deterministic=true by decide,
    show Transmission.DataWriter.program.deterministic=true by decide,show SharedRows.program.deterministic=true by decide,
    Bool.and_self]

variable {u o b : ℕ} (f : BroadcastFrame) (a : GeometryAdvice.Stripe) (L : Pins.Layout)
    (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (physical : GeometryAdvice.PhysicalInput pub m f a L P l base start src t x)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedRawWriterRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- Arithmetic bounds used before the accepting cube/label tests. In particular they
apply to declarations whose replay returns zero or whose later data checks fail. -/
structure SelectedRawWriterRoom (ar : CubeArena.Layout) (dir : Directory.Layout)
    (w X next profile gates outputs width : ℕ) : Prop where
  template : ar.header = CubeHeaderInstall.geometryInputs (next+7*dir.candidates) profile gates outputs width w
    ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
  million : 1000000 < 2^w
  scaled : 1000000*X*dir.teams < 2^w
  totalScaled : 1000000*(dir.teams*X)*dir.teams < 2^w
  rawSpace : 1000000*(ar.stop+3*dir.teams*(dir.processors*dir.literal))+2*ar.stop < 2^w
  labels : ∀ wires ≤ 2*dir.teams*X,
    _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w

  two : 2 ≤ ar.header.d
  replay : ∀ frame, frame+112 ≤ ar.header.header → ar.ReplayRoom w frame

  placement : let origin := GeometryAdvice.Allocation.dest (next+7*dir.candidates) profile gates outputs width
    let tabs := Packing.RoutingOutputs.bases origin ar.cables ar.cells dir.entries
    dir.description ≤ dir.literal →
    ar.cables*3+Packing.RoutingOutputs.count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37) ≤ outputs →
    ∀ extent ≤ ar.cellStride,
      Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePinnedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w R : ℕ}

/-- Charge of both real descriptor writers after the public cell and pair directories. -/
def writerTicks (dataCount groups : ℕ) : ℕ :=
  DataWriter.setup.slots+dataCount*(DataWriter.step.slots+1)+5+SharedRows.budget groups

variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}



end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedGridEmitterCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History
open CellPacketGeometry.History.Native CellSparse.Packet Packing.RoutingOutputs
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)











variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)




variable {L native v cap qa : ℕ} (extend : w ≤ native) (owner : b ≤ native)
    (old : Fin J → Fin shape.sites) (controls : Fin v → Fin (2^native))
    (boxes : Fin shape.sites → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
    (occupied : Fin (shape.edges+4*(R+1)*tiles) → StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)
    (portUsed : Fin ((R+1)*tiles) → Bool) (valid : StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)








variable (hs : ∀ j, ((fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).tags j).length≤cap)
  (hf : ∀ j, ((FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).tags j).length≤cap)
  (depth : w≤qa) (sites : shape.sites<2^qa) (cells : C<2^b)
  (sw : ∀ j, (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).width j≤native)
  (fw : ∀ j, (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).width j≤native)


variable (base : Fin (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length → Fin (C+1))
  (pointer : Fin J → (template (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native) boxes hs hf
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length < 2^qa) (dest header : ℕ)



/-- Cable triples, routing outputs, private site controls and the signed
packet are consecutive blocks of the returned public word array. -/
def signedGridOutputCount (cables cells original liveCount controls packetWords : ℕ) : ℕ :=
  cables*3 + (RoutingOutputs.count cables cells original liveCount +
    ((cells+(original+cells))+(controls+packetWords)))

variable (fieldSource : Frame
  (StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w ⊕ fmt.Output Geo shape.sites w w)
  (FinalReports.Spare.Field C g digits (Fin J) × Fin native))







end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalGridReportRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized
open scoped Classical

universe u

section
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

end

open Cover Epoch Packing Packing.DeckGrid Packing.Inherited
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    (cube : FixedCube K) {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) d Q A B j) (header n : ℕ)

/-- Space and digit widths of the actual receipt directory on the selected
batch, with its original deck depth, copies and chronological compiler mass. -/
abbrev GridReportScaleAt : Prop :=
  let r := stretch b.ρ n
  let depth := CoverScale.initialDepth (Epoch.Cube D) r n-1
  let axes := Fintype.card (Epoch.Cube D)
  let capacity := seedBoxCapacity n r axes depth (Fintype.card (Direction axes))
  let copies := TeamScales.width n scales.α
  let mass := S.publicProgramFactor^epochs scales.τ n*initialMass (D:=D) n r depth copies header
  let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
  let gadgets := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets mass
    (max (tableLimit G) (max 8 capacity)) (signedMarkedLimit copies capacity coefficient mass)
    ((logWidth r n+1)^(E+2))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSharedDeclarationCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM GroupWeights RoutingISA RoutingISA.LocalRow
open scoped BigOperators

/-- Public group and total checks expressed on the common physical cells and
delivery rows. These amounts include the chosen cube coordinate, all incident
lists, delivered data, and the raw slot charge. -/
def declarationCapacity {n d : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ) : Prop :=
  let weight := declarationWeight blocks b K h decl label recv size
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  (∀ j, TeamNative.loads R weight d j ≤ budget.teamLimit) ∧
    (∑ i ∈ Finset.range d, weight i) ≤ budget.totalLimit

/-- At a fixed public geometry a header is eligible exactly when its
coordinate minimizes its announced row sums and those rows fit the shared
greedy schedule. Range is checked separately on the incoming bits. -/
def broadcastAllowed {n d cap : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ)
    (raw : Broadcast n d cap) : Prop :=
  let decl : LengthDeclaration n d := (Fin.ofNat (n+1) (readCode (n+1) raw.1),
    fun pair j => readCode (cap+1) (raw.2 pair j))
  LocalRow.declaredMinimum raw ∧ declarationCapacity R X blocks b K h decl label recv size

end Cube.Physical

end BorderVNP
end Computability
end OAI

end


