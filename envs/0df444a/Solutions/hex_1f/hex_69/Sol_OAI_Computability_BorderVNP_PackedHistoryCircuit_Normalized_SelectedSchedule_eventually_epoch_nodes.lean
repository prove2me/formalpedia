-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_epoch_nodes
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T19:01:27.25226+00:00
-- url     : https://prove2.me/submissions/ee40efc0-2e3a-4468-ba15-44ff9cc9b3e1

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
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
-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCoverScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths satisfy the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set

/-- Each compact matrix region eventually avoids every nonidentity member of a level group. -/
theorem eventually_identity_on_compact {K : Set Mat} (hK : IsCompact K) :
    ∃ l, ∀ d ≥ l, ∀ u : gamma d, split u.val.val ∈ K → u.val = 1 := by
  classical
  let E := {u : Orderˣ | split u.val ∈ K ∧ u ≠ 1}
  have hf : E.Finite := (split_preimage_compact_finite hK).preimage Units.val_injective.injOn
    |>.subset (fun _ hx => hx.1)
  have h (u : E) : ∃ d, u.val ∉ gamma (d+1) := by
    by_contra! hn
    exact u.property.2 (eq_one_of_mem_all hn)
  choose d hd using h
  let := hf.fintype
  let l := (Finset.univ.image d).sup id + 1
  refine ⟨l,?_⟩
  intro n hn u hu
  by_contra hne
  let v : E := ⟨u.val,hu,hne⟩
  have hi : d v ≤ (Finset.univ.image d).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem d (Finset.mem_univ v))
  exact hd v (gamma_antitone (show d v + 1 ≤ n by dsimp [l] at hn; omega) u.2)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMoves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The distance between product points is invariant under the integral translation. -/
theorem translatePoint_isometry (s : I → gamma 1) : Isometry (translatePoint s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, host_dist_sq,host_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (dist_smul (gammaSL 1 (s i)) (x i) (y i)))

end Cover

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

-- OAI.Computability.BorderVNP.ShortenCombiningConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- The first direction supplies at least one input bit per block whenever
the one-copy width is positive. -/
theorem blocks_le_donor (hm : 0 < m) (a : A) :
    blocks p.layout bin perm m a ≤ count p.layout bin (perm 0 a) := by
  have h := take_le p.layout bin perm m (perm 0 a) 0
  simp only [take, Equiv.symm_apply_apply, common] at h
  exact (Nat.le_mul_of_pos_right _ hm).trans (h.trans (Nat.div_le_self ..))

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

variable {T B : Type} [Fintype T] [Fintype B]

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

omit [NeZero D] [Fintype A] in
/-- Arithmetic address of a seed's site in the fixed paid bank. -/
theorem siteRow_seed (a : A) (v : TemplateSite e) :
    (siteRows e p oldSite seed (.inr ⟨a,v⟩)).val =
      nSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e)*(seed a).val) := rfl

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowsOccupancy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Matched-prefix rows at the actual permuted source bin have one unique recovered seed. -/
theorem prefix_mem_iff (a : A) (d : Fin D) (c : p.layout.Edge) :
    (c, some (d,true)) ∈ (partition p.layout bin perm m).part a ↔ bin c = some (perm d a) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2.2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩

omit [Field K] in
/-- The hook rectangle is occupied exactly for a direction prefix of a charged old cable. -/
theorem selected_iff (c : p.layout.Edge) (b : Band D) :
    (c,b) ∈ (partition p.layout bin perm m).selected ↔
      (bin c).isSome = true ∧ ∃ d : Fin D, b = some (d,true) := by
  constructor
  · intro h
    let t := partition p.layout bin perm m
    obtain ⟨⟨a,v⟩,he⟩ := t.edgeIndex.surjective ⟨(c,b),h⟩
    have hv : v.val = (c,b) := congrArg Subtype.val he
    have ha : (c,b) ∈ t.part a := hv ▸ v.property
    obtain ⟨hb,hc⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨by rw [hc]; rfl, ⟨direction b,hb⟩⟩
  · rintro ⟨hc,d,rfl⟩
    cases h : bin c with
    | none => simp [h] at hc
    | some x =>
      let t := partition p.layout bin perm m
      have hs : (c, some (d,true)) ∈ t.part ((perm d).symm x) :=
        (prefix_mem_iff (m := m) p bin perm _ _ _).mpr (by rw [Equiv.apply_symm_apply]; exact h)
      exact (t.includeEdge _ ⟨(c,some (d,true)),hs⟩).property

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowHoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The real padded output gives dummy endpoints and width zero exactly as
required when the old row is missing or its band belongs in another rectangle. -/
theorem bandCandidate_hole (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
    (k : Fin 3) (r : Fin nEdges) (b : Band D)
    (hole : ¬∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    let N := (output e p bin perm positive first q).layout
    let L := Packing.Names.layout N (outputRows e p bin perm positive first q old seed) dummy
    let i := Packing.Names.rowSlot (bandCandidate e nSeeds k r b)
    L.src i = dummy i ∧ L.dst i = dummy i ∧ L.width i = 0 :=
  Packing.Names.unused_row (output e p bin perm positive first q).layout
    (outputRows e p bin perm positive first q old seed) dummy (bandCandidate e nSeeds k r b)
    (fun h => hole ((bandCandidate_mem_iff e p bin perm old seed k r b).mp h))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

end Shortening.PublicCapacity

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

-- OAI.Computability.BorderVNP.PackedProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

/-- A count tuple occurs among the joint profiles exactly when its entries sum to the matched
block count. One witness word orders all occurrences by their letter. -/
theorem profile_iff_total {A j : ℕ} (p : Fin A → ℕ) : p ∈ profiles A j ↔ ∑ a, p a = j := by
  constructor
  · rintro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using (cableWidth u rfl (fun _ => 1)).symm
  · intro hj
    let e := letters p hj
    let word : Fin j → Fin A := fun i => (e.symm i).1
    refine Finset.mem_image.mpr ⟨word, Finset.mem_univ _, ?_⟩
    funext a
    change (Finset.univ.filter fun i => word i = a).card = p a
    rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_sigma]
    simp [word]

/-- The width of the running total includes enough carry bits even for malformed profiles. -/
theorem profile_sum_fits {A w : ℕ} (p : Fin A → ℕ) (hp : ∀ a, p a < 2^w) :
    ∑ a, p a < 2^(w + Nat.clog 2 (A+1)) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hp a).le)
  have hg := Nat.le_pow_clog (by decide : 1 < 2) (A+1)
  rw [pow_add]
  calc
    _ ≤ A * 2^w := by simpa using bound
    _ < (A+1) * 2^w := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (2^w) hg

private theorem widen_size {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : (widen h i).size = 1 := by
  have he := extend_map BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size
    (.const false : Expr (Option (Fin A) × Fin w)) (fun j => .input (i.1,j)) h
  change _ = 1
  rw [show (widen h i).size = extend 1 (fun _ : Fin w => 1) h i.2 from congrFun he i.2]
  have all (k : ℕ) : ∀ j, extend 1 (fun _ : Fin w => (1 : ℕ)) k j = 1 := by
    intro j
    induction k with
    | zero => rfl
    | succ k ih => exact Fin.cases rfl ih j
  exact all _ _

/-- A public guard on the counts and matched size. Every count field and the matched size use
`w` bits; internal addition uses extra carry bits. The predicate is computed for every
setting of the public bits. -/
theorem exists_profileGuard (A w : ℕ) :
    let W := w + Nat.clog 2 (A+1)
    ∃ f : Frame (Option (Fin A) × Fin w) Unit,
      f.size ≤ (A+1)*W + (2*A+1)*(100*(W+1)^2) + (30*W+3) ∧
      ∀ x, f.eval x () = true ↔
        (fun a : Fin A => value (fun j => x (some a,j))) ∈ profiles A (value (fun j => x (none,j))) := by
  classical
  let h := Nat.clog 2 (A+1)
  let W := w + h
  let big := (Frame.initial (id : Option (Fin A) × Fin w → _)).step (widen h)
  let tot := (totalExpr (List.finRange A)).frame W
  let target : Frame (Option (Fin A) × Fin W) (Fin W) := Frame.initial fun j => (none,j)
  let pair := (Crossing.parallelFrame tot target).subst big
  let test : Expr (Fin W ⊕ Fin W) := .and (leExpr Sum.inl Sum.inr) (leExpr Sum.inr Sum.inl)
  refine ⟨pair.step (fun _ => test), ?_, ?_⟩
  · have hbig : big.size ≤ (A+1)*W := by
      simpa [big,W] using Frame.step_size_le (Frame.initial (id : Option (Fin A) × Fin w → _))
        (widen h) 1 (fun i => (widen_size h i).le)
    have htot : tot.size ≤ (2*A+1)*(100*(W+1)^2) := by
      simpa [tot,total_nodes] using (totalExpr (List.finRange A)).frame_size W
    have ht := Frame.step_size_le pair (fun _ : Unit => test) (30*W+3) (fun _ => by
      dsimp [test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size]
      rw [leExpr_size,leExpr_size]; omega)
    simp only [Fintype.card_unique, one_mul, pair, Frame.subst_size, Crossing.parallelFrame_size,
      target, Frame.initial_size, add_zero] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.add_le_add hbig htot) _)
  · intro x
    let p := fun i : Option (Fin A) => value (fun j => x (i,j))
    have hwide (i : Option (Fin A)) : value (fun j => big.eval x (i,j)) = p i := by
      trans value (extend false (fun j => x (i,j)) h)
      · apply congrArg value; funext j
        simp only [big,Frame.step_eval,widen]
        exact congrFun (extend_map (fun e : Expr _ => e.eval ((Frame.initial id).eval x))
          (.const false) (fun k : Fin w => .input (i,k)) h) j |>.trans (by
            apply congrArg (fun z => extend false z h j)
            funext k
            simp [BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval])
      · exact extend_value _ _
    have fit := profile_sum_fits (fun a => p (some a)) (fun _ => value_lt _)
    have sumlist : ((List.finRange A).map (p ∘ some)).sum = ∑ i, p (some i) := by
      rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]; rfl
    have hd : (totalExpr (List.finRange A)).Fits W p := total_fits _ _ (sumlist ▸ fit)
    have hleft : value (pair.eval x ∘ Sum.inl) = ∑ a, p (some a) := by
      change value (fun j => pair.eval x (.inl j)) = _
      simp only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inl,tot]
      have hv : (fun i => value (fun j => big.eval x (i,j))) = p := funext hwide
      have hfit : (totalExpr (List.finRange A)).Fits W (fun i => value (fun j => big.eval x (i,j))) :=
        hv.symm ▸ hd
      rw [(totalExpr (List.finRange A)).frame_value W _ hfit, hv, total_value, sumlist]
    have hright : value (pair.eval x ∘ Sum.inr) = p none := by
      change value (fun j => pair.eval x (.inr j)) = _
      simpa only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inr, target, Frame.initial_eval]
        using hwide none
    rw [profile_iff_total]
    simp only [Frame.step_eval,test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      leExpr_eval,hleft,hright,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨h₁,h₂⟩ => le_antisymm h₁ h₂, fun e => ⟨e.le,e.ge⟩⟩

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private theorem enable_eval {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) :
    (enableBit kind matchedBand).eval z = enabled kind matchedBand (z ∘ Sum.inl) := by
  by_cases h : kind.val = 2 <;> simp [enableBit,enabled,h,StatementCircuit.Expr.eval]

private theorem active_eval {w : ℕ} (kind : Fin 3) (c : Column) (z : Input w → Bool) :
    value (fun i => (activeBit kind c i).eval z) =
      activeWord kind (z (.inl .positive)) (fun v => value (fun i => z (.inr (v,i)))) c := by
  cases c
  · by_cases hk : kind.val = 1 <;> simp [activeBit,activeWord,hk,StatementCircuit.Expr.eval]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₀ : kind.val = 0 <;> cases hpos : z (.inl .positive) <;>
      simp [activeBit,activeWord,h₂,h₀,hpos,mux_eval,StatementCircuit.Expr.eval]
  · rfl

private theorem row_value {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) (c : Column) :
    value (fun i => (rowBit kind matchedBand (.inr (c,i))).eval z) =
      columnValue kind matchedBand (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  have hzero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by
    induction n with | zero => rfl | succ n ih => simp [value, ih]
  cases hp : enabled kind matchedBand (z ∘ Sum.inl)
  · cases c <;> simp [rowBit,columnValue,mux_eval,enable_eval,hp,StatementCircuit.Expr.eval,hzero]
  · simpa only [rowBit,columnValue,mux_eval,enable_eval,hp,ite_true,Function.comp_apply] using active_eval kind c z

private theorem row_size {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Output w) :
    (rowBit kind matchedBand z).size ≤ 64 := by
  rcases z with _ | ⟨c,i⟩
  · by_cases h : kind.val = 2 <;> simp [rowBit,enableBit,h,StatementCircuit.Expr.size]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₁ : kind.val = 1 <;> by_cases h₀ : kind.val = 0 <;>
      cases c <;> simp [rowBit,enableBit,activeBit,h₂,h₁,h₀,mux,StatementCircuit.Expr.size]

variable {R σ : Type*} [Fintype R] [Fintype σ] {w : ℕ}

/-- Linear row-count bound with only a linear word-bit multiplier for the final mux stage. -/
theorem frame_size (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w)) :
    (frame kind matchedBand source).size ≤ source.size + Fintype.card R * (64*(1+3*w)) := by
  unfold frame
  have he := Frame.step_size_le source
    (fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)) 64
    (fun z => by simpa using row_size (kind z.1) (matchedBand z.1) z.2)
  have hc : Fintype.card Column = 3 := by decide
  simpa [Output,hc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he

/-- The shared-gate circuit returns exactly the specified occupancy and all three field words. -/
theorem frame_eval (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w))
    (x : σ → Bool) (r : R) :
    let z := fun i => source.eval x (r,i)
    (frame kind matchedBand source).eval x (r,.inl ()) = enabled (kind r) (matchedBand r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun i => (frame kind matchedBand source).eval x (r,.inr (c,i))) =
        columnValue (kind r) (matchedBand r) (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  simp only [frame,Frame.step_eval,StatementCircuit.Expr.eval_rename]
  exact ⟨enable_eval _ _ _, fun c => row_value _ _ _ c⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowCircuitCorrect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep Packing.Names
open scoped Classical

variable {D m nSites nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (k : Fin 3) (r : Fin nEdges) (b : Band D) (flag : Flag → Bool) (v : Word → ℕ)

variable {e p bin perm positive oldSite old seed dummy k r b flag v}

private theorem prefix_iff (b : Band D) : isPrefix b = true ↔ ∃ d, b = some (d,true) := by
  rcases b with _ | ⟨d,s⟩
  · simp [isPrefix]
  · cases s <;> simp [isPrefix]

/-- The Boolean enable bit detects membership in the range of the actual sewn output's names. -/
theorem Represents.enabled_iff
    (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v) :
    enabled k (isPrefix b) flag = true ↔ bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) := by
  rw [bandCandidate_mem_iff]
  by_cases hr : r ∈ Set.range old
  · obtain ⟨c,rfl⟩ := hr
    have hch := h.charged c rfl
    have ho := h.occupied.mpr ⟨c,rfl⟩
    have hs : (c,b) ∈ (partition p.layout bin perm m).selected ↔ (bin c).isSome = true ∧ isPrefix b = true := by
      rw [selected_iff, prefix_iff]
    simp only [old.injective.eq_iff, exists_eq_left, hs, enabled, ho, Bool.true_and, hch]
    fin_cases k <;> cases (bin c).isSome <;> cases isPrefix b <;> decide
  · have hf : flag .occupied = false := by simpa only [Bool.not_eq_true] using h.occupied.not.mpr hr
    simp only [enabled,hf,Bool.false_and,Bool.false_eq_true,false_iff]
    exact fun ⟨c,hc,_⟩ => hr ⟨c,hc⟩

private theorem paddedField_occupied (first : Fin D × Bool) (q : Counts e p bin perm)
    (z : EdgeShape e p bin perm) (hz : edgeRows e p bin perm old seed z = bandCandidate e nSeeds k r b)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (col : Column) :
    paddedField e p bin perm positive oldSite old seed dummy k r b first q col =
      fieldAt (output e p bin perm positive first q).layout (siteRows e p oldSite seed) z col := by
  let L := (output e p bin perm positive first q).layout
  let rows := outputRows e p bin perm positive first q old seed
  have hi : rowSlot (bandCandidate e nSeeds k r b) = slot L rows z := congrArg rowSlot hz.symm
  dsimp only [paddedField]
  rw [hi]
  cases col with
  | src => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (src_slot L rows dummy z)
  | dst => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (dst_slot L rows dummy z)
  | width => exact width_slot L rows dummy z

private theorem active_retained (h : Represents e p bin perm positive oldSite old seed dummy 2 r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (c : p.layout.Edge) (hr : old c = r)
    (hn : (c,b) ∉ (partition p.layout bin perm m).selected) (col : Column) :
    activeWord 2 (flag .positive) v col = paddedField e p bin perm positive oldSite old seed dummy 2 r b first q col := by
  let z : {z : (SeedIntervals.layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} := ⟨(c,b),hn⟩
  have hz := retained_candidate e p bin perm old seed z
  rw [paddedField_occupied first q (.inr (.inl z)) (hz.trans (congrArg (fun j => bandCandidate e nSeeds 2 j b) hr))]
  cases col with
  | src => exact h.src c hr
  | dst => exact h.dst c hr
  | width => exact h.span c hr

private theorem active_hook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) (hr : old c.val = r)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r (some (d,true)) flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r
        (some (d,true)) first q col := by
  let z := seedHook e p bin perm a d c source
  let t := partition p.layout bin perm m
  let u := t.includeEdge a (prefixEdge p.layout bin perm m a d c).val
  have hn : edgeRows e p bin perm old seed z =
      bandCandidate e nSeeds (if source then 0 else 1) r (some (d,true)) := by
    subst r
    cases source
    · exact (hook_candidate e p bin perm old seed u).2
    · exact (hook_candidate e p bin perm old seed u).1
  rw [paddedField_occupied first q z hn]
  obtain ⟨hs,hd,hw⟩ := hook_fields e p bin perm positive first q (fun a => (seed a).val) a d c source
  cases col with
  | width =>
    exact (h.span c.val hr).trans ((descriptor_width p.layout bin perm m (fun a => (seed a).val) c _).trans hw.symm)
  | src =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.src z)).val
    rw [hs]
    cases source
    · exact h.dst c.val hr
    · exact h.src c.val hr
  | dst =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.dst z)).val
    rw [hd]
    have hp := h.orientation c.val hr
    have hterm := h.terminal c.val hr d rfl (perm d a) c.property
    simp only [Equiv.symm_apply_apply] at hterm
    cases source <;> cases hc : positive c.val <;> rw [hc] at hp
    all_goals rw [hp]
    all_goals first | exact hterm true | exact hterm false

private theorem active_selected (source : Bool) (c : p.layout.Edge) (hr : old c = r)
    (hs : (c,b) ∈ (partition p.layout bin perm m).selected)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b first q col := by
  obtain ⟨hch,d,rfl⟩ := (selected_iff p bin perm c b).mp hs
  cases ha : bin c with
  | none => simp [ha] at hch
  | some a =>
    let u : {u : p.layout.Edge // bin u = some (perm d ((perm d).symm a))} :=
      ⟨c, by simpa only [Equiv.apply_symm_apply] using ha⟩
    exact active_hook ((perm d).symm a) d u source hr h first q col

/-- The serializer reproduces the occupancy bit and all three numeric fields of every old-band
candidate on every histogram branch, including padding loops and zero-width selected hooks. -/
theorem Represents.correct (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) :
    (enabled k (isPrefix b) flag = true ↔
      bandCandidate e nSeeds k r b ∈ Set.range (outputRows e p bin perm positive first q old seed)) ∧
    ∀ col, columnValue k (isPrefix b) flag v col =
      paddedField e p bin perm positive oldSite old seed dummy k r b first q col := by
  refine ⟨h.enabled_iff, fun col => ?_⟩
  by_cases active : enabled k (isPrefix b) flag = true
  · rw [columnValue,ite_eq_left active]
    obtain ⟨c,hr,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp (h.enabled_iff.mp active)
    fin_cases k
    · exact active_selected true c hr (hkind.mpr (by decide)) h first q col
    · exact active_selected false c hr (hkind.mpr (by decide)) h first q col
    · exact active_retained h first q c hr (fun hs => (by decide : ¬(2 : Fin 3).val < 2) (hkind.mp hs)) col
  · rw [columnValue,ite_eq_right active]
    have hn := (bandCandidate_mem_iff e p bin perm old seed k r b).not.mp (h.enabled_iff.not.mp active)
    obtain ⟨hs,hd,hw⟩ := bandCandidate_hole e p bin perm old seed positive first q dummy k r b hn
    cases col with
    | src => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hs.symm)
    | dst => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hd.symm)
    | width => exact hw.symm

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- The physical branch indexed by accepted words has exactly those count values. -/
theorem branches_count {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w)
    (b : {bits : HistogramBits e w // Accepted e j bits}) (a : A) (t : Fin e.count) :
    (((branches e j room) b a).val t) = value (b.val a t) := rfl

/-- The actual Boolean check returns one validity bit per seed. A source frame can
supply the matched sizes from the sorting/pool pass and the guessed count words jointly.
Every bit setting, including a malformed word tuple, has the displayed acceptance semantics. -/
theorem exists_checks [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ A, f.size ≤ source.size + 1 + Fintype.card A * guardBudget e.count w ∧
      ∀ x, (∀ a, f.eval x a = true) ↔ Accepted e
        (fun a => value (fun j => source.eval x (a,none,j)))
        (fun a t j => source.eval x (a,some t,j)) := by
  classical
  obtain ⟨g,hg,hvalue⟩ := exists_profileGuard e.count w
  let one (a : A) := g.subst (Frame.initial (fun i : Option (Fin e.count) × Fin w => (a,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames one
  let pick (a : A) : Σ _ : A, Unit := ⟨a,()⟩
  refine ⟨(joint.select pick).subst source, ?_, fun x => ?_⟩
  · have hlocal (a : A) : (one a).size ≤ guardBudget e.count w := by simpa [one,guardBudget] using hg
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · apply forall_congr'
    intro a
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have ha : ((joint.select pick).subst source).eval x a = g.eval z () := by
      simp [pick,he,one,z]
      congr 1
      funext i
      simp
    rw [ha]
    exact hvalue z

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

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

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

/-- Row-wise field values suffice to present a complete padded cable table. This criterion
also applies to live circuit outputs that were produced by a previous shortening round. -/
theorem represents_of_rows {x : Inputs B S E k w → Bool}
    (occupied : ∀ e : N.Edge,
      (∀ side : Bool, address x (rows e) side = (site (if side then N.src e else N.dst e)).val) ∧
        value (fun j => x (.inr (rows e,.inl j))) = N.width e)
    (unused : ∀ i : Fin E, i ∉ Set.range rows →
      (∀ side, address x i side = (site (dummy (rowSlot i))).val) ∧
        value (fun j => x (.inr (i,.inl j))) = 0) :
    Represents N site rows dummy x := by
  constructor
  · intro i side
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact ((occupied e).1 side).trans (congrArg Fin.val (storedSite_occupied N site rows dummy e side)).symm
    · exact ((unused i hi).1 side).trans (congrArg Fin.val (storedSite_unused N site rows dummy i hi side)).symm
  · intro i
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact (occupied e).2.trans (width_slot N rows dummy e).symm
    · exact (unused i hi).2.trans (unused_row N rows dummy i hi).2.2.symm

variable [Fintype B]

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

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

-- OAI.Computability.BorderVNP.ShortenStaticTerminalCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticTerminalCircuit

open Packing Packing.Word ParseBatchSort VPVNP.VerifierNetwork StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- All addresses fit a single word whenever the static site rectangle fits. -/
theorem address_fits (oldSites seeds w : ℕ) (d : Fin D) (side : Bool) {seed : ℕ}
    (hs : seed < seeds) (hcapacity : siteCapacity e oldSites seeds ≤ 2^w) :
    address e oldSites d side seed < 2^w := by
  apply lt_of_lt_of_le _ hcapacity
  unfold address siteCapacity
  apply Nat.add_lt_add_left
  calc
    (terminalCode e d side).val + Fintype.card (TemplateSite e) * seed
        < Fintype.card (TemplateSite e) + Fintype.card (TemplateSite e) * seed :=
      Nat.add_lt_add_right (terminalCode e d side).isLt _
    _ = Fintype.card (TemplateSite e) * (seed+1) := by ring
    _ ≤ seeds * Fintype.card (TemplateSite e) := by
      rw [Nat.mul_comm seeds]
      exact Nat.mul_le_mul_left _ hs

private theorem expression_value (oldSites : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ) :
    (expression e oldSites d side).eval x = address e oldSites d side (x ()) := by
  simp only [expression, WidthExpr.eval, Op.apply, PoolCircuit.scale_eval, address, Nat.add_assoc]

private theorem expression_fits (oldSites w : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ)
    (hx : x () < 2^w) (haddr : address e oldSites d side (x ()) < 2^w) :
    (expression e oldSites d side).Fits w x := by
  unfold address at haddr
  refine ⟨by change oldSites + _ < _; omega, PoolCircuit.scale_fits _ _ _ _ hx (by omega), ?_⟩
  simpa only [Op.apply, WidthExpr.eval, PoolCircuit.scale_eval, Nat.add_assoc] using haddr

private theorem expression_nodes (oldSites : ℕ) (d : Fin D) (side : Bool) :
    (expression e oldSites d side).nodes = nodeBudget e := by
  change 1 + (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 1 =
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2
  omega

/-- Compute both signed endpoint addresses for every candidate in parallel.
All candidates share the source frame, so its gates are charged once. -/
theorem exists_terminalFrame {U σ : Type*} [Fintype U] [Fintype σ] (oldSites : ℕ)
    (axis : U → Fin D) (w : ℕ) (source : Frame σ (U × Fin w)) :
    ∃ f : Frame σ (U × Bool × Fin w),
      f.size ≤ source.size + 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (u : U) (side : Bool),
        let seed := value (fun j => source.eval x (u,j))
        address e oldSites (axis u) side seed < 2^w →
        value (fun j => f.eval x (u,side,j)) = address e oldSites (axis u) side seed := by
  let single (v : U × Bool) :=
    ((expression e oldSites (axis v.1) v.2).frame w).subst
      (Frame.initial (fun z : Unit × Fin w => (v.1,z.2)))
  obtain ⟨joint,hsize,heval⟩ := Crossing.exists_parallelFrames single
  let out (z : U × Bool × Fin w) : Σ _ : U × Bool, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select out).subst source, ?_, ?_⟩
  · have hs (v : U × Bool) : (single v).size ≤ nodeBudget e * (100*(w+1)^2) := by
      simp only [single, Frame.subst_size, Frame.initial_size, zero_add]
      simpa only [expression_nodes] using (expression e oldSites (axis v.1) v.2).frame_size w
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h
    change (∑ v : U × Bool, (single v).size) ≤ (Fintype.card U * 2) *
      (nodeBudget e * (100*(w+1)^2)) at h
    have hsum : joint.size ≤ 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) := by
      apply hsize.trans
      exact Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using h) 1
    simp only [Frame.subst_size, Frame.select_size]
    omega
  · intro x u side seed h
    let z (i : Unit × Fin w) := source.eval x (u,i.2)
    let fields (i : Unit) := value (fun j => z (i,j))
    have hv : (fun j => ((joint.select out).subst source).eval x (u,side,j)) =
        ((expression e oldSites (axis u) side).frame w).eval z := by
      funext j
      simp [Frame.subst_eval, out, heval, single, z]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((expression e oldSites (axis u) side).frame_value w z
      (expression_fits e oldSites w (axis u) side fields (value_lt _) h)).trans
      (expression_value e oldSites (axis u) side fields)

end Shortening.StaticTerminalCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Word ParseBatchSort VPVNP.VerifierNetwork Shortening Shortening.StaticRows

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

variable {A : Type*} (seed : A → ℕ) (oldSites oldEdges : ℕ)

private theorem product_width (u : TemplateEdge e) (x : Option (Fin e.count) → ℕ) :
    (operand e u).2 * x (operand e u).1 = templateWidth e (x none) (fun t => x (some t)) u := by
  rcases u with _ | ⟨_,_⟩ | ⟨_,_⟩ <;> exact Nat.mul_comm _ _

private theorem expression_eval (a : A) (u : TemplateEdge e) (c : Column) (x : Option (Fin e.count) → ℕ) :
    (expression e seed oldSites oldEdges a u c).eval x = read e seed oldSites oldEdges a u x c := by
  cases c <;> first | rfl | exact (PoolCircuit.scale_eval _ _ _).trans (product_width e u x)

private theorem expression_fits (a : A) (u : TemplateEdge e) (c : Column) (w : ℕ)
    (x : Option (Fin e.count) → ℕ) (hx : ∀ i, x i < 2^w) (hc : read e seed oldSites oldEdges a u x c < 2^w) :
    (expression e seed oldSites oldEdges a u c).Fits w x := by
  cases c <;> first | exact hc | exact PoolCircuit.scale_fits w x _ _ (hx _) ((product_width e u x).trans_lt hc)

private theorem expression_nodes (a : A) (u : TemplateEdge e) (c : Column) :
    (expression e seed oldSites oldEdges a u c).nodes ≤ nodeBudget e u := by
  cases c <;> dsimp only [expression,nodeBudget,WidthExpr.nodes] <;> omega

/-- All seeds share the producing frame. Its gates are paid once, and the remaining
gate count is linear in the number of seeds and quadratic in the binary word width.
The coefficient is determined by the fixed paid identity. -/
theorem exists_bankFrame [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ (A × TemplateEdge e × Column × Fin w),
      f.size ≤ source.size + 1 + Fintype.card A *
        (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A) (u : TemplateEdge e) (c : Column),
        let fields := fun i => value (fun j => source.eval x (a,i,j))
        read e seed oldSites oldEdges a u fields c < 2^w →
        value (fun j => f.eval x (a,u,c,j)) = read e seed oldSites oldEdges a u fields c := by
  classical
  let localFrame (t : A × TemplateEdge e × Column) :=
    ((expression e seed oldSites oldEdges t.1 t.2.1 t.2.2).frame w).subst
      (Frame.initial (fun i : Option (Fin e.count) × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames localFrame
  let pins (i : A × TemplateEdge e × Column × Fin w) : Σ _ : A × TemplateEdge e × Column, Fin w :=
    ⟨(i.1,i.2.1,i.2.2.1),i.2.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (t : A × TemplateEdge e × Column) : (localFrame t).size ≤ nodeBudget e t.2.1 * (100*(w+1)^2) := by
      simp only [localFrame,Frame.subst_size,Frame.initial_size,zero_add]
      exact ((expression e seed oldSites oldEdges t.1 t.2.1 t.2.2).frame_size w).trans
        (Nat.mul_le_mul_right _ (expression_nodes e seed oldSites oldEdges _ _ _))
    have hcard : Fintype.card Column = 4 := by decide
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have hreshape : (∑ t : A × TemplateEdge e × Column, nodeBudget e t.2.1 * (100*(w+1)^2)) =
        Fintype.card A * (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul, Nat.mul_assoc 4]
      simp
    rw [hreshape] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x a u c fields h
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have hf : (expression e seed oldSites oldEdges a u c).Fits w fields :=
      expression_fits e seed oldSites oldEdges a u c w fields (fun _ => value_lt _) h
    have hx : (fun j => ((joint.select pins).subst source).eval x (a,u,c,j)) =
        ((expression e seed oldSites oldEdges a u c).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,localFrame,z]
      congr 1
      funext i
      simp
    rw [hx]
    exact ((expression e seed oldSites oldEdges a u c).frame_value w z hf).trans
      (expression_eval e seed oldSites oldEdges a u c fields)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Going through the dense layout preserves the original sparse query number. -/
theorem densePublicRows_slot (e : N.Edge) : densePublicRows N rows (denseSlot N rows e) = rows e :=
  congrArg rows ((denseSlot N rows).symm_apply_apply e)

/-- The occupied sparse public rows are exactly the same set after the dense relabeling. -/
theorem densePublicRows_range : Set.range (densePublicRows N rows) = Set.range rows := by
  ext i
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(denseSlot N rows).symm v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨denseSlot N rows v,densePublicRows_slot N rows v⟩

/-- The same physical input bits represent the dense layout with sparse queries, including
the inactive loops reserved at the same sites. This is the presentation used with
`Packing.Names.localRecords_denseLayout`. -/
theorem represents_denseLayout {x : Inputs B S E k w → Bool} (h : Represents N site rows dummy x) :
    Represents (denseLayout N rows) site (densePublicRows N rows) dummy x := by
  apply represents_of_rows
  · intro v
    obtain ⟨e,rfl⟩ := (denseSlot N rows).surjective v
    rw [densePublicRows_slot]
    have src : (denseLayout N rows).src (denseSlot N rows e) = N.src e := src_slot N _ _ e
    have dst : (denseLayout N rows).dst (denseSlot N rows e) = N.dst e := dst_slot N _ _ e
    have width : (denseLayout N rows).width (denseSlot N rows e) = N.width e := width_slot N _ _ e
    rw [src,dst,width]
    constructor
    · intro side
      cases side
      · exact (h.addresses (rows e) false).trans (congrArg (fun s => (site s).val) (dst_slot N rows dummy e))
      · exact (h.addresses (rows e) true).trans (congrArg (fun s => (site s).val) (src_slot N rows dummy e))
    · exact (h.widths (rows e)).trans (width_slot N rows dummy e)
  · intro i hi
    rw [densePublicRows_range] at hi
    have hole := unused_row N rows dummy i hi
    constructor
    · intro side
      cases side
      · exact (h.addresses i false).trans (congrArg (fun s => (site s).val) hole.2.1)
      · exact (h.addresses i true).trans (congrArg (fun s => (site s).val) hole.1)
    · exact (h.widths i).trans hole.2.2

end Shortening.PublicEndpoints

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

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenProfileCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Every physical profile site occupies its fixed bank position for every count tuple. -/
theorem profile_position (e : PaidIdentity K D m) (j : ℕ) (hist : Fin e.count → ℕ)
    (v : (e.profile j hist).Site) :
    (e.profile j hist).position v = bankPosition e (show BankSite e from v) := by
  change BankSite e at v
  rcases v with _ | _ | ⟨_,_⟩ <;> rfl

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

/-- The catalog applies to the concrete post-step quotient sites. Retained
old records are moved in their own copy; every joint histogram bank is
installed at the canonical representative of its seed's relative bin. -/
theorem actual_sites (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)
    (copyMotion : p.layout.Site → Fin pat.moves) (oldLift : p.layout.Site → HyperbolicHost I)
    (oldDeck : p.layout.Site → I → gamma 1) (ho : ∀ v, normalize (oldLift v) ∈ initial)
    (hm : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
      (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v))))
    (code : A → Fin pat.bins) (chartEq : ∀ a, g.chart a = pat.chart (code a))
    (deck : A → I → gamma 1)
    (hp : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)) :
    ∀ v : (physical p bin perm e positive q).Site,
      relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial := by
  rintro (v | ⟨a,v⟩)
  · change relative d (g.old v) ∈ _
    erw [hm v,relative_projection]
    exact Finset.mem_union_left _ (pat.mem_movedSites initial _ _ (ho v) _)
  · change relative d (g.project a ((g.chart a).atSite
      ((e.profile (SeedIntervals.blocks p.layout bin perm m a) (q a).val).position v))) ∈ _
    erw [hp,relative_projection,normalize_translate,chartEq,profile_position e _ _ v]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(code a,(v : BankSite e)),Finset.mem_univ _,rfl⟩)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackHeckeLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

omit [Fintype I] in
/-- Sampling preserves the old charge mask, including frozen cables. -/
theorem sampledBin_mask (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : (sampledBin input charged speed code frame carry i s e).isSome = charged i e := by
  cases hc : charged i e <;> simp [sampledBin, hc]

end Shortening.PackMotions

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

/-- Rewiring a valid tile and relative field yields its numeric bin key. -/
theorem tilePins_address (active : U → σ) (tile : U → ProductSlots q l → σ)
    (rel : U → Fin r → σ) (width : U → Fin w → σ) (x : σ → Bool)
    (b : B ↪ Fin (2^r)) (u : U) (a : (Fin q → Deck l) × B)
    (ht : x ∘ tile u = productWires l a.1) (hb : x ∘ rel u = (numberWords r).symm (b a.2)) :
    value (x ∘ (tilePins active tile rel width).key u) = (tileBinCode q l b a).val := by
  have hp : x ∘ (tile u ∘ (keySlots q l).symm) = keyWord q l a.1 := by
    funext j
    exact congrFun ht ((keySlots q l).symm j)
  change value (x ∘ prepend _ _) = value (prepend _ _)
  rw [prepend_map,hp,hb]

variable [Fintype U] [Fintype B] [Fintype σ]
variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) (code : B ↪ Fin (2^r))

/-- Exact bin populations on all legal product-tile addresses of a sparse moved table. -/
theorem tileFrame_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (binWord : ∀ e a, bin e = some a → x ∘ rel (slot e) = (numberWords r).symm (code a.2))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (frame (tilePins active tile rel width) (tileBinCode q l code)).eval x (a,j)) =
      SeedIntervals.count N bin a :=
  frame_count _ _ _ _ _ _ ⟨enabled, empty, fun e a he =>
    tilePins_address _ _ _ _ _ _ _ _ (tileWord e a he) (binWord e a he), widthWord⟩ fits a

/-- Size on the actual cover: one marker per legal tile/bin pair. The key has
ninety bits per cover level per factor, plus the relative-bin ordinal. -/
theorem tileFrame_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (frame (tilePins active tile rel width) (tileBinCode q l code)).size ≤
      2*(n+1)*laneCost (Nat.clog 2 n) (r+q*(30*(l+1)*3)) w := by
  simpa only [Fintype.card_prod] using frame_size (tilePins active tile rel width) (tileBinCode q l code)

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

omit [Fintype U] [Fintype σ] in
private theorem digit_size (u : U) (j : Fin r) : (digit flag code u j).size ≤ 2*Fintype.card B+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    split <;> rfl

omit [Fintype U] [Fintype σ] in
private theorem digit_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (digit flag code u j).eval x = (numberWords r).symm (code b) j := by
  have single (c : B) :
      ((if (numberWords r).symm (code c) j then Expr.input (flag u c) else .const false).eval x = true) ↔
        (numberWords r).symm (code c) j = true ∧ c = b := by
    cases (numberWords r).symm (code c) j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [digit,Expr.eval_disjoin_true,single]

/-- The binary representation of a valid tag is the chosen numerical bin code. -/
theorem ordinals_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (ordinals flag code).eval x (u,j) = (numberWords r).symm (code b) j := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  rw [ordinals, Frame.step_eval, hid]
  exact digit_eval flag code x u b h j

/-- Binary tag computation is linear in row count, with a fixed finite-bin factor. -/
theorem ordinals_size : (ordinals flag code).size ≤ Fintype.card U*r*(2*Fintype.card B+1) := by
  simpa only [ordinals,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin] using
    Frame.step_size_le (Frame.initial (id : σ → σ))
      (fun uj : U × Fin r => digit flag code uj.1 uj.2) _ (fun uj => digit_size flag code uj.1 uj.2)

variable (active : U → σ) (tile : U → ProductSlots q l → σ) (width : U → Fin w → σ)

/-- Work is linear in public rows and legal tile-bin pairs times a polynomial
in sort depth and binary widths. The tag lookup never scans the tiles. -/
theorem fromRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (fromRows flag code active tile width).size ≤ Fintype.card U*r*(2*Fintype.card B+1) +
      2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w := by
  intro n
  rw [fromRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (ordinals_size flag code) (tileFrame_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The one-hot batch computes the population used by every direction pool. It
requires no tag, geometric or width field to be meaningful on inactive rows. -/
theorem fromRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (tag : ∀ e a, bin e = some a → ∀ c, x (flag (slot e) c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (fromRows flag code active tile width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [fromRows,Frame.subst_eval]
  refine tileFrame_count N bin slot (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u)
    (fun u j => Sum.inr (u,j)) (fun u => Sum.inl ∘ width u) code
    ((ordinals flag code).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using tileWord
  · intro e b hb
    funext j
    rw [Function.comp_apply, Frame.withInput_eval_inr, ordinals_eval flag code x (slot e) b.2 (tag e b hb)]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckInverseFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private theorem conjugate_poly : Poly conjugateCoords := by
  have neg {f : Input → ℕ} (hf : Poly f) : Poly (fun p => complement p.1 (f p)) := by
    have h := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _ |>.comp Poly.fst).pair hf)
    exact modularRemainder_poly.comp (h.pair Poly.fst)
  exact Poly.pair (by fun_prop) ((neg (by fun_prop)).pair
    ((neg (by fun_prop)).pair (neg (by fun_prop))))

private theorem complement_val {m : ℕ} [NeZero m] (v : ZMod m) :
    complement m v.val = (-v).val := by
  have hv := (ZMod.val_lt v).le
  have hd : (((m : ℤ) - (v.val : ℤ)).natAbs) = m-v.val := by
    rw [← Nat.cast_sub hv,Int.natAbs_natCast]
  rw [complement,hd,← ZMod.val_natCast,Nat.cast_sub hv,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]

private theorem conjugate_correct (l : ℕ) (x : Deck l) :
    conjugateCoords (⟨7^l,by positivity⟩,binaryCoords l (deckAddress l x).val) =
      binaryCoords l (deckAddress l x⁻¹).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  change conjugateCoords (_,binaryCoords l (reduce l v.val.val)) =
    binaryCoords l (reduce l (v.val⁻¹ : Orderˣ).val)
  rw [inverse_star v.val v.2.1]
  rcases v.val.val with ⟨s,i,j,k⟩
  simp [conjugateCoords,binaryCoords,reduce,QuaternionAlgebra.star_mk,complement_val]

/-- Modular conjugation computes the inverse deck address on the physical
coordinate bits with a polynomial number of gates in the cover depth. -/
theorem deckInverse_frames :
    ∃ C e : ℕ, ∀ l, ∃ f : Frame (Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires l x) = deckWires l x⁻¹ := by
  obtain ⟨p⟩ := conjugate_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let bound : TimeBound := 3*wt + .const C*TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := bound.growth
  refine ⟨D,z,?_⟩
  intro l
  let W := 40*(l+1)
  let pre := codeWord (7^l).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [bound,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : Input := (⟨7^l,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length l
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega)
      (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (conjugateCoords src)) (pick i) at heval
    rw [show conjugateCoords src = binaryCoords l (deckAddress l x⁻¹).val from conjugate_correct l x] at heval
    exact heval

/-- Inverting the key output by the score circuit and exposing all physical
posttranslation wires takes one modular conjugation per surface factor. -/
theorem inverseKey_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (Fin (keyWidth q l)) (ProductSlots q l),
      f.size ≤ 1+q*C*(l+1)^e ∧ ∀ h : Fin q → Deck l, f.eval (keyWord q l h) = productWires l h⁻¹ := by
  obtain ⟨C,e,hC⟩ := deckInverse_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨inv,hs,he⟩ := hC l
  let input (i : Fin q) := Frame.initial (fun b => keySlots q l (i,b))
  let each (i : Fin q) := inv.subst (input i)
  obtain ⟨all,ha,hev⟩ := Crossing.exists_parallelFrames each
  refine ⟨all.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hsize : all.size ≤ 1 + q*inv.size := by simpa [each,input] using ha
    exact hsize.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hs) 1)
  · intro h
    funext ⟨i,b⟩
    have hi : (input i).eval (keyWord q l h) = deckWires l (h i) := funext fun _ => by simp [input]
    rw [Frame.select_eval,hev,Frame.subst_eval,hi,he]
    rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Boolean circuit for every reserved hook and retained cable row. The cost is linear in the
number of old descriptors at fixed dimension and paid identity, and quadratic in word bits. -/
theorem exists_oldBandFrame {σ : Type*} [Fintype σ] (oldSites oldEdges w : ℕ)
    (source : Frame σ (Row oldEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row oldEdges D × Output w),
      f.size ≤ source.size + 1 + oldEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ (x : σ → Bool) (r : Row oldEdges D),
        let flags := fun t => source.eval x (r,.inl t)
        let raw := fun t => value (fun j => source.eval x (r,.inr (t,j)))
        (enabled r.2.2 (isPrefix r.2.1) flags = true → r.2.2.val < 2 →
          ∀ side, address e oldSites (direction r.2.1) side (raw .seed) < 2^w) →
        f.eval x (r,.inl ()) = enabled r.2.2 (isPrefix r.2.1) flags ∧
        ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
          columnValue r.2.2 (isPrefix r.2.1) flags (expandWords e oldSites (direction r.2.1) raw) c := by
  let R := Row oldEdges D
  let seeds : Frame (R × DirectoryInput w) (R × Fin w) := Frame.initial fun z => (z.1,.inr (.seed,z.2))
  obtain ⟨term,hterm,termValue⟩ := exists_terminalFrame e oldSites (fun r : R => direction r.2.1) w seeds
  let complete := term.withInput.select expandPin
  let kind := fun r : R => r.2.2
  let matched := fun r : R => isPrefix r.2.1
  let localRows := frame kind matched complete
  refine ⟨localRows.subst source,?_,?_⟩
  · have hc : Fintype.card R = oldEdges*(2*D+1)*3 := by
      simp [R,Row,Band,Nat.mul_assoc,Nat.mul_comm]
    have hcpl : complete.size = term.size := by simp [complete]
    have hs := frame_size kind matched complete
    have hseed : seeds.size = 0 := Frame.initial_size _
    rw [hseed,zero_add] at hterm
    rw [hcpl] at hs
    rw [Frame.subst_size]
    change source.size + (frame kind matched complete).size ≤ _
    rw [hc] at hs hterm
    calc
      _ ≤ source.size + ((1 + oldEdges*(2*D+1)*3*(2*nodeBudget e*(100*(w+1)^2))) +
        oldEdges*(2*D+1)*3*(64*(1+3*w))) := Nat.add_le_add_left (hs.trans (Nat.add_le_add_right hterm _)) _
      _ = _ := by ring
  · intro x r flags raw hfit
    let y := source.eval x
    let z := fun i => complete.eval y (r,i)
    have hf : (z ∘ Sum.inl) = flags := by
      funext t
      simp [z,complete,expandPin,Frame.select_eval,Frame.withInput_eval_inl,flags,y]
    let actual := fun t : Word => value (fun j => z (.inr (t,j)))
    let ideal := expandWords e oldSites (direction r.2.1) raw
    have hcopy (t : Word) (hpos : t ≠ .terminalPos) (hneg : t ≠ .terminalNeg) : actual t = ideal t := by
      cases t <;> first | contradiction | (simp only [actual,ideal,z,complete,expandPin,expandWords,
        Frame.select_eval,Frame.withInput_eval_inl]; rfl)
    have he := frame_eval kind matched complete y r
    change localRows.eval y (r,.inl ()) = enabled (kind r) (matched r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun j => localRows.eval y (r,.inr (c,j))) =
        columnValue (kind r) (matched r) (z ∘ Sum.inl) actual c at he
    rw [hf] at he
    simp only [Frame.subst_eval]
    refine ⟨he.1,fun c => (he.2 c).trans ?_⟩
    change columnValue r.2.2 (isPrefix r.2.1) flags actual c = columnValue r.2.2 (isPrefix r.2.1) flags ideal c
    cases hp : enabled r.2.2 (isPrefix r.2.1) flags
    · cases c <;> simp [columnValue,hp,hcopy .pad (by decide) (by decide)]
    · by_cases hk : r.2.2.val = 2
      · cases c <;> simp [columnValue,hp,activeWord,hk,hcopy .span (by decide) (by decide),
          hcopy .oldSrc (by decide) (by decide),hcopy .oldDst (by decide) (by decide)]
      · have haddr (side : Bool) : value (fun j => term.eval y (r,side,j)) =
            address e oldSites (direction r.2.1) side (raw .seed) := by
          have hs : value (fun j => seeds.eval y (r,j)) = raw .seed := by simp [seeds,raw,y]
          exact (termValue y r side (by rw [hs]; exact hfit hp (by omega) side)).trans
            (congrArg (address e oldSites (direction r.2.1) side) hs)
        have hall : actual = ideal := by
          funext t
          cases t <;> first | exact hcopy _ (by decide) (by decide) |
            (simp only [actual,ideal,z,complete,expandPin,expandWords,Frame.select_eval,Frame.withInput_eval_inr];
             exact haddr _)
        rw [hall]

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticOldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

omit [Field K] [Fintype A] in
/-- Both descriptor cases supply the exact width of the corresponding old band. -/
theorem emittedSpan_eq (c : p.layout.Edge) (b : Band D) :
    emittedSpan (m := m) p bin perm seed c b = (SeedIntervals.layout p.layout bin perm m).width (c,b) := by
  unfold emittedSpan
  split
  · rename_i h
    exact (frozen_width p.layout bin perm m 0 c h b).symm
  · rename_i a h
    exact (descriptor_width p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).symm

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

omit [Fintype A] in
/-- The arithmetic computation of both terminal identifiers supplies the exact mux input
columns required for the physically sewn row. -/
theorem DirectoryRepresents.expanded
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) :
    Represents e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 flag
      (expandWords e nSites (direction r.2.1) v) where
  occupied := h.occupied
  charged c hc := (h.flags c hc).1
  orientation c hc := (h.flags c hc).2
  src c hc := (h.fields c hc).1
  dst c hc := (h.fields c hc).2.1
  span c hc := (h.fields c hc).2.2.trans (emittedSpan_eq _ _ _ _ _ _)
  pad := h.padding
  terminal := by
    intro c hc d hb a ha side
    have hid := h.seedNumber c hc d hb a ha
    cases side <;> simp only [expandWords,hb,direction,Option.elim_some,hid] <;> rfl

/-- Every used inverse-seed address fits in the allocated global site-ID field, regardless
of the contents of the unused seed operands of absent or retained candidates. -/
theorem DirectoryRepresents.usedAddressFits
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) {w : ℕ}
    (hc : siteCapacity e nSites nSeeds ≤ 2^w)
    (hused : enabled r.2.2 (isPrefix r.2.1) flag = true) (hkind : r.2.2.val < 2) (side : Bool) :
    address e nSites (direction r.2.1) side (v .seed) < 2^w := by
  obtain ⟨c,hr,hs⟩ := (bandCandidate_mem_iff e p bin perm old seed _ _ _).mp (h.expanded.enabled_iff.mp hused)
  obtain ⟨ht,d,hb⟩ := (selected_iff p bin perm _ _).mp (hs.mpr hkind)
  cases ha : bin c with
  | none => simp [ha] at ht
  | some a =>
    rw [h.seedNumber c hr d hb a ha]
    exact address_fits e nSites nSeeds w _ _ (seed ((perm d).symm a)).isLt hc

/-- A single shared Boolean circuit returns exact occupancy, source, destination and width
for every reserved hook/retained slot on every histogram branch. -/
theorem exists_physical_oldRows {σ : Type*} [Fintype σ] (e : PaidIdentity K D m) (nSites nEdges w : ℕ)
    (source : Frame σ (Row nEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row nEdges D × Output w),
      f.size ≤ source.size + 1 + nEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] {nSeeds : ℕ}
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
        (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (x : σ → Bool) (r : Row nEdges D),
        siteCapacity e nSites nSeeds ≤ 2^w →
        DirectoryRepresents e p bin perm positive oldSite old seed dummy r
          (fun t => source.eval x (r,.inl t))
          (fun t => value (fun j => source.eval x (r,.inr (t,j)))) →
        ∀ (first : Fin D × Bool) (q : Counts e p bin perm),
          (f.eval x (r,.inl ()) = true ↔ bandCandidate e nSeeds r.2.2 r.1 r.2.1 ∈
            Set.range (outputRows e p bin perm positive first q old seed)) ∧
          ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
            paddedField e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 first q c := by
  obtain ⟨f,hsize,hf⟩ := exists_oldBandFrame e nSites nEdges w source
  refine ⟨f,hsize,?_⟩
  intro P bits A _ nSeeds p bin perm positive oldSite old seed dummy x r hc hr first q
  have he := hf x r (hr.usedAddressFits hc)
  have hs := hr.expanded.correct first q
  exact ⟨he.1 ▸ hs.1,fun c => (he.2 c).trans (hs.2 c)⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals StaticRows

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {nSeeds : ℕ}

omit [Fintype A] in
/-- Every old-band input pin is the corresponding static candidate, including its holes. -/
theorem candidateEquiv_old (n : ℕ) (seed : A ≃ Fin nSeeds) (r : Serializer.Row n D) :
    candidateEquiv e n seed (.inl r) = bandCandidate e nSeeds r.2.2 r.1 r.2.1 := by
  apply Fin.ext
  rw [bandCandidate_val]
  change (bandRow D r.2.1).val + (2*D+1)*r.1.val + (n*(2*D+1))*r.2.2.val = _
  ring

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Every paid-bank input pin occupies the corresponding physical cable row. -/
theorem candidateEquiv_bank {n : ℕ} (old : p.layout.Edge ↪ Fin n) (seed : A ≃ Fin nSeeds)
    (a : A) (u : TemplateEdge e) :
    candidateEquiv e n seed (.inr (a,u)) = edgeRows e p bin perm old seed.toEmbedding (.inr (.inr ⟨a,u⟩)) := by
  apply Fin.ext
  rw [bankRow]
  change 3*(n*(2*D+1)) + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*(seed a).val) = _
  simp only [Equiv.toEmbedding_apply]
  ring

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening StaticRows CombiningStep SeedIntervals

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : Crossing.PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The arithmetic formulas agree with the fields of the actual branch for every cable. -/
theorem read_physical (a : A) (u : TemplateEdge e) (c : Column) :
    read e (fun s => (seed s).val) nSites nEdges a u
      (fun f => f.elim (blocks p.layout bin perm m a) (q a).val) c =
    physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  have hf := bank_fields e p bin perm positive first q a u
  cases c with
  | row => exact (bankRow e p bin perm oldEdge seed a u).symm
  | source =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | destination =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.2.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | width => exact hf.2.2.symm

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {B σ : Type*} [Fintype B] [Fintype σ]
variable {n nSeeds s w : ℕ} (seed : A ≃ Fin nSeeds)

variable (sites : Frame σ (Fin s × B))
variable (old : Frame σ (Serializer.Row n D × Serializer.Output w))
variable (bank : Frame σ (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w))

/-- Fixed permutation and field wiring charge at most one gate beyond the producing frames. -/
theorem merge_size : (merge e seed sites old bank).size ≤ sites.size + old.size + bank.size + 1 := by
  have hp : (present σ).size ≤ 1 := by
    simpa [present] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
      (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simp only [merge,Frame.select_size,parallelFrame_size]
  omega

variable (x : σ → Bool)

/-- Site payloads are forwarded without changes to their public names or bits. -/
theorem merge_site (i : Fin s) (j : B) :
    (merge e seed sites old bank).eval x (.inl (.inl (i,j))) = sites.eval x (i,j) := by
  simp [merge,pin]

/-- An old band's occupancy remains the computed enable bit, even for a zero-width live hook. -/
theorem merge_present_old (r : Serializer.Row n D) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inl r))) = old.eval x (r,.inl ()) := by
  simp [merge,pin]

/-- Every cable in the fixed seed template is present on every accepted histogram branch. -/
theorem merge_present_bank (a : A) (u : TemplateEdge e) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inr (a,u)))) = true := by
  simp [merge,pin,present,StatementCircuit.Expr.eval]

/-- The three numeric fields in an old-band row are the outputs of that band serializer. -/
theorem merge_field_old (r : Serializer.Row n D) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inl r)) col j))) =
      value (fun j => old.eval x (r,.inr (col,j))) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

/-- The source, target and width words in a seed row are the actual compiled bank fields. -/
theorem merge_field_bank (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inr (a,u))) col j))) =
      value (fun j => bank.eval x (a,u,bankColumn col,j)) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInverseSeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open PackedHistogram VPVNP.VerifierNetwork ParseBatchSort Shortening

/-- Obtain all inverse seed addresses in a single parallel batch of sort-and-scan reads. -/
theorem inverse_seed_frames {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
    (D k w : ℕ) (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k))
    (name : A → Fin (2^w)) (perm : Fin D → Equiv.Perm A) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × Fin D × Fin w),
      f.size ≤ 1 + D * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ (x : σ → Bool) u a, value (x ∘ p.key u) = (code a).val →
        ∀ d, value (fun j => f.eval x (u,d,j)) = (name ((perm d).symm a)).val := by
  intro n
  let row (d : Fin D) := PackedLookup.lookup (layout A U) code
    (fun a => fixed (name ((perm d).symm a))) (fun u j => .input (p.key u j))
  obtain ⟨g,hg,eg⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun z => ⟨z.2.1,z.1,z.2.2⟩),?_,?_⟩
  · have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (d : Fin D) : (row d).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      apply (queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans
      exact Nat.mul_le_mul_right _ pad
    rw [Frame.select_size]
    exact hg.trans (Nat.add_le_add_left (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun d _ => hr d)) 1)
  · intro x u a hu d
    simp only [Frame.select_eval,eg]
    exact (PackedLookup.lookup_value (layout A U) code (fun a => fixed (name ((perm d).symm a)))
      (fun u j => .input (p.key u j)) x u a hu).trans (fixed_value _ _)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOldDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

private theorem span_eq {D m M : ℕ} [NeZero D] {K : Type*} {P : Type*} {bits : P → ℕ}
    (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin M) {A : Type} (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (c : p.layout.Edge) (b : Band D) :
    (CutCircuit.liveDescriptor p.layout slot bin perm m names c b).span =
      (layout (densePack p slot).layout (CutCircuit.denseBin p.layout slot bin) perm m).width
        (Names.denseSlot p.layout slot c,b) := by
  cases hb : bin c with
  | none =>
    rw [CutCircuit.live_frozen p.layout slot bin perm m names c hb b]
    apply Eq.symm
    apply frozen_width
    simpa only [CutCircuit.denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
  | some a =>
    rw [CutCircuit.live_charged p.layout slot bin perm m names c a hb b]
    exact (descriptor_width _ _ _ _ _ _ _).symm

/-- Assemble every row required by the old-band serializer on the same physical dense pack.
The frame is selected before the old layout, its table entries, bins and orientations. -/
theorem old_directory_frames {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A), nSeeds ≤ 2^w →
      ∃ f : Frame σ (Serializer.Row M D × Serializer.DirectoryInput w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
          (1 + D * (2*(Fintype.card A+M+1)*PublicPopulation.laneCost
            (Nat.clog 2 (Fintype.card A+M)) k w)) ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c) →
          (∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot) →
          (∀ c, x (col.positive (slot c)) = positive c) →
          (∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
            value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val) →
          (∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
            (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val) →
          ∀ r, Serializer.DirectoryRepresents e (densePack pack slot)
            (CutCircuit.denseBin pack.layout slot bin) perm (positive ∘ (Names.denseSlot pack.layout slot).symm)
            oldSite (CutCircuit.denseRows pack.layout slot) seed.toEmbedding dummy r
            (fun t => f.eval x (r,.inl t)) (fun t => value (fun j => f.eval x (r,.inr (t,j)))) := by
  obtain ⟨C,E,sc⟩ := CutCircuit.live_cut_frames D m hm
  refine ⟨C,E,fun nSites M nSeeds k w A σ _ _ p col code seed perm hn => ?_⟩
  obtain ⟨cuts,hc,ec⟩ := sc M k w p code perm
  obtain ⟨inv,hi,ei⟩ := PoolCircuit.inverse_seed_frames D k w p code
    (fun a => (seed a).castLE hn) perm
  let raw := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame cuts inv)
  let out := raw.select (select p col)
  refine ⟨out,?_,?_⟩
  · simp only [out,Frame.select_size,raw,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hc (by simpa only [Fintype.card_fin] using hi)
  · intro P bits pack bin positive oldSite slot x dummy hx fit widths occupied orient endpoints pad r
    let L := (densePack pack slot).layout
    let f := CutCircuit.denseBin pack.layout slot bin
    let old := CutCircuit.denseRows pack.layout slot
    let q := Names.denseSlot pack.layout slot
    have hrow (c : pack.layout.Edge) : old (q c) = slot c := by simp [old,q,CutCircuit.denseRows]
    have hbin (c : pack.layout.Edge) : f (q c) = bin c := by simp [f,q,CutCircuit.denseBin]
    constructor
    · simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,occupied]
      constructor
      · rintro ⟨c,h⟩
        exact ⟨q c,(hrow c).trans h⟩
      · rintro ⟨z,h⟩
        obtain ⟨c,rfl⟩ := q.surjective z
        exact ⟨c,(hrow c).symm.trans h⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,← h]
      exact ⟨(hx.active c).trans (congrArg Option.isSome (hbin c).symm),
        (orient c).trans (congrArg positive (q.symm_apply_apply c).symm)⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,parallelFrame_eval_inr,
        Frame.initial_eval,id_eq,← h]
      have hsrc : L.src (q c) = pack.layout.src c := Names.src_slot _ _ _ c
      have hdst : L.dst (q c) = pack.layout.dst c := Names.dst_slot _ _ _ c
      refine ⟨(endpoints c).1.trans (congrArg (fun z => (oldSite z).val) hsrc.symm),
        (endpoints c).2.trans (congrArg (fun z => (oldSite z).val) hdst.symm),?_⟩
      exact (ec pack.layout bin slot x hx fit widths c r.2.1 .span).trans
        ((span_eq pack slot bin perm _ c r.2.1).trans (Serializer.emittedSpan_eq _ _ _ _ _ _).symm)
    · simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,Function.comp_def] using pad r
    · intro z hz d hband a ha
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      have key := hx.address c a ((hbin c).symm.trans ha)
      simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inr,← h,hband,
        Option.elim_some,Fin.val_castLE,Equiv.toEmbedding_apply] using ei x (slot c) a key d

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Every seed profile has at most as many blocks as the total incoming width of one of its bins. -/
theorem blocks_le_count {P : Type*} {bits : P → ℕ} (N : Network D P bits) {A : Type}
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (a : A) :
    blocks N bin perm m a ≤ count N bin (perm 0 a) := by
  let f := fun i : Fin D => count N bin (perm i a) / D
  have hmin : Epoch.leastCount f ≤ f 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0))
  exact (Nat.div_le_self _ _).trans (hmin.trans (Nat.div_le_self _ _))

/-- The physical cable widths of the successor fit a word if the fixed bank multiplier times
each input population fits. This bound is independent of the history's actual histogram. -/
theorem physical_width_fits {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) {nSites nEdges nSeeds w : ℕ}
    (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (room : ∀ a, widthMultiplier e * count p.layout bin a < 2^w) (a : A) (u : TemplateEdge e) :
    BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width < 2^w := by
  let j := blocks p.layout bin perm m a
  have hterm (t : Fin e.count) : (q a).val t ≤ j :=
    (Finset.single_le_sum (f := (q a).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq
      (profileCounts_total e _ q a)
  let mul := (BankCircuit.operand e u).2
  have hm : mul ≤ widthMultiplier e :=
    (Finset.single_le_sum (f := fun z => (BankCircuit.operand e z).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  have hwidth : BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width ≤ mul*j := by
    rw [← BankCircuit.read_physical e p bin perm positive first q oldSite old seed a u .width]
    rcases u with u | ⟨t,v⟩ | ⟨t,z⟩
    · exact (Nat.mul_comm _ _).le
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
  exact hwidth.trans_lt ((Nat.mul_le_mul hm (blocks_le_count p.layout bin perm a)).trans_lt (room _))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSuccessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals CombiningStep StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable {nSites nEdges nSeeds w : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ≃ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm) {B : Type*}

private theorem bank_padded (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u (bankColumn col) =
      Serializer.fieldAt (Packing.Names.layout (output e p bin perm positive first q).layout
        (outputRows e p bin perm positive first q old seed.toEmbedding) dummy)
        (siteRows e p oldSite seed.toEmbedding) (Packing.Names.rowSlot (candidateEquiv e nEdges seed (.inr (a,u)))) col := by
  rw [candidateEquiv_bank e p bin perm old seed]
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let z : L.Edge := .inr (.inr ⟨a,u⟩)
  cases col
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.src_slot L names dummy z).symm
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.dst_slot L names dummy z).symm
  · exact (Packing.Names.width_slot L names dummy z).symm

set_option maxHeartbeats 2000000 in
/-- A fixed Boolean frame produces the next table for every choice of the old pack, bins and
histogram, at a cost linear in the number of candidate rows and quadratic in word length. -/
theorem exists_frame (B : Type*) [Fintype B] (nSites nEdges w : ℕ) (seed : A ≃ Fin nSeeds)
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w) (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame (Source e B A nSites nEdges nSeeds w)
        (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w),
      f.size ≤ cost e nEdges nSeeds w ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
        (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (first : Fin D × Bool) (q : Counts e p bin perm) (x : Source e B A nSites nEdges nSeeds w → Bool),
        SourceData e p bin perm positive oldSite old seed dummy first q x →
          Result e p bin perm positive oldSite old seed dummy first q x (f.eval x) := by
  let S := Source e B A nSites nEdges nSeeds w
  let sites : Frame S (Fin (siteCapacity e nSites nSeeds) × B) := Frame.initial Sum.inl
  let dir : Frame S (Serializer.Row nEdges D × Serializer.DirectoryInput w) := Frame.initial (Sum.inr ∘ Sum.inl)
  let hist : Frame S (A × Option (Fin e.count) × Fin w) := Frame.initial (Sum.inr ∘ Sum.inr)
  obtain ⟨fo,hfo,eo⟩ := Serializer.exists_physical_oldRows e nSites nEdges w dir
  obtain ⟨fb,hfb,eb⟩ := Packing.BankCircuit.exists_bankFrame e (fun a => (seed a).val) nSites nEdges w hist
  let f := merge e seed sites fo fb
  refine ⟨f,?_,?_⟩
  · have hsize := merge_size e seed sites fo fb
    have ha : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
    rw [ha] at hfb
    simp only [sites,dir,hist,Frame.initial_size,zero_add] at hsize hfo hfb
    dsimp only [f,cost,sites]
    omega
  intro P bits p bin perm positive oldSite old dummy first q x h
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let verts := siteRows e p oldSite seed.toEmbedding
  let padded := Packing.Names.layout L names dummy
  have oldVals (r : Serializer.Row nEdges D) := eo p bin perm positive oldSite old seed.toEmbedding dummy x r
    siteFits (by simpa [dir,Function.comp_def] using h.directory r) first q
  have bankVals (a : A) (u : TemplateEdge e) (c : Packing.BankCircuit.Column) :
      value (fun j => fb.eval x (a,u,c,j)) =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
    let raw (i : Option (Fin e.count)) := value (fun j => hist.eval x (a,i,j))
    have he : raw = fun i => i.elim (blocks p.layout bin perm m a) (q a).val := by
      funext i
      simpa [raw,hist] using h.histogram a i
    have hr : Packing.BankCircuit.read e (fun s => (seed s).val) nSites nEdges a u raw c =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
      rw [he]
      exact Packing.BankCircuit.read_physical e p bin perm positive first q oldSite old seed.toEmbedding a u c
    have room : Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c < 2^w := by
      cases c
      · exact (names _).isLt.trans_le edgeFits
      · exact (verts _).isLt.trans_le siteFits
      · exact (verts _).isLt.trans_le siteFits
      · exact h.bankWidths a u
    exact (eb x a u c (hr.trans_lt room)).trans hr
  have fields (i : Fin (edgeCapacity e nEdges nSeeds)) (col : Serializer.Column) :
      value (fun j => f.eval x (.inl (fieldPin i col j))) =
        Serializer.fieldAt padded verts (Packing.Names.rowSlot i) col := by
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_field_old,candidateEquiv_old]
      exact (oldVals r).2 col
    · exact (merge_field_bank e seed sites fo fb x a u col).trans
        ((bankVals a u _).trans (bank_padded e p bin perm positive oldSite old seed dummy first q a u col))
  refine ⟨fun z => (merge_site e seed sites fo fb x z.1 z.2).trans (Frame.initial_eval _ _ _),
    ⟨?_,fun i => fields i .width⟩,?_⟩
  · intro i side
    cases side
    · exact fields i .dst
    · exact fields i .src
  · intro i
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_present_old,candidateEquiv_old]
      exact (oldVals r).1
    · exact iff_of_true (merge_present_bank e seed sites fo fb x a u)
        ⟨.inr (.inr ⟨a,u⟩), (candidateEquiv_bank e p bin perm old seed a u).symm⟩

end Shortening.PublicEndpoints.Successor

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

variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

omit [NeZero D] in
/-- Each reserved cable row incurs at most three gates for the successor charge. -/
theorem withCharges_size : (withCharges e B nSites nEdges w seed f).size ≤ f.size + 3 * edgeCapacity e nEdges nSeeds := by
  have single (i : Fin (edgeCapacity e nEdges nSeeds)) : (chargeBit e B nSites nEdges w seed i).size ≤ 3 := by
    unfold chargeBit inherited
    cases (candidateEquiv e nEdges seed).symm i with
    | inr _ => exact le_rfl
    | inl r => by_cases hr : r.2.2.val = 2 <;> simp [hr,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial id) _ 3 single
  simp only [Frame.initial_size,Fintype.card_fin,zero_add] at hs
  simpa only [withCharges,Frame.subst_size,Frame.select_size,Frame.withInput_size,Nat.mul_comm 3] using Nat.add_le_add_left hs f.size

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

omit [NeZero D] in
/-- Site and cable bits, including occupancy, agree with the previous frame. -/
theorem withCharges_table (j : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :
    (withCharges e B nSites nEdges w seed f).eval x (.inl j) = f.eval x j := by
  simp [withCharges]

omit [NeZero D] in
private theorem withCharges_read (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = (f.eval x (.inr i) &&
      (((candidateEquiv e nEdges seed).symm i).elim
        (fun r => if r.2.2.val = 2 then x (.inr (.inl (r,.inl .charged))) else true)
        (fun _ => true))) := by
  simp only [withCharges,Frame.subst_eval,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,
    Frame.step_eval,chargeBit,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  cases (candidateEquiv e nEdges seed).symm i with
  | inr _ => rfl
  | inl r => by_cases h : r.2.2.val = 2 <;> simp [inherited,h,StatementCircuit.Expr.eval]

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include src out in
/-- Every physical cable's stored charge is the exact geometric post-mask of the sewn pack. -/
theorem withCharges_edge (z : EdgeShape e p bin perm) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z := by
  have present : f.eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) = true := (out.occupied _).mpr ⟨z,rfl⟩
  rw [withCharges_read,present,Bool.true_and]
  rcases z with (u | u) | c | ⟨a,v⟩
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,0)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inl u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).1.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,1)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inr u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).2.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old c.val.1,c.val.2,2)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inr (.inl c)) = candidateEquiv e nEdges seed (.inl r) :=
      (retained_candidate e p bin perm old seed.toEmbedding c).trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    exact ((src.directory r).flags c.val.1 rfl).1
  · rw [← candidateEquiv_bank e p bin perm old seed a v,Equiv.symm_apply_apply]
    rfl

include out in
/-- Every reserved hole is inactive, independently of its stale inherited charge word. -/
theorem withCharges_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = false := by
  have hn : f.eval x (.inr i) = false := Bool.not_eq_true _ |>.mp ((out.occupied i).not.mpr hi)
  rw [withCharges_read,hn,Bool.false_and]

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

omit [Fintype I] in
/-- Recovering a lifted point uses the carry of its own tile, including on seams. -/
theorem carry_smul_normalize (x : HyperbolicHost I) (i : I) :
    gammaSL 1 (carry x i) • normalize x i = x i := by
  change gammaSL 1 (toTile x i)⁻¹ • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

private theorem frame_position (p : Pattern I D) (n : Fin p.moves)
    (shift : I → gamma 1) (x : HyperbolicHost I) (i : I) :
    (gammaSL 1 (shift i) * (p.matrix n i *
      (gammaSL 1 (carry x (p.perm n i)) * (normalize x (p.perm n i)).toSL2R))) •
        UpperHalfPlane.I = moved p n shift x i := by
  rw [mul_smul,mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
  rfl

set_option maxHeartbeats 1200000 in
/-- For a fixed motion every retained site's address and successor index are
computed by a shared Boolean circuit polynomial in the cover depth. -/
theorem siteRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, SiteRow enum p e S n d f ∧ Frame.size f ≤ C*(d+1)^k := by
  let g (i : Fin q) := p.matrix n (enum i)
  let perm := (enum.trans (p.perm n)).trans enum.symm
  let types (t : ↥S) (j : Fin q) := (t.val (enum j)).toSL2R
  let classify (_ : ↥S) (u : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) :=
    decide (v.val = WithLp.toLp 2 (fun i => u (enum.symm i) • UpperHalfPlane.I))
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := ↥(p.nextSites e S))
    (g := g) (fun i => p.clears n (enum i))
  refine ⟨C,k,?_⟩
  intro d hd
  obtain ⟨f,hsize,he⟩ := h d hd perm types classify
  refine ⟨f,?_,hsize⟩
  intro shift x hx
  let old : ↥S := ⟨normalize x,hx⟩
  let mtx (i : Fin q) := gammaSL 1 (shift (enum i)) *
    (g i * (gammaSL 1 (carry x (enum (perm i))) * types old (perm i)))
  have hpos (i) : mtx i • UpperHalfPlane.I = moved p n shift x (enum i) := by
    simpa only [mtx,g,perm,Equiv.trans_apply,Equiv.apply_symm_apply,types,old]
      using frame_position p n shift x (enum i)
  have hrel : WithLp.toLp 2 (fun i => Cover.Frame.relativeFrame (mtx (enum.symm i)) •
      UpperHalfPlane.I) = normalize (moved p n shift x) := by
    ext1 i
    change Cover.Frame.relativeFrame _ • UpperHalfPlane.I = _
    rw [Cover.Frame.relativeFrame,mul_smul,hpos,Equiv.apply_symm_apply]
    rfl
  rw [siteInput,he]
  funext j
  cases j with
  | inl j =>
    change deckWires _ (Cover.Frame.frameCarry (mtx j.1) : Deck _) j.2 = _
    rw [Cover.Frame.frameCarry,hpos]
    rfl
  | inr j =>
    change decide (j.val = WithLp.toLp 2 (fun i => Cover.Frame.relativeFrame (mtx (enum.symm i)) •
      UpperHalfPlane.I)) = decide (j = movedIndex p e S n shift x hx)
    rw [hrel]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,Subtype.ext_iff]; rfl)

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

/-- A single circuit per depth handles all motions. Every descriptor of a
pack may read the same one-hot motion choice and posttranslation. -/
theorem motionRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MotionRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using siteRow_frames enum p e S
  let M := Finset.univ.sup C
  let u := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let Y : TimeBound := .const (90*q) * l + .const (p.nextSites e S).card
  let B : TimeBound := 1 + .const (p.moves*M) * TimeBound.variable^u + Y * .const (4*p.moves+1)
  obtain ⟨A,b,_,_,hB⟩ := B.growth
  refine ⟨A,b,?_⟩
  intro d hd
  choose rows hr hs using fun i => h i d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f,?_,?_⟩
  · intro n shift x hx
    rw [he,hr n shift x hx]
  · have hb (i) : (rows i).size ≤ M*(d+1)^u := (hs i).trans (Nat.mul_le_mul
      (Finset.le_sup (Finset.mem_univ i)) (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hout : Fintype.card (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) = Y.eval (d+1) := by
      simp [ProductSlots,Slots,Cover.AddressCircuit.width,Y,l,TimeBound.eval_add,TimeBound.eval_mul]
      ring
    have htotal := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_const,
      TimeBound.eval_numeral,TimeBound.eval_variable] at htotal
    rw [hout,Fintype.card_fin] at hf
    apply hf.trans
    rw [Nat.mul_assoc] at htotal
    exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans htotal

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

private theorem zeroTileInputs_size (T : Type*) [Fintype T] (q d : ℕ) :
    (zeroTileInputs T q d).size ≤ Fintype.card T + 180*q*(d+1) := by
  unfold zeroTileInputs
  apply (Frame.step_size_le _ _ 1 ?_).trans
  · simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring_nf; exact le_rfl
  · rintro (t | s | s) <;> rfl

set_option maxHeartbeats 1200000 in
/-- One circuit for all seed addresses and profile sites at the indicated depth.
The fixed chart lookup and modular deck multiplication have polynomial cost. -/
theorem bankRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, BankRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  let T := Fin p.bins × BankSite e
  let g (_ : Fin q) : Cover.Frame.SL := 1
  have hg (i) : Cover.Frame.Clears (g i) 0 := Cover.Frame.clears_lattice 1 (Subgroup.one_mem _)
  obtain ⟨M,k,h⟩ := geometricPackRow_frames (T := T) (I := ↥(p.nextSites e S)) hg
  simp only [Nat.mul_zero,Nat.add_zero] at h
  let B : TimeBound := .const (Fintype.card T) + .const (180*q) * TimeBound.variable +
    .const M * TimeBound.variable^k
  obtain ⟨C,u,_,_,hB⟩ := B.growth
  refine ⟨C,u,?_⟩
  intro d hd
  let types (t : T) (i : Fin q) := (bankPoint p e t (enum i)).toSL2R
  let classify (t : T) (_ : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) := decide (v = bankIndex p e S t)
  obtain ⟨row,hs,he⟩ := h d hd (Equiv.refl _) types classify
  refine ⟨row.subst (zeroTileInputs T q d),?_,?_⟩
  · intro t shift
    let v := Sum.elim (fun s : T => decide (s=t)) (productWires d fun i => (shift (enum i) : Deck d))
    have hread : (zeroTileInputs T q d).eval v = rowInput t (fun i => (shift (enum i) : Deck d)) (fun _ => (1 : Deck d)) := by
      funext j
      rcases j with t | s | s <;> simp [zeroTileInputs,v,rowInput,productWires,Expr.eval]
    change (row.subst _).eval v = _
    funext j
    rw [Frame.subst_eval,hread]
    have hout := he t (fun i => shift (enum i)) (fun _ => (1 : gamma 1))
    simp only [g,Equiv.refl_apply,map_one,one_mul,QuotientGroup.mk_one] at hout
    refine (congrFun hout j).trans ?_
    rcases j with ⟨i,s⟩ | v
    · change deckWires _ (Cover.Frame.frameCarry (gammaSL 1 (shift (enum i)) * types t i) : Deck _) s = _
      rw [Cover.Frame.frameCarry,mul_smul,UpperHalfPlane.toSL2R_smul_I]
      rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,classify,decide_eq_true_eq]
  · rw [Frame.subst_size]
    have bound := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const] at bound
    exact (Nat.add_le_add (zeroTileInputs_size T q d) hs).trans bound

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

private theorem bankRead_size (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    (bankRead q p e S d copies sites a v).size ≤ p.bins*Fintype.card (BankSite e) + 90*q*(d+2*p.depth+1) := by
  unfold bankRead
  apply (Frame.step_size_le _ _ 1 ?_).trans_eq
  · simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring
  · rintro (⟨k,u⟩ | s)
    · by_cases h : u=v <;> simp [h,Expr.size]
    · rfl

/-- Correctness of the hardwired bank-site tag requires only the seed bin and its tile. -/
theorem bankRead_eval (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds)
    (v : BankSite e) (z : BatchPorts q p S d copies sites seeds → Bool)
    (k : Fin p.bins) (shift : I → gamma 1)
    (hz : ∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) :
    (bankRead q p e S d copies sites a v).eval z =
      Sum.elim (fun u => decide (u=(k,v))) (productWires _ fun i => (shift (enum i) : Deck _)) := by
  funext j
  rcases j with ⟨h,u⟩ | s
  · by_cases he : u=v
    · subst u
      simp [bankRead,Expr.eval,hz]
    · simp [bankRead,he,Expr.eval]
  · simp [bankRead,Expr.eval,hz]

set_option maxHeartbeats 1200000 in
/-- The gate bound is linear in the number of reserved sites times a fixed
polynomial in the cover depth. There is no multiplicative bit-width or tile-count scan. -/
theorem batchRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ (copies sites seeds : ℕ) (home : Fin sites → Fin copies),
      ∃ f, BatchRows enum p e S d (seeds := seeds) home f ∧
        f.size ≤ (1 + StaticRows.siteCapacity e sites seeds) * C * (d+1)^k := by
  obtain ⟨M,u,hM⟩ := motionRow_frames enum p e S
  obtain ⟨B,v,hB⟩ := bankRow_frames enum p e S
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let bound : TimeBound := 1 + .const M * TimeBound.variable^u + .const (p.bins*Fintype.card (BankSite e)) +
    .const (90*q)*l + .const B*l^v
  obtain ⟨C,k,hC,_,hc⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd copies sites seeds home
  let o := d+2*p.depth
  obtain ⟨old,hold,hs⟩ := hM d hd
  obtain ⟨bank,hbank,ht⟩ := hB o (by dsimp [o]; omega)
  let Row := Fin sites ⊕ (Fin seeds × BankSite e)
  let Y := ProductSlots q o ⊕ ↥(p.nextSites e S)
  let lane : Row → Frame (BatchPorts q p S d copies sites seeds) Y := Sum.elim
    (fun r => old.subst (Frame.initial (oldPin q p S d home r)))
    (fun a => bank.subst (bankRead q p e S d copies sites a.1 a.2))
  obtain ⟨out,hout,he⟩ := exists_parallelFrames (out := fun _ : Row => Y) lane
  refine ⟨out.select (fun j => ⟨(siteOrdinal e sites seeds).symm j.1,j.2⟩),⟨?_,?_⟩,?_⟩
  · intro z r n shift x hx hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (old.subst (Frame.initial (oldPin q p S d home r))).eval z j = _
    have read : (Frame.initial (oldPin q p S d home r)).eval z = z ∘ oldPin q p S d home r :=
      funext (Frame.initial_eval _ _)
    rw [Frame.subst_eval,read,hz]
    exact congrFun (hold n shift x hx) j
  · intro z a v k shift hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (bank.subst (bankRead q p e S d copies sites a v)).eval z j = _
    rw [Frame.subst_eval,bankRead_eval enum p e S d copies sites a v z k shift hz]
    exact congrFun (hbank (k,v) shift) j
  · have hl : l.eval (d+1) = o+1 := by simp [l,o]; omega
    have hb := hc (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,hl] at hb
    have hlane (r : Row) : (lane r).size ≤ C*(d+1)^k := by
      rcases r with r | ⟨a,v⟩
      · change (old.subst (Frame.initial _)).size ≤ _
        rw [Frame.subst_size,Frame.initial_size,zero_add]
        omega
      · change (bank.subst (bankRead q p e S d copies sites a v)).size ≤ _
        rw [Frame.subst_size]
        have h := bankRead_size q p e S d copies sites a v
        change _ ≤ p.bins*Fintype.card (BankSite e) + 90*q*(o+1) at h
        omega
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    have hcard : Fintype.card Row = StaticRows.siteCapacity e sites seeds :=
      (Fintype.card_congr (siteOrdinal e sites seeds)).trans (Fintype.card_fin _)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hsum
    have hone : 1 ≤ C*(d+1)^k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hC.ne' (pow_ne_zero _ (by omega)))
    rw [Frame.select_size,add_mul,one_mul,Nat.add_mul,Nat.mul_assoc]
    exact hout.trans (Nat.add_le_add hone hsum)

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

private theorem classifiers_size : (classifiers row).size ≤ 1 + ∑ u, (row u).size := by
  simpa only [classifiers,Frame.select_size] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.1

private theorem classifiers_eval (x : σ → Bool) (u : U) (j : ProductSlots q l ⊕ B) :
    (classifiers row).eval x (u,j) = (row u).eval x j := by
  simpa only [classifiers, Frame.select_eval] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.2 x u j

variable (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Each row program's gate charge is counted once. There is no product
of row count with the number of absolute tiles. -/
theorem movedRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (movedRows row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  intro n
  rw [movedRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (classifiers_size row) (fromRows_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The wired batch returns the exact population of the network's moved
bin, using the one-row classifier equality only at live cable names. -/
theorem movedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → ∀ j, (row (slot e)).eval x (.inl j) = productWires l a.1 j)
    (tag : ∀ e a, bin e = some a → ∀ c, (row (slot e)).eval x (.inr c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (movedRows row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [movedRows, Frame.subst_eval]
  refine fromRows_count (fun u b => Sum.inr (u,Sum.inr b)) code (Sum.inl ∘ active)
    (fun u j => Sum.inr (u,Sum.inl j)) (fun u => Sum.inl ∘ width u) N bin slot
    ((classifiers row).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · intro e b hb
    funext j
    rw [Function.comp_apply,Frame.withInput_eval_inr,classifiers_eval,tileWord e b hb]
  · intro e b hb c
    rw [Frame.withInput_eval_inr,classifiers_eval,tag e b hb]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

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

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)

/-- Injective recoding of an optional bin leaves its bit population unchanged. -/
theorem count_map (bin : N.Edge → Option A) (f : A ↪ C) (a : A) :
    SeedIntervals.count N (fun e => (bin e).map f) (f a) = SeedIntervals.count N bin a := by
  rw [SeedIntervals.count_eq_sum,SeedIntervals.count_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases he : bin e <;> simp [f.injective.eq_iff]

variable [Fintype U] [Fintype σ] [Fintype B] [Fintype I] [DecidableEq I]
    (enum : Fin q ≃ I) (row : U → Frame σ (ProductSlots q l ⊕ B))
    (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- The size bound counts the occupied or reserved rows plus all actual legal geometric bins. -/
theorem namedRows_size :
    let n := Fintype.card U + Fintype.card (I → Deck l)*Fintype.card B
    (namedRows enum row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  have card : Fintype.card (Fin q → Deck l) = Fintype.card (I → Deck l) := by
    simp only [Fintype.card_fun, Fintype.card_congr enum]
  simpa only [namedRows,Frame.select_size,card] using movedRows_size row code active width

variable (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)

/-- Use the one-hot classifier's full output equality at each active old edge.
The result is the literal `count` at the original geometric seed. -/
theorem namedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a → (row (slot e)).eval x =
      Sum.elim (productWires l (a.1 ∘ enum)) (fun b => decide (b = a.2)))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (I → Deck l) × B) :
    value (fun j => (namedRows enum row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  let f := (indexBins (l := l) (B := B) enum).toEmbedding
  let tags (e : N.Edge) := (bin e).map f
  have unmap (e : N.Edge) (b) (h : tags e = some b) : ∃ c, bin e = some c ∧ f c = b := by
    cases hc : bin e <;> simp_all [tags]
  have hcount (c) : SeedIntervals.count N tags (f c) = SeedIntervals.count N bin c := count_map N bin f c
  rw [← hcount]
  simp only [namedRows,Frame.select_eval]
  apply movedRows_count row code active width N tags slot x _ empty _ _ _ _ (f a)
  · intro e
    simpa only [tags,Option.isSome_map] using enabled e
  · intro e b he j
    obtain ⟨c,hc,rfl⟩ := unmap e b he
    rw [classifies e c hc]
    rfl
  · intro e b he c
    obtain ⟨b,hb,rfl⟩ := unmap e b he
    rw [classifies e b hb]
    simp [f,indexBins]
  · intro e b he
    obtain ⟨c,hc,_⟩ := unmap e b he
    exact widthWord e c hc
  · intro b
    obtain ⟨c,rfl⟩ := (indexBins enum).surjective b
    exact (hcount c).trans_lt (fits c)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

/-- For fixed motion costs, number of factors and relative bins, the exact batch cost is
linear in reserved descriptors plus tiles, times a polynomial in the logarithm of the
expanded bound and tile count. The expanded bound covers all rows and their word values. -/
theorem jointCost_polylog (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (q bins C e : ℕ) :
    ∃ A p : ℕ, ∀ (d l w rows S : ℕ), d ≤ l → rows ≤ S → w ≤ Nat.clog 2 (S+1) →
      let V := Fintype.card (I → Deck l)
      let v := rows + V*bins
      let r := Nat.clog 2 bins
      1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w) ≤
        (rows+V+1)*A*(Nat.clog 2 (S+V+2)+1)^p := by
  let r := Nat.clog 2 bins
  let K := Nat.clog 2 (bins+1) + r + 270*q + 4
  let A := 1 + C*3^e + r*(2*bins+1) + 400*(bins+1)*K^3
  refine ⟨A,max 3 e,?_⟩
  intro d l w rows S hd hrows hw V v
  let L := Nat.clog 2 (S+V+2)+1
  let N := rows+V+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have depth := depth_le_clog_tiles I l
  have hvol := Nat.clog_mono_right 2 (show V ≤ S+V+2 by omega)
  have hdep : l+1 ≤ 3*L := by change l ≤ Nat.clog 2 V + 2 at depth; dsimp [L]; omega
  have hword : w ≤ L := by
    exact hw.trans ((Nat.clog_mono_right 2 (by omega : S+1 ≤ S+V+2)).trans (Nat.le_succ _))
  have count : v ≤ (bins+1)*(S+V+2) := by dsimp [v]; nlinarith only [hrows]
  have sort : Nat.clog 2 v ≤ Nat.clog 2 (bins+1) + Nat.clog 2 (S+V+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact count.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have hkey : keyWidth q l ≤ 270*q*L := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = 90*q*(l+1) := by ring
      _ ≤ 90*q*(3*L) := Nat.mul_le_mul_left _ hdep
      _ = _ := by ring
  have words : Nat.clog 2 v+(r+keyWidth q l)+w+1 ≤ K*L := by
    have hs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
    have hr := Nat.le_mul_of_pos_right r hL
    have hx : Nat.clog 2 (S+V+2) ≤ L := Nat.le_succ _
    simp only [K,Nat.add_mul]
    omega
  have hc : laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤ 200*(K*L)^3 :=
    (laneCost_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left words _))
  have hpad : v+1 ≤ N*(bins+1) := by dsimp [N,v]; nlinarith
  have hrow : rows ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := Nat.le_add_left _ _
  have hbase : d+1 ≤ 3*L := (Nat.add_le_add_right hd 1).trans hdep
  have hE : L^e ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_right ..)
  have h3 : L^3 ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_left ..)
  have h1 : 1 ≤ L^(max 3 e) := Nat.one_le_pow _ _ hL
  have hrun : rows*(C*(d+1)^e) ≤ N*(C*3^e)*L^(max 3 e) := by
    calc
      _ ≤ N*(C*(3*L)^e) := Nat.mul_le_mul hrow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = N*(C*3^e)*L^e := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hE
  have htag : rows*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^(max 3 e) := by
    calc
      _ ≤ N*r*(2*bins+1) := by gcongr
      _ = N*(r*(2*bins+1))*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hsort : 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤
      N*(400*(bins+1)*K^3)*L^(max 3 e) := by
    calc
      _ ≤ 2*(N*(bins+1))*(200*(K*L)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpad) hc
      _ = N*(400*(bins+1)*K^3)*L^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hone : 1 ≤ N*L^(max 3 e) := by simpa only [one_mul] using Nat.mul_le_mul hn h1
  change 1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + _) ≤ N*A*L^(max 3 e)
  calc
    _ ≤ N*L^(max 3 e) + N*(C*3^e)*L^(max 3 e) +
        (N*(r*(2*bins+1))*L^(max 3 e) + N*(400*(bins+1)*K^3)*L^(max 3 e)) :=
      Nat.add_le_add (Nat.add_le_add hone hrun) (Nat.add_le_add htag hsort)
    _ = N*A*L^(max 3 e) := by dsimp only [A]; ring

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

variable [Fintype U] [Fintype B] [Fintype σ] (rows : Frame σ (U × (ProductSlots q l ⊕ B)))

/-- The only additional gates encode the finite relative-bin alphabet. -/
theorem addressFrame_size : (addressFrame code rows).size ≤ rows.size + Fintype.card U*r*(2*Fintype.card B+1) := by
  simp only [addressFrame,Frame.select_size,encodeRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add_left (ordinals_size _ _) _

/-- Original input fields retain their wire values. -/
theorem addressFrame_input (x : σ → Bool) (i : σ) : (addressFrame code rows).eval x (.inl i) = x i := by
  simp [addressFrame,encodeRows]

/-- The numerical key emitted at a valid cable's stable name is the canonical
encoding of its geometric bin. Other rows may contain arbitrary metadata. -/
theorem addressFrame_key (x : σ → Bool) (u : U) (a : (I → Deck l) × B)
    (ht : ∀ j, rows.eval x (u,Sum.inl j) = productWires l (a.1 ∘ enum) j)
    (hb : ∀ b, rows.eval x (u,Sum.inr b) = true ↔ b = a.2) :
    value (fun j => (addressFrame code rows).eval x (.inr (u,j))) = (addressCode enum code a).val := by
  let E := (encodeRows code rows).eval x
  have hrel (j : Fin r) : E (.inr (u,j)) = (numberWords r).symm (code a.2) j := by
    dsimp only [E,encodeRows]
    rw [Frame.subst_eval,Frame.withInput_eval_inr]
    apply ordinals_eval
    simpa only [Frame.withInput_eval_inr] using hb
  have htile (j : Fin (keyWidth q l)) : E (.inl (.inr (u,.inl ((keySlots q l).symm j)))) =
      keyWord q l (a.1 ∘ enum) j := by
    simp only [E,encodeRows,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr]
    exact ht _
  change value _ = value (prepend _ _)
  apply congrArg value
  funext j
  simp only [addressFrame,Frame.select_eval,Sum.elim_inr]
  let Mid := (σ ⊕ U × (ProductSlots q l ⊕ B)) ⊕ U × Fin r
  let high : Fin (keyWidth q l) → Mid := fun t => Sum.inl (Sum.inr (u,Sum.inl ((keySlots q l).symm t)))
  let low : Fin r → Mid := fun t => Sum.inr (u,t)
  change E (prepend high low j) = _
  exact (congrFun (prepend_map E high low) j).trans (by
    rw [show E ∘ high = keyWord q l (a.1 ∘ enum) from funext htile,
      show E ∘ low = (numberWords r).symm (code a.2) from funext hrel]
    rfl)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (width : U → Fin w → σ) (x : σ → Bool)

/-- The old interval directory's full representation relation, including
absence of unoccupied rows and true old widths on every charged cable. -/
theorem addressFrame_represents
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a →
      (∀ j, rows.eval x (slot e,Sum.inl j) = productWires l (a.1 ∘ enum) j) ∧
        ∀ b, rows.eval x (slot e,Sum.inr b) = true ↔ b = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e) :
    Represents (addressedPins active width) N bin slot (addressCode enum code) ((addressFrame code rows).eval x) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using enabled
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using empty
  · intro e a he
    exact addressFrame_key enum code rows x (slot e) a (classifies e a he).1 (classifies e a he).2
  · simpa only [addressedPins,Function.comp_def,addressFrame_input] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedChildren
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Such reindexing preserves all actual distances. -/
theorem levelCast_dist {d l : ℕ} (hd : d = l) (x y : SurfaceHost I d) :
    dist (levelCast hd x) (levelCast hd y) = dist x y := by cases hd; rfl

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem translate_comp (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a (translatePoint b x) = translatePoint (a*b) x := by
  ext1 i
  change gammaSL 1 (a i) • (gammaSL 1 (b i) • x i) = gammaSL 1 (a i * b i) • x i
  rw [map_mul,mul_smul]

omit [Fintype I] in
private theorem origin_normalize (x : HyperbolicHost I) : translatePoint (origin x) (normalize x) = x := by
  ext1 i
  change gammaSL 1 ((toTile x i)⁻¹) • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- A fixed low residue determines every integral displacement in any given finite
table, including simultaneous displacement in all product factors. -/
theorem exists_separating_level {T : Type*} [Finite T] (v : T → I → gamma 1) :
    ∃ k, ∀ t u, (∀ i, (v t i : Deck k) = (v u i : Deck k)) → v t = v u := by
  let matrix (z : (T × T) × I) : Mat := split ((v z.1.1 z.2)⁻¹ * v z.1.2 z.2).val.val
  obtain ⟨k,hk⟩ := eventually_identity_on_compact (Set.finite_range matrix).isCompact
  refine ⟨k,fun t u h => funext fun i => ?_⟩
  let w := (v t i)⁻¹ * v u i
  have hw : (w : Deck k) = 1 := by
    change (↑((v t i)⁻¹ * v u i) : Deck k) = 1
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h i,inv_mul_cancel]
  have hmem : w ∈ (gamma k).subgroupOf (gamma 1) := (QuotientGroup.eq_one_iff w).mp hw
  have he := hk k le_rfl ⟨w.val,hmem⟩ (Set.mem_range_self (f := matrix) ((t,u),i))
  exact inv_mul_eq_one.mp (Subtype.ext he : w = 1)

omit [Fintype I] in
private theorem reduced_origin (d : ℕ) (x : HyperbolicHost I) :
    productAddress d (productProjection (d+1) x) = reduceMove d (origin x) := rfl

/-- A real shortest segment has the key read from its endpoints, for every low window. -/
theorem key_of_realizes {k d : ℕ} (hk : k ≤ d+1) {x y : SurfaceHost I (d+1)}
    {s : SegmentType I} (h : Realizes x y s.ends) : key k s = endpointKey hk x y := by
  rcases h with ⟨a,rfl,rfl,_⟩
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  funext i
  change (displacement s i : Deck k) = deckReduction hk (_⁻¹ * _)
  rw [productAddress_translate,productAddress_translate,reduced_origin,reduced_origin]
  simp only [Pi.mul_apply]
  rw [show ((reduceMove d a i * reduceMove d (origin s.ends.1) i)⁻¹ *
    (reduceMove d a i * reduceMove d (origin s.ends.2) i)) =
    (reduceMove d (origin s.ends.1) i)⁻¹ * reduceMove d (origin s.ends.2) i by group]
  change (↑((origin s.ends.1 i)⁻¹ * origin s.ends.2 i) : Deck k) =
    deckReduction hk ((↑(origin s.ends.1 i) : Deck (d+1))⁻¹ * ↑(origin s.ends.2 i))
  rw [map_mul,map_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rfl

/-- Segments with the same full normalized endpoint data differ only by one
integral translation. Their orientation and length agree. -/
private theorem congruent_ends {s t : SegmentType I}
    (hl : normalize s.ends.1 = normalize t.ends.1) (hr : normalize s.ends.2 = normalize t.ends.2)
    (hm : displacement s = displacement t) :
    let b := origin t.ends.1 * (origin s.ends.1)⁻¹
    translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2 := by
  let b := origin t.ends.1 * (origin s.ends.1)⁻¹
  change translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2
  have ends {x y : HyperbolicHost I} (hn : normalize x = normalize y)
      (ha : b * origin x = origin y) : translatePoint b x = y := by
    calc
      _ = translatePoint b (translatePoint (origin x) (normalize x)) := by rw [origin_normalize]
      _ = translatePoint (origin y) (normalize y) := by rw [translate_comp,ha,hn]
      _ = y := origin_normalize y
  refine ⟨ends hl (by simp [b,mul_assoc]),ends hr ?_⟩
  change origin t.ends.1 * (origin s.ends.1)⁻¹ * origin s.ends.2 = origin t.ends.2
  rw [mul_assoc,show (origin s.ends.1)⁻¹ * origin s.ends.2 = displacement t from hm]
  simp [displacement]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

private theorem lookup_correct_of_separates (k : ℕ)
    (hk : ∀ t u : B.types, (∀ i, (displacement t.val i : Deck k) = (displacement u.val i : Deck k)) →
      displacement t.val = displacement u.val) {d : ℕ} (hkd : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) (hne : x ≠ y) (hlen : dist x y ≤ 2*h) :
    ∃ t : B.types, lookup B k (endpointKey hkd x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨v,hv,hr⟩ := B.represents d x y hx hy hne hlen
  let t : B.types := ⟨v,hv⟩
  have kt : key k t.val = endpointKey hkd x y := key_of_realizes hkd hr
  have found : ∃ s : B.types, key k s.val = endpointKey hkd x y := ⟨t,kt⟩
  let s := found.choose
  have eq : key k s.val = key k t.val := found.choose_spec.trans kt.symm
  have hm := hk s t fun i => congrFun (congrArg (fun z => z.2.2) eq) i
  obtain ⟨hl,hd⟩ := congruent_ends (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq) hm
  let b := origin t.val.ends.1 * (origin s.val.ends.1)⁻¹
  obtain ⟨a,ha,he,hlen⟩ := hr
  refine ⟨s,by simp [lookup,found,s],a*b,?_,?_,?_⟩
  · rw [← translate_comp,hl]; exact ha
  · rw [← translate_comp,hd]; exact he
  · exact ((translatePoint_isometry b).dist_eq _ _).symm.trans (by rw [hl,hd]; exact hlen)

/-- The same distinguishing window recognizes coincident endpoints and recovers
joint lifts of all positive-length short cables. Identity is included as an extra
candidate in the finite separation argument, even for an empty segment catalog. -/
theorem exists_total_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1),
      (∀ x : SurfaceHost (Cube D) (d+1), lookup B k (endpointKey hk x x) = none) ∧
      ∀ x y : SurfaceHost (Cube D) (d+1), relative d x ∈ S → relative d y ∈ S →
        x ≠ y → dist x y ≤ 2*h → ∃ t : B.types,
        lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  let move : Option B.types → Cube D → gamma 1 := fun t => t.elim 1 fun u => displacement u.val
  obtain ⟨k,sep⟩ := exists_separating_level move
  refine ⟨k,fun {d} hk => ⟨?_,lookup_correct_of_separates B k (fun t u => sep (some t) (some u)) hk⟩⟩
  intro x
  have empty : ¬ ∃ s : B.types, key k s.val = endpointKey hk x x := by
    rintro ⟨s,he⟩
    have hn : normalize s.val.ends.1 = normalize s.val.ends.2 :=
      (congrArg Prod.fst he).trans (congrArg (fun z => z.2.1) he).symm
    have hd : displacement s.val = 1 := sep (some s) none fun i => by
      simpa [move,key,endpointKey] using congrFun (congrArg (fun z => z.2.2) he) i
    have hi : origin s.val.ends.1 = origin s.val.ends.2 := inv_mul_eq_one.mp hd
    have hab : s.val.ends.1 = s.val.ends.2 := by
      calc
        _ = translatePoint (origin s.val.ends.1) (normalize s.val.ends.1) := (origin_normalize _).symm
        _ = translatePoint (origin s.val.ends.2) (normalize s.val.ends.2) := by rw [hi,hn]
        _ = _ := origin_normalize _
    have hz := s.val.dist_ends
    rw [hab,dist_self] at hz
    linarith [s.val.positive]
  simp [lookup,empty]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog AddressCircuit StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- A depth-polynomial row circuit reads an arbitrary fixed finite table on
the ordered site tags and their relative low deck displacement. -/
theorem pairLookup_frames {Site I Out : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype I] [Fintype Out] (k : ℕ) :
    ∃ C e, ∀ l (hk : k ≤ l) (read : Site → Site → (I → Deck k) → Out → Bool),
      ∃ f : Frame (Bool × FieldBit Site I l) Out, f.size ≤ C*(l+1)^e ∧ ∀ a b x y,
        f.eval (pairInput l a b x y) = read a b fun i => deckReduction hk ((x i)⁻¹ * y i) := by
  let q := Fintype.card (Bool × I)
  let enum : Fin q ≃ Bool × I := (Fintype.equivFin _).symm
  obtain ⟨P,e,hP⟩ := productMetadataFrames (T := Site × Site) (I := Out) q k
  refine ⟨3*Fintype.card (Site × Site)+P,e,?_⟩
  intro l hk read
  let table (v : Site × Site) (s : Fin q → Deck k) :=
    read v.1 v.2 fun i => (s (enum.symm (true,i)))⁻¹ * s (enum.symm (false,i))
  obtain ⟨get,hsize,heval⟩ := hP l hk table
  let tag : Frame (Bool × FieldBit Site I l) (Site × Site) :=
    (Frame.initial id).step (jointTag l)
  let addr : Frame (Bool × FieldBit Site I l) (Fin q × Slots (width l)) :=
    Frame.initial fun i => ((enum i.1).1,.inr ((enum i.1).2,i.2))
  let joint := Crossing.parallelFrame tag addr
  refine ⟨get.subst joint,?_,?_⟩
  · have ht := Frame.step_size_le (Frame.initial id) (jointTag (I := I) (Site := Site) l) 3 fun _ => le_rfl
    have hs : joint.size ≤ 3*Fintype.card (Site × Site) := by
      simpa [joint,tag,addr,mul_comm] using ht
    rw [Frame.subst_size]
    have one : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_le_add hs hsize).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (3*Fintype.card (Site × Site)) one) _)
  · intro a b x y
    let s (i : Fin q) := if (enum i).1 then x (enum i).2 else y (enum i).2
    have hj : joint.eval (pairInput l a b x y) = metadataInput l (a,b) s := by
      funext z
      cases z with
      | inl u =>
        simp [joint,tag,Frame.step_eval,jointTag,Expr.eval,pairInput,metadataInput,Prod.ext_iff]
      | inr u =>
        rw [show joint = Crossing.parallelFrame tag addr from rfl,Crossing.parallelFrame_eval_inr]
        change addr.eval (pairInput l a b x y) u = deckWires l (s u.1) u.2
        cases hc : (enum u.1).1 <;> simp [addr,pairInput,s,hc]
    funext j
    rw [Frame.subst_eval,hj,heval]
    simp [table,s]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- A shared depth-polynomial circuit reads both endpoint records, including
zero-length cables that must contribute zero to the population. -/
theorem totalTypeRow_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f, f.size ≤ C*(d+2)^e ∧ TypeRow B d f := by
  obtain ⟨k,valid⟩ := exists_total_lookup_level B
  obtain ⟨C,e,frames⟩ := pairLookup_frames (Site := ↥S) (I := Cube D) (Out := ↥B.types) k
  refine ⟨k,C,e,?_⟩
  intro d hk
  let read (a b : ↥S) (disp : Cube D → Deck k) (t : B.types) := decide (lookup B k (a.val,b.val,disp) = some t)
  obtain ⟨f,hs,hf⟩ := frames (d+1) hk read
  refine ⟨f,hs,?_,?_⟩
  · intro x hx
    rw [endpointBits,hf]
    funext u
    change decide (lookup B k (endpointKey hk x x) = some u) = false
    simp [(valid hk).1 x]
  intro x y hx hy hn hxy
  obtain ⟨t,ht,hr⟩ := (valid hk).2 x y hx hy hn hxy
  refine ⟨t,hr,?_⟩
  rw [endpointBits,hf]
  funext u
  change decide (lookup B k (endpointKey hk x y) = some u) = decide (u=t)
  simp [ht,eq_comm]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog Crossing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
variable (catalogued : ∀ i v, relative d (sites i v) ∈ S)

/-- Fitted placement may use the exact type chosen by the circuit on every cable
of every pack. The two endpoints have a common integral lift with unchanged length. -/
theorem labels_of_typeRow {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types}
    (row : TypeRow B d f)
    (positive : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (short : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) :
    ∃ L : Labels B input active sites, ∀ w : Active input active,
      f.eval (cableBits input sites catalogued w.1 w.2.val) = fun u => decide (u=L.kind w) := by
  have edge (w : Active input active) := row.2 _ _ (catalogued w.1 _) (catalogued w.1 _) (positive w) (short w)
  choose kind represented read using edge
  choose lift src dst len using represented
  exact ⟨⟨kind,lift,src,dst,fun w => (len w).symm.trans (kind w).val.dist_ends⟩,read⟩

private theorem enabledExpr_size {T X : Type*} [Fintype T] :
    (enabledExpr (T := T) (X := X)).size ≤ 2*Fintype.card T+3 := by
  let xs := Finset.univ.toList.map fun t : T => (Expr.input (.inr t) : Expr ((Unit ⊕ X) ⊕ T))
  have h := Expr.size_disjoin_le xs 1 fun z hz => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    rfl
  change 1+(Expr.disjoin xs).size+1 ≤ _
  dsimp [xs]
  simp [xs] at h
  omega

/-- Gate cost of the charge-and-presence computation. -/
theorem markRow_size {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    (markRow f).size ≤ f.size + 2*Fintype.card T+3 := by
  have h := Frame.step_size_le (Frame.initial id) (fun _ : Unit => enabledExpr (T := T) (X := X))
    _ (fun _ => enabledExpr_size)
  simpa [markRow, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- The forwarded type bits are exactly the outputs of the geometric reader. -/
theorem markRow_tag {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) (t : T) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inr t) = f.eval x t := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.withInput_eval_inr]

/-- The presence bit ignores zero-length or uncharged wires and accepts every
charged wire carrying a catalog tag. -/
theorem markRow_enabled {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inl ()) = true ↔ b = true ∧ ∃ t, f.eval x t = true := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.step_eval,enabledExpr,Expr.eval,
    Expr.eval_disjoin_true,Frame.withInput_eval_inl,Frame.withInput_eval_inr]

end Shortening.PublicSegments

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

/-- At a physical old cable row, the source address comes directly from
the placed source site. The resulting output bits encode precisely the
actual sampled tag for that edge. -/
theorem activeMovedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (shift : Cube D → Deck (d+2*n)),
          ∃ a : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (p,word,shift) w.2.val = some a ∧
            f.eval (rowInput (L.kind w) (shift ∘ enum) (fun j => addressAt _ (by omega)
              ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j)))) = binWires B enum a := by
  obtain ⟨C,k,H⟩ := movedBin_frames B enum p word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w shift => ?_⟩
  refine ⟨sampleBin B (L.kind w) (L.lift w) p word shift,
    sampleBin_eq_tag B input active L.kind L.lift w (p,word,shift), ?_⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _

end Shortening.PublicMovedBin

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

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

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

private theorem quotientRow_projection (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : HyperbolicHost I) :
    quotientRow enum S lev hl (productProjection (lev+1) x) =
      Sum.elim (tileWord enum l x) (fun t => decide (t.val=normalize x)) := by
  subst l
  rfl

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows_of_reads (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum p S home g a old seed z)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval z
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  rcases v with v | ⟨s,v⟩
  · change N.layout.Site at v
    change f.eval z (siteOrdinal e sites seeds (.inl (old v)),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.old v) j
    rw [batch.old z _ _ _ _ _ (reads.old v) j,a.moved v,quotientRow_projection]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,movedIndex,moved]
  · change BankSite e at v
    change f.eval z (siteOrdinal e sites seeds (.inr (seed s,(v : BankSite e))),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.project s ((g.chart s).atSite
        ((e.profile (SeedIntervals.blocks N.layout bin perm m s) (counts s).val).position v))) j
    rw [batch.bank z (seed s) v (a.code s) (a.deck s) (reads.bank s) j,a.projects,quotientRow_projection,a.chartEq,
      profile_position e _ _ v]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,bankIndex,bankPoint,normalize_translate]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

omit [Field K] in
/-- Count words do not change under the stable reordering of the input cables. -/
theorem matched_eq (a : (I → Deck (d'+1)) × B) :
    s.matched a = SeedIntervals.blocks (raw child).layout s.bin s.perm m a := by
  unfold matched SeedIntervals.blocks
  simp only [input,label,DirectoryCircuit.densePack,CutCircuit.dense_count]

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Epoch

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost I)} {h : ℝ} {p : PlacedPack D P bits K I d}

/-- Saving the live cable rows preserves catalog membership, the short
segment bound, and the chosen midpoint inequality at every active cable. -/
theorem PlacedAt.dense (hs : PlacedAt S h p) (number : p.pack.layout.Edge ↪ Fin r) :
    PlacedAt S h (p.dense number) where
  sites := hs.sites
  short c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    rw [(p.dense_marks number a).1] at hc
    rw [(p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.short a hc
  midpoint c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    have ha := ((p.dense number).active_iff _).mp hc
    rw [(p.dense_marks number a).1, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2] at ha
    rw [(p.dense_marks number a).2, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.midpoint a ((p.active_iff a).mpr ha)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentJoin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Crossing Cover Epoch Catalog PackMotions PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BigOperators

variable {Data X T : Type*} [Fintype Data] [Fintype X] [Fintype T] {V E k w : ℕ}

/-- An endpoint-derived type and activity bit at every padded cable row. -/
theorem batch_frames (field : X → Data) (f : Frame (Bool × X) T) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data T V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card T+3)) ∧
      ∀ x, let y := (expand Data w fit).eval x
        (∀ j, g.eval x (.inl j) = y j) ∧ ∀ i j, g.eval x (.inr (i,j)) =
          (markRow f).eval (Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i)) j := by
  let grab (i : Fin E) : Unit ⊕ Bool × X → Expanded Data V E k w :=
    Sum.elim (fun _ => .inl i) (pairAt field i)
  let row (i : Fin E) := (markRow f).subst (Frame.initial (grab i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames row
  let all := (bank.select fun ij : Fin E × (Unit ⊕ T) => ⟨ij.1,ij.2⟩).withInput
  refine ⟨all.subst (expand Data w fit),?_,?_⟩
  · have hbank : bank.size ≤ 1 + E*(markRow f).size := by simpa [row] using hb
    have hjoin := PublicEndpoints.join_size (cables := E) Data w fit
    simp only [all, Frame.subst_size,Frame.withInput_size,Frame.select_size,expand,parallelFrame_size,
      Frame.initial_size,zero_add]
    exact Nat.add_le_add hjoin (hbank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (markRow_size f)) 1))
  · intro x y
    refine ⟨fun j => ?_,fun i j => ?_⟩
    · simp [all,y,Frame.subst_eval,Frame.withInput_eval_inl]
    · have hr : (Frame.initial (grab i)).eval y = Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i) := by
        funext z
        cases z <;> simp [grab,y,expand]
      simp only [Frame.subst_eval,all,Frame.withInput_eval_inr,Frame.select_eval,he,row,hr,y]

/-- Site-field and width values of the shared expansion. -/
theorem expand_join (fit : V ≤ 2^k) (x : Raw Data V E k w → Bool)
    (j : PublicEndpoints.Outputs Data V E k w) :
    (expand Data w fit).eval x (.inr j) = (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) j := by
  have hx : (Frame.initial (Sum.inr : PublicEndpoints.Inputs Data V E k w → Raw Data V E k w)).eval x =
      x ∘ Sum.inr := funext fun _ => by simp
  simp [expand,Frame.subst_eval,hx]

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable (pos : N.Site → SurfaceHost (Cube D) (d+1)) (valid : ∀ v, relative d (pos v) ∈ S)
variable (field : FieldBit (↥S) (Cube D) (d+1) → Data)
variable (x : Raw Data V E k w → Bool) (fit : V ≤ 2^k)
variable (names : PublicEndpoints.Represents N site rows dummy (x ∘ Sum.inr))
variable (payload : ∀ v j, x (.inr (.inl (site v,field j))) = siteBits (pos v) (valid v) j)

set_option maxHeartbeats 1000000

include names payload

/-- For a live cable, both looked-up endpoint records are exactly the canonical
geometry of its ordered ends, including their tie-resolved tile addresses. -/
theorem expanded_occupied (e : N.Edge) : (expand Data w fit).eval x ∘ pairAt field (rows e) =
    endpointBits (pos (N.src e)) (pos (N.dst e)) (valid _) (valid _) := by
  have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

/-- An unused cable has two reads of the same reserved site, independently
of the stored charge bit. The type reader therefore emits no segment there. -/
theorem expanded_unused (i : Fin E) (hi : i ∉ Set.range rows) :
    let v := dummy (Packing.Names.rowSlot i)
    (expand Data w fit).eval x ∘ pairAt field i = endpointBits (pos v) (pos v) (valid v) (valid v) := by
  have hj := PublicEndpoints.join_unused N site rows dummy fit names i hi
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

end Shortening.PublicSegments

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

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

/-- The source preparation costs exactly the number of gates in the site batch. -/
theorem preparedSource_size (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    (preparedSource (A := A) (edges := edges) (w := w) e sf).size = sf.size := by simp [preparedSource]

/-- Directory and histogram words keep their exact values; the site field
bank contains the outputs of the single geometry circuit. -/
theorem preparedSource_eval (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B))
    (geo : X → Bool) (c : CableFields e A edges w → Bool) :
    (preparedSource e sf).eval (Sum.elim geo c) = Sum.elim (sf.eval geo) c := by
  have h : (Frame.initial (Sum.inl : X → X ⊕ CableFields e A edges w)).eval (Sum.elim geo c) = geo :=
    funext fun _ => by simp
  funext j
  cases j <;> simp [preparedSource,Frame.subst_eval,h]

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

omit [NeZero D] in
/-- The actual quotient encoding from the site serializer agrees bit by bit
with the canonical payload expected by the sparse endpoint type join. -/
theorem quotientRow_siteBits (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
    {l lev : ℕ} (hl : lev+1=l) (x : SurfaceHost (Cube D) (lev+1)) (hx : relative lev x ∈ S) :
    quotientRow enum S lev hl x ∘ segmentField enum S hl = siteBits x hx := by
  subst l
  funext j
  rcases j with t | ⟨i,j⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,segmentField,Sum.elim_inl,quotientRow,siteBits,
      Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff]
  · simp only [Function.comp_apply,segmentField,Sum.elim_inr,quotientRow,Sum.elim_inl,
      productWires,Equiv.apply_symm_apply,siteBits]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeJoined
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

variable {q m : ℕ} [NeZero D] {K : Type*} [Field K] {A : Type} [Fintype A]
variable (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (geo : BatchPorts q pat S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval geo) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  have valid := actual_sites e N bin perm positive lev pat S g counts a.copyMotion a.oldLift a.oldDeck
    a.oldType a.moved a.code a.chartEq a.deck a.projects
  refine ⟨valid,result.rows,result.occupied,?_⟩
  intro v j
  let field := segmentField enum (pat.nextSites e S) hl
  have h := batch.placement_rows_of_reads N bin perm enum pat e S home lev hl g a old seed.toEmbedding geo reads
    positive counts v (field j)
  exact (result.sites (_,field j)).trans (h.trans (congrFun
    (quotientRow_siteBits enum (pat.nextSites e S) hl _ (valid v)) j))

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

/-- The reader costs at most three additional gates per public cable candidate. -/
theorem segmentInput_size : (segmentInput e B nSites nEdges w seed f).size ≤ f.size + 3*edgeCapacity e nEdges nSeeds := by
  rw [segmentInput,Frame.select_size]
  exact withCharges_size e B nSites nEdges w seed f

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Both the full site payload and the sparse cable fields pass through the selection. -/
theorem segmentInput_table (i : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr i) = f.eval x (.inl i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inl i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include out in
/-- The actual successor pointers and widths satisfy the next endpoint join's representation predicate. -/
theorem segmentInput_rows :
    PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
      (outputRows e p bin perm positive first q old seed.toEmbedding) dummy
      ((segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr) := by
  have fields : (segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr = f.eval x ∘ Sum.inl :=
    funext (segmentInput_table e B nSites nEdges w seed f x)
  rw [fields]
  exact out.rows

include src out in
/-- The geometric classifier receives the actual post-mask at every occupied cable name. -/
theorem segmentInput_charge (z : EdgeShape e p bin perm) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z :=
  (Frame.select_eval ..).trans (withCharges_edge e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q src out z)

include out in
/-- Unused physical row numbers arrive at the geometric classifier with a false charge. -/
theorem segmentInput_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl i) = false :=
  (Frame.select_eval ..).trans (withCharges_hole e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q out i hi)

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

/-- Keeping the occupancy wires uses the same gates as producing the segment table alone. -/
theorem occupiedSegmentInput_size :
    (occupiedSegmentInput e B nSites nEdges w seed f).size =
      (segmentInput e B nSites nEdges w seed f).size := by
  simp only [occupiedSegmentInput,segmentInput,Frame.select_size]

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Dropping the presence wires recovers the existing next-epoch reader on every input. -/
theorem occupiedSegmentInput_raw :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr =
      (segmentInput e B nSites nEdges w seed f).eval x := by
  funext j
  simp only [Function.comp_apply,occupiedSegmentInput,segmentInput,Frame.select_eval,Sum.elim_inr]

/-- The presence wire is the exact output of the successor serializer. -/
theorem occupiedSegmentInput_flag (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = f.eval x (.inr i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inr i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Presence is equivalent to having a cable in the actual sewn layout, for all widths. -/
theorem occupiedSegmentInput_occupied
    (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))
    (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = true ↔
      i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding) := by
  rw [occupiedSegmentInput_flag]
  exact out.occupied i

end Shortening.PublicEndpoints.Successor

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

variable {T M U σ : Type*} {q l deep w copies : ℕ}

variable {D n d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)
    {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
    [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))
    (x : σ → Bool)

/-- The complete operand word at an active row is the physical row input
of the finite-motion classifier at exactly the motion selected by its owner. -/
theorem JointReads.dispatch_value {hd : 1 ≤ d}
    (reads : JointReads B enum a input active sites L slot pick shift x hd) (z : Active input active) :
    x ∘ a.dispatch (slot ⟨z.1,z.2.val⟩) =
      Sum.elim (fun j => decide (j = pick z.1)) (rowInput (L.kind z) (shift z.1 ∘ enum)
        (fun j => addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))) := by
  have ho := reads.owner ⟨z.1,z.2.val⟩
  funext j
  rcases j with j | (j | (j | j))
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inl, ho] using congrFun (reads.choices z.1) j
  · exact congrFun (reads.kinds z) j
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inr, Sum.elim_inl, ho, rowInput] using
      congrFun (reads.shifts z.1) j
  · exact congrFun (reads.sources z) j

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

set_option maxHeartbeats 1200000 in
/-- The circuit precedes the choice of physical inputs, layout, field coefficients,
charged subset, placement, and cable widths. The linear number of padded rows is
multiplied only by the per-row table cost and the shared join's polylog overhead. -/
theorem physical_batch (field : FieldBit (↥S) (Cube D) (d+1) → Data)
    {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types} (row : TypeRow B d f) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card B.types+3)) ∧
      ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
        (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
        (valid : ∀ i v, relative d (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
        (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
        (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
        PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
        (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
          siteBits (sites v.1 v.2) (valid _ _) j) →
        (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
        (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
          (sites i ((input i).layout.dst e)) ≤ 2*h) →
        let active := positiveMask input sites charged
        ∃ L : Labels B input active sites, PhysicalReads B enum (Nat.zero_lt_succ d) field input active sites L rows
          (g.eval x) := by
  obtain ⟨g,gs,read⟩ := batch_frames (w := w) (E := E) field f fit
  refine ⟨g,gs,?_⟩
  intro copies P bits K input sites valid charged site rows dummy x names payload mask short active
  let N := (parallelPacks input).layout
  let pos (v : N.Site) := sites v.1 v.2
  let hc (v : N.Site) := valid v.1 v.2
  let y := (expand Data w fit).eval x
  have hh := read x
  have occupied (e : N.Edge) : y ∘ pairAt field (rows e) = cableBits input sites valid e.1 e.2 :=
    expanded_occupied N site rows dummy pos hc field x fit names payload e
  have empty (i : Fin E) (hi : i ∉ Set.range rows) :
      y ∘ pairAt field i = endpointBits (pos (dummy (Names.rowSlot i))) (pos (dummy (Names.rowSlot i))) (hc _) (hc _) :=
    expanded_unused N site rows dummy pos hc field x fit names payload i hi
  have test (z : Active input active) := z.2.property
  simp only [active,positiveMask,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨L,tags⟩ := labels_of_typeRow B input active sites valid row (fun z => (test z).2)
    (fun z => short _ _ (test z).1)
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · intro e
    rw [hh.2,occupied e,mask e]
    apply Bool.eq_iff_iff.mpr
    rw [markRow_enabled]
    constructor
    · rintro ⟨ch,t,ht⟩
      have hn : sites e.1 ((input e.1).layout.src e.2) ≠ sites e.1 ((input e.1).layout.dst e.2) := by
        intro he
        have hz : f.eval (cableBits input sites valid e.1 e.2) = fun _ => false := by
          have zero (a b : SurfaceHost (Cube D) (d+1)) (ha : relative d a ∈ S) (hb : relative d b ∈ S)
              (eq : a=b) : f.eval (endpointBits a b ha hb) = fun _ => false := by
            subst b
            exact row.1 _ _
          exact zero _ _ _ _ he
        simp [hz] at ht
      simp [active,positiveMask,ch,hn]
    · intro ha
      let z : Active input active := ⟨e.1,e.2,ha⟩
      refine ⟨(test z).1,L.kind z,?_⟩
      exact (congrFun (tags z) (L.kind z)).trans (by simp)
  · intro u hu
    rw [hh.2,empty u hu]
    apply Bool.eq_false_iff.mpr
    intro hLive
    obtain ⟨_,t,ht⟩ := (markRow_enabled _ _ _).mp hLive
    simp [row.1] at ht
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
    have hw (j : Fin w) : g.eval x (widthPin (rows e) j) =
        (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) (.inl (.inr (rows e,.inl j))) :=
      (hh.1 _).trans (expand_join fit x _)
    exact (congrArg ParseBatchSort.value (funext hw)).trans hj.2.2
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext t
    exact ((hh.2 (rows e) (.inr t)).trans (markRow_tag f _ _ t)).trans
      ((congrFun (congrArg f.eval (occupied e)) t).trans (congrFun (tags z) t))
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext j
    exact (hh.1 _).trans (congrFun (occupied e) (true,.inr (enum j.1,j.2)))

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

omit [Fintype M] [DecidableEq M] in
/-- The true joint tag is present precisely on a positive charged input cable. -/
theorem jointTags_mask (e : (parallelPacks input).layout.Edge) :
    (jointTags B perm word input active sites L pick shift e).isSome = active e.1 e.2 :=
  sampledBin_mask _ _ _ _ _ _ _ _ _

variable (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

/-- A batch of chosen-motion addresses, prior to sorting or interval matching.
The address returned on each active edge is its actual sampled bin. -/
theorem jointRows_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      ∃ f : Frame σ (U × (ProductSlots q (d+2*n) ⊕ B.Bin)),
        f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd → ∀ z : Active input active,
            ∃ b, B.tag input active L.kind L.lift z.1 (perm (pick z.1),word (pick z.1),shift z.1) z.2.val = some b ∧
            ∀ j, f.eval x (slot ⟨z.1,z.2.val⟩,j) = PublicMovedBin.binWires B enum b j := by
  obtain ⟨C,p,rows⟩ := PublicMovedBin.activeMotionBin_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) : Frame σ (ProductSlots q (d+2*n) ⊕ B.Bin) := g.subst (Frame.initial (a.dispatch u))
  obtain ⟨all,hall,he⟩ := exists_parallelFrames row
  refine ⟨all.select (fun uj => ⟨uj.1,uj.2⟩),?_,?_⟩
  · have h (u : U) : (row u).size ≤ C*(d+1)^p := by simpa [row] using hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    simpa only [Frame.select_size] using hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot pick shift x reads z
    obtain ⟨b,hb,bit⟩ := sem input active sites L z (pick z.1) (shift z.1)
    refine ⟨b,hb,fun j => ?_⟩
    let u := slot ⟨z.1,z.2.val⟩
    have source : (Frame.initial (a.dispatch u)).eval x = x ∘ a.dispatch u := funext (Frame.initial_eval _ _)
    simp only [Frame.select_eval,he,row,Frame.subst_eval]
    rw [source,reads.dispatch_value B enum a input active sites L slot pick shift x z]
    exact congrFun bit j

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative
open VPVNP.VerifierNetwork ParseBatchSort ParseBatchVerifier BankCircuit
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {σ : Type*} [Fintype σ]
variable {M nSites nSeeds k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
variable (col : Columns σ M D w) (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds)
variable {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K)
variable (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
variable (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M)
variable (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A)

private theorem allChecks_eval (x : A → Bool) : (allChecks A).eval x () = true ↔ ∀ a, x a = true := by
  have h : (Frame.initial (id : A → A)).eval x = x := funext (Frame.initial_eval id x)
  rw [allChecks,Frame.step_eval,h,every_eval]
  constructor
  · intro hx a
    exact ((Fintype.equivFin A).symm_apply_apply a) ▸ hx ((Fintype.equivFin A) a)
  · intro hx i
    exact hx _

private theorem allChecks_size (A : Type*) [Fintype A] : (allChecks A).size ≤ 2*Fintype.card A+1 := by
  have h := every_size (fun i => (StatementCircuit.Expr.input ((Fintype.equivFin A).symm i) : Expr A)) 1 (fun _ => le_rfl)
  simpa [allChecks] using Frame.step_size_le (Frame.initial (id : A → A))
    (fun _ : Unit => every (fun i => .input ((Fintype.equivFin A).symm i))) _ (fun _ => h)

/-- The complete cable-field source required by the geometric successor, with one validity
bit. All profiles are guessed as ordinary fixed-width words; every valid geometric summand
has exactly one such bit tuple by `BankCircuit.branches`. -/
theorem checked_fields (hm : 0 < m) :
    ∃ C E C' E' : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A) (guess : A → Fin e.count → Fin w → σ),
      nSeeds ≤ 2^w → ∃ f : Frame σ (CableFields e A M w ⊕ Unit),
        f.size ≤ roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let L := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let j := blocks L.layout label perm m
          let words := fun a t i => x (guess a t i)
          let orient := positive ∘ (Names.denseSlot pack.layout slot).symm
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (first : Fin D × Bool) (q : Counts e L label perm),
            (∀ a t, (q a).val t = value (words a t)) → ∀ {B : Type*}
              (sites : Fin (siteCapacity e nSites nSeeds) × B → Bool),
            SourceData e L label perm orient oldSite (CutCircuit.denseRows pack.layout slot)
              seed dummy first q (Sum.elim sites (f.eval x ∘ Sum.inl)) := by
  obtain ⟨C,E,old⟩ := old_directory_frames e hm
  obtain ⟨C',E',hist⟩ := histogram_frames e hm
  refine ⟨C,E,C',E',fun nSites M nSeeds k w A σ _ _ p col code seed perm guess hn => ?_⟩
  obtain ⟨d,hd,ed⟩ := old nSites M nSeeds k w p col code seed perm hn
  obtain ⟨h,hh,eh⟩ := hist M k w p code perm guess
  let rows := parallelFrame d h
  let fields : Frame (CableFields e A M w) (A × Option (Fin e.count) × Fin w) := Frame.initial Sum.inr
  obtain ⟨test,ht,et⟩ := exists_checks e w fields
  let flag := (allChecks A).subst test
  let result := flag.withInput.subst rows
  refine ⟨result,?_,?_⟩
  · simp only [result,Frame.subst_size,Frame.withInput_size,rows,parallelFrame_size,flag]
    have hflag := allChecks_size A
    simp only [fields,Frame.initial_size,zero_add] at ht
    dsimp only [roundSourceCost]
    omega
  · intro P bits pack bin positive oldSite slot x dummy hx L label j words orient
    have hpos : 1 ≤ widthMultiplier e := Nat.le_add_right _ _
    have fit (a : A) : count pack.layout bin a < 2^w :=
      (Nat.le_mul_of_pos_left _ hpos).trans_lt (hx.room a)
    have hdir := ed pack bin positive oldSite slot x dummy hx.population fit hx.widths
      hx.occupied hx.orientation hx.endpoints hx.padding
    obtain ⟨hj,hg⟩ := eh pack.layout bin slot x hx.population fit
    have hsource (i : CableFields e A M w) : result.eval x (.inl i) = rows.eval x i := by
      simp only [result,Frame.subst_eval,Frame.withInput_eval_inl]
    have hcheck : result.eval x (.inr ()) = true ↔ ∀ a, test.eval (rows.eval x) a = true := by
      rw [show result.eval x (.inr ()) = (allChecks A).eval (test.eval (rows.eval x)) () by
        simp [result,flag,Frame.subst_eval],allChecks_eval]
    have hraw : fields.eval (rows.eval x) = h.eval x := by
      funext i
      simp [fields,rows]
    constructor
    · rw [hcheck,et,hraw]
      simp only [hj,hg,j,L,label,words,densePack]
    · intro first q hq B sites
      constructor
      · intro r
        have hleft : (fun t => Sum.elim sites (result.eval x ∘ Sum.inl) (.inr (.inl (r,.inl t)))) =
            fun t => d.eval x (r,.inl t) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        have hright : (fun t => value (fun z => Sum.elim sites (result.eval x ∘ Sum.inl)
            (.inr (.inl (r,.inr (t,z)))))) = fun t => value (fun z => d.eval x (r,.inr (t,z))) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        rw [hleft,hright]
        exact hdir r
      · intro a t
        simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inr]
        cases t with
        | none => exact hj a
        | some t => simpa only [hg,words,Option.elim_some] using (hq a t).symm
      · apply physical_width_fits e L label perm orient first q oldSite _ seed.toEmbedding
        intro a
        exact (Nat.mul_le_mul_left _ (CutCircuit.dense_count pack.layout slot bin a).le).trans_lt (hx.room a)

end Packing.DirectoryCircuit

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

variable {D q d n w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {U σ : Type*} (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w)
    {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (i : Fin copies)
    (slot : (input i).layout.Edge ↪ U) (x : σ → Bool)

private theorem rowOperands_size [Fintype σ] (u : U) : (rowOperands B a u).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa [rowOperands] using h

private theorem rowOperands_eval [Fintype σ] {hd : 1 ≤ d}
    (reads : CandidateReads B enum a input active sites L i slot x hd) (e) (he : active i e) :
    (rowOperands B a (slot e)).eval x = rowInput (L.kind ⟨i,e,he⟩) ((1 : Cube D → Deck (d+2*n)) ∘ enum)
      (fun j => addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j))) := by
  funext v
  rcases v with v | (v | v)
  · simpa [rowOperands,rowInput] using congrFun (reads.kinds e he) v
  · simp only [rowOperands,Frame.select_eval,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
      Frame.withInput_eval_inr,Frame.step_eval,rowInput]
    rfl
  · simpa [rowOperands,rowInput] using congrFun (reads.sources e he) v

set_option maxHeartbeats 1500000 in
/-- One candidate histogram with its literal integral widths. The emitted circuit depends
only on the stable physical table dimensions and pin names. -/
theorem candidateRow_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^k) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := candidateTag B input active sites L i p word
          (∀ b, SeedIntervals.count (input i).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (input i).layout bin b := by
  obtain ⟨C,k,rows⟩ := PublicMovedBin.activeMovedBin_frames B enum p word
  refine ⟨2+C,k,?_⟩
  intro d hd w U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) := g.subst (rowOperands B a u)
  refine ⟨namedRows enum row (binCode B.Bin) a.live a.width, ?_, ?_⟩
  · have hsize := namedRows_size enum row (binCode B.Bin) a.live a.width
    have hrow (u : U) : (row u).size ≤ (2+C)*(d+1)^k := by
      have h1 : 1 ≤ (d+1)^k := Nat.one_le_pow _ _ (by omega)
      simp only [row, Frame.subst_size,Nat.add_mul]
      exact Nat.add_le_add ((rowOperands_size B a u).trans (Nat.le_mul_of_pos_right _ h1)) hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact hsize.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro copies P bits K input active sites L i slot x reads bin fits b
    have mask (e) : (bin e).isSome = active i e := sampledBin_mask _ _ _ _ _ _ _ _ _
    apply namedRows_count (input i).layout enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty _ _ fits b
    · intro e b hb
      have he : active i e := by rw [←mask e,hb]; rfl
      obtain ⟨z,hz,hval⟩ := sem input active sites L ⟨i,e,he⟩ 1
      have ez : z = b := Option.some.inj (hz.symm.trans hb)
      subst b
      funext j
      rw [show row (slot e) = g.subst (rowOperands B a (slot e)) from rfl,
        Frame.subst_eval,rowOperands_eval B enum a input active sites L i slot x reads e he,hval]
      cases j with
      | inl j => rfl
      | inr b =>
        by_cases h : b = z.2 <;> simp [PublicMovedBin.binWires,h]
    · intro e b hb
      apply reads.widths
      rw [←mask e,hb]
      rfl

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1500000 in
/-- All finite candidate arrays for one pack before posttranslation. The histogram at the
deck selector's product address is the actual count at the corresponding geometric seed. -/
theorem candidate_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w),
        (∀ T : ℕ, Fintype.card U ≤ T → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ (Fintype.card U+V+1)*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := fun j => candidateTag B input active sites L i (perm j) (word j)
          (∀ j b, SeedIntervals.count (input i).layout (bin j) b < 2^w) →
          ∀ j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin j) (g ∘ enum.symm,b) := by
  choose C e all using fun j => candidateRow_frames B enum (perm j) (word j)
  let c := Finset.univ.sup C
  let k := Finset.univ.sup e
  obtain ⟨A,p,hpoly⟩ := jointCost_polylog (Cube D) q (Fintype.card B.Bin) c k
  refine ⟨m*A+1,p,?_⟩
  intro d hd w U σ instU instσ a
  choose f size he using fun j => all j d hd w a
  obtain ⟨batch,hbatch,eval⟩ := exists_parallelFrames f
  let output (j : Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w) :
      Σ _ : Fin m, ((Cube D → Deck (d+2*n)) × B.Bin) × Fin w :=
    Sigma.mk j.1 ((j.2.2.1 ∘ enum.symm,j.2.1),j.2.2.2)
  refine ⟨batch.select output, ?_, ?_⟩
  · intro T hT hw V
    let R := Fintype.card U+V+1
    let W := (Nat.clog 2 (T+V+2)+1)^p
    have each (j : Fin m) : (f j).size ≤ R*A*W := by
      have row := size j
      have factor : C j*(d+1)^(e j) ≤ c*(d+1)^k :=
        Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
          (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j)))
      apply row.trans
      apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ factor) 1) _)
      exact hpoly d (d+2*n) w (Fintype.card U) T (by omega) hT hw
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    have hR : 1 ≤ R := Nat.le_add_left _ _
    have hW : 1 ≤ W := Nat.one_le_pow _ _ (Nat.le_add_left _ _)
    change batch.size ≤ R*(m*A+1)*W
    calc
      _ ≤ 1 + m*(R*A*W) := hbatch.trans (Nat.add_le_add_left sum 1)
      _ ≤ R*W + m*(R*A*W) := Nat.add_le_add_right (by simpa only [one_mul] using Nat.mul_le_mul hR hW) _
      _ = _ := by ring
  · intro copies P bits K input active sites L i slot x reads bin fits j b g
    simp only [Frame.select_eval,output,eval]
    exact he j input active sites L i slot x reads (fits j) (g ∘ enum.symm,b)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledCandidateTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

private theorem sum_batch_budget {K : ℕ} (r : Fin K → ℕ) (V A W : ℕ) :
    ∑ i, (r i+V+1)*A*W = ((∑ i, r i)+K*(V+1))*A*W := by
  simp only [←Finset.sum_mul,Nat.add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_add]

set_option maxHeartbeats 1000000 in
/-- Literal candidate populations in the input bank of the full deck selection sequence. -/
theorem packTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ)
      {U : Fin copies → Type*} [∀ i, Fintype (U i)] {σ : Type*} [Fintype σ]
      (a : ∀ i, CandidatePins (↥B.types) (U i) σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, (∀ i, Fintype.card (U i) ≤ T) → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + ((∑ i, Fintype.card (U i))+copies*(V+1))*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : ∀ i, (input i).layout.Edge ↪ U i) (x : σ → Bool),
          (∀ i, CandidateReads B enum (a i) input active sites L i (slot i) x hd) →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (i,j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,one⟩ := candidate_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd w copies U instU σ instσ a
  choose frame size he using fun i => one d hd w (a i)
  obtain ⟨all,hall,run⟩ := exists_parallelFrames frame
  refine ⟨all.select (fun z => ⟨z.1,z.2⟩), ?_, ?_⟩
  · intro T hT hw V
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i T (hT i) hw)
    rw [sum_batch_budget] at sum
    exact hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot x reads bin fits i j b g
    simp only [Frame.select_eval,run]
    exact he i input active sites L i (slot i) x (reads i) (fits i) j b g

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

end Cover.AddressCircuit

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

/-- Uniform public reader for raw named cables at any deep input level. -/
theorem reconstruct_frames :
    ∃ cut C e : ℕ, ∀ (l : ℕ) (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w : ℕ) (_ : V ≤ 2^k) (field : FieldBit (↥S) (Cube D) l → Data),
      ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
        g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
          (1+E*(C*(l+1)^e+2*Fintype.card B.types+3)) ∧ Reconstructs B enum hl field g := by
  obtain ⟨cut,C,e,rows⟩ := totalTypeRow_frames B
  refine ⟨cut,C,e,?_⟩
  intro l hl hc Data inst V E k w fit field
  cases l with
  | zero => omega
  | succ z =>
    obtain ⟨f,hf,row⟩ := rows z hc
    obtain ⟨g,gs,sem⟩ := physical_batch B enum (E := E) (w := w) field row fit
    refine ⟨g,gs.trans ?_,sem⟩
    gcongr

/-- A single recovered set of geometric labels feeds all choices of the
motion bank, without redoing a site lookup or a shortest-lift search. -/
theorem jointReads_of_physical [DecidableEq M] {P : Type} {bits : P → ℕ} {K : Type*}
    (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (owner : ∀ e, home (rows e) = e.1) (y : Classified Data (↥B.types) V E k w → Bool)
    (hd : 1 ≤ d) (physical : PhysicalReads B enum (by omega) field input active sites L rows y)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) :
    JointReads B enum (jointPins B enum home field) input active sites L rows pick shift
      (Sum.elim (motionWires enum pick shift) y) hd :=
  ⟨owner,physical.live,physical.empty,physical.widths,physical.kinds,physical.sources,
    fun _ => rfl,fun _ => rfl⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicEndpoints.Successor Packing DirectoryCircuit
open scoped Classical

variable {D m V E nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (rows : pack.layout.Edge ↪ Fin E)
    (oldDummy : Fin E → pack.layout.Site) {A : Type} [Fintype A] (seed : A ≃ Fin nSeeds)

private theorem publicOrdinal_slot {n : ℕ} (i : Fin n) : publicOrdinal n (Names.rowSlot i) = i :=
  (publicOrdinal n).apply_symm_apply _

omit [NeZero D] [Fintype A] in
/-- The required padding pointer equals the genuine old source-pointer field, without any
test of occupancy or lookup in the expanded successor table. -/
theorem nextDummy_band (oldSite : pack.layout.Site ↪ Fin V) (r : Serializer.Row E D) :
    (siteRows e (densePack pack rows) oldSite seed.toEmbedding (nextDummy e pack rows oldDummy seed
      (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val =
      (storedSite pack.layout oldSite rows oldDummy r.1 true).val := by
  rw [← candidateEquiv_old e E seed r]
  simp only [nextDummy,publicOrdinal_slot,Equiv.symm_apply_apply]
  rfl

omit [NeZero D] [Fintype A] in
/-- A word large enough for the multiplied total old width works for every moved
bin and every next profile, including characteristic-dependent paid templates. -/
theorem bin_room {w S : ℕ} (bin : pack.layout.Edge → Option A)
    (total : (∑ c, pack.layout.width c) ≤ S)
    (word : Nat.clog 2 (widthMultiplier e*S+1) ≤ w) (a : A) :
    widthMultiplier e * count pack.layout bin a < 2^w := by
  have bound : count pack.layout bin a ≤ S := by
    rw [count_eq_sum]
    exact (Finset.sum_le_sum fun _ _ => by split <;> omega).trans total
  exact (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ bound)).trans_le
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) word))

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationJointKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M : Type*} [Fintype M] [DecidableEq M] (perm : M → Equiv.Perm (Cube D))
    (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

/-- Every active named old cable presents its true numeric moved-bin address
to the directory. The stage preserves all raw endpoint, width, and activity
wires, so they can be used alongside this key for cutting and scattering. -/
theorem jointAddress_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      let r := Nat.clog 2 (Fintype.card B.Bin)
      ∃ f : Frame σ (σ ⊕ U × Fin (r+keyWidth q (d+2*n))),
        f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) + Fintype.card U*r*(2*Fintype.card B.Bin+1) ∧
        (∀ x j, f.eval x (.inl j) = x j) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd →
          Represents (addressedPins a.live a.width) (parallelPacks input).layout
            (jointTags B perm word input active sites L pick shift) slot
            (addressCode enum (binCode B.Bin)) (f.eval x) := by
  obtain ⟨C,p,make⟩ := jointRows_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a r
  obtain ⟨rows,hsize,values⟩ := make d hd w copies a
  let code := binCode B.Bin
  refine ⟨addressFrame code rows,(addressFrame_size _ _).trans (Nat.add_le_add_right hsize _),
    addressFrame_input _ _,?_⟩
  intro P bits K input active sites L slot pick shift x reads
  let tags := jointTags B perm word input active sites L pick shift
  have mask (e : (parallelPacks input).layout.Edge) : (tags e).isSome = active e.1 e.2 :=
    jointTags_mask B perm word input active sites L pick shift e
  refine addressFrame_represents enum code rows (parallelPacks input).layout tags slot a.live a.width x
    (fun e => (reads.live e).trans (mask e).symm) reads.empty ?_ ?_
  · intro e b hb
    let z : Active input active := ⟨e.1,e.2,by rw [← mask e,hb]; rfl⟩
    obtain ⟨c,hc,fields⟩ := values input active sites L slot pick shift x reads z
    have eq : c = b := Option.some.inj (hc.symm.trans hb)
    subst b
    refine ⟨fun j => fields (.inl j),fun b => ?_⟩
    have field : rows.eval x (slot e,.inr b) = PublicMovedBin.binWires B enum c (.inr b) := fields _
    rw [field]
    simp [PublicMovedBin.binWires]
  · intro e b hb
    exact reads.widths ⟨e.1,e.2,by rw [← mask e,hb]; rfl⟩

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicPopulation Packing DirectoryCircuit
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {σ Data : Type*} {E V k w D : ℕ}

/-- All old operands and keys are forwarded and the orientation is a single additional gate. -/
theorem withOrientation_size [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) :
    (withOrientation keys).size ≤ keys.size+1 := by
  have h := Frame.step_size_le (Frame.initial (id : σ ⊕ Fin E × Fin k → σ ⊕ Fin E × Fin k))
    (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simpa [withOrientation] using Nat.add_le_add_left h keys.size

variable {m nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (oldSite : pack.layout.Site ↪ Fin V)
    (rows : pack.layout.Edge ↪ Fin E) (oldDummy : Fin E → pack.layout.Site)
    {A : Type} [Fintype A] (bin : pack.layout.Edge → Option A)
    (seed : A ≃ Fin nSeeds) (code : A ↪ Fin (2^k))

omit [NeZero D] [Fintype A] in
/-- A real raw pointer table and the true numeric-key stage satisfy every
field of the serializer's `Ready` contract. No valid-row assumption is
required on the raw inputs outside their sparse, padded representation. -/
theorem ready_of_keys [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) (live : Fin E → σ)
    (oldWidth : Fin E → Fin w → σ) (occ : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ)
    (x : σ → Bool) (saved : ∀ s, keys.eval x (.inl s) = x s)
    (present : ∀ u, x (occ u) = true ↔ u ∈ Set.range rows)
    (pointers : PublicEndpoints.Represents pack.layout oldSite rows oldDummy (x ∘ raw))
    (hist : PublicPopulation.Represents (addressedPins live oldWidth) pack.layout bin rows code (keys.eval x))
    {S : ℕ} (total : (∑ c, pack.layout.width c) ≤ S) (word : Nat.clog 2 (widthMultiplier e*S+1) ≤ w) :
    Ready e (populationPins live raw) (columns occ raw) code seed pack bin (fun _ => true)
      oldSite rows (nextDummy e pack rows oldDummy seed) ((withOrientation keys).eval x) := by
  have left (j : σ ⊕ Fin E × Fin k) : (withOrientation keys).eval x (.inl j) = keys.eval x j := by simp [withOrientation]
  have pass (i : σ) : (withOrientation keys).eval x (.inl (.inl i)) = x i := (left (.inl i)).trans (saved i)
  have hw (c : pack.layout.Edge) : value (fun j => x (raw (.inr (rows c,.inl j)))) = pack.layout.width c :=
    (pointers.widths (rows c)).trans (Names.width_slot pack.layout rows oldDummy c)
  have haddr (u : Fin E) (s : Bool) : value (fun j => x (raw (.inr (u,.inr (s,j))))) =
      (storedSite pack.layout oldSite rows oldDummy u s).val := pointers.addresses u s
  refine ⟨⟨?_,?_,?_,?_⟩,bin_room e pack bin total word,?_,?_,?_,?_,?_⟩
  · intro c
    exact (left _).trans (hist.active c)
  · intro u hu
    exact (left _).trans (hist.absent u hu)
  · intro c a ha
    simpa only [populationPins,addressedPins,Function.comp_def,left] using hist.address c a ha
  · intro c _ _
    simpa only [populationPins,Function.comp_def,pass] using hw c
  · intro c
    simpa only [populationPins,Function.comp_def,pass] using hw c
  · intro u
    simpa only [columns,pass] using present u
  · intro c
    simp [columns,withOrientation,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · intro c
    have hs := (haddr (rows c) true).trans
      (congrArg (fun v => (oldSite v).val) (Names.src_slot pack.layout rows oldDummy c))
    have hd := (haddr (rows c) false).trans
      (congrArg (fun v => (oldSite v).val) (Names.dst_slot pack.layout rows oldDummy c))
    simpa only [columns,Function.comp_def,pass] using And.intro hs hd
  · intro r
    simpa only [columns,Function.comp_def,pass,nextDummy_band] using haddr r.1 true

end Shortening.PublicDirectory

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

/-- Literal seed rows cost one gate per actual seed bit. Every copy bank and
every old site payload is forwarded by a wire. The same circuit accepts all
geometric branches at the chosen dimensions. -/
theorem preBatchPorts_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (d copies sites edges k w : ℕ) (motion : M ≃ Fin pat.moves)
    (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data) {seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth)) :
    ∃ f : Frame (PreInput M Data q (d+2*pat.depth) copies sites edges k w) (BatchPorts q pat S d copies sites seeds),
      f.size ≤ seeds*(pat.bins+90*q*(d+2*pat.depth+1)) ∧
      ∀ x, f.eval x = preFields enum pat motion field seed code tile x := by
  let X := PreInput M Data q (d+2*pat.depth) copies sites edges k w
  let Y := Fin seeds × (Fin pat.bins ⊕ ProductSlots q (d+2*pat.depth))
  let lits (j : Y) : Expr X := .const (seedBits enum pat seed code tile j.1 j.2)
  let bank := (Frame.initial (id : X → X)).step lits
  let pin : BatchPorts q pat S d copies sites seeds → X ⊕ Y
    | .inl (i,.inl u) => .inl (.inl (i,.inl (motion.symm u)))
    | .inl (i,.inr j) => .inl (.inl (i,.inr j))
    | .inr (.inl (r,.inl t)) => .inl (.inr (.inr (.inl (r,field (.inl t)))))
    | .inr (.inl (r,.inr (i,j))) => .inl (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
    | .inr (.inr j) => .inr j
  refine ⟨bank.withInput.select pin,?_,?_⟩
  · simp only [Frame.select_size,Frame.withInput_size]
    apply (Frame.step_size_le (Frame.initial id) lits 1 (fun _ => le_rfl)).trans_eq
    simp [Y,ProductSlots,StackFrame.Slots,Cover.AddressCircuit.width]; ring_nf; simp
  · intro x
    funext j
    rcases j with ⟨i,u|u⟩ | ⟨r,t|⟨i,j⟩⟩ | ⟨s,j⟩ <;>
      simp only [Frame.select_eval,pin,Frame.withInput_eval_inl,Frame.withInput_eval_inr,bank,
        Frame.step_eval,lits,Expr.eval,preFields]

/-- Reading a genuine lifted site in the raw table supplies exactly the
normalized tag and modular carry used by the geometric row circuit. -/
theorem siteAtBits_lift {S : Finset (HyperbolicHost (Cube D))} {z : ℕ} (hz : 0 < z)
    (u : HyperbolicHost (Cube D)) (x : SurfaceHost (Cube D) z) (proj : productProjection z u = x)
    (hx : relativeAt z hz x ∈ S) (hu : normalize u ∈ S) :
    siteAtBits hz x hx = Sum.elim (fun t => decide (t=(⟨normalize u,hu⟩ : ↥S)))
      (fun j => deckWires z (carry u j.1 : Deck z) j.2) := by
  subst x
  cases z with
  | zero => omega
  | succ z => rfl

variable {P : Type*} {bits : P → ℕ} {K : Type*} [Field K] {m : ℕ} [NeZero D] [Fintype A]

omit [Fintype M] [Fintype Data] [Field K] [Fintype A] in
/-- At each occupied site the copied input wires are exactly its actual
selected motion, posttranslation, catalog tag and tile. At each seed the
literal bank names the geometric chart and its tile. -/
theorem preFields_reads [DecidableEq M] (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    {d lev copies sites edges seeds k w : ℕ} (home : Fin sites → Fin copies)
    (g : CombiningStep.Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ≃ Fin seeds)
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*pat.depth))
    (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (raw : Raw Data sites edges k w → Bool) (hz : 0 < d+2*pat.depth+2*pat.depth)
    (pos : N.layout.Site → SurfaceHost (Cube D) (d+2*pat.depth+2*pat.depth))
    (valid : ∀ v, relativeAt _ hz (pos v) ∈ S) (proj : ∀ v, productProjection _ (a.oldLift v) = pos v)
    (payload : ∀ v j, raw (.inr (.inl (old v,field j))) = siteAtBits hz (pos v) (valid v) j)
    (chosen : ∀ v, motion (pick (home (old v))) = a.copyMotion v)
    (post : ∀ v i, shift (home (old v)) i = (a.oldDeck v i : Deck (d+2*pat.depth)))
    (hc : ∀ s, code s = a.code s) (ht : ∀ s i, tile s i = (a.deck s i : Deck (d+2*pat.depth))) :
    PlacementReads N bin perm enum pat S home g a old seed.toEmbedding
      (preFields enum pat motion field seed code tile (Sum.elim (motionWires enum pick shift) raw)) := by
  constructor
  · intro v
    have hp (t) := congrFun (siteAtBits_lift hz (a.oldLift v) (pos v) (proj v) (valid v) (a.oldType v)) t
    funext j
    rcases j with j | t | ⟨i,j⟩ | ⟨i,j⟩
    · change decide (motion.symm j = pick (home (old v))) = decide (j = a.copyMotion v)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,← chosen v,motion.symm_apply_eq]
    · exact (payload v (.inl t)).trans (hp (.inl t))
    · change deckWires _ (shift (home (old v)) (enum i)) j = _
      rw [post]
      rfl
    · exact (payload v (.inr (enum i,j))).trans (hp (.inr (enum i,j)))
  · intro s j
    rcases j with b | ⟨i,j⟩
    · change decide (b=code (seed.symm (seed s))) = decide (b=a.code s)
      rw [seed.symm_apply_apply,hc]
    · change deckWires _ (tile (seed.symm (seed s)) (enum i)) j = _
      rw [seed.symm_apply_apply,ht]
      rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeCharged
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

variable {K : Type*} [Field K] [NeZero D] {A : Type} [Fintype A]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem uniformOccupiedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro A instA P bits d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hbatch,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  let read := occupiedSegmentInput e B sites edges w seed wire
  let f := read.subst (preparedSource e sf)
  refine ⟨sf,f,hbatch,?_,?_⟩
  · rw [show f.size = sf.size + read.size by simp [f,preparedSource_size]]
    rw [show read.size = (segmentInput e B sites edges w seed wire).size from occupiedSegmentInput_size ..]
    exact Nat.add_le_add hsize ((segmentInput_size e B sites edges w seed wire).trans (Nat.add_le_add_right hw _))
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  let z := Sum.elim (sf.eval geo) c
  have result := hout N bin perm positive old rows dummy first hist z src
  have geom := placement_geometry_of_reads N bin perm enum pat e S home hbatch lev hl g a old rows seed dummy geo reads
    positive first hist c (wire.eval z) result
  have heval : f.eval (Sum.elim geo c) = read.eval z := by
    funext j
    simp only [f,Frame.subst_eval,preparedSource_eval,z]
  rw [heval]
  refine ⟨?_,occupiedSegmentInput_occupied e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  rw [show read.eval z ∘ Sum.inr = (segmentInput e B sites edges w seed wire).eval z from occupiedSegmentInput_raw ..]
  refine ⟨geom.valid,segmentInput_rows e B sites edges w seed wire z N bin perm positive old rows dummy first hist result,
    ?_,segmentInput_charge e B sites edges w seed wire z N bin perm positive old rows dummy first hist src result,
    segmentInput_hole e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  intro v j
  exact (segmentInput_table e B sites edges w seed wire z _).trans (geom.payload v j)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

/-- One shared word-adder per source or destination pointer. The bound is
linear in the number of child cable records and quadratic in word width,
independently of the number of other site or cable bits. -/
theorem merge_frames (B : Type*) [Fintype B] (copies V E w : ℕ) :
    ∃ f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w),
      f.size ≤ 1 + copies*E*600*(w+1)^2 ∧ MergeRows f := by
  let Lane := Fin copies × Fin E × Bool
  let get (z : Lane) (j : Unit × Fin w) : Fin copies × Raw B V E w w :=
    (z.1,.inr (.inr (z.2.1,.inr (z.2.2,j.2))))
  let add (z : Lane) := ((plus (V*z.1.val)).frame w).subst (Frame.initial (get z))
  obtain ⟨bank,hs,he⟩ := exists_parallelFrames add
  let read (p : Raw B (copies*V) (copies*E) w w) : (Fin copies × Raw B V E w w) ⊕ (Σ _ : Lane, Fin w) :=
    match p with
    | .inl u => let r := finProdFinEquiv.symm u; .inl (r.1,.inl r.2)
    | .inr (.inl (u,j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inl (r.2,j)))
    | .inr (.inr (u,.inl j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inr (r.2,.inl j)))
    | .inr (.inr (u,.inr (side,j))) => let r := finProdFinEquiv.symm u; .inr ⟨(r.1,r.2,side),j⟩
  let f := bank.withInput.select read
  refine ⟨f,?_,⟨?_,?_,?_,?_⟩⟩
  · have bound (z : Lane) : (add z).size ≤ 3*(100*(w+1)^2) := by
      simpa only [add,Frame.subst_size,Frame.initial_size,zero_add,plus,WidthExpr.nodes] using (plus (V*z.1.val)).frame_size w
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
    simp only [Finset.sum_const,Finset.card_univ,Lane,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id] at h
    apply (show f.size = bank.size by simp [f]).le.trans
    apply hs.trans (Nat.add_le_add_left (h.trans_eq ?_) 1)
    ring
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r side ptr fits
    let z : Unit × Fin w → Bool := fun j => x (i,.inr (.inr (r,.inr (side,j.2))))
    have readWord : (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) =
        ((plus (V*i.val)).frame w).eval z := by
      funext j
      simp only [f,read,Frame.select_eval,unflat_flat,Frame.withInput_eval_inr,he,add,Frame.subst_eval]
      exact congrArg (fun y => ((plus (V*i.val)).frame w).eval y j) (funext fun k => Frame.initial_eval _ _ _)
    change value (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) = _
    rw [readWord]
    have hfit : (plus (V*i.val)).Fits w (fun t => value (fun j => z (t,j))) := by
      change ptr < 2^w ∧ V*i.val < 2^w ∧ ptr + V*i.val < 2^w
      omega
    exact (plus (V*i.val)).frame_value w z hfit

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

/-- The site behind a global hole is precisely the reserved site in its child. -/
theorem parallelDummy_slot {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (i : Fin copies) (r : Fin E) :
    parallelDummy dummy (rowSlot (flat i r)) = ⟨i,dummy i (rowSlot r)⟩ := by
  have h : slotNumber _ (rowSlot (flat i r)) = flat i r := (slotNumber _).apply_symm_apply _
  exact congrArg (fun z : Fin copies × Fin E => (⟨z.1,dummy z.1 (rowSlot z.2)⟩ : Σ i, X i))
    ((congrArg finProdFinEquiv.symm h).trans (unflat_flat i r))

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

private theorem stored_occupied {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (e : N.Edge) (side : Bool) : storedSite N s r pad (r e) side = s (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg s (dst_slot N r pad e)
  · exact congrArg s (src_slot N r pad e)

private theorem stored_unused {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (i : Fin E) (hi : i ∉ Set.range r) (side : Bool) : storedSite N s r pad i side = s (pad (rowSlot i)) := by
  cases side
  · exact congrArg s (unused_row N r pad i hi).2.1
  · exact congrArg s (unused_row N r pad i hi).1

/-- The parallel padded source or destination site is the child padded site at the exact global offset. -/
theorem storedSite_parallel (i : Fin copies) (r : Fin E) (side : Bool) :
    storedSite (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) (flat i r) side =
      flat i (storedSite (input i).layout (sites i) (rows i) (dummy i) r side) := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    change storedSite _ _ _ _ (parallelName rows ⟨i,u⟩) side = _
    refine (stored_occupied (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) ⟨i,u⟩ side).trans ?_
    refine Eq.trans ?_ (congrArg (flat i) (stored_occupied (input i).layout (sites i) (rows i) (dummy i) u side)).symm
    cases side <;> rfl
  · rw [stored_unused (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (flat i r) (fun hh => h ((parallelName_mem rows i r).mp hh)) side,
      stored_unused (input i).layout (sites i) (rows i) (dummy i) r h side,
      parallelDummy_slot]
    rfl

/-- Width at every global row, including a hole, is exactly the child row's width. -/
theorem storedWidth_parallel (i : Fin copies) (r : Fin E) :
    storedWidth (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r) =
      storedWidth (input i).layout (rows i) (dummy i) r := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    exact (width_slot (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) ⟨i,u⟩).trans
      (width_slot (input i).layout (rows i) (dummy i) u).symm
  · exact (unused_row (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r)
      (fun hh => h ((parallelName_mem rows i r).mp hh))).2.2.trans ((unused_row (input i).layout (rows i) (dummy i) r h).2.2.symm)

/-- The global public arrays preserve the complete actual parallel layout,
all opaque payload fields, live masks, false hole masks and local geometric
catalogs. The only width condition concerns the size of the combined site IDs. -/
theorem merge_ready {S : Finset (HyperbolicHost (Cube D))}
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (hchild : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (merge : MergeRows f) :
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => pos v.1 v.2) field (fun c => mask c.1 c.2) (f.eval fun z => x z.1 z.2) := by
  let z : Fin copies × Raw B V E w w → Bool := fun t => x t.1 t.2
  refine ⟨fun v => (hchild v.1).valid v.2,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j side
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change address ((f.eval z) ∘ Sum.inr) (flat i r) side = _
    let v := storedSite (input i).layout (sites i) (rows i) (dummy i) r side
    have hloc : address (fun b => z (i,.inr b)) r side = v.val := (hchild i).names.addresses r side
    have hbound : v.val + V*i.val < 2^w := (flat i v).isLt.trans_le fit
    refine (merge.address z i r side (hloc ▸ hbound)).trans ?_
    rw [hloc]
    exact (congrArg Fin.val (storedSite_parallel input sites rows dummy i r side)).symm
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change value (fun b => f.eval z (.inr (.inr (flat i r,.inl b)))) = _
    simp only [merge.width,z]
    exact ((hchild i).names.widths r).trans (storedWidth_parallel input rows dummy i r).symm
  · rintro ⟨i,v⟩ j
    exact (merge.site z i (sites i v) (field j)).trans ((hchild i).payload v j)
  · rintro ⟨i,e⟩
    exact (merge.mask z i (rows i e)).trans ((hchild i).charge e)
  · intro j hj
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (merge.mask z i r).trans ((hchild i).hole r (fun hh => hj ((parallelName_mem rows i r).mpr hh)))

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCheckedGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit Epoch Catalog Cover Cover.AddressCircuit
open scoped Classical

private theorem pass_state {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) (x : σ → Bool) :
    (physicalPass geo fields succ).eval x ∘ Sum.inl =
      succ.eval (Sum.elim (geo.eval x) (fields.eval x ∘ Sum.inl)) := by
  funext i
  simp only [physicalPass,Function.comp_apply,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext t
  cases t <;> simp

private theorem pass_guard {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) (x : σ → Bool) :
    (physicalPass geo fields succ).eval x (.inr ()) = fields.eval x (.inr ()) := by simp [physicalPass]

private theorem pass_size {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) :
    (physicalPass geo fields succ).size = geo.size + fields.size + succ.size := by simp [physicalPass]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
variable (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
variable (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 1800000 in
/-- The concrete public stage is chosen before the old layout, profile and placement. A true
guard decodes precisely the complete attained histogram. The other output pins are the actual
next geometric table in the factor and bin order expected by the next reconstruction. -/
theorem checked_geometry_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies nSites M nSeeds k w : ℕ)
      {σ : Type*} [Fintype σ] (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕ Raw B (siteCapacity e nSites nSeeds)
          (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H + (cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
        ∀ (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
          (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let N := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let rows := CutCircuit.denseRows pack.layout slot
          let pos := positive ∘ (Names.denseSlot pack.layout slot).symm
          let j := blocks N.layout label perm m
          let words := fun a t i => x (guess a t i)
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (lev : ℕ) (hl : lev+1 = d+2*pat.depth)
            (g : Placement (m := m) N label perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
            (placement : PublicPlacement pat S N label perm lev g),
            PlacementReads N label perm enum pat S home g placement oldSite seed.toEmbedding (geo.eval x) →
            ∀ (first : Fin D × Bool) (hist : Counts e N label perm),
            (∀ a t, (hist a).val t = value (words a t)) →
            SegmentReady (pat.nextSites e S) (output e N label perm pos first hist).layout
              (siteRows e N oldSite seed.toEmbedding) (outputRows e N label perm pos first hist rows seed.toEmbedding)
              dummy (g.postSites N label perm e pos hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N label perm e pos hist) ((f.eval x ∘ Sum.inl) ∘ Sum.inr) ∧
            ∀ i, (f.eval x ∘ Sum.inl) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N label perm pos first hist rows seed.toEmbedding) := by
  obtain ⟨C,E,C',E',prepare⟩ := checked_fields e hm
  obtain ⟨G,H,placed⟩ := uniformOccupiedGeometry_frames enum pat e S
  refine ⟨C,E,C',E',G,H,?_⟩
  intro A _ P bits d hd copies nSites M nSeeds k w σ _ p col code seed perm guess home geo hn hs hc B
  obtain ⟨fields,hf,ef⟩ := prepare nSites M nSeeds k w p col code seed perm guess hn
  obtain ⟨sites,realize,_,hr,er⟩ := placed (A := A) (P := P) (bits := bits) d hd copies nSites M nSeeds w home seed hs hc
  refine ⟨physicalPass geo fields realize,?_,?_⟩
  · rw [pass_size]
    exact Nat.add_le_add (Nat.add_le_add_left hf _) hr
  · intro pack bin positive oldSite slot x dummy ready N label rows pos j words
    obtain ⟨hvalid,hfields⟩ := ef pack bin positive oldSite slot x dummy ready
    constructor
    · rw [pass_guard]
      exact hvalid
    · intro lev hl g pl hgeo first hist hh
      rw [pass_state]
      exact er N label perm lev hl g pl oldSite rows dummy (geo.eval x) hgeo pos first hist
        (fields.eval x ∘ Sum.inl) (hfields first hist hh (sites.eval (geo.eval x)))

end Packing.DirectoryCircuit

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

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (owner : ∀ e, home (rows e) = e.1)

/-- Every unused name in a pack's row fiber is also unused in the full physical table. -/
theorem candidateSlot_absent (u : {v // home v=i}) (hu : u ∉ Set.range (candidateSlot home i input rows owner)) :
    u.val ∉ Set.range rows := by
  rintro ⟨⟨j,e⟩,eq⟩
  have hi : j=i := (owner ⟨j,e⟩).symm.trans ((congrArg home eq).trans u.property)
  subst j
  exact hu ⟨e,Subtype.ext eq⟩

variable (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites)

/-- The actual classifier and endpoint join feed every candidate of a pack
before the motion selection stage has produced any outputs. -/
theorem candidateReads_of_physical (y : Classified Data (↥B.types) V E k w → Bool) (hd : 1 ≤ d)
    (physical : PhysicalReads B enum (by omega) field input active sites L rows y) :
    CandidateReads B enum (candidatePins B enum home i field) input active sites L i
      (candidateSlot home i input rows owner) y hd :=
  ⟨fun e => physical.live ⟨i,e⟩, fun u hu => physical.empty u.val (candidateSlot_absent home i input rows owner u hu),
   fun e he => physical.widths ⟨i,e,he⟩, fun e he => physical.kinds ⟨i,e,he⟩,
   fun e he => physical.sources ⟨i,e,he⟩⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysicalTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions
open PublicPopulation ParseBatchSort Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

/-- The disjoint row fibers account for exactly the reserved cable names. -/
theorem candidateRows_card {E copies : ℕ} (home : Fin E → Fin copies) :
    ∑ i, Fintype.card {u // home u=i} = E := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv home)

set_option maxHeartbeats 1000000 in
/-- Every candidate in the selection table has the true width sum of its original pack.
The complete circuit precedes the physical labels and every execution of the selector. -/
theorem physicalPackTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) {Data : Type*} [Fintype Data]
      (V E k w copies : ℕ) (home : Fin E → Fin copies)
      (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      ∃ f : Frame (Classified Data (↥B.types) V E k w) (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, E ≤ T → w ≤ Nat.clog 2 (T+1) →
          let vol := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + (E+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
          (_ : ∀ e, home (rows e) = e.1) (x : Classified Data (↥B.types) V E k w → Bool),
          PhysicalReads B enum (by omega) field input active sites L rows x →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun s => f.eval x (i,j,b,g,s)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,frames⟩ := packTables_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd Data instData V E k w copies home field
  let pins := fun i => candidatePins B enum (V := V) (k := k) (w := w) home i field
  obtain ⟨f,size,sem⟩ := frames d hd w copies pins
  refine ⟨f,?_,?_⟩
  · intro T hT hw vol
    have hr (i : Fin copies) : Fintype.card {u // home u=i} ≤ T := by
      exact (Fintype.card_subtype_le _).trans (by simpa only [Fintype.card_fin] using hT)
    simpa only [candidateRows_card] using size T hr hw
  · intro P bits K input active sites L rows owner x physical bin fits
    exact sem input active sites L (fun i => candidateSlot home i input rows owner) x
      (fun i => candidateReads_of_physical B enum home i field input rows owner active sites L x hd physical) fits

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledPhysicalSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private theorem nativeVolume_nat (D l : ℕ) : nativeVolume D l = Nat.card (Cube D → Deck l) :=
  Nat.card_eq_fintype_card.symm

open scoped BorderVNP.Epoch.Cube

private theorem nativeVolume_eq (D l : ℕ) : nativeVolume D l = Fintype.card (Cube D → Deck l) :=
  (nativeVolume_nat D l).trans Nat.card_eq_fintype_card

private theorem count_le_total {D : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network D Port bits)
    {Bin : Type} (tag : N.Edge → Option Bin) (b : Bin) : SeedIntervals.count N tag b ≤ ∑ e, N.width e := by
  rw [SeedIntervals.count_eq_sum]
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The same physical candidate table works at every sufficiently wide word size. -/
theorem classifiedTablesAtWidth :
    ∃ A p : ℕ, ∀ (r l : ℕ) (hr : 1 ≤ r) (_ : l = r+2*n) (w copies : ℕ)
      {Data : Type*} [Fintype Data] (sites rows nameWidth : ℕ) (home : Fin rows → Fin copies)
      (field : FieldBit (↥S) (Cube D) (l+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck l)
      ∃ f : Frame (Classified Data (↥B.types) sites rows nameWidth w) (PackTables B.Bin q l m w copies),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ 1+(rows+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (points : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (l+2*n))
          (L : Labels B input active points) (slot : (parallelPacks input).layout.Edge ↪ Fin rows)
          (_ : ∀ a, home (slot a) = a.1) (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
          PhysicalReads B enum (by omega) field input active points L slot x →
          ∀ H : ℕ, H < 2^w → (∀ i, (∑ a, (input i).layout.width a) ≤ H) →
          tableCount (f.eval x) = B.deckCounts input active L.kind L.lift enum index ∧
            ∀ i j b g, B.deckCounts (d := l) input active L.kind L.lift enum index i j b g ≤ H := by
  obtain ⟨A,p,tables⟩ := physicalPackTables_frames B enum (fun i => (index i).1) (fun i => (index i).2)
  refine ⟨A,p,?_⟩
  intro r l hr hl w copies Data instData sites rows nameWidth home field
  subst l
  intro vol
  obtain ⟨table,hs,he⟩ := tables r hr sites rows nameWidth w copies home field
  refine ⟨table,?_,?_⟩
  · intro T hrows hbits
    have h₁ : table.size ≤ 1+(rows+copies*(nativeVolume D (r+2*n)+1))*A*
        (Nat.clog 2 (T+nativeVolume D (r+2*n)+2)+1)^p := hs T hrows hbits
    rwa [nativeVolume_eq] at h₁
  · intro Port bits K input active points L slot own x reads H hH htotal
    have cap i j b : SeedIntervals.count (input i).layout
        (candidateTag B input active points L i (index j).1 (index j).2) b ≤ H :=
      (count_le_total (input i).layout _ _).trans (htotal i)
    constructor
    · funext i j b g
      exact he input active points L slot own x reads (fun i j b => (cap i j b).trans_lt hH) i j b g
    · intro i j b g
      exact cap i j (g ∘ enum.symm,b)

end Shortening.PublicSegments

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

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicWordRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog Cover
open PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

universe u
variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

variable {D q lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} {P : Type} {bits : P → ℕ} {R : Type u}

variable {N : Network D P bits} {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
variable {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
variable {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}

omit [Fintype B] in
/-- Dense allocator order keeps the same public source bits, widths, geometry
and charge bits. A physically occupied edge is still read at its sparse ID. -/
theorem dense_ready (g : SegmentReady S N sites rows dummy pos field mask x) :
    SegmentReady S (denseLayout N rows) sites (densePublicRows N rows) dummy pos field
      (fun i => mask ((denseSlot N rows).symm i)) x := by
  refine ⟨g.valid,represents_denseLayout N sites rows dummy g.names,g.payload,?_,?_⟩
  · intro e
    exact g.charge ((denseSlot N rows).symm e)
  · intro i hi
    exact g.hole i ((densePublicRows_range N rows) ▸ hi)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- On every assignment the ready table continues to describe the densely stored successor. -/
theorem reads_dense {x : Fin E ⊕ Raw Data V E w w → Bool} (h : a.Reads S field x) :
    a.dense.Reads S field x := by
  refine ⟨PublicParallel.dense_ready h.geometry,?_⟩
  intro j
  exact (h.present j).trans (by
    change j ∈ Set.range a.cables ↔ j ∈ Set.range (PublicEndpoints.densePublicRows p.pack.layout a.cables)
    rw [PublicEndpoints.densePublicRows_range])

end Directory

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseReconstruction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Cover.AddressCircuit Crossing Epoch Packing Shortening Catalog StaticRows CombiningStep
open BankCircuit PublicRelative PublicSegments VPVNP.VerifierNetwork ParseBatchSort DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- One Boolean frame on the genuinely occupied rows, uniformly over the disjoint
child inputs and the selection of each public profile at those inputs. -/
theorem reconstruct_saved (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies nSites M nSeeds k w : ℕ), 1 ≤ d → (hl : lev+1 = d+2*pat.depth) →
      let Seed := (Cube D → Deck (lev+1)) × B
      ∀ {σ : Type} [Fintype σ] (pins : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : Seed ↪ Fin (2^k)) (seed : Seed ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm Seed)
      (guess : Seed → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕
          Raw Data (siteCapacity e nSites nSeeds) (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card Seed) D M k w C E C' E' e.count
          (PublicPopulation.offsets pins).size (PublicPopulation.frame pins code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H +
            (PublicEndpoints.Successor.cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
      ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
        (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option Seed)
        (positive : (raw child).layout.Edge → Bool)
        (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
          perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
        let s : Stage m B lev child := ⟨M,slot,bin,perm,positive,g⟩
        ∀ (old : (raw child).layout.Site ↪ Fin nSites)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e s.input Seed) (x : σ → Bool),
          Ready e pins col code seed (raw child) bin positive old slot dummy x →
          (f.eval x (.inr ()) = true ↔ Accepted e s.matched (fun a t l => x (guess a t l))) ∧
          ∀ (p : PublicPlacement pat S s.input s.label s.perm lev s.placed),
            PlacementReads s.input s.label s.perm enum pat S home s.placed p old seed.toEmbedding (geo.eval x) →
            ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => x (guess a t j))) →
              (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                (segmentField enum (pat.nextSites e S) hl) (f.eval x ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := checked_geometry_frames enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P _ bits d lev prior copies nSites M nSeeds k w hd hl Seed σ _ pins col code seed perm guess home geo hn hs hc Data
  obtain ⟨f,hf,check⟩ := make (A := Seed) (P := Fin copies × P) (bits := fun i => bits i.2) d hd
    copies nSites M nSeeds k w pins col code seed perm guess home geo hn hs hc
  refine ⟨f,hf,?_⟩
  intro child slot bin positive g s old dummy x hx
  obtain ⟨flag,next⟩ := check (raw child) bin positive old slot x dummy hx
  refine ⟨flag,?_⟩
  intro pub reads hist histValue
  have h := next lev hl g pub reads (0,false) hist histValue
  exact Directory.reads_dense _ _ _ ⟨h.1,h.2⟩

end PackedHistoryCircuit.Normalized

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

variable {Data T M : Type*} {q l copies V E w : ℕ}

private theorem liftKeys_value {L R : Type*} [Fintype L] [Fintype R] {rows k : ℕ}
    (keys : Frame R (R ⊕ Fin rows × Fin k)) (saved : L → Bool) (y : R → Bool) (u : Fin rows × Fin k) :
    (liftKeys keys).eval (Sum.elim saved y) (.inr u) = keys.eval y (.inr u) := by
  have hr : (Frame.initial (Sum.inr : R → L ⊕ R)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  simp [liftKeys,hr]

variable {D m n : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

omit [NeZero D] in
/-- The stage emits an actual `DirectoryCircuit.Ready` input for the disjoint union.
The original occupied flags are used at all rows, even when their widths are zero.
The room bound is global and independent of the motion, seed, and histogram choices. -/
theorem preCable_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies V E : ℕ) {Data : Type*} [Fintype Data]
      (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      let Src := Source Data (↥B.types) M q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := M)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      ∃ f : Frame Src (Table Src E k),
        f.size ≤ 1+E*(C*(d+1)^p) + E*r*(2*Fintype.card B.Bin+1)+1 ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x j) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (oldDummy : Fin E → (parallelPacks input).layout.Site) {nSeeds : ℕ}
          (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin nSeeds)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)),
          (∀ c, home (slot c) = c.1) → ∀ (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool)
            (y : Classified Data (↥B.types) V E w w → Bool),
          (∀ u, occ u = true ↔ u ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot oldDummy (raw ∘ Sum.inr) →
          PhysicalReads B enum (by omega) field input active sites L slot y →
          ∀ sizeBound, (∑ c, (parallelPacks input).layout.width c) ≤ sizeBound →
          Nat.clog 2 (widthMultiplier e*sizeBound+1) ≤ w →
          let run := f.eval (Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires enum pick shift) y))
          Ready e (populationPins (Sum.inr ∘ pins.live) oldField) (columns occupied oldField)
            (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
            (jointTags B perm word input active sites L pick shift) (fun _ => true) oldSite slot
            (nextDummy e (parallelPacks input) slot oldDummy seed) run := by
  obtain ⟨C,p,make⟩ := jointAddress_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies V E Data instData home field Src pins r k
  obtain ⟨keys,hs,saved,rep⟩ := make d hd w copies pins
  let full : Frame Src (Src ⊕ Fin E × Fin k) := liftKeys keys
  refine ⟨withOrientation full,?_,?_,?_⟩
  · apply (withOrientation_size full).trans
    simpa only [full,liftKeys,Frame.withInput_size,Frame.subst_size,Frame.select_size,
      Frame.initial_size,zero_add,Fintype.card_fin] using Nat.add_le_add_right hs 1
  · intro x j
    simp [withOrientation,full,liftKeys]
  · intro P bits input active sites L oldSite slot oldDummy nSeeds seed pick shift owner occ raw y present names phys S₀ total wordFit run
    let z := Sum.elim (motionWires enum pick shift) y
    let left := Sum.elim occ raw
    let x : Src → Bool := Sum.elim left z
    let bin := jointTags B perm word input active sites L pick shift
    have reads := jointReads_of_physical B enum home field input active sites L slot owner y hd phys pick shift
    have hx := rep input active sites L slot pick shift z reads
    have pass (j : Src) : full.eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _
    have lift (u) : full.eval x (.inr u) = keys.eval z (.inr u) := liftKeys_value keys left z u
    have read (j) : full.eval x (.inl (.inr j)) = keys.eval z (.inl j) := (pass _).trans (saved z j).symm
    have pop : PublicPopulation.Represents (addressedPins (Sum.inr ∘ pins.live) (fun u => Sum.inr ∘ pins.width u))
        (parallelPacks input).layout bin slot (addressCode enum (binCode B.Bin)) (full.eval x) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro c
        exact (read _).trans (hx.active c)
      · intro u hu
        exact (read _).trans (hx.absent u hu)
      · intro c b hb
        simpa only [addressedPins,Function.comp_def,lift] using hx.address c b hb
      · intro c b hb
        simpa only [addressedPins,Function.comp_def,read] using hx.width c b hb
    exact ready_of_keys e (parallelPacks input) oldSite slot oldDummy bin seed (addressCode enum (binCode B.Bin))
      full (Sum.inr ∘ pins.live) (fun u => Sum.inr ∘ pins.width u) occupied oldField x pass present names pop total wordFit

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

set_option maxHeartbeats 1800000 in
/-- Assemble the numeric cut inputs and site-mover inputs for any already
reconstructed set of geometric labels. In particular, the selector can reuse
the very same labels that were used to score all candidate motions. -/
theorem ready_from_classified_frames :
    ∃ C c : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (Data : Type*) [Fintype Data] (V E w copies seeds : ℕ)
      (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
      (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
      let pat := sitePattern (n := n) B
      let Src := Source Data (↥B.types) Candidates q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := Candidates)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      let code := Framed.seedCode (fun t : B.types => t.val.radius) B.chart n
      ∃ f : Frame Src (Table Src E k ⊕ BatchPorts q pat S d copies V seeds),
        f.size ≤ (1+E*(C*(d+1)^c)+E*r*(2*Fintype.card B.Bin+1)+1) +
          seeds*(pat.bins+90*q*(d+2*n+1)) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (dummy : Fin E → (parallelPacks input).layout.Site) (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool)
          (y : Classified Data (↥B.types) V E w w → Bool),
          (∀ z, home (slot z) = z.1) → (∀ i, occ i = true ↔ i ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot dummy (raw ∘ Sum.inr) →
          PhysicalReads B enum (by omega) field input active sites L slot y →
          ∀ (pick : Fin copies → Candidates) (shift : Fin copies → Cube D → Deck (d+2*n)) (sizeBound : ℕ),
            (∑ z, (parallelPacks input).layout.width z) ≤ sizeBound →
            Nat.clog 2 (DirectoryCircuit.widthMultiplier e*sizeBound+1) ≤ w →
            let motion := motionWires enum pick shift
            let run := f.eval (Sum.elim (Sum.elim occ raw) (Sum.elim motion y))
            let bin := jointTags B (fun j => (index j).1) (fun j => (index j).2) input active sites L pick shift
            DirectoryCircuit.Ready e (populationPins (Sum.inr ∘ pins.live) oldField)
              (columns occupied oldField) (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
              bin (fun _ => true) oldSite slot (nextDummy e (parallelPacks input) slot dummy seed) (run ∘ Sum.inl) ∧
            run ∘ Sum.inr = preFields enum pat (candidateIndex B index) field seed code Prod.fst (Sum.elim motion raw) := by
  obtain ⟨C,c,make⟩ := preCable_frames e B enum (fun j => (index j).1) (fun j => (index j).2)
  refine ⟨C,c,?_⟩
  intro d hd Data inst V E w copies seeds home field seed pat Src pins r k code
  obtain ⟨num,ns,_,nr⟩ := make d hd w copies V E home field
  obtain ⟨geo,gs,geoRead⟩ := preBatchPorts_frames enum pat d copies V E w w (candidateIndex B index) field seed code Prod.fst
  let tap : Frame Src (PreInput Candidates Data q (d+2*pat.depth) copies V E w w) := Frame.initial sharedSitePin
  let out := parallelFrame num (geo.subst tap)
  refine ⟨out,?_,?_⟩
  · have size := (Frame.subst_size geo tap).trans (Nat.zero_add geo.size)
    exact (parallelFrame_size num (geo.subst tap)).le.trans (Nat.add_le_add ns (size.le.trans gs))
  · intro P bits input sites active L oldSite slot dummy occ raw y owner present names read pick shift bound total room motion run bin
    let x : Src → Bool := Sum.elim (Sum.elim occ raw) (Sum.elim motion y)
    have left : run ∘ Sum.inl = num.eval x := funext fun j => parallelFrame_eval_inl _ _ _ j
    have ports : tap.eval x = Sum.elim motion raw := by
      funext j
      exact (Frame.initial_eval sharedSitePin x j).trans (by cases j <;> rfl)
    refine ⟨left.symm ▸ nr input active sites L oldSite slot dummy seed pick shift owner occ raw y present
      names read bound total room,?_⟩
    funext j
    exact (parallelFrame_eval_inr num (geo.subst tap) x j).trans ((Frame.subst_eval geo tap x j).trans
      ((congrFun (congrArg geo.eval ports) j).trans (congrFun (geoRead _) j)))

end Shortening.PublicRoundInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseSiteReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The serialized predecessor table supplies the two raw-site obligations
of both the dense site mover and the classifier, even when the physical
depth and the circuit depth are expressed differently. -/
theorem SegmentReady.fields_atLevel {D V E w lev z : ℕ} {S : Finset (HyperbolicHost (Cube D))}
    {Data P : Type*} {bits : P → ℕ} {N : Network D P bits} {site : N.Site ↪ Fin V} {row : N.Edge ↪ Fin E}
    {dummy : Fin E → N.Site} {pos : N.Site → SurfaceHost (Cube D) (lev+1)}
    {field : FieldBit (↥S) (Cube D) (lev+1) → Data} {mask : N.Edge → Bool} {x : Raw Data V E w w → Bool}
    (ready : SegmentReady S N site row dummy pos field mask x) (level : lev+1=z) :
    ∃ valid : ∀ v, relativeAt z (by omega) (levelCast level (pos v)) ∈ S,
      ∀ v j, x (.inr (.inl (site v,fieldAtLevel level field j))) =
        siteAtBits (by omega) (levelCast level (pos v)) (valid v) j := by
  cases level
  exact ⟨ready.valid,ready.payload⟩

variable {D n t m q copies d lev V E k w seeds : ℕ} [NeZero D]
    {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n)) (s : Stage t B.Bin lev child)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)
    (sitesMem : ∀ i v, relative (lev+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1)

private theorem dense_lift (v : s.input.layout.Site) :
    productProjection (lev+2*n+1) ((B.densePublicPlacement child s ω sitesMem hold hchart hproject).oldLift v) =
      (child v.1).site v.2 :=
  (Classical.choose_spec (exists_catalog_site_lifts (lev+2*n) S ((child v.1).site) (sitesMem v.1))).1 v.2

private theorem projLevel {I : Type} {a b : ℕ} (h : a=b) (x : HyperbolicHost I) :
    productProjection b x = levelCast h (productProjection a x) := by cases h; rfl

private theorem seedLevel_tile {D a b : ℕ} {A : Type} (level : a=b) (s : (Cube D → Deck a) × A) (i : Cube D) :
    (seedLevel level s).1 i = deckCast level (s.1 i) := by cases level; rfl

private theorem seedLevel_bin {D a b : ℕ} {A : Type} (level : a=b) (s : (Cube D → Deck a) × A) :
    (seedLevel level s).2 = s.2 := by cases level; rfl

private theorem deckCast_rep {a b : ℕ} (h : a=b) (x : Deck a) : deckCast h x = (x.out : Deck b) := by
  cases h
  exact (QuotientGroup.out_eq' x).symm

set_option maxHeartbeats 1800000 in
/-- The raw site fields of the actual children and their shared selected
motions realize the stable-order placement, including every empty seed and
without constraining the payload of unused site IDs. -/
theorem dense_preFields_reads (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (hd : 1 ≤ d) (level : lev+1 = d+2*n) (home : Fin V → Fin copies) (old : s.input.layout.Site ↪ Fin V)
    (owner : ∀ v, home (old v) = v.1) (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (raw : Raw Data V E k w → Bool)
    (valid : ∀ v : s.input.layout.Site, relativeAt (d+2*n+2*n) (by omega)
      (levelCast (by omega) ((child v.1).site v.2)) ∈ S)
    (payload : ∀ (v : s.input.layout.Site) j, raw (.inr (.inl (old v,field j))) =
      siteAtBits (by omega) (levelCast (by omega) ((child v.1).site v.2)) (valid v) j) :
    let pat := sitePattern (n := n) B
    let physicalSeed := (seedLevel level).trans seed
    let radius := fun t : B.types => t.val.radius
    let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
    let x := Sum.elim (motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) raw
    PlacementReads s.input s.label s.perm enum pat S home s.placed pub old physicalSeed.toEmbedding
      (preFields enum pat (candidateIndex B index) field seed (seedCode radius B.chart n) Prod.fst x) := by
  intro pat physicalSeed radius pub x
  let castSeed := seedLevel (D := D) (A := B.Bin) level
  let oldLevel : lev+2*n+1 = d+2*n+2*n := by omega
  have proj (v : s.input.layout.Site) : productProjection (d+2*n+2*n) (pub.oldLift v) =
      levelCast oldLevel ((child v.1).site v.2) := by
    rw [projLevel oldLevel,dense_lift B child s ω sitesMem hold hchart hproject]
  let code := fun a : (Cube D → Deck (lev+1)) × B.Bin => seedCode radius B.chart n (castSeed a)
  let tile := fun a : (Cube D → Deck (lev+1)) × B.Bin => (castSeed a).1
  have site := preFields_reads enum pat s.input s.label s.perm home s.placed pub old physicalSeed
    (candidateIndex B index) field (fun i => sampledChoice index (ω i)) (fun i j => deckCast level ((ω i).2.2 j))
    code tile raw (by change 0 < d+2*n+2*n; omega)
    (fun v => levelCast oldLevel ((child v.1).site v.2)) valid proj payload
    (fun v => by rw [owner]; exact congrArg (publicMoveCode radius B.chart n) (index.apply_symm_apply _))
    (fun v i => by rw [owner]; exact deckCast_rep level ((ω v.1).2.2 i))
    (fun a => congrArg (Fintype.equivFin _) (seedLevel_bin level a))
    (fun a i => (seedLevel_tile level a i).trans (deckCast_rep level (a.1 i)))
  have eq : preFields enum pat (candidateIndex B index) field physicalSeed code tile x =
      preFields enum pat (candidateIndex B index) field seed (seedCode radius B.chart n) Prod.fst x := by
    funext j
    rcases j with ⟨a,b|b⟩ | ⟨a,b|⟨c,b⟩⟩ | ⟨i,j⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · change seedBits enum pat physicalSeed code tile i j = seedBits enum pat seed (seedCode radius B.chart n) Prod.fst i j
      have selected : castSeed (physicalSeed.symm i) = seed.symm i := castSeed.apply_symm_apply _
      rcases j with b | ⟨i,j⟩
      · change decide (b=seedCode radius B.chart n (castSeed (physicalSeed.symm _))) = _
        rw [selected]; rfl
      · change deckWires _ ((castSeed (physicalSeed.symm _)).1 (enum i)) j = _
        rw [selected]; rfl
  exact eq ▸ site

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- The merged table uses no extra gates for the presence column. -/
theorem occupiedMerge_size
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    (occupiedMerge merge).size = merge.size := by
  simp [occupiedMerge]

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

/-- The merged segment table is precisely the ordinary merger applied to the child tables. -/
theorem occupiedMerge_raw :
    (occupiedMerge merge).eval x ∘ Sum.inr = merge.eval (fun z => x (z.1,.inr z.2)) := by
  funext j
  simp only [Function.comp_apply,occupiedMerge,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval]
  apply congrArg (fun t => merge.eval t j)
  funext z
  exact Frame.initial_eval _ _ _

/-- Reading the presence column at a flat row reads the corresponding child bit. -/
theorem occupiedMerge_flag (i : Fin copies) (r : Fin E) :
    (occupiedMerge merge).eval x (.inl (flat i r)) = x (i,.inl r) := by
  simp only [occupiedMerge,Frame.select_eval,Sum.elim_inl,unflat_flat,Frame.withInput_eval_inl]

/-- The global presence bit holds exactly on the stable names of the parallel layout. -/
theorem occupiedMerge_occupied {Edge : Fin copies → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (present : ∀ i r, x (i,.inl r) = true ↔ r ∈ Set.range (rows i))
    (j : Fin (copies*E)) :
    (occupiedMerge merge).eval x (.inl j) = true ↔ j ∈ Set.range (parallelName rows) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,r) = flat i r from rfl,occupiedMerge_flag,present,parallelName_mem]

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicTraceMotion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Epoch PublicSegments Hecke PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Compile the forward translation bank for all packs, using exactly the
one-hot motion and pullback key emitted by the concentration trace. -/
theorem traceMotion_frames :
    ∃ C e : ℕ, ∀ {D q : ℕ} (enum : Fin q ≃ Cube D) (B : Type) [Fintype B]
      (l m w copies : ℕ),
      ∃ f : Frame (PackTracePins B q l m w copies) (Motion (Fin m) q l copies),
        f.size ≤ 1+copies*(1+q*C*(l+1)^e) ∧
        ∀ (x : PackTracePins B q l m w copies → Bool) (pick : Fin copies → Fin m)
          (pull : Fin copies → Fin q → Deck l),
          (∀ i j, x (.inr (i,.inl j)) = true ↔ j = pick i) →
          (∀ i j, x (.inr (i,.inr j)) = keyWord q l (pull i) j) →
          f.eval x = motionWires enum pick (fun i => (pull i ∘ enum.symm)⁻¹) := by
  obtain ⟨C,e,make⟩ := inverseKey_frames
  refine ⟨C,e,?_⟩
  intro D q enum B inst l m w copies
  let Src := PackTracePins B q l m w copies
  obtain ⟨inv,hs,he⟩ := make q l
  let pins (i : Fin copies) : Frame Src (Fin (keyWidth q l)) :=
    Frame.initial (fun j => .inr (i,.inr j))
  let each (i : Fin copies) := inv.subst (pins i)
  obtain ⟨all,hall,out⟩ := Crossing.exists_parallelFrames
    (out := fun _ : Fin copies => ProductSlots q l) each
  let route : Motion (Fin m) q l copies → Src ⊕ (Σ _ : Fin copies, ProductSlots q l)
    | (i,.inl j) => .inl (.inr (i,.inl j))
    | (i,.inr j) => .inr ⟨i,j⟩
  refine ⟨all.withInput.select route,?_,?_⟩
  · have hsum : all.size ≤ 1+copies*inv.size := by simpa [each,pins] using hall
    exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left copies hs) 1)
  · intro x pick pull flag key
    have hkey (i : Fin copies) : (pins i).eval x = keyWord q l (pull i) := by
      funext j; simpa only [pins,Frame.initial_eval] using key i j
    funext z
    rcases z with ⟨i,j|⟨c,j⟩⟩
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inl,motionWires,Sum.elim_inl]
      exact Bool.eq_iff_iff.mpr ((flag i j).trans decide_eq_true_iff.symm)
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inr,out,each,Frame.subst_eval,hkey,he,
        motionWires,Sum.elim_inr,productWires,Pi.inv_apply,Function.comp_apply,Equiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
/-- The selector indices and forward translations obtained from a physical
concentration witness coincide with the candidate and shifts consumed by
the canonical site pattern. -/
theorem deckSample_motionWires {D q l l' n m copies : ℕ} (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : l=l') (pick : Fin copies → Fin m) (pull : Fin copies → Fin q → Deck l) :
    let ω := fun i => deckSample enum index (pick i,pull i)
    motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j)) =
      motionWires enum pick (fun i j => deckCast level ((pull i ∘ enum.symm)⁻¹ j)) := by
  cases level
  dsimp only
  have h (i : Fin copies) : sampledChoice index (deckSample enum index (pick i,pull i)) = pick i :=
    index.symm_apply_apply (pick i)
  simp_rw [h]
  rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPackFrontWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X S R Y Z : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Y] [Fintype Z]

/-- The front-end gate list contains exactly one copy of each stage. -/
theorem frontWires_size (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    (frontWires merge classify motion).size = merge.size + (classify.size+motion.size) := by
  simp [frontWires]

/-- Saving rows and the independent occupied bits preserves every merged
field and feeds the literal classification to the literal motion selector. -/
theorem frontWires_eval (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z)
    (x : X → Bool) :
    let saved := merge.eval x
    let y := classify.eval (saved ∘ Sum.inr)
    (frontWires merge classify motion).eval x = Sum.elim saved (Sum.elim (motion.eval y) y) := by
  intro saved y
  let classRead := (classify.subst (Frame.initial (Sum.inr : R → S ⊕ R))).withInput
  have hread : (Frame.initial (Sum.inr : R → S ⊕ R)).eval saved = saved ∘ Sum.inr := funext fun _ => by simp
  have cls : classRead.eval saved = Sum.elim saved y := by
    funext v
    cases v <;> simp [classRead,y,hread]
  let moved := (motion.subst (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y))).withInput
  have hin : (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  have mo : moved.eval (Sum.elim saved y) = Sum.elim (Sum.elim saved y) (motion.eval y) := by
    funext v
    cases v <;> simp [moved,hin]
  funext v
  simp only [frontWires,Frame.subst_eval,Frame.select_eval]
  change moved.eval (classRead.eval saved)
    ((Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) v) = _
  rw [cls,mo]
  rcases v with v | (v|v) <;> rfl

variable {D n d k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type*}

private theorem cast_ne {I : Type} {a b : ℕ} (h : a=b) (x y : SurfaceHost I a) :
    levelCast h x ≠ levelCast h y ↔ x ≠ y := by cases h; rfl

/-- Classifying the positive part after reindexing the depth selects exactly
the positive-length charged cables of the physical child. -/
theorem positiveMask_childSites (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)) :
    positiveMask (fun i => (child i).pack) (childSites child) (fun i => (child i).charged) =
      fun i => (child i).active := by
  funext i a
  simp only [positiveMask,childSites,PlacedPack.active,cast_ne]

/-- Ownership of each occupied row is read from the corresponding physical
rectangle of the merged directory. -/
theorem parallelName_owner {k E : ℕ} {Edge : Fin k → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (a : Σ i, Edge i) : (finProdFinEquiv.symm (parallelName rows a)).1 = a.1 := by
  exact congrArg Prod.fst (unflat_flat a.1 (rows a.1 a.2))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPackFrontRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n d k V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {Data : Type*} [Fintype Data] {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))

/-- A segment reader applied to the saved parallel layout produces a single
set of labels for the actual positive child cables at the motion domain.
Transporting the level changes neither cable charge nor measured distance. -/
theorem frontChildRead (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V)
    (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    (raw : Raw Data (k*V) (k*E) w w → Bool)
    (ready : SegmentReady S (parallelPacks fun i => (child i).pack).layout (parallelName sites)
      (parallelName rows) (parallelDummy dummy) (fun v => (child v.1).site v.2) field
      (fun a => (child a.1).charged a.2) raw)
    (short : ∀ i a, (child i).charged a = true →
      dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h)
    (reader : Frame (Raw Data (k*V) (k*E) w w) (Classified Data (↥B.types) (k*V) (k*E) w w))
    (recovers : Reconstructs.{_,u} B (factorEnum D) (by omega)
      (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field) reader) :
    ∃ L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child),
      PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
        (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L (parallelName rows) (reader.eval raw) := by
  let level := Nat.add_right_comm d (2*n) 1
  obtain ⟨valid,fieldRead⟩ := ready.fields_atLevel level
  have hdist (i a) (ha : (child i).charged a = true) :
      dist (childSites child i ((child i).pack.layout.src a)) (childSites child i ((child i).pack.layout.dst a)) ≤ 2*h := by
    rw [childSites,childSites,levelCast_dist]
    exact short i a ha
  have out := recovers (fun i => (child i).pack) (childSites child) (fun i v => valid ⟨i,v⟩)
    (fun i => (child i).charged) (parallelName sites) (parallelName rows) (parallelDummy dummy)
    raw ready.names fieldRead ready.charge hdist
  rw [positiveMask_childSites child] at out
  exact out

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCalibratedPhysicalWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The actual cable histogram and the same selector that realizes the calibrated
constant compose with one tile-volume factor per child. The physical trace
decodes the bits of this composite on each admissible classified input. -/
theorem classifiedTraceAtWidth_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P A p C e : ℕ, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0 < d) (_ : 1 ≤ r) (_ : d+1 = r+2*n) (hk : 0 < k)
      {Data : Type*} [Fintype Data] (sites rows nameWidth H w : ℕ) (home : Fin rows → Fin k)
      (field : FieldBit (↥S) (Cube D) (d+1+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w →
      ∃ (table : Frame (Classified Data (↥B.types) sites rows nameWidth w) (B.SelectionTables n (d+1) w k))
        (selector : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k)),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          (selector.subst table).size ≤ 1+(rows+k*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p +
            (1+k*(vol*C*(d+1+w+1)^e))) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          ∀ (slot : (parallelPacks (fun i => (child i).pack)).layout.Edge ↪ Fin rows) (_ : ∀ a, home (slot a) = a.1)
            (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
            PhysicalReads B (factorEnum D) (by omega) field (fun i => (child i).pack) (fun i => (child i).active)
              (childSites child) L slot x →
            (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
            B.PhysicalTrace child L selector (table.eval x) hk N ∧
              (selector.subst table).eval x = selector.eval (table.eval x) := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B (factorEnum D) (candidateEnum D n)
  obtain ⟨P,C,e,hP,make⟩ := compiled
  refine ⟨P,A,p,C,e,hP,?_⟩
  intro d r k hd hr level hk Data instData sites rows nameWidth H w home field vol den hH width
  obtain ⟨table,hs,reads⟩ := tables r (d+1) hr level w k sites rows nameWidth home field
  obtain ⟨selector,ht,run⟩ := make d k w hd hk den
  refine ⟨table,selector,?_,?_⟩
  · intro T hrows hw
    rw [Frame.subst_size]
    exact Nat.add_le_add (hs T hrows hw) ht
  · intro Port bits K child L midpoint slot owner x input cap
    obtain ⟨hz,hcount⟩ := reads (fun i => (child i).pack) (fun i => (child i).active) (childSites child)
      L slot owner x input H hH cap
    exact ⟨run child L midpoint (table.eval x) H hz hcount width,funext (Frame.subst_eval selector table x)⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectorWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseReceiptKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins PublicSegments PublicRelative Packing DirectoryCircuit PublicDirectory
open BankCircuit VPVNP.VerifierNetwork ParseBatchSort BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Reindexing the physical operands along a wire inclusion preserves every
numeric, presence and padding assertion. -/
theorem ready_map {D m M V seeds k w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ τ : Type*} {A : Type} {P : Type*} {bits : P → ℕ}
    (f : σ → τ) (p : PublicPopulation.Pins (Fin M) σ k w) (c : Columns σ M D w)
    (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (N : Pack D P bits K)
    (bin : N.layout.Edge → Option A) (orient : N.layout.Edge → Bool)
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin M)
    (dummy : Fin (edgeCapacity e M seeds) → SiteShape e (densePack N slot) A)
    (x : τ → Bool) (h : Ready e p c code seed N bin orient old slot dummy (x ∘ f)) :
    Ready e (mapPins f p) (mapColumns f c) code seed N bin orient old slot dummy x :=
  ⟨⟨h.population.active,h.population.absent,h.population.address,h.population.width⟩,
    h.room,h.widths,h.occupied,h.orientation,h.endpoints,h.padding⟩

/-- Appending the guesses uses the very same gates. -/
theorem withWords_size {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : (withWords (W := W) f).size = f.size := by simp [withWords]

/-- Exact input interpretation of the checked dense successor. -/
theorem withWords_eval {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) (x : X → Bool) (word : W → Bool) :
    (withWords f).eval (Sum.elim x word) = Sum.elim (f.eval x) word := by
  funext j
  rcases j with j | j
  · simp only [withWords,parallelFrame_eval_inl,Frame.subst_eval,Sum.elim_inl]
    congr 1
    funext i
    simp
  · simp [withWords]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- The shared numeric and geometric preparation is used exactly once before
checking the count guesses and saving the occupied successor rows. -/
theorem prepared_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies V M seeds k w : ℕ), 1 ≤ d → (hl : lev+1=d+2*pat.depth) →
      let A := (Cube D → Deck (lev+1)) × B
      let Geo := BatchPorts q pat S d copies V seeds
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∀ {X Table : Type} [Fintype X] [Fintype Table] (pre : Frame X (Table ⊕ Geo))
        (p : PublicPopulation.Pins (Fin M) Table k w) (col : Columns Table M D w)
        (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (perm : Fin D → Equiv.Perm A)
        (home : Fin V → Fin copies),
        seeds ≤ 2^w → siteCapacity e V seeds ≤ 2^w → edgeCapacity e M seeds ≤ 2^w →
        let route : Table → (Table ⊕ Geo) ⊕ Words A e.count w := Sum.inl ∘ Sum.inl
        ∃ f : Frame (X ⊕ Words A e.count w) ((Fin (edgeCapacity e M seeds) ⊕
            Raw Data (siteCapacity e V seeds) (edgeCapacity e M seeds) w w) ⊕ Unit),
          f.size ≤ pre.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
            (PublicPopulation.offsets (mapPins route p)).size (PublicPopulation.frame (mapPins route p) code).size +
            ((1+siteCapacity e V seeds)*G*(d+1)^H + (PublicEndpoints.Successor.cost e M seeds w+3*edgeCapacity e M seeds)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
            (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option A)
            (pos : (raw child).layout.Edge → Bool)
            (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
              perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
            let s : Stage m B lev child := ⟨M,slot,bin,perm,pos,g⟩
            ∀ (old : (raw child).layout.Site ↪ Fin V) (dummy : Fin (edgeCapacity e M seeds) → SiteShape e s.input A)
              (x : X → Bool) (z : Words A e.count w → Bool),
              Ready e p col code seed (raw child) bin pos old slot dummy (pre.eval x ∘ Sum.inl) →
              let y := f.eval (Sum.elim x z)
              (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
              ∀ (pub : PublicPlacement pat S s.input s.label s.perm lev s.placed),
                PlacementReads s.input s.label s.perm enum pat S home s.placed pub old seed.toEmbedding (pre.eval x ∘ Sum.inr) →
                ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
                  (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                    (segmentField enum (pat.nextSites e S) hl) (y ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := reconstruct_saved enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P instB bits d lev prior copies V M seeds k w hd hl A Geo Data X Table instX instTable pre
    p col code seed perm home hn hv he route
  let full := (Table ⊕ Geo) ⊕ Words A e.count w
  let geo : Frame full Geo := Frame.initial (Sum.inl ∘ Sum.inr)
  let word := fun (a : A) (t : Fin e.count) (j : Fin w) => (Sum.inr (a,t,j) : full)
  obtain ⟨check,hs,out⟩ := make d lev prior copies V M seeds k w hd hl (mapPins route p) (mapColumns route col)
    code seed perm word home geo hn hv he
  let f := check.subst (withWords pre)
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,withWords_size]
    simp only [geo,Frame.initial_size,zero_add] at hs
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hs pre.size
  intro child slot bin pos g s old dummy x z ready y
  let b : full → Bool := Sum.elim (pre.eval x) z
  have right : geo.eval b = pre.eval x ∘ Sum.inr := by funext j; simp [geo,b]
  have yread : y = check.eval b := by funext j; rw [show y j=f.eval (Sum.elim x z) j from rfl,Frame.subst_eval,withWords_eval]
  have rr := ready_map e route p col code seed (raw child) bin pos old slot dummy b ready
  obtain ⟨flag,next⟩ := out child slot bin pos g old dummy b rr
  rw [yread]
  refine ⟨flag,?_⟩
  intro pub hgeo hist vals
  rw [← right] at hgeo
  exact next pub hgeo hist vals

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseReceiptTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog PreparedBins
open PublicSegments PublicRelative PackMotions Packing Hecke PublicPopulation PublicDirectory DirectoryCircuit StaticRows
open scoped Classical BorderVNP.Epoch.Cube

/-- Reading a classified table at an equal depth preserves its chosen lifts and kinds. -/
theorem physical_atLevel {D q copies V E k w a b : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) a → Data) (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a) (L : Labels B input active sites)
    (slot : (parallelPacks input).layout.Edge ↪ Fin E) (x : Classified Data (↥B.types) V E k w → Bool)
    (ha : 0<a) (level : a=b) (read : PhysicalReads B enum ha field input active sites L slot x) :
    PhysicalReads B enum (by omega) (fieldAtLevel level field) input active (fun i v => levelCast level (sites i v))
      (Labels.transport B L level) slot x := by
  cases level
  exact read

/-- Two rewritings of the integer depth compose to one direct rewiring. -/
theorem fieldAtLevel_trans {Site I Data : Type*} {a b c : ℕ} (ab : a=b) (bc : b=c)
    (field : FieldBit Site I a → Data) : fieldAtLevel bc (fieldAtLevel ab field) = fieldAtLevel (ab.trans bc) field := by
  cases ab; cases bc; rfl

/-- Cast the classified data of the actual child packs into the stage's input
level expression without changing any semantic cable tag or stable row. -/
theorem child_reads_atLevel {D q n lev d copies V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (slot : (parallelPacks fun i => (child i).pack).layout.Edge ↪ Fin E)
    (y : Classified Data (↥B.types) V E w w → Bool)
    (hd : 1 ≤ d) (level : lev+1=d+2*n)
    (read : PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field)
      (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L slot y) :
    let hl := congrArg (·+2*n) level
    PhysicalReads B enum (by omega) (fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field)
      (fun i => (child i).pack) (fun i => (child i).active) (fun i v => levelCast hl (childSites child i v))
      (Labels.transport B L hl) slot y := by
  intro hl
  have h := physical_atLevel B enum _ _ _ _ L slot y (by omega) hl read
  rw [fieldAtLevel_trans] at h
  exact h

/-- Reindexing every absolute seed by its equal quotient depth preserves the
numeric population, the physical code, and the padding source pointer. -/
theorem ready_atLevel {D m V E seeds k w a b : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ T P : Type} {bits : P → ℕ} (level : a=b) (p : Pins (Fin E) σ k w) (col : Columns σ E D w)
    (code : ((Cube D → Deck b) × T) ↪ Fin (2^k)) (seed : ((Cube D → Deck b) × T) ≃ Fin seeds)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option ((Cube D → Deck a) × T))
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin E) (dummy : Fin E → N.layout.Site)
    (x : σ → Bool) (r : Ready e p col code seed N (fun z => (bin z).map (seedLevel level))
      (fun _ => true) old slot (nextDummy e N slot dummy seed) x) :
    Ready e p col ((seedLevel level).toEmbedding.trans code) ((seedLevel level).trans seed) N bin
      (fun _ => true) old slot (nextDummy e N slot dummy ((seedLevel level).trans seed)) x := by
  cases level
  simpa [seedLevel] using r

/-- The moved-bin computation at the numerical level sends every genuine
physical tag through the same finite seed equivalence. -/
theorem tags_atLevel {D copies a b n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : a=b) {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (a+2*n))
    (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) a n) :
    let L' := Labels.transport B L (congrArg (·+2*n) level)
    let pick := fun i => sampledChoice index (ω i)
    jointBin input (B.tag (d := b) input active L'.kind L'.lift)
      (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast level ((ω i).2.2 j))) =
      fun z => ((jointBin input (B.tag (d := a) input active L.kind L.lift) ω) z).map (seedLevel level) := by
  cases level
  intro L' pick
  have h : (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast rfl ((ω i).2.2 j))) = ω := by
    funext i
    rw [show index (pick i) = ((ω i).1,(ω i).2.1) from index.apply_symm_apply _]
    rfl
  rw [h]
  funext z
  change (jointBin input (B.tag input active L.kind L.lift) ω z) =
    (jointBin input (B.tag input active L.kind L.lift) ω z).map _
  cases jointBin input (B.tag input active L.kind L.lift) ω z <;> rfl

end Shortening.PublicDenseReceipt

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

/-- The table of a physical site or cable reports the correct owning copy. -/
theorem copyOf_parallelName {k v : ℕ} {T : Fin k → Type*} (id : ∀ i, T i ↪ Fin v) (z : Σ i, T i) :
    copyOf (parallelName id z) = z.1 := congrArg Prod.fst (unflat_flat z.1 _)

private theorem retainedTable_size {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    (retainedTable pre check).size = pre.size+check.size := by
  simp only [retainedTable,Frame.subst_size,withWords_size,Frame.select_size,Frame.withInput_size]

private theorem retainedTable_eval {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out)
    (x : X → Bool) (z : Word → Bool) :
    (retainedTable pre check).eval (Sum.elim x z) =
      Sum.elim (pre.eval x ∘ Sum.inl) (check.eval (Sum.elim (pre.eval x) z)) := by
  funext i; cases i <;> simp [retainedTable,withWords_eval]

variable {Data : Type} [Fintype Data]

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_table_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ pf : Frame (Shared B Data d n copies V E w) (NumericTable B Data d n copies V E w),
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w),
          pf.size ≤ f.size ∧ (∀ x z, f.eval (Sum.elim x z) ∘ Sum.inl = pf.eval x) ∧ (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendTableReads B e P bits level field seed f := by
  let enum := factorEnum D
  let index := candidateEnum D n
  let pat := sitePattern (n := n) B
  obtain ⟨C,p,prepare⟩ := ready_from_classified_frames e B enum index
  obtain ⟨U,a,U',a',G,b,compile⟩ := prepared_frames e enum pat S hm
  obtain ⟨F,s,budget⟩ := round_cost_polylog e U a U' a' G b
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let physSeed := (seedLevel level).trans seed
  let code := (seedLevel level).toEmbedding.trans (addressCode enum (binCode B.Bin))
  let radius := fun t : B.types => t.val.radius
  let perm := CanonicalPlacement.perm (T := Cube D → Deck (lev+1)) radius B.chart
  let k := Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)
  let pins := jointPins (V := copies*V) (k := w) (w := w) B enum (copyOf (k := copies) (v := E)) deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  let src := Shared B Data d n copies V E w
  let table := Table src (copies*E) k
  let num : Pins (Fin (copies*E)) table k w := populationPins (Sum.inr ∘ pins.live) oldField
  let col : Columns table (copies*E) D w := columns occupied oldField
  obtain ⟨pre,preSize,preOut⟩ := prepare d hd Data (copies*V) (copies*E) w copies seeds copyOf deep seed
  let geo := BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds
  let identity := Frame.initial (id : table ⊕ geo → table ⊕ geo)
  obtain ⟨check,size,correct⟩ := compile (B := B.Bin) (P := P) (bits := bits) d lev (lev+2*n) copies
    (copies*V) (copies*E) seeds k w hd level identity num col code physSeed perm copyOf hn hs he
  let f := retainedTable pre check
  let pf := pre.select Sum.inl
  refine ⟨pf,f,?_,?_,?_,?_⟩
  · exact (Frame.select_size pre Sum.inl).le.trans ((Nat.le_add_right _ _).trans_eq (retainedTable_size pre check).symm)
  · intro x z
    funext j
    exact (congrFun (retainedTable_eval pre check x z) (.inl j)).trans (Frame.select_eval pre Sum.inl x j).symm
  · intro l hdl words guesses
    have card : Fintype.card (Seed B lev) = seeds := (Fintype.card_congr physSeed).trans (Fintype.card_fin seeds)
    let route : table → (table ⊕ BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds) ⊕
        Words (Seed B lev) e.count w := Sum.inl ∘ Sum.inl
    have part := budget (copies*E) (copies*V) k w d l (mapPins route num) code (by omega) hdl (by rwa [card]) guesses
    rw [card] at part
    have ca : Fintype.card ((Cube D → Deck (lev+1)) × B.Bin) = seeds := card
    rw [ca] at size
    simp only [identity,Frame.initial_size,zero_add] at size
    have hsize := Nat.add_le_add preSize (size.trans (by simpa only [Nat.add_assoc] using part))
    exact (retainedTable_size pre check).le.trans (by simpa only [Nat.add_assoc] using hsize)
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read bound total room g hold hchart hproj stage z output y
  let L' := Labels.transport B L (congrArg (·+2*n) level)
  obtain ⟨numeric,geo⟩ := preOut (fun i => (child i).pack) (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v))
    (fun i => (child i).active) L' old slot hole occ oldRaw cls (copyOf_parallelName row) present ready.names
    (child_reads_atLevel B enum field child L slot cls hd level read) pick shift bound total room
  have tags := tags_atLevel B index level (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L ω
  change Ready e num col (addressCode enum (binCode B.Bin)) seed (raw child) _ _ old slot _ (pre.eval x ∘ Sum.inl) at numeric
  have hh : jointTags B (fun j => (index j).1) (fun j => (index j).2) (fun i => (child i).pack) (fun i => (child i).active)
      (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v)) L' pick shift =
      fun c => (B.publicBin child L ω c).map (seedLevel level) := tags
  rw (config := {transparency := .all}) [hh] at numeric
  have phys := ready_atLevel e level num col (addressCode enum (binCode B.Bin)) seed (raw child)
    (B.publicBin child L ω) old slot hole (pre.eval x ∘ Sum.inl) numeric
  let mem := fun i v => ready.valid ⟨i,v⟩
  let pub := B.densePublicPlacement child stage ω mem hold hchart hproj
  obtain ⟨valid,payload⟩ := ready.fields_atLevel (show lev+2*n+1=d+2*n+2*n by omega)
  have siteRead := dense_preFields_reads B child stage ω mem hold hchart hproj enum index hd level copyOf old
    (copyOf_parallelName site) seed deep oldRaw valid payload
  have gread : PlacementReads stage.input stage.label stage.perm enum pat S copyOf stage.placed pub old
      physical.toEmbedding (pre.eval x ∘ Sum.inr) := geo ▸ siteRead
  have pass : identity.eval (pre.eval x) = pre.eval x := funext (Frame.initial_eval id _)
  have checked := correct child slot (B.publicBin child L ω) (fun _ => true) g old nextHole (pre.eval x) z
  rw [pass] at checked
  have ⟨flag,next⟩ := checked phys
  have actual := retainedTable_eval pre check x z
  have left : output ∘ Sum.inl = pre.eval x ∘ Sum.inl := congrArg (· ∘ Sum.inl) actual
  have right : y = check.eval (Sum.elim (pre.eval x) z) := congrArg (· ∘ Sum.inr) actual
  rw [left,right]
  exact ⟨phys,flag,next pub gread⟩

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

private theorem forwardAt_size {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : (forwardAt level f).size = f.size := by cases level; rfl

private theorem forwardAt_eval {X M : Type*} [Fintype X] [Fintype M] [DecidableEq M]
    {q a b k : ℕ} (enum : Fin q ≃ Cube D) (level : a=b) (f : Frame X (Motion M q a k)) (x : X → Bool)
    (pick : Fin k → M) (shift : Fin k → Cube D → Deck a) (he : f.eval x = motionWires enum pick shift) :
    (forwardAt level f).eval x = motionWires enum pick (fun i j => deckCast level (shift i j)) := by
  cases level
  exact he

/-- A complete selected physical front end for a node of the public combining
tree. All cutoffs and cost coefficients precede the depth, fan-in, table shape
and valuation. Every real cable and the same selected geometric motion feed
both the successor site table and the cut-directory stage. -/
theorem selectedFront_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P cut : ℕ, ∃ cost : FrontCosts, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0<d) (_ : 1≤r) (level : d+1=r+2*n)
      (hk : 0<k) (_ : cut ≤ d+1+2*n) {Data : Type*} [Fintype Data] (V E H w : ℕ)
      (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w → k*V ≤ 2^w →
      ∃ f : Frame (Fin k × (Fin E ⊕ Raw Data V E w w))
        (Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w),
        (∀ T, k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ cost.bound k V E w (Fintype.card Data) (Fintype.card B.types) (Fintype.card (Cube D)) (d+1) n vol T) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
          (dummy : ∀ i, Fin E → (child i).pack.layout.Site) (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
          (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (rows i)) →
          (∀ i, SegmentReady S (child i).pack.layout (sites i) (rows i) (dummy i) (child i).site field
            (child i).charged (fun j => x (i,.inr j))) →
          (∀ i a, (child i).charged a = true →
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h) →
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
          SelectedFrontReads B level hk field child sites rows dummy (f.eval x) N := by
  obtain ⟨cut,R,t,reconstruct⟩ := reconstruct_frames B (factorEnum D)
  obtain ⟨P,A,p,C,e,hP,select⟩ := classifiedTraceAtWidth_frames B compiled
  obtain ⟨F,b,forward⟩ := traceMotion_frames
  let cost : FrontCosts := ⟨R,t,A,p,C,e,F,b⟩
  refine ⟨P,cut,cost,hP,?_⟩
  intro d r k hd hr level hk hc Data instData V E H w field vol den room fits hV
  let deep := fieldAtLevel (Nat.add_right_comm d (2*n) 1) field
  let home := fun j : Fin (k*E) => (finProdFinEquiv.symm j).1
  obtain ⟨merge,hm,hmerge⟩ := merge_frames Data k V E w
  obtain ⟨reader,hrd,read⟩ := reconstruct (d+1+2*n) (by omega) hc Data (k*V) (k*E) w w hV deep
  obtain ⟨table,selector,hsel,run⟩ := select d r k hd hr level hk (k*V) (k*E) w H w home deep den room fits
  obtain ⟨inverse,hinv,inv⟩ := forward (factorEnum D) B.Bin (d+1) _ w k
  let choose := selector.subst table
  let move := forwardAt level (inverse.subst choose)
  let f := frontWires (occupiedMerge merge) reader move
  refine ⟨f,?_,?_⟩
  · intro T he hw
    simp only [f,frontWires_size,occupiedMerge_size,move,forwardAt_size,Frame.subst_size]
    exact Nat.add_le_add hm (Nat.add_le_add hrd (Nat.add_le_add (hsel T he hw) hinv))
  · intro Port bits K child sites rows dummy x occupied children short midpoint cap
    let saved := (occupiedMerge merge).eval x
    let occ := saved ∘ Sum.inl
    let raw := saved ∘ Sum.inr
    have hraw : raw = merge.eval (fun z => x (z.1,.inr z.2)) := occupiedMerge_raw merge x
    have ready := merge_ready (fun i => (child i).pack) sites rows dummy (fun i => (child i).site)
      field (fun i => (child i).charged) (fun i j => x (i,.inr j)) children hV hmerge
    rw [← hraw] at ready
    obtain ⟨L,physical⟩ := frontChildRead B child sites rows dummy field raw ready short reader read
    let cls := reader.eval raw
    obtain ⟨⟨pick,pull,flags,keys,_,dev⟩,wire⟩ := run child L midpoint (parallelName rows)
      (parallelName_owner rows) cls physical cap
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (pick i,pull i)
    have output : (inverse.subst choose).eval cls =
        motionWires (factorEnum D) pick (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) := by
      rw [funext (Frame.subst_eval inverse choose cls),wire]
      exact inv _ pick pull flags keys
    have moved := forwardAt_eval (factorEnum D) level (inverse.subst choose) cls pick
      (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) output
    rw [← deckSample_motionWires (factorEnum D) (candidateEnum D n) level pick pull] at moved
    refine ⟨occ,raw,cls,L,ω,occupiedMerge_occupied merge x rows occupied,ready,physical,dev,?_⟩
    have savedBits : saved = Sum.elim occ raw := funext fun j => by cases j <;> rfl
    apply (frontWires_eval (occupiedMerge merge) reader move x).trans
    rw [← savedBits]
    exact congrArg (fun z => Sum.elim saved (Sum.elim z cls)) moved

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectedFrontCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative.FrontCosts

private theorem lane_term {X R Y W e p : ℕ} (a : ℕ) (hx : X ≤ R) (hy : Y ≤ W) (hW : 1 ≤ W) (hp : p ≤ e) :
    X*a*Y^p ≤ (R*W^e)*a := by
  calc
    _ ≤ R*a*W^e := Nat.mul_le_mul (Nat.mul_le_mul_right a hx)
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hW hp))
    _ = _ := by ac_rfl

private theorem bound_width (a : FrontCosts) (k V E w data kinds q l n vol T W : ℕ)
    (hw : w+1 ≤ W) (hs : Nat.clog 2 (k*V+2*(k*E))+w+data+1 ≤ W)
    (hr : l+2*n+1 ≤ W) (ht : Nat.clog 2 (T+vol+2)+1 ≤ W) (hsel : l+w+1 ≤ W) :
    let R := k*V+2*(k*E)+k*(vol+1)+1
    let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
    a.bound k V E w data kinds q l n vol T ≤
      (R*W^e)*(909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse) := by
  intro R e
  let U := R*W^e
  have he : 1 ≤ W := by omega
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hrow : k*E ≤ R := by dsimp [R]; omega
  have hsite : k*V+2*(k*E)+1 ≤ R := by dsimp [R]; omega
  have hh : k*E+k*(vol+1) ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hv : k*vol ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have c₂ := lane_term 600 hrow hw he (show 2 ≤ e by dsimp [e]; omega)
  have c₃ := lane_term 300 hsite hs he (show 3 ≤ e by dsimp [e]; omega)
  have cR := lane_term a.reader hrow hr he (show a.readerDegree ≤ e by dsimp [e]; omega)
  have cH := lane_term a.histogram hh ht he (show a.histogramDegree ≤ e by dsimp [e]; omega)
  have cS := lane_term a.selector hv hsel he (show a.selectorDegree ≤ e by dsimp [e]; omega)
  have cI := lane_term (q*a.inverse) hk ((by omega : l+1 ≤ l+2*n+1).trans hr) he
    (show a.inverseDegree ≤ e by dsimp [e]; omega)
  have cK := Nat.mul_le_mul_right (2*kinds+3) (hrow.trans hU)
  have h1 := hR.trans hU
  have hfan := hk.trans hU
  change a.bound k V E w data kinds q l n vol T ≤ U*_
  dsimp only [bound]
  change _ ≤ U*_ at c₂ c₃ cR cH cS cI cK
  nlinarith only [c₂,c₃,cR,cH,cS,cI,cK,h1,hfan]

/-- One copy of each merged site/cable and one tile-volume per child,
multiplied by a polynomial in the bit length of the expanded size. The
coefficients precede the tree fan-in, cover depth and row capacities. -/
theorem bound_le (a : FrontCosts) (kinds q n G g : ℕ) :
    ∃ A p : ℕ, ∀ (k V E w data l vol T : ℕ), k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
      l ≤ Nat.clog 2 vol+2 → data ≤ G*(l+2*n+1)^g →
      a.bound k V E w data kinds q l n vol T ≤
        (k*V+2*(k*E)+k*(vol+1)+1)*A*(Nat.clog 2 (T+vol+2)+1)^p := by
  let M := G*(3+2*n)^g+2*n+8
  let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
  let C := 909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse
  refine ⟨M^e*C,(g+1)*e,?_⟩
  intro k V E w data l vol T sites rows width depth payload
  let L := Nat.clog 2 (T+vol+2)+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have power : L ≤ L^(g+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (by omega : 1 ≤ g+1)
  have hword : w ≤ L := width.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hsort : Nat.clog 2 (k*V+2*(k*E)) ≤ L+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have padded : k*V+2*(k*E) ≤ (T+vol+2)*2^2 := by omega
    exact padded.trans (Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide) (T+vol+2)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  have logvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdep : l ≤ 3*L := by dsimp [L]; omega
  have hn := Nat.le_mul_of_pos_right (2*n) hL
  have hdeep : l+2*n+1 ≤ (3+2*n)*L := by
    dsimp [L] at hL hdep hn ⊢
    rw [Nat.add_mul]
    omega
  have hd : data ≤ (G*(3+2*n)^g)*L^(g+1) := calc
    _ ≤ G*((3+2*n)*L)^g := payload.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeep _))
    _ = (G*(3+2*n)^g)*L^g := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (Nat.le_succ _))
  let W := M*L^(g+1)
  have hW : (G*(3+2*n)^g)*L^(g+1) + 2*n*L^(g+1) + 8*L^(g+1) = W := by simp [W,M,Nat.add_mul]
  have hn' := Nat.le_mul_of_pos_right (2*n) (hL.trans power)
  have h := bound_width a k V E w data kinds q l n vol T W (by omega) (by omega)
    (by omega) (by change L ≤ W; omega) (by omega)
  refine h.trans_eq ?_
  change (_*(M*L^(g+1))^e)*C = _*(M^e*C)*L^((g+1)*e)
  rw [mul_pow,← pow_mul]
  ring

end Shortening.PublicRelative.FrontCosts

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

omit [NeZero D] [Field K] in
private theorem parallel_width {copies prior W : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin copies → PlacedPack D P bits K (Cube D) prior) (cap : ∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) :
    (∑ c, (raw child).layout.width c) ≤ copies*W := by
  change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
  rw [Fintype.sum_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedOperands_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w,
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            OperandNodeReads src O level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,hP,select⟩ := selectedFront_frames src.bins src.compiled
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames src.bins e hm src.word
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨front,fs,fr⟩ := select lev d copies (src.floor_pos.trans_le hd) hr level hk hc V E W w field den fit run fitV
  obtain ⟨pf,back,pfs,exposes,bs,br⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hr level Data field seed hn hs he
  let O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w :=
    ⟨NumericTable src.bins Data d src.word copies V E w,inferInstance,numericWidth src.bins d src.word,
      pf.subst front,numericPins src.bins d src.word copies V E w level field,numericColumns src.bins Data d src.word copies V E w,
      numericCode src.bins level,CanonicalPlacement.perm (fun t : src.bins.types => t.val.radius) src.bins.chart⟩
  let node := (back.subst (withWords front)).select Sum.inr
  refine ⟨O,node,?_,?_,?_,?_⟩
  · change numericWidth src.bins d src.word = operandBits D src.bins.Bin lev
    unfold numericWidth operandBits
    rw [level]
  · change (pf.subst front).size ≤ node.size
    simpa only [node,Frame.select_size,Frame.subst_size,withWords_size] using Nat.add_le_add_left pfs front.size
  · intro T l hE hW hD hL hG
    rw [show node.size=front.size+back.size by simp [node,withWords_size]]
    exact Nat.add_le_add (fs T hE hW) (bs l hD hL hG)
  intro child site row dummy x good present ready cap
  obtain ⟨occ,old,cls,L,ω,occTrue,saved,labels,dev,sampled⟩ :=
    fr child site row dummy x present ready (fun i => (good i).short) (fun i => (good i).midpoint) cap
  obtain ⟨stage,⟨receipt⟩⟩ := src.run_selected lev hd hk child good L ω (parallelName row) dev
  let trace := receipt.trace
  have certified (z : Words (Seed src.bins lev) e.count w → Bool) := br child site row dummy occ old cls L ω occTrue saved labels (copies*W) (parallel_width child cap)
    wfits trace.geometry trace.moved trace.chart trace.project z
  refine ⟨L,ω,trace.geometry,dev,⟨trace.realizes ▸ receipt⟩,⟨rfl,nextDummy e (raw child) (parallelName row) (parallelDummy dummy) ((seedLevel level).trans seed),?_⟩,?_⟩
  · have z0 := fun _ : Words (Seed src.bins lev) e.count w => false
    have old := (certified z0).1
    rw [exposes] at old
    change Ready e _ _ _ _ _ _ _ _ _ _ ((pf.subst front).eval x)
    have join : (pf.subst front).eval x = pf.eval (front.eval x) := funext fun j => Frame.subst_eval pf front x j
    rw [join,sampled]
    exact old
  · intro z
    have hx : node.eval (Sum.elim x z) = back.eval (Sum.elim (front.eval x) z) ∘ Sum.inr := by
      funext j
      simp only [node,Frame.select_eval,Frame.subst_eval,withWords_eval,Function.comp_apply]
    rw [hx,sampled]
    exact (certified z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

omit [Field K] in
/-- Uniform room for the matched-size words at any installed physical step,
derived from the true expanded cable widths of its input children. -/
theorem room_of_total {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (hm : 0 < m) (W : ℕ) (widths : ∀ i, (∑ z, (child i).pack.layout.width z) ≤ W)
    (fits : k*W < 2^w) : ∀ a, stage.matched a < 2^w := by
  have total : (∑ c, (Normalized.raw child).layout.width c) ≤ k*W := by
    change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
    rw [Fintype.sum_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => widths i)
  intro a
  rw [Stage.matched_eq]
  apply (blocks_le_donor _ _ _ hm a).trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (total.trans_lt fits)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SelectedNodeCost

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Shortening Catalog StaticRows
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork PublicDenseReceipt
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

private theorem lane {r R L p e x b : ℕ} (c : ℕ) (hr : r ≤ R) (hL : 1 ≤ L)
    (hx : x ≤ b*L) (hp : p ≤ e) :
    r*c*x^p ≤ (R*L^e)*(c*b^p) := by
  calc
    _ ≤ R*c*(b*L)^p := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) (Nat.pow_le_pow_left hx _)
    _ = (R*L^p)*(c*b^p) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hp))

/-- The front-end bound and the actual directory callback yield one joint
budget, including the tree conjunction cost and the exact number of guessed
histogram bits. The selected backend word bound is large enough for both its
address key and its paid-count key. -/
theorem bound_le (a : FrontCosts) (kinds bins bank terms q n G g C p F s : ℕ) :
    ∃ A e : ℕ, ∀ (k V E w data lev d vol T seeds : ℕ),
      k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) → lev+1 ≤ Nat.clog 2 vol+2 →
      lev+1 = d+2*n → data ≤ G*(lev+1+2*n+1)^g → seeds = vol*bins →
      ∃ l : ℕ, d+1 ≤ l ∧
        Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l ∧
        a.bound k V E w data kinds q (lev+1) n vol T +
          backend bins bank q n C p F s k V E seeds d l + (2*k+4) + seeds*terms*w ≤
          (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^e := by
  obtain ⟨A₀,e₀,front⟩ := a.bound_le kinds q n G g
  let B := Nat.clog 2 (bins+1) + Nat.clog 2 bins + Nat.clog 2 (terms+1) + 360*q + 10
  let e := max e₀ (max p (max s 1))
  let A := A₀ + C*4^p + Nat.clog 2 bins*(2*bins+1) + bank+360*q + F*B^s + terms + 8
  refine ⟨A,e,?_⟩
  intro k V E w data lev d vol T seeds hv hr hw hdepth hlevel hdata hs
  let L := Nat.clog 2 (T+vol+2)+1
  let R := k*V+2*(k*E)+k*(vol+1)+seeds+1
  let U := R*L^e
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have h1 : 1 ≤ e := by dsimp [e]; omega
  have hp : p ≤ e := by dsimp [e]; omega
  have hs' : s ≤ e := by dsimp [e]; omega
  have hfront := front k V E w data (lev+1) vol T hv hr hw hdepth hdata
  have hR : 1 ≤ R := Nat.le_add_left _ _
  have hRU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL)
  have hrows : k*E ≤ R := by dsimp [R]; omega
  have hseeds : seeds ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hfront' : a.bound k V E w data kinds q (lev+1) n vol T ≤ U*A₀ := by
    have hx : k*V+2*(k*E)+k*(vol+1)+1 ≤ R := by dsimp [R]; omega
    have hy := Nat.mul_le_mul_right A₀ (Nat.mul_le_mul hx
      (Nat.pow_le_pow_right hL (le_max_left e₀ (max p (max s 1)))))
    apply hfront.trans
    simpa only [U,e,L,Nat.mul_right_comm _ A₀] using hy
  have hbits : w ≤ L := hw.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hlogvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdeep : d+2*n+1 ≤ 4*L := by dsimp [L]; omega
  have hd : d+1 ≤ 4*L := by omega
  have hkey : keyWidth q (d+2*n) ≤ 360*q*L := by
    change q*(30*(d+2*n+1)*3) ≤ _
    calc
      _ = 90*q*(d+2*n+1) := by ring
      _ ≤ 90*q*(4*L) := Nat.mul_le_mul_left _ hdeep
      _ = _ := by ring
  have hsort : Nat.clog 2 (seeds+k*E) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hcap : seeds+k*E ≤ (bins+1)*(T+vol+2) := by rw [hs]; nlinarith only [hr]
    exact hcap.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))))
  have hbank := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  have hterms := Nat.le_mul_of_pos_right (Nat.clog 2 (terms+1)) hL
  have hsort' := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  let l := B*L
  have hbackend :
      d+1 ≤ l ∧ Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l := by
    simp only [l,B,Nat.add_mul]
    omega
  refine ⟨l,hbackend.1,hbackend.2.1,hbackend.2.2,?_⟩
  have hreader := lane C hrows hL hd hp
  have hbin := Nat.mul_le_mul_right (Nat.clog 2 bins*(2*bins+1)) (hrows.trans hRU)
  have hseed := Nat.mul_le_mul_right bank (hseeds.trans hRU)
  have hcoord := lane (90*q) hseeds hL hdeep h1
  have hbe : k*V+k*E+seeds+1 ≤ R := by dsimp [R]; omega
  have htable := lane F hbe hL (show l ≤ B*L from le_rfl) hs'
  have hwords := lane terms hseeds hL (show w ≤ 1*L by simpa using hbits) h1
  simp only [pow_one, Nat.mul_one] at hcoord hwords
  change _ ≤ U*_ at hreader hcoord htable hwords
  have hflags := hk.trans hRU
  have hunit := hR.trans hRU
  calc
    _ ≤ U*A := by
      unfold backend
      dsimp only [A]
      nlinarith only [hfront',hreader,hbin,hseed,hcoord,htable,hwords,hflags,hunit]
    _ = _ := by dsimp only [U,R,L]; ring

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

end Packing.SelectedNodeCost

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

/-- The numeric public site address is preserved by a rectangle cast. -/
theorem directoryAt_site {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (v : pack.pack.layout.Site) : ((directoryAt hv he dir).sites v).val = (dir.sites v).val := by
  cases hv; cases he; rfl

/-- Reindexing to the scheduled dimensions retains every numerical cable row. -/
theorem directoryAt_cable {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (z : pack.pack.layout.Edge) : ((directoryAt hv he dir).cables z).val = (dir.cables z).val := by
  cases hv; cases he; rfl

/-- Dense save reads the same physical row data after the source path's
depth, catalog and rectangle equalities. -/
theorem directoryAt_reads {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {pack : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (y : Pins S l V E w → Bool) (h : dir.dense.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).dense.Reads S' (segmentField (factorEnum D) S' rfl)
      (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact h

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicNamedOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_operands_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (O : Operands (Fin k × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (k*E) w)
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      O.OnStage e stage (parallelName fun i => (child i).names.sites) slot ((seedLevel level).trans seed) oldWords ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,operands,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,operands,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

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

/-- Install the actual compiled receipt on canonical named pins. It uses the
native stage's exact number of gates and accepts exactly the same word tuples. -/
theorem node_from_native {lev d k V E seeds w widthCap : ℕ} (hm : 0 < m) (hk : 0 < k)
    (level : lev+1=d+2*src.word) (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    {S' : Finset (HyperbolicHost (Cube D))} (hs : S'=src.bins.successorSites src.word e)
    {V' E' : ℕ} (hv : V'=siteCapacity e (k*V) seeds) (he : E'=edgeCapacity e (k*E) seeds)
    (fits : k*widthCap < 2^w)
    (f : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (O : Operands (Fin k × Pins S (lev+2*src.word+1) V E w) (Seed src.bins lev) D (k*E) w)
    (keySize : O.keyBits = operandBits D src.bins.Bin lev) (work : O.frame.size ≤ f.size)
    (native : ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K (lev+2*src.word) V E
        (Pins S (lev+2*src.word+1) V E w) Extra), (∀ i, Catalog.PlacedAt S h (child i).placed) →
      (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
      (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
      OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
        (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f) :
    ∃ f' : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
        (Pins S' (lev+1) V' E' w ⊕ Unit),
      f'.size = f.size ∧ NodeRun.{u,v} (P := P) (bits := bits) src rfl hk S' widthCap f' := by
  let back := outputPin (w := w) level hs hv he
  let kernel := scheduled f id back
  refine ⟨kernel,scheduled_size f id back,?_⟩
  refine ⟨seeds,(seedLevel level).trans seed,O,keySize,work.trans_eq (scheduled_size f id back).symm,?_⟩
  intro Extra child prep ready cap
  obtain ⟨sel,s,dir,receipt,sites,cables,operands,room,guard,next⟩ := NamedReceipt.install_operands_at_named src hm level hk seed child O f
    (native child prep ready cap) widthCap cap fits
  let oldWords := fun z : Fin k × Pins S (lev+2*src.word+1) V E w => (child z.1).words z.2
  refine ⟨sel,s,fun q => directoryAt hv he (dir q),receipt,?_,?_,operands,room,?_,?_⟩
  · intro hist v
    exact (directoryAt_site hv he (dir hist) v).trans (congrArg (fun rows => (rows v).val) (sites hist))
  · intro hist z
    exact (directoryAt_cable hv he (dir hist) z).trans (cables hist z)
  · intro z
    have hx : kernel.eval (Sum.elim oldWords z) (.inr ()) = f.eval (Sum.elim oldWords z) (.inr ()) :=
      congrFun (scheduled_eval f id back oldWords z) (.inr ())
    rw [hx]
    exact guard z
  · intro hist
    let z := NamedReceipt.word s room hist
    let data := f.eval (Sum.elim oldWords z) ∘ Sum.inl
    have bitsOut : kernel.eval (Sum.elim oldWords z) ∘ Sum.inl = data ∘ back := by
      funext j
      exact congrFun (scheduled_eval f id back oldWords z) (.inl j)
    rw [bitsOut]
    exact directoryAt_reads level hs hv he (dir hist) data (next hist).1

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNodeFrame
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

/-- A single choice of compiler constants covers every scheduled depth and
rectangle. The circuit reads the supplied named predecessor words and returns
the scheduled-node semantics for all accepted histograms, with precisely the
native front-end and dense serializer gate bound. -/
theorem scheduledNode_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T l, k*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+k*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound k V E w data (Fintype.card src.bins.types) q (lev+1) src.word vol T +
              SelectedNodeCost.backend (Fintype.card src.bins.Bin) ((sitePattern (n := src.word) src.bins).bins)
                q src.word C p F s k V E seeds d l) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,front,C,p,F,s,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed
  subst old
  intro vol q data hden fits run fitsV fitsSeed fitsV' fitsE' hword
  let Data := ProductSlots q (lev+2*src.word+1) ⊕ ↥S
  let field := segmentField (factorEnum D) S (lev := lev+2*src.word) rfl
  have hw : W < 2^w := (Nat.le_mul_of_pos_left W hk).trans_lt fits
  obtain ⟨O,native,keySize,oldCost,cost,reads⟩ := make (P := P) (bits := bits) lev d k floor hd level hk (by omega)
    (Data := Data) V E seeds W w field seed hden hw run fitsV fitsSeed (hv ▸ fitsV') (he ▸ fitsE') hword
  obtain ⟨f,hsize,hsem⟩ := node_from_native.{u,v} (P := P) (bits := bits) src hm hk level seed
    hs hv he fits native O keySize oldCost (by
      intro Extra child prep ready cap
      exact reads (fun i => (child i).placed) (fun i => (child i).names.sites) (fun i => (child i).names.cables)
        (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) prep
        (fun i => (ready i).present) (fun i => (ready i).geometry) cap)
  refine ⟨f,?_,hsem⟩
  intro T l hE hW hD hL hG
  rw [hsize]
  exact cost T l hE hW hD hL hG

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedEpochOffset
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual rounded initial depth permits all outer enriched epochs and
bounds the bottom grid volume uniformly in r. -/
theorem eventually_offsets {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      S.floor+1+S.drop*epochs s.τ n ≤ start ∧
        (CoverScale.sites (Cube D) start:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have rate : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  filter_upwards [CoverScale.eventually_depths (Cube D) S.drop S.floor τ rate (by linarith [s.alpha_small])]
    with n room
  intro r hr start
  obtain ⟨floor,eq,_,vol,_⟩ := room r hr
  exact ⟨(Nat.add_le_add_right floor _).trans_eq eq,vol⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedTreeWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Convert the literal selected-node resource estimate to the physical
rectangle and processor address length of that same public stage. -/
theorem receipt_rowWork {r n start t : ℕ} {j : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t j den cut) (A p cost : ℕ) :
    let shape := before S start t j
    let k := S.fanIn
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let V := CoverScale.sites (Cube D) start
    let L := logWidth r n
    let seeds := seedCount S start t j
    cost ≤ (k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1)*A*
      (Nat.clog 2 (2^(60*L)+vol+2)+1)^p →
    cost ≤ rowWork (receiptFactor k (bins S) A p) V L p (shape.parallel k) := by
  intro shape k vol V L seeds hc
  have ht : vol ≤ V := ranges.tiles
  have hs : seeds ≤ V*bins S := by
    have hb := Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ j)
    change Fintype.card (S.source.pattern j).bins.Bin ≤ bins S at hb
    simpa only [seeds,seedCount,dite_eq_left j.isLt,CoverScale.sites,vol] using Nat.mul_le_mul ht hb
  let rows := (shape.parallel k).volume V
  have hrow : k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1 ≤ (k+bins S+3)*rows := by
    change k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1 ≤ (k+bins S+3)*(k*shape.sites+k*shape.edges+V+1)
    have hvol := Nat.mul_le_mul_left k (Nat.succ_le_succ ht)
    nlinarith only [hs,hvol,Nat.zero_le (k*(k*shape.sites+k*shape.edges)),Nat.zero_le (bins S*(k*shape.sites+k*shape.edges+1))]
  have log : Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 63*L := ranges.words.2.2.2.2.2.2.2.2.2.2
  calc
    cost ≤ _ := hc
    _ ≤ ((k+bins S+3)*rows)*A*(63*L)^p :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hrow) (Nat.pow_le_pow_left log _)
    _ = _ := by dsimp only [rowWork,receiptFactor,rows]; rw [mul_pow]; ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNodeEnvelope
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows Shortening.PublicPopulation BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- Gates, conjunction, and histogram words of a scheduled combining frame
have one row-volume factor times a fixed power of the logarithmic address
budget. The full named-state receipt is retained for the very same frame. -/
theorem scheduledNode_envelope (hm : 0 < m) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            f.size+(2*k+4)+Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := scheduledNode_frames.{u,v} src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  let G := 90*q+S.card
  obtain ⟨A,z,hcost⟩ := SelectedNodeCost.bound_le front (Fintype.card src.bins.types) bins bank
    e.count q src.word G 1 C p F s
  refine ⟨P₀,cut,A,z,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed vol den fits run fitV fitSeed fitV' fitE' hword
  obtain ⟨f,hf,hsem⟩ := make (P := P) (bits := bits) old lev d k hold floor hd level hk hcut
    V E V' E' seeds W w S' hs hv he seed den fits run fitV fitSeed fitV' fitE' hword
  refine ⟨f,?_,hsem⟩
  intro T hV hE hw
  let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
  have payload : data ≤ G*(lev+1+2*src.word+1)^1 := by
    have hr : S.card ≤ S.card*(old+2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [data,ProductSlots,StackFrame.Slots,AddressCircuit.width,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool,Fintype.card_coe,G,pow_one]
    rw [show lev+1+2*src.word+1 = old+2 by omega]
    nlinarith only [hr]
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have hwords : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,hh⟩ := hcost k V E w data lev d vol T seeds hV hE hw
    (depth_le_clog_tiles (Cube D) (lev+1)) level payload hvol
  rw [hwords]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (hf T l hE hw hd' hkey hterms) _) _).trans hh

end PackedHistoryCircuit.Normalized.SourceTemplate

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

/-- Compile every stage of a finite source path once on its named public pins.
All compiler thresholds precede the varying cover level and the actual table
capacities. Each compiled frame has both the measured source semantics and
the common polylogarithmic gate-and-word envelope. -/
theorem pathNode_frames (hm : 0 < m) :
    ∃ (den cut : Fin b → ℕ) (A z : ℕ), (∀ i, 0 < den i) ∧
      ∀ {P : Type} {bits : P → ℕ} (last high k : ℕ) (hk : 0 < k)
        (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ),
        (∀ i, p.NodeRange last high k V E W w i (den i) (cut i)) →
        ∃ nodes : ∀ i : Fin b, p.Node last high V E w k i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
            (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) (nodes i)) ∧
          ∀ i T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
            let vol := Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))
            (nodes i).size + (2*k+4) + Fintype.card (Words (Seed (p.pattern i).bins
              (p.asPath.depth last high (i.val+1))) e.count w) ≤
              p.nodeRows last high k V E i * A * (Nat.clog 2 (T+vol+2)+1)^z := by
  choose den cut C e' hden make using fun i : Fin b => SourceTemplate.scheduledNode_envelope.{u,v} (p.pattern i) hm
  let A := Finset.univ.sup C
  let z := Finset.univ.sup e'
  refine ⟨den,cut,A,z,hden,?_⟩
  intro P bits last high k hk V E W w ranges
  let level := p.asPath.depth last high
  have one (i : Fin b) : ∃ f : p.Node last high V E w k i,
      SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
        (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) f ∧
      ∀ T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
        let vol := Fintype.card (Cube D → Deck (level (i.val+1)+1))
        f.size+(2*k+4)+Fintype.card (Words (Seed (p.pattern i).bins (level (i.val+1))) e.count w) ≤
          p.nodeRows last high k V E i*A*(Nat.clog 2 (T+vol+2)+1)^z := by
    have r := ranges i
    obtain ⟨d,hd,hl⟩ := r.depth
    let seed := (seedLevel (A := (p.pattern i).bins.Bin) hl).symm.trans
      (Fintype.equivFin (Seed (p.pattern i).bins (level (i.val+1))))
    obtain ⟨dencap,total,score⟩ := r.counts
    obtain ⟨sites,seedcap,outSites,outEdges,charge⟩ := r.pointers
    obtain ⟨f,hcost,hsem⟩ := make i (P := Port k P i.val) (bits := width bits k i.val)
      (level i.val) (level (i.val+1)) d k (p.stepDepth last high i) r.floor hd hl hk r.cutoff
      (V i.val) (E i.val) (V (i.val+1)) (E (i.val+1)) (p.stageSeeds last high i) (W i) w
      (p.catalog (i.val+1)) (p.next i) r.sites r.cables seed dencap total score sites seedcap outSites outEdges charge
    refine ⟨f,hsem,?_⟩
    intro T hV hE hw vol
    have hc : C i ≤ A := Finset.le_sup (Finset.mem_univ i)
    have he : e' i ≤ z := Finset.le_sup (Finset.mem_univ i)
    apply (hcost T hV hE hw).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (p.nodeRows last high k V E i) hc)
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  choose nodes semantics costs using one
  exact ⟨nodes,semantics,costs⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedEpochNodeFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.Frame Epoch Shortening Shortening.Adaptive Shortening.PublicDenseReceipt
open Packing PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The checked range at the processor's actual public word width discharges
every numerical premise of the scheduled named-node compiler. -/
theorem Ranges.nodeRange {r n start T t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t i den cut) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.source.NodeRange S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges)
      (fun _ => (2*n*r)^2) (60*logWidth r n) i den cut := by
  let d := EnrichedOuter.offset S start t
  have level (j : ℕ) : S.source.asPath.depth S.last (S.high d) j = stageLevel S start t j :=
    level_offset S deep ht j
  have seed := stageSeeds_offset S deep ht i
  obtain ⟨a,ha,hlev,hfloor,hcut⟩ := ranges.depth
  obtain ⟨hd,hw,hscore,hs,_he,hsd,hv',he',hc,_pad,_log⟩ := ranges.words
  refine ⟨⟨a,ha,(congrArg (·+1) (level _)).trans hlev⟩, (level _) ▸ hfloor, (level _) ▸ hcut, ?_, ?_, ?_, ?_⟩
  · rw [seed,before_next]
    rfl
  · rw [seed,before_next]
    rfl
  · refine ⟨hd,hw,?_⟩
    rw [level]
    exact hscore
  · rw [seed]
    exact ⟨hs,hsd,hv',he',hc⟩

/-- For every sufficiently large length, all executed epochs have their
actual named frame families, uniformly in the processor count and port type.
The full measured source receipt and the joined-rectangle work bound hold
for the same frames. -/
theorem eventually_epoch_nodes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < epochs scales.τ n, ∀ {P : Type} {bits : P → ℕ},
        let high := S.high (EnrichedOuter.offset S start t)
        let V := fun j => (before S start t j).sites
        let E := fun j => (before S start t j).edges
        let w := 60*logWidth r n
        ∃ nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn P i.val) (bits := width bits S.fanIn i.val)
            (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn
            (S.source.catalog (i.val+1)) ((2*n*r)^2) (nodes i)) ∧
          ∀ i, (nodes i).size+(2*S.fanIn+4)+Fintype.card (Words
            (Seed (S.source.pattern i).bins (S.source.asPath.depth S.last high (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p
              ((before S start t i).parallel S.fanIn) := by
  obtain ⟨den,cut,A,p,_hden,make⟩ := SourcePath.pathNode_frames.{u,v} S.source hm
  refine ⟨receiptFactor S.fanIn (bins S) A p,p,?_⟩
  filter_upwards [eventually_ranges S scales den cut,eventually_offsets S scales] with n range offsets
  intro r hr start t ht P bits high V E w
  have deep := (offsets r hr).1
  have hi (i : Fin S.rounds) : Ranges S r n start t i (den i) (cut i) := (range r hr).2 t ht i
  have hnode (i : Fin S.rounds) := Ranges.nodeRange S (hi i) deep ht
  obtain ⟨nodes,semantics,work⟩ := make (P := P) (bits := bits) S.last high S.fanIn S.positiveFanIn
    V E (fun _ => (2*n*r)^2) w hnode
  refine ⟨nodes,semantics,?_⟩
  intro i
  obtain ⟨_hd,_hw,_hscore,hs,he,_hseed,_hv',_he',_hc,hpad,_hlog⟩ := (hi i).words
  have hcost := work i (2^w) hs he hpad
  apply receipt_rowWork S (hi i) A p _
  have hlevel : S.source.asPath.depth S.last high (i.val+1) = stageLevel S start t (i.val+1) :=
    level_offset S deep ht _
  have hseed : S.source.stageSeeds S.last high i = seedCount S start t i := stageSeeds_offset S deep ht i
  simpa only [SourcePath.nodeRows,hlevel,hseed,CoverScale.sites,V,E,w] using hcost

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

theorem solution.{endpointU0, endpointU1} : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_epoch_nodes.{endpointU0, endpointU1} := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_epoch_nodes.{endpointU0, endpointU1}
