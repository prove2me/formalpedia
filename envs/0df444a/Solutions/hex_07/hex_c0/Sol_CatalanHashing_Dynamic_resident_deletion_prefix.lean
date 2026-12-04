-- Prove2me | solution 1 for CatalanHashing.Dynamic.resident_deletion_prefix
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T14:42:31.878172+00:00
-- url     : https://prove2.me/submissions/e3fb8a6a-4773-4f3c-8900-b176ddb538bb

import Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay
open CatalanHashing.Dynamic WindowRouting WindowKernels WindowCharges ResidentOverlay ResidentSeed
open scoped Classical
namespace ResidentPrefix
variable {w : ℕ}
theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem lookup_cons (p : Key w × Value w) (s : LiveSet w) (k : Key w) :
    LiveSet.lookup (p::s) k = if p.1 = k then some p.2 else s.lookup k := by
  by_cases h : p.1 = k <;> simp [LiveSet.lookup,h]

private theorem absent (s : LiveSet w) (k : Key w) (h : k ∉ keys s) : s.lookup k = none := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp [keys] at h
    rw [lookup_cons,if_neg (Ne.symm h.1)]
    exact ih (by simpa [keys] using h.2)

private theorem bits {b : ℕ} : (1 : BitVec (b+2)) ≠ 0 := by simp
end ResidentPrefix
open ResidentPrefix
theorem solution {G w b : ℕ} {r : Overlay w} {seed : Word w}
    (inj : Set.InjOn (fingerprint seed) (keys r.base : Set (Key w)))
    (c : Key w → Fin G) (occ : Occupancy G (records r))
    (placed : IsCatalanPlacement (fun _ : records r => 1) (fun x => c x.val) occ)
    (k : Key w) (n : ℕ) (a : Option (Answer w) × Option (Answer w))
    (ins : ∀ v, a.1 = some v → v = r.inserted k)
    (raw : ∀ v, a.2 = some v → v = r.base.lookup k) :
    let e := evidence G seed k (view (b:=b) r occ seed (c k) n) a
    e.agrees (r.inserted k) (rawFiltered r k) ∧
      ((G ≤ n ∨ gap (Occupied occ) (c k) < n) →
        (k ∉ records r → a.2.isSome) →
        e.resident.isSome ∨ (e.clear && e.descriptorHit) = true) := by
  classical
  let xs := view (b:=b) r occ seed (c k) n
  let hit : Prop := encode seed (some k) ∈ xs
  let ready : Prop := encode seed none ∈ xs ∨ G ≤ xs.length
  have size : xs.length = n := by simp [xs,view]
  have trueHit (h : hit) : rawFiltered r k = none := by
    by_cases base : k ∈ keys r.base
    · obtain ⟨d,_,hd⟩ := List.mem_map.mp h
      cases cell : occ (shift (c k) d) with
      | none =>
        have t := congrArg Prod.snd hd
        simp [cell,encode,bits,Ne.symm (bits (b:=b))] at t
      | some p =>
        have t := congrArg Prod.fst hd
        simp [cell,encode] at t
        have member := Finset.mem_inter.mp p.1.property
        have eq : p.1.val = k := inj member.2 base t
        exact if_pos (eq ▸ member.1)
    · simp [rawFiltered, absent r.base k base]
  have found (rec : k ∈ records r) (hr : ready) : hit := by
    let x : records r := ⟨k,rec⟩
    obtain ⟨pos,hpos,_⟩ := placed.1.2.1 x 0 Nat.zero_lt_one
    have before := (placed.2.2 x pos pos hpos hpos).2
    have shorter : cdist (c k) pos < n := by
      rcases hr with h | h
      · obtain ⟨d,hd,cell⟩ := List.mem_map.mp h
        have dn := List.mem_range.mp hd
        by_contra! le
        have filled := before d (by change d ≤ cdist (c k) pos; omega)
        obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp filled
        change occ (shift (c k) d) = some p at hp
        have t := congrArg Prod.snd cell
        simp [hp,encode,bits] at t
      · rw [size] at h
        exact (Nat.mod_lt _ (Nat.zero_lt_of_lt pos.isLt)).trans_le h
    apply List.mem_map.mpr
    refine ⟨cdist (c k) pos,List.mem_range.mpr shorter,?_⟩
    rw [shift_distance,hpos]
    rfl
  have past (h : G ≤ n ∨ gap (Occupied occ) (c k) < n) : ready := by
    rcases h with h | h
    · exact Or.inr (by omega)
    · unfold gap at h
      cases f : (List.range G).find? (fun j => decide (¬Occupied occ (shift (c k) j))) with
      | none =>
        rw [f] at h
        change G < n at h
        exact Or.inr (by omega)
      | some d =>
        rw [f] at h
        have empty := List.find?_some f
        simp [Occupied] at empty
        apply Or.inl
        apply List.mem_map.mpr
        exact ⟨d,List.mem_range.mpr h,by simp [empty]⟩
  change (evidence G seed k xs a).agrees _ _ ∧ _
  constructor
  · refine ⟨ins,?_,?_⟩
    · intro v hv
      change (if hit then none else if ready then a.2 else none) = some v at hv
      by_cases hh : hit
      · simp [hh] at hv
      · by_cases hr : ready
        · simp [hh,hr] at hv
          have nr : k ∉ records r := fun hk => hh (found hk hr)
          by_cases del : k ∈ r.deleted
          · have ext : k ∉ keys r.base := fun hk => nr (Finset.mem_inter.mpr ⟨del,hk⟩)
            simpa [rawFiltered,del,absent r.base k ext] using raw v hv
          · simpa [rawFiltered,del] using raw v hv
        · simp [hh,hr] at hv
    · intro h
      apply trueHit
      simpa [evidence,hit] using h
  · intro h done
    have hr := past h
    by_cases hh : hit
    · right
      simpa [evidence,hit,xs] using hh
    · have nr : k ∉ records r := fun hk => hh (found hk hr)
      left
      change (if hit then none else if ready then a.2 else none).isSome
      simpa [hh,hr] using done nr

