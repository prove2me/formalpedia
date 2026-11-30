-- Prove2me | Definitions.hex_de.hex_86.Def_CB_41
-- name    : CB_41
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:12:54.529393+00:00
-- url     : https://prove2.me/theorems/de86561d-51e9-5f31-8cdc-6a5fbcab6283
-- title:
--   Coordinating Boundaries library, part 41
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R2.Build`, `Solutions.R2.Facts`, `Solutions.R2.Gen`, `Solutions.R2.Rows`, `Solutions.R2.Tup`, `Solutions.R2.TupB`, `Solutions.R2.LpW`, `Solutions.R2.Sol`, `Solutions.R2.Opt`, `Solutions.R2.Main`, `Solutions.R2.CompEq`, `Solutions.R2.Poly`, `Solutions.R2.Poly2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
abbrev cnt (cfg : CfgL) (k : ℕ) : ℕ := (cfg.getD k []).length
def jobsOf (cfg : CfgL) (k i : ℕ) : List ℕ := ((cfg.getD k []).getD i ([], [])).1
def Us (len : ℕ) : List (List ℕ) :=
  (List.range len).map (fun a => [a]) ++
  (List.range len).flatMap (fun b => (List.range b).map (fun a => [a, b])) ++
  (List.range len).flatMap (fun c => (List.range c).flatMap (fun b => (List.range b).map (fun a => [a, b, c])))
def tupsRaw (cfg : CfgL) : List ℕ → List (List ℕ)
  | [] => [[]]
  | B :: U => (List.range (cnt cfg B)).flatMap (fun i => (tupsRaw cfg U).map (i :: ·))
def disjL (a b : List ℕ) : Bool := a.all (fun j => decide (j ∉ b))
def djB (cfg : CfgL) (U t : List ℕ) : Bool :=
  (List.range U.length).all (fun p => (List.range U.length).all (fun p' => decide (p = p') ||
    disjL (jobsOf cfg (U.getD p 0) (t.getD p 0)) (jobsOf cfg (U.getD p' 0) (t.getD p' 0))))
def tups (cfg : CfgL) (U : List ℕ) : List (List ℕ) := (tupsRaw cfg U).filter (djB cfg U)
def keys (cfg : CfgL) : List (List ℕ × List ℕ) :=
  (Us cfg.length).flatMap (fun U => (tups cfg U).map (fun t => (U, t)))
def restr (U V t : List ℕ) : List ℕ := V.map (fun B => t.getD (U.idxOf B) 0)
def subs (len : ℕ) (U : List ℕ) : List (List ℕ) :=
  (Us len).filter (fun V => decide (V ≠ U) && V.all (fun B => decide (B ∈ U)))
abbrev Key := List ℕ × List ℕ
def rowNorm (cfg : CfgL) (U : List ℕ) (sgn : ℤ) : List ℤ :=
  (keys cfg).map (fun k => if k.1 = U then sgn else 0)
def rowJob (cfg : CfgL) (j : ℕ) : List ℤ :=
  (keys cfg).map (fun k => if k.1.length = 1 ∧ j ∈ jobsOf cfg (k.1.getD 0 0) (k.2.getD 0 0) then 1 else 0)
def margCoef (U V tV : List ℕ) (k : Key) : ℤ :=
  (if k.1 = U ∧ restr U V k.2 = tV then 1 else 0) - (if k.1 = V ∧ k.2 = tV then 1 else 0)
def rowMarg (cfg : CfgL) (U V tV : List ℕ) (sgn : ℤ) : List ℤ :=
  (keys cfg).map (fun k => sgn * margCoef U V tV k)
def rows (cfg : CfgL) (n : ℕ) : List (List ℤ × ℤ) :=
  (Us cfg.length).flatMap (fun U => [(rowNorm cfg U 1, 1), (rowNorm cfg U (-1), -1)]) ++
  (List.range n).map (fun j => (rowJob cfg j, 1)) ++
  (Us cfg.length).flatMap (fun U => (subs cfg.length U).flatMap (fun V => (tups cfg V).flatMap
    (fun tV => [(rowMarg cfg U V tV 1, 0), (rowMarg cfg U V tV (-1), 0)])))
def objC (cfg : CfgL) (k : Key) : ℤ :=
  if k.1.length = 1 then ((jobsOf cfg (k.1.getD 0 0) (k.2.getD 0 0)).length : ℤ) else 0
def obj (cfg : CfgL) : List ℤ := (keys cfg).map (objC cfg)
def lpData (cfg : CfgL) (n : ℕ) : List (List ℤ) × List ℤ × List ℤ :=
  ((rows cfg n).map Prod.fst, (rows cfg n).map Prod.snd, obj cfg)
def decode (cfg : CfgL) (sol : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) × PiL :=
  let πq := (keys cfg).zip sol
  ((List.range cfg.length).map (fun k => (List.range (cnt cfg k)).map
      (fun i => (πq.lookup ([k], [i])).getD (0, 1))), πq)
noncomputable def lp1F (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ)))
    (x : PartL × CfgL × LInst) : Option (List (List (ℕ × ℕ)) × PiL) :=
  (f (lpData x.2.1 x.2.2.2.length)).map (decode x.2.1)
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
theorem mem_Us (len : ℕ) (l : List ℕ) :
    l ∈ Us len ↔ l.Pairwise (· < ·) ∧ (∀ x ∈ l, x < len) ∧ 1 ≤ l.length ∧ l.length ≤ 3 := by
  constructor
  · intro h
    simp only [Us, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at h
    rcases h with (⟨a, ha, rfl⟩ | ⟨b, hb, a, ha, rfl⟩) | ⟨c, hc, b, hb, a, ha, rfl⟩
    · simp [ha]
    · refine ⟨by simp [ha], ?_, by simp, by simp⟩
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · refine ⟨by simp; omega, ?_, by simp, by simp⟩
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · rintro ⟨hs, hx, h1, h3⟩
    simp only [Us, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    match l, hs, hx, h1, h3 with
    | [a], _, hx, _, _ => exact Or.inl (Or.inl ⟨a, hx a (by simp), rfl⟩)
    | [a, b], hs, hx, _, _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true] at hs
      exact Or.inl (Or.inr ⟨b, hx b (by simp), a, hs.1, rfl⟩)
    | [a, b, c], hs, hx, _, _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true] at hs
      exact Or.inr ⟨c, hx c (by simp), b, hs.2.1, a, hs.1.1, rfl⟩
    | [], _, _, h1, _ => simp at h1
    | _ :: _ :: _ :: _ :: _, _, _, _, h3 => simp at h3; omega
theorem Us_nodup (len : ℕ) : (Us len).Nodup := by
  have h1 : ((List.range len).map (fun a => [a])).Nodup :=
    (List.nodup_range).map (fun a b h => by simpa using h)
  have h2 : ((List.range len).flatMap (fun b => (List.range b).map (fun a => [a, b]))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (List.nodup_range).map (fun a a' h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro b b' _ _ hne l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨a, _, rfl⟩ := hl; obtain ⟨a', _, h⟩ := hl'
    simp only [List.cons.injEq, and_true] at h
    exact hne (by omega)
  have h3 : ((List.range len).flatMap (fun c => (List.range c).flatMap
      (fun b => (List.range b).map (fun a => [a, b, c])))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun b _ => (List.nodup_range).map (fun a a' h => by simpa using h), ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro b b' _ _ hne l hl hl'
      simp only [List.mem_map] at hl hl'
      obtain ⟨a, _, rfl⟩ := hl; obtain ⟨a', _, h⟩ := hl'
      simp only [List.cons.injEq, and_true] at h
      exact hne (by omega)
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro c c' _ _ hne l hl hl'
      simp only [List.mem_map, List.mem_flatMap] at hl hl'
      obtain ⟨b, _, a, _, rfl⟩ := hl; obtain ⟨b', _, a', _, h⟩ := hl'
      simp only [List.cons.injEq, and_true] at h
      exact hne (by omega)
  have len_of : ∀ l ∈ Us len, True := fun _ _ => trivial
  unfold Us
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, a', _, h⟩ := hy
    simp at h
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨c, _, b, _, a, _, rfl⟩ := hy
    rcases hx with ⟨a', _, h⟩ | ⟨b', _, a', _, h⟩ <;> simp at h
theorem mem_tupsRaw (cfg : CfgL) : ∀ (U t : List ℕ),
    t ∈ tupsRaw cfg U ↔ t.length = U.length ∧ ∀ p (h : p < t.length), t[p] < cnt cfg (U.getD p 0)
  | [], t => by
    simp only [tupsRaw, List.mem_singleton, List.length_nil, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | B :: U, t => by
    simp only [tupsRaw, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, t', ht', rfl⟩
      rw [mem_tupsRaw cfg U t'] at ht'
      refine ⟨by simp [ht'.1], fun p hp => ?_⟩
      cases p with
      | zero => simpa using hi
      | succ p => simpa using ht'.2 p (by simpa using hp)
    · intro ⟨hl, hp⟩
      cases t with
      | nil => simp at hl
      | cons i t' =>
        refine ⟨i, by have := hp 0 (by simp); simpa using this, t', ?_, rfl⟩
        rw [mem_tupsRaw cfg U t']
        refine ⟨by simpa using hl, fun p h => ?_⟩
        have := hp (p + 1) (by simpa using h)
        simpa [List.getElem_cons_succ] using this
theorem tupsRaw_nodup (cfg : CfgL) : ∀ U : List ℕ, (tupsRaw cfg U).Nodup
  | [] => by simp [tupsRaw]
  | B :: U => by
    simp only [tupsRaw]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (tupsRaw_nodup cfg U).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i i' _ _ hne l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨a, _, rfl⟩ := hl; obtain ⟨a', _, h⟩ := hl'
    simp only [List.cons.injEq] at h
    exact hne h.1.symm
theorem tups_nodup (cfg : CfgL) (U : List ℕ) : (tups cfg U).Nodup :=
  (tupsRaw_nodup cfg U).filter _
theorem mem_keys (cfg : CfgL) (k : Key) :
    k ∈ keys cfg ↔ k.1 ∈ Us cfg.length ∧ k.2 ∈ tups cfg k.1 := by
  simp only [keys, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨U, hU, t, ht, rfl⟩; exact ⟨hU, ht⟩
  · intro h; exact ⟨k.1, h.1, k.2, h.2, rfl⟩
theorem keys_nodup (cfg : CfgL) : (keys cfg).Nodup := by
  unfold keys
  rw [List.nodup_flatMap]
  refine ⟨fun U _ => (tups_nodup cfg U).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (Us_nodup _)
  intro U U' _ _ hne l hl hl'
  simp only [List.mem_map] at hl hl'
  obtain ⟨a, _, rfl⟩ := hl; obtain ⟨a', _, h⟩ := hl'
  simp only [Prod.mk.injEq] at h
  exact hne h.1.symm
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
def valQ (ks : List Key) (x : List ℚ) (k : Key) : ℚ := ((ks.zip x).lookup k).getD 0
theorem lookup_cons_self {β : Type} (k : Key) (b : β) (l : List (Key × β)) :
    ((k, b) :: l).lookup k = some b := by
  simp [List.lookup]
theorem lookup_cons_ne {β : Type} {k k' : Key} (b : β) (l : List (Key × β)) (h : k ≠ k') :
    ((k', b) :: l).lookup k = l.lookup k := by
  have : (k == k') = false := by simpa using h
  simp [List.lookup, this]
theorem lookup_zip_notMem {β : Type} (ks : List Key) (x : List β) (k : Key) (h : k ∉ ks) :
    (ks.zip x).lookup k = none := by
  induction ks generalizing x with
  | nil => simp
  | cons k0 ks ih =>
    cases x with
    | nil => simp
    | cons x0 xs =>
      simp only [List.zip_cons_cons]
      rw [lookup_cons_ne _ _ (fun h' => h (by rw [h']; exact List.mem_cons_self))]
      exact ih xs (fun h' => h (List.mem_cons_of_mem _ h'))
theorem lookup_zip_getElem {β : Type} (ks : List Key) (hks : ks.Nodup) (x : List β)
    (hx : x.length = ks.length) (i : ℕ) (hi : i < ks.length) :
    (ks.zip x).lookup ks[i] = x[i]? := by
  induction ks generalizing x i with
  | nil => simp at hi
  | cons k0 ks ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      simp only [List.zip_cons_cons]
      cases i with
      | zero => simp [lookup_cons_self]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
        have hi' : i < ks.length := by simpa using hi
        have hne : ks[i] ≠ k0 := by
          intro h; rw [List.nodup_cons] at hks; exact hks.1 (h ▸ List.getElem_mem _)
        rw [lookup_cons_ne _ _ hne]
        exact ih (List.nodup_cons.1 hks).2 xs (by simpa using hx) i (by simpa using hi)
theorem dot_keys (ks : List Key) (hks : ks.Nodup) (x : List ℚ) (hx : x.length = ks.length)
    (coef : Key → ℤ) :
    LPS.dot ((ks.map coef).map (fun z : ℤ => (z : ℚ))) x =
      ∑ k ∈ ks.toFinset, (coef k : ℚ) * valQ ks x k := by
  induction ks generalizing x with
  | nil => simp [LPS.dot]
  | cons k0 ks ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      have hk0 : k0 ∉ ks := (List.nodup_cons.1 hks).1
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hk0)]
      have h1 : LPS.dot ((List.map coef (k0 :: ks)).map (fun z : ℤ => (z : ℚ))) (x0 :: xs) =
          (coef k0 : ℚ) * x0 + LPS.dot ((ks.map coef).map (fun z : ℤ => (z : ℚ))) xs := by
        simp [LPS.dot]
      rw [h1, ih (List.nodup_cons.1 hks).2 xs (by simpa using hx)]
      congr 1
      · simp [valQ, lookup_cons_self]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ k0 := fun h => hk0 (h ▸ List.mem_toFinset.1 hk)
        simp only [valQ, List.zip_cons_cons, lookup_cons_ne _ _ hne]
theorem feas_rows (rws : List (List ℤ × ℤ)) (nv : ℕ) (x : List ℚ) :
    LPS.Feas (rws.map Prod.fst) (rws.map Prod.snd) nv x ↔
      x.length = nv ∧ (∀ v ∈ x, 0 ≤ v) ∧
        ∀ r ∈ rws, LPS.dot (r.1.map (fun z : ℤ => (z : ℚ))) x ≤ ((r.2 : ℤ) : ℚ) := by
  unfold LPS.Feas
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun r hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have := h3 i (by simpa using hi)
    simpa [List.getD_eq_getElem?_getD, hi] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    have hi' : i < rws.length := by simpa using hi
    have := h3 rws[i] (List.getElem_mem _)
    simpa [List.getD_eq_getElem?_getD, hi'] using this
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable (cfg : CfgL)
theorem sum_keys_fst (U : List ℕ) (hU : U ∈ Us cfg.length) (f : Key → ℚ) :
    ∑ k ∈ (keys cfg).toFinset, (if k.1 = U then f k else 0) = ∑ t ∈ (tups cfg U).toFinset, f (U, t) := by
  rw [← Finset.sum_filter]
  have : (keys cfg).toFinset.filter (fun k => k.1 = U) = (tups cfg U).toFinset.image (fun t => (U, t)) := by
    ext k
    simp only [Finset.mem_filter, List.mem_toFinset, mem_keys, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, h2⟩, rfl⟩; exact ⟨k.2, h2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨hU, ht⟩, rfl⟩
  rw [this, Finset.sum_image (fun a _ b _ h => by simpa using h)]
theorem single_mem_Us {b : ℕ} (hb : b < cfg.length) : [b] ∈ Us cfg.length := by
  rw [mem_Us]; simp [hb]
theorem single_mem_tups (b i : ℕ) (hi : i < cnt cfg b) : [i] ∈ tups cfg [b] := by
  simp only [tups, List.mem_filter]
  refine ⟨(mem_tupsRaw cfg [b] [i]).2 ⟨rfl, fun p hp => ?_⟩, ?_⟩
  · simp at hp; subst hp; simpa using hi
  · simp [djB]
theorem mem_tups_single {b : ℕ} {t : List ℕ} (h : t ∈ tups cfg [b]) : ∃ i < cnt cfg b, t = [i] := by
  simp only [tups, List.mem_filter] at h
  obtain ⟨h1, h2⟩ := (mem_tupsRaw cfg [b] t).1 h.1
  match t, h1, h2 with
  | [i], _, h2 => exact ⟨i, by simpa using h2 0 (by simp), rfl⟩
theorem sum_keys_one (g : ℕ → ℕ → ℚ) :
    ∑ k ∈ (keys cfg).toFinset, (if k.1.length = 1 then g (k.1.getD 0 0) (k.2.getD 0 0) else 0) =
      ∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b), g b i := by
  rw [← Finset.sum_filter, Finset.sum_sigma']
  have : (keys cfg).toFinset.filter (fun k => k.1.length = 1) =
      ((Finset.range cfg.length).sigma (fun b => Finset.range (cnt cfg b))).image
        (fun p => ([p.1], [p.2])) := by
    ext k
    simp only [Finset.mem_filter, List.mem_toFinset, mem_keys, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hl⟩
      obtain ⟨k1, k2⟩ := k
      simp only at h1 h2 hl
      match k1, h1, h2, hl with
      | [b], h1, h2, _ =>
        obtain ⟨i, hi, rfl⟩ := mem_tups_single cfg h2
        refine ⟨⟨b, i⟩, ⟨?_, hi⟩, rfl⟩
        exact ((mem_Us _ _).1 h1).2.1 b (by simp)
    · rintro ⟨⟨b, i⟩, ⟨hb, hi⟩, rfl⟩
      exact ⟨⟨single_mem_Us cfg hb, single_mem_tups cfg b i hi⟩, rfl⟩
  rw [this, Finset.sum_image (fun a _ b _ h => by
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
    exact Sigma.ext h.1 (heq_of_eq h.2))]
  rfl
theorem sum_keys_eq (k0 : Key) (hk0 : k0 ∈ keys cfg) (f : Key → ℚ) :
    ∑ k ∈ (keys cfg).toFinset, (if k = k0 then f k else 0) = f k0 := by
  rw [Finset.sum_ite_eq']; simp [hk0]
theorem aux_ite (A B : Prop) [Decidable A] [Decidable B] (sgn : ℤ) (v : ℚ) :
    (((sgn * ((if A then (1 : ℤ) else 0) - (if B then 1 else 0)) : ℤ) : ℚ)) * v =
      sgn * ((if A then v else 0) - (if B then v else 0)) := by
  split_ifs <;> push_cast <;> ring
variable (x : List ℚ) (hx : x.length = (keys cfg).length)
include hx
theorem dot_rowNorm (U : List ℕ) (hU : U ∈ Us cfg.length) (sgn : ℤ) :
    LPS.dot ((rowNorm cfg U sgn).map (fun z : ℤ => (z : ℚ))) x =
      sgn * ∑ t ∈ (tups cfg U).toFinset, valQ (keys cfg) x (U, t) := by
  unfold rowNorm
  have h := sum_keys_fst cfg U hU (fun k => (sgn : ℚ) * valQ (keys cfg) x k)
  rw [dot_keys _ (keys_nodup cfg) x hx, Finset.mul_sum, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring
theorem dot_rowJob (j : ℕ) :
    LPS.dot ((rowJob cfg j).map (fun z : ℤ => (z : ℚ))) x =
      ∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
        (if j ∈ jobsOf cfg b i then valQ (keys cfg) x ([b], [i]) else 0) := by
  unfold rowJob
  rw [dot_keys _ (keys_nodup cfg) x hx]
  rw [← sum_keys_one cfg (fun b i => if j ∈ jobsOf cfg b i then valQ (keys cfg) x ([b], [i]) else 0)]
  refine Finset.sum_congr (rfl) fun k hk => ?_
  by_cases hl : k.1.length = 1
  · obtain ⟨k1, k2⟩ := k
    simp only [List.mem_toFinset, mem_keys] at hk
    simp only at hl
    match k1, hk, hl with
    | [b], hk, _ =>
      obtain ⟨i, _, rfl⟩ := mem_tups_single cfg hk.2
      by_cases hj : j ∈ jobsOf cfg b i <;> simp [hj]
  · simp [hl]
theorem dot_obj :
    LPS.dot ((obj cfg).map (fun z : ℤ => (z : ℚ))) x =
      ∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
        ((jobsOf cfg b i).length : ℚ) * valQ (keys cfg) x ([b], [i]) := by
  unfold obj
  rw [dot_keys _ (keys_nodup cfg) x hx]
  rw [← sum_keys_one cfg (fun b i => ((jobsOf cfg b i).length : ℚ) * valQ (keys cfg) x ([b], [i]))]
  refine Finset.sum_congr (rfl) fun k hk => ?_
  by_cases hl : k.1.length = 1
  · obtain ⟨k1, k2⟩ := k
    simp only [List.mem_toFinset, mem_keys] at hk
    simp only at hl
    match k1, hk, hl with
    | [b], hk, _ =>
      obtain ⟨i, _, rfl⟩ := mem_tups_single cfg hk.2
      simp [objC]
  · simp [objC, hl]
theorem dot_rowMarg (U V tV : List ℕ) (hU : U ∈ Us cfg.length) (hV : (V, tV) ∈ keys cfg) (sgn : ℤ) :
    LPS.dot ((rowMarg cfg U V tV sgn).map (fun z : ℤ => (z : ℚ))) x =
      sgn * ((∑ t ∈ (tups cfg U).toFinset.filter (fun t => restr U V t = tV), valQ (keys cfg) x (U, t)) -
        valQ (keys cfg) x (V, tV)) := by
  unfold rowMarg
  rw [dot_keys _ (keys_nodup cfg) x hx, Finset.sum_filter]
  have h1 := sum_keys_fst cfg U hU (fun k => if restr U V k.2 = tV then valQ (keys cfg) x k else 0)
  have h2 := sum_keys_eq cfg (V, tV) hV (fun k => valQ (keys cfg) x k)
  simp only at h1 h2
  rw [← h1, ← h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold margCoef
  obtain ⟨k1, k2⟩ := k
  simp only [Prod.mk.injEq, ← ite_and]
  rw [aux_ite]
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable {I : Instance} {P : Partition I.T} {K : ℕ} {cfg : CfgL}
def sl (U : Finset (Fin P.len)) : List ℕ := (U.sort (· ≤ ·)).map Fin.val
theorem sl_nodup (U : Finset (Fin P.len)) : (sl U).Nodup :=
  (Finset.sort_nodup _ _).map Fin.val_injective
theorem sl_length (U : Finset (Fin P.len)) : (sl U).length = U.card := by
  simp [sl, Finset.length_sort]
theorem mem_sl_fin (U : Finset (Fin P.len)) (B : Fin P.len) : (B : ℕ) ∈ sl U ↔ B ∈ U := by
  simp only [sl, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨B', h, hB⟩; rwa [Fin.ext hB] at h
  · intro h; exact ⟨B, h, rfl⟩
theorem sl_lt (U : Finset (Fin P.len)) : ∀ b ∈ sl U, b < P.len := by
  intro b hb; simp only [sl, List.mem_map] at hb; obtain ⟨B, _, rfl⟩ := hb; exact B.2
theorem sl_pairwise (U : Finset (Fin P.len)) : (sl U).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort U (· ≤ ·)
  have h2 := Finset.sort_nodup U (· ≤ ·)
  unfold sl
  rw [List.pairwise_map]
  have h3 : (U.sort (· ≤ ·)).Pairwise (fun a b => a ≤ b ∧ a ≠ b) := by
    rw [List.Nodup] at h2
    exact List.Pairwise.and h1 h2
  exact h3.imp fun h => Fin.val_lt_of_le_of_ne h.1 h.2
where
  Fin.val_lt_of_le_of_ne {a b : Fin P.len} (h1 : a ≤ b) (h2 : a ≠ b) : (a : ℕ) < b :=
    lt_of_le_of_ne h1 (fun h => h2 (Fin.ext h))
theorem sl_mem_Us (hlen : cfg.length = P.len) (U : Finset (Fin P.len)) (h1 : 1 ≤ U.card) (h3 : U.card ≤ 3) :
    sl U ∈ Us cfg.length := by
  rw [mem_Us]
  refine ⟨sl_pairwise U, fun b hb => hlen ▸ sl_lt U b hb, ?_, ?_⟩ <;> rw [sl_length] <;> omega
theorem sl_singleton (B : Fin P.len) : sl ({B} : Finset (Fin P.len)) = [(B : ℕ)] := by
  simp [sl, Finset.sort_singleton]
theorem sl_inj {U V : Finset (Fin P.len)} (h : sl U = sl V) : U = V := by
  ext B; rw [← mem_sl_fin, ← mem_sl_fin, h]
theorem mem_jobsF (n : ℕ) (l : List ℕ) (j : Fin n) : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  simp only [jobsF, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hh
    · simp only [Option.some.injEq] at h; subst h; exact ha
  · intro h; exact ⟨j, h, by simp⟩
theorem tupleOf_notMem (Ul t : List ℕ) (B : Fin P.len) (h : (B : ℕ) ∉ Ul) :
    tupleOf (I := I) (P := P) cfg Ul t B = ∅ := by
  unfold tupleOf
  rw [List.idxOf?_eq_none_iff.2 h]
theorem tupleOf_at (Ul t : List ℕ) (hU : Ul.Nodup) (p : ℕ) (hp : p < Ul.length) (B : Fin P.len)
    (hB : Ul[p] = B) :
    tupleOf (I := I) (P := P) cfg Ul t B = jobsF I.n (jobsOf cfg B (t.getD p 0)) := by
  unfold tupleOf
  have : Ul.idxOf? (B : ℕ) = some p := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hp, hB, fun j hj h => ?_⟩
    have := (List.Nodup.getElem_inj_iff hU).1 (h.trans hB.symm)
    omega
  rw [this]; rfl
section Entries
variable (hcfg : CfgOK I P K cfg)
include hcfg
omit hcfg in
theorem jobsOf_eq (k : ℕ) (i : ℕ) (hi : i < cnt cfg k) :
    jobsOf cfg k i = ((cfg.getD k [])[i]'hi).1 := by
  unfold jobsOf; rw [List.getD_eq_getElem _ _ hi]
omit hcfg in
theorem entry_mem (k : Fin P.len) (i : ℕ) (hi : i < cnt cfg k) : (cfg.getD k [])[i]'hi ∈ cfg.getD k [] :=
  List.getElem_mem _
theorem entry_config (k : Fin P.len) (i : ℕ) (hi : i < cnt cfg k) :
    jobsF I.n (jobsOf cfg k i) ∈ P.configs K k := by
  rw [(hcfg.2 k).2.1]
  exact ⟨_, entry_mem k i hi, by rw [jobsOf_eq k i hi]⟩
theorem entry_surj (k : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K k) :
    ∃ i, ∃ hi : i < cnt cfg k, jobsF I.n (jobsOf cfg k i) = C := by
  rw [(hcfg.2 k).2.1] at hC
  obtain ⟨c, hc, rfl⟩ := hC
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  exact ⟨i, hi, by rw [jobsOf_eq k i hi]⟩
theorem entry_inj (k : Fin P.len) (i i' : ℕ) (hi : i < cnt cfg k) (hi' : i' < cnt cfg k)
    (h : jobsF I.n (jobsOf cfg k i) = jobsF I.n (jobsOf cfg k i')) : i = i' := by
  have hnd := (hcfg.2 k).1
  rw [jobsOf_eq k i hi, jobsOf_eq k i' hi'] at h
  have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := by rw [List.length_map]; exact hi)
    (hj := by rw [List.length_map]; exact hi')).1 (by simpa using h)
  exact this
theorem entry_props (k : Fin P.len) (i : ℕ) (hi : i < cnt cfg k) :
    (jobsOf cfg k i).Nodup ∧ (∀ j ∈ jobsOf cfg k i, j < I.n) ∧
      P.WitnessIn k (jobsF I.n (jobsOf cfg k i)) (schedOf I ((cfg.getD k [])[i]'hi).2) := by
  rw [jobsOf_eq k i hi]
  have := (hcfg.2 k).2.2 _ (entry_mem k i hi)
  exact ⟨this.1, this.2.1, this.2.2.1⟩
theorem entry_card (k : Fin P.len) (i : ℕ) (hi : i < cnt cfg k) :
    (jobsF I.n (jobsOf cfg k i)).card = (jobsOf cfg k i).length := by
  obtain ⟨hnd, hlt, -⟩ := entry_props hcfg k i hi
  have hmap : (jobsF I.n (jobsOf cfg k i)).map ⟨Fin.val, Fin.val_injective⟩ = (jobsOf cfg k i).toFinset := by
    ext j
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (mem_jobsF _ _ x).1 hx
    · intro hj; exact ⟨⟨j, hlt j hj⟩, (mem_jobsF _ _ _).2 hj, rfl⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, List.toFinset_card_of_nodup hnd]
end Entries
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable {I : Instance} {P : Partition I.T} {K : ℕ} {cfg : CfgL}
theorem disjL_iff (a b : List ℕ) : disjL a b = true ↔ ∀ j ∈ a, j ∉ b := by
  simp [disjL, List.all_eq_true]
theorem disj_jobsF (n : ℕ) (a b : List ℕ) (ha : ∀ j ∈ a, j < n) :
    Disjoint (jobsF n a) (jobsF n b) ↔ disjL a b = true := by
  rw [disjL_iff, Finset.disjoint_left]
  constructor
  · intro h j hj hjb
    exact h ((mem_jobsF n a ⟨j, ha j hj⟩).2 hj) ((mem_jobsF n b ⟨j, ha j hj⟩).2 hjb)
  · intro h x hx hxb
    exact h x ((mem_jobsF n a x).1 hx) ((mem_jobsF n b x).1 hxb)
theorem tupleOf_eq (Ul t : List ℕ) (hU : Ul.Nodup) (B : Fin P.len) :
    tupleOf (I := I) (P := P) cfg Ul t B =
      if (B : ℕ) ∈ Ul then jobsF I.n (jobsOf cfg B (t.getD (Ul.idxOf (B : ℕ)) 0)) else ∅ := by
  split_ifs with h
  · exact tupleOf_at Ul t hU _ (List.idxOf_lt_length_of_mem h) B (List.getElem_idxOf _)
  · exact tupleOf_notMem Ul t B h
theorem tupleOf_sl (U : Finset (Fin P.len)) (t : List ℕ) (B : Fin P.len) :
    tupleOf (I := I) (P := P) cfg (sl U) t B =
      if B ∈ U then jobsF I.n (jobsOf cfg B (t.getD ((sl U).idxOf (B : ℕ)) 0)) else ∅ := by
  rw [tupleOf_eq _ _ (sl_nodup U)]; simp only [mem_sl_fin]
theorem valid_at {U : Finset (Fin P.len)} {t : List ℕ} (ht : t ∈ tupsRaw cfg (sl U)) (p : ℕ)
    (hp : p < (sl U).length) : t.getD p 0 < cnt cfg ((sl U)[p]) := by
  obtain ⟨hl, hv⟩ := (mem_tupsRaw cfg _ _).1 ht
  have hp' : p < t.length := hl ▸ hp
  have := hv p hp'
  rw [List.getD_eq_getElem _ _ hp', ← List.getD_eq_getElem (sl U) 0 hp]
  exact this
theorem valid_idx {U : Finset (Fin P.len)} {t : List ℕ} (ht : t ∈ tupsRaw cfg (sl U)) (B : Fin P.len)
    (hB : B ∈ U) : t.getD ((sl U).idxOf (B : ℕ)) 0 < cnt cfg B := by
  have hm := (mem_sl_fin U B).2 hB
  have := valid_at ht _ (List.idxOf_lt_length_of_mem hm)
  rwa [List.getElem_idxOf] at this
section
variable (hcfg : CfgOK I P K cfg)
include hcfg
theorem tInj (U : Finset (Fin P.len)) {t t' : List ℕ} (ht : t ∈ tupsRaw cfg (sl U))
    (ht' : t' ∈ tupsRaw cfg (sl U))
    (h : tupleOf (I := I) (P := P) cfg (sl U) t = tupleOf cfg (sl U) t') : t = t' := by
  have hl := ((mem_tupsRaw cfg _ _).1 ht).1
  have hl' := ((mem_tupsRaw cfg _ _).1 ht').1
  apply List.ext_getElem (hl.trans hl'.symm)
  intro p hp hp'
  have hpU : p < (sl U).length := hl ▸ hp
  have hb := sl_lt U _ (List.getElem_mem hpU)
  have e := congrFun h ⟨_, hb⟩
  rw [tupleOf_at _ _ (sl_nodup U) p hpU _ rfl, tupleOf_at _ _ (sl_nodup U) p hpU _ rfl] at e
  have := entry_inj hcfg ⟨_, hb⟩ _ _ (valid_at ht p hpU) (valid_at ht' p hpU) e
  rwa [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp'] at this
theorem tOmega (U : Finset (Fin P.len)) {t : List ℕ} (ht : t ∈ tupsRaw cfg (sl U)) :
    tupleOf (I := I) (P := P) cfg (sl U) t ∈ Omega (fun B => P.configs K B) U ↔
      djB cfg (sl U) t = true := by
  have hl := ((mem_tupsRaw cfg _ _).1 ht).1
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and]
  have hA : ∀ B, B ∉ U → tupleOf (I := I) (P := P) cfg (sl U) t B = ∅ := fun B hB => by
    rw [tupleOf_sl, if_neg hB]
  have hB : ∀ B ∈ U, tupleOf (I := I) (P := P) cfg (sl U) t B ∈ P.configs K B := fun B hB => by
    rw [tupleOf_sl, if_pos hB]; exact entry_config hcfg B _ (valid_idx ht B hB)
  refine Iff.trans (and_iff_right hA) (Iff.trans (and_iff_right hB) ?_)
  unfold djB
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h p hp p' hp'
    by_cases hpp : p = p'
    · exact Or.inl hpp
    right
    have hb := sl_lt U _ (List.getElem_mem hp)
    have hb' := sl_lt U _ (List.getElem_mem hp')
    have hne : (⟨_, hb⟩ : Fin P.len) ≠ ⟨_, hb'⟩ := fun e => hpp
      ((List.Nodup.getElem_inj_iff (sl_nodup U)).1 (Fin.mk.inj_iff.1 e))
    have := h ⟨_, hb⟩ ((mem_sl_fin U _).1 (List.getElem_mem hp)) ⟨_, hb'⟩
      ((mem_sl_fin U _).1 (List.getElem_mem hp')) hne
    rw [tupleOf_at _ _ (sl_nodup U) p hp _ rfl, tupleOf_at _ _ (sl_nodup U) p' hp' _ rfl] at this
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp']
    exact (disj_jobsF _ _ _ (entry_props hcfg ⟨_, hb⟩ _ (valid_at ht p hp)).2.1).1 this
  · intro h B hBU B' hB'U hne
    have hm := (mem_sl_fin U B).2 hBU
    have hm' := (mem_sl_fin U B').2 hB'U
    have hp := List.idxOf_lt_length_of_mem hm
    have hp' := List.idxOf_lt_length_of_mem hm'
    rw [tupleOf_sl, if_pos hBU, tupleOf_sl, if_pos hB'U]
    rcases h _ hp _ hp' with e | e
    · exact absurd (Fin.ext (by
        have h1 := List.getElem_idxOf hp
        have h2 := List.getElem_idxOf hp'
        simp only [e] at h1
        exact h1.symm.trans h2)) hne
    · rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp', List.getElem_idxOf,
        List.getElem_idxOf] at e
      exact (disj_jobsF _ _ _ (entry_props hcfg B _ (valid_idx ht B hBU)).2.1).2 e
noncomputable def ci (cfg : CfgL) (n : ℕ) (b : ℕ) (A : Finset (Fin n)) : ℕ :=
  if h : ∃ i < cnt cfg b, jobsF n (jobsOf cfg b i) = A then Classical.choose h else 0
omit hcfg in
theorem ci_spec (n : ℕ) (b : ℕ) (A : Finset (Fin n)) (h : ∃ i < cnt cfg b, jobsF n (jobsOf cfg b i) = A) :
    ci cfg n b A < cnt cfg b ∧ jobsF n (jobsOf cfg b (ci cfg n b A)) = A := by
  unfold ci; rw [dif_pos h]; exact Classical.choose_spec h
theorem tSurj (U : Finset (Fin P.len)) (C : Tuple I P) (hC : C ∈ Omega (fun B => P.configs K B) U) :
    ∃ t ∈ tups cfg (sl U), tupleOf cfg (sl U) t = C := by
  have hC' := hC
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
  obtain ⟨h0, h1, -⟩ := hC'
  have hex : ∀ B ∈ U, ∃ i < cnt cfg B, jobsF I.n (jobsOf cfg B i) = C B := fun B hB => by
    obtain ⟨i, hi, e⟩ := entry_surj hcfg B _ (h1 B hB); exact ⟨i, hi, e⟩
  set t := (sl U).map (fun b => ci cfg I.n b (atN C b)) with htdef
  have hat : ∀ B : Fin P.len, atN C (B : ℕ) = C B := fun B => by simp [atN, B.2]
  have ht : t ∈ tupsRaw cfg (sl U) := by
    rw [mem_tupsRaw]
    refine ⟨by simp [t], fun p hp => ?_⟩
    have hp' : p < (sl U).length := by simpa [t] using hp
    have hb := sl_lt U _ (List.getElem_mem hp')
    have hBU := (mem_sl_fin U ⟨_, hb⟩).1 (List.getElem_mem hp')
    simp only [t, List.getElem_map, List.getD_eq_getElem _ _ hp']
    have e : atN C (sl U)[p] = C ⟨_, hb⟩ := hat ⟨_, hb⟩
    rw [e]; exact (ci_spec I.n _ _ (hex _ hBU)).1
  have heq : tupleOf cfg (sl U) t = C := by
    funext B
    rw [tupleOf_sl]
    split_ifs with hB
    · have hm := (mem_sl_fin U B).2 hB
      have hp := List.idxOf_lt_length_of_mem hm
      rw [List.getD_eq_getElem _ _ (by simpa [t] using hp)]
      simp only [t, List.getElem_map, List.getElem_idxOf]
      rw [hat]
      exact (ci_spec I.n _ _ (hex B hB)).2
    · exact (h0 B hB).symm
  refine ⟨t, ?_, heq⟩
  simp only [tups, List.mem_filter]
  exact ⟨ht, (tOmega hcfg U ht).1 (heq ▸ hC)⟩
theorem sum_Omega (U : Finset (Fin P.len)) (g : Tuple I P → ℝ) :
    ∑ C ∈ Omega (fun B => P.configs K B) U, g C =
      ∑ t ∈ (tups cfg (sl U)).toFinset, g (tupleOf cfg (sl U) t) := by
  have hrw : Omega (fun B => P.configs K B) U = (tups cfg (sl U)).toFinset.image (tupleOf cfg (sl U)) := by
    ext C
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · intro hC; exact tSurj hcfg U C hC
    · rintro ⟨t, ht, rfl⟩
      simp only [tups, List.mem_filter] at ht
      exact (tOmega hcfg U ht.1).2 ht.2
  rw [hrw, Finset.sum_image]
  intro t ht t' ht' e
  simp only [Finset.mem_coe, List.mem_toFinset, tups, List.mem_filter] at ht ht'
  exact tInj hcfg U ht.1 ht'.1 e
end
theorem restr_valid {U V : Finset (Fin P.len)} (hVU : V ⊆ U) {t : List ℕ} (ht : t ∈ tupsRaw cfg (sl U)) :
    restr (sl U) (sl V) t ∈ tupsRaw cfg (sl V) := by
  rw [mem_tupsRaw]
  refine ⟨by simp [restr], fun q hq => ?_⟩
  have hq' : q < (sl V).length := by simpa [restr] using hq
  have hb := sl_lt V _ (List.getElem_mem hq')
  have hBV := (mem_sl_fin V ⟨_, hb⟩).1 (List.getElem_mem hq')
  simp only [restr, List.getElem_map, List.getD_eq_getElem _ _ hq']
  exact valid_idx ht ⟨_, hb⟩ (hVU hBV)
theorem tRestr {U V : Finset (Fin P.len)} (hVU : V ⊆ U) (t : List ℕ) :
    restrictT V (tupleOf (I := I) (P := P) cfg (sl U) t) =
      tupleOf cfg (sl V) (restr (sl U) (sl V) t) := by
  funext B
  unfold restrictT
  rw [tupleOf_sl, tupleOf_sl]
  by_cases hB : B ∈ V
  · rw [if_pos hB, if_pos (hVU hB), if_pos hB]
    have hm := (mem_sl_fin V B).2 hB
    have hq := List.idxOf_lt_length_of_mem hm
    have e : (restr (sl U) (sl V) t).getD ((sl V).idxOf (B : ℕ)) 0 = t.getD ((sl U).idxOf (B : ℕ)) 0 := by
      rw [List.getD_eq_getElem _ _ (by simpa [restr] using hq)]
      simp only [restr, List.getElem_map, List.getElem_idxOf]
    rw [e]
  · rw [if_neg hB, if_neg hB]
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable (cfg : CfgL) (n : ℕ)
theorem mem_rows_norm (U : List ℕ) (hU : U ∈ Us cfg.length) (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    (rowNorm cfg U sgn, sgn) ∈ rows cfg n := by
  unfold rows
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rw [List.mem_flatMap]
  refine ⟨U, hU, ?_⟩
  rcases hs with rfl | rfl <;> simp
theorem mem_rows_job (j : ℕ) (hj : j < n) : (rowJob cfg j, 1) ∈ rows cfg n := by
  unfold rows
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [List.mem_map]; exact ⟨j, List.mem_range.2 hj, rfl⟩
theorem mem_rows_marg (U V tV : List ℕ) (hU : U ∈ Us cfg.length) (hV : V ∈ subs cfg.length U)
    (htV : tV ∈ tups cfg V) (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    (rowMarg cfg U V tV sgn, 0) ∈ rows cfg n := by
  unfold rows
  refine List.mem_append_right _ ?_
  simp only [List.mem_flatMap]
  refine ⟨U, hU, V, hV, tV, htV, ?_⟩
  rcases hs with rfl | rfl <;> simp
theorem subs_mem_Us {U V : List ℕ} (h : V ∈ subs cfg.length U) : V ∈ Us cfg.length :=
  (List.mem_filter.1 h).1
structure WOK (W : Key → ℚ) : Prop where
  nonneg : ∀ k, 0 ≤ W k
  off : ∀ k, k ∉ keys cfg → W k = 0
  norm : ∀ U ∈ Us cfg.length, ∑ t ∈ (tups cfg U).toFinset, W (U, t) = 1
  marg : ∀ U ∈ Us cfg.length, ∀ V ∈ subs cfg.length U, ∀ tV ∈ tups cfg V,
    ∑ t ∈ (tups cfg U).toFinset.filter (fun t => restr U V t = tV), W (U, t) = W (V, tV)
  job : ∀ j < n, ∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
    (if j ∈ jobsOf cfg b i then W ([b], [i]) else 0) ≤ 1
theorem lpData_len : (lpData cfg n).2.2.length = (keys cfg).length := by
  simp [lpData, obj]
theorem mem_of_lookup {β : Type} : ∀ (l : List (Key × β)) (k : Key) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', b) :: l, k, v, h => by
    by_cases hk : k = k'
    · subst hk; rw [lookup_cons_self] at h; cases h; exact List.mem_cons_self
    · rw [lookup_cons_ne _ _ hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup l k v h)
theorem valQ_nonneg (ks : List Key) (x : List ℚ) (hx : ∀ v ∈ x, 0 ≤ v) (k : Key) : 0 ≤ valQ ks x k := by
  unfold valQ
  cases h : (ks.zip x).lookup k with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    apply hx
    exact (List.of_mem_zip (mem_of_lookup _ _ _ h)).2
theorem wok_of_feas (x : List ℚ)
    (h : LPS.Feas (lpData cfg n).1 (lpData cfg n).2.1 (lpData cfg n).2.2.length x) :
    WOK cfg n (valQ (keys cfg) x) := by
  rw [lpData_len] at h
  unfold lpData at h
  rw [feas_rows] at h
  obtain ⟨hlen, hnn, hr⟩ := h
  refine ⟨valQ_nonneg _ _ hnn, fun k hk => by simp [valQ, lookup_zip_notMem _ _ _ hk], ?_, ?_, ?_⟩
  · intro U hU
    have h1 := hr _ (mem_rows_norm cfg n U hU 1 (Or.inl rfl))
    have h2 := hr _ (mem_rows_norm cfg n U hU (-1) (Or.inr rfl))
    simp only at h1 h2
    rw [dot_rowNorm cfg x hlen U hU] at h1 h2
    push_cast at h1 h2
    linarith
  · intro U hU V hV tV htV
    have hk : (V, tV) ∈ keys cfg := (mem_keys cfg _).2 ⟨subs_mem_Us cfg hV, htV⟩
    have h1 := hr _ (mem_rows_marg cfg n U V tV hU hV htV 1 (Or.inl rfl))
    have h2 := hr _ (mem_rows_marg cfg n U V tV hU hV htV (-1) (Or.inr rfl))
    simp only at h1 h2
    rw [dot_rowMarg cfg x hlen U V tV hU hk] at h1 h2
    push_cast at h1 h2
    linarith
  · intro j hj
    have h1 := hr _ (mem_rows_job cfg n j hj)
    simp only at h1
    rw [dot_rowJob cfg x hlen] at h1
    exact_mod_cast h1
theorem valQ_map (W : Key → ℚ) (hoff : ∀ k, k ∉ keys cfg → W k = 0) (k : Key) :
    valQ (keys cfg) ((keys cfg).map W) k = W k := by
  by_cases hk : k ∈ keys cfg
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    unfold valQ
    rw [lookup_zip_getElem _ (keys_nodup cfg) _ (by simp) i hi]
    simp [List.getElem?_eq_getElem hi]
  · simp [valQ, lookup_zip_notMem _ _ _ hk, hoff k hk]
theorem feas_of_wok (W : Key → ℚ) (h : WOK cfg n W) :
    LPS.Feas (lpData cfg n).1 (lpData cfg n).2.1 (lpData cfg n).2.2.length ((keys cfg).map W) := by
  rw [lpData_len]
  unfold lpData
  rw [feas_rows]
  have hlen : ((keys cfg).map W).length = (keys cfg).length := by simp
  have hv := valQ_map cfg W h.off
  refine ⟨hlen, fun v hv' => ?_, fun r hr => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv'; exact h.nonneg k
  · unfold rows at hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range,
      List.not_mem_nil, or_false] at hr
    rcases hr with (⟨U, hU, rfl | rfl⟩ | ⟨j, hj, rfl⟩) | ⟨U, hU, V, hV, tV, htV, rfl | rfl⟩
    · simp only; rw [dot_rowNorm cfg _ hlen U hU]; simp only [hv, h.norm U hU]; norm_num
    · simp only; rw [dot_rowNorm cfg _ hlen U hU]; simp only [hv, h.norm U hU]; norm_num
    · simp only; rw [dot_rowJob cfg _ hlen]; simp only [hv]; exact_mod_cast h.job j hj
    · have hk : (V, tV) ∈ keys cfg := (mem_keys cfg _).2 ⟨subs_mem_Us cfg hV, htV⟩
      simp only; rw [dot_rowMarg cfg _ hlen U V tV hU hk]; simp only [hv, h.marg U hU V hV tV htV]; norm_num
    · have hk : (V, tV) ∈ keys cfg := (mem_keys cfg _).2 ⟨subs_mem_Us cfg hV, htV⟩
      simp only; rw [dot_rowMarg cfg _ hlen U V tV hU hk]; simp only [hv, h.marg U hU V hV tV htV]; norm_num
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable {I : Instance} {P : Partition I.T} {K : ℕ} {cfg : CfgL}
noncomputable def piF (cfg : CfgL) (W : Key → ℚ) (U : Finset (Fin P.len)) (C : Tuple I P) : ℝ :=
  if h : ∃ t ∈ tupsRaw cfg (sl U), tupleOf cfg (sl U) t = C then (W (sl U, Classical.choose h) : ℝ) else 0
noncomputable def xF (cfg : CfgL) (W : Key → ℚ) (k : Fin P.len) (C : Finset (Fin I.n)) : ℝ :=
  piF cfg W {k} (singleT k C)
noncomputable def storeF (I : Instance) (cfg : CfgL) (k : ℕ) (C : Finset (Fin I.n)) : Sched I :=
  if ∃ i < cnt cfg k, jobsF I.n (jobsOf cfg k i) = C then
    schedOf I ((cfg.getD k []).getD (ci cfg I.n k C) ([], [])).2 else fun _ => none
section
variable (W : Key → ℚ) (hW : WOK cfg I.n W)
include hW in
theorem piF_nonneg (U : Finset (Fin P.len)) (C : Tuple I P) : 0 ≤ piF cfg W U C := by
  unfold piF; split_ifs
  · exact_mod_cast hW.nonneg _
  · exact le_refl _
variable (hcfg : CfgOK I P K cfg)
include hcfg
omit hW in
theorem piF_tuple (U : Finset (Fin P.len)) (t : List ℕ) (ht : t ∈ tupsRaw cfg (sl U)) :
    piF cfg W U (tupleOf cfg (sl U) t) = W (sl U, t) := by
  unfold piF
  have h : ∃ t' ∈ tupsRaw cfg (sl U), tupleOf (I := I) (P := P) cfg (sl U) t' = tupleOf cfg (sl U) t := ⟨t, ht, rfl⟩
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  rw [tInj hcfg U hs.1 ht hs.2]
include hW in
theorem piF_supp (U : Finset (Fin P.len)) (C : Tuple I P) (hC : C ∉ Omega (fun B => P.configs K B) U) :
    piF cfg W U C = 0 := by
  unfold piF
  split_ifs with h
  · have hs := Classical.choose_spec h
    have hnd : djB cfg (sl U) (Classical.choose h) = false := by
      by_contra hc
      exact hC (hs.2 ▸ (tOmega hcfg U hs.1).2 (by simpa using hc))
    have : (sl U, Classical.choose h) ∉ keys cfg := by
      rw [mem_keys]; rintro ⟨-, h2⟩
      simp only [tups, List.mem_filter] at h2
      rw [hnd] at h2; exact Bool.false_ne_true h2.2
    rw [hW.off _ this]; simp
  · rfl
omit hW hcfg in
theorem singleT_eq (k : Fin P.len) (i : ℕ) :
    singleT (I := I) k (jobsF I.n (jobsOf cfg k i)) = tupleOf cfg (sl {k}) [i] := by
  funext B
  rw [tupleOf_sl]
  unfold singleT
  by_cases h : B = k
  · subst h; simp [sl_singleton]
  · rw [if_neg h, if_neg (by simpa using h)]
omit hW in
theorem xF_entry (k : Fin P.len) (i : ℕ) (hi : i < cnt cfg k) :
    xF cfg W k (jobsF I.n (jobsOf cfg k i)) = W ([k], [i]) := by
  unfold xF
  rw [singleT_eq, piF_tuple W hcfg, sl_singleton]
  rw [sl_singleton, mem_tupsRaw]
  refine ⟨rfl, fun p hp => ?_⟩
  simp at hp; subst hp; simpa using hi
omit hW in
theorem configs_eq (k : Fin P.len) :
    P.configs K k = (Finset.range (cnt cfg k)).image (fun i => jobsF I.n (jobsOf cfg k i)) := by
  ext C
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro hC; obtain ⟨i, hi, e⟩ := entry_surj hcfg k C hC; exact ⟨i, hi, e⟩
  · rintro ⟨i, hi, rfl⟩; exact entry_config hcfg k i hi
omit hW in
theorem sum_configs {β : Type} [AddCommMonoid β] (k : Fin P.len) (g : Finset (Fin I.n) → β) :
    ∑ C ∈ P.configs K k, g C = ∑ i ∈ Finset.range (cnt cfg k), g (jobsF I.n (jobsOf cfg k i)) := by
  rw [configs_eq hcfg, Finset.sum_image]
  intro i hi i' hi' e
  exact entry_inj hcfg k i i' (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e
include hW in
theorem xF_supp (k : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∉ P.configs K k) : xF cfg W k C = 0 := by
  unfold xF
  apply piF_supp W hW hcfg
  intro h
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have := h.2.1 k (Finset.mem_singleton_self k)
  simp [singleT] at this
  exact hC this
omit hcfg in
theorem tups_single (k : Fin P.len) :
    (tups cfg [(k : ℕ)]).toFinset = (Finset.range (cnt cfg k)).image (fun i => [i]) := by
  ext t
  simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h; obtain ⟨i, hi, rfl⟩ := mem_tups_single cfg h; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact single_mem_tups cfg k i hi
include hW in
theorem xF_sum (k : Fin P.len) : ∑ C ∈ P.configs K k, xF cfg W k C = 1 := by
  rw [sum_configs hcfg]
  rw [Finset.sum_congr rfl fun i hi => xF_entry W hcfg k i (Finset.mem_range.1 hi)]
  have hk : (k : ℕ) < cfg.length := by rw [hcfg.1]; exact k.2
  have := hW.norm [(k : ℕ)] (single_mem_Us cfg hk)
  rw [tups_single, Finset.sum_image (fun a _ b _ h => by simpa using h)] at this
  exact_mod_cast this
include hW in
theorem xF_job (j : Fin I.n) :
    ∑ k, ∑ C ∈ (P.configs K k).filter (fun C => j ∈ C), xF cfg W k C ≤ 1 := by
  have e : ∀ k : Fin P.len, ∑ C ∈ (P.configs K k).filter (fun C => j ∈ C), xF cfg W k C =
      ∑ i ∈ Finset.range (cnt cfg k), (if (j : ℕ) ∈ jobsOf cfg k i then ((W ([k], [i]) : ℚ) : ℝ) else 0) := by
    intro k
    rw [Finset.sum_filter, sum_configs hcfg]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_jobsF]
    rw [xF_entry W hcfg k i (Finset.mem_range.1 hi)]
  rw [Finset.sum_congr rfl fun k _ => e k]
  rw [Fin.sum_univ_eq_sum_range (fun b => ∑ i ∈ Finset.range (cnt cfg b),
    (if (j : ℕ) ∈ jobsOf cfg b i then ((W ([b], [i]) : ℚ) : ℝ) else 0)) P.len]
  rw [← hcfg.1]
  have := hW.job j j.2
  have h2 : ((∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
      (if (j : ℕ) ∈ jobsOf cfg b i then W ([b], [i]) else 0) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast this
  push_cast [apply_ite] at h2
  simpa using h2
omit hW in
theorem storeF_ok (k : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K k) :
    P.WitnessIn k C (storeF I cfg k C) := by
  obtain ⟨i, hi, e⟩ := entry_surj hcfg k C hC
  have h : ∃ i < cnt cfg k, jobsF I.n (jobsOf cfg k i) = C := ⟨i, hi, e⟩
  unfold storeF
  rw [if_pos h]
  obtain ⟨h1, h2⟩ := ci_spec I.n _ _ h
  have := (entry_props hcfg k _ h1).2.2
  rw [h2] at this
  rwa [List.getD_eq_getElem _ _ h1]
omit hW in
theorem storeF_entry (k : Fin P.len) (i : ℕ) (hi : i < cnt cfg k) :
    storeF I cfg k (jobsF I.n (jobsOf cfg k i)) = schedOf I ((cfg.getD k [])[i]'hi).2 := by
  have h : ∃ i' < cnt cfg k, jobsF I.n (jobsOf cfg k i') = jobsF I.n (jobsOf cfg k i) := ⟨i, hi, rfl⟩
  unfold storeF
  rw [if_pos h]
  obtain ⟨h1, h2⟩ := ci_spec I.n _ _ h
  have := entry_inj hcfg k _ _ h1 hi h2
  rw [List.getD_eq_getElem _ _ h1]
  simp only [this]
noncomputable def solOf : ConfigSol I P K where
  x := xF cfg W
  x_nonneg k C := piF_nonneg W hW _ _
  x_supp k C hC := xF_supp W hW hcfg k C hC
  x_sum k := xF_sum W hW hcfg k
  store k C := storeF I cfg k C
  store_ok k C hC := storeF_ok hcfg k C hC
  job_le j := xF_job W hW hcfg j
theorem solOf_F : (solOf W hW hcfg).F =
    ((∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
      ((jobsOf cfg b i).length : ℚ) * W ([b], [i]) : ℚ) : ℝ) := by
  unfold ConfigSol.F ConfigSol.yj ConfigSol.y
  rw [Finset.sum_comm]
  have e : ∀ k : Fin P.len, ∑ j, ∑ C ∈ (P.configs K k).filter (fun C => j ∈ C), (solOf W hW hcfg).x k C =
      ∑ i ∈ Finset.range (cnt cfg k),
        (((jobsOf cfg k i).length : ℚ) : ℝ) * ((W ([k], [i]) : ℚ) : ℝ) := by
    intro k
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, sum_configs hcfg]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j => j ∈ jobsF I.n (jobsOf cfg k i)) = jobsF I.n (jobsOf cfg k i) := by
      ext; simp
    rw [hc, entry_card hcfg k i (Finset.mem_range.1 hi)]
    show _ * xF cfg W k _ = _
    rw [xF_entry W hcfg k i (Finset.mem_range.1 hi)]
    push_cast; ring
  rw [Finset.sum_congr rfl fun k _ => e k]
  rw [Fin.sum_univ_eq_sum_range (fun b => ∑ i ∈ Finset.range (cnt cfg b),
    (((jobsOf cfg b i).length : ℚ) : ℝ) * ((W ([b], [i]) : ℚ) : ℝ)) P.len, ← hcfg.1]
  push_cast; rfl
noncomputable def piOf : Finset (Fin P.len) → Tuple I P → ℝ := piF cfg W
theorem fullConsistent : (solOf W hW hcfg).FullConsistent (piF cfg W) := by
  refine ⟨piF_nonneg W hW, piF_supp W hW hcfg, ?_, ?_, fun B A _ => rfl⟩
  · intro U hU h3
    rw [sum_Omega hcfg]
    have hUs := sl_mem_Us hcfg.1 U (Finset.card_pos.2 hU) h3
    rw [Finset.sum_congr rfl fun t ht => piF_tuple W hcfg U t (by
      simp only [List.mem_toFinset, tups, List.mem_filter] at ht; exact ht.1)]
    exact_mod_cast hW.norm _ hUs
  · intro U V hV hVU h3 D hD
    obtain ⟨tV, htV, rfl⟩ := tSurj hcfg V D hD
    have htV' : tV ∈ tupsRaw cfg (sl V) := by simp only [tups, List.mem_filter] at htV; exact htV.1
    rw [Finset.sum_filter, sum_Omega hcfg, piF_tuple W hcfg V tV htV']
    have hUs := sl_mem_Us hcfg.1 U (by have := Finset.card_lt_card hVU; have := Finset.card_pos.2 hV; omega) h3
    have hVs := sl_mem_Us hcfg.1 V (Finset.card_pos.2 hV)
      (by have := Finset.card_lt_card hVU; omega)
    have hsub : sl V ∈ subs cfg.length (sl U) := by
      simp only [subs, List.mem_filter, hVs, true_and, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      refine ⟨fun e => hVU.ne (sl_inj e), fun b hb => ?_⟩
      have hb' := sl_lt V b hb
      have := (mem_sl_fin V ⟨b, hb'⟩).1 hb
      exact (mem_sl_fin U ⟨b, hb'⟩).2 (hVU.1 this)
    rw [← hW.marg _ hUs _ hsub _ htV, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ∈ tupsRaw cfg (sl U) := by
      simp only [List.mem_toFinset, tups, List.mem_filter] at ht; exact ht.1
    rw [tRestr hVU.1, piF_tuple W hcfg U t ht']
    have : tupleOf (I := I) (P := P) cfg (sl V) (restr (sl U) (sl V) t) = tupleOf cfg (sl V) tV ↔
        restr (sl U) (sl V) t = tV :=
      ⟨fun e => tInj hcfg V (restr_valid hVU.1 ht') htV' e, fun e => e ▸ rfl⟩
    simp only [this]
    split_ifs <;> simp
end
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable {I : Instance} {P : Partition I.T} {K : ℕ} {cfg : CfgL}
noncomputable def ioF (cfg : CfgL) (Cb : Fin P.len → Finset (Fin I.n)) (b : ℕ) : ℕ :=
  ci cfg I.n b (atN Cb b)
noncomputable def ZF (cfg : CfgL) (Cb : Fin P.len → Finset (Fin I.n)) (k : Key) : ℚ :=
  if k ∈ keys cfg ∧ k.2 = k.1.map (ioF cfg Cb) then 1 else 0
theorem restr_map (U V : List ℕ) (f : ℕ → ℕ) (h : ∀ B ∈ V, B ∈ U) :
    restr U V (U.map f) = V.map f := by
  unfold restr
  refine List.map_congr_left fun B hB => ?_
  have hp := List.idxOf_lt_length_of_mem (h B hB)
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_idxOf]
section
variable (hcfg : CfgOK I P K cfg) (Cb : Fin P.len → Finset (Fin I.n))
  (hC : ∀ k, Cb k ∈ P.configs K k) (hD : ∀ k k', k ≠ k' → Disjoint (Cb k) (Cb k'))
include hcfg hC
theorem io_spec (b : ℕ) (hb : b < P.len) :
    ioF cfg Cb b < cnt cfg b ∧ jobsF I.n (jobsOf cfg b (ioF cfg Cb b)) = Cb ⟨b, hb⟩ := by
  have hat : atN Cb b = Cb ⟨b, hb⟩ := by simp [atN, hb]
  obtain ⟨i, hi, e⟩ := entry_surj hcfg ⟨b, hb⟩ _ (hC ⟨b, hb⟩)
  have := ci_spec (cfg := cfg) I.n b (atN Cb b) ⟨i, hi, by rw [hat]; exact e⟩
  unfold ioF; rw [← hat]; exact this
include hD in
theorem map_io_mem (U : List ℕ) (hU : U ∈ Us cfg.length) : U.map (ioF cfg Cb) ∈ tups cfg U := by
  obtain ⟨hpw, hlt, -, -⟩ := (mem_Us _ _).1 hU
  have hlt' : ∀ b ∈ U, b < P.len := fun b hb => hcfg.1 ▸ hlt b hb
  simp only [tups, List.mem_filter]
  refine ⟨(mem_tupsRaw cfg _ _).2 ⟨by simp, fun p hp => ?_⟩, ?_⟩
  · have hp' : p < U.length := by simpa using hp
    simp only [List.getElem_map, List.getD_eq_getElem _ _ hp']
    exact (io_spec hcfg Cb hC _ (hlt' _ (List.getElem_mem hp'))).1
  · unfold djB
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    intro p hp p' hp'
    by_cases hpp : p = p'
    · exact Or.inl hpp
    right
    have hb := hlt' _ (List.getElem_mem hp)
    have hb' := hlt' _ (List.getElem_mem hp')
    have hnd : U.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
    have hne : (⟨_, hb⟩ : Fin P.len) ≠ ⟨_, hb'⟩ := fun e => hpp
      ((List.Nodup.getElem_inj_iff hnd).1 (Fin.mk.inj_iff.1 e))
    have hd := hD _ _ hne
    rw [← (io_spec hcfg Cb hC _ hb).2, ← (io_spec hcfg Cb hC _ hb').2] at hd
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp',
      List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ (by simpa using hp')]
    simp only [List.getElem_map]
    exact (disj_jobsF _ _ _ (entry_props hcfg ⟨_, hb⟩ _ (io_spec hcfg Cb hC _ hb).1).2.1).1 hd
omit hcfg hC in
theorem Z_single (b i : ℕ) (hb : b < cfg.length) (hi : i < cnt cfg b) :
    ZF cfg Cb ([b], [i]) = if i = ioF cfg Cb b then 1 else 0 := by
  unfold ZF
  have hk : ([b], [i]) ∈ keys cfg := (mem_keys cfg _).2 ⟨single_mem_Us cfg hb, single_mem_tups cfg b i hi⟩
  simp [hk]
include hD in
theorem wok_Z : WOK cfg I.n (ZF cfg Cb) := by
  have hkU : ∀ U t, U ∈ Us cfg.length → t ∈ tups cfg U → (U, t) ∈ keys cfg :=
    fun U t hU ht => (mem_keys cfg _).2 ⟨hU, ht⟩
  refine ⟨fun k => by unfold ZF; split_ifs <;> norm_num, fun k hk => by simp [ZF, hk], ?_, ?_, ?_⟩
  · intro U hU
    rw [Finset.sum_congr rfl fun t ht => (show ZF cfg Cb (U, t) = if t = U.map (ioF cfg Cb) then 1 else 0 by
      unfold ZF; simp [hkU U t hU (List.mem_toFinset.1 ht)])]
    rw [Finset.sum_ite_eq']
    simp [map_io_mem hcfg Cb hC hD U hU]
  · intro U hU V hV tV htV
    have hVU : ∀ B ∈ V, B ∈ U := by
      intro B hB
      have := (List.mem_filter.1 hV).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      exact this.2 B hB
    rw [Finset.sum_congr rfl fun t ht => (show ZF cfg Cb (U, t) = if t = U.map (ioF cfg Cb) then 1 else 0 by
      unfold ZF; simp [hkU U t hU (List.mem_toFinset.1 (Finset.mem_filter.1 ht).1)])]
    rw [Finset.sum_ite_eq']
    unfold ZF
    simp only [hkU V tV (subs_mem_Us cfg hV) htV, true_and, Finset.mem_filter, List.mem_toFinset,
      map_io_mem hcfg Cb hC hD U hU, restr_map U V _ hVU]
    by_cases h : V.map (ioF cfg Cb) = tV
    · simp [h]
    · simp [h, Ne.symm h]
  · intro j hj
    have e : ∀ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
        (if j ∈ jobsOf cfg b i then ZF cfg Cb ([b], [i]) else 0) =
          if j ∈ jobsOf cfg b (ioF cfg Cb b) then 1 else 0 := by
      intro b hb
      have hb' := Finset.mem_range.1 hb
      rw [Finset.sum_congr rfl fun i hi => by rw [Z_single Cb b i hb' (Finset.mem_range.1 hi)]]
      have hio := (io_spec hcfg Cb hC b (hcfg.1 ▸ hb')).1
      rw [Finset.sum_eq_single (ioF cfg Cb b)]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.2 hio) h
    rw [Finset.sum_congr rfl e, Finset.sum_boole]
    have : ((Finset.range cfg.length).filter fun b => j ∈ jobsOf cfg b (ioF cfg Cb b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b hb b' hb'
      simp only [Finset.mem_filter, Finset.mem_range] at hb hb'
      by_contra hne
      have h1 := hb.2; have h2 := hb'.2
      have hbP : b < P.len := hcfg.1 ▸ hb.1
      have hbP' : b' < P.len := hcfg.1 ▸ hb'.1
      rw [← mem_jobsF I.n _ ⟨j, hj⟩, (io_spec hcfg Cb hC b hbP).2] at h1
      rw [← mem_jobsF I.n _ ⟨j, hj⟩, (io_spec hcfg Cb hC b' hbP').2] at h2
      exact Finset.disjoint_left.1 (hD ⟨b, hbP⟩ ⟨b', hbP'⟩ (fun e => hne (Fin.mk.inj_iff.1 e))) h1 h2
    exact_mod_cast this
theorem obj_Z : (∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
      ((jobsOf cfg b i).length : ℚ) * ZF cfg Cb ([b], [i])) = ∑ k, ((Cb k).card : ℚ) := by
  have e : ∀ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
      ((jobsOf cfg b i).length : ℚ) * ZF cfg Cb ([b], [i]) = ((atN Cb b).card : ℚ) := by
    intro b hb
    have hb' := Finset.mem_range.1 hb
    have hbP : b < P.len := hcfg.1 ▸ hb'
    rw [Finset.sum_congr rfl fun i hi => by rw [Z_single Cb b i hb' (Finset.mem_range.1 hi)]]
    have hio := io_spec hcfg Cb hC b hbP
    rw [Finset.sum_eq_single (ioF cfg Cb b)]
    · simp only [if_true, mul_one]
      have := entry_card hcfg ⟨b, hbP⟩ _ hio.1
      simp only at this
      rw [hio.2] at this
      simp [atN, hbP, this]
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.2 hio.1) h
  rw [Finset.sum_congr rfl e, hcfg.1]
  rw [← Fin.sum_univ_eq_sum_range (fun b => ((atN Cb b).card : ℚ)) P.len]
  simp [atN]
end
theorem execIn_unique (hI : I.Valid) {k k' : Fin P.len} {j : Fin I.n} {S : ℝ}
    (h : P.ExecIn k j S) (h' : P.ExecIn k' j S) : k = k' := by
  have hp : (0 : ℝ) < I.p j := by exact_mod_cast (hI j).1
  have key : ∀ a b : Fin P.len, a < b → P.ExecIn a j S → P.ExecIn b j S → False := by
    intro a b hab ha hb
    have hle : P.hi a ≤ P.lo b := by
      unfold Partition.hi Partition.lo
      apply P.pt_mono.monotone
      rw [Fin.le_iff_val_le_val]; simp; omega
    have : (P.hi a : ℝ) ≤ P.lo b := by exact_mod_cast hle
    unfold Partition.ExecIn at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact (key _ _ hk h h').elim
  · exact hk
  · exact (key _ _ hk h' h).elim
noncomputable def CbO (O : Sched I) (k : Fin P.len) : Finset (Fin I.n) :=
  (scheduled O).filter fun j => ∃ (i : Fin I.m) (S : ℝ), O j = some (i, S) ∧ P.ExecIn k j S
section
variable {q Δ : ℕ} {O : Sched I} (hI : I.Valid) (hO : P.Certifies q Δ K O)
include hI hO
theorem CbO_config (k : Fin P.len) : CbO O k ∈ P.configs K k := by
  obtain ⟨hF, hA, -, hE, hK, -⟩ := hO
  simp only [Partition.configs, Finset.mem_filter, Finset.mem_univ, true_and, Partition.IsConfig]
  refine ⟨hK k, fun j hj => ?_, ?_⟩
  · simp only [CbO, Finset.mem_filter] at hj
    obtain ⟨-, i, S, hOj, hex⟩ := hj
    obtain ⟨k', hk', hel⟩ := hE j i S hOj
    rwa [execIn_unique hI hex hk']
  · refine ⟨fun j => if j ∈ CbO O k then O j else none, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j i S h
      simp only at h
      split_ifs at h
      exact hF.1 j i S h
    · intro j j' i S S' hne h h'
      simp only at h h'
      split_ifs at h h'
      exact hF.2 j j' i S S' hne h h'
    · ext j
      simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · simp only [CbO, scheduled, Finset.mem_filter, Finset.mem_univ, true_and] at h
        simp [h.1, CbO, scheduled, h]
      · simp [h]
    · intro j i S h
      simp only at h
      split_ifs at h with hj
      simp only [CbO, Finset.mem_filter] at hj
      obtain ⟨-, i', S', hOj, hex⟩ := hj
      rw [hOj] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hex
omit hO in
theorem CbO_disj (k k' : Fin P.len) (hne : k ≠ k') : Disjoint (CbO O k) (CbO O k') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [CbO, Finset.mem_filter] at hj hj'
  obtain ⟨-, i, S, hOj, hex⟩ := hj
  obtain ⟨-, i', S', hOj', hex'⟩ := hj'
  rw [hOj] at hOj'
  simp only [Option.some.injEq, Prod.mk.injEq] at hOj'
  rw [← hOj'.2] at hex'
  exact hne (execIn_unique hI hex hex')
theorem CbO_card : ∑ k : Fin P.len, (CbO O k).card = (scheduled O).card := by
  rw [← Finset.card_biUnion (fun k _ k' _ hne => CbO_disj hI k k' hne)]
  congr 1
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩; exact (Finset.mem_filter.1 hk).1
  · intro hj
    have hs := hj
    simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hs
    obtain ⟨⟨i, S⟩, hOj⟩ := hs
    obtain ⟨k, hk⟩ := hO.2.1 j i S hOj
    exact ⟨k, Finset.mem_filter.2 ⟨hj, i, S, hOj, hk⟩⟩
end
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
variable {I : Instance} {P : Partition I.T} {K : ℕ} {cfg : CfgL}
theorem lookup_zip_map {β γ : Type} (g : β → γ) : ∀ (ks : List Key) (xs : List β) (a : Key),
    (ks.zip (xs.map g)).lookup a = ((ks.zip xs).lookup a).map g
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | k :: ks, x :: xs, a => by
    by_cases h : a = k
    · subst h; simp
    · simp only [List.map_cons, List.zip_cons_cons]
      rw [lookup_cons_ne _ _ h, lookup_cons_ne _ _ h, lookup_zip_map g ks xs a]
theorem link (ks : List Key) (sol : List (ℕ × ℕ)) (a : Key) :
    ((valQ ks (LPS.toQ sol) a : ℚ) : ℝ) = piAt (ks.zip sol) a.1 a.2 ∧
    ((valQ ks (LPS.toQ sol) a : ℚ) : ℝ) = qOf (((ks.zip sol).lookup a).getD (0, 1)) := by
  unfold valQ LPS.toQ piAt
  rw [lookup_zip_map]
  cases h : (ks.zip sol).lookup a with
  | none => simp [qOf]
  | some e => simp [qOf]
theorem rows_len (n : ℕ) : ∀ r ∈ rows cfg n, r.1.length = (keys cfg).length := by
  intro r hr
  unfold rows at hr
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with (⟨U, hU, rfl | rfl⟩ | ⟨j, hj, rfl⟩) | ⟨U, hU, V, hV, tV, htV, rfl | rfl⟩ <;>
    simp [rowNorm, rowJob, rowMarg]
theorem empty_config (k : Fin P.len) : (∅ : Finset (Fin I.n)) ∈ P.configs K k := by
  simp only [Partition.configs, Finset.mem_filter, Finset.mem_univ, true_and, Partition.IsConfig]
  refine ⟨by simp, by simp, fun _ => none, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j i S h; simp at h
  · intro j j' i S S' _ h; simp at h
  · ext j; simp [scheduled]
  · intro j i S h; simp at h
theorem length_eq_sum (n : ℕ) (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ j ∈ l, j < n) :
    (l.length : ℚ) = ∑ j ∈ Finset.range n, (if j ∈ l then 1 else 0) := by
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun j => j ∈ l) = l.toFinset := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hlt j h, h⟩⟩
  rw [this, List.toFinset_card_of_nodup hnd]
section
variable (hcfg : CfgOK I P K cfg)
include hcfg
theorem obj_bound (W : Key → ℚ) (hW : WOK cfg I.n W) :
    (∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
      ((jobsOf cfg b i).length : ℚ) * W ([b], [i])) ≤ I.n := by
  have e : ∀ b ∈ Finset.range cfg.length, ∀ i ∈ Finset.range (cnt cfg b),
      ((jobsOf cfg b i).length : ℚ) * W ([b], [i]) =
        ∑ j ∈ Finset.range I.n, (if j ∈ jobsOf cfg b i then W ([b], [i]) else 0) := by
    intro b hb i hi
    have hbP : b < P.len := hcfg.1 ▸ Finset.mem_range.1 hb
    obtain ⟨hnd, hlt, -⟩ := entry_props hcfg ⟨b, hbP⟩ i (Finset.mem_range.1 hi)
    rw [length_eq_sum I.n _ hnd hlt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun i hi => e b hb i hi]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  calc _ ≤ ∑ j ∈ Finset.range I.n, (1 : ℚ) :=
        Finset.sum_le_sum fun j hj => hW.job j (Finset.mem_range.1 hj)
    _ = I.n := by simp
theorem lp1F_correct (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ)))
    (hf : LPS.SolverSpec f) (hI : I.Valid) (pl : PartL) :
    ∃ xq πq, lp1F f (pl, cfg, ofInst I) = some (xq, πq) ∧
      ∃ (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ),
        Rep I P K cfg xq πq s π ∧ s.FullConsistent π ∧
        ∀ (q Δ : ℕ) (O : Sched I), P.Certifies q Δ K O → ((scheduled O).card : ℝ) ≤ s.F := by
  have hn : (ofInst I).2.length = I.n := by simp [ofInst]
  set n := I.n
  have hrl : ∀ row ∈ (lpData cfg n).1, row.length = (lpData cfg n).2.2.length := by
    intro row hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
    rw [rows_len n r hr, lpData_len]
  have hbl : (lpData cfg n).2.1.length = (lpData cfg n).1.length := by simp [lpData]
  have hex : ∃ x, LPS.Feas (lpData cfg n).1 (lpData cfg n).2.1 (lpData cfg n).2.2.length x :=
    ⟨_, feas_of_wok cfg n _ (wok_Z hcfg (fun _ => ∅) (fun k => empty_config k) (fun _ _ _ => by simp))⟩
  have hbd : ∃ M : ℚ, ∀ x, LPS.Feas (lpData cfg n).1 (lpData cfg n).2.1 (lpData cfg n).2.2.length x →
      LPS.dot ((lpData cfg n).2.2.map (fun z : ℤ => (z : ℚ))) x ≤ M := by
    refine ⟨n, fun x hx => ?_⟩
    have hW := wok_of_feas cfg n x hx
    have hxl : x.length = (keys cfg).length := hx.1.trans (lpData_len cfg n)
    show LPS.dot ((obj cfg).map _) x ≤ _
    rw [dot_obj cfg x hxl]
    exact obj_bound hcfg _ hW
  obtain ⟨sol, hsol, -, hfeas, hopt⟩ := hf _ _ _ hrl hbl hex hbd
  have hW := wok_of_feas cfg n _ hfeas
  set W := valQ (keys cfg) (LPS.toQ sol)
  have hsl : (LPS.toQ sol).length = (keys cfg).length := hfeas.1.trans (lpData_len cfg n)
  refine ⟨(decode cfg sol).1, (decode cfg sol).2, ?_, solOf W hW hcfg, piF cfg W, ⟨hcfg, ?_, ?_⟩,
    fullConsistent W hW hcfg, ?_⟩
  · unfold lp1F; simp only; rw [hn]
    have : f (lpData cfg n) = some sol := hsol
    rw [this]; rfl
  · intro k i hi
    have hk : (k : ℕ) < cfg.length := by rw [hcfg.1]; exact k.2
    rw [← jobsOf_eq k i hi]
    refine ⟨?_, storeF_entry hcfg k i hi⟩
    show xF cfg W k _ = _
    rw [xF_entry W hcfg k i hi, (link (keys cfg) sol ([k], [i])).2]
    congr 1
    have e1 : (decode cfg sol).1.getD k [] = (List.range (cnt cfg k)).map
        (fun i => (((keys cfg).zip sol).lookup ([(k : ℕ)], [i])).getD (0, 1)) := by
      simp only [decode]
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
    rw [e1, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi),
      List.getElem_map, List.getElem_range]
  · intro U t hlen hval
    have ht : t ∈ tupsRaw cfg (sl U) := by
      rw [mem_tupsRaw, sl_length]; exact ⟨hlen, hval⟩
    have := piF_tuple W hcfg U t ht
    unfold sl at this
    rw [this, (link (keys cfg) sol _).1]
    rfl
  · intro q Δ O hO
    rw [solOf_F]
    have hZ := wok_Z hcfg (CbO (P := P) O) (CbO_config hI hO) (CbO_disj hI)
    have h1 := hopt _ (feas_of_wok cfg n _ hZ)
    have hzl : ((keys cfg).map (ZF cfg (CbO (P := P) O))).length = (keys cfg).length := by simp
    change LPS.dot ((obj cfg).map _) _ ≤ LPS.dot ((obj cfg).map _) _ at h1
    rw [dot_obj cfg _ hzl, dot_obj cfg _ hsl] at h1
    simp only [valQ_map cfg _ hZ.off] at h1
    rw [obj_Z hcfg (CbO (P := P) O) (CbO_config hI hO)] at h1
    have h2 := CbO_card hI hO
    have h3 : ((scheduled O).card : ℚ) ≤ ∑ b ∈ Finset.range cfg.length, ∑ i ∈ Finset.range (cnt cfg b),
        ((jobsOf cfg b i).length : ℚ) * W ([b], [i]) := by
      rw [← h2]; push_cast; exact h1
    exact_mod_cast h3
end
end CoordBoundaries.Throughput.R2
end
section
open Classical
namespace CoordBoundaries.Throughput.R2
open M1 Alg
def tups3 (cfg : CfgL) (U : List ℕ) : List (List ℕ) :=
  if U.length = 1 then (List.range (cnt cfg (U.getD 0 0))).map (fun i => [i])
  else if U.length = 2 then (List.range (cnt cfg (U.getD 0 0))).flatMap (fun i =>
    (List.range (cnt cfg (U.getD 1 0))).map (fun i' => [i, i']))
  else if U.length = 3 then (List.range (cnt cfg (U.getD 0 0))).flatMap (fun i =>
    (List.range (cnt cfg (U.getD 1 0))).flatMap (fun i' =>
      (List.range (cnt cfg (U.getD 2 0))).map (fun i'' => [i, i', i''])))
  else []
def tupsC (cfg : CfgL) (U : List ℕ) : List (List ℕ) := (tups3 cfg U).filter (djB cfg U)
def keysC (cfg : CfgL) : List Key := (Us cfg.length).flatMap (fun U => (tupsC cfg U).map (fun t => (U, t)))
def memU (j : ℕ) (l : List ℕ) : Bool := decide (j ∈ l)
def rowsK (cfg : CfgL) (ks : List Key) (n : ℕ) : List (List ℤ × ℤ) :=
  (Us cfg.length).flatMap (fun U => [(ks.map (fun k => if k.1 = U then 1 else 0), 1),
    (ks.map (fun k => if k.1 = U then -1 else 0), -1)]) ++
  (List.range n).map (fun j => (ks.map (fun k =>
    if k.1.length = 1 ∧ memU j (jobsOf cfg (k.1.getD 0 0) (k.2.getD 0 0)) = true then 1 else 0), 1)) ++
  (Us cfg.length).flatMap (fun U => (subs cfg.length U).flatMap (fun V => (tupsC cfg V).flatMap
    (fun tV => [(ks.map (fun k => 1 * margCoef U V tV k), 0), (ks.map (fun k => -1 * margCoef U V tV k), 0)])))
def objK (cfg : CfgL) (ks : List Key) : List ℤ := ks.map (objC cfg)
def lpDataC (cfg : CfgL) (n : ℕ) : List (List ℤ) × List ℤ × List ℤ :=
  ((rowsK cfg (keysC cfg) n).map Prod.fst, (rowsK cfg (keysC cfg) n).map Prod.snd, objK cfg (keysC cfg))
def findK (πq : PiL) (a : Key) : ℕ × ℕ := (πq.find? (fun e => decide (e.1 = a))).elim (0, 1) (fun e => e.2)
def decodeC (cfg : CfgL) (sol : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) × PiL :=
  ((List.range cfg.length).map (fun k => (List.range (cnt cfg k)).map
      (fun i => findK ((keysC cfg).zip sol) ([k], [i]))), (keysC cfg).zip sol)
theorem flatMap_single {α β : Type} (g : α → β) (l : List α) : l.flatMap (fun i => [g i]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem tupsRaw_eq3 (cfg : CfgL) (U : List ℕ) (h1 : 1 ≤ U.length) (h3 : U.length ≤ 3) :
    tupsRaw cfg U = tups3 cfg U := by
  match U, h1, h3 with
  | [a], _, _ => simp [tupsRaw, tups3, flatMap_single]
  | [a, b], _, _ => simp [tupsRaw, tups3, flatMap_single, List.map_map, Function.comp_def]
  | [a, b, c], _, _ => simp [tupsRaw, tups3, flatMap_single, List.map_map, List.map_flatMap, Function.comp_def]
theorem tups_eqC (cfg : CfgL) (U : List ℕ) (hU : U ∈ Us cfg.length) : tups cfg U = tupsC cfg U := by
  obtain ⟨-, -, h1, h3⟩ := (mem_Us _ _).1 hU
  simp only [tups, tupsC, tupsRaw_eq3 cfg U h1 h3]
theorem keys_eqC (cfg : CfgL) : keys cfg = keysC cfg := by
  unfold keys keysC
  exact List.flatMap_congr fun U hU => by rw [tups_eqC cfg U hU]
theorem rows_eqC (cfg : CfgL) (n : ℕ) : rows cfg n = rowsK cfg (keysC cfg) n := by
  unfold rows rowsK rowNorm rowJob rowMarg
  rw [keys_eqC]
  simp only [memU, decide_eq_true_eq]
  congr 1
  exact List.flatMap_congr fun U _ => List.flatMap_congr fun V hV => by
    rw [tups_eqC cfg V (List.mem_filter.1 hV).1]
theorem lpData_eqC (cfg : CfgL) (n : ℕ) : lpData cfg n = lpDataC cfg n := by
  unfold lpData lpDataC objK obj
  rw [rows_eqC, keys_eqC]
theorem lookup_eq_find (πq : PiL) (a : Key) :
    πq.lookup a = (πq.find? (fun e => decide (e.1 = a))).map Prod.snd := by
  induction πq with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : a = k
    · subst h; simp [List.lookup, List.find?]
    · have : (a == k) = false := by simpa using h
      simp [List.lookup, List.find?, this, ih, Ne.symm h]
theorem decode_eqC (cfg : CfgL) (sol : List (ℕ × ℕ)) : decode cfg sol = decodeC cfg sol := by
  unfold decode decodeC findK
  simp only [keys_eqC, lookup_eq_find]
  congr 1
  refine List.map_congr_left fun k _ => List.map_congr_left fun i _ => ?_
  cases List.find? (fun e => decide (e.1 = ([k], [i]))) ((keysC cfg).zip sol) <;> rfl
theorem lp1F_eqC (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) :
    lp1F f = fun x => (f (lpDataC x.2.1 x.2.2.2.length)).elim none (fun sol => some (decodeC x.2.1 sol)) := by
  funext x
  unfold lp1F
  rw [lpData_eqC]
  cases f (lpDataC x.2.1 x.2.2.2.length) <;> simp [decode_eqC]
end CoordBoundaries.Throughput.R2
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.R2
open M1 Alg
@[fun_prop]
theorem getD_un {γ α : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableTidilyInPolyTime l encIn (encList encA)) (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  (ComputableTidilyInPolyTime.listGetD d).comp (hl.prod hi)
theorem Us_poly : ComputableTidilyInPolyTime (fun cfg : CfgL => Us cfg.length) encCfg (encList (encList encUnary)) := by
  unfold Us; fun_prop
theorem jobsOf_poly : ComputableTidilyInPolyTime (fun p : CfgL × ℕ × ℕ => jobsOf p.1 p.2.1 p.2.2)
    (encPair encCfg (encPair encUnary encUnary)) (encList encNat) := by
  unfold jobsOf; fun_prop
@[fun_prop]
theorem jobsOf_poly' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → CfgL} {k i : γ → ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encCfg) (hk : ComputableTidilyInPolyTime k encIn encUnary)
    (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => jobsOf (c x) (k x) (i x)) encIn (encList encNat) :=
  jobsOf_poly.comp (hc.prod (hk.prod hi))
theorem disjL_poly : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => disjL p.1 p.2)
    (encPair (encList encNat) (encList encNat)) encBool := by
  unfold disjL; fun_prop
@[fun_prop]
theorem disjL_poly' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → List ℕ}
    (ha : ComputableTidilyInPolyTime a encIn (encList encNat)) (hb : ComputableTidilyInPolyTime b encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => disjL (a x) (b x)) encIn encBool :=
  disjL_poly.comp (ha.prod hb)
theorem djB_poly : ComputableTidilyInPolyTime (fun p : CfgL × List ℕ × List ℕ => djB p.1 p.2.1 p.2.2)
    (encPair encCfg (encPair (encList encUnary) (encList encUnary))) encBool := by
  unfold djB; fun_prop
@[fun_prop]
theorem djB_poly' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → CfgL} {U t : γ → List ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encCfg) (hU : ComputableTidilyInPolyTime U encIn (encList encUnary))
    (ht : ComputableTidilyInPolyTime t encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => djB (c x) (U x) (t x)) encIn encBool :=
  djB_poly.comp (hc.prod (hU.prod ht))
theorem tups3_poly : ComputableTidilyInPolyTime (fun p : CfgL × List ℕ => tups3 p.1 p.2)
    (encPair encCfg (encList encUnary)) (encList (encList encUnary)) := by
  unfold tups3; fun_prop
@[fun_prop]
theorem tups3_poly' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → CfgL} {U : γ → List ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encCfg) (hU : ComputableTidilyInPolyTime U encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tups3 (c x) (U x)) encIn (encList (encList encUnary)) :=
  tups3_poly.comp (hc.prod hU)
theorem tupsC_poly : ComputableTidilyInPolyTime (fun p : CfgL × List ℕ => tupsC p.1 p.2)
    (encPair encCfg (encList encUnary)) (encList (encList encUnary)) := by
  unfold tupsC; fun_prop
@[fun_prop]
theorem tupsC_poly' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → CfgL} {U : γ → List ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encCfg) (hU : ComputableTidilyInPolyTime U encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tupsC (c x) (U x)) encIn (encList (encList encUnary)) :=
  tupsC_poly.comp (hc.prod hU)
abbrev encKU : Key ↪ List Bool := encPair (encList encUnary) (encList encUnary)
theorem keysC_poly : ComputableTidilyInPolyTime keysC encCfg (encList encKU) := by
  unfold keysC Us; fun_prop
theorem memU_poly : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => memU p.1 p.2)
    (encPair encUnary (encList encNat)) encBool := by
  unfold memU
  have h := ComputableTidilyInPolyTime.unary_to_binary
  fun_prop
@[fun_prop]
theorem memU_poly' {γ : Type} {encIn : γ ↪ List Bool} {j : γ → ℕ} {l : γ → List ℕ}
    (hj : ComputableTidilyInPolyTime j encIn encUnary) (hl : ComputableTidilyInPolyTime l encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => memU (j x) (l x)) encIn encBool :=
  memU_poly.comp (hj.prod hl)
theorem restr_poly : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ × List ℕ => restr p.1 p.2.1 p.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold restr; fun_prop
@[fun_prop]
theorem restr_poly' {γ : Type} {encIn : γ ↪ List Bool} {U V t : γ → List ℕ}
    (hU : ComputableTidilyInPolyTime U encIn (encList encUnary)) (hV : ComputableTidilyInPolyTime V encIn (encList encUnary))
    (ht : ComputableTidilyInPolyTime t encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => restr (U x) (V x) (t x)) encIn (encList encUnary) :=
  restr_poly.comp (hU.prod (hV.prod ht))
theorem margCoef_poly : ComputableTidilyInPolyTime
    (fun p : (List ℕ × List ℕ × List ℕ) × Key => margCoef p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))) encKU) encIntBin := by
  unfold margCoef; fun_prop
@[fun_prop]
theorem margCoef_poly' {γ : Type} {encIn : γ ↪ List Bool} {U V t : γ → List ℕ} {k : γ → Key}
    (hU : ComputableTidilyInPolyTime U encIn (encList encUnary)) (hV : ComputableTidilyInPolyTime V encIn (encList encUnary))
    (ht : ComputableTidilyInPolyTime t encIn (encList encUnary)) (hk : ComputableTidilyInPolyTime k encIn encKU) :
    ComputableTidilyInPolyTime (fun x => margCoef (U x) (V x) (t x) (k x)) encIn encIntBin :=
  margCoef_poly.comp ((hU.prod (hV.prod ht)).prod hk)
theorem subs_poly : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => subs p.1 p.2)
    (encPair encUnary (encList encUnary)) (encList (encList encUnary)) := by
  unfold subs Us; fun_prop
@[fun_prop]
theorem subs_poly' {γ : Type} {encIn : γ ↪ List Bool} {len : γ → ℕ} {U : γ → List ℕ}
    (hl : ComputableTidilyInPolyTime len encIn encUnary) (hU : ComputableTidilyInPolyTime U encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => subs (len x) (U x)) encIn (encList (encList encUnary)) :=
  subs_poly.comp (hl.prod hU)
theorem rowsK_poly : ComputableTidilyInPolyTime (fun p : CfgL × List Key × ℕ => rowsK p.1 p.2.1 p.2.2)
    (encPair encCfg (encPair (encList encKU) encUnary)) (encList (encPair (encList encIntBin) encIntBin)) := by
  unfold rowsK Us; fun_prop
theorem objK_poly : ComputableTidilyInPolyTime (fun p : CfgL × List Key => objK p.1 p.2)
    (encPair encCfg (encList encKU)) (encList encIntBin) := by
  unfold objK objC
  have hj : ComputableTidilyInPolyTime (fun q : (CfgL × List Key) × Key =>
      ((jobsOf q.1.1 (q.2.1.getD 0 0) (q.2.2.getD 0 0)).length : ℤ))
      (encPair (encPair encCfg (encList encKU)) encKU) encIntBin := by
    have h0 : ComputableTidilyInPolyTime (fun q : (CfgL × List Key) × Key =>
        jobsOf q.1.1 (q.2.1.getD 0 0) (q.2.2.getD 0 0))
        (encPair (encPair encCfg (encList encKU)) encKU) (encList encNat) := by fun_prop
    exact ComputableTidilyInPolyTime.intBin_natCast.comp
      (ComputableTidilyInPolyTime.unary_to_binary.comp ((ComputableTidilyInPolyTime.length_list encNat).comp h0))
  have hc : ComputableTidilyInPolyTime (fun q : (CfgL × List Key) × Key => decide (q.2.1.length = 1))
      (encPair (encPair encCfg (encList encKU)) encKU) encBool := by fun_prop
  exact ComputableTidilyInPolyTime.mapWithInput (f := fun (p : CfgL × List Key) (k : Key) =>
    if k.1.length = 1 then ((jobsOf p.1 (k.1.getD 0 0) (k.2.getD 0 0)).length : ℤ) else 0)
    (by fun_prop) (by simpa only [decide_eq_true_eq] using
      ComputableTidilyInPolyTime.cond hc hj (ComputableTidilyInPolyTime.const 0))
abbrev encLP : (List (List ℤ) × List ℤ × List ℤ) ↪ List Bool :=
  encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin))
theorem lpDataC_poly : ComputableTidilyInPolyTime (fun p : CfgL × ℕ => lpDataC p.1 p.2)
    (encPair encCfg encUnary) encLP := by
  unfold lpDataC
  have h1 := rowsK_poly
  have h2 := objK_poly
  have h3 := keysC_poly
  fun_prop
theorem findK_poly : ComputableTidilyInPolyTime (fun p : List (Key × (ℕ × ℕ)) × Key => findK p.1 p.2)
    (encPair (encList (encPair encKU (encPair encNat encNat))) encKU) (encPair encNat encNat) := by
  unfold findK; fun_prop
end CoordBoundaries.Throughput.R2
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.R2
open M1 Alg
@[fun_prop]
theorem findK_poly' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List (Key × (ℕ × ℕ))} {a : γ → Key}
    (hl : ComputableTidilyInPolyTime l encIn (encList (encPair encKU (encPair encNat encNat))))
    (ha : ComputableTidilyInPolyTime a encIn encKU) :
    ComputableTidilyInPolyTime (fun x => findK (l x) (a x)) encIn (encPair encNat encNat) := by
  have h := findK_poly.comp (hl.prod ha)
  exact h
theorem conv_poly : ComputableTidilyInPolyTime (fun l : PiL => l)
    (encList (encPair encKU (encPair encNat encNat))) encPiL := by
  have hm : ComputableTidilyInPolyTime (List.map (fun a : ℕ => a)) (encList encUnary) (encList encNat) :=
    ComputableTidilyInPolyTime.map ComputableTidilyInPolyTime.unary_to_binary
  have hK : ComputableTidilyInPolyTime (fun k : Key => (k.1.map (fun a : ℕ => a), k.2.map (fun a : ℕ => a)))
      encKU (encPair (encList encNat) (encList encNat)) := by
    have h1 := hm.comp (ComputableTidilyInPolyTime.fst (encList encUnary) (encList encUnary))
    have h2 := hm.comp (ComputableTidilyInPolyTime.snd (encList encUnary) (encList encUnary))
    have h3 := h1.prod h2
    exact h3
  have hE : ComputableTidilyInPolyTime (fun e : Key × (ℕ × ℕ) => ((e.1.1.map (fun a : ℕ => a), e.1.2.map (fun a : ℕ => a)), e.2))
      (encPair encKU (encPair encNat encNat)) (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat)) := by
    have h1 := hK.comp (ComputableTidilyInPolyTime.fst encKU (encPair encNat encNat))
    have h2 := ComputableTidilyInPolyTime.snd encKU (encPair encNat encNat)
    have h3 := h1.prod h2
    exact h3
  have hL := ComputableTidilyInPolyTime.map hE
  have h : (fun l : PiL => l) = List.map (fun e : Key × (ℕ × ℕ) => ((e.1.1.map (fun a : ℕ => a), e.1.2.map (fun a : ℕ => a)), e.2)) := by
    funext l; simp
  rw [h]; exact hL
theorem decodeC_poly : ComputableTidilyInPolyTime (fun p : CfgL × List (ℕ × ℕ) => decodeC p.1 p.2)
    (encPair encCfg (encList (encPair encNat encNat))) (encPair encXQ encPiL) := by
  unfold decodeC
  have hk := keysC_poly
  have hz : ComputableTidilyInPolyTime (fun p : CfgL × List (ℕ × ℕ) => (keysC p.1).zip p.2)
      (encPair encCfg (encList (encPair encNat encNat))) (encList (encPair encKU (encPair encNat encNat))) :=
    (ComputableTidilyInPolyTime.zip encKU (encPair encNat encNat)).comp
      ((keysC_poly.comp (ComputableTidilyInPolyTime.fst _ _)).prod (ComputableTidilyInPolyTime.snd _ _))
  have hz2 := conv_poly.comp hz
  have hx : ComputableTidilyInPolyTime (fun p : CfgL × List (ℕ × ℕ) => (List.range p.1.length).map (fun k =>
      (List.range (cnt p.1 k)).map (fun i => findK ((keysC p.1).zip p.2) ([k], [i]))))
      (encPair encCfg (encList (encPair encNat encNat))) encXQ := by fun_prop
  exact hx.prod hz2
theorem lp1F_poly (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ)))
    (hf : ComputableInPolyTime f encLP (encOption (encList (encPair encNat encNat)))) :
    ComputableInPolyTime (lp1F f) (encPair encPL (encPair encCfg encL)) (encOption (encPair encXQ encPiL)) := by
  rw [lp1F_eqC]
  apply ComputableInPolyTime.of_tidy
  have hin : ComputableTidilyInPolyTime (fun x : PartL × CfgL × LInst => (x.2.1, x.2.2.2.length))
      (encPair encPL (encPair encCfg encL)) (encPair encCfg encUnary) := by fun_prop
  have hv := hf.tidy.comp (lpDataC_poly.comp hin)
  have hb : ComputableTidilyInPolyTime (fun p : (PartL × CfgL × LInst) × List (ℕ × ℕ) => some (decodeC p.1.2.1 p.2))
      (encPair (encPair encPL (encPair encCfg encL)) (encList (encPair encNat encNat))) (encOption (encPair encXQ encPiL)) := by
    have h1 : ComputableTidilyInPolyTime (fun p : (PartL × CfgL × LInst) × List (ℕ × ℕ) => (p.1.2.1, p.2))
        (encPair (encPair encPL (encPair encCfg encL)) (encList (encPair encNat encNat)))
        (encPair encCfg (encList (encPair encNat encNat))) := by fun_prop
    have h2 := decodeC_poly.comp h1
    have h3 := (ComputableTidilyInPolyTime.optionSome (encPair encXQ encPiL)).comp h2
    exact h3
  have hn : ComputableTidilyInPolyTime (fun _ : PartL × CfgL × LInst => (none : Option (List (List (ℕ × ℕ)) × PiL)))
      (encPair encPL (encPair encCfg encL)) (encOption (encPair encXQ encPiL)) := ComputableTidilyInPolyTime.const none
  have hr := ComputableTidilyInPolyTime.optionElimWithInput
    (body := fun (x : PartL × CfgL × LInst) (sol : List (ℕ × ℕ)) => some (decodeC x.2.1 sol)) hv hn hb
  exact hr
end CoordBoundaries.Throughput.R2
end


