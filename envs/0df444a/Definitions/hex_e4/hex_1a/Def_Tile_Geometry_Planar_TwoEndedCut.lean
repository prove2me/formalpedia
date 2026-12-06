-- Prove2me | Definitions.hex_e4.hex_1a.Def_Tile_Geometry_Planar_TwoEndedCut
-- name    : Tile_Geometry_Planar_TwoEndedCut
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:20:48.52218+00:00
-- url     : https://prove2.me/theorems/e41a407c-7e06-4950-9300-8bf5bd767ba1
-- title:
--   Tile.Geometry.Planar.TwoEndedCut
-- statement:
--   Two-ended cuts on the planar microgrid: lattice micro-paths, leftward crossings and the quadrant lemma.
--
--   Definition layer of module `Tile.Geometry.Planar.TwoEndedCut` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/TwoEndedCut.lean

import Definitions.hex_ef.hex_4a.Def_Tile_Geometry_Planar_Polygon
import Mathlib.Algebra.BigOperators.Intervals

namespace Tile

namespace Geometry

namespace Planar

abbrev MicroPath := LatticePath 2

namespace MicroPath

variable (P : MicroPath)

def len : ℕ := P.vertices.length - 1

def pt (n : ℕ) : Point := Point.ofPosition (P.vertexAt n)

theorem length_eq : P.vertices.length = P.len + 1 := by
  have := List.length_pos_iff.mpr P.ne_nil
  unfold len; omega

theorem pt_unitStep {n : ℕ} (h : n < P.len) : UnitStep (P.pt n) (P.pt (n+1)) :=
  unitStep_ofPosition_iff.mpr (P.adjacent_vertexAt (by have := P.length_eq; omega))

theorem pt_inj {s t : ℕ} (hs : s ≤ P.len) (ht : t ≤ P.len) (h : P.pt s = P.pt t) : s = t :=
  P.vertexAt_inj (by have := P.length_eq; omega) (by have := P.length_eq; omega)
    (Point.ofPosition_injective h)

/-- The reversed core path. -/
def reverse : MicroPath where
  vertices := P.vertices.reverse
  ne_nil := by simpa using P.ne_nil
  chain := by
    rw [List.isChain_reverse]; exact P.chain.imp fun _ _ h => h.symm
  nodup := List.nodup_reverse.mpr P.nodup

theorem len_reverse : P.reverse.len = P.len := by
  simp [len, reverse]

theorem pt_reverse {n : ℕ} (hn : n ≤ P.len) :
    P.reverse.pt n = P.pt (P.len - n) := by
  have hl := P.length_eq
  unfold pt
  rw [P.reverse.vertexAt_eq (by simp [reverse]; omega), P.vertexAt_eq (by omega)]
  simp only [reverse, List.getElem_reverse]
  congr 2

/-- Translation of a core path. -/
def translate (t : Position 2) : MicroPath :=
  P.map (Position.translate t) (Position.translate_injective t)
    (fun _ _ h => Adjacent.translate t h)

/-- The translation vector as a microgrid point. -/
def tau (t : Position 2) : Point := (t 0, t 1)

theorem len_translate (t : Position 2) : (P.translate t).len = P.len := by
  simp [len, translate, LatticePath.map]

theorem pt_translate (t : Position 2) {n : ℕ} (hn : n ≤ P.len) :
    (P.translate t).pt n = P.pt n + tau t := by
  have hl := P.length_eq
  unfold pt
  rw [(P.translate t).vertexAt_eq (by simp [translate, LatticePath.map]; omega),
    P.vertexAt_eq (by omega)]
  simp only [translate, LatticePath.map, List.getElem_map]
  exact Prod.ext (by simp [Point.ofPosition, tau, Position.translate, add_comm])
    (by simp [Point.ofPosition, tau, Position.translate, add_comm])

end MicroPath

theorem coeff_cases (d : AxisSign) : d.coefficient = 1 ∨ d.coefficient = -1 := by
  cases d <;> simp [AxisSign.coefficient]

/-- The step `p → q` runs along the vertical edge `(x, c.2)–(x, c.2 + 1)` with `x ≤ c.1`:
the leftward ray from the centre of the cell `c` crosses it. -/
def LeftCross (c : Cell) (p q : Point) : Prop :=
  p.1 = q.1 ∧ p.1 ≤ c.1 ∧ ((p.2 = c.2 ∧ q.2 = c.2 + 1) ∨ (p.2 = c.2 + 1 ∧ q.2 = c.2))

instance (c : Cell) (p q : Point) : Decidable (LeftCross c p q) := by
  unfold LeftCross; infer_instance

theorem leftCross_comm (c : Cell) (p q : Point) : LeftCross c p q ↔ LeftCross c q p := by
  unfold LeftCross; omega

namespace ClosedWalk

/-- Leftward crossing parity of a closed walk, counted with traversal multiplicity. -/
def leftParity (w : ClosedWalk) (c : Cell) : ZMod 2 :=
  w.stepSum (fun p q => ind (LeftCross c p q))

theorem perStep_quadrant (c : Cell) {p q : Point} (h : UnitStep p q) :
    ind (RayCross c p q) + ind (LeftCross c p q) =
      ind (p.1 ≤ c.1 ∧ p.2 ≤ c.2) + ind (q.1 ≤ c.1 ∧ q.2 ≤ c.2) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  unfold ind
  by_cases h1 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h2 : LeftCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (x ≤ a ∧ y ≤ b) <;>
  by_cases h4 : (x' ≤ a ∧ y' ≤ b) <;>
  simp only [h1, h2, h3, h4, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, LeftCross] at h1 h2
       omega)

/-- **G1.2 (quadrant lemma).** For every closed walk and every dual cell, the downward
crossing parity `w.parity c` equals the leftward crossing parity, in `ZMod 2`, with traversal
multiplicity.  No simplicity, length, orientation or box hypothesis. -/
theorem parity_eq_leftParity (w : ClosedWalk) (c : Cell) : w.parity c = w.leftParity c := by
  have h : w.stepSum (fun p q => ind (RayCross c p q) + ind (LeftCross c p q)) = 0 := by
    calc w.stepSum (fun p q => ind (RayCross c p q) + ind (LeftCross c p q))
        = w.stepSum (fun p q => ind (p.1 ≤ c.1 ∧ p.2 ≤ c.2) + ind (q.1 ≤ c.1 ∧ q.2 ≤ c.2)) :=
          w.stepSum_congr fun i hi => perStep_quadrant c (w.step i hi)
      _ = 0 := w.stepSum_ind_add_ind (fun r : Point => r.1 ≤ c.1 ∧ r.2 ≤ c.2)
  rw [stepSum_add] at h
  rw [w.parity_eq_stepSum]
  unfold leftParity
  generalize w.stepSum (fun p q => ind (RayCross c p q)) = a at *
  generalize w.stepSum (fun p q => ind (LeftCross c p q)) = b at *
  revert a b; decide

end ClosedWalk

structure TwoEndedCut where
  core : MicroPath
  d0 : AxisSign
  d1 : AxisSign
  start_clear : ∀ i ≤ core.len, (core.pt i).1 = (core.pt 0).1 →
    d0.coefficient * ((core.pt i).2 - (core.pt 0).2) ≤ 0
  end_clear : ∀ i ≤ core.len, (core.pt i).1 = (core.pt core.len).1 →
    d1.coefficient * ((core.pt i).2 - (core.pt core.len).2) ≤ 0
  nondegenerate : core.len = 0 → d0 ≠ d1

namespace TwoEndedCut

variable (κ : TwoEndedCut)

def m : ℕ := κ.core.len

def X0 : ℤ := (κ.core.pt 0).1

def y0 : ℤ := (κ.core.pt 0).2

def X1 : ℤ := (κ.core.pt κ.m).1

def y1 : ℤ := (κ.core.pt κ.m).2

theorem start_clear' : ∀ i ≤ κ.m, (κ.core.pt i).1 = κ.X0 →
    κ.d0.coefficient * ((κ.core.pt i).2 - κ.y0) ≤ 0 := κ.start_clear

theorem end_clear' : ∀ i ≤ κ.m, (κ.core.pt i).1 = κ.X1 →
    κ.d1.coefficient * ((κ.core.pt i).2 - κ.y1) ≤ 0 := κ.end_clear

def cutPt (k : ℤ) : Point :=
  if k ≤ 0 then (κ.X0, κ.y0 + κ.d0.coefficient * (-k))
  else if k ≤ κ.m then κ.core.pt k.toNat
  else (κ.X1, κ.y1 + κ.d1.coefficient * (k - κ.m))

theorem cutPt_ray0 {k : ℤ} (h : k ≤ 0) :
    κ.cutPt k = (κ.X0, κ.y0 + κ.d0.coefficient * (-k)) := by
  unfold cutPt; rw [if_pos h]

theorem cutPt_core {k : ℤ} (h0 : 0 ≤ k) (hm : k ≤ κ.m) : κ.cutPt k = κ.core.pt k.toNat := by
  unfold cutPt
  by_cases hk : k ≤ 0
  · rw [if_pos hk]
    have : k = 0 := by omega
    subst this
    simp [X0, y0]
  · rw [if_neg hk, if_pos hm]

theorem cutPt_ray1 {k : ℤ} (h : κ.m ≤ k) :
    κ.cutPt k = (κ.X1, κ.y1 + κ.d1.coefficient * (k - κ.m)) := by
  unfold cutPt
  by_cases hk : k ≤ 0
  · rw [if_pos hk]
    have hm : κ.m = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 : κ.X0 = κ.X1 := by simp [X0, X1, hm]
    have h1 : κ.y0 = κ.y1 := by simp [y0, y1, hm]
    simp [h0, h1, hm]
  · rw [if_neg hk]
    by_cases hk2 : k ≤ κ.m
    · rw [if_pos hk2]
      have : k = κ.m := by omega
      subst this
      simp [X1, y1]
    · rw [if_neg hk2]

theorem same_col_same_dir_false (hX : κ.X0 = κ.X1) (hd : κ.d0.coefficient = κ.d1.coefficient) :
    False := by
  have h1 := κ.start_clear' κ.m le_rfl hX.symm
  have h2 := κ.end_clear' 0 (Nat.zero_le _) hX
  rw [← hd] at h2
  have hy : κ.y0 = κ.y1 := by
    rcases coeff_cases κ.d0 with h | h <;> rw [h] at h1 h2 <;> simp only [y0, y1, X0, X1] at * <;> omega
  have hp : κ.core.pt 0 = κ.core.pt κ.m := Prod.ext hX hy
  have := κ.core.pt_inj (Nat.zero_le _) le_rfl hp
  exact κ.nondegenerate this.symm (AxisSign.coefficient_injective hd)

theorem cls (k : ℤ) :
    (k ≤ 0 ∧ κ.cutPt k = (κ.X0, κ.y0 + κ.d0.coefficient * (-k))) ∨
    (∃ n : ℕ, k = n ∧ n ≤ κ.m ∧ κ.cutPt k = κ.core.pt n) ∨
    (κ.m ≤ k ∧ κ.cutPt k = (κ.X1, κ.y1 + κ.d1.coefficient * (k - κ.m))) := by
  by_cases h0 : k ≤ 0
  · exact Or.inl ⟨h0, κ.cutPt_ray0 h0⟩
  · by_cases h1 : k ≤ κ.m
    · refine Or.inr (Or.inl ⟨k.toNat, by omega, by omega, ?_⟩)
      exact κ.cutPt_core (by omega) h1
    · exact Or.inr (Or.inr ⟨by omega, κ.cutPt_ray1 (by omega)⟩)

theorem cutPt_injective : Function.Injective κ.cutPt := by
  have hc0 := coeff_cases κ.d0
  have hc1 := coeff_cases κ.d1
  have hs := κ.start_clear'
  have he := κ.end_clear'
  have hsame := κ.same_col_same_dir_false
  have hm0 : κ.X0 = κ.X1 → κ.y0 = κ.y1 → κ.m = 0 := fun h1 h2 =>
    (κ.core.pt_inj (Nat.zero_le _) le_rfl (Prod.ext h1 h2)).symm
  have hinj0 : ∀ n ≤ κ.m, (κ.core.pt n).1 = κ.X0 → (κ.core.pt n).2 = κ.y0 → n = 0 :=
    fun n hn h1 h2 => κ.core.pt_inj hn (Nat.zero_le _) (Prod.ext h1 h2)
  have hinj1 : ∀ n ≤ κ.m, (κ.core.pt n).1 = κ.X1 → (κ.core.pt n).2 = κ.y1 → n = κ.m :=
    fun n hn h1 h2 => κ.core.pt_inj hn le_rfl (Prod.ext h1 h2)
  -- ordered cases
  have hAB : ∀ (i : ℤ) (n : ℕ), i ≤ 0 → n ≤ κ.m →
      (κ.X0, κ.y0 + κ.d0.coefficient * (-i)) = κ.core.pt n → i = n := by
    intro i n hi hn hij
    have h1 : κ.X0 = (κ.core.pt n).1 := (Prod.ext_iff.mp hij).1
    have h2 : κ.y0 + κ.d0.coefficient * (-i) = (κ.core.pt n).2 := (Prod.ext_iff.mp hij).2
    have h3 := hs n hn h1.symm
    have h4 : (κ.core.pt n).2 = κ.y0 := by
      rcases hc0 with h | h <;> rw [h] at h2 h3 <;> omega
    have := hinj0 n hn h1.symm h4
    rcases hc0 with h | h <;> rw [h] at h2 h3 <;> omega
  have hAC : ∀ (i j : ℤ), i ≤ 0 → κ.m ≤ j →
      (κ.X0, κ.y0 + κ.d0.coefficient * (-i)) = (κ.X1, κ.y1 + κ.d1.coefficient * (j - κ.m)) → i = j := by
    intro i j hi hj hij
    have h1 : κ.X0 = κ.X1 := (Prod.ext_iff.mp hij).1
    have h2 : κ.y0 + κ.d0.coefficient * (-i) = κ.y1 + κ.d1.coefficient * (j - κ.m) :=
      (Prod.ext_iff.mp hij).2
    have h3 := hs κ.m le_rfl h1.symm
    have h4 : κ.d0.coefficient ≠ κ.d1.coefficient := fun h => hsame h1 h
    have h5 : κ.y0 = κ.y1 := by
      simp only [X1, y1] at *
      rcases hc0 with h | h <;> rcases hc1 with h' | h' <;> rw [h] at h2 h3 h4 <;>
        rw [h'] at h2 h4 <;> omega
    have := hm0 h1 h5
    simp only [X1, y1] at *
    rcases hc0 with h | h <;> rcases hc1 with h' | h' <;> rw [h] at h2 h3 h4 <;>
        rw [h'] at h2 h4 <;> omega
  have hBC : ∀ (n : ℕ) (j : ℤ), n ≤ κ.m → κ.m ≤ j →
      κ.core.pt n = (κ.X1, κ.y1 + κ.d1.coefficient * (j - κ.m)) → (n : ℤ) = j := by
    intro n j hn hj hij
    have h1 : (κ.core.pt n).1 = κ.X1 := (Prod.ext_iff.mp hij).1
    have h2 : (κ.core.pt n).2 = κ.y1 + κ.d1.coefficient * (j - κ.m) := (Prod.ext_iff.mp hij).2
    have h3 := he n hn h1
    have h4 : (κ.core.pt n).2 = κ.y1 := by
      rcases hc1 with h | h <;> rw [h] at h2 h3 <;> omega
    have := hinj1 n hn h1 h4
    rcases hc1 with h | h <;> rw [h] at h2 h3 <;> omega
  intro i j hij
  rcases κ.cls i with ⟨hi, ei⟩ | ⟨n, rfl, hn, ei⟩ | ⟨hi, ei⟩ <;>
  rcases κ.cls j with ⟨hj, ej⟩ | ⟨n', rfl, hn', ej⟩ | ⟨hj, ej⟩ <;>
  rw [ei, ej] at hij
  · have h2 := congrArg Prod.snd hij
    simp only at h2
    rcases hc0 with h | h <;> rw [h] at h2 <;> omega
  · exact hAB i n' hi hn' hij
  · exact hAC i j hi hj hij
  · exact (hAB j n hj hn hij.symm).symm
  · exact congrArg _ (κ.core.pt_inj hn hn' hij)
  · exact hBC n j hn hj hij
  · exact (hAC j i hj hi hij.symm).symm
  · exact (hBC n' i hn' hi hij.symm).symm
  · have h2 := congrArg Prod.snd hij
    simp only at h2
    rcases hc1 with h | h <;> rw [h] at h2 <;> omega

theorem cutPt_unitStep (k : ℤ) : UnitStep (κ.cutPt k) (κ.cutPt (k + 1)) := by
  have hc0 := coeff_cases κ.d0
  have hc1 := coeff_cases κ.d1
  by_cases h0 : k + 1 ≤ 0
  · rw [κ.cutPt_ray0 h0, κ.cutPt_ray0 (by omega)]
    unfold UnitStep
    rcases hc0 with h | h <;> rw [h] <;> omega
  · by_cases h1 : k + 1 ≤ κ.m
    · rw [κ.cutPt_core (by omega) (by omega), κ.cutPt_core (by omega) h1]
      have e : (k + 1).toNat = k.toNat + 1 := by omega
      rw [e]
      exact κ.core.pt_unitStep (by show k.toNat < κ.m; omega)
    · rw [κ.cutPt_ray1 (by omega), κ.cutPt_ray1 (by omega)]
      unfold UnitStep
      rcases hc1 with h | h <;> rw [h] <;> omega

/-- The point `a₀ + n·v(d₀)` of the start ray. -/
def ray0Pt (n : ℕ) : Point := (κ.X0, κ.y0 + κ.d0.coefficient * n)

/-- The point `a_m + n·v(d₁)` of the end ray. -/
def ray1Pt (n : ℕ) : Point := (κ.X1, κ.y1 + κ.d1.coefficient * n)

/-- The open start ray `R₀ = {a₀ + n·v(d₀) | n ≥ 1}`. -/
def OnRay0 (p : Point) : Prop := ∃ n : ℕ, 1 ≤ n ∧ κ.ray0Pt n = p

/-- The open end ray `R₁ = {a_m + n·v(d₁) | n ≥ 1}`. -/
def OnRay1 (p : Point) : Prop := ∃ n : ℕ, 1 ≤ n ∧ κ.ray1Pt n = p

/-- Cut-point membership: a core vertex or a point of one of the two open rays,
read off the oriented chain `cutPt`. -/
def OnCut (p : Point) : Prop := ∃ k : ℤ, κ.cutPt k = p

theorem onCut_iff (p : Point) :
    κ.OnCut p ↔ (∃ i ≤ κ.m, κ.core.pt i = p) ∨ κ.OnRay0 p ∨ κ.OnRay1 p := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases κ.cls k with ⟨hk, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨hk, e⟩
    · by_cases h : k = 0
      · subst h
        left
        exact ⟨0, Nat.zero_le _, by
          have := κ.cutPt_core (k := 0) le_rfl (by omega)
          simpa using this.symm⟩
      · right; left
        refine ⟨(-k).toNat, by omega, ?_⟩
        rw [e]; simp only [ray0Pt]
        rw [Int.toNat_of_nonneg (by omega)]
    · left; exact ⟨n, hn, e.symm⟩
    · by_cases h : k = κ.m
      · subst h
        left
        exact ⟨κ.m, le_rfl, by
          have := κ.cutPt_core (k := (κ.m : ℤ)) (by omega) le_rfl
          simpa using this.symm⟩
      · right; right
        refine ⟨(k - κ.m).toNat, by omega, ?_⟩
        rw [e]; simp only [ray1Pt]
        rw [Int.toNat_of_nonneg (by omega)]
  · rintro (⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨i, by rw [κ.cutPt_core (by omega) (by omega)]; simp⟩
    · refine ⟨-(n : ℤ), ?_⟩
      rw [κ.cutPt_ray0 (by omega)]; simp [ray0Pt]
    · refine ⟨κ.m + (n : ℤ), ?_⟩
      rw [κ.cutPt_ray1 (by omega)]; simp [ray1Pt]

/-- An oriented cut step `p → q`: consecutive points of the chain
(incoming along `R₀`, forward through the core, outgoing along `R₁`). -/
def IsCutStep (p q : Point) : Prop := ∃ k : ℤ, κ.cutPt k = p ∧ κ.cutPt (k + 1) = q

/-- Unoriented cut edge: some cut step traverses `e`. -/
def isCutEdge (e : UnitEdge) : Prop := ∃ k : ℤ, e.Traverses (κ.cutPt k) (κ.cutPt (k + 1))

/-- **Exactly two incident cut edges.** A cut edge at the cut point `cutPt k` is the incoming
or the outgoing step at `k`. -/
theorem cutEdge_at {e : UnitEdge} {k : ℤ} (he : e.base = κ.cutPt k ∨ e.tip = κ.cutPt k)
    (hc : κ.isCutEdge e) :
    e.Traverses (κ.cutPt (k - 1)) (κ.cutPt k) ∨ e.Traverses (κ.cutPt k) (κ.cutPt (k + 1)) := by
  obtain ⟨j, hj⟩ := hc
  have inj := κ.cutPt_injective
  have hx : κ.cutPt k = κ.cutPt j ∨ κ.cutPt k = κ.cutPt (j + 1) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with he | he <;>
      first
      | exact Or.inl (he.symm.trans h1.symm)
      | exact Or.inr (he.symm.trans h2.symm)
  rcases hx with hx | hx
  · have := inj hx; subst this; exact Or.inr hj
  · have := inj hx
    have e1 : j = k - 1 := by omega
    subst e1
    left; simpa using hj

/-- Core steps traversing a vertical edge at column `≤ c.1` between rows `c.2` and `c.2+1`,
counted over the whole cut. -/
def RayRow (d : AxisSign) (y b : ℤ) : Prop := (d = .negative ∧ b + 1 ≤ y) ∨ (d = .positive ∧ y ≤ b)

instance (d : AxisSign) (y b : ℤ) : Decidable (RayRow d y b) := by unfold RayRow; infer_instance

/-- Leftward crossing count of the cell `c` (F7 §1.3): core steps along a vertical edge
`(x, c.2)–(x, c.2+1)` with `x ≤ c.1`, plus one for each ray that traverses that row
at a column `≤ c.1`. -/
def leftCount (c : Cell) : ℕ :=
  (∑ i ∈ Finset.range κ.m, if LeftCross c (κ.core.pt i) (κ.core.pt (i + 1)) then 1 else 0) +
  (if RayRow κ.d0 κ.y0 c.2 ∧ κ.X0 ≤ c.1 then 1 else 0) +
  (if RayRow κ.d1 κ.y1 c.2 ∧ κ.X1 ≤ c.1 then 1 else 0)

/-- Intrinsic side parity of a dual cell, in `ZMod 2`. -/
def sideParity (c : Cell) : ZMod 2 := (κ.leftCount c : ZMod 2)

/-- Parity at a lattice point: that of its upper-right cell. -/
def pointParity (p : Point) : ZMod 2 := κ.sideParity p

/-- The calibration label: the side parity of the left cell of the last incoming ray step
`a₀ + v(d₀) → a₀`. -/
def leftValue : ZMod 2 :=
  κ.sideParity (leftCell (κ.X0, κ.y0 + κ.d0.coefficient) (κ.X0, κ.y0))

def StrictLeft (p : Point) : Prop := ¬κ.OnCut p ∧ κ.pointParity p = κ.leftValue

def StrictRight (p : Point) : Prop := ¬κ.OnCut p ∧ κ.pointParity p = κ.leftValue + 1

def ClosedLeft (p : Point) : Prop := κ.OnCut p ∨ κ.StrictLeft p

def ClosedRight (p : Point) : Prop := κ.OnCut p ∨ κ.StrictRight p

def LeftCell (c : Cell) : Prop := κ.sideParity c = κ.leftValue

def RightCell (c : Cell) : Prop := κ.sideParity c = κ.leftValue + 1

end TwoEndedCut

/-- Along a vertical ray `(X, y + c·n)`, `c = ±1`, exactly one step crosses the leftward
ray of the cell `(a, b)` when `X ≤ a` and the ray reaches row `b`. -/
theorem raySum (X y c a b : ℤ) (hc : c = 1 ∨ c = -1) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        ind (LeftCross (a, b) (X, y + c * (n : ℤ)) (X, y + c * ((n : ℤ) + 1))) =
      ind (X ≤ a ∧ 0 ≤ (if c = 1 then b - y else y - b - 1) ∧
        (if c = 1 then b - y else y - b - 1) < N) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    unfold ind
    rw [if_neg]
    intro h; omega
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases hc with rfl | rfl <;>
    · simp only [LeftCross, ind, true_and]
      push_cast
      split_ifs <;> first | omega | decide

section Closing

/-- Length of the closing path from `(X1, t1)` to `(X0, t0)`: a single horizontal cap when
the two tails have the same direction, the east detour otherwise. -/
def closeLen (c0 c1 X0 X1 t0 t1 Xe : ℤ) : ℕ :=
  if c0 = c1 then (X0 - X1).natAbs
  else (Xe - X1).toNat + (t0 - t1).natAbs + (Xe - X0).toNat

/-- The closing path of the truncation (G1.3): `(X1, t1) → (X0, t0)`. -/
def closePt (c0 c1 X0 X1 t0 t1 Xe : ℤ) (j : ℕ) : Point :=
  if c0 = c1 then (X1 + (if X1 < X0 then (j : ℤ) else -(j : ℤ)), t0)
  else if j ≤ (Xe - X1).toNat then (X1 + j, t1)
  else if j ≤ (Xe - X1).toNat + (t0 - t1).natAbs then
    (Xe, t1 + (if t1 < t0 then ((j : ℤ) - (Xe - X1).toNat) else -((j : ℤ) - (Xe - X1).toNat)))
  else (Xe - ((j : ℤ) - (Xe - X1).toNat - (t0 - t1).natAbs), t0)

/-- The arithmetic facts about the two tails that make the closing path simple and outside
the box. -/
structure CloseHyp (B : Box) (c0 c1 X0 X1 t0 t1 Xe : ℤ) : Prop where
  x0_ge : B.xmin ≤ X0
  x0_le : X0 ≤ B.xmax
  x1_ge : B.xmin ≤ X1
  x1_le : X1 ≤ B.xmax
  t0_out : t0 < B.ymin ∨ B.ymax < t0
  t1_out : t1 < B.ymin ∨ B.ymax < t1
  xe : Xe = B.xmax + 1
  mixed : c0 ≠ c1 → t0 ≠ t1
  same : c0 = c1 → t0 = t1 ∧ X0 ≠ X1

variable {B : Box} {c0 c1 X0 X1 t0 t1 Xe : ℤ}

theorem CloseHyp.start (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) :
    closePt c0 c1 X0 X1 t0 t1 Xe 0 = (X1, t1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closePt
  split_ifs <;> refine Prod.ext ?_ ?_ <;> (try dsimp only) <;> omega

theorem CloseHyp.finish (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) :
    closePt c0 c1 X0 X1 t0 t1 Xe (closeLen c0 c1 X0 X1 t0 t1 Xe) = (X0, t0) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closePt closeLen
  split_ifs <;> refine Prod.ext ?_ ?_ <;> (try dsimp only) <;> omega

theorem CloseHyp.length_pos (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) :
    1 ≤ closeLen c0 c1 X0 X1 t0 t1 Xe := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closeLen
  split_ifs <;> omega

theorem CloseHyp.step (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) {j : ℕ}
    (hj : j < closeLen c0 c1 X0 X1 t0 t1 Xe) :
    UnitStep (closePt c0 c1 X0 X1 t0 t1 Xe j) (closePt c0 c1 X0 X1 t0 t1 Xe (j + 1)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closeLen at hj
  unfold closePt
  split_ifs at hj ⊢ <;> (try dsimp only) <;> simp only [UnitStep, and_true, true_and] <;>
    (try simp only [Nat.cast_add, Nat.cast_one]) <;> omega

theorem CloseHyp.outside (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) {j : ℕ}
    (hj : j ≤ closeLen c0 c1 X0 X1 t0 t1 Xe) :
    ¬B.Contains (closePt c0 c1 X0 X1 t0 t1 Xe j) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closeLen at hj
  unfold closePt
  unfold Box.Contains
  split_ifs at hj ⊢ <;> (try dsimp only) <;> omega

theorem CloseHyp.inj (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) {j j' : ℕ}
    (hj : j ≤ closeLen c0 c1 X0 X1 t0 t1 Xe) (hj' : j' ≤ closeLen c0 c1 X0 X1 t0 t1 Xe)
    (e : closePt c0 c1 X0 X1 t0 t1 Xe j = closePt c0 c1 X0 X1 t0 t1 Xe j') : j = j' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closeLen at hj hj'
  unfold closePt at e
  split_ifs at hj hj' e <;> (simp only [Prod.mk.injEq] at e) <;>
    (try simp only [Nat.cast_add, Nat.cast_one] at e) <;> omega

theorem CloseHyp.vertical (h : CloseHyp B c0 c1 X0 X1 t0 t1 Xe) {j : ℕ}
    (hj : j < closeLen c0 c1 X0 X1 t0 t1 Xe)
    (e : (closePt c0 c1 X0 X1 t0 t1 Xe j).1 = (closePt c0 c1 X0 X1 t0 t1 Xe (j + 1)).1) :
    B.xmax < (closePt c0 c1 X0 X1 t0 t1 Xe j).1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  unfold closeLen at hj
  unfold closePt at e ⊢
  split_ifs at hj e ⊢ <;> (try dsimp only at e ⊢) <;>
    (try simp only [Nat.cast_add, Nat.cast_one] at e ⊢) <;> omega

end Closing

/-- The far row reached by a retained stub: `B.ymax + 1` for a northward tail,
`B.ymin - 1` for a southward one. -/
def tailRow (B : Box) (c : ℤ) : ℤ := if c = 1 then B.ymax + 1 else B.ymin - 1

/-- Length of the retained stub of a tail with coefficient `c` leaving height `y`. -/
def stubLen (B : Box) (c y : ℤ) : ℕ :=
  if c = 1 then (B.ymax + 1 - y).toNat else (y - (B.ymin - 1)).toNat

theorem stub_spec (B : Box) {c y : ℤ} (hc : c = 1 ∨ c = -1) (h1 : B.ymin ≤ y) (h2 : y ≤ B.ymax) :
    (c = 1 ∧ tailRow B c = B.ymax + 1 ∧ (stubLen B c y : ℤ) = B.ymax + 1 - y) ∨
    (c = -1 ∧ tailRow B c = B.ymin - 1 ∧ (stubLen B c y : ℤ) = y - B.ymin + 1) := by
  rcases hc with rfl | rfl
  · left; refine ⟨rfl, by simp [tailRow], ?_⟩; simp [stubLen]; omega
  · right; refine ⟨rfl, by simp [tailRow], ?_⟩; simp [stubLen]; omega

namespace TwoEndedCut

variable (κ : TwoEndedCut) (B : Box)

/-- The box contains every core vertex. -/
def Covers : Prop := ∀ i ≤ κ.m, B.Contains (κ.core.pt i)

/-- Length of the retained start stub. -/
def N0 : ℕ := stubLen B κ.d0.coefficient κ.y0

/-- Length of the retained end stub. -/
def N1 : ℕ := stubLen B κ.d1.coefficient κ.y1

/-- Number of steps before the closing path starts. -/
def P : ℕ := κ.N0 B + κ.m + κ.N1 B

/-- Length of the closing path. -/
def closeL : ℕ :=
  closeLen κ.d0.coefficient κ.d1.coefficient κ.X0 κ.X1 (tailRow B κ.d0.coefficient)
    (tailRow B κ.d1.coefficient) (B.xmax + 1)

/-- The closing path (east detour or single cap). -/
def closeP (j : ℕ) : Point :=
  closePt κ.d0.coefficient κ.d1.coefficient κ.X0 κ.X1 (tailRow B κ.d0.coefficient)
    (tailRow B κ.d1.coefficient) (B.xmax + 1) j

/-- Vertex `i` of the canonical truncation. -/
def truncVertex (i : ℕ) : Point :=
  if i ≤ κ.P B then κ.cutPt ((i : ℤ) - κ.N0 B) else κ.closeP B (i - κ.P B)

variable {κ B}

theorem Covers.x0 (hB : κ.Covers B) : B.xmin ≤ κ.X0 ∧ κ.X0 ≤ B.xmax ∧ B.ymin ≤ κ.y0 ∧ κ.y0 ≤ B.ymax :=
  hB 0 (Nat.zero_le _)

theorem Covers.x1 (hB : κ.Covers B) : B.xmin ≤ κ.X1 ∧ κ.X1 ≤ B.xmax ∧ B.ymin ≤ κ.y1 ∧ κ.y1 ≤ B.ymax :=
  hB κ.m le_rfl

theorem Covers.spec0 (hB : κ.Covers B) :
    (κ.d0.coefficient = 1 ∧ tailRow B κ.d0.coefficient = B.ymax + 1 ∧
      (κ.N0 B : ℤ) = B.ymax + 1 - κ.y0) ∨
    (κ.d0.coefficient = -1 ∧ tailRow B κ.d0.coefficient = B.ymin - 1 ∧
      (κ.N0 B : ℤ) = κ.y0 - B.ymin + 1) :=
  stub_spec B (coeff_cases _) hB.x0.2.2.1 hB.x0.2.2.2

theorem Covers.spec1 (hB : κ.Covers B) :
    (κ.d1.coefficient = 1 ∧ tailRow B κ.d1.coefficient = B.ymax + 1 ∧
      (κ.N1 B : ℤ) = B.ymax + 1 - κ.y1) ∨
    (κ.d1.coefficient = -1 ∧ tailRow B κ.d1.coefficient = B.ymin - 1 ∧
      (κ.N1 B : ℤ) = κ.y1 - B.ymin + 1) :=
  stub_spec B (coeff_cases _) hB.x1.2.2.1 hB.x1.2.2.2

theorem Covers.N0_pos (hB : κ.Covers B) : 1 ≤ κ.N0 B := by
  have := hB.x0; rcases hB.spec0 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

theorem Covers.N1_pos (hB : κ.Covers B) : 1 ≤ κ.N1 B := by
  have := hB.x1; rcases hB.spec1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

theorem Covers.closeHyp (hB : κ.Covers B) :
    CloseHyp B κ.d0.coefficient κ.d1.coefficient κ.X0 κ.X1 (tailRow B κ.d0.coefficient)
      (tailRow B κ.d1.coefficient) (B.xmax + 1) := by
  have h0 := hB.x0
  have h1 := hB.x1
  have hlt : B.ymin ≤ B.ymax := by omega
  refine ⟨h0.1, h0.2.1, h1.1, h1.2.1, ?_, ?_, rfl, ?_, ?_⟩
  · rcases hB.spec0 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  · rcases hB.spec1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  · intro hne
    rcases hB.spec0 with ⟨c0, t0, _⟩ | ⟨c0, t0, _⟩ <;>
    rcases hB.spec1 with ⟨c1, t1, _⟩ | ⟨c1, t1, _⟩ <;> omega
  · intro hc
    refine ⟨?_, fun hX => κ.same_col_same_dir_false hX hc⟩
    rcases hB.spec0 with ⟨c0, t0, _⟩ | ⟨c0, t0, _⟩ <;>
    rcases hB.spec1 with ⟨c1, t1, _⟩ | ⟨c1, t1, _⟩ <;> omega

theorem Covers.close_inj (hB : κ.Covers B) {j j' : ℕ} (hj : j ≤ κ.closeL B) (hj' : j' ≤ κ.closeL B)
    (e : κ.closeP B j = κ.closeP B j') : j = j' := hB.closeHyp.inj hj hj' e

theorem Covers.close_outside (hB : κ.Covers B) {j : ℕ} (hj : j ≤ κ.closeL B) :
    ¬B.Contains (κ.closeP B j) := hB.closeHyp.outside hj

theorem Covers.close_start (hB : κ.Covers B) :
    κ.closeP B 0 = (κ.X1, tailRow B κ.d1.coefficient) := hB.closeHyp.start

theorem Covers.close_finish (hB : κ.Covers B) :
    κ.closeP B (κ.closeL B) = (κ.X0, tailRow B κ.d0.coefficient) := hB.closeHyp.finish

theorem Covers.close_step (hB : κ.Covers B) {j : ℕ} (hj : j < κ.closeL B) :
    UnitStep (κ.closeP B j) (κ.closeP B (j + 1)) := hB.closeHyp.step hj

theorem Covers.close_vertical (hB : κ.Covers B) {j : ℕ} (hj : j < κ.closeL B)
    (e : (κ.closeP B j).1 = (κ.closeP B (j + 1)).1) : B.xmax < (κ.closeP B j).1 :=
  hB.closeHyp.vertical hj e

theorem Covers.cutPt_start (hB : κ.Covers B) :
    κ.cutPt (-(κ.N0 B : ℤ)) = (κ.X0, tailRow B κ.d0.coefficient) := by
  have := hB.N0_pos
  rw [κ.cutPt_ray0 (by omega)]
  refine Prod.ext rfl ?_
  dsimp only
  rcases hB.spec0 with ⟨c0, t0, h⟩ | ⟨c0, t0, h⟩ <;> rw [t0, c0] <;> omega

theorem Covers.cutPt_end (hB : κ.Covers B) :
    κ.cutPt (κ.m + (κ.N1 B : ℤ)) = (κ.X1, tailRow B κ.d1.coefficient) := by
  have := hB.N1_pos
  rw [κ.cutPt_ray1 (by omega)]
  refine Prod.ext rfl ?_
  dsimp only
  rcases hB.spec1 with ⟨c0, t0, h⟩ | ⟨c0, t0, h⟩ <;> rw [t0, c0] <;> omega

/-- The retained part of the cut lies in the box exactly strictly between the two stub ends. -/
theorem Covers.contains_iff (hB : κ.Covers B) (k : ℤ) :
    B.Contains (κ.cutPt k) ↔ -(κ.N0 B : ℤ) < k ∧ k < κ.m + (κ.N1 B : ℤ) := by
  have h0 := hB.x0
  have h1 := hB.x1
  have n0 := hB.N0_pos
  have n1 := hB.N1_pos
  rcases κ.cls k with ⟨hk, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨hk, e⟩
  · rw [e]; unfold Box.Contains; dsimp only
    rcases hB.spec0 with ⟨c0, t0, h⟩ | ⟨c0, t0, h⟩ <;> rw [c0] <;> omega
  · rw [e]; exact iff_of_true (hB n hn) (by omega)
  · rw [e]; unfold Box.Contains; dsimp only
    rcases hB.spec1 with ⟨c0, t0, h⟩ | ⟨c0, t0, h⟩ <;> rw [c0] <;> omega

theorem truncVertex_le (hB : κ.Covers B) {i : ℕ} (hi : i ≤ κ.P B) :
    κ.truncVertex B i = κ.cutPt ((i : ℤ) - κ.N0 B) := by
  unfold truncVertex; rw [if_pos hi]

theorem truncVertex_ge (hB : κ.Covers B) {i : ℕ} (hi : κ.P B ≤ i) :
    κ.truncVertex B i = κ.closeP B (i - κ.P B) := by
  unfold truncVertex
  by_cases h : i ≤ κ.P B
  · have : i = κ.P B := le_antisymm h hi
    subst this
    rw [if_pos le_rfl, Nat.sub_self]
    rw [hB.close_start, ← hB.cutPt_end]
    congr 1
    unfold P; push_cast; omega
  · rw [if_neg h]

theorem Covers.closeL_pos (hB : κ.Covers B) : 1 ≤ κ.closeL B := hB.closeHyp.length_pos

/-- **G1.3 (carrier of the truncation).** The canonical truncation of the cut `κ` at a box
`B` containing the core, as a closed nearest-neighbour walk: retained start stub, core,
retained end stub, then the east detour (mixed tails) or the single cap (equal directions). -/
def truncate (hB : κ.Covers B) : ClosedWalk where
  length := κ.P B + κ.closeL B
  vertex := κ.truncVertex B
  step := by
    intro i hi
    by_cases h : i + 1 ≤ κ.P B
    · rw [truncVertex_le hB (by omega), truncVertex_le hB h]
      have := κ.cutPt_unitStep ((i : ℤ) - κ.N0 B)
      push_cast
      rwa [show (i : ℤ) + 1 - κ.N0 B = (i : ℤ) - κ.N0 B + 1 by ring]
    · rw [truncVertex_ge hB (by omega), truncVertex_ge hB (by omega)]
      have := hB.close_step (j := i - κ.P B) (by omega)
      rwa [show i + 1 - κ.P B = i - κ.P B + 1 by omega]
  closed := by
    rw [truncVertex_ge hB (by omega), truncVertex_le hB (by omega)]
    have hf : κ.closeP B (κ.P B + κ.closeL B - κ.P B) =
        (κ.X0, tailRow B κ.d0.coefficient) := by
      rw [Nat.add_sub_cancel_left]; exact hB.close_finish
    rw [hf, ← hB.cutPt_start]
    congr 1
    simp

theorem truncate_vertex (hB : κ.Covers B) (i : ℕ) : (κ.truncate hB).vertex i = κ.truncVertex B i := rfl

theorem truncate_length (hB : κ.Covers B) : (κ.truncate hB).length = κ.P B + κ.closeL B := rfl

theorem cutPt_ray0' (n : ℕ) : κ.cutPt (-(n : ℤ)) = (κ.X0, κ.y0 + κ.d0.coefficient * n) := by
  rw [κ.cutPt_ray0 (by omega)]; simp

theorem cutPt_ray1' (n : ℕ) : κ.cutPt (κ.m + (n : ℤ)) = (κ.X1, κ.y1 + κ.d1.coefficient * n) := by
  rw [κ.cutPt_ray1 (by omega)]; simp

theorem cutPt_nat {x : ℕ} (hx : x ≤ κ.m) : κ.cutPt (x : ℤ) = κ.core.pt x := by
  rw [κ.cutPt_core (by omega) (by omega)]; simp

/-- **G1.3.** For every box `B` containing the finite core, the canonical truncation is a
simple closed walk. -/
theorem truncate_isSimple' (hB : κ.Covers B) : (κ.truncate hB).IsSimple := by
  have n0 := hB.N0_pos
  have n1 := hB.N1_pos
  have cl := hB.closeL_pos
  have hH := hB.closeHyp
  refine ⟨by rw [truncate_length]; unfold P; omega, ?_⟩
  intro i hi j hj hij
  rw [truncate_length] at hi hj
  rw [truncate_vertex, truncate_vertex] at hij
  have hc : ∀ k : ℤ, -(κ.N0 B : ℤ) < k ∧ k < κ.m + (κ.N1 B : ℤ) → B.Contains (κ.cutPt k) :=
    fun k hk => (hB.contains_iff k).mpr hk
  have hcl : ∀ j' : ℕ, j' ≤ κ.closeL B → ¬B.Contains (κ.closeP B j') :=
    fun j' hj' => hB.close_outside hj'
  by_cases hi' : i ≤ κ.P B <;> by_cases hj' : j ≤ κ.P B
  · rw [truncVertex_le hB hi', truncVertex_le hB hj'] at hij
    have := κ.cutPt_injective hij
    omega
  · exfalso
    rw [truncVertex_le hB hi', truncVertex_ge hB (by omega)] at hij
    by_cases hin : 0 < i ∧ i < κ.P B
    · exact hcl (j - κ.P B) (by omega)
        (hij ▸ hc _ ⟨by omega, by unfold P at hin; omega⟩)
    · have hs : j - κ.P B ≠ 0 ∧ j - κ.P B ≠ κ.closeL B := by omega
      rcases (show i = 0 ∨ i = κ.P B by omega) with rfl | rfl
      · have e1 : κ.closeP B (j - κ.P B) = κ.closeP B (κ.closeL B) := by
          rw [← hij]
          simp only [Nat.cast_zero, zero_sub]
          rw [hB.cutPt_start]
          exact hB.close_finish.symm
        exact hs.2 (hB.close_inj (by omega) le_rfl e1)
      · have e1 : κ.closeP B (j - κ.P B) = κ.closeP B 0 := by
          rw [← hij]
          have : ((κ.P B : ℕ) : ℤ) - κ.N0 B = κ.m + (κ.N1 B : ℤ) := by unfold P; push_cast; omega
          rw [this, hB.cutPt_end]
          exact hB.close_start.symm
        exact hs.1 (hB.close_inj (by omega) (Nat.zero_le _) e1)
  · exfalso
    rw [truncVertex_ge hB (by omega), truncVertex_le hB hj'] at hij
    by_cases hin : 0 < j ∧ j < κ.P B
    · exact hcl (i - κ.P B) (by omega)
        (hij ▸ hc _ ⟨by omega, by unfold P at hin; omega⟩)
    · have hs : i - κ.P B ≠ 0 ∧ i - κ.P B ≠ κ.closeL B := by omega
      rcases (show j = 0 ∨ j = κ.P B by omega) with rfl | rfl
      · have e1 : κ.closeP B (i - κ.P B) = κ.closeP B (κ.closeL B) := by
          rw [hij]
          simp only [Nat.cast_zero, zero_sub]
          rw [hB.cutPt_start]
          exact hB.close_finish.symm
        exact hs.2 (hB.close_inj (by omega) le_rfl e1)
      · have e1 : κ.closeP B (i - κ.P B) = κ.closeP B 0 := by
          rw [hij]
          have : ((κ.P B : ℕ) : ℤ) - κ.N0 B = κ.m + (κ.N1 B : ℤ) := by unfold P; push_cast; omega
          rw [this, hB.cutPt_end]
          exact hB.close_start.symm
        exact hs.1 (hB.close_inj (by omega) (Nat.zero_le _) e1)
  · rw [truncVertex_ge hB (by omega), truncVertex_ge hB (by omega)] at hij
    have := hB.close_inj (by omega) (by omega) hij
    omega

/-- **G1.3.** For every box `B` containing the finite core, the canonical truncation is a
simple closed walk (all four sign pairs: the east detour for mixed tails, the single cap at
`B.ymin - 1` or `B.ymax + 1` for equal directions). -/
theorem truncate_isSimple (hB : κ.Covers B) : (κ.truncate hB).IsSimple :=
  truncate_isSimple' hB

/-- The padded comparison rectangle of G1.4: `B.xmin - 1 ≤ c.1 ≤ B.xmax`,
`B.ymin - 1 ≤ c.2 ≤ B.ymax`. -/
def Padded (B : Box) (c : Cell) : Prop :=
  B.xmin - 1 ≤ c.1 ∧ c.1 ≤ B.xmax ∧ B.ymin - 1 ≤ c.2 ∧ c.2 ≤ B.ymax

theorem negative_iff (d : AxisSign) : d = .negative ↔ d.coefficient = -1 := by
  cases d <;> simp [AxisSign.coefficient]

theorem positive_iff (d : AxisSign) : d = .positive ↔ d.coefficient = 1 := by
  cases d <;> simp [AxisSign.coefficient]

theorem rayTerm (B : Box) (d : AxisSign) {y X a b : ℤ} (h1 : B.ymin ≤ y) (h2 : y ≤ B.ymax)
    (hb1 : B.ymin - 1 ≤ b) (hb2 : b ≤ B.ymax) :
    ind (X ≤ a ∧ 0 ≤ (if d.coefficient = 1 then b - y else y - b - 1) ∧
      (if d.coefficient = 1 then b - y else y - b - 1) < (stubLen B d.coefficient y : ℤ)) =
    ind (RayRow d y b ∧ X ≤ a) := by
  apply ind_congr
  cases d <;> simp [RayRow, AxisSign.coefficient, stubLen] <;> omega

theorem leftCount_cast (κ : TwoEndedCut) (c : Cell) :
    (κ.leftCount c : ZMod 2) =
      (∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1)))) +
        ind (RayRow κ.d0 κ.y0 c.2 ∧ κ.X0 ≤ c.1) + ind (RayRow κ.d1 κ.y1 c.2 ∧ κ.X1 ≤ c.1) := by
  simp only [leftCount, ind, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

theorem sideParity_eq (c : Cell) :
    κ.sideParity c =
      (∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1)))) +
        ind (RayRow κ.d0 κ.y0 c.2 ∧ κ.X0 ≤ c.1) + ind (RayRow κ.d1 κ.y1 c.2 ∧ κ.X1 ≤ c.1) :=
  leftCount_cast κ c

theorem ray0Block (hB : κ.Covers B) {c : Cell} (hc : Padded B c) :
    ∑ i ∈ Finset.range (κ.N0 B),
        ind (LeftCross c (κ.cutPt ((i : ℤ) - κ.N0 B)) (κ.cutPt ((i : ℤ) + 1 - κ.N0 B))) =
      ind (RayRow κ.d0 κ.y0 c.2 ∧ κ.X0 ≤ c.1) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨_, hca, hcb1, hcb2⟩ := hc
  have h0 := hB.x0
  rw [← Finset.sum_range_reflect]
  have key : ∀ i ∈ Finset.range (κ.N0 B),
      ind (LeftCross (a, b) (κ.cutPt (((κ.N0 B - 1 - i : ℕ) : ℤ) - κ.N0 B))
        (κ.cutPt (((κ.N0 B - 1 - i : ℕ) : ℤ) + 1 - κ.N0 B))) =
      ind (LeftCross (a, b) (κ.X0, κ.y0 + κ.d0.coefficient * (i : ℤ))
        (κ.X0, κ.y0 + κ.d0.coefficient * ((i : ℤ) + 1))) := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    have e1 : ((κ.N0 B - 1 - i : ℕ) : ℤ) - κ.N0 B = -((i + 1 : ℕ) : ℤ) := by omega
    have e2 : ((κ.N0 B - 1 - i : ℕ) : ℤ) + 1 - κ.N0 B = -(i : ℤ) := by omega
    rw [e1, e2, κ.cutPt_ray0', κ.cutPt_ray0']
    apply ind_congr
    rw [leftCross_comm]
    push_cast
    exact Iff.rfl
  rw [Finset.sum_congr rfl key]
  rw [raySum _ _ _ _ _ (coeff_cases _)]
  exact rayTerm B κ.d0 h0.2.2.1 h0.2.2.2 hcb1 hcb2

theorem ray1Block (hB : κ.Covers B) {c : Cell} (hc : Padded B c) :
    ∑ i ∈ Finset.range (κ.N1 B),
        ind (LeftCross c (κ.cutPt (κ.m + (i : ℤ))) (κ.cutPt (κ.m + (i : ℤ) + 1))) =
      ind (RayRow κ.d1 κ.y1 c.2 ∧ κ.X1 ≤ c.1) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨_, hca, hcb1, hcb2⟩ := hc
  have h1 := hB.x1
  have key : ∀ i ∈ Finset.range (κ.N1 B),
      ind (LeftCross (a, b) (κ.cutPt (κ.m + (i : ℤ))) (κ.cutPt (κ.m + (i : ℤ) + 1))) =
      ind (LeftCross (a, b) (κ.X1, κ.y1 + κ.d1.coefficient * (i : ℤ))
        (κ.X1, κ.y1 + κ.d1.coefficient * ((i : ℤ) + 1))) := by
    intro i _
    have e1 := κ.cutPt_ray1' i
    have e2 := κ.cutPt_ray1' (i + 1)
    push_cast at e2
    rw [show (κ.m : ℤ) + (i : ℤ) + 1 = κ.m + ((i : ℤ) + 1) by ring, e2, e1]
  rw [Finset.sum_congr rfl key]
  rw [raySum _ _ _ _ _ (coeff_cases _)]
  exact rayTerm B κ.d1 h1.2.2.1 h1.2.2.2 hcb1 hcb2

theorem coreBlock (hB : κ.Covers B) (c : Cell) :
    ∑ x ∈ Finset.range κ.m, ind (LeftCross c (κ.cutPt (x : ℤ)) (κ.cutPt ((x : ℤ) + 1))) =
      ∑ x ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt x) (κ.core.pt (x + 1))) := by
  apply Finset.sum_congr rfl
  intro x hx
  have hx := Finset.mem_range.mp hx
  have e1 := κ.cutPt_nat (x := x) (by omega)
  have e2 := κ.cutPt_nat (x := x + 1) (by omega)
  push_cast at e2
  rw [e1, e2]

/-- **G1.4.** On the padded rectangle `B.xmin - 1 ≤ c.1 ≤ B.xmax`, `B.ymin - 1 ≤ c.2 ≤ B.ymax`
the parity of the canonical truncation is the intrinsic side parity. -/
theorem truncate_parity (hB : κ.Covers B) {c : Cell} (hc : Padded B c) :
    (κ.truncate hB).parity c = κ.sideParity c := by
  rw [ClosedWalk.parity_eq_leftParity]
  unfold ClosedWalk.leftParity ClosedWalk.stepSum
  show (∑ i ∈ Finset.range (κ.P B + κ.closeL B),
    ind (LeftCross c (κ.truncVertex B i) (κ.truncVertex B (i + 1)))) = _
  rw [Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range (κ.closeL B), ind (LeftCross c (κ.truncVertex B (κ.P B + x))
      (κ.truncVertex B (κ.P B + x + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [truncVertex_ge hB (by omega), truncVertex_ge hB (by omega)]
    rw [show κ.P B + j - κ.P B = j by omega, show κ.P B + j + 1 - κ.P B = j + 1 by omega]
    unfold ind
    rw [if_neg]
    intro h
    have h1 := hB.close_vertical hj h.1
    have h2 := h.2.1
    have h3 := hc.2.1
    omega
  rw [hzero, add_zero]
  have hfirst : ∑ i ∈ Finset.range (κ.P B),
      ind (LeftCross c (κ.truncVertex B i) (κ.truncVertex B (i + 1))) =
      ∑ i ∈ Finset.range (κ.P B), ind (LeftCross c (κ.cutPt ((i : ℤ) - κ.N0 B))
        (κ.cutPt ((i : ℤ) + 1 - κ.N0 B))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [truncVertex_le hB (by omega), truncVertex_le hB (by omega)]
    push_cast
    rfl
  rw [hfirst]
  have hP : κ.P B = κ.N0 B + (κ.m + κ.N1 B) := by unfold P; omega
  rw [hP, Finset.sum_range_add, Finset.sum_range_add, ray0Block hB hc]
  have hc1 : ∀ x ∈ Finset.range κ.m,
      ind (LeftCross c (κ.cutPt (((κ.N0 B + x : ℕ) : ℤ) - κ.N0 B))
        (κ.cutPt (((κ.N0 B + x : ℕ) : ℤ) + 1 - κ.N0 B))) =
      ind (LeftCross c (κ.cutPt (x : ℤ)) (κ.cutPt ((x : ℤ) + 1))) := by
    intro x _
    rw [show ((κ.N0 B + x : ℕ) : ℤ) - κ.N0 B = x by push_cast; ring,
      show ((κ.N0 B + x : ℕ) : ℤ) + 1 - κ.N0 B = (x : ℤ) + 1 by push_cast; ring]
  have hc2 : ∀ y ∈ Finset.range (κ.N1 B),
      ind (LeftCross c (κ.cutPt (((κ.N0 B + (κ.m + y) : ℕ) : ℤ) - κ.N0 B))
        (κ.cutPt (((κ.N0 B + (κ.m + y) : ℕ) : ℤ) + 1 - κ.N0 B))) =
      ind (LeftCross c (κ.cutPt (κ.m + (y : ℤ))) (κ.cutPt (κ.m + (y : ℤ) + 1))) := by
    intro y _
    rw [show ((κ.N0 B + (κ.m + y) : ℕ) : ℤ) - κ.N0 B = κ.m + (y : ℤ) by push_cast; ring,
      show ((κ.N0 B + (κ.m + y) : ℕ) : ℤ) + 1 - κ.N0 B = κ.m + (y : ℤ) + 1 by push_cast; ring]
  have hs1 := Finset.sum_congr (s₁ := Finset.range κ.m) rfl hc1
  have hs2 := Finset.sum_congr (s₁ := Finset.range (κ.N1 B)) rfl hc2
  rw [hs1, hs2, κ.coreBlock hB c, ray1Block hB hc, sideParity_eq]
  ring

theorem exists_box_list (l : List Point) : ∃ B : Box, ∀ p ∈ l, B.Contains p := by
  induction l with
  | nil => exact ⟨⟨0, 0, 0, 0⟩, by simp⟩
  | cons p l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨⟨min B.xmin p.1, max B.xmax p.1, min B.ymin p.2, max B.ymax p.2⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp only [Box.Contains]; omega
    · have := hB q hq
      simp only [Box.Contains] at this ⊢
      omega

theorem exists_covers (l : List Point) : ∃ B : Box, κ.Covers B ∧ ∀ p ∈ l, B.Contains p := by
  obtain ⟨B, hB⟩ := exists_box_list (((List.range (κ.m + 1)).map κ.core.pt) ++ l)
  exact ⟨B, fun i hi => hB _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)),
    fun p hp => hB p (List.mem_append_right _ hp)⟩

theorem traverses_mem_contains {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hb : B.Contains e.base) (ht : B.Contains e.tip) : B.Contains p ∧ B.Contains q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hb, ht⟩
  · exact ⟨ht, hb⟩

theorem truncate_onWalk (hB : κ.Covers B) {e : UnitEdge} (hb : B.Contains e.base)
    (ht : B.Contains e.tip) : (κ.truncate hB).OnWalk e ↔ κ.isCutEdge e := by
  constructor
  · rintro ⟨i, hi, htr⟩
    change e.Traverses (κ.truncVertex B i) (κ.truncVertex B (i + 1)) at htr
    rw [truncate_length] at hi
    by_cases h : i + 1 ≤ κ.P B
    · rw [truncVertex_le hB (by omega), truncVertex_le hB h] at htr
      refine ⟨(i : ℤ) - κ.N0 B, ?_⟩
      push_cast at htr
      rwa [show (i : ℤ) + 1 - κ.N0 B = (i : ℤ) - κ.N0 B + 1 by ring] at htr
    · rw [truncVertex_ge hB (by omega), truncVertex_ge hB (by omega)] at htr
      exact absurd (traverses_mem_contains htr hb ht).1 (hB.close_outside (by omega))
  · rintro ⟨k, htr⟩
    have hc := traverses_mem_contains htr hb ht
    have h1 := (hB.contains_iff k).mp hc.1
    have h2 := (hB.contains_iff (k + 1)).mp hc.2
    have n0 := hB.N0_pos
    refine ⟨(k + κ.N0 B).toNat, ?_, ?_⟩
    · rw [truncate_length]; unfold P at *; omega
    · change e.Traverses (κ.truncVertex B _) (κ.truncVertex B (_ + 1))
      rw [truncVertex_le hB (by unfold P; omega), truncVertex_le hB (by unfold P; omega)]
      have e1 : (((k + κ.N0 B).toNat : ℕ) : ℤ) - κ.N0 B = k := by omega
      have e2 : (((k + κ.N0 B).toNat + 1 : ℕ) : ℤ) - κ.N0 B = k + 1 := by push_cast; omega
      rw [e1, e2]
      exact htr

theorem mult_cast_eq_ind {w : ClosedWalk} (hs : w.IsSimple) (e : UnitEdge)
    [Decidable (w.OnWalk e)] : (w.multiplicity e : ZMod 2) = ind (w.OnWalk e) := by
  by_cases h : w.OnWalk e
  · rw [(w.cast_multiplicity_eq_one_iff hs e).mpr h]
    unfold ind; rw [if_pos h]
  · have h0 : w.multiplicity e = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (w.multiplicity_le_one hs e) with h' | h'
      · exact h'
      · exact absurd ((w.cast_multiplicity_eq_one_iff hs e).mp (by rw [h']; rfl)) h
    rw [h0]; unfold ind; rw [if_neg h]; rfl

open Classical in
/-- Decidability of cut edges (classical). -/
noncomputable instance (e : UnitEdge) : Decidable (κ.isCutEdge e) := Classical.propDecidable _

theorem mult_cast_trunc (hB : κ.Covers B) {e : UnitEdge} (hb : B.Contains e.base)
    (ht : B.Contains e.tip) :
    ((κ.truncate hB).multiplicity e : ZMod 2) = ind (κ.isCutEdge e) := by
  classical
  rw [mult_cast_eq_ind (κ.truncate_isSimple hB)]
  exact ind_congr (κ.truncate_onWalk hB hb ht)

/-- **Local difference (north).** Crossing the edge `c.northEdge` changes the intrinsic
side parity exactly when the edge is a cut edge (G1.5, first clause; used by G1.4, G1.8). -/
theorem sideParity_north (c : Cell) :
    κ.sideParity c.north = κ.sideParity c + ind (κ.isCutEdge c.northEdge) := by
  obtain ⟨B, hB, hmem⟩ := κ.exists_covers [(c.1, c.2 + 1), (c.1 + 1, c.2 + 1)]
  have p1 := hmem _ (List.mem_cons_self ..)
  have p2 := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Box.Contains] at p1 p2
  have hc : Padded B c := by unfold Padded; omega
  have hn : Padded B c.north := by unfold Padded Cell.north; omega
  have := (κ.truncate hB).parity_north c
  rw [κ.truncate_parity hB hn, κ.truncate_parity hB hc,
    κ.mult_cast_trunc hB (e := c.northEdge) (by simp only [Cell.northEdge, UnitEdge.base, Box.Contains]; omega)
      (by simp only [Cell.northEdge, UnitEdge.tip, Box.Contains]; omega)] at this
  exact this

/-- **Local difference (east).** -/
theorem sideParity_east (c : Cell) :
    κ.sideParity c.east = κ.sideParity c + ind (κ.isCutEdge c.eastEdge) := by
  obtain ⟨B, hB, hmem⟩ := κ.exists_covers [(c.1 + 1, c.2), (c.1 + 1, c.2 + 1)]
  have p1 := hmem _ (List.mem_cons_self ..)
  have p2 := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Box.Contains] at p1 p2
  have hc : Padded B c := by unfold Padded; omega
  have hn : Padded B c.east := by unfold Padded Cell.east; omega
  have := (κ.truncate hB).parity_east c
  rw [κ.truncate_parity hB hn, κ.truncate_parity hB hc,
    κ.mult_cast_trunc hB (e := c.eastEdge) (by simp only [Cell.eastEdge, UnitEdge.base, Box.Contains]; omega)
      (by simp only [Cell.eastEdge, UnitEdge.tip, Box.Contains]; omega)] at this
  exact this

theorem leftCell_padded {B : Box} {p q : Point} (hp : B.Contains p) (hq : B.Contains q)
    (h : UnitStep p q) : Padded B (leftCell p q) ∧ Padded B (rightCell p q) := by
  unfold leftCell rightCell Padded
  simp only [Box.Contains] at hp hq
  simp only [UnitStep] at h
  split_ifs <;> simp only <;> omega

theorem leftValue_eq : κ.leftValue = κ.sideParity (leftCell (κ.cutPt (-1)) (κ.cutPt 0)) := by
  have e1 := κ.cutPt_ray0' 1
  have e2 := κ.cutPt_nat (x := 0) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero] at e1 e2
  rw [e1, e2]
  simp [leftValue, MicroPath.pt, X0, y0]
  rfl

/-- **Flank calibration (the finite-cycle proof behind G1.8, kept inside B1 for G1.15).**
For every oriented cut step `cutPt k → cutPt (k+1)` the left cell has side parity
`leftValue` and the right cell `leftValue + 1`. -/
theorem step_cells (k : ℤ) :
    κ.sideParity (leftCell (κ.cutPt k) (κ.cutPt (k + 1))) = κ.leftValue ∧
    κ.sideParity (rightCell (κ.cutPt k) (κ.cutPt (k + 1))) = κ.leftValue + 1 := by
  obtain ⟨B, hB, hmem⟩ := κ.exists_covers [κ.cutPt k, κ.cutPt (k + 1), κ.cutPt (-1), κ.cutPt 0]
  have q1 := hmem (κ.cutPt k) (by simp)
  have q2 := hmem (κ.cutPt (k + 1)) (by simp)
  have q3 := hmem (κ.cutPt (-1)) (by simp)
  have q4 := hmem (κ.cutPt 0) (by simp)
  have w1 := (hB.contains_iff k).mp q1
  have w2 := (hB.contains_iff (k + 1)).mp q2
  have w3 := (hB.contains_iff (-1)).mp q3
  have n0 := hB.N0_pos
  have hs := κ.truncate_isSimple hB
  have hlen : κ.P B + κ.closeL B = (κ.truncate hB).length := rfl
  have hP : κ.N0 B + κ.m ≤ κ.P B := by unfold P; omega
  have hP2 : (κ.truncate hB).length > κ.P B := by rw [← hlen]; have := hB.closeL_pos; omega
  -- the step at index i for k, and the reference step at index N0 - 1
  have hv : ∀ j : ℤ, -(κ.N0 B : ℤ) < j → j + 1 < κ.m + κ.N1 B →
      (κ.truncate hB).vertex (j + κ.N0 B).toNat = κ.cutPt j ∧
      (κ.truncate hB).vertex ((j + κ.N0 B).toNat + 1) = κ.cutPt (j + 1) ∧
      (j + κ.N0 B).toNat < (κ.truncate hB).length := by
    intro j h1 h2
    refine ⟨?_, ?_, ?_⟩
    · change κ.truncVertex B _ = _
      rw [truncVertex_le hB (by unfold P; omega)]; congr 1; omega
    · change κ.truncVertex B _ = _
      rw [truncVertex_le hB (by unfold P; omega)]; congr 1; push_cast; omega
    · rw [← hlen]; unfold P; omega
  obtain ⟨a1, a2, a3⟩ := hv k (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := hv (-1) (by omega) (by simp at q4 ⊢; have := (hB.contains_iff 0).mp q4; omega)
  have hst1 := UnitStep.symm (κ.cutPt_unitStep k).symm
  have hu1 := κ.cutPt_unitStep k
  have hu0 := κ.cutPt_unitStep (-1)
  have hc1 := leftCell_padded q1 q2 hu1
  have hc0 := leftCell_padded q3 (by simpa using q4) (by simpa using hu0)
  have const := hs.leftCell_parity_const ((k + κ.N0 B).toNat) a3
  have const0 := hs.leftCell_parity_const (((-1 : ℤ) + κ.N0 B).toNat) b3
  rw [a1, a2] at const
  rw [b1, b2] at const0
  have rc := hs.rightCell_parity a3
  rw [a1, a2] at rc
  have hk : (κ.truncate hB).parity (leftCell (κ.cutPt k) (κ.cutPt (k + 1))) = κ.sideParity (leftCell (κ.cutPt k) (κ.cutPt (k + 1))) :=
    κ.truncate_parity hB hc1.1
  have hk' : (κ.truncate hB).parity (rightCell (κ.cutPt k) (κ.cutPt (k + 1))) = κ.sideParity (rightCell (κ.cutPt k) (κ.cutPt (k + 1))) :=
    κ.truncate_parity hB hc1.2
  have h0 : (κ.truncate hB).parity (leftCell (κ.cutPt (-1)) (κ.cutPt (-1 + 1))) = κ.sideParity (leftCell (κ.cutPt (-1)) (κ.cutPt 0)) := by
    have := κ.truncate_parity hB (hc0.1)
    simpa using this
  have hv0 : κ.leftValue = κ.sideParity (leftCell (κ.cutPt (-1)) (κ.cutPt 0)) := κ.leftValue_eq
  have c0 : (κ.truncate hB).parity (leftCell (κ.cutPt k) (κ.cutPt (k + 1))) =
      (κ.truncate hB).parity (leftCell (κ.cutPt (-1)) (κ.cutPt (-1 + 1))) := by
    rw [const, ← const0]
  constructor
  · rw [← hk, c0, h0, hv0]
  · rw [← hk', rc, c0, h0, hv0]

/-- The reversed cut: core reversed, the two outward directions exchanged. -/
def reverse : TwoEndedCut where
  core := κ.core.reverse
  d0 := κ.d1
  d1 := κ.d0
  start_clear := by
    intro i hi h
    rw [MicroPath.len_reverse] at hi
    rw [MicroPath.pt_reverse _ hi, MicroPath.pt_reverse _ (Nat.zero_le _)] at h ⊢
    simp only [Nat.sub_zero] at h ⊢
    exact κ.end_clear (κ.core.len - i) (by omega) h
  end_clear := by
    intro i hi h
    rw [MicroPath.len_reverse] at hi h ⊢
    rw [MicroPath.pt_reverse _ hi, MicroPath.pt_reverse _ le_rfl] at h ⊢
    simp only [Nat.sub_self] at h ⊢
    exact κ.start_clear (κ.core.len - i) (by omega) h
  nondegenerate := by
    intro h
    rw [MicroPath.len_reverse] at h
    exact (κ.nondegenerate h).symm

/-- The translated cut. -/
def translate (t : Position 2) : TwoEndedCut where
  core := κ.core.translate t
  d0 := κ.d0
  d1 := κ.d1
  start_clear := by
    intro i hi h
    rw [MicroPath.len_translate] at hi
    rw [MicroPath.pt_translate _ _ hi, MicroPath.pt_translate _ _ (Nat.zero_le _)] at h ⊢
    have := κ.start_clear i hi (by simpa [MicroPath.tau] using h)
    simpa using this
  end_clear := by
    intro i hi h
    rw [MicroPath.len_translate] at hi h ⊢
    rw [MicroPath.pt_translate _ _ hi, MicroPath.pt_translate _ _ le_rfl] at h ⊢
    have := κ.end_clear i hi (by simpa [MicroPath.tau] using h)
    simpa using this
  nondegenerate := by
    intro h
    rw [MicroPath.len_translate] at h
    exact κ.nondegenerate h

theorem m_eq : κ.m = κ.core.len := rfl

/-- Shift of a unit edge by a translation vector. -/
def _root_.Tile.Geometry.Planar.UnitEdge.shift (τ : Point) : UnitEdge → UnitEdge
  | .horizontal b => .horizontal (b + τ)
  | .vertical b => .vertical (b + τ)

section Translate

variable (t : Position 2)

end Translate

end TwoEndedCut

end Planar

end Geometry

end Tile


