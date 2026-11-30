-- Prove2me | Definitions.hex_73.hex_30.Def_CCT_SPC_U25
-- name    : CCT_SPC_U25
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:51:13.065787+00:00
-- url     : https://prove2.me/theorems/7330372f-57c8-45b9-8421-01c351066bd1
-- title:
--   Schedule-and-packing word program, support unit 25
-- statement:
--   Support unit 25 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPW1`, `SPW2`, `SPW3`, `SPW4`, `SPW5`, `SPW6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_68.hex_6c.Def_CCT_SPC_U12

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spw_ft_aux (l : List IntegerArc) : ∀ acc : List ℕ,
    (l.foldl (fun acc e => if e.tail ∈ acc then acc else acc ++ [e.tail]) acc).length ≤
      acc.length + l.length := by
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    split_ifs
    · have := ih acc; omega
    · have := ih (acc ++ [a.tail]); simp at this; omega

theorem spw_ft_len (l : List IntegerArc) : (firstTails l).length ≤ l.length := by
  have := spw_ft_aux l []; simpa [firstTails] using this

theorem spw_count_heads (l : List IntegerArc) (n : ℕ) :
    ∑ v ∈ Finset.range n, (l.filter (fun e => e.head = v)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    have h : ∀ v, (if decide (a.head = v) = true then (a :: l.filter (fun e => e.head = v)).length
        else (l.filter (fun e => e.head = v)).length) =
        (l.filter (fun e => e.head = v)).length + (if a.head = v then 1 else 0) := by
      intro v; by_cases hv : a.head = v <;> simp [hv]
    simp only [apply_ite List.length, h, Finset.sum_add_distrib]
    have : ∑ v ∈ Finset.range n, (if a.head = v then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]; split_ifs <;> simp
    omega

theorem spw_inArcs_le (G : IntegerInput) (r v : ℕ) :
    (inArcs G r v).length ≤ (G.arcs.filter (fun e => e.head = v)).length := by
  unfold inArcs
  split_ifs
  · simp
  · rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; exact hx.1

theorem spw_prep_len (G : IntegerInput) (r : ℕ) : (prepG G r).arcs.length ≤ G.arcs.length := by
  simp only [prepG, prepArcs, List.length_flatMap, List.length_map]
  have e : ∀ f : ℕ → ℕ, ((List.range G.n).map f).sum = ∑ v ∈ Finset.range G.n, f v := by
    intro f; rw [Finset.sum_eq_multiset_sum]; simp [Finset.range_val, Multiset.range]
  rw [e]
  calc ∑ v ∈ Finset.range G.n, (firstTails (inArcs G r v)).length
      ≤ ∑ v ∈ Finset.range G.n, (G.arcs.filter (fun e => e.head = v)).length :=
        Finset.sum_le_sum fun v _ => (spw_ft_len _).trans (spw_inArcs_le G r v)
    _ ≤ G.arcs.length := spw_count_heads _ _

theorem spw_twords (Gp : IntegerInput) (r d L : ℕ) :
    twords Gp r d L = [(Gp.n : ℤ), (Gp.arcs.length : ℤ), (r : ℤ), (d : ℤ), ((3 * d : ℕ) : ℤ),
      (L : ℤ), 1] ++ arcWords Gp.arcs ++ (List.range Gp.n).map (fun v => (amass Gp r v : ℤ)) := by
  simp [twords, terminalWords]

theorem spw_arcWords_len (xs : List IntegerArc) : (arcWords xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp [arcWords]
  | cons a l ih => simp [arcWords] at ih ⊢; omega

theorem spw_twords_len (Gp : IntegerInput) (r d L : ℕ) :
    (twords Gp r d L).length = 7 + 3 * Gp.arcs.length + Gp.n := by
  rw [spw_twords]; simp [spw_arcWords_len]; omega

theorem spw_aw_getD (xs : List IntegerArc) : ∀ i, i < xs.length →
    (arcWords xs).getD (3 * i) 0 = ((xs.getD i default).tail : ℤ) ∧
    (arcWords xs).getD (3 * i + 1) 0 = ((xs.getD i default).head : ℤ) ∧
    (arcWords xs).getD (3 * i + 2) 0 = ((xs.getD i default).capacity : ℤ) := by
  induction xs with
  | nil => intro i h; simp at h
  | cons a l ih =>
    intro i hi
    have hc : arcWords (a :: l) = [(a.tail : ℤ), (a.head : ℤ), (a.capacity : ℤ)] ++ arcWords l := by
      simp [arcWords]
    rw [hc]
    rcases i with _ | i
    · simp
    · simp only [List.length_cons] at hi
      obtain ⟨h1, h2, h3⟩ := ih i (by omega)
      have e1 : 3 * (i + 1) = 3 + 3 * i := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1, List.getD_append_right _ _ _ _ (by simp)]; simpa using h1
      · rw [e1, List.getD_append_right _ _ _ _ (by simp; omega)]
        simpa [show 3 + 3 * i + 1 - 3 = 3 * i + 1 by omega] using h2
      · rw [e1, List.getD_append_right _ _ _ _ (by simp; omega)]
        simpa [show 3 + 3 * i + 2 - 3 = 3 * i + 2 by omega] using h3

theorem spw_tw_arc (Gp : IntegerInput) (r d L i : ℕ) (hi : i < Gp.arcs.length) :
    (twords Gp r d L).getD (7 + 3 * i) 0 = ((Gp.arcs.getD i default).tail : ℤ) ∧
    (twords Gp r d L).getD (7 + 3 * i + 1) 0 = ((Gp.arcs.getD i default).head : ℤ) ∧
    (twords Gp r d L).getD (7 + 3 * i + 2) 0 = ((Gp.arcs.getD i default).capacity : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := spw_aw_getD Gp.arcs i hi
  have hl := spw_arcWords_len Gp.arcs
  rw [spw_twords, List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega)]
    simpa using h1
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    simpa [show 7 + 3 * i + 1 - 7 = 3 * i + 1 by omega] using h2
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    simpa [show 7 + 3 * i + 2 - 7 = 3 * i + 2 by omega] using h3

theorem spw_tw_mass (Gp : IntegerInput) (r d L v : ℕ) (hv : v < Gp.n) :
    (twords Gp r d L).getD (7 + 3 * Gp.arcs.length + v) 0 = (amass Gp r v : ℤ) := by
  have hl := spw_arcWords_len Gp.arcs
  rw [spw_twords, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, hl, List.length_cons, List.length_nil]
  rw [show 7 + 3 * Gp.arcs.length + v - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 3 * Gp.arcs.length) = v by omega]
  simp [hv]

def spwFill (e : ℕ → ℤ) (w0 k : ℕ) (ws : List ℤ) : ℕ → ℤ :=
  fun j => if w0 ≤ j ∧ j < w0 + k then ws.getD (j - w0) 0 else e j

theorem spw_fill_zero (e : ℕ → ℤ) (w0 : ℕ) (ws : List ℤ) : spwFill e w0 0 ws = e := by
  funext j; simp [spwFill]

theorem spw_fill_step (e : ℕ → ℤ) (w0 k : ℕ) (ws : List ℤ) (z : ℤ) (hz : z = ws.getD k 0) :
    Function.update (spwFill e w0 k ws) (w0 + k) z = spwFill e w0 (k + 1) ws := by
  funext j; simp only [Function.update_apply, spwFill]
  by_cases h : j = w0 + k
  · subst h; simp [hz]
  · simp only [h, if_false]
    congr 1; apply propext; omega

theorem spw_size_cost (x y : ℕ) (h : y ≤ 3 * x) :
    y * (Nat.size y + 2) ^ 2 ≤ 12 * (x * (Nat.size x + 2) ^ 2) := by
  have h1 : Nat.size y ≤ Nat.size x + 2 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self x
    rw [pow_add]; omega
  have h2 : (Nat.size y + 2) ^ 2 ≤ 4 * (Nat.size x + 2) ^ 2 := by
    have : Nat.size y + 2 ≤ 2 * (Nat.size x + 2) := by omega
    calc (Nat.size y + 2) ^ 2 ≤ (2 * (Nat.size x + 2)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * (Nat.size x + 2) ^ 2 := by ring
  calc y * (Nat.size y + 2) ^ 2 ≤ (3 * x) * (4 * (Nat.size x + 2) ^ 2) := Nat.mul_le_mul h h2
    _ = 12 * (x * (Nat.size x + 2) ^ 2) := by ring

end ChenCapacityTerminals.Exact.SP.SPW


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPW

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def spwOne : Fin NV := 0
def spwP : Fin NV := 1
def spwX : Fin NV := 2
def spwI : Fin NV := 3
def spwC : Fin NV := 4
def spwLim : Fin NV := 5
def spwZ : Fin NV := 6

def spwWr : HS := seqs [.eset spwP spwX, .add spwP spwP spwOne]

def SpwInv (A0 : ISt) (w0 k : ℕ) (ws : List ℤ) (B : ISt) : Prop :=
  B.e = spwFill A0.e w0 k ws ∧ B.v spwP = ((w0 + k : ℕ) : ℤ) ∧ B.v spwOne = 1 ∧ B.a = A0.a ∧
  ∀ y : Fin NV, 56 ≤ y.val → B.v y = A0.v y

theorem spw_inv_setv {A0 : ISt} {w0 k : ℕ} {ws : List ℤ} {B : ISt} (h : SpwInv A0 w0 k ws B)
    (y : Fin NV) (hy : y.val < 56) (hp : y ≠ spwP) (ho : y ≠ spwOne) (w : ℤ) :
    SpwInv A0 w0 k ws (B.setv y w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, h4, ?_⟩
  · simp [Ne.symm hp, h2]
  · simp [Ne.symm ho, h3]
  · intro z hz
    have : z ≠ y := by intro e; subst e; omega
    simp [this, h5 z hz]

def SetX (B B1 : ISt) (x : Fin NV) (val : ℤ) : Prop :=
  B1.e = B.e ∧ B1.a = B.a ∧ B1.v x = val ∧ ∀ y, y ≠ x → B1.v y = B.v y

theorem spw_wr (A0 : ISt) (w0 k : ℕ) (ws : List ℤ) (B : ISt) (h : SpwInv A0 w0 k ws B)
    (hx : B.v spwX = ws.getD k 0) (hb : ((w0 + k : ℕ) : ℤ) < 2 ^ (W - 1)) :
    XR W O spwWr B 2 (fun tr B' => tr = [] ∧ SpwInv A0 w0 (k + 1) ws B' ∧
      ∀ y, y ≠ spwP → B'.v y = B.v y) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
  refine XR.seqs_cons0 (spi_eset spwP spwX B (by rw [h2]; positivity) (by rw [h2]; exact hb))
    (fun B1 hB1 => ?_)
  refine XR.seqs_cons0 (spi_add spwP spwP spwOne B1) (fun B2 hB2 => ?_)
  refine XR.skip' ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · subst hB1 hB2
    simp only [ISt.setv_e, ISt.sete, h2, Int.toNat_natCast]
    rw [h1, spw_fill_step _ _ _ _ _ hx]
  · subst hB1 hB2; simp [h2, h3]; omega
  · subst hB1 hB2; simpa [spwOne, spwP] using h3
  · subst hB1 hB2; simp [h4]
  · intro y hy; subst hB1 hB2
    have : y ≠ spwP := by intro e; subst e; revert hy; decide
    simp [this, h5 y hy]
  · intro y hy; subst hB1 hB2; simp [hy]

theorem spw_sw (A0 : ISt) (w0 k : ℕ) (ws : List ℤ) (B : ISt) (h : SpwInv A0 w0 k ws B)
    (s : HS) (cs : ℕ) (val : ℤ)
    (hs : XR W O s B cs (fun tr B1 => tr = [] ∧ SetX B B1 spwX val))
    (hv : val = ws.getD k 0) (hb : ((w0 + k : ℕ) : ℤ) < 2 ^ (W - 1)) :
    XR W O (.seq s spwWr) B (cs + 2) (fun tr B' => tr = [] ∧ SpwInv A0 w0 (k + 1) ws B' ∧
      ∀ y, y ≠ spwP → y ≠ spwX → B'.v y = B.v y) := by
  refine XR.seq0 hs (fun B1 hB1 => ?_)
  obtain ⟨e1, e2, e3, e4⟩ := hB1
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hI : SpwInv A0 w0 k ws B1 := by
    refine ⟨e1 ▸ h1, ?_, ?_, e2 ▸ h4, ?_⟩
    · rw [e4 _ (by decide)]; exact h2
    · rw [e4 _ (by decide)]; exact h3
    · intro y hy
      have : y ≠ spwX := by intro e; subst e; revert hy; decide
      rw [e4 _ this]; exact h5 y hy
  refine XR.mono (spw_wr A0 w0 k ws B1 hI (by rw [e3, hv]) hb) le_rfl ?_
  rintro tr B' ⟨rfl, hI', hfr⟩
  refine ⟨rfl, hI', fun y hy hy' => ?_⟩
  rw [hfr y hy, e4 y hy']

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPW

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem XR.spw_step {s : HS} {r : List HS} {A : ISt} {c c1 : ℕ} {P1 : ISt → Prop}
    {P2 : List IntegerQuery → ISt → Prop} (h1 : XR W O s A c1 (fun tr A1 => tr = [] ∧ P1 A1))
    (h2 : ∀ A1, P1 A1 → XR W O (seqs r) A1 (c - c1) P2) (hc : c1 ≤ c) :
    XR W O (seqs (s :: r)) A c P2 := by
  have := XR.seqs_cons0 h1 h2
  exact XR.mono this (by omega) (fun _ _ h => h)

theorem XR.spw_done {A : ISt} {c : ℕ} {P : List IntegerQuery → ISt → Prop} (h : P [] A) :
    XR W O (seqs []) A c P := XR.mono (XR.skip' h) (Nat.zero_le _) (fun _ _ h => h)

def spwHdr : HS := seqs [
  .setc spwOne 1,
  .mov spwP gFP,
  .setc spwZ 0,
  .seq (.mov spwX gN) spwWr,
  .seq (.aget spwX aG spwZ) spwWr,
  .seq (.mov spwX gR) spwWr,
  .seq (.mov spwX gD) spwWr,
  .seq (seqs [.add spwX gD gD, .add spwX spwX gD]) spwWr,
  .seq (.mov spwX gL) spwWr,
  .seq (.setc spwX 1) spwWr]

theorem spw_tw_hdr (Gp : IntegerInput) (r d L : ℕ) :
    (twords Gp r d L).getD 0 0 = Gp.n ∧ (twords Gp r d L).getD 1 0 = Gp.arcs.length ∧
    (twords Gp r d L).getD 2 0 = r ∧ (twords Gp r d L).getD 3 0 = d ∧
    (twords Gp r d L).getD 4 0 = ((3 * d : ℕ) : ℤ) ∧ (twords Gp r d L).getD 5 0 = L ∧
    (twords Gp r d L).getD 6 0 = 1 := by
  simp [spw_twords]

theorem spw_setx_mov (B : ISt) (y : Fin NV) :
    XR W O (.mov spwX y) B 2 (fun tr B1 => tr = [] ∧ SetX B B1 spwX (B.v y)) :=
  XR.mono (spi_mov spwX y B) le_rfl (by
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, by simp, fun z hz => by simp [hz]⟩)

theorem spw_hdr (hW : 1 ≤ W) (A : ISt) (G : IntegerInput) (r d L : ℕ) (hA : GpAt A G r)
    (hF : Fresh A) (hL : A.v gL = L) (hD : A.v gD = d)
    (hb : ((fpOf A + 7 : ℕ) : ℤ) < 2 ^ (W - 1)) (hw0 : Win W 0) :
    XR W O spwHdr A 200 (fun tr B => tr = [] ∧
      SpwInv A (fpOf A) 7 (twords (prepG G r) r d L) B ∧ B.v spwZ = 0) := by
  set ws := twords (prepG G r) r d L with hws
  set w0 := fpOf A with hw0d
  obtain ⟨t0, t1, t2, t3, t4, t5, t6⟩ := spw_tw_hdr (prepG G r) r d L
  have hfp : A.v gFP = (w0 : ℤ) := by simp [hw0d, fpOf, hF.1]
  have hc1 := cC_1
  have hc0 := cC_0
  have hbk : ∀ k ≤ 7, ((w0 + k : ℕ) : ℤ) < 2 ^ (W - 1) := by
    intro k hk; refine lt_of_le_of_lt ?_ hb; push_cast; omega
  refine XR.spw_step (spi_setc spwOne 1 A) (fun A1 hA1 => ?_) (by rw [cC_1]; omega)
  refine XR.spw_step (spi_mov spwP gFP A1) (fun A2 hA2 => ?_) (by omega)
  refine XR.spw_step (spi_setc spwZ 0 A2) (fun B0 hB0 => ?_) (by rw [cC_0, cC_1]; omega)
  rw [cC_0, cC_1]
  subst hA1 hA2 hB0
  have I0 : SpwInv A w0 0 ws (((A.setv spwOne 1).setv spwP ((A.setv spwOne 1).v gFP)).setv spwZ 0) := by
    refine ⟨by simp [spw_fill_zero], ?_, ?_, rfl, ?_⟩
    · have : (A.setv spwOne 1).v gFP = w0 := by
        simp only [ISt.setv_v, if_neg (show gFP ≠ spwOne by decide)]; exact hfp
      simp only [ISt.setv_v, if_neg (show spwP ≠ spwZ by decide), if_pos rfl]; exact this
    · simp [spwZ, spwP, spwOne]
    · intro y hy
      have h1 : y ≠ spwZ := by intro e; subst e; revert hy; decide
      have h2 : y ≠ spwP := by intro e; subst e; revert hy; decide
      have h3 : y ≠ spwOne := by intro e; subst e; revert hy; decide
      simp [h1, h2, h3]
  set B0 := ((A.setv spwOne 1).setv spwP ((A.setv spwOne 1).v gFP)).setv spwZ 0
  have hz0 : B0.v spwZ = 0 := by simp [B0]

  refine XR.spw_step (spw_sw A w0 0 ws B0 I0 _ _ _ (spw_setx_mov B0 gN) ?_ (hbk 0 (by omega)))
    (fun B1 hB1 => ?_) (by omega)
  · rw [I0.2.2.2.2 gN (by decide), hA.hn, t0]; rfl
  obtain ⟨I1, f1⟩ := hB1

  have hz1 : B1.v spwZ = 0 := by rw [f1 _ (by decide) (by decide), hz0]
  have sx1 : XR W O (.aget spwX aG spwZ) B1 30
      (fun tr B1' => tr = [] ∧ SetX B1 B1' spwX ((prepG G r).arcs.length : ℤ)) := by
    refine XR.mono (spi_aget spwX aG spwZ B1 (by rw [hz1]) (by rw [hz1]; simpa using hw0)) le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, ?_, fun z hz => by simp [hz]⟩
    simp only [ISt.setv_v, if_pos rfl, hz1, Int.toNat_zero]
    rw [I1.2.2.2.1]; exact hA.hm
  refine XR.spw_step (spw_sw A w0 1 ws B1 I1 _ _ _ sx1 t1.symm (hbk 1 (by omega)))
    (fun B2 hB2 => ?_) (by omega)
  obtain ⟨I2, f2⟩ := hB2

  refine XR.spw_step (spw_sw A w0 2 ws B2 I2 _ _ _ (spw_setx_mov B2 gR) ?_ (hbk 2 (by omega)))
    (fun B3 hB3 => ?_) (by omega)
  · rw [I2.2.2.2.2 gR (by decide), hA.hr, t2]
  obtain ⟨I3, f3⟩ := hB3

  refine XR.spw_step (spw_sw A w0 3 ws B3 I3 _ _ _ (spw_setx_mov B3 gD) ?_ (hbk 3 (by omega)))
    (fun B4 hB4 => ?_) (by omega)
  · rw [I3.2.2.2.2 gD (by decide), hD, t3]
  obtain ⟨I4, f4⟩ := hB4

  have sx4 : XR W O (seqs [.add spwX gD gD, .add spwX spwX gD]) B4 2
      (fun tr B1' => tr = [] ∧ SetX B4 B1' spwX ((3 * d : ℕ) : ℤ)) := by
    have hd4 : B4.v gD = d := by rw [I4.2.2.2.2 gD (by decide), hD]
    have := spi_wp_ok (O := O) hW (seqs [.add spwX gD gD, .add spwX spwX gD])
      (fun B1' => SetX B4 B1' spwX ((3 * d : ℕ) : ℤ)) B4 (by
        simp only [seqs, wpI, SetX]
        refine ⟨rfl, rfl, ?_, fun z hz => by simp [hz]⟩
        have hne : gD ≠ spwX := by decide
        simp [hne, hd4]; ring)
    simpa [seqs, wcostI] using this
  refine XR.spw_step (spw_sw A w0 4 ws B4 I4 _ _ _ sx4 t4.symm (hbk 4 (by omega)))
    (fun B5 hB5 => ?_) (by omega)
  obtain ⟨I5, f5⟩ := hB5

  refine XR.spw_step (spw_sw A w0 5 ws B5 I5 _ _ _ (spw_setx_mov B5 gL) ?_ (hbk 5 (by omega)))
    (fun B6 hB6 => ?_) (by omega)
  · rw [I5.2.2.2.2 gL (by decide), hL, t5]
  obtain ⟨I6, f6⟩ := hB6

  have sx6 : XR W O (.setc spwX 1) B6 4 (fun tr B1' => tr = [] ∧ SetX B6 B1' spwX 1) :=
    XR.mono (spi_setc spwX 1 B6) (by rw [cC_1]) (by
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, by simp, fun z hz => by simp [hz]⟩)
  refine XR.spw_step (spw_sw A w0 6 ws B6 I6 _ _ _ sx6 t6.symm (hbk 6 (by omega)))
    (fun B7 hB7 => ?_) (by omega)
  obtain ⟨I7, f7⟩ := hB7
  have dz : ∀ y : Fin NV, y = spwZ → y ≠ spwP ∧ y ≠ spwX := by intro y h; subst h; decide
  refine XR.spw_done ⟨rfl, I7, ?_⟩
  rw [f7 _ (dz _ rfl).1 (dz _ rfl).2, f6 _ (dz _ rfl).1 (dz _ rfl).2, f5 _ (dz _ rfl).1 (dz _ rfl).2,
    f4 _ (dz _ rfl).1 (dz _ rfl).2, f3 _ (dz _ rfl).1 (dz _ rfl).2, f2 _ (dz _ rfl).1 (dz _ rfl).2,
    f1 _ (dz _ rfl).1 (dz _ rfl).2, hz0]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPW

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spw_setx_aget (B : ISt) (t : Fin NA) (k : ℕ) (hi : B.v spwI = k) (hw : Win W k) :
    XR W O (.aget spwX t spwI) B 30 (fun tr B1 => tr = [] ∧ SetX B B1 spwX (B.a t k)) := by
  refine XR.mono (spi_aget spwX t spwI B (by rw [hi]; positivity) (by rw [hi]; simpa using hw))
    le_rfl ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, by simp [hi], fun z hz => by simp [hz]⟩

def spwArcBody : HS := seqs [.seq (.aget spwX aPT spwI) spwWr, .seq (.aget spwX aPH spwI) spwWr,
  .seq (.aget spwX aPC spwI) spwWr]

def spwArcs : HS := seqs [.aget spwLim aG spwZ, hfor spwI spwC spwLim spwOne spwArcBody]

def spwMass : HS := seqs [.mov spwLim gN, hfor spwI spwC spwLim spwOne (.seq (.aget spwX aMA spwI) spwWr)]

theorem spw_arcs (hW : 1 ≤ W) (A : ISt) (G : IntegerInput) (r d L : ℕ) (hA : GpAt A G r)
    (hb : ((fpOf A + 7 + 3 * msz (prepG G r) : ℕ) : ℤ) < 2 ^ (W - 1))
    (hwin : ∀ k ≤ msz (prepG G r), Win W k) (B : ISt)
    (hB : SpwInv A (fpOf A) 7 (twords (prepG G r) r d L) B) (hz : B.v spwZ = 0) :
    XR W O spwArcs B (103 * (prepG G r).arcs.length + 50) (fun tr B' => tr = [] ∧
      SpwInv A (fpOf A) (7 + 3 * (prepG G r).arcs.length) (twords (prepG G r) r d L) B') := by
  set ws := twords (prepG G r) r d L
  set w0 := fpOf A
  set N := (prepG G r).arcs.length with hN
  have hNm : N ≤ msz (prepG G r) := by simp [msz, hN]
  have hbk : ∀ k ≤ 7 + 3 * N, ((w0 + k : ℕ) : ℤ) < 2 ^ (W - 1) := by
    intro k hk; refine lt_of_le_of_lt ?_ hb; push_cast; omega
  refine XR.spw_step (spi_aget spwLim aG spwZ B (by rw [hz]) (by rw [hz]; simpa using hwin 0 (by omega)))
    (fun B1 hB1 => ?_) (by omega)
  subst hB1
  have hlim : (B.setv spwLim (B.a aG (B.v spwZ).toNat)).v spwLim = N := by
    simp [hz, hB.2.2.2.1]; exact hA.hm
  have I0 := spw_inv_setv hB spwLim (by decide) (by decide) (by decide) (B.a aG (B.v spwZ).toNat)
  have hW2 : (N : ℤ) ≤ 2 ^ (W - 1) := by
    have := hbk 0 (by omega); push_cast at this; omega
  have H := spi_hfor (O := O) hW spwI spwC spwLim spwOne (by decide) (by decide) (by decide)
    (by decide) (by decide) spwArcBody N hW2 (fun _ => 96)
    (fun k tr B' => tr = [] ∧ SpwInv A w0 (7 + 3 * k) ws B') _ hlim
    (by simpa [spwOne, spwLim] using I0.2.2.1)
    (fun k tr B' w hI => ⟨⟨hI.1, spw_inv_setv hI.2 _ (by decide) (by decide) (by decide) w⟩,
      ⟨hI.1, spw_inv_setv hI.2 _ (by decide) (by decide) (by decide) w⟩⟩)
    ⟨rfl, I0⟩ ?_
  · refine XR.spw_step (XR.mono H (le_refl _) (fun tr B' h => ⟨h.1, h.2⟩)) (fun B2 hB2 => ?_) ?_
    · exact XR.spw_done ⟨rfl, hB2⟩
    · simp [Finset.sum_const, Finset.card_range]; omega
  · intro k hk tr C hC hi hc ho
    obtain ⟨rfl, IC⟩ := hC
    obtain ⟨a1, a2, a3⟩ := hA.harc k hk
    obtain ⟨u1, u2, u3⟩ := spw_tw_arc (prepG G r) r d L k hk
    have hwk : Win W k := hwin k (by omega)
    rw [show (96 : ℕ) = 32 + (32 + (32 + 0)) from rfl]
    refine XR.seqs_cons (spw_sw A w0 _ ws C IC _ _ _ (spw_setx_aget C aPT k hi hwk)
      (by rw [IC.2.2.2.1, a1, u1]) (hbk _ (by omega))) (fun tr1 C1 hC1 => ?_)
    obtain ⟨rfl, I1, f1⟩ := hC1
    have hi1 : C1.v spwI = k := by rw [f1 _ (by decide) (by decide), hi]
    refine XR.seqs_cons (spw_sw A w0 _ ws C1 I1 _ _ _ (spw_setx_aget C1 aPH k hi1 hwk)
      (by rw [I1.2.2.2.1, a2, u2]) (hbk _ (by omega))) (fun tr2 C2 hC2 => ?_)
    obtain ⟨rfl, I2, f2⟩ := hC2
    have hi2 : C2.v spwI = k := by rw [f2 _ (by decide) (by decide), hi1]
    refine XR.seqs_cons (spw_sw A w0 _ ws C2 I2 _ _ _ (spw_setx_aget C2 aPC k hi2 hwk)
      (by rw [I2.2.2.2.1, a3, u3]) (hbk _ (by omega))) (fun tr3 C3 hC3 => ?_)
    obtain ⟨rfl, I3, f3⟩ := hC3
    refine XR.skip' ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
    · rw [show 7 + 3 * (k + 1) = 7 + 3 * k + 1 + 1 + 1 by ring]; exact I3
    · rw [f3 _ (by decide) (by decide), hi2]
    · rw [f3 _ (by decide) (by decide), f2 _ (by decide) (by decide), f1 _ (by decide) (by decide), hc]
    · rw [f3 _ (by decide) (by decide), f2 _ (by decide) (by decide), f1 _ (by decide) (by decide), ho]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPW

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spw_mass (hW : 1 ≤ W) (A : ISt) (G : IntegerInput) (r d L : ℕ) (hA : GpAt A G r)
    (hb : ((fpOf A + 7 + 3 * msz (prepG G r) : ℕ) : ℤ) < 2 ^ (W - 1))
    (hwin : ∀ k ≤ msz (prepG G r), Win W k) (B : ISt)
    (hB : SpwInv A (fpOf A) (7 + 3 * (prepG G r).arcs.length) (twords (prepG G r) r d L) B) :
    XR W O spwMass B (39 * G.n + 50) (fun tr B' => tr = [] ∧
      SpwInv A (fpOf A) (7 + 3 * (prepG G r).arcs.length + G.n) (twords (prepG G r) r d L) B') := by
  set ws := twords (prepG G r) r d L
  set w0 := fpOf A
  set M := (prepG G r).arcs.length with hM
  have hnm : G.n ≤ msz (prepG G r) := by simp [msz, prepG]
  have hbk : ∀ k ≤ 7 + 3 * M + G.n, ((w0 + k : ℕ) : ℤ) < 2 ^ (W - 1) := by
    intro k hk; refine lt_of_le_of_lt ?_ hb; push_cast
    have : M + G.n = msz (prepG G r) := by simp [msz, prepG, hM]; omega
    omega
  refine XR.spw_step (spi_mov spwLim gN B) (fun B1 hB1 => ?_) (by omega)
  subst hB1
  have hlim : (B.setv spwLim (B.v gN)).v spwLim = G.n := by
    simp [hB.2.2.2.2 gN (by decide)]; exact hA.hn
  have I0 := spw_inv_setv hB spwLim (by decide) (by decide) (by decide) (B.v gN)
  have hW2 : (G.n : ℤ) ≤ 2 ^ (W - 1) := by
    have := hbk 0 (by omega); push_cast at this; omega
  have H := spi_hfor (O := O) hW spwI spwC spwLim spwOne (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.aget spwX aMA spwI) spwWr) G.n hW2 (fun _ => 32)
    (fun k tr B' => tr = [] ∧ SpwInv A w0 (7 + 3 * M + k) ws B') _ hlim
    (by simpa [spwOne, spwLim] using I0.2.2.1)
    (fun k tr B' w hI => ⟨⟨hI.1, spw_inv_setv hI.2 _ (by decide) (by decide) (by decide) w⟩,
      ⟨hI.1, spw_inv_setv hI.2 _ (by decide) (by decide) (by decide) w⟩⟩)
    ⟨rfl, I0⟩ ?_
  · refine XR.spw_step (XR.mono H (le_refl _) (fun tr B' h => ⟨h.1, h.2⟩)) (fun B2 hB2 => ?_) ?_
    · exact XR.spw_done ⟨rfl, hB2⟩
    · simp [Finset.sum_const, Finset.card_range]; omega
  · intro k hk tr C hC hi hc ho
    obtain ⟨rfl, IC⟩ := hC
    have a1 := hA.hmass k hk
    have u1 := spw_tw_mass (prepG G r) r d L k hk
    have hwk : Win W k := hwin k (by omega)
    refine XR.mono (spw_sw A w0 _ ws C IC _ _ _ (spw_setx_aget C aMA k hi hwk)
      (by rw [IC.2.2.2.1, a1, u1]) (hbk _ (by omega))) le_rfl ?_
    rintro tr1 C1 ⟨rfl, I1, f1⟩
    refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
    · rw [show 7 + 3 * M + (k + 1) = 7 + 3 * M + k + 1 by ring]; exact I1
    · rw [f1 _ (by decide) (by decide), hi]
    · rw [f1 _ (by decide) (by decide), hc]
    · rw [f1 _ (by decide) (by decide), ho]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPW

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def spwWriter : HS := seqs [spwHdr, spwArcs, spwMass, .mov bW0 gFP, .sub bLEN spwP gFP,
  .mov bN gN, .mov bQB spwP, .mov gFP spwP]

def spwLen (G : IntegerInput) (r : ℕ) : ℕ := 7 + 3 * (prepG G r).arcs.length + G.n

theorem spw_writer (hW : 1 ≤ W) (A : ISt) (G : IntegerInput) (r d L : ℕ) (hA : GpAt A G r)
    (hF : Fresh A) (hL : A.v gL = L) (hD : A.v gD = d)
    (hb : ((fpOf A + 7 + 3 * msz (prepG G r) : ℕ) : ℤ) < 2 ^ (W - 1))
    (hwin : ∀ k ≤ msz (prepG G r), Win W k) :
    XR W O spwWriter A (400 * (msz (prepG G r) + 1)) (fun tr B => tr = [] ∧
      B.e = spwFill A.e (fpOf A) (spwLen G r) (twords (prepG G r) r d L) ∧ B.a = A.a ∧
      B.v gFP = ((fpOf A + spwLen G r : ℕ) : ℤ) ∧
      (∀ y : Fin NV, 56 ≤ y.val → y ≠ gFP → B.v y = A.v y) ∧
      B.v bW0 = (fpOf A : ℤ) ∧ B.v bLEN = (spwLen G r : ℤ) ∧ B.v bN = (G.n : ℤ) ∧
      B.v bQB = ((fpOf A + spwLen G r : ℕ) : ℤ)) := by
  have hms : msz (prepG G r) = G.n + (prepG G r).arcs.length := rfl
  have hfp : A.v gFP = (fpOf A : ℤ) := by simp [fpOf, hF.1]
  have hb7 : ((fpOf A + 7 : ℕ) : ℤ) < 2 ^ (W - 1) := by
    refine lt_of_le_of_lt ?_ hb; push_cast; omega
  refine XR.spw_step (spw_hdr (O := O) hW A G r d L hA hF hL hD hb7 (hwin 0 (by omega)))
    (fun B1 hB1 => ?_) (by omega)
  refine XR.spw_step (spw_arcs (O := O) hW A G r d L hA hb hwin B1 hB1.1 hB1.2) (fun B2 hB2 => ?_)
    (by omega)
  refine XR.spw_step (spw_mass (O := O) hW A G r d L hA hb hwin B2 hB2) (fun B3 hB3 => ?_)
    (by omega)
  obtain ⟨e3, p3, o3, a3, v3⟩ := hB3
  refine XR.spw_step (spi_mov bW0 gFP B3) (fun B4 hB4 => ?_) (by omega)
  refine XR.spw_step (spi_sub bLEN spwP gFP B4) (fun B5 hB5 => ?_) (by omega)
  refine XR.spw_step (spi_mov bN gN B5) (fun B6 hB6 => ?_) (by omega)
  refine XR.spw_step (spi_mov bQB spwP B6) (fun B7 hB7 => ?_) (by omega)
  refine XR.spw_step (spi_mov gFP spwP B7) (fun B8 hB8 => ?_) (by omega)
  subst hB4 hB5 hB6 hB7 hB8
  have g1 : B3.v gFP = fpOf A := by rw [v3 gFP (by decide), hfp]
  have g2 : B3.v gN = G.n := by rw [v3 gN (by decide), hA.hn]
  refine XR.spw_done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [spwLen] using e3
  · simpa using a3
  · simp [bQB, bN, bLEN, bW0, gFP, spwP] at p3 ⊢; simpa [spwLen] using p3
  · intro y hy hne
    have h1 : y ≠ bW0 := by intro e; subst e; revert hy; decide
    have h2 : y ≠ bLEN := by intro e; subst e; revert hy; decide
    have h3 : y ≠ bN := by intro e; subst e; revert hy; decide
    have h4 : y ≠ bQB := by intro e; subst e; revert hy; decide
    simp [h1, h2, h3, h4, hne, v3 y hy]
  · simp [bQB, bN, bLEN, bW0, gFP] at g1 ⊢; exact g1
  · simp [bQB, bN, bLEN, bW0, gFP, spwP] at p3 g1 ⊢; rw [p3, g1, spwLen]; push_cast; ring
  · simp [bQB, bN, bLEN, bW0, gN] at g2 ⊢; exact g2
  · simp [bQB, bN, bLEN, bW0, gFP, spwP] at p3 ⊢; simpa [spwLen] using p3

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPW

def bbPhase (bb : HS) : HS := .seq spwWriter bb

theorem spw_bbcost_ge (T S : ℕ) : S + 1 ≤ bbCost T S := by
  unfold bbCost
  have : 1 ≤ (Nat.size (T + S + 8) + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc S + 1 ≤ (T + S + 8) * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ this

theorem spw_final (PT : List TrulySubcubicAPSP.Instr) (bb : HS) (hb : SP.SPV.BBCallSpecC PT bb) :
    BBPhaseSpec PT (bbPhase bb) := by
  obtain ⟨cB, wB, hB⟩ := hb
  refine ⟨12 * cB + 400, 16 * wB, ?_⟩
  intro W O G r L d T ticks m A hG hr hA hF hDZ hL hD hd1 hdn hrun hT hwB hws hV
  set c := 12 * cB + 400 with hc
  set Mz := msz (prepG G r) with hMz
  set w0 := fpOf A with hw0
  set len := spwLen G r with hlen
  set ws := twords (prepG G r) r d L with hwsd
  have hm' : (prepG G r).arcs.length ≤ G.arcs.length := spw_prep_len G r
  have hMz' : Mz = G.n + (prepG G r).arcs.length := rfl
  have hlenMz : len ≤ 3 * Mz + 7 := by simp only [hlen, spwLen]; omega
  have hwslen : ws.length = len := by
    rw [hwsd, spw_twords_len]; simp only [hlen, spwLen, prepG]

  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (W - 1) := ⟨_, rfl⟩
  have hX : 1 ≤ (G.n + G.arcs.length + tcap G + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hY : 2 ^ 20 * (w0 + c * (Mz + 8) + 1) < P := by
    rw [hP]; unfold ValB at hV
    calc 2 ^ 20 * (w0 + c * (Mz + 8) + 1) ≤ 2 ^ 20 * (w0 + c * (Mz + 8) + 1) *
        (G.n + G.arcs.length + tcap G + 2) ^ 6 := Nat.le_mul_of_pos_right _ hX
      _ < _ := hV
  have hcMz : 400 * (Mz + 8) ≤ c * (Mz + 8) := Nat.mul_le_mul_right _ (by omega)
  have hW : 1 ≤ W := by
    by_contra h; have : W - 1 = 0 := by omega
    rw [this] at hP; simp at hP; omega
  have hbz : ((w0 + 7 + 3 * Mz : ℕ) : ℤ) < 2 ^ (W - 1) := by
    have : w0 + 7 + 3 * Mz < P := by omega
    rw [hP] at this; exact_mod_cast this
  have hwin : ∀ k ≤ Mz, Win W k := by
    intro k hk; unfold Win; rw [← hP]; omega

  have HW := spw_writer (O := O) hW A G r d L hA hF hL hD hbz hwin
  have hcost : 400 * (Mz + 1) + 12 * cB * bbCost T Mz ≤ c * bbCost T Mz := by
    have := spw_bbcost_ge T Mz
    have : 400 * (Mz + 1) ≤ 400 * bbCost T Mz := Nat.mul_le_mul_left _ this
    rw [hc, Nat.add_mul]; omega
  refine XR.mono (XR.seq0 HW (fun B hB => ?_)) hcost (fun tr A' h => h)
  obtain ⟨he, ha, hfpB, hvB, h0, h1, h2, h3⟩ := hB

  have hQB : ∀ j, w0 + len ≤ j → B.e j = 0 := by
    intro j hj; rw [he]; simp only [spwFill]
    rw [if_neg (by omega)]; exact hF.2 j (by omega)
  have hin : ∀ j < len, B.e (w0 + j) = ws.getD j 0 := by
    intro j hj; rw [he]; simp only [spwFill]; rw [if_pos (by omega)]; congr 1; omega
  have hsz : (wB * (len + T + (w0 + len) + 2)) ^ 4 < 2 ^ (W - 4) := by
    refine lt_of_le_of_lt ?_ hws
    apply Nat.pow_le_pow_left
    have : len + T + (w0 + len) + 2 ≤ 16 * (w0 + G.n + G.arcs.length + T + 2) := by
      simp only [hlen, spwLen]; omega
    calc wB * (len + T + (w0 + len) + 2) ≤ wB * (16 * (w0 + G.n + G.arcs.length + T + 2)) :=
          Nat.mul_le_mul_left _ this
      _ = 16 * wB * (w0 + G.n + G.arcs.length + T + 2) := by ring
  have HB := hB W O B w0 len G.n (w0 + len) T ticks ws m h0 h1 h2 h3 hwslen hin le_rfl hQB
    (by simp only [hlen, spwLen]; omega) (by rw [ha]; exact hDZ.1) (by rw [ha]; exact hDZ.2)
    hrun hT (by omega) hsz
  have hcB : cB * (T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2 ≤ 12 * cB * bbCost T Mz := by
    have := spw_size_cost (T + Mz + 8) (T + len + 8) (by omega)
    unfold bbCost
    calc cB * (T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2
        = cB * ((T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2) := by ring
      _ ≤ cB * (12 * ((T + Mz + 8) * (Nat.size (T + Mz + 8) + 2) ^ 2)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  refine XR.mono HB hcB ?_
  rintro tr A' ⟨rfl, e', v', a', f', z2, z10⟩
  have hgfp : A'.v gFP = ((w0 + len : ℕ) : ℤ) := by rw [v' gFP (by decide), hfpB]
  have hfp' : fpOf A' = w0 + len := by rw [fpOf, hgfp, Int.toNat_natCast]
  have keepv : ∀ y : Fin NV, 56 ≤ y.val → y ≠ gFP → A'.v y = A.v y := by
    intro y hy hne; rw [v' y hy, hvB y hy hne]
  have keepa : ∀ t : Fin NA, 17 ≤ t.val → A'.a t = A.a t := by
    intro t ht; rw [a' t ht, ha]
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfp']; omega
  · rintro t (rfl | rfl | rfl | rfl) <;> exact keepa _ (by decide)
  · intro s _; rw [keepa aG (by decide)]
  · exact keepv gN (by decide) (by decide)
  · exact keepv gR (by decide) (by decide)
  · exact keepv gL (by decide) (by decide)
  · exact keepv gD (by decide) (by decide)
  · funext i; rw [z2 i, hDZ.1 i]
  · funext i; rw [z10 i, hDZ.2 i]
  · rw [hgfp]; positivity
  · intro j hj; rw [hfp'] at hj; rw [e']; exact hQB j hj
  · rw [hfp']; omega
  · intro j hj; rw [e', he]; simp only [spwFill]; rw [if_neg (by omega)]
  · exact keepa aA (by decide)
  · exact keepv gBV (by decide) (by decide)
  · exact keepv gBP (by decide) (by decide)
  · exact keepv gBL (by decide) (by decide)
  · intro v hv; rw [f' v hv, hwslen]

end ChenCapacityTerminals.Exact.SPI


end


