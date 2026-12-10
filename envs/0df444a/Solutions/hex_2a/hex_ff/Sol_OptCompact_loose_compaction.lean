-- Prove2me | solution 1 for OptCompact.loose_compaction
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T21:59:57.080957+00:00
-- url     : https://prove2.me/submissions/4f31738f-e735-4ae5-8cab-25b93541a3cb

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_00.hex_54.Def_GirvingAKS_MGG_Spectral
import Definitions.hex_cc.hex_e4.Def_GirvingAKS_Graph_Square
import Definitions.hex_d6.hex_c6.Def_GirvingAKS_Halver_Mixing
import Definitions.hex_cd.hex_9d.Def_GirvingAKS_Konig_Defs

/-! Reusable circuit-composition library for `OblivCircuit`. -/

namespace OptCompactLib

open OblivCircuit

section Basic

variable {W : Type}

/-- Deterministic run: every gate applied with random value `0`. -/
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)

theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _

theorem runD_nil (mem : ℕ → W) : runD ([] : Circuit W) mem = mem := rfl

theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _

theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]

theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl

theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h

/-- Concatenation of a list of circuits. -/
def seqC (cs : List (Circuit W)) : Circuit W := cs.flatten

theorem runD_seqC : ∀ (cs : List (Circuit W)) mem,
    runD (seqC cs) mem = cs.foldl (fun m c => runD c m) mem
  | [], _ => rfl
  | c :: cs, mem => by
    simp only [seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append]; exact runD_seqC cs _

theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl

theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc

theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc

theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this

end Basic

/-! ## Gates from local memory transformations -/

section GateOf

variable {W : Type} [Inhabited W]

/-- Restrict a memory to the cells in `L` (default elsewhere). -/
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default

/-- A deterministic gate touching exactly the (distinct) cells `L`, which writes to `x ∈ L` the
value `G (mem restricted to L) x`. -/
noncomputable def gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := 1
  m_pos := one_pos
  f v _ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) (L.get i)

theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]

/-- A one-gate circuit. -/
noncomputable def opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Circuit W :=
  [gateOf L hL G]

theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]

theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]

theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl

theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK

/-- If `G` reads only cells of `L`, the restriction is invisible. -/
theorem runD_opC_of_reads (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W))
    (hG : ∀ mem x, x ∈ L → G (restrictL L mem) x = G mem x) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G mem x else mem x := by
  rw [runD_opC]; funext x; split_ifs with h
  · exact hG mem x h
  · rfl

/-! ### Conditional swap of two cells -/

/-- Conditionally swap cells `a` and `b`, if `P` holds of the contents of the cells `ctrl`. -/
noncomputable def cswapG (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ) :
    (ℕ → W) → (ℕ → W) := fun mem x =>
  if P (ctrl.map mem) then (if x = a then mem b else if x = b then mem a else mem x) else mem x

theorem cswapG_reads (L ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) (x : ℕ) (hx : x ∈ L) :
    cswapG ctrl P a b (restrictL L mem) x = cswapG ctrl P a b mem x := by
  have hmap : ctrl.map (restrictL L mem) = ctrl.map mem := by
    apply List.map_congr_left; intro c hcm; simp [restrictL, hc c hcm]
  unfold cswapG; rw [hmap]
  simp only [restrictL, ha, hb, hx, if_true]

/-- One-gate conditional swap circuit on cells `L ⊇ ctrl ∪ {a, b}`. -/
noncomputable def cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool)
    (a b : ℕ) : Circuit W := opC L hL (cswapG ctrl P a b)

theorem runD_cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) :
    runD (cswapC L hL ctrl P a b) mem = cswapG ctrl P a b mem := by
  unfold cswapC
  rw [runD_opC_of_reads L hL _ (fun m x hx => cswapG_reads L ctrl P a b hc ha hb m x hx)]
  funext x; split_ifs with hx
  · rfl
  · unfold cswapG
    have h1 : x ≠ a := fun h => hx (h ▸ ha)
    have h2 : x ≠ b := fun h => hx (h ▸ hb)
    simp [h1, h2]

end GateOf

end OptCompactLib

/-! Record layer: memories viewed as arrays of `s`-word records, and conditional record swaps. -/

namespace OptCompactLib

open OblivCircuit

instance instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩

section Layout

variable {W : Type}

/-- Memory laid out from a record-indexed memory `M : ℕ → Fin s → W`. -/
def lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : ℕ → W := fun a => M (a / s) ⟨a % s, Nat.mod_lt _ hs⟩

/-- Record-indexed view of a memory. -/
def unlay (s : ℕ) (mem : ℕ → W) : ℕ → Fin s → W := fun r j => mem (s * r + j)

theorem lay_apply {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (r : ℕ) (j : Fin s) :
    lay hs M (s * r + j) = M r j := by
  unfold lay
  have h1 : (s * r + j) / s = r := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  have h2 : (s * r + j) % s = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  congr 1
  · exact Fin.ext h2

theorem lay_unlay {s : ℕ} (hs : 0 < s) (mem : ℕ → W) : lay hs (unlay s mem) = mem := by
  funext a; unfold lay unlay; simp only; rw [Nat.div_add_mod]

theorem unlay_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : unlay s (lay hs M) = M := by
  funext r j; unfold unlay; exact lay_apply hs M r j

theorem lay_inj {s : ℕ} (hs : 0 < s) {M M' : ℕ → Fin s → W} (h : lay hs M = lay hs M') :
    M = M' := by
  rw [← unlay_lay hs M, ← unlay_lay hs M', h]

/-- Extend an array of `n` records by zero records. -/
def extZ {w s n : ℕ} (x : Fin n → Rec w s) : ℕ → Rec w s := fun r =>
  if h : r < n then x ⟨r, h⟩ else fun _ => Word.zero w

theorem loadRecs_eq_lay {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) :
    loadRecs x = lay hs (extZ x) := by
  funext a
  unfold loadRecs lay extZ
  by_cases h : a < s * n
  · have h' : a / s < n := (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact h)
    rw [dif_pos h, dif_pos h']
  · have h' : ¬ a / s < n := by
      intro h'; apply h
      have := Nat.div_add_mod a s
      have : a % s < s := Nat.mod_lt _ hs
      nlinarith
    rw [dif_neg h, dif_neg h']

theorem readRecs_lay {w s : ℕ} (hs : 0 < s) (n : ℕ) (M : ℕ → Rec w s) :
    readRecs w s n 0 (lay hs M) = fun i : Fin n => M i := by
  funext i j; unfold readRecs; rw [Nat.zero_add]; exact lay_apply hs M i j

theorem readRecs_lay_base {w s : ℕ} (hs : 0 < s) (n b : ℕ) (M : ℕ → Rec w s) :
    readRecs w s n (s * b) (lay hs M) = fun i : Fin n => M (b + i) := by
  funext i j; unfold readRecs
  rw [show s * b + s * (i : ℕ) + (j : ℕ) = s * (b + i) + j by ring]; exact lay_apply hs M _ j

theorem readRecs_loadRecs {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) :
    readRecs w s n 0 (loadRecs x) = x := by
  rw [loadRecs_eq_lay hs, readRecs_lay]; funext i; simp [extZ, i.2]

end Layout

section Swap

variable {W : Type}

theorem divmod_rec {s : ℕ} (hs : 0 < s) (r : ℕ) (j : Fin s) :
    (s * r + j) / s = r ∧ (s * r + j) % s = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

/-- Swap the contents of cells `a` and `b`. -/
def swapCells (a b : ℕ) (mem : ℕ → W) : ℕ → W := fun x =>
  if x = a then mem b else if x = b then mem a else mem x

/-- Swap word `j` of records `i` and `k`. -/
def swapWord {s : ℕ} (i k : ℕ) (j : Fin s) (M : ℕ → Fin s → W) : ℕ → Fin s → W := fun r j' =>
  if j' = j ∧ r = i then M k j else if j' = j ∧ r = k then M i j else M r j'

theorem swapCells_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (i k : ℕ) (hik : i ≠ k)
    (j : Fin s) : swapCells (s * i + j) (s * k + j) (lay hs M) = lay hs (swapWord i k j M) := by
  rw [← lay_unlay hs (swapCells (s * i + j) (s * k + j) (lay hs M))]
  congr 1
  funext r j'
  unfold unlay swapCells swapWord
  have key : ∀ r' (j'' : Fin s), s * r + j' = s * r' + j'' ↔ r = r' ∧ j' = j'' := by
    intro r' j''
    constructor
    · intro h
      have h1 : (s * r + j') / s = (s * r' + j'') / s := by rw [h]
      have h2 : (s * r + j') % s = (s * r' + j'') % s := by rw [h]
      rw [(divmod_rec hs r j').1, (divmod_rec hs r' j'').1] at h1
      rw [(divmod_rec hs r j').2, (divmod_rec hs r' j'').2] at h2
      exact ⟨by omega, Fin.ext h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h1 : r = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [lay_apply, if_true, and_self]
  · by_cases h2 : r = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h2
      have : ¬ (s * r + j' = s * i + j') := fun h => hik ((key i j').1 h).1.symm
      simp only [this, if_false, lay_apply, if_true, and_self]
      simp [hik.symm]
    · have e1 : ¬ (s * r + j' = s * i + j) := fun h => h1 ((key i j).1 h)
      have e2 : ¬ (s * r + j' = s * k + j) := fun h => h2 ((key k j).1 h)
      rw [if_neg e1, if_neg e2, lay_apply]
      rw [if_neg (fun h => h1 ⟨h.2, h.1⟩), if_neg (fun h => h2 ⟨h.2, h.1⟩)]

/-- Swap all words in `js` of records `i` and `k`. -/
def swapWords {s : ℕ} (i k : ℕ) (js : List (Fin s)) (M : ℕ → Fin s → W) : ℕ → Fin s → W :=
  js.foldl (fun M j => swapWord i k j M) M

theorem swapWords_apply {s : ℕ} (i k : ℕ) (hik : i ≠ k) :
    ∀ (js : List (Fin s)), js.Nodup → ∀ (M : ℕ → Fin s → W) r j',
    swapWords i k js M r j' =
      if j' ∈ js ∧ r = i then M k j' else if j' ∈ js ∧ r = k then M i j' else M r j'
  | [], _, M, r, j' => by simp [swapWords]
  | j :: js, hnd, M, r, j' => by
    have hj : j ∉ js := (List.nodup_cons.1 hnd).1
    have ih := swapWords_apply i k hik js (List.nodup_cons.1 hnd).2
    show swapWords i k js (swapWord i k j M) r j' = _
    rw [ih]
    unfold swapWord
    by_cases hj' : j' = j
    · subst hj'; simp [hj]
    · by_cases hm : j' ∈ js <;> by_cases hr : r = i <;> by_cases hr2 : r = k <;>
        simp_all [Ne.symm hik]

theorem swapWords_all {s : ℕ} (i k : ℕ) (hik : i ≠ k) (js : List (Fin s)) (hnd : js.Nodup)
    (hall : ∀ j, j ∈ js) (M : ℕ → Fin s → W) :
    swapWords i k js M = M ∘ Equiv.swap i k := by
  funext r j'
  rw [swapWords_apply i k hik js hnd]
  simp only [hall, true_and, Function.comp]
  by_cases hr : r = i
  · subst hr; simp
  · by_cases hr2 : r = k
    · subst hr2; simp [hr]
    · rw [Equiv.swap_apply_of_ne_of_ne hr hr2]; simp [hr, hr2]

end Swap

/-! ## Conditional record swap circuit -/

section RecSwap

variable {w : ℕ}

/-- Predicate on the first two control words. -/
def pred2 (P : Word w → Word w → Bool) : List (Word w) → Bool := fun l =>
  P (l.getD 0 default) (l.getD 1 default)

/-- Cells of the gate swapping word `j` of records `i`, `k` (controlled by their headers). -/
def cellsJ (s i k j : ℕ) : List ℕ :=
  if j = 0 then [s * i, s * k] else [s * i, s * k, s * i + j, s * k + j]

theorem cellsJ_nodup {s i k j : ℕ} (hik : i ≠ k) (hj : j < s) : (cellsJ s i k j).Nodup := by
  unfold cellsJ
  have hs : 0 < s := by omega
  have hne : s * i ≠ s * k := fun h => hik (Nat.eq_of_mul_eq_mul_left hs h)
  split_ifs with h0
  · simp [hne]
  · have a1 : s * i ≠ s * i + j := by omega
    have a2 : s * i ≠ s * k + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a3 : s * k ≠ s * i + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a4 : s * k ≠ s * k + j := by omega
    have a5 : s * i + j ≠ s * k + j := by omega
    simp [hne, a1, a2, a3, a4, a5, h0]

/-- Gate circuit conditionally swapping word `j` of records `i` and `k`. -/
noncomputable def wordSwapC (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) : Circuit (Word w) :=
  if h : i ≠ k ∧ j < s then
    cswapC (cellsJ s i k j) (cellsJ_nodup h.1 h.2) [s * i, s * k] (pred2 P) (s * i + j) (s * k + j)
  else []

/-- Conditional swap of records `i` and `k` (all `s` words), if `P (hdr i) (hdr k)`; the header
is swapped last. -/
noncomputable def recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) : Circuit (Word w) :=
  seqC ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC s i k P j.val))

theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]

theorem cost_wordSwapC_le' (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := cost_wordSwapC_le s i k P j

theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith

theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil

theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _

theorem runD_wordSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (j : Fin s) (M : ℕ → Rec w s) :
    runD (wordSwapC s i k P j) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWord i k j M else M) := by
  unfold wordSwapC
  rw [dif_pos ⟨hik, j.2⟩]
  rw [runD_cswapC]
  · unfold cswapG
    have hc : ([s * i, s * k].map (lay hs M)) = [M i ⟨0, hs⟩, M k ⟨0, hs⟩] := by
      simp only [List.map_cons, List.map_nil]
      have e1 := lay_apply hs M i ⟨0, hs⟩; have e2 := lay_apply hs M k ⟨0, hs⟩
      simp only [Nat.add_zero] at e1 e2; rw [e1, e2]
    rw [hc]
    simp only [pred2, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs with hP
    · rw [← swapCells_lay hs M i k hik j]; rfl
    · rfl
  · intro c hc; unfold cellsJ; split_ifs <;> simp at hc ⊢ <;> omega
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]

theorem runD_recSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (M : ℕ → Rec w s) :
    runD (recSwapC s i k P) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then M ∘ Equiv.swap i k else M) := by
  have gen : ∀ (js : List (Fin s)), js.Nodup → (∀ j ∈ js.dropLast, j.val ≠ 0) →
      ∀ M : ℕ → Rec w s,
      runD (seqC (js.map (fun j : Fin s => wordSwapC s i k P j.val))) (lay hs M) =
        lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWords i k js M else M) := by
    intro js
    induction js with
    | nil => intro _ _ M; split_ifs <;> rfl
    | cons j js ih =>
      intro hnd hnz M
      simp only [List.map_cons, seqC, List.flatten_cons]
      rw [runD_append]
      rw [runD_wordSwapC hs i k hik P j M]
      have ih' := ih (List.nodup_cons.1 hnd).2
      by_cases hP : P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩)
      · rw [if_pos hP]
        cases js with
        | nil =>
          simp only [List.map_nil]
          show lay hs (swapWord i k j M) = _
          rw [if_pos hP]; rfl
        | cons j2 js2 =>
          have hj0 : j.val ≠ 0 := hnz j (by simp)
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' (swapWord i k j M)
          unfold seqC at this; rw [this]
          have h0 : ∀ r, swapWord i k j M r ⟨0, hs⟩ = M r ⟨0, hs⟩ := by
            intro r; unfold swapWord
            have : (⟨0, hs⟩ : Fin s) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            simp [this]
          rw [h0, h0, if_pos hP, if_pos hP]
          rfl
      · rw [if_neg hP]
        cases js with
        | nil => simp only [List.map_nil]; rw [if_neg hP]; rfl
        | cons j2 js2 =>
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' M
          unfold seqC at this; rw [this, if_neg hP, if_neg hP]
  unfold recSwapC
  rw [gen (List.finRange s).reverse (List.nodup_reverse.2 (List.nodup_finRange s))]
  · split_ifs with hP
    · congr 1
      exact swapWords_all i k hik _ (List.nodup_reverse.2 (List.nodup_finRange s))
        (fun j => by simp) M
    · rfl
  · intro j hj
    rw [List.dropLast_reverse] at hj
    simp only [List.mem_reverse] at hj
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [List.finRange_succ, List.tail_cons] at hj
    simp only [List.mem_map] at hj
    obtain ⟨a, -, rfl⟩ := hj
    simp

end RecSwap

end OptCompactLib

/-! Oblivious sorting of records from Girving's AKS network (Theorem 4.1). -/

namespace OptCompactLib

open OblivCircuit OptCompact

section SortNet

variable {w s n : ℕ}

theorem extZ_swap (x : Fin n → Rec w s) (a b : Fin n) :
    extZ x ∘ Equiv.swap (a : ℕ) (b : ℕ) = extZ (x ∘ Equiv.swap a b) := by
  funext r
  simp only [Function.comp]
  by_cases ha : r = a
  · subst ha; simp [extZ, Equiv.swap_apply_left]
  · by_cases hb : r = b
    · subst hb; simp [extZ, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold extZ
      split_ifs with h
      · have ha' : (⟨r, h⟩ : Fin n) ≠ a := fun e => ha (congrArg Fin.val e ▸ rfl)
        have hb' : (⟨r, h⟩ : Fin n) ≠ b := fun e => hb (congrArg Fin.val e ▸ rfl)
        simp [Equiv.swap_apply_of_ne_of_ne ha' hb']
      · rfl

/-- The record-level action of a comparator: swap records `i < j` if `key j < key i`. -/
def recAct (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    Fin n → Rec w s :=
  if key (header hs (y c.j)) < key (header hs (y c.i)) then y ∘ Equiv.swap c.i c.j else y

/-- Circuit of one comparator. -/
noncomputable def compC (s : ℕ) (key : Word w → ℕ) (c : Comparator n) : Circuit (Word w) :=
  recSwapC s c.i c.j (fun a b => decide (key b < key a))

theorem runD_compC (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    runD (compC s key c) (lay hs (extZ y)) = lay hs (extZ (recAct hs key c y)) := by
  unfold compC
  have hne : (c.i : ℕ) ≠ c.j := Nat.ne_of_lt c.h
  rw [runD_recSwapC hs _ _ hne]
  have e1 : extZ y c.i = y c.i := by simp [extZ]
  have e2 : extZ y c.j = y c.j := by simp [extZ]
  rw [e1, e2]
  unfold recAct header
  split_ifs with h1 h2 h2
  · rw [extZ_swap]
  · simp at h1; omega
  · simp at h1; omega
  · rfl

/-- Circuit of a list of comparators. -/
noncomputable def netC (s : ℕ) (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit (Word w) := seqC (cs.map (compC s key))

theorem runD_netC (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    runD (netC s key cs) (lay hs (extZ y)) =
      lay hs (extZ (cs.foldl (fun y c => recAct hs key c y) y))
  | [], y => rfl
  | c :: cs, y => by
    unfold netC; simp only [List.map_cons, seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append, runD_compC]
    exact runD_netC hs key cs _

/-- The transposition performed by one comparator on a key vector. -/
def tauOf (c : Comparator n) (k : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if k c.j < k c.i then Equiv.swap c.i c.j else 1

/-- The permutation performed by a list of comparators on a key vector. -/
def permOf : List (Comparator n) → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | [], _ => 1
  | c :: cs, k => tauOf c k * permOf cs (k ∘ tauOf c k)

theorem fold_recAct_eq (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    cs.foldl (fun y c => recAct hs key c y) y =
      y ∘ permOf cs (fun i => key (header hs (y i)))
  | [], y => by simp [permOf]
  | c :: cs, y => by
    simp only [List.foldl_cons, permOf]
    set k : Fin n → ℕ := fun i => key (header hs (y i)) with hk
    have hτ : recAct hs key c y = y ∘ tauOf c k := by
      unfold recAct tauOf; split_ifs <;> simp_all
    rw [hτ, fold_recAct_eq hs key cs]
    have : (fun i => key (header hs ((y ∘ ⇑(tauOf c k)) i))) = k ∘ tauOf c k := rfl
    rw [this, Equiv.Perm.coe_mul]; rfl

theorem keys_fold_recAct (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    (fun i => key (header hs ((cs.foldl (fun y c => recAct hs key c y) y) i))) =
      cs.foldl (fun acc c => c.apply acc) (fun i => key (header hs (y i)))
  | [], y => rfl
  | c :: cs, y => by
    simp only [List.foldl_cons]
    rw [keys_fold_recAct hs key cs]
    congr 1
    funext t
    unfold recAct Comparator.apply
    have hij : c.i ≠ c.j := ne_of_lt c.h
    split_ifs with h1 h2 h3 h2 h3
    · subst h2; simp [Equiv.swap_apply_left]; omega
    · subst h3; simp [Equiv.swap_apply_right]; omega
    · simp [Equiv.swap_apply_of_ne_of_ne h2 h3]
    · subst h2; simp; omega
    · subst h3; simp; omega
    · rfl

theorem cost_netC_le (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.cost (netC (w := w) s key cs) ≤ cs.length * (4 * s) := by
  unfold netC
  have := cost_seqC_le (cs.map (compC (w := w) s key)) (4 * s) (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
    exact cost_recSwapC _ _ _ _)
  simpa using this

theorem det_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.Deterministic (netC (w := w) s key cs) := by
  unfold netC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact det_recSwapC _ _ _ _

theorem arity_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.MaxArity (netC (w := w) s key cs) 4 := by
  unfold netC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact arity_recSwapC _ _ _ _

theorem MaxArity.mono {W : Type} {c : Circuit W} {K K' : ℕ} (h : Circuit.MaxArity c K)
    (hK : K ≤ K') : Circuit.MaxArity c K' := fun g hg => (h g hg).trans hK

end SortNet

theorem oblivious_sort_main (w s n : ℕ) (hs : 0 < s) (key : Word w → ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => key (header hs (x i))) ∧
        IsSortedBy (fun r => key (header hs r)) x (readRecs w s n 0 (c.run t (loadRecs x))) := by
  set cs := (network n).comparators
  refine ⟨netC s key cs, det_netC key cs, MaxArity.mono (arity_netC key cs) (by norm_num), ?_,
    permOf cs, ?_⟩
  · have h1 := cost_netC_le (w := w) (s := s) key cs
    have h2 := network_size_le n
    unfold ComparatorNetwork.size at h2
    calc Circuit.cost (netC s key cs) ≤ cs.length * (4 * s) := h1
      _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
      _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
        have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
        calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
            = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
          _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
          _ = _ := by ring
  · intro x t
    have hrun : (netC s key cs).run t (loadRecs x) =
        lay hs (extZ (cs.foldl (fun y c => recAct hs key c y) x)) := by
      rw [run_eq_runD _ (det_netC key cs), loadRecs_eq_lay hs, runD_netC]
    have hread : readRecs w s n 0 ((netC s key cs).run t (loadRecs x)) =
        cs.foldl (fun y c => recAct hs key c y) x := by
      rw [hrun, readRecs_lay]; funext i; simp [extZ]
    rw [hread]
    have hfold := fold_recAct_eq hs key cs x
    refine ⟨hfold, ⟨permOf cs _, hfold⟩, ?_⟩
    have hk := keys_fold_recAct hs key cs x
    have hmono := network_sorts n ℕ (fun i => key (header hs (x i)))
    unfold ComparatorNetwork.exec at hmono
    intro a b hab
    have := hmono hab
    rw [← hk] at this
    exact this

end OptCompactLib

namespace OptCompactLib

open OblivCircuit OptCompact

/-- Loose compaction from a partial injection: every marked output entry is a copy of an input
entry, distinct marked outputs come from distinct inputs, and every marked input is copied. -/
theorem loose_of_inj {α : Type} (p : α → Bool) {N M : ℕ} (x : Fin N → α) (y : Fin M → α)
    (src : Fin M → Fin N)
    (hsrc : ∀ t, p (y t) = true → y t = x (src t))
    (hinj : ∀ t t', p (y t) = true → p (y t') = true → src t = src t' → t = t')
    (hsurj : ∀ i, p (x i) = true → ∃ t, p (y t) = true ∧ src t = i) :
    IsLooseCompaction p x y := by
  classical
  unfold IsLooseCompaction
  rw [Multiset.filter_map, Multiset.filter_map]
  have hA : Multiset.filter ((fun a => p a = true) ∘ y) Finset.univ.val =
      (Finset.univ.filter fun t => p (y t) = true).val := by rw [Finset.filter_val]; rfl
  have hB : Multiset.filter ((fun a => p a = true) ∘ x) Finset.univ.val =
      (Finset.univ.filter fun i => p (x i) = true).val := by rw [Finset.filter_val]; rfl
  rw [hA, hB]
  set A := Finset.univ.filter fun t => p (y t) = true
  set B := Finset.univ.filter fun i => p (x i) = true
  have h1 : A.val.map y = A.val.map (x ∘ src) := by
    apply Multiset.map_congr rfl
    intro t ht
    have : p (y t) = true := by simpa [A] using (Finset.mem_def.mpr ht)
    exact hsrc t this
  have hinjOn : Set.InjOn src A := by
    intro t ht t' ht' he
    exact hinj t t' (by simpa [A] using ht) (by simpa [A] using ht') he
  have h2 : A.image src = B := by
    ext i
    simp only [Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← hsrc t ht]; exact ht
    · intro hi; exact hsurj i hi
  rw [h1, ← Multiset.map_map, ← Finset.image_val_of_injOn hinjOn, h2]

end OptCompactLib

namespace OptCompactLib

open OblivCircuit OptCompact

theorem countMarked_perm {α : Type} (p : α → Bool) {n : ℕ} (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    countMarked p (x ∘ σ) = countMarked p x := by
  classical
  unfold countMarked
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact σ.injective h
  · intro j hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩

/-- Loose compaction by sorting (used when `⌈log₂ n⌉` is not astronomically large). -/
theorem loose_small (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hc : Nat.clog 2 n ≤ 2 ^ 284) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 500 * s * n ∧
      ∀ (x : Fin n → Rec w s), countMarked (fun r => mark (header hs r)) x * 2 ^ 38 ≤ n →
        ∀ t : c.Tape,
          IsLooseCompaction (fun r => mark (header hs r)) x
            (readRecs w s ((n + 1) / 2) 0 (c.run t (loadRecs x))) := by
  classical
  obtain ⟨c, hdet, har, hcost, σ, hσ⟩ :=
    oblivious_sort_main w s n hs (fun h => if mark h then 0 else 1)
  refine ⟨c, hdet, har, ?_, ?_⟩
  · refine hcost.trans ?_
    have h1 : (10 : ℕ) ^ 65 ≤ 2 ^ 216 := by norm_num
    calc 10 ^ 65 * s * n * Nat.clog 2 n ≤ 2 ^ 216 * s * n * 2 ^ 284 := by gcongr
      _ = 2 ^ 500 * s * n := by
        rw [show (2:ℕ) ^ 500 = 2 ^ 216 * 2 ^ 284 by rw [← pow_add]]; ring
  · intro x hx t
    obtain ⟨hy, -, hmono⟩ := hσ x t
    set y := readRecs w s n 0 (c.run t (loadRecs x)) with hydef
    set τ := σ (fun i => (fun h => if mark h then 0 else 1) (header hs (x i)))
    have hle : (n + 1) / 2 ≤ n := by omega
    have hz : ∀ i : Fin ((n + 1) / 2),
        readRecs w s ((n + 1) / 2) 0 (c.run t (loadRecs x)) i = y (Fin.castLE hle i) := by
      intro i; rfl
    apply loose_of_inj _ x _ (fun i => τ (Fin.castLE hle i))
    · intro i _; rw [hz, hy]; rfl
    · intro i j _ _ h
      have := τ.injective h
      exact Fin.castLE_injective hle this
    · intro i hi
      set t0 := τ.symm i
      have hyt0 : y t0 = x i := by rw [hy]; simp [t0]
      -- every position up to t0 is marked
      have hall : ∀ j : Fin n, j ≤ t0 → mark (header hs (y j)) = true := by
        intro j hj
        have := hmono hj
        simp only [Function.comp, hyt0, hi] at this
        by_contra hne
        simp [hne] at this
      have hcnt : t0.val + 1 ≤ countMarked (fun r => mark (header hs r)) y := by
        unfold countMarked
        have : (Finset.univ.filter fun j : Fin n => j ≤ t0) ⊆
            Finset.univ.filter fun j => mark (header hs (y j)) = true := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hall j hj
        refine le_trans ?_ (Finset.card_le_card this)
        have : (Finset.univ.filter fun j : Fin n => j ≤ t0) = Finset.Iic t0 := by
          ext j; simp
        rw [this, Fin.card_Iic]
      have hcy : countMarked (fun r => mark (header hs r)) y =
          countMarked (fun r => mark (header hs r)) x := by
        rw [hy]; exact countMarked_perm _ x τ
      have ht0 : t0.val < (n + 1) / 2 := by
        have h38 : (1 : ℕ) ≤ 2 ^ 38 := Nat.one_le_two_pow
        have : countMarked (fun r => mark (header hs r)) x * 2 ≤ n := by
          calc _ ≤ countMarked (fun r => mark (header hs r)) x * 2 ^ 38 := by
                apply Nat.mul_le_mul_left; norm_num
            _ ≤ n := hx
        omega
      refine ⟨⟨t0.val, ht0⟩, ?_, ?_⟩
      · rw [hz]
        have : Fin.castLE hle ⟨t0.val, ht0⟩ = t0 := Fin.ext rfl
        rw [this, hyt0]; exact hi
      · simp [t0]

end OptCompactLib

/-! Generic single-target gates, phases (lists of gates) and their semantics when no gate reads a
cell written in the same phase. Also an encoding of finite types into words. -/

namespace OptCompactLib

open OblivCircuit

variable {w : ℕ}

/-- A gate that writes the single cell `tgt` with `f (contents of rds) (old contents)`. -/
structure GS (w : ℕ) where
  tgt : ℕ
  rds : List ℕ
  f : List (Word w) → Word w → Word w

def GS.sem (g : GS w) (mem : ℕ → Word w) : ℕ → Word w :=
  Function.update mem g.tgt (g.f (g.rds.map mem) (mem g.tgt))

def GS.ok (g : GS w) : Prop := (g.tgt :: g.rds).Nodup ∧ g.rds.length ≤ 7

noncomputable def GS.comp (g : GS w) : Circuit (Word w) := by
  classical
  exact if h : (g.tgt :: g.rds).Nodup then opC (g.tgt :: g.rds) h (fun mem => g.sem mem) else []

theorem GS.runD_comp (g : GS w) (h : g.ok) (mem : ℕ → Word w) : runD g.comp mem = g.sem mem := by
  classical
  unfold GS.comp; rw [dif_pos h.1]
  rw [runD_opC_of_reads]
  · funext x; split_ifs with hx
    · rfl
    · unfold GS.sem
      have : x ≠ g.tgt := fun e => hx (e ▸ List.mem_cons_self)
      rw [Function.update_of_ne this]
  · intro m x hx
    unfold GS.sem
    have h1 : g.rds.map (restrictL (g.tgt :: g.rds) m) = g.rds.map m := by
      apply List.map_congr_left; intro c hc; simp [restrictL, hc]
    have h2 : restrictL (g.tgt :: g.rds) m g.tgt = m g.tgt := by simp [restrictL]
    rw [h1, h2]
    by_cases e : x = g.tgt
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]; simp [restrictL, hx]

theorem GS.cost_comp (g : GS w) : Circuit.cost g.comp ≤ g.rds.length + 1 := by
  classical
  unfold GS.comp; split_ifs
  · rw [cost_opC]; simp
  · simp [cost_nil]

theorem GS.det_comp (g : GS w) : Circuit.Deterministic g.comp := by
  classical
  unfold GS.comp; split_ifs
  · exact det_opC _ _ _
  · exact det_nil

theorem GS.arity_comp (g : GS w) (h : g.ok) : Circuit.MaxArity g.comp 8 := by
  classical
  unfold GS.comp; rw [dif_pos h.1]
  apply arity_opC; simp; have := h.2; omega

/-- A phase. -/
def semL (gs : List (GS w)) (mem : ℕ → Word w) : ℕ → Word w := gs.foldl (fun m g => g.sem m) mem

noncomputable def compL (gs : List (GS w)) : Circuit (Word w) := seqC (gs.map GS.comp)

def costL (gs : List (GS w)) : ℕ := (gs.map fun g => g.rds.length + 1).sum

theorem runD_compL : ∀ (gs : List (GS w)), (∀ g ∈ gs, g.ok) → ∀ mem,
    runD (compL gs) mem = semL gs mem
  | [], _, _ => rfl
  | g :: gs, h, mem => by
    simp only [compL, List.map_cons, seqC, List.flatten_cons] at *
    rw [runD_append, GS.runD_comp g (h g List.mem_cons_self)]
    exact runD_compL gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) _

theorem cost_compL : ∀ (gs : List (GS w)), Circuit.cost (compL gs) ≤ costL gs
  | [] => by simp [compL, seqC, costL, cost_nil]
  | g :: gs => by
    simp only [compL, List.map_cons, seqC, List.flatten_cons, costL, List.sum_cons] at *
    rw [cost_append]
    exact Nat.add_le_add (GS.cost_comp g) (cost_compL gs)

theorem det_compL (gs : List (GS w)) : Circuit.Deterministic (compL gs) := by
  apply det_seqC; intro c hc; simp only [List.mem_map] at hc; obtain ⟨g, -, rfl⟩ := hc
  exact GS.det_comp g

theorem arity_compL (gs : List (GS w)) (h : ∀ g ∈ gs, g.ok) : Circuit.MaxArity (compL gs) 8 := by
  apply arity_seqC; intro c hc; simp only [List.mem_map] at hc; obtain ⟨g, hg, rfl⟩ := hc
  exact GS.arity_comp g (h g hg)

theorem semL_append (gs hs : List (GS w)) (mem : ℕ → Word w) :
    semL (gs ++ hs) mem = semL hs (semL gs mem) := by
  simp [semL, List.foldl_append]

theorem costL_append (gs hs : List (GS w)) : costL (gs ++ hs) = costL gs + costL hs := by
  simp [costL]

theorem costL_flatMap {β : Type} (L : List β) (F : β → List (GS w)) (C : ℕ)
    (h : ∀ b ∈ L, costL (F b) ≤ C) : costL (L.flatMap F) ≤ L.length * C := by
  induction L with
  | nil => simp [costL]
  | cons b L ih =>
    rw [List.flatMap_cons, costL_append, List.length_cons]
    have h1 := h b List.mem_cons_self
    have h2 := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    rw [Nat.succ_mul]; omega

theorem costL_single (g : GS w) : costL [g] = g.rds.length + 1 := by simp [costL]

/-- Semantics of a phase in which no gate reads a cell written in the phase. -/
theorem semL_eq (gs : List (GS w)) (hrd : ∀ g ∈ gs, ∀ r ∈ g.rds, ∀ g' ∈ gs, r ≠ g'.tgt)
    (mem : ℕ → Word w) (a : ℕ) :
    semL gs mem a = (gs.filter (fun g => g.tgt = a)).foldl
      (fun acc g => g.f (g.rds.map mem) acc) (mem a) := by
  induction gs generalizing mem with
  | nil => rfl
  | cons g gs ih =>
    have ih' := ih (fun g1 hg1 r hr g2 hg2 => hrd g1 (List.mem_cons_of_mem _ hg1) r hr g2
      (List.mem_cons_of_mem _ hg2)) (g.sem mem)
    simp only [semL, List.foldl_cons] at ih' ⊢
    rw [ih']
    have hreads : ∀ g1 ∈ gs, g1.rds.map (g.sem mem) = g1.rds.map mem := by
      intro g1 hg1; apply List.map_congr_left; intro r hr
      unfold GS.sem
      rw [Function.update_of_ne (hrd g1 (List.mem_cons_of_mem _ hg1) r hr g List.mem_cons_self)]
    have hfold : ∀ (L : List (GS w)), (∀ g1 ∈ L, g1 ∈ gs) → ∀ init,
        L.foldl (fun acc g1 => g1.f (g1.rds.map (g.sem mem)) acc) init =
        L.foldl (fun acc g1 => g1.f (g1.rds.map mem) acc) init := by
      intro L hL
      induction L with
      | nil => intro; rfl
      | cons g1 L ihL =>
        intro init
        simp only [List.foldl_cons]
        rw [hreads g1 (hL g1 List.mem_cons_self)]
        exact ihL (fun g2 hg2 => hL g2 (List.mem_cons_of_mem _ hg2)) _
    rw [hfold _ (fun g1 hg1 => (List.mem_filter.1 hg1).1)]
    by_cases e : g.tgt = a
    · rw [List.filter_cons_of_pos (by simpa using e), List.foldl_cons]
      congr 1
      unfold GS.sem; subst e; simp
    · rw [List.filter_cons_of_neg (by simpa using e)]
      congr 1
      unfold GS.sem; rw [Function.update_of_ne (Ne.symm e)]

/-- Folding steps each of which is either the identity or the constant `V`. -/
theorem foldl_idconst {β α : Type} (L : List β) (F : β → Prop) [DecidablePred F]
    (step : β → α → α) (V : α) (h : ∀ b ∈ L, ∀ x, step b x = if F b then V else x) (init : α) :
    L.foldl (fun acc b => step b acc) init = if ∃ b ∈ L, F b then V else init := by
  induction L generalizing init with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldl_cons]
    rw [ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')), h b List.mem_cons_self]
    by_cases hb : F b
    · simp only [hb, if_true]
      have : ∃ b' ∈ b :: L, F b' := ⟨b, List.mem_cons_self, hb⟩
      rw [if_pos this]; split_ifs <;> rfl
    · simp only [hb, if_false, List.mem_cons, exists_eq_or_imp, false_or]

/-! ### Encoding finite types in words -/

section Codec

variable {α : Type} [Fintype α] [Nonempty α]

noncomputable def enc (h : Fintype.card α ≤ 2 ^ w) (a : α) : Word w :=
  Fin.castLE h (Fintype.equivFin α a)

noncomputable def dec (_h : Fintype.card α ≤ 2 ^ w) (x : Word w) : α :=
  if hx : x.val < Fintype.card α then (Fintype.equivFin α).symm ⟨x.val, hx⟩
  else (Fintype.equivFin α).symm ⟨0, Fintype.card_pos⟩

@[simp] theorem dec_enc (h : Fintype.card α ≤ 2 ^ w) (a : α) : dec h (enc h a) = a := by
  unfold dec enc
  have : (Fin.castLE h (Fintype.equivFin α a)).val < Fintype.card α := by simp
  rw [dif_pos this]
  simp

theorem enc_dec_zero (h : Fintype.card α ≤ 2 ^ w) : enc h (dec h (Word.zero w)) = Word.zero w := by
  unfold dec enc Word.zero
  have : (0 : ℕ) < Fintype.card α := Fintype.card_pos
  simp only [dif_pos this]
  ext; simp

/-- Folding encoded updates. -/
theorem foldl_enc {β : Type} (h : Fintype.card α ≤ 2 ^ w) (L : List β) (H : β → α → α) (a0 : α) :
    L.foldl (fun acc b => enc h (H b (dec h acc))) (enc h a0) = enc h (L.foldl (fun a b => H b a) a0) := by
  induction L generalizing a0 with
  | nil => rfl
  | cons b L ih => simp only [List.foldl_cons, dec_enc]; exact ih _

end Codec

theorem semL_frame (gs : List (GS w)) (mem : ℕ → Word w) (a : ℕ) (h : ∀ g ∈ gs, g.tgt ≠ a) :
    semL gs mem a = mem a := by
  induction gs generalizing mem with
  | nil => rfl
  | cons g gs ih =>
    simp only [semL, List.foldl_cons] at ih ⊢
    rw [ih (g.sem mem) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    unfold GS.sem; rw [Function.update_of_ne (Ne.symm (h g List.mem_cons_self))]

theorem foldl_congr_mem {β α : Type} (L : List β) (f1 f2 : α → β → α)
    (h : ∀ b ∈ L, ∀ x, f1 x b = f2 x b) (init : α) : L.foldl f1 init = L.foldl f2 init := by
  induction L generalizing init with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]; rw [h b List.mem_cons_self]
    exact ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) _

/-- A target cell written by "conditional constant" gates. -/
theorem semL_cond (gs : List (GS w)) (hrd : ∀ g ∈ gs, ∀ r ∈ g.rds, ∀ g' ∈ gs, r ≠ g'.tgt)
    (mem : ℕ → Word w) (a : ℕ) (F : GS w → Prop) [DecidablePred F] (val : GS w → Word w)
    (hstep : ∀ g ∈ gs, g.tgt = a → ∀ x, g.f (g.rds.map mem) x = if F g then val g else x)
    (V : Word w) (hval : ∀ g ∈ gs, g.tgt = a → F g → val g = V) :
    semL gs mem a = if ∃ g ∈ gs, g.tgt = a ∧ F g then V else mem a := by
  classical
  rw [semL_eq gs hrd mem a]
  rw [foldl_idconst _ F (fun g x => g.f (g.rds.map mem) x) V]
  · congr 1; apply propext
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨g, ⟨hg, ht⟩, hF⟩; exact ⟨g, hg, ht, hF⟩
    · rintro ⟨g, hg, ht, hF⟩; exact ⟨g, ⟨hg, ht⟩, hF⟩
  · intro g hg x
    simp only [List.mem_filter, decide_eq_true_eq] at hg
    rw [hstep g hg.1 hg.2 x]
    split_ifs with hF
    · exact hval g hg.1 hg.2 hF
    · rfl

theorem foldl_update_eval {β ι γ : Type} [DecidableEq ι] (L : List β) (idx : β → ι) (val : β → γ)
    (f0 : ι → γ) (i : ι) :
    (L.foldl (fun f b => Function.update f (idx b) (val b)) f0) i =
      L.foldl (fun x b => if idx b = i then val b else x) (f0 i) := by
  induction L generalizing f0 with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]; rw [ih]; congr 1
    by_cases h : idx b = i
    · subst h; simp
    · rw [Function.update_of_ne (Ne.symm h), if_neg h]

/-- A target cell holding an encoded Boolean vector, every entry of which is set by the phase. -/
theorem semL_upd {ι : Type} [Fintype ι] [DecidableEq ι] (hα : Fintype.card (ι → Bool) ≤ 2 ^ w)
    (gs : List (GS w)) (hrd : ∀ g ∈ gs, ∀ r ∈ g.rds, ∀ g' ∈ gs, r ≠ g'.tgt)
    (mem : ℕ → Word w) (a : ℕ) (a0 : ι → Bool) (hinit : mem a = enc hα a0)
    (idx : GS w → ι) (val : GS w → Bool)
    (hstep : ∀ g ∈ gs, g.tgt = a → ∀ x,
      g.f (g.rds.map mem) x = enc hα (Function.update (dec hα x) (idx g) (val g)))
    (V : ι → Bool) (hcov : ∀ i, ∃ g ∈ gs, g.tgt = a ∧ idx g = i)
    (hval : ∀ g ∈ gs, g.tgt = a → val g = V (idx g)) :
    semL gs mem a = enc hα V := by
  classical
  rw [semL_eq gs hrd mem a, hinit]
  rw [foldl_congr_mem _ _ (fun acc g => enc hα (Function.update (dec hα acc) (idx g) (val g)))
    (fun g hg x => by
      simp only [List.mem_filter, decide_eq_true_eq] at hg
      exact hstep g hg.1 hg.2 x)]
  rw [foldl_enc hα _ (fun g f => Function.update f (idx g) (val g)) a0]
  congr 1
  funext i
  rw [foldl_update_eval]
  rw [foldl_idconst _ (fun g => idx g = i) (fun g x => if idx g = i then val g else x) (V i)]
  · obtain ⟨g, hg, ht, hi⟩ := hcov i
    rw [if_pos ⟨g, by simp [hg, ht], hi⟩]
  · intro g hg x
    simp only [List.mem_filter, decide_eq_true_eq] at hg
    split_ifs with h
    · rw [hval g hg.1 hg.2, h]
    · rfl

/-- `semL_upd` with the updated index given existentially. -/
theorem semL_upd' {ι : Type} [Fintype ι] [DecidableEq ι] (hα : Fintype.card (ι → Bool) ≤ 2 ^ w)
    (gs : List (GS w)) (hrd : ∀ g ∈ gs, ∀ r ∈ g.rds, ∀ g' ∈ gs, r ≠ g'.tgt)
    (mem : ℕ → Word w) (a : ℕ) (a0 : ι → Bool) (hinit : mem a = enc hα a0) (V : ι → Bool)
    (hstep : ∀ g ∈ gs, g.tgt = a → ∃ i, ∀ x,
      g.f (g.rds.map mem) x = enc hα (Function.update (dec hα x) i (V i)))
    (hcov : ∀ i, ∃ g ∈ gs, g.tgt = a ∧ ∀ x,
      g.f (g.rds.map mem) x = enc hα (Function.update (dec hα x) i (V i))) :
    semL gs mem a = enc hα V := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · rw [semL_eq gs hrd mem a, hinit]
    have : (gs.filter fun g => g.tgt = a) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg ht
      obtain ⟨i, -⟩ := hstep g hg (by simpa using ht)
      exact hι.elim i
    rw [this]; simp only [List.foldl_nil]; congr 1; funext i; exact hι.elim i
  · let idx : GS w → ι := fun g => if h : ∃ i, (g ∈ gs ∧ g.tgt = a) ∧ ∀ x,
        g.f (g.rds.map mem) x = enc hα (Function.update (dec hα x) i (V i)) then Classical.choose h
      else i0
    have hidx : ∀ g ∈ gs, g.tgt = a → ∀ x,
        g.f (g.rds.map mem) x = enc hα (Function.update (dec hα x) (idx g) (V (idx g))) := by
      intro g hg ht
      obtain ⟨i, hi⟩ := hstep g hg ht
      have hex : ∃ i, (g ∈ gs ∧ g.tgt = a) ∧ ∀ x,
          g.f (g.rds.map mem) x = enc hα (Function.update (dec hα x) i (V i)) := ⟨i, ⟨hg, ht⟩, hi⟩
      simp only [idx, dif_pos hex]
      exact (Classical.choose_spec hex).2
    apply semL_upd hα gs hrd mem a a0 hinit idx (fun g => V (idx g)) hidx V
    · intro i
      obtain ⟨g, hg, ht, hgi⟩ := hcov i
      refine ⟨g, hg, ht, ?_⟩
      have h1 := hidx g hg ht (enc hα (fun j => !V j))
      rw [hgi] at h1
      have h2 := congrArg (fun y => dec hα y (idx g)) h1
      simp only [dec_enc] at h2
      by_contra hne
      rw [Function.update_of_ne hne, Function.update_self] at h2
      cases h : V (idx g) <;> simp [h] at h2
    · intro g _ _; rfl

theorem foldl_fromV {β α : Type} (L : List β) (step : β → α → α) (V : α)
    (h : ∀ b ∈ L, (∀ x, step b x = V) ∨ (∀ x, step b x = x)) :
    L.foldl (fun acc b => step b acc) V = V := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]
    have hb : step b V = V := by rcases h b List.mem_cons_self with h1 | h1 <;> exact h1 V
    rw [hb]; exact ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

theorem foldl_constid {β α : Type} (L : List β) (step : β → α → α) (V : α)
    (h : ∀ b ∈ L, (∀ x, step b x = V) ∨ (∀ x, step b x = x)) (init : α) :
    (∃ b ∈ L, ∀ x, step b x = V) → L.foldl (fun acc b => step b acc) init = V := by
  induction L generalizing init with
  | nil => intro h; simp at h
  | cons b L ih =>
    intro hex
    simp only [List.foldl_cons]
    by_cases hb : ∀ x, step b x = V
    · rw [hb init]; exact foldl_fromV L step V (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    · have hid : ∀ x, step b x = x := by
        rcases h b List.mem_cons_self with h1 | h1
        · exact absurd h1 hb
        · exact h1
      rw [hid]
      apply ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
      obtain ⟨b0, hb0, hc⟩ := hex
      rcases List.mem_cons.1 hb0 with rfl | hb0'
      · exact absurd hc hb
      · exact ⟨b0, hb0', hc⟩

theorem foldl_allid {β α : Type} (L : List β) (step : β → α → α)
    (h : ∀ b ∈ L, ∀ x, step b x = x) (init : α) : L.foldl (fun acc b => step b acc) init = init := by
  induction L generalizing init with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]; rw [h b List.mem_cons_self]
    exact ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) _

/-- A target cell written by gates each of which is either the constant `V` or the identity;
`W` says that some gate is the constant. -/
theorem semL_cond2 (gs : List (GS w)) (hrd : ∀ g ∈ gs, ∀ r ∈ g.rds, ∀ g' ∈ gs, r ≠ g'.tgt)
    (mem : ℕ → Word w) (a : ℕ) (W : Prop) [Decidable W] (V : Word w)
    (hstep : ∀ g ∈ gs, g.tgt = a →
      (∀ x, g.f (g.rds.map mem) x = V) ∨ (∀ x, g.f (g.rds.map mem) x = x))
    (hfire : W → ∃ g ∈ gs, g.tgt = a ∧ ∀ x, g.f (g.rds.map mem) x = V)
    (hno : ¬ W → ∀ g ∈ gs, g.tgt = a → ∀ x, g.f (g.rds.map mem) x = x) :
    semL gs mem a = if W then V else mem a := by
  rw [semL_eq gs hrd mem a]
  split_ifs with hW
  · refine foldl_constid _ (fun (g : GS w) x => g.f (g.rds.map mem) x) V ?_ _ ?_
    · intro g hg; simp only [List.mem_filter, decide_eq_true_eq] at hg; exact hstep g hg.1 hg.2
    · obtain ⟨g, hg, ht, hc⟩ := hfire hW
      exact ⟨g, by simp [hg, ht], hc⟩
  · refine foldl_allid _ (fun (g : GS w) x => g.f (g.rds.map mem) x) ?_ _
    intro g hg; simp only [List.mem_filter, decide_eq_true_eq] at hg; exact hno hW g hg.1 hg.2

end OptCompactLib

/-! Combinatorial consequences of the mixing inequality (Claim 5.7 of OptORAMa). -/

namespace OptCompactLib

open OptCompact Finset

variable {N d : ℕ}

/-- Left vertices adjacent to a set `R` of right vertices. -/
def gam (G : BipGraph N d) (R : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun u => ∃ e, G.nbr u e ∈ R

theorem edges_gam (G : BipGraph N d) (R : Finset (Fin N)) :
    G.edges (gam G R) R = d * R.card := by
  unfold BipGraph.edges gam
  have h1 : (univ.filter fun x : Fin N × Fin d =>
      x.1 ∈ univ.filter (fun u => ∃ e, G.nbr u e ∈ R) ∧ G.nbr x.1 x.2 ∈ R) =
      univ.filter fun x : Fin N × Fin d => G.nbr x.1 x.2 ∈ R := by
    ext ⟨u, e⟩; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h; exact ⟨e, h⟩
  rw [h1, card_eq_sum_card_fiberwise (f := fun x : Fin N × Fin d => G.nbr x.1 x.2)
    (t := R) (fun x hx => by simpa using hx)]
  have : ∀ v ∈ R, ((univ.filter fun x : Fin N × Fin d => G.nbr x.1 x.2 ∈ R).filter
      fun x => G.nbr x.1 x.2 = v).card = d := by
    intro v hv
    refine Eq.trans ?_ (G.right_regular v); congr 1
    ext x; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hv, h⟩
  rw [sum_congr rfl this]; simp [mul_comm]

/-- Vertex expansion from mixing (proof of Claim 5.7): if `ε² ℓ ≤ 1/4` then every set of
more than `N / (2ℓ)` right vertices has more than `N / 2` left neighbours. -/
theorem gam_large (G : BipGraph N d) (hd : 0 < d) {ε ℓ : ℝ} (hmix : G.Mixing ε) (hε : 0 ≤ ε)
    (hεℓ : ε ^ 2 * ℓ ≤ 1 / 4) (R : Finset (Fin N)) (hR : (N : ℝ) < 2 * ℓ * R.card) :
    (N : ℝ) < 2 * (gam G R).card := by
  by_contra hcon
  push Not at hcon
  set a : ℝ := (R.card : ℝ)
  set b : ℝ := ((gam G R).card : ℝ)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmx := hmix (gam G R) R
  rw [edges_gam] at hmx
  push_cast at hmx
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  -- a > 0
  have hapos : 0 < a := by
    by_contra h; push Not at h
    have : a = 0 := le_antisymm h ha0
    rw [this] at hR; linarith
  have hNpos : (0 : ℝ) < N := by
    have : (R.card : ℕ) ≤ N := by
      calc R.card ≤ (univ : Finset (Fin N)).card := card_le_univ _
        _ = N := by simp
    have hR0 : (0 : ℕ) < R.card := by
      have : (0 : ℝ) < (R.card : ℝ) := hapos
      exact_mod_cast this
    have : (0 : ℕ) < N := lt_of_lt_of_le hR0 this
    exact_mod_cast this
  -- d a ≤ d a b / N + ε d √(ab)
  have h1 : (d : ℝ) * a ≤ d * b * a / N + ε * d * Real.sqrt (b * a) := by
    have := (abs_le.1 hmx).2
    have e : (d : ℝ) * b * a / N = d * (gam G R).card * R.card / N := rfl
    linarith
  -- b ≤ N/2 gives a/2 ≤ ε √(ab)
  have h2 : a / 2 ≤ ε * Real.sqrt (b * a) := by
    have hba : d * b * a / N ≤ d * a / 2 := by
      rw [div_le_iff₀ hNpos]
      nlinarith [mul_nonneg hd'.le ha0]
    have : (d : ℝ) * (a / 2) ≤ d * (ε * Real.sqrt (b * a)) := by nlinarith
    exact le_of_mul_le_mul_left this hd'
  have h3 : a ^ 2 / 4 ≤ ε ^ 2 * (b * a) := by
    have hs := Real.sq_sqrt (mul_nonneg hb0 ha0)
    have hpos : 0 ≤ a / 2 := by positivity
    have := pow_le_pow_left₀ hpos h2 2
    rw [mul_pow, hs] at this
    linarith
  have h4 : a ≤ 4 * ε ^ 2 * b := by
    have : a * a ≤ a * (4 * ε ^ 2 * b) := by nlinarith
    exact le_of_mul_le_mul_left this hapos
  -- combine: N < 2 ℓ a ≤ 8 ε² ℓ b ≤ 2 b ≤ N
  have hℓ : 0 < ℓ := by
    by_contra h; push Not at h; nlinarith
  have : 2 * ℓ * a ≤ 2 * b := by
    calc 2 * ℓ * a ≤ 2 * ℓ * (4 * ε ^ 2 * b) := by nlinarith
      _ = 8 * (ε ^ 2 * ℓ) * b := by ring
      _ ≤ 8 * (1 / 4) * b := by nlinarith
      _ = 2 * b := by ring
  linarith

/-- The residual bound of LooseSwapMisplaced (Claim 5.7): if the left neighbourhoods of the
remaining red and blue sets are disjoint and the sets have equal size, then each has at most
`N / (2ℓ)` elements. -/
theorem lsm_residual (G : BipGraph N d) (hd : 0 < d) {ε ℓ : ℝ} (hmix : G.Mixing ε) (hε : 0 ≤ ε)
    (hεℓ : ε ^ 2 * ℓ ≤ 1 / 4) (Rr Rb : Finset (Fin N))
    (hdisj : Disjoint (gam G Rr) (gam G Rb)) (hcard : Rr.card = Rb.card) :
    2 * ℓ * Rr.card ≤ N := by
  by_contra h
  push Not at h
  have h1 := gam_large G hd hmix hε hεℓ Rr h
  have h2 := gam_large G hd hmix hε hεℓ Rb (by rw [← hcard]; exact h)
  have hU : (gam G Rr ∪ gam G Rb).card ≤ N := by
    calc _ ≤ (univ : Finset (Fin N)).card := card_le_univ _
      _ = N := by simp
  rw [card_union_of_disjoint hdisj] at hU
  have : ((gam G Rr).card : ℝ) + (gam G Rb).card ≤ N := by exact_mod_cast hU
  linarith

end OptCompactLib

/-! The SlowMatch iteration (Algorithm 5.12 / Claim 5.13 of OptORAMa), abstractly, on a
`16q`-regular bipartite graph: dense left vertices request all their edges, a right vertex with at
most `q` requests answers positively, and a left vertex with at least `8q` positive answers commits
to its positive edges. -/

namespace OptCompactLib

open OptCompact Finset

noncomputable section

/-! ### Ranks among the `true` positions of a Boolean vector -/

section Rank

variable {n : ℕ}

def rk (f : Fin n → Bool) (k : Fin n) : ℕ := (univ.filter fun k' => k' < k ∧ f k' = true).card

def cntB (f : Fin n → Bool) : ℕ := (univ.filter fun k => f k = true).card

theorem rk_lt (f : Fin n → Bool) (k : Fin n) (hk : f k = true) : rk f k < cntB f := by
  unfold rk cntB
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, by simp [hk], by simp⟩
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2

theorem rk_strict (f : Fin n → Bool) (k k' : Fin n) (hk : f k = true) (hlt : k < k') :
    rk f k < rk f k' := by
  unfold rk
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, by simp [hk, hlt], by simp⟩
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1.trans hlt, hx.2⟩

theorem rk_inj (f : Fin n → Bool) (k k' : Fin n) (hk : f k = true) (hk' : f k' = true)
    (h : rk f k = rk f k') : k = k' := by
  rcases lt_trichotomy k k' with hl | he | hg
  · have := rk_strict f k k' hk hl; omega
  · exact he
  · have := rk_strict f k' k hk' hg; omega

theorem rk_surj (f : Fin n → Bool) (j : ℕ) (hj : j < cntB f) : ∃ k, f k = true ∧ rk f k = j := by
  classical
  set A := univ.filter fun k => f k = true
  have himg : A.image (rk f) = range (cntB f) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      simp only [mem_range]
      exact rk_lt f k (by simpa [A] using hk)
    · rw [card_range, card_image_of_injOn]
      · rfl
      · intro k hk k' hk' h
        exact rk_inj f k k' (by simpa [A] using hk) (by simpa [A] using hk') h
  have : j ∈ A.image (rk f) := by rw [himg]; simpa using hj
  simp only [mem_image] at this
  obtain ⟨k, hk, rfl⟩ := this
  exact ⟨k, by simpa [A] using hk, rfl⟩

end Rank

variable {m q : ℕ} (G : BipGraph m (16 * q))

theorem card_in (v : Fin m) :
    Fintype.card {e : Fin m × Fin (16 * q) // G.nbr e.1 e.2 = v} = 16 * q := by
  rw [Fintype.card_subtype]; exact G.right_regular v

/-- The incoming edges of a right vertex, numbered by ports `Fin (16q)`. -/
noncomputable def inc (v : Fin m) : Fin (16 * q) ≃ {e : Fin m × Fin (16 * q) // G.nbr e.1 e.2 = v} :=
  Fintype.equivOfCardEq (by rw [card_in]; simp)

/-- The port of edge `(u, k)` at its right end. -/
noncomputable def port (u : Fin m) (k : Fin (16 * q)) : Fin (16 * q) :=
  (inc G (G.nbr u k)).symm ⟨(u, k), rfl⟩

theorem inc_port (u : Fin m) (k : Fin (16 * q)) : ((inc G (G.nbr u k)) (port G u k)).1 = (u, k) := by
  simp [port]

theorem port_eq (u : Fin m) (k : Fin (16 * q)) (v : Fin m) (h : G.nbr u k = v) :
    port G u k = (inc G v).symm ⟨(u, k), h⟩ := by subst h; rfl

theorem port_of_inc (v : Fin m) (p : Fin (16 * q)) :
    port G (inc G v p).1.1 (inc G v p).1.2 = p := by
  rw [port_eq G _ _ v (inc G v p).2]; simp

/-- Two edges with the same right end and the same port are equal. -/
theorem port_inj (u u' : Fin m) (k k' : Fin (16 * q)) (hv : G.nbr u k = G.nbr u' k')
    (hp : port G u k = port G u' k') : u = u' ∧ k = k' := by
  rw [port_eq G u k _ rfl, port_eq G u' k' _ hv.symm] at hp
  have := congrArg Subtype.val ((inc G (G.nbr u k)).symm.injective hp)
  simp only [Prod.mk.injEq] at this
  exact this

/-- Requests received by `v` from the current set `L`. -/
def reqCount (L : Fin m → Bool) (v : Fin m) : ℕ :=
  (univ.filter fun p : Fin (16 * q) => L ((inc G v p).1.1) = true).card

theorem reqCount_eq (L : Fin m → Bool) (v : Fin m) :
    reqCount G L v = (univ.filter fun e : Fin m × Fin (16 * q) =>
      L e.1 = true ∧ G.nbr e.1 e.2 = v).card := by
  unfold reqCount
  apply card_bij (fun p _ => (inc G v p).1)
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp, (inc G v p).2⟩
  · intro p _ p' _ h; exact (inc G v).injective (Subtype.ext h)
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨(inc G v).symm ⟨e, he.2⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]; exact he.1
    · simp

def posE (L : Fin m → Bool) (u : Fin m) (k : Fin (16 * q)) : Bool :=
  decide (reqCount G L (G.nbr u k) ≤ q)

def commitB (L : Fin m → Bool) (u : Fin m) : Bool :=
  L u && decide (8 * q ≤ cntB (posE G L u))

def roundL (L : Fin m → Bool) : Fin m → Bool := fun u => L u && !commitB G L u

def roundM (L : Fin m → Bool) (M : Fin m → Fin (16 * q) → Bool) : Fin m → Fin (16 * q) → Bool :=
  fun u => if commitB G L u then posE G L u else M u

def smStep (st : (Fin m → Bool) × (Fin m → Fin (16 * q) → Bool)) :
    (Fin m → Bool) × (Fin m → Fin (16 * q) → Bool) :=
  (roundL G st.1, roundM G st.1 st.2)

/-! ### Halving (Claim 5.13) -/

theorem edges_fiber_right (S T : Finset (Fin m)) :
    G.edges S T = ∑ v ∈ T, (univ.filter fun e : Fin m × Fin (16 * q) =>
      e.1 ∈ S ∧ G.nbr e.1 e.2 = v).card := by
  unfold BipGraph.edges
  rw [card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin (16 * q) => G.nbr e.1 e.2) (t := T)
    (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2.2)]
  apply sum_congr rfl; intro v hv; congr 1
  ext e; simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hv⟩, h2⟩

theorem edges_univ_right (T : Finset (Fin m)) : G.edges univ T = 16 * q * T.card := by
  rw [edges_fiber_right]
  have : ∀ v ∈ T, (univ.filter fun e : Fin m × Fin (16 * q) =>
      e.1 ∈ (univ : Finset (Fin m)) ∧ G.nbr e.1 e.2 = v).card = 16 * q := by
    intro v _; refine Eq.trans ?_ (G.right_regular v); congr 1; ext e; simp
  rw [sum_congr rfl this]; simp [mul_comm]

theorem edges_mono_left (S S' T : Finset (Fin m)) (h : S ⊆ S') : G.edges S T ≤ G.edges S' T := by
  unfold BipGraph.edges
  apply card_le_card
  intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact ⟨h he.1, he.2⟩

theorem edges_fiber_left_ge (S T : Finset (Fin m)) (c : ℕ)
    (h : ∀ u ∈ S, c ≤ (univ.filter fun k => G.nbr u k ∈ T).card) : c * S.card ≤ G.edges S T := by
  unfold BipGraph.edges
  rw [card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin (16 * q) => e.1) (t := S)
    (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2.1)]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro u hu
  refine (h u hu).trans ?_
  apply card_le_card_of_injOn (fun k => (u, k))
  · intro k hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk
    simp [hu, hk]
  · intro k _ k' _ h; simpa using h

theorem halving (hq : 0 < q) {ε : ℝ} (hmix : G.Mixing ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 64)
    (L : Fin m → Bool) (hL : 32 * (univ.filter fun u => L u = true).card ≤ m) :
    2 * (univ.filter fun u => roundL G L u = true).card ≤ (univ.filter fun u => L u = true).card := by
  classical
  set Ls := univ.filter fun u => L u = true
  set Rn := univ.filter fun v => q < reqCount G L v
  set U := univ.filter fun u => roundL G L u = true
  -- (q+1) |Rn| ≤ e(Ls, Rn)
  have h1 : (q + 1) * Rn.card ≤ G.edges Ls Rn := by
    rw [edges_fiber_right, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro v hv
    simp only [Rn, mem_filter, mem_univ, true_and] at hv
    rw [reqCount_eq] at hv
    refine le_trans hv (le_of_eq ?_); congr 1; ext e; simp [Ls]
  -- |U| (8q+1) ≤ e(U, Rn) ≤ 16 q |Rn|
  have h2 : (8 * q + 1) * U.card ≤ G.edges U Rn := by
    apply edges_fiber_left_ge
    intro u hu
    simp only [U, mem_filter, mem_univ, true_and, roundL, commitB, Bool.and_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hu
    obtain ⟨hLu, hc⟩ := hu
    rcases hc with hc | hc
    · rw [hLu] at hc; exact absurd hc (by simp)
    · have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (16 * q))))
        (fun k => posE G L u k = true)
      simp only [card_univ, Fintype.card_fin] at hsplit
      have : (univ.filter fun k => ¬ posE G L u k = true) = univ.filter fun k => G.nbr u k ∈ Rn := by
        ext k; simp [posE, Rn]
      rw [this] at hsplit
      unfold cntB at hc
      omega
  have h3 : G.edges U Rn ≤ 16 * q * Rn.card := by
    rw [← edges_univ_right]; exact edges_mono_left G _ _ _ (subset_univ _)
  -- mixing bound
  have hmx := hmix Ls Rn
  have hm0 : (0 : ℝ) < m ∨ m = 0 := by rcases Nat.eq_zero_or_pos m with h | h <;> [right; left] <;>
    first | exact h | exact_mod_cast h
  have hRn : 4 * Rn.card ≤ Ls.card := by
    rcases Nat.eq_zero_or_pos Rn.card with h0 | hpos
    · rw [h0]; simp
    have hmpos : (0 : ℝ) < m := by
      have : Rn.card ≤ m := by
        calc Rn.card ≤ (univ : Finset (Fin m)).card := card_le_univ _
          _ = m := by simp
      exact_mod_cast (show 0 < m by omega)
    have hx : (0 : ℝ) < (Rn.card : ℝ) := by exact_mod_cast hpos
    have hl0 : (0 : ℝ) ≤ (Ls.card : ℝ) := Nat.cast_nonneg _
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hlm : 32 * (Ls.card : ℝ) ≤ m := by exact_mod_cast hL
    have he : ((q : ℝ) + 1) * (Rn.card : ℝ) ≤ (G.edges Ls Rn : ℝ) := by exact_mod_cast h1
    have hab := (abs_le.1 hmx).2
    push_cast at hab
    generalize hxe : (Rn.card : ℝ) = x at *
    generalize hle : (Ls.card : ℝ) = l at *
    have hfrac : (16 * (q : ℝ)) * l * x / m ≤ (q : ℝ) / 2 * x := by
      rw [div_le_iff₀ hmpos]
      have := mul_le_mul_of_nonneg_left hlm (show 0 ≤ 16 * (q : ℝ) * x by positivity)
      nlinarith
    have hsq : 0 ≤ Real.sqrt (l * x) := Real.sqrt_nonneg _
    have hkey : x / 2 ≤ 16 * ε * Real.sqrt (l * x) := by
      have : ((q : ℝ) + 1) * x ≤ (q : ℝ) / 2 * x + ε * (16 * q) * Real.sqrt (l * x) := by linarith
      have : (q : ℝ) * (x / 2) ≤ (q : ℝ) * (16 * ε * Real.sqrt (l * x)) := by nlinarith
      exact le_of_mul_le_mul_left this hqr
    have hsq2 : Real.sqrt (l * x) ^ 2 = l * x := Real.sq_sqrt (by positivity)
    have : x ^ 2 ≤ 1024 * ε ^ 2 * (l * x) := by
      have h0 : 0 ≤ x / 2 := by positivity
      have := pow_le_pow_left₀ h0 hkey 2
      rw [mul_pow, hsq2] at this
      nlinarith
    have hε2 : ε ^ 2 ≤ 1 / 4096 := by
      have := pow_le_pow_left₀ hε0 hε 2; norm_num at this ⊢; linarith
    have hx4 : x ≤ l / 4 := by
      have hx2 : x * x ≤ (l / 4) * x := by nlinarith
      exact le_of_mul_le_mul_right hx2 hx
    have : (4 * (Rn.card : ℝ)) ≤ (Ls.card : ℝ) := by rw [hxe, hle]; linarith
    exact_mod_cast this
  have : U.card ≤ 2 * Rn.card := by
    have := h2.trans h3
    have hq8 : 0 < 8 * q := by omega
    nlinarith
  omega

/-! ### Invariants of the iteration -/

/-- Number of matched edges at the right vertex `v`. -/
def Mdeg (M : Fin m → Fin (16 * q) → Bool) (v : Fin m) : ℕ :=
  (univ.filter fun p : Fin (16 * q) => M (inc G v p).1.1 (inc G v p).1.2 = true).card

structure SMInv (S : Fin m → Bool) (st : (Fin m → Bool) × (Fin m → Fin (16 * q) → Bool)) : Prop where
  i1 : ∀ u, st.1 u = true → st.2 u = fun _ => false
  i2 : ∀ u, st.1 u = true → S u = true
  i3 : ∀ u, S u = true → st.1 u = false → 8 * q ≤ cntB (st.2 u)
  i4 : ∀ u, S u = false → st.2 u = fun _ => false
  i5 : ∀ v, Mdeg G st.2 v = 0 ∨ Mdeg G st.2 v + reqCount G st.1 v ≤ q

theorem smInv_init (S : Fin m → Bool) : SMInv G S (S, fun _ _ => false) where
  i1 _ _ := rfl
  i2 _ h := h
  i3 u h h' := by simp_all
  i4 _ _ := rfl
  i5 v := by left; simp [Mdeg]

theorem roundM_apply (L : Fin m → Bool) (M : Fin m → Fin (16 * q) → Bool) (u : Fin m)
    (k : Fin (16 * q)) : roundM G L M u k = if commitB G L u = true then posE G L u k else M u k := by
  unfold roundM; split_ifs <;> rfl

theorem posE_inc (L : Fin m → Bool) (v : Fin m) (p : Fin (16 * q)) :
    posE G L (inc G v p).1.1 (inc G v p).1.2 = decide (reqCount G L v ≤ q) := by
  unfold posE; rw [(inc G v p).2]

theorem smInv_step (S : Fin m → Bool) (st : (Fin m → Bool) × (Fin m → Fin (16 * q) → Bool))
    (h : SMInv G S st) : SMInv G S (smStep G st) := by
  obtain ⟨L, M⟩ := st
  obtain ⟨i1, i2, i3, i4, i5⟩ := h
  simp only at i1 i2 i3 i4 i5
  constructor
  · intro u hu
    simp only [smStep, roundL, roundM, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
    rw [if_neg (by rw [hu.2]; simp)]; exact i1 u hu.1
  · intro u hu
    simp only [smStep, roundL, Bool.and_eq_true] at hu
    exact i2 u hu.1
  · intro u hS hu
    simp only [smStep, roundL, roundM, Bool.and_eq_false_iff, Bool.not_eq_false'] at hu ⊢
    by_cases hc : commitB G L u = true
    · rw [if_pos hc]
      simp only [commitB, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.2
    · rw [if_neg hc]
      rcases hu with hu | hu
      · exact i3 u hS hu
      · exact absurd hu hc
  · intro u hS
    simp only [smStep, roundM]
    have hL : L u = false := by
      by_contra hne; simp only [Bool.not_eq_false] at hne; rw [i2 u hne] at hS; simp at hS
    have hc : commitB G L u = false := by simp [commitB, hL]
    rw [if_neg (by simp [hc])]; exact i4 u hS
  · intro v
    simp only [smStep]
    -- port-level sets
    set src := fun p : Fin (16 * q) => (inc G v p).1
    set A := univ.filter fun p : Fin (16 * q) => M (src p).1 (src p).2 = true
    set Lq := univ.filter fun p : Fin (16 * q) => L (src p).1 = true
    set C := univ.filter fun p : Fin (16 * q) => commitB G L (src p).1 = true
    have hA : Mdeg G M v = A.card := rfl
    have hLq : reqCount G L v = Lq.card := rfl
    have hCL : C ⊆ Lq := by
      intro p hp; simp only [C, Lq, mem_filter, mem_univ, true_and, commitB,
        Bool.and_eq_true] at hp ⊢; exact hp.1
    have hL' : reqCount G (roundL G L) v = (Lq \ C).card := by
      unfold reqCount; congr 1; ext p
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, roundL, Bool.and_eq_true,
        Bool.not_eq_true', Lq, C, src, Bool.not_eq_true]
    have hcard : (Lq \ C).card = Lq.card - C.card := card_sdiff_of_subset hCL
    have hCle : C.card ≤ Lq.card := card_le_card hCL
    by_cases hpos : reqCount G L v ≤ q
    · have hsub : (univ.filter fun p : Fin (16 * q) =>
          roundM G L M (src p).1 (src p).2 = true) ⊆ A ∪ C := by
        intro p hp
        have hp' := (mem_filter.1 hp).2
        rw [roundM_apply] at hp'
        simp only [mem_union, A, C, mem_filter, mem_univ, true_and]
        by_cases hc : commitB G L (src p).1 = true
        · right; exact hc
        · left; rw [if_neg hc] at hp'; exact hp'
      have h1 : Mdeg G (roundM G L M) v ≤ A.card + C.card :=
        (card_le_card hsub).trans (card_union_le _ _)
      right
      rcases i5 v with h0 | h0 <;> rw [hL', hcard] <;> omega
    · push Not at hpos
      have hsub : (univ.filter fun p : Fin (16 * q) =>
          roundM G L M (src p).1 (src p).2 = true) ⊆ A := by
        intro p hp
        have hp' := (mem_filter.1 hp).2
        rw [roundM_apply] at hp'
        simp only [A, mem_filter, mem_univ, true_and]
        by_cases hc : commitB G L (src p).1 = true
        · rw [if_pos hc] at hp'
          have := posE_inc G L v p
          simp only [src] at hp'
          rw [this] at hp'; simp at hp'; omega
        · rw [if_neg hc] at hp'; exact hp'
      have h1 : Mdeg G (roundM G L M) v ≤ A.card := card_le_card hsub
      left
      rcases i5 v with h0 | h0 <;> omega

theorem smInv_iter (S : Fin m → Bool) (r : ℕ) :
    SMInv G S ((smStep G)^[r] (S, fun _ _ => false)) := by
  induction r with
  | zero => exact smInv_init G S
  | succ r ih => rw [Function.iterate_succ_apply']; exact smInv_step G S _ ih

theorem sm_halving_iter (hq : 0 < q) {ε : ℝ} (hmix : G.Mixing ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 64)
    (S : Fin m → Bool) (hS : 32 * (univ.filter fun u => S u = true).card ≤ m) (r : ℕ) :
    2 ^ r * (univ.filter fun u => ((smStep G)^[r] (S, fun _ _ => false)).1 u = true).card ≤
      (univ.filter fun u => S u = true).card := by
  induction r with
  | zero => simp only [pow_zero, one_mul, Function.iterate_zero, id]; exact le_refl _
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    set st := (smStep G)^[r] (S, fun _ _ => false)
    have hsub : (univ.filter fun u => st.1 u = true) ⊆ univ.filter fun u => S u = true := by
      intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact (smInv_iter G S r).i2 u hu
    have h32 : 32 * (univ.filter fun u => st.1 u = true).card ≤ m :=
      le_trans (Nat.mul_le_mul_left _ (card_le_card hsub)) hS
    have := halving G hq hmix hε0 hε st.1 h32
    simp only [smStep]
    rw [pow_succ]
    calc 2 ^ r * 2 * (univ.filter fun u => roundL G st.1 u = true).card
        = 2 ^ r * (2 * (univ.filter fun u => roundL G st.1 u = true).card) := by ring
      _ ≤ 2 ^ r * (univ.filter fun u => st.1 u = true).card := Nat.mul_le_mul_left _ this
      _ ≤ _ := ih

/-- Final properties of the matching after `R` rounds. -/
theorem sm_final (hq : 0 < q) {ε : ℝ} (hmix : G.Mixing ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 64)
    (S : Fin m → Bool) (hS : 32 * (univ.filter fun u => S u = true).card ≤ m) (R : ℕ)
    (hR : (univ.filter fun u => S u = true).card < 2 ^ R) :
    let M := ((smStep G)^[R] (S, fun _ _ => false)).2
    (∀ u, S u = true → 8 * q ≤ cntB (M u)) ∧ (∀ u, S u = false → M u = fun _ => false) ∧
      ∀ v, Mdeg G M v ≤ q := by
  intro M
  simp only [M]
  have hI := smInv_iter G S R
  have hh := sm_halving_iter G hq hmix hε0 hε S hS R
  have hempty : ∀ u, ((smStep G)^[R] (S, fun _ _ => false)).1 u = false := by
    intro u
    by_contra hne
    simp only [Bool.not_eq_false] at hne
    have : 1 ≤ (univ.filter fun u => ((smStep G)^[R] (S, fun _ _ => false)).1 u = true).card :=
      card_pos.2 ⟨u, by simp [hne]⟩
    have := Nat.mul_le_mul_left (2 ^ R) this
    omega
  refine ⟨fun u hu => hI.i3 u hu (hempty u), hI.i4, fun v => ?_⟩
  rcases hI.i5 v with h | h <;> omega

end

end OptCompactLib

/-! In-block matchings: for a mixing bipartite graph on `μ = 8ν` vertices, every set of at most
`μ/16` left vertices can be matched injectively into `Fin ν` along edges followed by `· % ν`
(Hall's theorem + vertex expansion from mixing). -/

namespace OptCompactLib

open OptCompact Finset

variable {μ d : ℕ}

def nbhd (H : BipGraph μ d) (s : Finset (Fin μ)) : Finset (Fin μ) :=
  (s ×ˢ (univ : Finset (Fin d))).image fun e => H.nbr e.1 e.2

theorem edges_nbhd (H : BipGraph μ d) (s : Finset (Fin μ)) : H.edges s (nbhd H s) = s.card * d := by
  unfold BipGraph.edges
  have : (univ.filter fun e : Fin μ × Fin d => e.1 ∈ s ∧ H.nbr e.1 e.2 ∈ nbhd H s) =
      s ×ˢ (univ : Finset (Fin d)) := by
    ext ⟨a, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true, and_iff_left_iff_imp]
    intro ha; unfold nbhd; exact mem_image.2 ⟨(a, k), by simp [ha], rfl⟩
  rw [this, card_product]; simp

theorem expand8 (H : BipGraph μ d) (hd : 0 < d) {ε : ℝ} (hmix : H.Mixing ε) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 64) (s : Finset (Fin μ)) (hs : 16 * s.card ≤ μ) :
    8 * s.card ≤ (nbhd H s).card := by
  by_contra hcon
  push Not at hcon
  have hspos : 0 < s.card := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h] at hcon; omega
    · exact h
  have hmx := hmix s (nbhd H s)
  rw [edges_nbhd] at hmx
  have hab := (abs_le.1 hmx).2
  push_cast at hab
  have hμ : (0 : ℝ) < μ := by exact_mod_cast (show 0 < μ by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : (0 : ℝ) < s.card := by exact_mod_cast hspos
  have hg : ((nbhd H s).card : ℝ) < 8 * s.card := by exact_mod_cast hcon
  have hg0 : (0 : ℝ) ≤ (nbhd H s).card := Nat.cast_nonneg _
  have hsμ : 16 * (s.card : ℝ) ≤ μ := by exact_mod_cast hs
  generalize (s.card : ℝ) = t at *
  generalize ((nbhd H s).card : ℝ) = g at *
  have h1 : (d : ℝ) * t * g / μ ≤ d * t / 2 := by
    rw [div_le_iff₀ hμ]
    have : t * g ≤ t * (8 * t) := by nlinarith
    have e1 : t * g * 2 ≤ t * μ := by nlinarith [mul_le_mul_of_nonneg_left hsμ ht.le]
    have : (d : ℝ) * (t * g) * 2 ≤ d * t * μ := by
      have := mul_le_mul_of_nonneg_left e1 hd'.le; nlinarith
    nlinarith
  have h2 : Real.sqrt (t * g) < 3 * t := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith [mul_lt_mul_of_pos_left hg ht]
  have h3 : ε * d * Real.sqrt (t * g) ≤ (1 / 64) * d * (3 * t) := by
    have := Real.sqrt_nonneg (t * g)
    have : ε * d ≤ (1 / 64) * d := by nlinarith
    calc ε * d * Real.sqrt (t * g) ≤ (1 / 64) * d * Real.sqrt (t * g) := by
          apply mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ ≤ (1 / 64) * d * (3 * t) := by
          apply mul_le_mul_of_nonneg_left h2.le; positivity
  have : t * d - d * t * g / μ ≤ (1 / 64) * d * (3 * t) := by
    have := hab
    nlinarith
  nlinarith

theorem fiber_mod_le (ν : ℕ) (hμ : μ = 8 * ν) (X : Finset (Fin μ)) (r : ℕ) :
    (X.filter fun x => x.val % ν = r).card ≤ 8 := by
  have : (X.filter fun x => x.val % ν = r).card ≤ (range 8).card := by
    apply card_le_card_of_injOn (fun x => x.val / ν)
    · intro x _
      simp only [coe_range, Set.mem_Iio]
      have := x.2
      rcases Nat.eq_zero_or_pos ν with h0 | hpos
      · subst h0; simp at hμ; omega
      · rw [Nat.div_lt_iff_lt_mul hpos]; omega
    · intro x hx y hy hxy
      simp only [coe_filter, Set.mem_setOf_eq] at hx hy
      apply Fin.ext
      rw [← Nat.div_add_mod x.val ν, ← Nat.div_add_mod y.val ν]
      simp only at hxy
      rw [hxy, hx.2, hy.2]
  simpa using this

theorem hall_slot (H : BipGraph μ d) (hd : 0 < d) {ε : ℝ} (hmix : H.Mixing ε) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 64) (ν : ℕ) (hμ : μ = 8 * ν) (T : Finset (Fin μ)) (hT : 16 * T.card ≤ μ) :
    ∃ φ : Fin μ → Fin d, ∀ a ∈ T, ∀ b ∈ T,
      (H.nbr a (φ a)).val % ν = (H.nbr b (φ b)).val % ν → a = b := by
  classical
  let t : T → Finset ℕ := fun a => univ.image fun k => (H.nbr a.1 k).val % ν
  have hHall : ∀ s : Finset T, s.card ≤ (s.biUnion t).card := by
    intro s
    set s' := s.map (Function.Embedding.subtype _)
    have hs' : s'.card = s.card := card_map _
    have hsub : s' ⊆ T := by
      intro x hx; simp only [s', mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨a, -, rfl⟩ := hx; exact a.2
    have h16 : 16 * s'.card ≤ μ := le_trans (Nat.mul_le_mul_left _ (card_le_card hsub)) hT
    have h8 := expand8 H hd hmix hε0 hε s' h16
    have heq : s.biUnion t = (nbhd H s').image fun x => x.val % ν := by
      ext r
      simp only [mem_biUnion, mem_image, mem_univ, true_and, t, nbhd, mem_product, s', mem_map,
        Function.Embedding.coe_subtype, Prod.exists]
      constructor
      · rintro ⟨a, ha, k, rfl⟩
        exact ⟨H.nbr a.1 k, ⟨a.1, k, ⟨⟨a, ha, rfl⟩, trivial⟩, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨b, k, ⟨⟨a, ha, rfl⟩, -⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, k, rfl⟩
    rw [heq]
    have hle := card_le_mul_card_image (nbhd H s') 8
      (fun r _ => fiber_mod_le ν hμ (nbhd H s') r)
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  have hk : ∀ a : T, ∃ k : Fin d, (H.nbr a.1 k).val % ν = f a := by
    intro a; have := hfmem a; simp only [t, mem_image, mem_univ, true_and] at this; exact this
  refine ⟨fun a => if h : a ∈ T then Classical.choose (hk ⟨a, h⟩) else ⟨0, hd⟩, ?_⟩
  intro a ha b hb hab
  simp only [dif_pos ha, dif_pos hb] at hab
  rw [Classical.choose_spec (hk ⟨a, ha⟩), Classical.choose_spec (hk ⟨b, hb⟩)] at hab
  exact congrArg Subtype.val (hfinj hab)

end OptCompactLib

/-! Loose compaction for large inputs: parameters, memory layout and the phases of the circuit. -/

namespace OptCompactLib

open OblivCircuit OptCompact

noncomputable section

/-- Parameters: `μ = 8qχ` records per block, `m` blocks, `d = 16q`, `ν = qχ`. -/
structure LP (w : ℕ) where
  s : ℕ
  hs : 0 < s
  n : ℕ
  q : ℕ
  χ : ℕ
  m : ℕ
  R : ℕ
  mark : Word w → Bool
  h0 : Word w
  hq : 0 < q
  G : BipGraph m (16 * q)
  H : BipGraph (8 * q * χ) (16 * q)
  hP : Fintype.card (Fin (8 * q * χ) → Bool) ≤ 2 ^ w
  hD : Fintype.card (Fin (16 * q) → Bool) ≤ 2 ^ w
  hB : Fintype.card Bool ≤ 2 ^ w
  hχ : 0 < χ
  hm : 0 < m
  hRm : m ≤ 2 ^ R
  hN : n ≤ m * (8 * q * χ)
  hO : 2 * m * (q * χ) ≤ (n + 1) / 2
  ε : ℝ
  hε0 : 0 ≤ ε
  hε : ε ≤ 1 / 64
  hGm : G.Mixing ε
  hHm : H.Mixing ε

variable {w : ℕ} (P : LP w)

namespace LP

abbrev μ : ℕ := 8 * P.q * P.χ
abbrev ν : ℕ := P.q * P.χ
abbrev d : ℕ := 16 * P.q
abbrev N : ℕ := P.m * P.μ

def wA (i j : ℕ) : ℕ := P.s * (P.n + i) + j
def oA (t j : ℕ) : ℕ := P.s * t + j
def base : ℕ := P.s * (P.n + P.N)
def pA (u : ℕ) : ℕ := P.base + u
def inA (u : ℕ) : ℕ := P.base + P.m + u
def posA (u : ℕ) : ℕ := P.base + 2 * P.m + u
def mA (u : ℕ) : ℕ := P.base + 3 * P.m + u
def reqA (v : ℕ) : ℕ := P.base + 4 * P.m + v
def minA (v : ℕ) : ℕ := P.base + 5 * P.m + v

def dummy (j : ℕ) : Word w := if j = 0 then P.h0 else Word.zero w

def encP : (Fin P.μ → Bool) → Word w := enc P.hP
def decP : Word w → (Fin P.μ → Bool) := dec P.hP
def encD : (Fin P.d → Bool) → Word w := enc P.hD
def decD : Word w → (Fin P.d → Bool) := dec P.hD
def encB : Bool → Word w := enc P.hB
def decB : Word w → Bool := dec P.hB

def slot (a : Fin P.μ) (k : Fin P.d) : ℕ := (P.H.nbr a k).val % P.ν

/-- A Hall assignment for the marked positions of a block, if one exists. -/
def hallφ (f : Fin P.μ → Bool) : Fin P.μ → Fin P.d := by
  classical
  exact if h : ∃ φ : Fin P.μ → Fin P.d, ∀ a b, f a = true → f b = true →
      P.slot a (φ a) = P.slot b (φ b) → a = b then Classical.choose h
    else fun _ => ⟨0, by have := P.hq; simp only [LP.d]; omega⟩

def hallP (f : Fin P.μ → Bool) (a : Fin P.μ) (k : Fin P.d) : Bool :=
  decide (16 * cntB f ≤ P.μ) && f a && decide (P.hallφ f a = k)

def distP (Mu Mv : Fin P.d → Bool) (u : Fin P.m) (k : Fin P.d) (jj j' : ℕ) : Bool :=
  Mu k && decide (rk Mu k = jj) && decide (rk Mv (port P.G u k) = j')

/-! ### Phases -/

def F0 : List (GS w) :=
  (List.finRange P.N).flatMap fun (i : Fin P.N) => (List.finRange P.s).map fun (j : Fin P.s) =>
    if i.val < P.n then ⟨P.wA i j, [P.s * i + j], fun rs _ => rs.headD default⟩
    else ⟨P.wA i j, [], fun _ _ => P.dummy j⟩

def F1 : List (GS w) :=
  (List.finRange ((P.n + 1) / 2)).flatMap fun (t : Fin ((P.n + 1) / 2)) => (List.finRange P.s).map fun (j : Fin P.s) =>
    ⟨P.oA t j, [], fun _ _ => P.dummy j⟩

def F2 : List (GS w) :=
  (List.finRange P.m).flatMap fun (u : Fin P.m) => (List.finRange P.μ).map fun (a : Fin P.μ) =>
    ⟨P.pA u, [P.wA (u * P.μ + a) 0], fun rs acc =>
      P.encP (Function.update (P.decP acc) a (P.mark (rs.headD default)))⟩

def F3 : List (GS w) :=
  (List.finRange P.m).flatMap fun (u : Fin P.m) => (List.finRange P.μ).flatMap fun (a : Fin P.μ) =>
    (List.finRange P.d).flatMap fun (k : Fin P.d) => (List.finRange P.s).map fun (j : Fin P.s) =>
      ⟨P.oA (u * P.ν + P.slot a k) j, [P.wA (u * P.μ + a) j, P.pA u], fun rs old =>
        if P.hallP (P.decP (rs.getD 1 default)) a k then rs.headD default else old⟩

def F4 : List (GS w) :=
  ((List.finRange P.m).map fun (u : Fin P.m) =>
    (⟨P.inA u, [P.pA u], fun rs _ =>
      P.encB (decide (P.μ < 16 * cntB (P.decP (rs.headD default))))⟩ : GS w)) ++
  ((List.finRange P.m).map fun (u : Fin P.m) =>
    (⟨P.mA u, [], fun _ _ => P.encD (fun _ => false)⟩ : GS w))

def phA : List (GS w) :=
  (List.finRange P.m).flatMap fun (u : Fin P.m) => (List.finRange P.d).map fun (k : Fin P.d) =>
    ⟨P.reqA (P.G.nbr u k), [P.inA u], fun rs acc =>
      P.encD (Function.update (P.decD acc) (port P.G u k) (P.decB (rs.headD default)))⟩

def phB : List (GS w) :=
  (List.finRange P.m).flatMap fun (u : Fin P.m) => (List.finRange P.d).map fun (k : Fin P.d) =>
    ⟨P.posA u, [P.reqA (P.G.nbr u k)], fun rs acc =>
      P.encD (Function.update (P.decD acc) k (decide (cntB (P.decD (rs.headD default)) ≤ P.q)))⟩

/-- Commit, matching part: `M u := pos u` if `u` is active with `≥ 8q` positive answers. -/
def phC1 : List (GS w) :=
  (List.finRange P.m).map fun (u : Fin P.m) =>
    ⟨P.mA u, [P.inA u, P.posA u], fun rs acc =>
      if P.decB (rs.headD default) && decide (8 * P.q ≤ cntB (P.decD (rs.getD 1 default)))
      then P.encD (P.decD (rs.getD 1 default)) else acc⟩

/-- Commit, activity part. -/
def phC2 : List (GS w) :=
  (List.finRange P.m).map fun (u : Fin P.m) =>
    ⟨P.inA u, [P.posA u], fun rs acc =>
      if decide (8 * P.q ≤ cntB (P.decD (rs.headD default))) then P.encB false else acc⟩

def roundPh : List (GS w) := P.phA ++ P.phB ++ P.phC1 ++ P.phC2

def F5 : List (GS w) := (List.range P.R).flatMap fun _ => P.roundPh

def F6 : List (GS w) :=
  (List.finRange P.m).flatMap fun (u : Fin P.m) => (List.finRange P.d).map fun (k : Fin P.d) =>
    ⟨P.minA (P.G.nbr u k), [P.mA u], fun rs acc =>
      P.encD (Function.update (P.decD acc) (port P.G u k) (P.decD (rs.headD default) k))⟩

def F7 : List (GS w) :=
  (List.finRange P.m).flatMap fun (u : Fin P.m) => (List.finRange P.d).flatMap fun (k : Fin P.d) =>
    (List.finRange (8 * P.q)).flatMap fun (jj : Fin (8 * P.q)) =>
      (List.finRange P.q).flatMap fun (j' : Fin P.q) =>
      (List.finRange P.χ).flatMap fun (i : Fin P.χ) => (List.finRange P.s).map fun (ω : Fin P.s) =>
        ⟨P.oA (P.m * P.ν + (P.G.nbr u k) * P.ν + j' * P.χ + i) ω,
          [P.wA (u * P.μ + jj * P.χ + i) ω, P.mA u, P.minA (P.G.nbr u k)], fun rs old =>
          if P.distP (P.decD (rs.getD 1 default)) (P.decD (rs.getD 2 default)) u k jj j'
          then rs.headD default else old⟩

def prog : List (GS w) := P.F0 ++ P.F1 ++ P.F2 ++ P.F3 ++ P.F4 ++ P.F5 ++ P.F6 ++ P.F7

end LP

end

end OptCompactLib

/-! Semantics of the phases of the large-input loose compaction circuit. -/

namespace OptCompactLib

open OblivCircuit OptCompact

noncomputable section

variable {w : ℕ} (P : LP w)

theorem rec_inj {s r r' j j' : ℕ} (hj : j < s) (hj' : j' < s) (h : s * r + j = s * r' + j') :
    r = r' ∧ j = j' := by
  have hs : 0 < s := by omega
  have h1 := divmod_rec hs r ⟨j, hj⟩
  have h2 := divmod_rec hs r' ⟨j', hj'⟩
  simp only at h1 h2
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem rec_lt {s t j T : ℕ} (hj : j < s) (h : t < T) : s * t + j < s * T := by
  have : s * (t + 1) ≤ s * T := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at this; omega

theorem rec_ge {s t j T : ℕ} (h : T ≤ t) : s * T ≤ s * t + j :=
  le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)

theorem loadRecs_at {s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (i j : ℕ) (hi : i < n) (hj : j < s) :
    loadRecs x (s * i + j) = x ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [loadRecs_eq_lay hs]
  unfold lay extZ
  have h := divmod_rec hs i ⟨j, hj⟩
  simp only at h
  simp only [h.1, dif_pos hi]
  congr 1; exact Fin.ext h.2

theorem loadRecs_high {s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (a : ℕ) (ha : s * n ≤ a) :
    loadRecs x a = Word.zero w := by
  unfold loadRecs; rw [dif_neg (by omega)]

theorem lt_blk {u σ ν M : ℕ} (hu : u < M) (hσ : σ < ν) : u * ν + σ < M * ν := by
  have : (u + 1) * ν ≤ M * ν := Nat.mul_le_mul_right _ hu
  rw [Nat.succ_mul] at this; omega

theorem blk_inj {u u' σ σ' ν : ℕ} (hσ : σ < ν) (hσ' : σ' < ν) (h : u * ν + σ = u' * ν + σ') :
    u = u' ∧ σ = σ' := by
  rw [Nat.mul_comm u, Nat.mul_comm u'] at h; exact rec_inj hσ hσ' h

namespace LP

/-- The padded work array. -/
def Wrec (x : Fin P.n → Rec w P.s) (i : ℕ) : Rec w P.s :=
  if h : i < P.n then x ⟨i, h⟩ else fun j => P.dummy j

theorem wA_lo (i j : ℕ) : P.s * P.n ≤ P.wA i j := by unfold wA; exact rec_ge (by omega)

theorem wA_hi (i j : ℕ) (hi : i < P.N) (hj : j < P.s) : P.wA i j < P.base := by
  unfold wA base; exact rec_lt hj (by omega)

theorem wA_inj {i i' j j' : ℕ} (hj : j < P.s) (hj' : j' < P.s) (h : P.wA i j = P.wA i' j') :
    i = i' ∧ j = j' := by
  unfold wA at h; have := rec_inj hj hj' h; omega

theorem oA_hi (t j : ℕ) (ht : t < P.n) (hj : j < P.s) : P.oA t j < P.s * P.n := by
  unfold oA; exact rec_lt hj ht

theorem oA_inj {t t' j j' : ℕ} (hj : j < P.s) (hj' : j' < P.s) (h : P.oA t j = P.oA t' j') :
    t = t' ∧ j = j' := by
  unfold oA at h; exact rec_inj hj hj' h

theorem s_n_le_base : P.s * P.n ≤ P.base := by unfold base; exact Nat.mul_le_mul_left _ (by omega)

/-! ### Phase F0: copy the input into the padded work array -/

theorem F0_tgt (g : GS w) (hg : g ∈ P.F0) : ∃ i j, i < P.N ∧ j < P.s ∧ g.tgt = P.wA i j := by
  simp only [F0, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨i, j, rfl⟩ := hg
  refine ⟨i, j, i.2, j.2, ?_⟩
  split_ifs <;> rfl

theorem F0_rds (g : GS w) (hg : g ∈ P.F0) : ∀ r ∈ g.rds, r < P.s * P.n := by
  simp only [F0, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨i, j, rfl⟩ := hg
  split_ifs with h
  · intro r hr; simp at hr; subst hr; exact rec_lt j.2 h
  · intro r hr; simp at hr

theorem F0_ok (g : GS w) (hg : g ∈ P.F0) : g.ok := by
  have ht := P.F0_tgt g hg
  have hr := P.F0_rds g hg
  simp only [F0, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨i, j, rfl⟩ := hg
  split_ifs with h
  · constructor
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      have := P.wA_lo i j; have := rec_lt j.2 h; omega
    · simp
  · constructor <;> simp

theorem F0_sem (hs : 0 < P.s) (x : Fin P.n → Rec w P.s) (mem : ℕ → Word w)
    (hmem : ∀ i j, (hi : i < P.n) → (hj : j < P.s) → mem (P.s * i + j) = x ⟨i, hi⟩ ⟨j, hj⟩) :
    (∀ i j, i < P.N → (hj : j < P.s) → semL P.F0 mem (P.wA i j) = P.Wrec x i ⟨j, hj⟩) ∧
    (∀ a, (a < P.s * P.n ∨ P.base ≤ a) → semL P.F0 mem a = mem a) := by
  have hrd : ∀ g ∈ P.F0, ∀ r ∈ g.rds, ∀ g' ∈ P.F0, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    have h1 := P.F0_rds g hg r hr
    obtain ⟨i, j, -, -, ht⟩ := P.F0_tgt g' hg'
    have := P.wA_lo i j; omega
  constructor
  · intro i j hi hj
    rw [semL_cond P.F0 hrd mem (P.wA i j) (fun _ => True) (fun g => g.f (g.rds.map mem) default)
      ?_ (P.Wrec x i ⟨j, hj⟩) ?_]
    · rw [if_pos]
      refine ⟨(if i < P.n then (⟨P.wA i j, [P.s * i + j], fun rs _ => rs.headD default⟩ : GS w)
          else ⟨P.wA i j, [], fun _ _ => P.dummy j⟩), ?_, ?_, trivial⟩
      · simp only [F0, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl⟩
      · split_ifs <;> rfl
    · intro g hg _ y
      simp only [F0, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i', j', rfl⟩ := hg
      split_ifs <;> rfl
    · intro g hg ht _
      simp only [F0, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i', j', rfl⟩ := hg
      have htg : P.wA i' j' = P.wA i j := by split_ifs at ht <;> exact ht
      obtain ⟨e1, e2⟩ := P.wA_inj j'.2 hj htg
      unfold Wrec
      split_ifs with h1 h2 h2
      · simp only [List.map_cons, List.map_nil, List.headD_cons]
        rw [hmem _ _ h1 j'.2]; subst e1; congr 1; exact Fin.ext e2
      · exact absurd (e1 ▸ h1) h2
      · exact absurd (e1 ▸ h2) h1
      · simp only; rw [e2]
  · intro a ha
    apply semL_frame
    intro g hg ht
    obtain ⟨i, j, hi, hj, hti⟩ := P.F0_tgt g hg
    have := P.wA_lo i j; have := P.wA_hi i j hi hj
    omega

/-! ### Phase F1: dummies in the output region -/

theorem F1_tgt (g : GS w) (hg : g ∈ P.F1) : ∃ t j, t < (P.n + 1) / 2 ∧ j < P.s ∧ g.tgt = P.oA t j := by
  simp only [F1, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨t, j, rfl⟩ := hg
  exact ⟨t, j, t.2, j.2, rfl⟩

theorem F1_ok (g : GS w) (hg : g ∈ P.F1) : g.ok := by
  simp only [F1, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨t, j, rfl⟩ := hg
  constructor <;> simp

theorem F1_sem (mem : ℕ → Word w) :
    (∀ t j, t < (P.n + 1) / 2 → j < P.s → semL P.F1 mem (P.oA t j) = P.dummy j) ∧
    (∀ a, P.s * P.n ≤ a → semL P.F1 mem a = mem a) := by
  have hrd : ∀ g ∈ P.F1, ∀ r ∈ g.rds, ∀ g' ∈ P.F1, r ≠ g'.tgt := by
    intro g hg r hr
    simp only [F1, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨t, j, rfl⟩ := hg
    simp at hr
  constructor
  · intro t j ht hj
    rw [semL_cond P.F1 hrd mem (P.oA t j) (fun _ => True) (fun g => g.f (g.rds.map mem) default)
      ?_ (P.dummy j) ?_]
    · rw [if_pos]
      refine ⟨⟨P.oA t j, [], fun _ _ => P.dummy j⟩, ?_, rfl, trivial⟩
      simp only [F1, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨t, ht⟩, ⟨j, hj⟩, rfl⟩
    · intro g hg _ y
      simp only [F1, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨t', j', rfl⟩ := hg
      rfl
    · intro g hg ht' _
      simp only [F1, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨t', j', rfl⟩ := hg
      obtain ⟨-, e2⟩ := P.oA_inj j'.2 hj ht'
      simp only; rw [e2]
  · intro a ha
    apply semL_frame
    intro g hg ht
    obtain ⟨t, j, htt, hj, hti⟩ := P.F1_tgt g hg
    have := P.oA_hi t j (by omega) hj
    omega

/-! ### Phase F2: pack the marks of each block into one word -/

/-- Header of record `i` of the work array. -/
def hdr (x : Fin P.n → Rec w P.s) (i : ℕ) : Word w := P.Wrec x i ⟨0, P.hs⟩

/-- Marks of block `u`. -/
def bm (x : Fin P.n → Rec w P.s) (u : ℕ) : Fin P.μ → Bool := fun a => P.mark (P.hdr x (u * P.μ + a))

theorem blk_lt {u a : ℕ} (hu : u < P.m) (ha : a < P.μ) : u * P.μ + a < P.N := by
  show u * P.μ + a < P.m * P.μ
  have : (u + 1) * P.μ ≤ P.m * P.μ := Nat.mul_le_mul_right _ hu
  rw [Nat.succ_mul] at this; omega

theorem F2_tgt (g : GS w) (hg : g ∈ P.F2) : ∃ u, u < P.m ∧ g.tgt = P.pA u := by
  simp only [F2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨u, a, rfl⟩ := hg
  exact ⟨u, u.2, rfl⟩

theorem F2_rds (g : GS w) (hg : g ∈ P.F2) : ∀ r ∈ g.rds, P.s * P.n ≤ r ∧ r < P.base := by
  simp only [F2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨u, a, rfl⟩ := hg
  intro r hr; simp at hr; subst hr
  exact ⟨P.wA_lo _ _, P.wA_hi _ _ (P.blk_lt u.2 a.2) P.hs⟩

theorem F2_ok (g : GS w) (hg : g ∈ P.F2) : g.ok := by
  have hr := P.F2_rds g hg
  simp only [F2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨u, a, rfl⟩ := hg
  constructor
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    have := (hr _ List.mem_cons_self).2
    unfold pA; omega
  · simp

theorem F2_sem (x : Fin P.n → Rec w P.s) (mem : ℕ → Word w)
    (hW : ∀ i, i < P.N → mem (P.wA i 0) = P.hdr x i)
    (hZ : ∀ u, u < P.m → mem (P.pA u) = Word.zero w) :
    (∀ u, u < P.m → semL P.F2 mem (P.pA u) = P.encP (P.bm x u)) ∧
    (∀ a, (a < P.base ∨ P.base + P.m ≤ a) → semL P.F2 mem a = mem a) := by
  have hrd : ∀ g ∈ P.F2, ∀ r ∈ g.rds, ∀ g' ∈ P.F2, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    have h1 := P.F2_rds g hg r hr
    obtain ⟨u, -, ht⟩ := P.F2_tgt g' hg'
    rw [ht]; unfold pA; omega
  constructor
  · intro u hu
    apply semL_upd' P.hP P.F2 hrd mem (P.pA u) (dec P.hP (Word.zero w))
      (by rw [hZ u hu, enc_dec_zero]) (P.bm x u)
    · intro g hg ht
      simp only [F2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨u', a, rfl⟩ := hg
      have hu' : u'.val = u := by simp only [pA] at ht; omega
      refine ⟨a, fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hW _ (P.blk_lt u'.2 a.2)]
      subst hu'; rfl
    · intro a
      refine ⟨⟨P.pA u, [P.wA (u * P.μ + a) 0], fun rs acc =>
        P.encP (Function.update (P.decP acc) a (P.mark (rs.headD default)))⟩, ?_, rfl, ?_⟩
      · simp only [F2, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨⟨u, hu⟩, a, rfl⟩
      · intro y
        simp only [List.map_cons, List.map_nil, List.headD_cons]
        rw [hW _ (P.blk_lt hu a.2)]
        rfl
  · intro a ha
    apply semL_frame
    intro g hg ht
    obtain ⟨u, hu, hti⟩ := P.F2_tgt g hg
    rw [hti] at ht; unfold pA at ht; omega

/-! ### Phase F3: in-block Hall compaction of the sparse blocks -/

theorem slot_lt (a : Fin P.μ) (k : Fin P.d) : P.slot a k < P.ν := by
  unfold slot; exact Nat.mod_lt _ (Nat.mul_pos P.hq P.hχ)

theorem hall_valid (f : Fin P.μ → Bool) (hf : 16 * cntB f ≤ P.μ) :
    ∀ a b, f a = true → f b = true → P.slot a (P.hallφ f a) = P.slot b (P.hallφ f b) → a = b := by
  classical
  have hex : ∃ φ : Fin P.μ → Fin P.d, ∀ a b, f a = true → f b = true →
      P.slot a (φ a) = P.slot b (φ b) → a = b := by
    obtain ⟨φ, hφ⟩ := hall_slot P.H (by have := P.hq; show 0 < 16 * P.q; omega) P.hHm P.hε0 P.hε
      P.ν (by show 8 * P.q * P.χ = 8 * (P.q * P.χ); ring) (Finset.univ.filter fun a => f a = true) hf
    exact ⟨φ, fun a b ha hb h => hφ a (by simp [ha]) b (by simp [hb]) h⟩
  unfold hallφ; rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem hall_uniq (f : Fin P.μ → Bool) (a b : Fin P.μ) (k k' : Fin P.d)
    (ha : P.hallP f a k = true) (hb : P.hallP f b k' = true) (h : P.slot a k = P.slot b k') : a = b := by
  simp only [hallP, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  obtain ⟨⟨hf, ha⟩, rfl⟩ := ha
  obtain ⟨⟨-, hb⟩, rfl⟩ := hb
  exact P.hall_valid f hf a b ha hb h

theorem F3_mem (g : GS w) : g ∈ P.F3 ↔ ∃ (u : Fin P.m) (a : Fin P.μ) (k : Fin P.d) (j : Fin P.s),
    g = ⟨P.oA (u * P.ν + P.slot a k) j, [P.wA (u * P.μ + a) j, P.pA u], fun rs old =>
        if P.hallP (P.decP (rs.getD 1 default)) a k then rs.headD default else old⟩ := by
  simp only [F3, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, a, k, j, rfl⟩; exact ⟨u, a, k, j, rfl⟩
  · rintro ⟨u, a, k, j, rfl⟩; exact ⟨u, a, k, j, rfl⟩

theorem oblk_lt (u σ : ℕ) (hu : u < P.m) (hσ : σ < P.ν) : u * P.ν + σ < P.n := by
  have h1 := lt_blk hu hσ
  have h2 : 2 * P.m * P.ν ≤ (P.n + 1) / 2 := P.hO
  have : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  omega

theorem F3_tgt (g : GS w) (hg : g ∈ P.F3) : g.tgt < P.s * P.n := by
  obtain ⟨u, a, k, j, rfl⟩ := (P.F3_mem g).1 hg
  exact P.oA_hi _ _ (P.oblk_lt _ _ u.2 (P.slot_lt a k)) j.2

theorem F3_rds (g : GS w) (hg : g ∈ P.F3) : ∀ r ∈ g.rds, P.s * P.n ≤ r := by
  obtain ⟨u, a, k, j, rfl⟩ := (P.F3_mem g).1 hg
  intro r hr; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact P.wA_lo _ _
  · unfold pA; have := P.s_n_le_base; omega

theorem F3_ok (g : GS w) (hg : g ∈ P.F3) : g.ok := by
  obtain ⟨u, a, k, j, rfl⟩ := (P.F3_mem g).1 hg
  have h1 := P.oA_hi _ _ (P.oblk_lt _ _ u.2 (P.slot_lt a k)) j.2
  have h2 := P.wA_lo (u * P.μ + a) j
  have h3 := P.wA_hi (u * P.μ + a) j (P.blk_lt u.2 a.2) j.2
  have := P.s_n_le_base
  have h4 : P.base ≤ P.pA u := by unfold pA; omega
  constructor
  · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · exact ⟨by omega, not_false⟩
  · simp

theorem F3_sem (x : Fin P.n → Rec w P.s) (mem : ℕ → Word w)
    (hW : ∀ i j, i < P.N → (hj : j < P.s) → mem (P.wA i j) = P.Wrec x i ⟨j, hj⟩)
    (hPc : ∀ u, u < P.m → mem (P.pA u) = P.encP (P.bm x u)) :
    (∀ u σ ω, u < P.m → σ < P.ν → (hω : ω < P.s) →
      semL P.F3 mem (P.oA (u * P.ν + σ) ω) =
        if h : (∃ a : Fin P.μ, ∃ k : Fin P.d, P.hallP (P.bm x u) a k = true ∧ P.slot a k = σ)
        then P.Wrec x (u * P.μ + Classical.choose h) ⟨ω, hω⟩ else mem (P.oA (u * P.ν + σ) ω)) ∧
    (∀ a, P.s * P.n ≤ a → semL P.F3 mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.F3, ∀ r ∈ g.rds, ∀ g' ∈ P.F3, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    have := P.F3_rds g hg r hr; have := P.F3_tgt g' hg'; omega
  constructor
  · intro u σ ω hu hσ hω
    set W := ∃ a : Fin P.μ, ∃ k : Fin P.d, P.hallP (P.bm x u) a k = true ∧ P.slot a k = σ
    set V : Word w := if h : W then P.Wrec x (u * P.μ + Classical.choose h) ⟨ω, hω⟩ else default
    have key : ∀ (u' : Fin P.m) (a : Fin P.μ) (k : Fin P.d) (j : Fin P.s),
        P.oA (u' * P.ν + P.slot a k) j = P.oA (u * P.ν + σ) ω →
        u'.val = u ∧ P.slot a k = σ ∧ j.val = ω := by
      intro u' a k j h
      obtain ⟨h1, h2⟩ := P.oA_inj j.2 hω h
      obtain ⟨h3, h4⟩ := blk_inj (P.slot_lt a k) hσ h1
      exact ⟨h3, h4, h2⟩
    have hgate : ∀ (u' : Fin P.m) (a : Fin P.μ) (k : Fin P.d) (j : Fin P.s) (y : Word w),
        u'.val = u → j.val = ω →
        (if P.hallP (P.decP (([P.wA (u' * P.μ + a) j, P.pA u'].map mem).getD 1 default)) a k = true
          then ([P.wA (u' * P.μ + a) j, P.pA u'].map mem).headD default else y) =
        if P.hallP (P.bm x u) a k then P.Wrec x (u * P.μ + a) ⟨ω, hω⟩ else y := by
      intro u' a k j y hu' hj
      simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
        List.headD_cons]
      rw [hPc _ u'.2, hW _ _ (P.blk_lt u'.2 a.2) j.2]
      simp only [LP.decP, LP.encP, dec_enc]
      subst hu'
      congr 2; exact Fin.ext hj
    have hV : ∀ (a : Fin P.μ) (k : Fin P.d), P.hallP (P.bm x u) a k = true → P.slot a k = σ →
        P.Wrec x (u * P.μ + a) ⟨ω, hω⟩ = V := by
      intro a k ha hsl
      have hW' : W := ⟨a, k, ha, hsl⟩
      simp only [V, dif_pos hW']
      obtain ⟨k', hk', hsl'⟩ := Classical.choose_spec hW'
      have := P.hall_uniq _ a _ k k' ha hk' (hsl.trans hsl'.symm)
      rw [this]
    rw [semL_cond2 P.F3 hrd mem _ W V]
    · by_cases hW' : W
      · rw [if_pos hW', dif_pos hW']; simp only [V, dif_pos hW']
      · rw [if_neg hW', dif_neg hW']
    · intro g hg ht
      obtain ⟨u', a, k, j, rfl⟩ := (P.F3_mem g).1 hg
      obtain ⟨e1, e2, e3⟩ := key u' a k j ht
      by_cases hf : P.hallP (P.bm x u) a k = true
      · left; intro y; dsimp only; rw [hgate u' a k j y e1 e3, if_pos hf]; exact hV a k hf e2
      · right; intro y; dsimp only; rw [hgate u' a k j y e1 e3, if_neg hf]
    · intro hW'
      obtain ⟨a, k, ha, hsl⟩ := hW'
      refine ⟨⟨P.oA (u * P.ν + P.slot a k) ω, [P.wA (u * P.μ + a) ω, P.pA u], fun rs old =>
        if P.hallP (P.decP (rs.getD 1 default)) a k then rs.headD default else old⟩, ?_, ?_, ?_⟩
      · exact (P.F3_mem _).2 ⟨⟨u, hu⟩, a, k, ⟨ω, hω⟩, rfl⟩
      · simp only; rw [hsl]
      · intro y
        have := hgate ⟨u, hu⟩ a k ⟨ω, hω⟩ y rfl rfl
        simp only at this ⊢
        rw [this, if_pos ha]; exact hV a k ha hsl
    · intro hW' g hg ht y
      obtain ⟨u', a, k, j, rfl⟩ := (P.F3_mem g).1 hg
      obtain ⟨e1, e2, e3⟩ := key u' a k j ht
      have hf : ¬ P.hallP (P.bm x u) a k = true := fun hf => hW' ⟨a, k, hf, e2⟩
      dsimp only; rw [hgate u' a k j y e1 e3, if_neg hf]
  · intro a ha
    apply semL_frame
    intro g hg ht
    have := P.F3_tgt g hg; omega

/-! ### Phase F4: initialise the matching state -/

/-- Dense blocks. -/
def S (x : Fin P.n → Rec w P.s) : Fin P.m → Bool := fun u => decide (P.μ < 16 * cntB (P.bm x u))

theorem F4_mem (g : GS w) : g ∈ P.F4 ↔ (∃ u : Fin P.m, g = ⟨P.inA u, [P.pA u], fun rs _ =>
      P.encB (decide (P.μ < 16 * cntB (P.decP (rs.headD default))))⟩) ∨
    (∃ u : Fin P.m, g = ⟨P.mA u, [], fun _ _ => P.encD (fun _ => false)⟩) := by
  simp only [F4, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩

theorem F4_ok (g : GS w) (hg : g ∈ P.F4) : g.ok := by
  rcases (P.F4_mem g).1 hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · constructor
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      simp only [LP.inA, LP.pA]; have := u.2; omega
    · simp
  · constructor <;> simp

theorem F4_sem (x : Fin P.n → Rec w P.s) (mem : ℕ → Word w)
    (hPc : ∀ u, u < P.m → mem (P.pA u) = P.encP (P.bm x u)) :
    (∀ u : Fin P.m, semL P.F4 mem (P.inA u) = P.encB (P.S x u)) ∧
    (∀ u : Fin P.m, semL P.F4 mem (P.mA u) = P.encD (fun _ => false)) ∧
    (∀ a, (a < P.base + P.m ∨ (P.base + 2 * P.m ≤ a ∧ a < P.base + 3 * P.m) ∨ P.base + 4 * P.m ≤ a) →
      semL P.F4 mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.F4, ∀ r ∈ g.rds, ∀ g' ∈ P.F4, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    rcases (P.F4_mem g).1 hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [List.mem_singleton] at hr; subst hr
      rcases (P.F4_mem g').1 hg' with ⟨u', rfl⟩ | ⟨u', rfl⟩ <;>
        simp only [LP.inA, LP.pA, LP.mA] <;> have := u.2 <;> omega
    · simp at hr
  refine ⟨fun u => ?_, fun u => ?_, fun a ha => ?_⟩
  · rw [semL_cond2 P.F4 hrd mem _ True (P.encB (P.S x u))]
    · rfl
    · intro g hg ht
      left; intro y
      rcases (P.F4_mem g).1 hg with ⟨u', rfl⟩ | ⟨u', rfl⟩
      · simp only [LP.inA] at ht
        have : u' = u := Fin.ext (by omega)
        subst this
        simp only [List.map_cons, List.map_nil, List.headD_cons]
        rw [hPc _ u'.2]; simp [LP.decP, LP.encP, LP.S]
      · simp only [LP.inA, LP.mA] at ht; have := u.2; have := u'.2; omega
    · intro _
      exact ⟨_, (P.F4_mem _).2 (Or.inl ⟨u, rfl⟩), rfl, fun y => by
        simp only [List.map_cons, List.map_nil, List.headD_cons]
        rw [hPc _ u.2]; simp [LP.decP, LP.encP, LP.S]⟩
    · intro h; exact absurd trivial h
  · rw [semL_cond2 P.F4 hrd mem _ True (P.encD (fun _ => false))]
    · rfl
    · intro g hg ht
      left; intro y
      rcases (P.F4_mem g).1 hg with ⟨u', rfl⟩ | ⟨u', rfl⟩
      · simp only [LP.inA, LP.mA] at ht; have := u.2; have := u'.2; omega
      · rfl
    · intro _
      exact ⟨_, (P.F4_mem _).2 (Or.inr ⟨u, rfl⟩), rfl, fun y => rfl⟩
    · intro h; exact absurd trivial h
  · apply semL_frame
    intro g hg ht
    rcases (P.F4_mem g).1 hg with ⟨u', rfl⟩ | ⟨u', rfl⟩
    · simp only [LP.inA] at ht; have := u'.2; omega
    · simp only [LP.mA] at ht; have := u'.2; omega

/-! ### One round of SlowMatch -/

def reqV (L : Fin P.m → Bool) (v : Fin P.m) : Fin P.d → Bool := fun p => L (inc P.G v p).1.1

theorem phA_mem (g : GS w) : g ∈ P.phA ↔ ∃ (u : Fin P.m) (k : Fin P.d),
    g = ⟨P.reqA (P.G.nbr u k), [P.inA u], fun rs acc =>
      P.encD (Function.update (P.decD acc) (port P.G u k) (P.decB (rs.headD default)))⟩ := by
  simp only [phA, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, k, rfl⟩; exact ⟨u, k, rfl⟩
  · rintro ⟨u, k, rfl⟩; exact ⟨u, k, rfl⟩

theorem phA_ok (g : GS w) (hg : g ∈ P.phA) : g.ok := by
  obtain ⟨u, k, rfl⟩ := (P.phA_mem g).1 hg
  constructor
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    simp only [LP.inA, LP.reqA]; have := u.2; omega
  · simp

theorem phA_sem (L : Fin P.m → Bool) (mem : ℕ → Word w)
    (hin : ∀ u : Fin P.m, mem (P.inA u) = P.encB (L u))
    (hreq : ∀ v : Fin P.m, ∃ Y, mem (P.reqA v) = P.encD Y) :
    (∀ v : Fin P.m, semL P.phA mem (P.reqA v) = P.encD (P.reqV L v)) ∧
    (∀ a, (a < P.base + 4 * P.m ∨ P.base + 5 * P.m ≤ a) → semL P.phA mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.phA, ∀ r ∈ g.rds, ∀ g' ∈ P.phA, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    obtain ⟨u, k, rfl⟩ := (P.phA_mem g).1 hg
    obtain ⟨u', k', rfl⟩ := (P.phA_mem g').1 hg'
    simp only [List.mem_singleton] at hr; subst hr
    simp only [LP.inA, LP.reqA]; have := u.2; omega
  refine ⟨fun v => ?_, fun a ha => ?_⟩
  · obtain ⟨Y, hY⟩ := hreq v
    apply semL_upd' P.hD P.phA hrd mem _ Y hY (P.reqV L v)
    · intro g hg ht
      obtain ⟨u, k, rfl⟩ := (P.phA_mem g).1 hg
      have hv : P.G.nbr u k = v := Fin.ext (by simp only [LP.reqA] at ht; omega)
      refine ⟨port P.G u k, fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hin u]
      simp only [LP.decB, LP.encB, dec_enc, LP.encD, LP.decD]
      congr 2
      subst hv
      simp only [reqV, inc_port]
    · intro p
      set e := (inc P.G v p).1
      refine ⟨⟨P.reqA (P.G.nbr e.1 e.2), [P.inA e.1], fun rs acc =>
        P.encD (Function.update (P.decD acc) (port P.G e.1 e.2) (P.decB (rs.headD default)))⟩,
        (P.phA_mem _).2 ⟨e.1, e.2, rfl⟩, by simp only; rw [(inc P.G v p).2], fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hin e.1]
      simp only [LP.decB, LP.encB, dec_enc, LP.encD, LP.decD, e, port_of_inc, reqV]
  · apply semL_frame
    intro g hg ht
    obtain ⟨u, k, rfl⟩ := (P.phA_mem g).1 hg
    simp only [LP.reqA] at ht; have := (P.G.nbr u k).2; omega

theorem phB_mem (g : GS w) : g ∈ P.phB ↔ ∃ (u : Fin P.m) (k : Fin P.d),
    g = ⟨P.posA u, [P.reqA (P.G.nbr u k)], fun rs acc =>
      P.encD (Function.update (P.decD acc) k (decide (cntB (P.decD (rs.headD default)) ≤ P.q)))⟩ := by
  simp only [phB, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, k, rfl⟩; exact ⟨u, k, rfl⟩
  · rintro ⟨u, k, rfl⟩; exact ⟨u, k, rfl⟩

theorem phB_ok (g : GS w) (hg : g ∈ P.phB) : g.ok := by
  obtain ⟨u, k, rfl⟩ := (P.phB_mem g).1 hg
  constructor
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    simp only [LP.posA, LP.reqA]; have := u.2; omega
  · simp

theorem phB_sem (L : Fin P.m → Bool) (mem : ℕ → Word w)
    (hreq : ∀ v : Fin P.m, mem (P.reqA v) = P.encD (P.reqV L v))
    (hpos : ∀ u : Fin P.m, ∃ X, mem (P.posA u) = P.encD X) :
    (∀ u : Fin P.m, semL P.phB mem (P.posA u) = P.encD (posE P.G L u)) ∧
    (∀ a, (a < P.base + 2 * P.m ∨ P.base + 3 * P.m ≤ a) → semL P.phB mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.phB, ∀ r ∈ g.rds, ∀ g' ∈ P.phB, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    obtain ⟨u, k, rfl⟩ := (P.phB_mem g).1 hg
    obtain ⟨u', k', rfl⟩ := (P.phB_mem g').1 hg'
    simp only [List.mem_singleton] at hr; subst hr
    simp only [LP.posA, LP.reqA]; have := u'.2; omega
  refine ⟨fun u => ?_, fun a ha => ?_⟩
  · obtain ⟨X, hX⟩ := hpos u
    apply semL_upd' P.hD P.phB hrd mem _ X hX (posE P.G L u)
    · intro g hg ht
      obtain ⟨u', k, rfl⟩ := (P.phB_mem g).1 hg
      have hu : u' = u := Fin.ext (by simp only [LP.posA] at ht; omega)
      subst hu
      refine ⟨k, fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hreq]
      simp only [LP.encD, LP.decD, dec_enc]
      rfl
    · intro k
      refine ⟨⟨P.posA u, [P.reqA (P.G.nbr u k)], fun rs acc =>
        P.encD (Function.update (P.decD acc) k (decide (cntB (P.decD (rs.headD default)) ≤ P.q)))⟩,
        (P.phB_mem _).2 ⟨u, k, rfl⟩, rfl, fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hreq]
      simp only [LP.encD, LP.decD, dec_enc]
      rfl
  · apply semL_frame
    intro g hg ht
    obtain ⟨u, k, rfl⟩ := (P.phB_mem g).1 hg
    simp only [LP.posA] at ht; have := u.2; omega

theorem phC1_mem (g : GS w) : g ∈ P.phC1 ↔ ∃ u : Fin P.m,
    g = ⟨P.mA u, [P.inA u, P.posA u], fun rs acc =>
      if P.decB (rs.headD default) && decide (8 * P.q ≤ cntB (P.decD (rs.getD 1 default)))
      then P.encD (P.decD (rs.getD 1 default)) else acc⟩ := by
  simp only [phC1, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩

theorem phC1_ok (g : GS w) (hg : g ∈ P.phC1) : g.ok := by
  obtain ⟨u, rfl⟩ := (P.phC1_mem g).1 hg
  constructor
  · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    simp only [LP.mA, LP.inA, LP.posA]; have := u.2
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> omega
  · simp

theorem phC1_sem (L : Fin P.m → Bool) (M : Fin P.m → Fin P.d → Bool) (mem : ℕ → Word w)
    (hin : ∀ u : Fin P.m, mem (P.inA u) = P.encB (L u))
    (hpos : ∀ u : Fin P.m, mem (P.posA u) = P.encD (posE P.G L u))
    (hm : ∀ u : Fin P.m, mem (P.mA u) = P.encD (M u)) :
    (∀ u : Fin P.m, semL P.phC1 mem (P.mA u) = P.encD (roundM P.G L M u)) ∧
    (∀ a, (a < P.base + 3 * P.m ∨ P.base + 4 * P.m ≤ a) → semL P.phC1 mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.phC1, ∀ r ∈ g.rds, ∀ g' ∈ P.phC1, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    obtain ⟨u, rfl⟩ := (P.phC1_mem g).1 hg
    obtain ⟨u', rfl⟩ := (P.phC1_mem g').1 hg'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    have := u.2
    rcases hr with rfl | rfl <;> dsimp only <;> simp only [LP.mA, LP.inA, LP.posA] <;> omega
  have hgate : ∀ u : Fin P.m, ∀ y,
      (if P.decB (([P.inA u, P.posA u].map mem).headD default) &&
          decide (8 * P.q ≤ cntB (P.decD (([P.inA u, P.posA u].map mem).getD 1 default)))
        then P.encD (P.decD (([P.inA u, P.posA u].map mem).getD 1 default)) else y) =
      if commitB P.G L u then P.encD (posE P.G L u) else y := by
    intro u y
    simp only [List.map_cons, List.map_nil, List.headD_cons, List.getD_cons_succ,
      List.getD_cons_zero]
    rw [hin, hpos]
    simp only [LP.decB, LP.encB, LP.decD, LP.encD, dec_enc, commitB]
    rfl
  refine ⟨fun u => ?_, fun a ha => ?_⟩
  · rw [semL_cond2 P.phC1 hrd mem _ (commitB P.G L u = true) (P.encD (posE P.G L u))]
    · unfold roundM
      split_ifs with h1
      · rfl
      · exact hm u
    · intro g hg ht
      obtain ⟨u', rfl⟩ := (P.phC1_mem g).1 hg
      have hu : u' = u := Fin.ext (by simp only [LP.mA] at ht; omega)
      subst hu
      by_cases hc : commitB P.G L u' = true
      · left; intro y; dsimp only; rw [hgate, if_pos hc]
      · right; intro y; dsimp only; rw [hgate, if_neg hc]
    · intro hc
      exact ⟨_, (P.phC1_mem _).2 ⟨u, rfl⟩, rfl, fun y => by dsimp only; rw [hgate, if_pos hc]⟩
    · intro hc g hg ht y
      obtain ⟨u', rfl⟩ := (P.phC1_mem g).1 hg
      have hu : u' = u := Fin.ext (by simp only [LP.mA] at ht; omega)
      subst hu
      dsimp only; rw [hgate, if_neg hc]
  · apply semL_frame
    intro g hg ht
    obtain ⟨u, rfl⟩ := (P.phC1_mem g).1 hg
    simp only [LP.mA] at ht; have := u.2; omega

theorem phC2_mem (g : GS w) : g ∈ P.phC2 ↔ ∃ u : Fin P.m,
    g = ⟨P.inA u, [P.posA u], fun rs acc =>
      if decide (8 * P.q ≤ cntB (P.decD (rs.headD default))) then P.encB false else acc⟩ := by
  simp only [phC2, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩

theorem phC2_ok (g : GS w) (hg : g ∈ P.phC2) : g.ok := by
  obtain ⟨u, rfl⟩ := (P.phC2_mem g).1 hg
  constructor
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    simp only [LP.inA, LP.posA]; have := u.2; omega
  · simp

theorem phC2_sem (L : Fin P.m → Bool) (mem : ℕ → Word w)
    (hin : ∀ u : Fin P.m, mem (P.inA u) = P.encB (L u))
    (hpos : ∀ u : Fin P.m, mem (P.posA u) = P.encD (posE P.G L u)) :
    (∀ u : Fin P.m, semL P.phC2 mem (P.inA u) = P.encB (roundL P.G L u)) ∧
    (∀ a, (a < P.base + P.m ∨ P.base + 2 * P.m ≤ a) → semL P.phC2 mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.phC2, ∀ r ∈ g.rds, ∀ g' ∈ P.phC2, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    obtain ⟨u, rfl⟩ := (P.phC2_mem g).1 hg
    obtain ⟨u', rfl⟩ := (P.phC2_mem g').1 hg'
    simp only [List.mem_singleton] at hr; subst hr
    simp only [LP.inA, LP.posA]; have := u.2; omega
  have hgate : ∀ u : Fin P.m, ∀ y,
      (if decide (8 * P.q ≤ cntB (P.decD (([P.posA u].map mem).headD default)))
        then P.encB false else y) =
      if decide (8 * P.q ≤ cntB (posE P.G L u)) then P.encB false else y := by
    intro u y
    simp only [List.map_cons, List.map_nil, List.headD_cons]
    rw [hpos]
    simp only [LP.decD, LP.encD, dec_enc]
  refine ⟨fun u => ?_, fun a ha => ?_⟩
  · rw [semL_cond2 P.phC2 hrd mem _ (decide (8 * P.q ≤ cntB (posE P.G L u)) = true) (P.encB false)]
    · rw [hin u]
      unfold roundL commitB
      split_ifs with h1
      · simp only [decide_eq_true_eq] at h1; simp [h1]
      · simp only [decide_eq_true_eq] at h1; simp [h1]
    · intro g hg ht
      obtain ⟨u', rfl⟩ := (P.phC2_mem g).1 hg
      have hu : u' = u := Fin.ext (by simp only [LP.inA] at ht; omega)
      subst hu
      by_cases hc : decide (8 * P.q ≤ cntB (posE P.G L u')) = true
      · left; intro y; dsimp only; rw [hgate, if_pos hc]
      · right; intro y; dsimp only; rw [hgate, if_neg hc]
    · intro hc
      exact ⟨_, (P.phC2_mem _).2 ⟨u, rfl⟩, rfl, fun y => by dsimp only; rw [hgate, if_pos hc]⟩
    · intro hc g hg ht y
      obtain ⟨u', rfl⟩ := (P.phC2_mem g).1 hg
      have hu : u' = u := Fin.ext (by simp only [LP.inA] at ht; omega)
      subst hu
      dsimp only; rw [hgate, if_neg hc]
  · apply semL_frame
    intro g hg ht
    obtain ⟨u, rfl⟩ := (P.phC2_mem g).1 hg
    simp only [LP.inA] at ht; have := u.2; omega

structure RInv (L : Fin P.m → Bool) (M : Fin P.m → Fin P.d → Bool) (mem : ℕ → Word w) : Prop where
  hin : ∀ u : Fin P.m, mem (P.inA u) = P.encB (L u)
  hm : ∀ u : Fin P.m, mem (P.mA u) = P.encD (M u)
  hpos : ∀ u : Fin P.m, ∃ X, mem (P.posA u) = P.encD X
  hreq : ∀ v : Fin P.m, ∃ Y, mem (P.reqA v) = P.encD Y

theorem round_sem (L : Fin P.m → Bool) (M : Fin P.m → Fin P.d → Bool) (mem : ℕ → Word w)
    (h : P.RInv L M mem) :
    P.RInv (roundL P.G L) (roundM P.G L M) (semL P.roundPh mem) ∧
    (∀ a, (a < P.base + P.m ∨ P.base + 5 * P.m ≤ a) → semL P.roundPh mem a = mem a) := by
  obtain ⟨hin, hm, hpos, hreq⟩ := h
  unfold roundPh
  rw [semL_append, semL_append, semL_append]
  obtain ⟨A1, A2⟩ := P.phA_sem L mem hin hreq
  set m1 := semL P.phA mem
  have hin1 : ∀ u : Fin P.m, m1 (P.inA u) = P.encB (L u) := fun u => by
    rw [A2 _ (by simp only [LP.inA]; have := u.2; omega)]; exact hin u
  have hm1 : ∀ u : Fin P.m, m1 (P.mA u) = P.encD (M u) := fun u => by
    rw [A2 _ (by simp only [LP.mA]; have := u.2; omega)]; exact hm u
  have hpos1 : ∀ u : Fin P.m, ∃ X, m1 (P.posA u) = P.encD X := fun u => by
    rw [A2 _ (by simp only [LP.posA]; have := u.2; omega)]; exact hpos u
  obtain ⟨B1, B2⟩ := P.phB_sem L m1 A1 hpos1
  set m2 := semL P.phB m1
  have hin2 : ∀ u : Fin P.m, m2 (P.inA u) = P.encB (L u) := fun u => by
    rw [B2 _ (by simp only [LP.inA]; have := u.2; omega)]; exact hin1 u
  have hm2 : ∀ u : Fin P.m, m2 (P.mA u) = P.encD (M u) := fun u => by
    rw [B2 _ (by simp only [LP.mA]; have := u.2; omega)]; exact hm1 u
  obtain ⟨C1, C2⟩ := P.phC1_sem L M m2 hin2 B1 hm2
  set m3 := semL P.phC1 m2
  have hin3 : ∀ u : Fin P.m, m3 (P.inA u) = P.encB (L u) := fun u => by
    rw [C2 _ (by simp only [LP.inA]; have := u.2; omega)]; exact hin2 u
  have hpos3 : ∀ u : Fin P.m, m3 (P.posA u) = P.encD (posE P.G L u) := fun u => by
    rw [C2 _ (by simp only [LP.posA]; have := u.2; omega)]; exact B1 u
  obtain ⟨D1, D2⟩ := P.phC2_sem L m3 hin3 hpos3
  refine ⟨⟨D1, fun u => ?_, fun u => ?_, fun v => ?_⟩, fun a ha => ?_⟩
  · rw [D2 _ (by simp only [LP.mA]; have := u.2; omega)]; exact C1 u
  · rw [D2 _ (by simp only [LP.posA]; have := u.2; omega)]; exact ⟨_, hpos3 u⟩
  · rw [D2 _ (by simp only [LP.reqA]; have := v.2; omega),
      C2 _ (by simp only [LP.reqA]; have := v.2; omega),
      B2 _ (by simp only [LP.reqA]; have := v.2; omega)]
    exact ⟨_, A1 v⟩
  · rw [D2 _ (by omega), C2 _ (by omega), B2 _ (by omega), A2 _ (by omega)]

theorem semL_iter (ph : List (GS w)) (R : ℕ) (mem : ℕ → Word w) :
    semL ((List.range R).flatMap fun _ => ph) mem = (semL ph)^[R] mem := by
  induction R generalizing mem with
  | zero => rfl
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, semL_append, ih, Function.iterate_succ_apply']
    simp [List.flatMap_cons]

theorem F5_sem (L : Fin P.m → Bool) (M : Fin P.m → Fin P.d → Bool) (mem : ℕ → Word w)
    (h : P.RInv L M mem) (r : ℕ) :
    P.RInv ((smStep P.G)^[r] (L, M)).1 ((smStep P.G)^[r] (L, M)).2 ((semL P.roundPh)^[r] mem) ∧
    (∀ a, (a < P.base + P.m ∨ P.base + 5 * P.m ≤ a) → (semL P.roundPh)^[r] mem a = mem a) := by
  induction r with
  | zero => exact ⟨h, fun _ _ => rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := P.round_sem _ _ _ ih.1
    refine ⟨h1, fun a ha => ?_⟩
    rw [h2 a ha, ih.2 a ha]

/-! ### Phase F6: matched edges at their right ends -/

def MinV (M : Fin P.m → Fin P.d → Bool) (v : Fin P.m) : Fin P.d → Bool :=
  fun p => M (inc P.G v p).1.1 (inc P.G v p).1.2

theorem F6_mem (g : GS w) : g ∈ P.F6 ↔ ∃ (u : Fin P.m) (k : Fin P.d),
    g = ⟨P.minA (P.G.nbr u k), [P.mA u], fun rs acc =>
      P.encD (Function.update (P.decD acc) (port P.G u k) (P.decD (rs.headD default) k))⟩ := by
  simp only [F6, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, k, rfl⟩; exact ⟨u, k, rfl⟩
  · rintro ⟨u, k, rfl⟩; exact ⟨u, k, rfl⟩

theorem F6_ok (g : GS w) (hg : g ∈ P.F6) : g.ok := by
  obtain ⟨u, k, rfl⟩ := (P.F6_mem g).1 hg
  constructor
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    simp only [LP.mA, LP.minA]; have := u.2; omega
  · simp

theorem F6_sem (M : Fin P.m → Fin P.d → Bool) (mem : ℕ → Word w)
    (hm : ∀ u : Fin P.m, mem (P.mA u) = P.encD (M u))
    (hz : ∀ v : Fin P.m, mem (P.minA v) = Word.zero w) :
    (∀ v : Fin P.m, semL P.F6 mem (P.minA v) = P.encD (P.MinV M v)) ∧
    (∀ a, (a < P.base + 5 * P.m) → semL P.F6 mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.F6, ∀ r ∈ g.rds, ∀ g' ∈ P.F6, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    obtain ⟨u, k, rfl⟩ := (P.F6_mem g).1 hg
    obtain ⟨u', k', rfl⟩ := (P.F6_mem g').1 hg'
    simp only [List.mem_singleton] at hr; subst hr
    simp only [LP.mA, LP.minA]; have := u.2; omega
  refine ⟨fun v => ?_, fun a ha => ?_⟩
  · apply semL_upd' P.hD P.F6 hrd mem _ (dec P.hD (Word.zero w))
      (by rw [hz v, enc_dec_zero]) (P.MinV M v)
    · intro g hg ht
      obtain ⟨u, k, rfl⟩ := (P.F6_mem g).1 hg
      have hv : P.G.nbr u k = v := Fin.ext (by simp only [LP.minA] at ht; omega)
      refine ⟨port P.G u k, fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hm u]
      simp only [LP.encD, LP.decD, dec_enc]
      congr 2
      subst hv
      simp only [MinV, inc_port]
    · intro p
      set e := (inc P.G v p).1
      refine ⟨⟨P.minA (P.G.nbr e.1 e.2), [P.mA e.1], fun rs acc =>
        P.encD (Function.update (P.decD acc) (port P.G e.1 e.2) (P.decD (rs.headD default) e.2))⟩,
        (P.F6_mem _).2 ⟨e.1, e.2, rfl⟩, by simp only; rw [(inc P.G v p).2], fun y => ?_⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      rw [hm e.1]
      simp only [LP.encD, LP.decD, dec_enc, e, port_of_inc, MinV]
  · apply semL_frame
    intro g hg ht
    obtain ⟨u, k, rfl⟩ := (P.F6_mem g).1 hg
    simp only [LP.minA] at ht; omega

/-! ### Phase F7: distribute the dense blocks along the matching -/

theorem F7_mem (g : GS w) : g ∈ P.F7 ↔ ∃ (u : Fin P.m) (k : Fin P.d) (jj : Fin (8 * P.q))
    (j' : Fin P.q) (i : Fin P.χ) (ω : Fin P.s),
    g = ⟨P.oA (P.m * P.ν + (P.G.nbr u k) * P.ν + j' * P.χ + i) ω,
          [P.wA (u * P.μ + jj * P.χ + i) ω, P.mA u, P.minA (P.G.nbr u k)], fun rs old =>
          if P.distP (P.decD (rs.getD 1 default)) (P.decD (rs.getD 2 default)) u k jj j'
          then rs.headD default else old⟩ := by
  simp only [F7, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, k, jj, j', i, ω, rfl⟩; exact ⟨u, k, jj, j', i, ω, rfl⟩
  · rintro ⟨u, k, jj, j', i, ω, rfl⟩; exact ⟨u, k, jj, j', i, ω, rfl⟩

theorem chunk_lt {j' i : ℕ} (hj : j' < P.q) (hi : i < P.χ) : j' * P.χ + i < P.ν := lt_blk hj hi

theorem chunk_lt' {jj i : ℕ} (hj : jj < 8 * P.q) (hi : i < P.χ) : jj * P.χ + i < P.μ := by
  have := lt_blk hj hi; simpa [LP.μ] using this

theorem dtgt_lt {v j' i : ℕ} (hv : v < P.m) (hj : j' < P.q) (hi : i < P.χ) :
    P.m * P.ν + v * P.ν + j' * P.χ + i < P.n := by
  have h1 := lt_blk hv (P.chunk_lt hj hi)
  have h2 : 2 * P.m * P.ν ≤ (P.n + 1) / 2 := P.hO
  have : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  omega

theorem dtgt_inj {v v' j' j'' i i' : ℕ} (hj : j' < P.q) (hj' : j'' < P.q) (hi : i < P.χ)
    (hi' : i' < P.χ) (h : P.m * P.ν + v * P.ν + j' * P.χ + i = P.m * P.ν + v' * P.ν + j'' * P.χ + i') :
    v = v' ∧ j' = j'' ∧ i = i' := by
  have h1 : v * P.ν + (j' * P.χ + i) = v' * P.ν + (j'' * P.χ + i') := by omega
  obtain ⟨e1, e2⟩ := blk_inj (P.chunk_lt hj hi) (P.chunk_lt hj' hi') h1
  obtain ⟨e3, e4⟩ := blk_inj hi hi' e2
  exact ⟨e1, e3, e4⟩

theorem F7_tgt (g : GS w) (hg : g ∈ P.F7) : g.tgt < P.s * P.n := by
  obtain ⟨u, k, jj, j', i, ω, rfl⟩ := (P.F7_mem g).1 hg
  exact P.oA_hi _ _ (P.dtgt_lt (P.G.nbr u k).2 j'.2 i.2) ω.2

theorem F7_rds (g : GS w) (hg : g ∈ P.F7) : ∀ r ∈ g.rds, P.s * P.n ≤ r := by
  obtain ⟨u, k, jj, j', i, ω, rfl⟩ := (P.F7_mem g).1 hg
  have := P.s_n_le_base
  intro r hr; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact P.wA_lo _ _
  · simp only [LP.mA]; omega
  · simp only [LP.minA]; omega

theorem F7_ok (g : GS w) (hg : g ∈ P.F7) : g.ok := by
  obtain ⟨u, k, jj, j', i, ω, rfl⟩ := (P.F7_mem g).1 hg
  have h1 := P.oA_hi _ _ (P.dtgt_lt (P.G.nbr u k).2 j'.2 i.2) ω.2
  have hb : u * P.μ + jj * P.χ + i < P.N := by
    have := P.blk_lt u.2 (P.chunk_lt' jj.2 i.2); omega
  have h2 := P.wA_lo (u * P.μ + jj * P.χ + i) ω
  have h3 := P.wA_hi (u * P.μ + jj * P.χ + i) ω hb ω.2
  have := P.s_n_le_base
  have h4 : P.base + 3 * P.m ≤ P.mA u ∧ P.mA u < P.base + 4 * P.m := by
    simp only [LP.mA]; have := u.2; omega
  have h5 : P.base + 5 * P.m ≤ P.minA (P.G.nbr u k) := by simp only [LP.minA]; omega
  constructor
  · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega
  · simp

theorem F7_sem (x : Fin P.n → Rec w P.s) (M : Fin P.m → Fin P.d → Bool) (mem : ℕ → Word w)
    (hW : ∀ i j, i < P.N → (hj : j < P.s) → mem (P.wA i j) = P.Wrec x i ⟨j, hj⟩)
    (hm : ∀ u : Fin P.m, mem (P.mA u) = P.encD (M u))
    (hmin : ∀ v : Fin P.m, mem (P.minA v) = P.encD (P.MinV M v)) :
    (∀ (v : Fin P.m) (j' : Fin P.q) (i : Fin P.χ) (ω : Fin P.s),
      semL P.F7 mem (P.oA (P.m * P.ν + v * P.ν + j' * P.χ + i) ω) =
        if h : (∃ e : Fin P.m × Fin P.d × Fin (8 * P.q), P.G.nbr e.1 e.2.1 = v ∧
            P.distP (M e.1) (P.MinV M v) e.1 e.2.1 e.2.2 j' = true)
        then P.Wrec x ((Classical.choose h).1 * P.μ + (Classical.choose h).2.2 * P.χ + i) ω
        else mem (P.oA (P.m * P.ν + v * P.ν + j' * P.χ + i) ω)) ∧
    (∀ a, P.s * P.n ≤ a → semL P.F7 mem a = mem a) := by
  classical
  have hrd : ∀ g ∈ P.F7, ∀ r ∈ g.rds, ∀ g' ∈ P.F7, r ≠ g'.tgt := by
    intro g hg r hr g' hg'
    have := P.F7_rds g hg r hr; have := P.F7_tgt g' hg'; omega
  constructor
  · intro v j' i ω
    set W := ∃ e : Fin P.m × Fin P.d × Fin (8 * P.q), P.G.nbr e.1 e.2.1 = v ∧
            P.distP (M e.1) (P.MinV M v) e.1 e.2.1 e.2.2 j' = true
    set V : Word w := if h : W then
      P.Wrec x ((Classical.choose h).1 * P.μ + (Classical.choose h).2.2 * P.χ + i) ω else default
    have key : ∀ (u' : Fin P.m) (k : Fin P.d) (j'' : Fin P.q) (i' : Fin P.χ) (ω' : Fin P.s),
        P.oA (P.m * P.ν + (P.G.nbr u' k) * P.ν + j'' * P.χ + i') ω' =
          P.oA (P.m * P.ν + v * P.ν + j' * P.χ + i) ω →
        P.G.nbr u' k = v ∧ j'' = j' ∧ i' = i ∧ ω' = ω := by
      intro u' k j'' i' ω' h
      obtain ⟨h1, h2⟩ := P.oA_inj ω'.2 ω.2 h
      obtain ⟨e1, e2, e3⟩ := P.dtgt_inj j''.2 j'.2 i'.2 i.2 h1
      exact ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext h2⟩
    have huniq : ∀ e e' : Fin P.m × Fin P.d × Fin (8 * P.q),
        P.G.nbr e.1 e.2.1 = v → P.distP (M e.1) (P.MinV M v) e.1 e.2.1 e.2.2 j' = true →
        P.G.nbr e'.1 e'.2.1 = v → P.distP (M e'.1) (P.MinV M v) e'.1 e'.2.1 e'.2.2 j' = true →
        e = e' := by
      rintro ⟨u, k, jj⟩ ⟨u', k', jj'⟩ hv hd hv' hd'
      simp only [LP.distP, Bool.and_eq_true, decide_eq_true_eq] at hd hd' hv hv'
      obtain ⟨⟨hM, hjj⟩, hr⟩ := hd
      obtain ⟨⟨hM', hjj'⟩, hr'⟩ := hd'
      have hp : ∀ (u : Fin P.m) (k : Fin P.d), P.G.nbr u k = v → M u k = true →
          P.MinV M v (port P.G u k) = true := by
        intro u k hv hM; subst hv; simp only [MinV, inc_port]; exact hM
      have := rk_inj _ _ _ (hp u k hv hM) (hp u' k' hv' hM') (hr.trans hr'.symm)
      obtain ⟨e1, e2⟩ := port_inj P.G u u' k k' (hv.trans hv'.symm) this
      subst e1; subst e2
      have : jj = jj' := Fin.ext (hjj.symm.trans hjj')
      subst this; rfl
    have hgate : ∀ (u' : Fin P.m) (k : Fin P.d) (jj : Fin (8 * P.q)) (y : Word w),
        P.G.nbr u' k = v →
        (if P.distP (P.decD (([P.wA (u' * P.μ + jj * P.χ + i) ω, P.mA u',
            P.minA (P.G.nbr u' k)].map mem).getD 1 default))
          (P.decD (([P.wA (u' * P.μ + jj * P.χ + i) ω, P.mA u',
            P.minA (P.G.nbr u' k)].map mem).getD 2 default)) u' k jj j' = true
          then ([P.wA (u' * P.μ + jj * P.χ + i) ω, P.mA u',
            P.minA (P.G.nbr u' k)].map mem).headD default else y) =
        if P.distP (M u') (P.MinV M v) u' k jj j' then
          P.Wrec x (u' * P.μ + jj * P.χ + i) ω else y := by
      intro u' k jj y hv
      simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
        List.headD_cons]
      have hb : u' * P.μ + jj * P.χ + i < P.N := by
        have := P.blk_lt u'.2 (P.chunk_lt' jj.2 i.2); omega
      rw [hm u', hmin, hW _ _ hb ω.2]
      simp only [LP.decD, LP.encD, dec_enc]
      rw [hv]
    have hV : ∀ e : Fin P.m × Fin P.d × Fin (8 * P.q), P.G.nbr e.1 e.2.1 = v →
        P.distP (M e.1) (P.MinV M v) e.1 e.2.1 e.2.2 j' = true →
        P.Wrec x (e.1 * P.μ + e.2.2 * P.χ + i) ω = V := by
      intro e hv hd
      have hW' : W := ⟨e, hv, hd⟩
      simp only [V, dif_pos hW']
      obtain ⟨hv2, hd2⟩ := Classical.choose_spec hW'
      rw [huniq e (Classical.choose hW') hv hd hv2 hd2]
    rw [semL_cond2 P.F7 hrd mem _ W V]
    · by_cases hW' : W
      · rw [if_pos hW', dif_pos hW']; simp only [V, dif_pos hW']
      · rw [if_neg hW', dif_neg hW']
    · intro g hg ht
      obtain ⟨u', k, jj, j'', i', ω', rfl⟩ := (P.F7_mem g).1 hg
      obtain ⟨e1, e2, e3, e4⟩ := key u' k j'' i' ω' ht
      subst e2; subst e3; subst e4
      by_cases hf : P.distP (M u') (P.MinV M v) u' k jj j'' = true
      · left; intro y; dsimp only; rw [hgate u' k jj y e1, if_pos hf]
        exact hV ⟨u', k, jj⟩ e1 hf
      · right; intro y; dsimp only; rw [hgate u' k jj y e1, if_neg hf]
    · intro hW'
      obtain ⟨⟨u, k, jj⟩, hv, hd⟩ := hW'
      refine ⟨_, (P.F7_mem _).2 ⟨u, k, jj, j', i, ω, rfl⟩, ?_, fun y => ?_⟩
      · simp only; rw [hv]
      · dsimp only; rw [hgate u k jj y hv, if_pos hd]; exact hV ⟨u, k, jj⟩ hv hd
    · intro hW' g hg ht y
      obtain ⟨u', k, jj, j'', i', ω', rfl⟩ := (P.F7_mem g).1 hg
      obtain ⟨e1, e2, e3, e4⟩ := key u' k j'' i' ω' ht
      subst e2; subst e3; subst e4
      have hf : ¬ P.distP (M u') (P.MinV M v) u' k jj j'' = true :=
        fun hf => hW' ⟨⟨u', k, jj⟩, e1, hf⟩
      dsimp only; rw [hgate u' k jj y e1, if_neg hf]
  · intro a ha
    apply semL_frame
    intro g hg ht
    have := P.F7_tgt g hg; omega

end LP

end

end OptCompactLib

/-! Assembly of the large-input loose compaction circuit. -/

namespace OptCompactLib

open OblivCircuit OptCompact

noncomputable section

variable {w : ℕ} (P : LP w)

namespace LP

theorem prog_ok : ∀ g ∈ P.prog, g.ok := by
  intro g hg
  simp only [prog, List.mem_append] at hg
  rcases hg with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact P.F0_ok g h
  · exact P.F1_ok g h
  · exact P.F2_ok g h
  · exact (P.F3_ok g h)
  · exact P.F4_ok g h
  · simp only [F5, List.mem_flatMap, List.mem_range] at h
    obtain ⟨_, _, h⟩ := h
    simp only [roundPh, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact P.phA_ok g h
    · exact P.phB_ok g h
    · exact P.phC1_ok g h
    · exact P.phC2_ok g h
  · exact P.F6_ok g h
  · exact P.F7_ok g h

theorem costL_le (gs : List (GS w)) (C : ℕ) (h : ∀ g ∈ gs, g.rds.length + 1 ≤ C) :
    costL gs ≤ gs.length * C := by
  induction gs with
  | nil => simp [costL]
  | cons g gs ih =>
    simp only [costL, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := h g List.mem_cons_self
    have := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    rw [Nat.succ_mul]; omega

/-- Explicit cost of the circuit. -/
def costB : ℕ :=
  P.N * (P.s * 2) + (P.n + 1) / 2 * (P.s * 1) + P.m * (P.μ * 2) + P.m * (P.μ * (P.d * (P.s * 3))) +
    (P.m * 2 + P.m * 1) + P.R * (P.m * (P.d * 2) + P.m * (P.d * 2) + P.m * 3 + P.m * 2) +
    P.m * (P.d * 2) + P.m * (P.d * (8 * P.q * (P.q * (P.χ * (P.s * 4)))))

theorem cost_prog : costL P.prog ≤ P.costB := by
  have hF0 : costL P.F0 ≤ P.N * (P.s * 2) := by
    unfold F0
    refine (costL_flatMap _ _ (P.s * 2) (fun i _ => ?_)).trans (by simp)
    refine (costL_le _ 2 ?_).trans (by simp)
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg
    split_ifs <;> simp
  have hF1 : costL P.F1 ≤ (P.n + 1) / 2 * (P.s * 1) := by
    unfold F1
    refine (costL_flatMap _ _ (P.s * 1) (fun i _ => ?_)).trans (by simp)
    refine (costL_le _ 1 ?_).trans (by simp)
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
  have hF2 : costL P.F2 ≤ P.m * (P.μ * 2) := by
    unfold F2
    refine (costL_flatMap _ _ (P.μ * 2) (fun i _ => ?_)).trans (by simp)
    refine (costL_le _ 2 ?_).trans (by simp)
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
  have hF3 : costL P.F3 ≤ P.m * (P.μ * (P.d * (P.s * 3))) := by
    unfold F3
    refine (costL_flatMap _ _ (P.μ * (P.d * (P.s * 3))) (fun u _ => ?_)).trans (by simp)
    refine (costL_flatMap _ _ (P.d * (P.s * 3)) (fun a _ => ?_)).trans (by simp)
    refine (costL_flatMap _ _ (P.s * 3) (fun k _ => ?_)).trans (by simp)
    refine (costL_le _ 3 ?_).trans (by simp)
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
  have hF4 : costL P.F4 ≤ P.m * 2 + P.m * 1 := by
    unfold F4; rw [costL_append]
    have h1 := costL_le ((List.finRange P.m).map fun (u : Fin P.m) =>
      (⟨P.inA u, [P.pA u], fun rs _ =>
        P.encB (decide (P.μ < 16 * cntB (P.decP (rs.headD default))))⟩ : GS w)) 2
      (by intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp)
    have h2 := costL_le ((List.finRange P.m).map fun (u : Fin P.m) =>
      (⟨P.mA u, [], fun _ _ => P.encD (fun _ => false)⟩ : GS w)) 1
      (by intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp)
    simp only [List.length_map, List.length_finRange] at h1 h2
    omega
  have hR : costL P.roundPh ≤ P.m * (P.d * 2) + P.m * (P.d * 2) + P.m * 3 + P.m * 2 := by
    unfold roundPh; rw [costL_append, costL_append, costL_append]
    have hA : costL P.phA ≤ P.m * (P.d * 2) := by
      unfold phA
      refine (costL_flatMap _ _ (P.d * 2) (fun u _ => ?_)).trans (by simp)
      refine (costL_le _ 2 ?_).trans (by simp)
      intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
    have hB : costL P.phB ≤ P.m * (P.d * 2) := by
      unfold phB
      refine (costL_flatMap _ _ (P.d * 2) (fun u _ => ?_)).trans (by simp)
      refine (costL_le _ 2 ?_).trans (by simp)
      intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
    have hC1 : costL P.phC1 ≤ P.m * 3 := by
      unfold phC1
      refine (costL_le _ 3 ?_).trans (by simp)
      intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
    have hC2 : costL P.phC2 ≤ P.m * 2 := by
      unfold phC2
      refine (costL_le _ 2 ?_).trans (by simp)
      intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
    omega
  have hF5 : costL P.F5 ≤ P.R * (P.m * (P.d * 2) + P.m * (P.d * 2) + P.m * 3 + P.m * 2) := by
    unfold F5
    refine (costL_flatMap _ _ (P.m * (P.d * 2) + P.m * (P.d * 2) + P.m * 3 + P.m * 2) (fun _ _ => hR)).trans (by simp)
  have hF6 : costL P.F6 ≤ P.m * (P.d * 2) := by
    unfold F6
    refine (costL_flatMap _ _ (P.d * 2) (fun u _ => ?_)).trans (by simp)
    refine (costL_le _ 2 ?_).trans (by simp)
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
  have hF7 : costL P.F7 ≤ P.m * (P.d * (8 * P.q * (P.q * (P.χ * (P.s * 4))))) := by
    unfold F7
    refine (costL_flatMap _ _ (P.d * (8 * P.q * (P.q * (P.χ * (P.s * 4))))) (fun u _ => ?_)).trans (by simp)
    refine (costL_flatMap _ _ (8 * P.q * (P.q * (P.χ * (P.s * 4)))) (fun k _ => ?_)).trans (by simp)
    refine (costL_flatMap _ _ (P.q * (P.χ * (P.s * 4))) (fun jj _ => ?_)).trans (by simp)
    refine (costL_flatMap _ _ (P.χ * (P.s * 4)) (fun j' _ => ?_)).trans (by simp)
    refine (costL_flatMap _ _ (P.s * 4) (fun i _ => ?_)).trans (by simp)
    refine (costL_le _ 4 ?_).trans (by simp)
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨j, -, rfl⟩ := hg; simp
  unfold prog
  simp only [costL_append]
  unfold costB
  omega

def outMem (x : Fin P.n → Rec w P.s) : ℕ → Word w := semL P.prog (loadRecs x)

def Mfin (x : Fin P.n → Rec w P.s) : Fin P.m → Fin P.d → Bool :=
  ((smStep P.G)^[P.R] (P.S x, fun _ _ => false)).2

theorem F3_frameO (mem : ℕ → Word w) (t ω : ℕ) (ht : P.m * P.ν ≤ t) (hω : ω < P.s) :
    semL P.F3 mem (P.oA t ω) = mem (P.oA t ω) := by
  apply semL_frame
  intro g hg he
  obtain ⟨u, a, k, j, rfl⟩ := (P.F3_mem g).1 hg
  obtain ⟨h1, -⟩ := P.oA_inj j.2 hω he
  have := lt_blk u.2 (P.slot_lt a k); omega

theorem F7_frameO (mem : ℕ → Word w) (t ω : ℕ) (ht : t < P.m * P.ν ∨ 2 * P.m * P.ν ≤ t)
    (hω : ω < P.s) : semL P.F7 mem (P.oA t ω) = mem (P.oA t ω) := by
  apply semL_frame
  intro g hg he
  obtain ⟨u, k, jj, j', i, ω', rfl⟩ := (P.F7_mem g).1 hg
  obtain ⟨h1, -⟩ := P.oA_inj ω'.2 hω he
  have := lt_blk (P.G.nbr u k).2 (P.chunk_lt j'.2 i.2)
  have : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  omega

theorem final_O (x : Fin P.n → Rec w P.s) :
    (∀ u σ ω, u < P.m → σ < P.ν → (hω : ω < P.s) →
      P.outMem x (P.oA (u * P.ν + σ) ω) =
        if h : (∃ a : Fin P.μ, ∃ k : Fin P.d, P.hallP (P.bm x u) a k = true ∧ P.slot a k = σ)
        then P.Wrec x (u * P.μ + Classical.choose h) ⟨ω, hω⟩ else P.dummy ω) ∧
    (∀ (v : Fin P.m) (j' : Fin P.q) (i : Fin P.χ) (ω : Fin P.s),
      P.outMem x (P.oA (P.m * P.ν + v * P.ν + j' * P.χ + i) ω) =
        if h : (∃ e : Fin P.m × Fin P.d × Fin (8 * P.q), P.G.nbr e.1 e.2.1 = v ∧
            P.distP (P.Mfin x e.1) (P.MinV (P.Mfin x) v) e.1 e.2.1 e.2.2 j' = true)
        then P.Wrec x ((Classical.choose h).1 * P.μ + (Classical.choose h).2.2 * P.χ + i) ω
        else P.dummy ω) ∧
    (∀ t ω, 2 * P.m * P.ν ≤ t → t < (P.n + 1) / 2 → ω < P.s → P.outMem x (P.oA t ω) = P.dummy ω) := by
  have hs := P.hs
  unfold outMem prog
  simp only [semL_append]
  set m0 := loadRecs x
  obtain ⟨A1, A2⟩ := P.F0_sem hs x m0 (fun i j hi hj => loadRecs_at hs x i j hi hj)
  set m1 := semL P.F0 m0
  obtain ⟨B1, B2⟩ := P.F1_sem m1
  set m2 := semL P.F1 m1
  have hz2 : ∀ a, P.base ≤ a → m2 a = Word.zero w := by
    intro a ha
    rw [B2 a (by have := P.s_n_le_base; omega), A2 a (Or.inr ha)]
    exact loadRecs_high hs x a (by have := P.s_n_le_base; omega)
  have hW2 : ∀ i j, i < P.N → (hj : j < P.s) → m2 (P.wA i j) = P.Wrec x i ⟨j, hj⟩ := by
    intro i j hi hj; rw [B2 _ (P.wA_lo i j)]; exact A1 i j hi hj
  obtain ⟨C1, C2⟩ := P.F2_sem x m2 (fun i hi => hW2 i 0 hi hs)
    (fun u hu => hz2 _ (by simp only [LP.pA]; omega))
  set m3 := semL P.F2 m2
  have hW3 : ∀ i j, i < P.N → (hj : j < P.s) → m3 (P.wA i j) = P.Wrec x i ⟨j, hj⟩ := by
    intro i j hi hj; rw [C2 _ (Or.inl (P.wA_hi i j hi hj))]; exact hW2 i j hi hj
  have hO3 : ∀ t ω, t < (P.n + 1) / 2 → ω < P.s → m3 (P.oA t ω) = P.dummy ω := by
    intro t ω ht hω
    rw [C2 _ (Or.inl (by have := P.oA_hi t ω (by omega) hω; have := P.s_n_le_base; omega))]
    exact B1 t ω ht hω
  have hz3 : ∀ a, P.base + P.m ≤ a → m3 a = Word.zero w := by
    intro a ha; rw [C2 _ (Or.inr ha)]; exact hz2 a (by omega)
  obtain ⟨D1, D2⟩ := P.F3_sem x m3 hW3 C1
  set m4 := semL P.F3 m3
  have hlo4 : ∀ a, P.s * P.n ≤ a → m4 a = m3 a := D2
  obtain ⟨E1, E2, E3⟩ := P.F4_sem x m4 (fun u hu => by
    rw [hlo4 _ (by simp only [LP.pA]; have := P.s_n_le_base; omega)]; exact C1 u hu)
  set m5 := semL P.F4 m4
  have hpos5 : ∀ u : Fin P.m, ∃ X, m5 (P.posA u) = P.encD X := by
    intro u
    refine ⟨dec P.hD (Word.zero w), ?_⟩
    rw [E3 _ (Or.inr (Or.inl (by simp only [LP.posA]; have := u.2; omega))),
      hlo4 _ (by simp only [LP.posA]; have := P.s_n_le_base; omega),
      hz3 _ (by simp only [LP.posA]; omega)]
    simp only [LP.encD]; rw [enc_dec_zero]
  have hreq5 : ∀ v : Fin P.m, ∃ Y, m5 (P.reqA v) = P.encD Y := by
    intro v
    refine ⟨dec P.hD (Word.zero w), ?_⟩
    rw [E3 _ (Or.inr (Or.inr (by simp only [LP.reqA]; omega))),
      hlo4 _ (by simp only [LP.reqA]; have := P.s_n_le_base; omega),
      hz3 _ (by simp only [LP.reqA]; omega)]
    simp only [LP.encD]; rw [enc_dec_zero]
  have hRI : P.RInv (P.S x) (fun _ _ => false) m5 := ⟨E1, E2, hpos5, hreq5⟩
  obtain ⟨F1', F2'⟩ := P.F5_sem _ _ m5 hRI P.R
  have hF5 : semL P.F5 m5 = (semL P.roundPh)^[P.R] m5 := LP.semL_iter _ _ _
  rw [show semL P.F5 m5 = (semL P.roundPh)^[P.R] m5 from hF5]
  set m6 := (semL P.roundPh)^[P.R] m5
  have hmin6 : ∀ v : Fin P.m, m6 (P.minA v) = Word.zero w := by
    intro v
    rw [F2' _ (Or.inr (by simp only [LP.minA]; omega)),
      E3 _ (Or.inr (Or.inr (by simp only [LP.minA]; omega))),
      hlo4 _ (by simp only [LP.minA]; have := P.s_n_le_base; omega),
      hz3 _ (by simp only [LP.minA]; omega)]
  obtain ⟨G1, G2⟩ := P.F6_sem (P.Mfin x) m6 F1'.hm hmin6
  set m7 := semL P.F6 m6
  have hlow : ∀ a, a < P.base → m7 a = m4 a := by
    intro a ha
    rw [G2 a (by omega), F2' a (Or.inl (by omega)), E3 a (Or.inl (by omega))]
  have hW7 : ∀ i j, i < P.N → (hj : j < P.s) → m7 (P.wA i j) = P.Wrec x i ⟨j, hj⟩ := by
    intro i j hi hj
    rw [hlow _ (P.wA_hi i j hi hj), hlo4 _ (P.wA_lo i j)]; exact hW3 i j hi hj
  have hm7 : ∀ u : Fin P.m, m7 (P.mA u) = P.encD (P.Mfin x u) := by
    intro u; rw [G2 _ (by simp only [LP.mA]; have := u.2; omega)]; exact F1'.hm u
  obtain ⟨H1, H2⟩ := P.F7_sem x (P.Mfin x) m7 hW7 hm7 G1
  have hoA : ∀ t ω, t < P.n → ω < P.s → P.oA t ω < P.base := by
    intro t ω ht hω; have := P.oA_hi t ω ht hω; have := P.s_n_le_base; omega
  have hn : 2 * P.m * P.ν ≤ (P.n + 1) / 2 := P.hO
  have hmν : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  refine ⟨fun u σ ω hu hσ hω => ?_, fun v j' i ω => ?_, fun t ω ht ht' hω => ?_⟩
  · have hlt : u * P.ν + σ < P.m * P.ν := lt_blk hu hσ
    have htn : u * P.ν + σ < P.n := P.oblk_lt u σ hu hσ
    rw [P.F7_frameO _ _ _ (Or.inl hlt) hω, hlow _ (hoA _ _ htn hω), D1 u σ ω hu hσ hω]
    split_ifs
    · rfl
    · exact hO3 _ _ (by omega) hω
  · have htn := P.dtgt_lt v.2 j'.2 i.2
    have hlt := lt_blk v.2 (P.chunk_lt j'.2 i.2)
    rw [H1 v j' i ω]
    split_ifs
    · rfl
    · rw [hlow _ (hoA _ _ htn ω.2)]
      exact (P.F3_frameO m3 _ _ (by omega) ω.2).trans (hO3 _ _ (by omega) ω.2)
  · have htn : t < P.n := by omega
    rw [P.F7_frameO _ _ _ (Or.inr ht) hω, hlow _ (hoA _ _ htn hω)]
    exact (P.F3_frameO m3 _ _ (by omega) hω).trans (hO3 _ _ ht' hω)

def pm (r : Rec w P.s) : Bool := P.mark (header P.hs r)

theorem pm_dummy (hm0 : P.mark P.h0 = false) : P.pm (fun j => P.dummy j) = false := by
  simp [pm, header, LP.dummy, hm0]

theorem Wrec_marked_lt (hm0 : P.mark P.h0 = false) (x : Fin P.n → Rec w P.s) (i : ℕ)
    (h : P.pm (P.Wrec x i) = true) : i < P.n := by
  by_contra hi
  unfold Wrec at h; rw [dif_neg hi, P.pm_dummy hm0] at h; exact absurd h (by simp)

theorem n_pos : 0 < P.n := by
  have h := P.hO
  have : 0 < 2 * P.m * (P.q * P.χ) := by have := P.hm; have := P.hq; have := P.hχ; positivity
  omega

theorem μ_pos : 0 < P.μ := by simp only [LP.μ]; have := P.hq; have := P.hχ; positivity

theorem S_card (hm0 : P.mark P.h0 = false) (x : Fin P.n → Rec w P.s)
    (hx : countMarked P.pm x * 2 ^ 38 ≤ P.n) :
    32 * (Finset.univ.filter fun u => P.S x u = true).card ≤ P.m := by
  classical
  set T := Finset.univ.filter fun u => P.S x u = true
  have hn := P.n_pos
  have hcW : (Finset.univ.filter fun i : Fin P.N => P.pm (P.Wrec x i) = true).card ≤
      countMarked P.pm x := by
    unfold countMarked
    apply Finset.card_le_card_of_injOn (fun i => (⟨i.val % P.n, Nat.mod_lt _ hn⟩ : Fin P.n))
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      have hlt := P.Wrec_marked_lt hm0 x i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      unfold Wrec at hi; rw [dif_pos hlt] at hi
      have : (⟨i.val % P.n, Nat.mod_lt _ hn⟩ : Fin P.n) = ⟨i, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [this]; exact hi
    · intro i hi i' hi' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
      have h1 := P.Wrec_marked_lt hm0 x i hi
      have h2 := P.Wrec_marked_lt hm0 x i' hi'
      simp only [Fin.mk.injEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
      exact Fin.ext h
  have hsum : ∑ u ∈ T, cntB (P.bm x u) ≤
      (Finset.univ.filter fun i : Fin P.N => P.pm (P.Wrec x i) = true).card := by
    have h1 : ∑ u ∈ T, cntB (P.bm x u) =
        (T.sigma fun u => Finset.univ.filter fun a => P.bm x u a = true).card := by
      rw [Finset.card_sigma]; rfl
    rw [h1]
    apply Finset.card_le_card_of_injOn
      (fun e => (⟨(e.1 : ℕ) * P.μ + e.2, P.blk_lt e.1.2 e.2.2⟩ : Fin P.N))
    · intro e he
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq] at he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact he.2
    · intro e _ e' _ h
      simp only [Fin.mk.injEq] at h
      obtain ⟨h1, h2⟩ := blk_inj e.2.2 e'.2.2 h
      obtain ⟨u, a⟩ := e; obtain ⟨u', a'⟩ := e'
      simp only at h1 h2
      have : u = u' := Fin.ext h1
      subst this
      have : a = a' := Fin.ext h2
      subst this; rfl
  have hTμ : T.card * P.μ ≤ 16 * ∑ u ∈ T, cntB (P.bm x u) := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro u hu
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, LP.S, decide_eq_true_eq] at hu
    omega
  have h512 : 32 * (T.card * P.μ) ≤ P.m * P.μ := by
    have : countMarked P.pm x * 512 ≤ countMarked P.pm x * 2 ^ 38 :=
      Nat.mul_le_mul_left _ (by norm_num)
    have := P.hN
    have : P.m * (8 * P.q * P.χ) = P.m * P.μ := rfl
    omega
  have := P.μ_pos
  have : 32 * T.card * P.μ ≤ P.m * P.μ := by rw [Nat.mul_assoc]; exact h512
  exact Nat.le_of_mul_le_mul_right this P.μ_pos

theorem dist_uniq (M : Fin P.m → Fin P.d → Bool) (v : Fin P.m) (j' : ℕ)
    (e e' : Fin P.m × Fin P.d × Fin (8 * P.q))
    (hv : P.G.nbr e.1 e.2.1 = v) (hd : P.distP (M e.1) (P.MinV M v) e.1 e.2.1 e.2.2 j' = true)
    (hv' : P.G.nbr e'.1 e'.2.1 = v) (hd' : P.distP (M e'.1) (P.MinV M v) e'.1 e'.2.1 e'.2.2 j' = true) :
    e = e' := by
  obtain ⟨u, k, jj⟩ := e
  obtain ⟨u', k', jj'⟩ := e'
  simp only [LP.distP, Bool.and_eq_true, decide_eq_true_eq] at hd hd' hv hv'
  obtain ⟨⟨hM, hjj⟩, hr⟩ := hd
  obtain ⟨⟨hM', hjj'⟩, hr'⟩ := hd'
  have hp : ∀ (u : Fin P.m) (k : Fin P.d), P.G.nbr u k = v → M u k = true →
      P.MinV M v (port P.G u k) = true := by
    intro u k hv hM; subst hv; simp only [MinV, inc_port]; exact hM
  have := rk_inj _ _ _ (hp u k hv hM) (hp u' k' hv' hM') (hr.trans hr'.symm)
  obtain ⟨e1, e2⟩ := port_inj P.G u u' k k' (hv.trans hv'.symm) this
  subst e1; subst e2
  have : jj = jj' := Fin.ext (hjj.symm.trans hjj')
  subst this; rfl

/-- `t` is an output slot receiving work record `i`. -/
def IsSrc (x : Fin P.n → Rec w P.s) (t i : ℕ) : Prop :=
  (∃ (u σ : ℕ) (a : Fin P.μ) (k : Fin P.d), u < P.m ∧ σ < P.ν ∧ t = u * P.ν + σ ∧
      P.hallP (P.bm x u) a k = true ∧ P.slot a k = σ ∧ i = u * P.μ + a) ∨
  (∃ (v : Fin P.m) (j' : Fin P.q) (i' : Fin P.χ) (e : Fin P.m × Fin P.d × Fin (8 * P.q)),
      t = P.m * P.ν + v * P.ν + j' * P.χ + i' ∧ P.G.nbr e.1 e.2.1 = v ∧
      P.distP (P.Mfin x e.1) (P.MinV (P.Mfin x) v) e.1 e.2.1 e.2.2 j' = true ∧
      i = e.1 * P.μ + e.2.2 * P.χ + i')

theorem hall_dense_false (x : Fin P.n → Rec w P.s) (u : ℕ) (hu : u < P.m) (a : Fin P.μ) (k : Fin P.d)
    (h : P.hallP (P.bm x u) a k = true) : P.S x ⟨u, hu⟩ = false := by
  simp only [hallP, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [LP.S, decide_eq_false_iff_not, not_lt]; exact h.1.1

theorem src_uniq (x : Fin P.n → Rec w P.s) (t i i' : ℕ) (h : P.IsSrc x t i) (h' : P.IsSrc x t i') :
    i = i' := by
  rcases h with ⟨u, σ, a, k, hu, hσ, rfl, ha, hs, rfl⟩ | ⟨v, j', i0, e, rfl, hv, hd, rfl⟩
  · rcases h' with ⟨u', σ', a', k', hu', hσ', ht, ha', hs', rfl⟩ | ⟨v, j', i0, e, ht, hv, hd, rfl⟩
    · obtain ⟨e1, e2⟩ := blk_inj hσ hσ' ht
      subst e1; subst e2
      rw [P.hall_uniq _ a a' k k' ha ha' (hs.trans hs'.symm)]
    · have := lt_blk hu hσ; omega
  · rcases h' with ⟨u', σ', a', k', hu', hσ', ht, ha', hs', rfl⟩ | ⟨v', j'', i1, e', ht, hv', hd', rfl⟩
    · have := lt_blk hu' hσ'; omega
    · obtain ⟨e1, e2, e3⟩ := P.dtgt_inj j'.2 j''.2 i0.2 i1.2 ht
      have ev : v = v' := Fin.ext e1
      have ej : j' = j'' := Fin.ext e2
      have ei : i0 = i1 := Fin.ext e3
      subst ev; subst ej; subst ei
      rw [P.dist_uniq _ v _ e e' hv hd hv' hd']

theorem dist_dec (x : Fin P.n → Rec w P.s) (e : Fin P.m × Fin P.d × Fin (8 * P.q)) (v : Fin P.m)
    (j' : ℕ) (hd : P.distP (P.Mfin x e.1) (P.MinV (P.Mfin x) v) e.1 e.2.1 e.2.2 j' = true) :
    P.Mfin x e.1 e.2.1 = true ∧ rk (P.Mfin x e.1) e.2.1 = e.2.2 ∧
      rk (P.MinV (P.Mfin x) v) (port P.G e.1 e.2.1) = j' := by
  simp only [LP.distP, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨hd.1.1, hd.1.2, hd.2⟩

theorem src_inj (x : Fin P.n → Rec w P.s)
    (hM0 : ∀ u, P.S x u = false → P.Mfin x u = fun _ => false)
    (t t' i : ℕ) (h : P.IsSrc x t i) (h' : P.IsSrc x t' i) : t = t' := by
  have mixed : ∀ (u : ℕ) (hu : u < P.m) (a : Fin P.μ) (k : Fin P.d)
      (e : Fin P.m × Fin P.d × Fin (8 * P.q)) (v : Fin P.m) (j' : ℕ) (i0 : Fin P.χ),
      P.hallP (P.bm x u) a k = true → P.G.nbr e.1 e.2.1 = v →
      P.distP (P.Mfin x e.1) (P.MinV (P.Mfin x) v) e.1 e.2.1 e.2.2 j' = true →
      u * P.μ + a = e.1 * P.μ + e.2.2 * P.χ + i0 → False := by
    intro u hu a k e v j' i0 ha hv hd hi
    have hb : e.2.2 * P.χ + i0 < P.μ := P.chunk_lt' e.2.2.2 i0.2
    have hi' : u * P.μ + a = e.1 * P.μ + (e.2.2 * P.χ + i0) := by rw [hi]; ring
    obtain ⟨e1, -⟩ := blk_inj a.2 hb hi'
    have hS := P.hall_dense_false x u hu a k ha
    have heq : (⟨u, hu⟩ : Fin P.m) = e.1 := Fin.ext e1
    have hM := hM0 _ hS
    have := (P.dist_dec x e v j' hd).1
    rw [← heq, hM] at this
    exact absurd this (by simp)
  rcases h with ⟨u, σ, a, k, hu, hσ, rfl, ha, hs, rfl⟩ | ⟨v, j', i0, e, rfl, hv, hd, hi⟩
  · rcases h' with ⟨u', σ', a', k', hu', hσ', rfl, ha', hs', hi⟩ | ⟨v, j', i0, e, rfl, hv, hd, hi⟩
    · obtain ⟨e1, e2⟩ := blk_inj a.2 a'.2 hi
      subst e1
      have : a = a' := Fin.ext e2
      subst this
      have hk : k = k' := by
        simp only [hallP, Bool.and_eq_true, decide_eq_true_eq] at ha ha'
        exact ha.2.symm.trans ha'.2
      subst hk; rw [← hs, ← hs']
    · exact (mixed u hu a k e v j' i0 ha hv hd hi).elim
  · rcases h' with ⟨u', σ', a', k', hu', hσ', rfl, ha', hs', hi'⟩ | ⟨v', j'', i1, e', rfl, hv', hd', hi'⟩
    · exact (mixed u' hu' a' k' e v j' i0 ha' hv hd (hi'.symm.trans hi)).elim
    · have hb : e.2.2 * P.χ + i0 < P.μ := P.chunk_lt' e.2.2.2 i0.2
      have hb' : e'.2.2 * P.χ + i1 < P.μ := P.chunk_lt' e'.2.2.2 i1.2
      have hii : e.1 * P.μ + (e.2.2 * P.χ + i0) = e'.1 * P.μ + (e'.2.2 * P.χ + i1) := by
        have := hi.symm.trans hi'; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact this
      obtain ⟨e1, e2⟩ := blk_inj hb hb' hii
      obtain ⟨e3, e4⟩ := blk_inj i0.2 i1.2 e2
      obtain ⟨u, k, jj⟩ := e
      obtain ⟨u', k', jj'⟩ := e'
      simp only at e1 e3 e4 hv hv' hd hd'
      have hu : u = u' := Fin.ext e1
      subst hu
      have hjj : jj = jj' := Fin.ext e3
      subst hjj
      have hi0 : i0 = i1 := Fin.ext e4
      subst hi0
      obtain ⟨hM, hr, hj⟩ := P.dist_dec x ⟨u, k, jj⟩ v j' hd
      obtain ⟨hM', hr', hj'⟩ := P.dist_dec x ⟨u, k', jj⟩ v' j'' hd'
      simp only at hM hr hj hM' hr' hj'
      have hk : k = k' := rk_inj _ _ _ hM hM' (hr.trans hr'.symm)
      subst hk
      have hvv : v = v' := hv.symm.trans hv'
      subst hvv
      have : j' = j'' := Fin.ext (hj.symm.trans hj')
      subst this; rfl

theorem readRecs_oA (mem : ℕ → Word w) (t : Fin ((P.n + 1) / 2)) :
    readRecs w P.s ((P.n + 1) / 2) 0 mem t = fun ω : Fin P.s => mem (P.oA t ω) := by
  funext ω; simp [readRecs, LP.oA]

theorem y_src (x : Fin P.n → Rec w P.s) (t : Fin ((P.n + 1) / 2)) (i : ℕ) (h : P.IsSrc x t i) :
    readRecs w P.s ((P.n + 1) / 2) 0 (P.outMem x) t = P.Wrec x i := by
  classical
  obtain ⟨O1, O2, -⟩ := P.final_O x
  rw [P.readRecs_oA]
  funext ω
  rcases h with ⟨u, σ, a, k, hu, hσ, ht, ha, hs, rfl⟩ | ⟨v, j', i0, e, ht, hv, hd, rfl⟩
  · rw [ht, O1 u σ ω hu hσ ω.2]
    have hex : ∃ a : Fin P.μ, ∃ k : Fin P.d, P.hallP (P.bm x u) a k = true ∧ P.slot a k = σ :=
      ⟨a, k, ha, hs⟩
    rw [dif_pos hex]
    obtain ⟨k', hk', hs'⟩ := Classical.choose_spec hex
    rw [P.hall_uniq _ _ a k' k hk' ha (hs'.trans hs.symm)]
  · rw [ht, O2 v j' i0 ω]
    have hex : ∃ e : Fin P.m × Fin P.d × Fin (8 * P.q), P.G.nbr e.1 e.2.1 = v ∧
        P.distP (P.Mfin x e.1) (P.MinV (P.Mfin x) v) e.1 e.2.1 e.2.2 j' = true := ⟨e, hv, hd⟩
    rw [dif_pos hex]
    obtain ⟨hv', hd'⟩ := Classical.choose_spec hex
    rw [P.dist_uniq _ v _ _ e hv' hd' hv hd]

theorem y_dummy (x : Fin P.n → Rec w P.s) (t : Fin ((P.n + 1) / 2)) (h : ¬ ∃ i, P.IsSrc x t i) :
    readRecs w P.s ((P.n + 1) / 2) 0 (P.outMem x) t = fun j : Fin P.s => P.dummy j := by
  classical
  obtain ⟨O1, O2, O3⟩ := P.final_O x
  rw [P.readRecs_oA]
  funext ω
  have hν : 0 < P.ν := Nat.mul_pos P.hq P.hχ
  have hmν : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  by_cases h1 : t.val < P.m * P.ν
  · have hu : t.val / P.ν < P.m := by rw [Nat.div_lt_iff_lt_mul hν]; exact h1
    have hσ : t.val % P.ν < P.ν := Nat.mod_lt _ hν
    have ht : t.val = t.val / P.ν * P.ν + t.val % P.ν := (Nat.div_add_mod' _ _).symm
    rw [ht, O1 _ _ ω hu hσ ω.2, dif_neg]
    rintro ⟨a, k, ha, hs⟩
    exact h ⟨_, Or.inl ⟨_, _, a, k, hu, hσ, ht, ha, hs, rfl⟩⟩
  · by_cases h2 : t.val < 2 * P.m * P.ν
    · set r := t.val - P.m * P.ν
      have hr : r < P.m * P.ν := by omega
      have hv : r / P.ν < P.m := by rw [Nat.div_lt_iff_lt_mul hν]; exact hr
      have hσ : r % P.ν < P.ν := Nat.mod_lt _ hν
      have hχ := P.hχ
      have hj : r % P.ν / P.χ < P.q := by
        rw [Nat.div_lt_iff_lt_mul hχ]; exact hσ
      have hi : r % P.ν % P.χ < P.χ := Nat.mod_lt _ hχ
      have ht : t.val = P.m * P.ν + (⟨r / P.ν, hv⟩ : Fin P.m) * P.ν +
          (⟨r % P.ν / P.χ, hj⟩ : Fin P.q) * P.χ + (⟨r % P.ν % P.χ, hi⟩ : Fin P.χ) := by
        simp only
        have e1 := Nat.div_add_mod' r P.ν
        have e2 := Nat.div_add_mod' (r % P.ν) P.χ
        omega
      rw [ht, O2, dif_neg]
      rintro ⟨e, he, hd⟩
      exact h ⟨_, Or.inr ⟨_, _, _, e, ht, he, hd, rfl⟩⟩
    · exact O3 t ω (by omega) t.2 ω.2

theorem src_surj (x : Fin P.n → Rec w P.s)
    (hA : ∀ u, P.S x u = true → 8 * P.q ≤ cntB (P.Mfin x u))
    (hC : ∀ v, Mdeg P.G (P.Mfin x) v ≤ P.q)
    (i : ℕ) (hi : i < P.N) (hmk : P.pm (P.Wrec x i) = true) :
    ∃ t, t < 2 * P.m * P.ν ∧ P.IsSrc x t i := by
  classical
  have hμ := P.μ_pos
  have hu : i / P.μ < P.m := by rw [Nat.div_lt_iff_lt_mul hμ]; exact hi
  set u := i / P.μ
  set a : Fin P.μ := ⟨i % P.μ, Nat.mod_lt _ hμ⟩
  have hia : i = u * P.μ + a := (Nat.div_add_mod' i P.μ).symm
  have hba : P.bm x u a = true := by
    simp only [LP.bm, LP.hdr]; rw [← hia]; exact hmk
  have hmν : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  by_cases hS : P.S x ⟨u, hu⟩ = true
  · have hcnt := hA _ hS
    have hχ := P.hχ
    have hjj : (a : ℕ) / P.χ < 8 * P.q := by
      rw [Nat.div_lt_iff_lt_mul hχ]; have := a.2; simp only [LP.μ] at this; exact this
    obtain ⟨k, hMk, hrk⟩ := rk_surj (P.Mfin x ⟨u, hu⟩) ((a : ℕ) / P.χ) (by omega)
    set v := P.G.nbr ⟨u, hu⟩ k
    have hmin : P.MinV (P.Mfin x) v (port P.G ⟨u, hu⟩ k) = true := by
      simp only [MinV, v, inc_port]; exact hMk
    have hj' := lt_of_lt_of_le (rk_lt _ _ hmin) (hC v)
    set j' := rk (P.MinV (P.Mfin x) v) (port P.G ⟨u, hu⟩ k)
    have hi0 : (a : ℕ) % P.χ < P.χ := Nat.mod_lt _ hχ
    refine ⟨P.m * P.ν + v * P.ν + j' * P.χ + (a : ℕ) % P.χ, ?_, Or.inr ⟨v, ⟨j', hj'⟩,
      ⟨(a : ℕ) % P.χ, hi0⟩, (⟨u, hu⟩, k, ⟨(a : ℕ) / P.χ, hjj⟩), rfl, rfl, ?_, ?_⟩⟩
    · have := lt_blk v.2 (P.chunk_lt hj' hi0); omega
    · simp only [LP.distP, hMk, hrk, Bool.and_eq_true, decide_eq_true_eq, and_self, j']
    · simp only
      have := Nat.div_add_mod' (a : ℕ) P.χ
      rw [hia]; omega
  · have hf : 16 * cntB (P.bm x u) ≤ P.μ := by
      simp only [LP.S, decide_eq_true_eq, not_lt] at hS; exact hS
    set k := P.hallφ (P.bm x u) a
    have hP : P.hallP (P.bm x u) a k = true := by
      simp [hallP, hf, hba, k]
    refine ⟨u * P.ν + P.slot a k, ?_, Or.inl ⟨u, P.slot a k, a, k, hu, P.slot_lt a k, rfl, hP, rfl, hia⟩⟩
    have := lt_blk hu (P.slot_lt a k); omega

theorem core (x : Fin P.n → Rec w P.s) (hm0 : P.mark P.h0 = false)
    (hx : countMarked P.pm x * 2 ^ 38 ≤ P.n) :
    IsLooseCompaction P.pm x (readRecs w P.s ((P.n + 1) / 2) 0 (P.outMem x)) := by
  classical
  have hS32 := P.S_card hm0 x hx
  have hSR : (Finset.univ.filter fun u => P.S x u = true).card < 2 ^ P.R := by
    have := P.hm
    exact lt_of_lt_of_le (by omega) P.hRm
  obtain ⟨hA, hB, hC⟩ := sm_final P.G P.hq P.hGm P.hε0 P.hε (P.S x) hS32 P.R hSR
  have hNpos : 0 < P.N := Nat.mul_pos P.hm P.μ_pos
  set y := readRecs w P.s ((P.n + 1) / 2) 0 (P.outMem x)
  let Wf : Fin P.N → Rec w P.s := fun i => P.Wrec x i
  let src : Fin ((P.n + 1) / 2) → Fin P.N := fun t =>
    if h : ∃ i : Fin P.N, P.IsSrc x t i then Classical.choose h else ⟨0, hNpos⟩
  have hO := P.hO
  have hmν : 2 * P.m * (P.q * P.χ) = 2 * (P.m * P.ν) := by simp only [LP.ν]; ring
  have hmν2 : 2 * P.m * P.ν = 2 * (P.m * P.ν) := by ring
  -- marked outputs have a source
  have hsrcex : ∀ t, P.pm (y t) = true → ∃ i : Fin P.N, P.IsSrc x t i := by
    intro t ht
    by_contra hne
    have hne' : ¬ ∃ i, P.IsSrc x t i := by
      rintro ⟨i, hi⟩
      apply hne
      have hlt : i < P.N := by
        rcases hi with ⟨u, σ, a, k, hu, -, -, -, -, rfl⟩ | ⟨v, j', i0, e, -, -, -, rfl⟩
        · exact P.blk_lt hu a.2
        · have := P.blk_lt e.1.2 (P.chunk_lt' e.2.2.2 i0.2); omega
      exact ⟨⟨i, hlt⟩, hi⟩
    rw [show y t = _ from P.y_dummy x t hne', P.pm_dummy hm0] at ht
    exact absurd ht (by simp)
  have hsrc_spec : ∀ t, P.pm (y t) = true → P.IsSrc x t (src t) := by
    intro t ht
    have h := hsrcex t ht
    simp only [src, dif_pos h]
    exact Classical.choose_spec h
  have step1 : IsLooseCompaction P.pm Wf y := by
    apply loose_of_inj P.pm Wf y src
    · intro t ht; exact P.y_src x t _ (hsrc_spec t ht)
    · intro t t' ht ht' he
      have h1 := hsrc_spec t ht
      have h2 := hsrc_spec t' ht'
      rw [he] at h1
      exact Fin.ext (P.src_inj x hB _ _ _ h1 h2)
    · intro i hi
      obtain ⟨t, htlt, hts⟩ := P.src_surj x hA hC i i.2 hi
      have htn : t < (P.n + 1) / 2 := by omega
      refine ⟨⟨t, htn⟩, ?_, ?_⟩
      · rw [show y ⟨t, htn⟩ = _ from P.y_src x ⟨t, htn⟩ i hts]; exact hi
      · have h := hsrc_spec ⟨t, htn⟩ (by rw [show y ⟨t, htn⟩ = _ from P.y_src x ⟨t, htn⟩ i hts]; exact hi)
        exact Fin.ext (P.src_uniq x t _ _ h hts)
  have hn := P.n_pos
  have step2 : IsLooseCompaction P.pm x Wf := by
    apply loose_of_inj P.pm x Wf (fun i => ⟨i.val % P.n, Nat.mod_lt _ hn⟩)
    · intro i hi
      have hlt := P.Wrec_marked_lt hm0 x i hi
      simp only [Wf, LP.Wrec, dif_pos hlt]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
    · intro i i' hi hi' he
      have h1 := P.Wrec_marked_lt hm0 x i hi
      have h2 := P.Wrec_marked_lt hm0 x i' hi'
      simp only [Fin.mk.injEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at he
      exact Fin.ext he
    · intro i hi
      have hiN : i.val < P.N := lt_of_lt_of_le i.2 P.hN
      refine ⟨⟨i, hiN⟩, ?_, ?_⟩
      · simp only [Wf, LP.Wrec, dif_pos i.2]; exact hi
      · exact Fin.ext (Nat.mod_eq_of_lt i.2)
  unfold IsLooseCompaction at step1 step2 ⊢
  rw [step1, step2]

end LP

end

end OptCompactLib

/-! Bipartite expanders (Theorem 5.2) from Girving's MGG graphs. -/

namespace OptCompactLib

open OptCompact Finset

section Typed

variable {V P : Type} [Fintype V] [Fintype P] [DecidableEq V]

/-- Typed edge count. -/
def edgesT (nbr : V → P → V) (S T : Finset V) : ℕ :=
  (univ.filter fun x : V × P => x.1 ∈ S ∧ nbr x.1 x.2 ∈ T).card

/-- Typed mixing property. -/
def MixingT (nbr : V → P → V) (ε : ℝ) : Prop :=
  ∀ S T : Finset V, |(edgesT nbr S T : ℝ) - (Fintype.card P : ℝ) * S.card * T.card /
    Fintype.card V| ≤ ε * Fintype.card P * Real.sqrt (S.card * T.card)

/-- Transfer a typed regular mixing graph to a `BipGraph`. -/
theorem bip_of_typed {n d : ℕ} (eV : V ≃ Fin n) (eP : P ≃ Fin d) (nbr : V → P → V)
    (hreg : ∀ v, (univ.filter fun x : V × P => nbr x.1 x.2 = v).card = d) {ε : ℝ}
    (hmix : MixingT nbr ε) : ∃ G : BipGraph n d, G.Mixing ε := by
  have hcV : Fintype.card V = n := by simpa using Fintype.card_congr eV
  have hcP : Fintype.card P = d := by simpa using Fintype.card_congr eP
  let e2 : V × P ≃ Fin n × Fin d := eV.prodCongr eP
  have hregG : ∀ v : Fin n, (univ.filter fun e : Fin n × Fin d =>
      eV (nbr (eV.symm e.1) (eP.symm e.2)) = v).card = d := by
    intro v
    refine Eq.trans ?_ (hreg (eV.symm v))
    apply Finset.card_bij (fun x _ => e2.symm x)
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simp [e2, ← hx]
    · intro a _ b _ h; exact e2.symm.injective h
    · intro y hy; refine ⟨e2 y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      simp [e2, hy]
  refine ⟨⟨fun u i => eV (nbr (eV.symm u) (eP.symm i)), hregG⟩, ?_⟩
  intro S T
  have hE : BipGraph.edges ⟨fun u i => eV (nbr (eV.symm u) (eP.symm i)), hregG⟩ S T =
      edgesT nbr (S.map eV.symm.toEmbedding) (T.map eV.symm.toEmbedding) := by
    unfold BipGraph.edges edgesT
    apply Finset.card_bij (fun x _ => e2.symm x)
    · intro x hx; simp only [mem_filter, mem_univ, true_and, mem_map_equiv] at hx ⊢
      simp [e2]; simpa using hx
    · intro a _ b _ h; exact e2.symm.injective h
    · intro y hy; refine ⟨e2 y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv] at hy ⊢
      simpa [e2] using hy
  have := hmix (S.map eV.symm.toEmbedding) (T.map eV.symm.toEmbedding)
  simp only [card_map, hcV, hcP] at this
  rw [hE]; exact this

end Typed

/-! ### Complete bipartite multigraph -/

theorem complete_mixing (N q : ℕ) (hN : 0 < N) :
    MixingT (V := Fin N) (P := Fin N × Fin q) (fun _ p => p.1) 0 := by
  intro S T
  have hE : edgesT (V := Fin N) (P := Fin N × Fin q) (fun _ p => p.1) S T = S.card * (T.card * q) := by
    unfold edgesT
    have : (univ.filter fun x : Fin N × (Fin N × Fin q) => x.1 ∈ S ∧ x.2.1 ∈ T) =
        S ×ˢ (T ×ˢ univ) := by ext x; simp
    rw [this]; simp [card_product]
  rw [hE]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  rw [show (N : ℝ) * q * S.card * T.card / N = S.card * (T.card * q) by field_simp]
  simp

/-! ### Blow-up of a regular graph -/

section Blowup

variable {N D : ℕ} (H : RegularGraph N D) (r t : ℕ)

/-- Vertex `(u,b)`, port `(i,c,e)` goes to `(nbr u i, c)`. -/
def blowNbr : Fin N × Fin r → Fin D × Fin r × Fin t → Fin N × Fin r :=
  fun x p => (H.neighbor x.1 p.1, p.2.1)

theorem blow_regular (v : Fin N × Fin r) :
    (univ.filter fun x : (Fin N × Fin r) × (Fin D × Fin r × Fin t) =>
      blowNbr H r t x.1 x.2 = v).card = D * r * t := by
  have hf := H.neighbor_fiber_card v.1
  have hc : D * r * t = (((univ ×ˢ univ).filter fun vp : Fin N × Fin D =>
      H.neighbor vp.1 vp.2 = v.1) ×ˢ (univ : Finset (Fin r × Fin t))).card := by
    rw [card_product, hf]; simp [Nat.mul_assoc]
  rw [hc]; symm
  apply Finset.card_bij (fun y _ => ((y.1.1, y.2.1), (y.1.2, v.2, y.2.2)))
  · rintro ⟨⟨u, i⟩, ⟨b, e⟩⟩ hy
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hy
    simp only [mem_filter, mem_univ, true_and]
    show (H.neighbor u i, v.2) = v
    exact Prod.ext hy rfl
  · rintro ⟨⟨u, i⟩, ⟨b, e⟩⟩ _ ⟨⟨u', i'⟩, ⟨b', e'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, -, rfl⟩ := h; rfl
  · rintro ⟨⟨u, b⟩, ⟨i, c, e⟩⟩ hx
    simp only [mem_filter, mem_univ, true_and, blowNbr, Prod.ext_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨((u, i), (b, e)), ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, and_true]; exact h1
    · subst h2; rfl

/-- Edge count of the blow-up in terms of slices. -/
theorem blow_edges (S T : Finset (Fin N × Fin r)) :
    (edgesT (blowNbr H r t) S T : ℝ) =
      t * ∑ b : Fin r, ∑ c : Fin r,
        ((∑ v ∈ univ.filter (fun u => (u, b) ∈ S),
          (univ.filter fun i : Fin D => H.neighbor v i ∈ univ.filter (fun u => (u, c) ∈ T)).card
          : ℕ) : ℝ) := by
  unfold edgesT blowNbr
  rw [card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  -- LHS: ∑ u ∑ b ∑ i ∑ c ∑ e [(u,b)∈S ∧ (nbr u i, c) ∈ T]
  have h1 : ∀ (u : Fin N) (b : Fin r) (i : Fin D) (c : Fin r),
      (∑ _e : Fin t, if (u, b) ∈ S ∧ (H.neighbor u i, c) ∈ T then (1 : ℝ) else 0) =
        t * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) := by
    intro u b i c; rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; split_ifs <;> simp_all
  simp only [h1]
  have h2 : ∀ (b c : Fin r), (∑ v ∈ univ.filter (fun u => (u, b) ∈ S),
      ((univ.filter fun i : Fin D => H.neighbor v i ∈ univ.filter (fun u => (u, c) ∈ T)).card
        : ℝ)) = ∑ u : Fin N, ∑ i : Fin D,
          ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) := by
    intro b c
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u _
    split_ifs with hu
    · rw [card_filter]; push_cast; apply Finset.sum_congr rfl; intro i _; simp
    · simp
  simp only [h2]
  calc ∑ u : Fin N, ∑ b : Fin r, ∑ i : Fin D, ∑ c : Fin r,
        (t : ℝ) * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0))
      = ∑ b : Fin r, ∑ u : Fin N, ∑ i : Fin D, ∑ c : Fin r,
        (t : ℝ) * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) :=
        Finset.sum_comm
    _ = ∑ b : Fin r, ∑ c : Fin r, ∑ u : Fin N, ∑ i : Fin D,
        (t : ℝ) * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) := by
        apply Finset.sum_congr rfl; intro b _
        exact (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]

end Blowup

theorem sqrt_sum_le (r : ℕ) (a : Fin r → ℝ) (ha : ∀ b, 0 ≤ a b) :
    ∑ b, Real.sqrt (a b) ≤ Real.sqrt (r * ∑ b, a b) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin r))) (f := fun b => Real.sqrt (a b))
  simp only [card_univ, Fintype.card_fin] at this
  calc (∑ b, Real.sqrt (a b)) ^ 2 ≤ r * ∑ b, Real.sqrt (a b) ^ 2 := by exact_mod_cast this
    _ = r * ∑ b, a b := by congr 1; apply Finset.sum_congr rfl; intro b _; rw [Real.sq_sqrt (ha b)]

theorem sqrt_rr (r A B : ℝ) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (r * A) * Real.sqrt (r * B) = r * Real.sqrt (A * B) := by
  rw [← Real.sqrt_mul (mul_nonneg hr hA), show r * A * (r * B) = r ^ 2 * (A * B) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

set_option maxHeartbeats 1000000 in
theorem blow_mixing {N D : ℕ} (H : RegularGraph N D) (r t : ℕ) (hD : 0 < D) {ε : ℝ}
    (hε : spectralGap H ≤ ε) : MixingT (blowNbr H r t) ε := by
  intro S T
  set Sb : Fin r → Finset (Fin N) := fun b => univ.filter (fun u => (u, b) ∈ S)
  set Tc : Fin r → Finset (Fin N) := fun c => univ.filter (fun u => (u, c) ∈ T)
  set X : Fin r → Fin r → ℝ := fun b c => ((∑ v ∈ Sb b,
      (univ.filter fun i : Fin D => H.neighbor v i ∈ Tc c).card : ℕ) : ℝ)
  have hcardS : (S.card : ℝ) = ∑ b, ((Sb b).card : ℝ) := by
    have : S.card = ∑ b, (Sb b).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun x _ => (⟨x.2, x.1⟩ : Σ _ : Fin r, Fin N))
      · intro x hx; simp [Sb, hx]
      · intro a _ b _ h; simp only [Sigma.mk.inj_iff] at h; ext <;> simp_all
      · intro y hy; refine ⟨(y.2, y.1), ?_, rfl⟩; simp [Sb] at hy; exact hy
    exact_mod_cast this
  have hcardT : (T.card : ℝ) = ∑ c, ((Tc c).card : ℝ) := by
    have : T.card = ∑ c, (Tc c).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun x _ => (⟨x.2, x.1⟩ : Σ _ : Fin r, Fin N))
      · intro x hx; simp [Tc, hx]
      · intro a _ b _ h; simp only [Sigma.mk.inj_iff] at h; ext <;> simp_all
      · intro y hy; refine ⟨(y.2, y.1), ?_, rfl⟩; simp [Tc] at hy; exact hy
    exact_mod_cast this
  have hE := blow_edges H r t S T
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hEML : ∀ b c, |X b c - D * (Sb b).card * (Tc c).card / N| ≤
      ε * D * Real.sqrt ((Sb b).card * (Tc c).card) := by
    intro b c
    have h := expander_mixing_lemma H (Sb b) (Tc c)
    have h' : |X b c / D - (Sb b).card * (Tc c).card / N| ≤
        ε * Real.sqrt ((Sb b).card * (Tc c).card) :=
      h.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))
    have : X b c - D * (Sb b).card * (Tc c).card / N =
        D * (X b c / D - (Sb b).card * (Tc c).card / N) := by field_simp
    rw [this, abs_mul, abs_of_pos hD']
    calc D * |X b c / D - _| ≤ D * (ε * Real.sqrt ((Sb b).card * (Tc c).card)) :=
          mul_le_mul_of_nonneg_left h' hD'.le
      _ = _ := by ring
  have hε0 : 0 ≤ ε := (spectralGap_nonneg H).trans hε
  have hE' : (edgesT (blowNbr H r t) S T : ℝ) = t * ∑ b, ∑ c, X b c := by rw [hE]
  rw [show Fintype.card (Fin D × Fin r × Fin t) = D * r * t by simp [Nat.mul_assoc],
    show Fintype.card (Fin N × Fin r) = N * r by simp]
  rw [hE', hcardS, hcardT]
  push_cast
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hS : ∑ b, ∑ c, ((D : ℝ) * (Sb b).card * (Tc c).card / N) =
      D / N * ((∑ b, ((Sb b).card : ℝ)) * ∑ c, ((Tc c).card : ℝ)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    ring
  have hdecomp : (t : ℝ) * ∑ b, ∑ c, X b c -
      D * r * t * (∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ)) / (N * r) =
      t * ∑ b, ∑ c, (X b c - D * (Sb b).card * (Tc c).card / N) := by
    simp only [Finset.sum_sub_distrib]
    rw [hS]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    field_simp
    try ring
  rw [hdecomp, abs_mul, abs_of_pos ht']
  have hsum : |∑ b, ∑ c, (X b c - D * (Sb b).card * (Tc c).card / N)| ≤
      ε * D * ((∑ b, Real.sqrt ((Sb b).card)) * (∑ c, Real.sqrt ((Tc c).card))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro c _
    refine (hEML b c).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hcs1 := sqrt_sum_le r (fun b => ((Sb b).card : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hcs2 := sqrt_sum_le r (fun c => ((Tc c).card : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hprod : (∑ b, Real.sqrt ((Sb b).card)) * (∑ c, Real.sqrt ((Tc c).card)) ≤
      r * Real.sqrt ((∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ))) := by
    calc _ ≤ Real.sqrt (r * ∑ b, ((Sb b).card : ℝ)) * Real.sqrt (r * ∑ c, ((Tc c).card : ℝ)) :=
          mul_le_mul hcs1 hcs2 (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = r * Real.sqrt ((∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ))) :=
        sqrt_rr _ _ _ hr'.le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  calc (t : ℝ) * |∑ b, ∑ c, (X b c - D * (Sb b).card * (Tc c).card / N)|
      ≤ t * (ε * D * ((∑ b, Real.sqrt ((Sb b).card)) * (∑ c, Real.sqrt ((Tc c).card)))) :=
        mul_le_mul_of_nonneg_left hsum ht'.le
    _ ≤ t * (ε * D * (r * Real.sqrt ((∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ ht'.le
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

theorem MixingT.mono {V P : Type} [Fintype V] [Fintype P] [DecidableEq V] {nbr : V → P → V}
    {ε ε' : ℝ} (h : MixingT nbr ε) (hε : ε ≤ ε') : MixingT nbr ε' := by
  intro S T
  refine (h S T).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)

theorem mgg_gap_le : 5 * Real.sqrt 2 / 8 ≤ (89 / 100 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem eight_pow (p : ℕ) : 8 ^ (2 ^ p) = 2 ^ (3 * 2 ^ p) := by
  rw [pow_mul]; norm_num

theorem iterSquareDeg_eight (p : ℕ) : iterSquareDeg 8 p = 8 ^ (2 ^ p) := by
  have := iterSquareDeg_pow2 3 p
  rw [eight_pow]; simpa using this

theorem expander_family_main (p j : ℕ) :
    ∃ G : BipGraph (2 ^ j) (2 * 8 ^ (2 ^ p)), G.Mixing ((89 / 100 : ℝ) ^ (2 ^ p)) := by
  have hε0 : (0 : ℝ) ≤ (89 / 100 : ℝ) ^ (2 ^ p) := by positivity
  by_cases hj : j ≤ 4
  · -- complete bipartite multigraph
    have hdvd : 2 ^ j ∣ 2 * 8 ^ (2 ^ p) := by
      rw [eight_pow, ← pow_succ']
      apply Nat.pow_dvd_pow
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hN : 0 < 2 ^ j := Nat.two_pow_pos j
    refine bip_of_typed (Equiv.refl _) (finProdFinEquiv.trans (finCongr hq.symm))
      (fun (_ : Fin (2 ^ j)) (x : Fin (2 ^ j) × Fin q) => x.1) ?_
      ((complete_mixing (2 ^ j) q hN).mono hε0)
    intro v
    rw [hq]
    have : (univ.filter fun x : Fin (2 ^ j) × (Fin (2 ^ j) × Fin q) => x.2.1 = v) =
        univ ×ˢ ({v} ×ˢ univ) := by ext ⟨u, a, b⟩; simp [eq_comm]
    rw [this]; simp [card_product]
  · push Not at hj
    set k := j / 2
    set m := 2 ^ k
    have hk : 2 ≤ k := by omega
    have hm : 3 ≤ m := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simp only [m]; omega
    have hD : iterSquareDeg 8 p = 8 ^ (2 ^ p) := iterSquareDeg_eight p
    have hDpos : 0 < iterSquareDeg 8 p := by rw [hD]; positivity
    have hgap : spectralGap ((mgg m).iterSquare p) ≤ (89 / 100 : ℝ) ^ (2 ^ p) := by
      rw [spectralGap_iterSquare]
      exact pow_le_pow_left₀ (spectralGap_nonneg _) ((spectralGap_mgg m hm).trans mgg_gap_le) _
    have hmm : m * m = 2 ^ (2 * k) := by simp only [m]; rw [← pow_add]; ring_nf
    rcases Nat.even_or_odd j with ⟨k', hk'⟩ | ⟨k', hk'⟩
    · -- even: r = 1, t = 2
      have hjk : j = 2 * k := by omega
      have hV : Fintype.card (Fin (m * m) × Fin 1) = 2 ^ j := by simp [hmm, hjk]
      have hP : Fintype.card (Fin (iterSquareDeg 8 p) × Fin 1 × Fin 2) = 2 * 8 ^ (2 ^ p) := by
        simp [hD]; ring
      refine bip_of_typed (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hP)
        (blowNbr ((mgg m).iterSquare p) 1 2) ?_ (blow_mixing ((mgg m).iterSquare p) 1 2 hDpos hgap)
      intro v; rw [blow_regular, hD]; ring
    · -- odd: r = 2, t = 1
      have hjk : j = 2 * k + 1 := by omega
      have hV : Fintype.card (Fin (m * m) × Fin 2) = 2 ^ j := by
        simp [hmm, hjk, pow_succ]
      have hP : Fintype.card (Fin (iterSquareDeg 8 p) × Fin 2 × Fin 1) = 2 * 8 ^ (2 ^ p) := by
        simp [hD]; ring
      refine bip_of_typed (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hP)
        (blowNbr ((mgg m).iterSquare p) 2 1) ?_ (blow_mixing ((mgg m).iterSquare p) 2 1 hDpos hgap)
      intro v; rw [blow_regular, hD]; ring

end OptCompactLib

/-! Loose compaction: parameter choice for large inputs and the final theorem. -/

namespace OptCompactLib

open OblivCircuit OptCompact

noncomputable section

namespace LP

variable {w : ℕ} (P : LP w)

theorem costB_le (hR : P.R ≤ 2 * P.μ) (hN2 : P.N ≤ 2 * P.n) (hq : P.q = 2 ^ 189) :
    P.costB ≤ 2 ^ 500 * P.s * P.n := by
  have hs := P.hs
  have hnN : P.n ≤ P.N := P.hN
  have hμ : 1 ≤ P.μ := P.μ_pos
  have hNX : P.N ≤ P.N * P.s := Nat.le_mul_of_pos_right _ hs
  have hmN : P.m ≤ P.N := by
    show P.m ≤ P.m * P.μ
    exact Nat.le_mul_of_pos_right _ hμ
  have hd : P.d = 2 ^ 193 := by simp only [LP.d, hq]; norm_num
  have e1 : P.N * (P.s * 2) = 2 * (P.N * P.s) := by ring
  have e2 : (P.n + 1) / 2 * (P.s * 1) ≤ P.N * P.s := by
    rw [mul_one]; exact Nat.mul_le_mul_right _ (by omega)
  have e3 : P.m * (P.μ * 2) = 2 * P.N := by simp only [LP.N]; ring
  have e4 : P.m * (P.μ * (P.d * (P.s * 3))) = 3 * P.d * (P.N * P.s) := by simp only [LP.N]; ring
  have e6 : P.R * (P.m * (P.d * 2) + P.m * (P.d * 2) + P.m * 3 + P.m * 2) ≤
      2 * (4 * P.d + 5) * (P.N * P.s) := by
    calc P.R * (P.m * (P.d * 2) + P.m * (P.d * 2) + P.m * 3 + P.m * 2)
        = P.R * P.m * (4 * P.d + 5) := by ring
      _ ≤ (2 * P.μ) * P.m * (4 * P.d + 5) := by gcongr
      _ = 2 * (4 * P.d + 5) * P.N := by simp only [LP.N]; ring
      _ ≤ 2 * (4 * P.d + 5) * (P.N * P.s) := by gcongr
  have e7 : P.m * (P.d * 2) ≤ 2 * P.d * (P.N * P.s) := by
    calc P.m * (P.d * 2) = 2 * P.d * P.m := by ring
      _ ≤ 2 * P.d * (P.N * P.s) := by gcongr; omega
  have e8 : P.m * (P.d * (8 * P.q * (P.q * (P.χ * (P.s * 4))))) = 4 * P.d * P.q * (P.N * P.s) := by
    simp only [LP.N, LP.μ]; ring
  have hX : P.N * P.s ≤ 2 * P.n * P.s := Nat.mul_le_mul_right _ hN2
  have hmX : P.m ≤ P.N * P.s := hmN.trans hNX
  have key : P.costB ≤ (18 + 13 * P.d + 4 * P.d * P.q) * (P.N * P.s) := by
    unfold costB
    rw [e1, e3, e4, e8]
    nlinarith [e2, e6, e7, hmX, hNX]
  calc P.costB ≤ (18 + 13 * P.d + 4 * P.d * P.q) * (P.N * P.s) := key
    _ ≤ 2 ^ 386 * (P.N * P.s) := Nat.mul_le_mul_right _ (by rw [hd, hq]; decide +kernel)
    _ ≤ 2 ^ 386 * (2 * P.n * P.s) := Nat.mul_le_mul_left _ hX
    _ = 2 ^ 387 * (P.s * P.n) := by rw [show (2:ℕ) ^ 387 = 2 ^ 386 * 2 from pow_succ 2 386]; ring
    _ ≤ 2 ^ 500 * (P.s * P.n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    _ = 2 ^ 500 * P.s * P.n := by ring

end LP

/-- Recast a graph along equalities of its parameters. -/
def _root_.OptCompact.BipGraph.recast {n d n' d' : ℕ} (G : BipGraph n d) (hn : n = n') (hd : d = d') :
    BipGraph n' d' := hn ▸ hd ▸ G

theorem _root_.OptCompact.BipGraph.recast_mixing {n d n' d' : ℕ} (G : BipGraph n d) (hn : n = n') (hd : d = d')
    {ε : ℝ} (h : G.Mixing ε) : (G.recast hn hd).Mixing ε := by
  subst hn; subst hd; exact h

set_option linter.constructorNameAsVariable false in
theorem loose_large (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w)
    (hc : 2 ^ 284 < Nat.clog 2 n) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 500 * s * n ∧
      ∀ (x : Fin n → Rec w s), countMarked (fun r => mark (header hs r)) x * 2 ^ 38 ≤ n →
        ∀ t : c.Tape,
          IsLooseCompaction (fun r => mark (header hs r)) x
            (readRecs w s ((n + 1) / 2) 0 (c.run t (loadRecs x))) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ 189 := ⟨_, rfl⟩
  set K := Nat.clog 2 n with hK
  set a := Nat.log 2 K with ha
  have hn1 : 1 < n := by
    by_contra h; push Not at h
    rw [hK, Nat.clog_of_right_le_one h] at hc; exact absurd hc (Nat.not_lt_zero _)
  have hK0 : K ≠ 0 := by omega
  have ha284 : 284 ≤ a := Nat.le_log_of_pow_le (by norm_num) hc.le
  have haK : 2 ^ a ≤ K := Nat.pow_log_le_self 2 hK0
  have hKa : K < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have hKw : K ≤ w := Nat.clog_le_of_le_pow hn.le
  have hnK : n ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) n
  have hKn : 2 ^ (K - 1) < n := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn1; simpa [hK] using this
  have haK' : a ≤ K := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans haK |>.trans' le_rfl
  have hpa : 2 ^ a = 8 * q * 2 ^ (a - 192) := by
    rw [show (8 : ℕ) * q = 2 ^ 192 by rw [hq]; norm_num, ← pow_add, Nat.add_sub_cancel' (by omega : 192 ≤ a)]
  have hpK : 2 ^ K = 2 ^ (K - a) * 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel haK']
  have hpK1 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
  have hpa1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
  have hdeg : 2 * 8 ^ (2 ^ 6) = 16 * q := by rw [hq]; norm_num
  obtain ⟨G0, hG0⟩ := expander_family_main 6 (K - a)
  obtain ⟨H0, hH0⟩ := expander_family_main 6 a
  have hε : ((89 / 100 : ℝ) ^ (2 ^ 6)) ≤ 1 / 64 := by norm_num
  have hε0 : (0 : ℝ) ≤ (89 / 100 : ℝ) ^ (2 ^ 6) := by positivity
  let h0 : Word w := if h : ∃ v, mark v = false then Classical.choose h else Word.zero w
  have hw : 2 ^ 284 ≤ w := by omega
  have h193 : 16 * q ≤ w := by
    have : (16 : ℕ) * q ≤ 2 ^ 284 := by
      rw [hq, show (16 : ℕ) * 2 ^ 189 = 2 ^ 193 by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]]
      exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  let P : LP w :=
    { s := s, hs := hs, n := n, q := q, χ := 2 ^ (a - 192), m := 2 ^ (K - a), R := K - a,
      mark := mark, h0 := h0, hq := by rw [hq]; exact Nat.two_pow_pos _,
      G := G0.recast rfl hdeg, H := H0.recast hpa hdeg,
      hP := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← hpa]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      hD := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) h193
      hB := by
        rw [Fintype.card_bool]
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      hχ := Nat.two_pow_pos _
      hm := Nat.two_pow_pos _
      hRm := le_rfl
      hN := by rw [← hpa, ← hpK]; exact hnK
      hO := by
        have : 2 * 2 ^ (K - a) * (q * 2 ^ (a - 192)) * 8 = 2 * 2 ^ K := by
          rw [hpK, hpa]; ring
        omega
      ε := (89 / 100 : ℝ) ^ (2 ^ 6), hε0 := hε0, hε := hε,
      hGm := BipGraph.recast_mixing _ _ _ hG0, hHm := BipGraph.recast_mixing _ _ _ hH0 }
  refine ⟨compL P.prog, det_compL _, arity_compL _ P.prog_ok, ?_, ?_⟩
  · refine (cost_compL _).trans (P.cost_prog.trans (P.costB_le ?_ ?_ hq))
    · show K - a ≤ 2 * (8 * q * 2 ^ (a - 192))
      rw [← hpa]; omega
    · show 2 ^ (K - a) * (8 * q * 2 ^ (a - 192)) ≤ 2 * n
      rw [← hpa, ← hpK]; omega
  · intro x hx t
    rw [run_eq_runD _ (det_compL _), runD_compL _ P.prog_ok]
    by_cases hex : ∃ v, mark v = false
    · have hm0 : P.mark P.h0 = false := by
        show mark h0 = false
        simp only [h0, dif_pos hex]; exact Classical.choose_spec hex
      exact P.core x hm0 hx
    · exfalso
      push Not at hex
      have hall : countMarked (fun r => mark (header hs r)) x = n := by
        unfold countMarked
        rw [Finset.filter_true_of_mem (fun i _ => by simpa using hex (header hs (x i)))]
        simp
      rw [hall] at hx
      omega

end

end OptCompactLib

namespace OptCompactLib

open OblivCircuit OptCompact

theorem loose_compaction_main (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 500 * s * n ∧
      ∀ (x : Fin n → Rec w s), countMarked (fun r => mark (header hs r)) x * 2 ^ 38 ≤ n →
        ∀ t : c.Tape,
          IsLooseCompaction (fun r => mark (header hs r)) x
            (readRecs w s ((n + 1) / 2) 0 (c.run t (loadRecs x))) := by
  by_cases hc : Nat.clog 2 n ≤ 2 ^ 284
  · exact loose_small w s n hs mark hc
  · exact loose_large w s n hs mark hn (by omega)

end OptCompactLib
open OblivCircuit OptCompact

theorem solution (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 500 * s * n ∧
      ∀ (x : Fin n → Rec w s), countMarked (fun r => mark (header hs r)) x * 2 ^ 38 ≤ n →
        ∀ t : c.Tape,
          IsLooseCompaction (fun r => mark (header hs r)) x
            (readRecs w s ((n + 1) / 2) 0 (c.run t (loadRecs x))) :=
  OptCompactLib.loose_compaction_main w s n hs mark hn
