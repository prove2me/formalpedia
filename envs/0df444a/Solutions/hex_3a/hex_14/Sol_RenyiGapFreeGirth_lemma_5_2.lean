-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:39:21.875974+00:00
-- url     : https://prove2.me/submissions/c0ea2d1e-2392-4122-beeb-9c8e24145fa9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_30.hex_1a.Def_RenyiGapFreeGirth_Graph
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization
import Theorems.hex_ec.hex_d4.Thm_RenyiGapFreeGirth_proposition_5_1

section sec_Fib

open Matrix

namespace L52
open RenyiGapFreeGirth

/-- the coloured-neighbour structure of Proposition 5.1 -/
def Hyp (ℓ : ℕ) : Prop :=
  ∀ v : Vfib ℓ, ∀ c : Fin 256, ∃! w : Vfib ℓ, (fibreGraph ℓ).Adj v w ∧ colour cK v.1 w.1 = cK c

variable {ℓ : ℕ}

noncomputable def J (h : Hyp ℓ) (c : Fin 256) (v : Vfib ℓ) : Vfib ℓ := (h v c).exists.choose

lemma J_spec (h : Hyp ℓ) (c : Fin 256) (v : Vfib ℓ) :
    (fibreGraph ℓ).Adj v (J h c v) ∧ colour cK v.1 (J h c v).1 = cK c :=
  (h v c).exists.choose_spec

lemma J_unique (h : Hyp ℓ) (c : Fin 256) (v w : Vfib ℓ)
    (hw : (fibreGraph ℓ).Adj v w ∧ colour cK v.1 w.1 = cK c) : w = J h c v :=
  (h v c).unique hw (J_spec h c v)

lemma colour_comm (v w : Vtx (4 * ℓ - 3) (Fin 256)) : colour cK v w = colour cK w v := by
  simp [colour, add_comm]

lemma bip {v w : Vfib ℓ} (hvw : (fibreGraph ℓ).Adj v w) : (v.1.1 = PL.P ↔ w.1.1 = PL.L) := by
  have h : (DK ℓ).Adj v.1 w.1 := hvw
  simp only [DK, coordGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · simp [h1, h2]
  · rw [h1, h2]; simp

lemma adj_tag_ne {v w : Vfib ℓ} (hvw : (fibreGraph ℓ).Adj v w) : w.1.1 ≠ v.1.1 := by
  have := bip hvw
  intro he
  cases hv : v.1.1 <;> cases hw : w.1.1 <;> simp_all

/-- `c_a + c_b = c_{a ⊕ b}` (bitwise exclusive or of the indices) -/
lemma cK_add (a b : Fin 256) :
    cK a + cK b = cK ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 8) a.2 b.2⟩ := by
  unfold cK
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.testBit_xor]
  cases a.val.testBit i.val <;> cases b.val.testBit i.val <;>
    simp [CharTwo.add_self_eq_zero]

lemma cv_one (hℓ : 2 ≤ ℓ) (x : Fin (4 * ℓ - 3) → Fin 256) :
    cv cK x 1 = cK (x ⟨0, by omega⟩) := by
  unfold cv
  rw [dif_pos ⟨one_pos, by omega⟩]

lemma colour_eq (hℓ : 2 ≤ ℓ) (v w : Vtx (4 * ℓ - 3) (Fin 256)) :
    ∃ c : Fin 256, colour cK v w = cK c := by
  refine ⟨⟨(v.2 ⟨0, by omega⟩).val ^^^ (w.2 ⟨0, by omega⟩).val,
    Nat.xor_lt_two_pow (n := 8) (v.2 ⟨0, by omega⟩).2 (w.2 ⟨0, by omega⟩).2⟩, ?_⟩
  unfold colour
  rw [cv_one hℓ, cv_one hℓ, cK_add]

/-- the field indexing `c : Fin 256 → K` is injective -/
lemma cK_inj (hℓ : 2 ≤ ℓ) (h : Hyp ℓ)
    (h256 : ∀ v : Vfib ℓ, Nat.card ((fibreGraph ℓ).neighborSet v) = 256)
    (hne : Nonempty (Vfib ℓ)) : Function.Injective cK := by
  obtain ⟨v₀⟩ := hne
  let φ : Fin 256 → (fibreGraph ℓ).neighborSet v₀ := fun c => ⟨J h c v₀, (J_spec h c v₀).1⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨c, hc⟩ := colour_eq hℓ v₀.1 w.1
    refine ⟨c, ?_⟩
    apply Subtype.ext
    exact (J_unique h c v₀ w ⟨hw, hc⟩).symm
  have hbij := hsurj.bijective_of_nat_card_le (by rw [h256 v₀]; simp)
  intro c c' hcc
  apply hbij.1
  apply Subtype.ext
  show J h c v₀ = J h c' v₀
  exact (J_unique h c v₀ (J h c' v₀) ⟨(J_spec h c' v₀).1, by rw [(J_spec h c' v₀).2, hcc]⟩).symm

/-- colour index used by the letter `g_i` at a vertex -/
def cc (i : Fin 128) (v : Vfib ℓ) : Fin 256 :=
  if v.1.1 = PL.P then ⟨2 * i.val, by omega⟩ else ⟨2 * i.val + 1, by omega⟩

/-- colour index used by the letter `g_i⁻¹` at a vertex -/
def cc' (i : Fin 128) (v : Vfib ℓ) : Fin 256 :=
  if v.1.1 = PL.P then ⟨2 * i.val + 1, by omega⟩ else ⟨2 * i.val, by omega⟩

lemma cc'_flip (i : Fin 128) {v w : Vfib ℓ} (hvw : (fibreGraph ℓ).Adj v w) : cc' i w = cc i v := by
  have := bip hvw
  unfold cc cc'
  cases hv : v.1.1 <;> cases hw : w.1.1 <;> simp_all

lemma cc_flip (i : Fin 128) {v w : Vfib ℓ} (hvw : (fibreGraph ℓ).Adj v w) : cc i w = cc' i v := by
  have := bip hvw
  unfold cc cc'
  cases hv : v.1.1 <;> cases hw : w.1.1 <;> simp_all

/-- the paired-colour permutation `u_i` on the fibre -/
noncomputable def uperm (h : Hyp ℓ) (i : Fin 128) : Equiv.Perm (Vfib ℓ) where
  toFun v := J h (cc i v) v
  invFun v := J h (cc' i v) v
  left_inv v := by
    have hs := J_spec h (cc i v) v
    simp only
    rw [cc'_flip i hs.1]
    exact (J_unique h (cc i v) (J h (cc i v) v) v ⟨hs.1.symm, by rw [colour_comm]; exact hs.2⟩).symm
  right_inv v := by
    have hs := J_spec h (cc' i v) v
    simp only
    rw [cc_flip i hs.1]
    exact (J_unique h (cc' i v) (J h (cc' i v) v) v ⟨hs.1.symm, by rw [colour_comm]; exact hs.2⟩).symm

lemma uperm_apply (h : Hyp ℓ) (i : Fin 128) (v : Vfib ℓ) : uperm h i v = J h (cc i v) v := rfl

lemma uperm_inv_apply (h : Hyp ℓ) (i : Fin 128) (v : Vfib ℓ) :
    (uperm h i)⁻¹ v = J h (cc' i v) v := rfl

/-- permutation matrix `e_v ↦ e_{σ v}` -/
def pm {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) : Matrix V V ℝ :=
  fun w v => if w = σ v then 1 else 0

lemma rawPerm_eq (h : Hyp ℓ) (i : Fin 128) : rawPerm ℓ i = pm (uperm h i) := by
  ext w v
  simp only [rawPerm, pairPerm, pm]
  have key : ((DK ℓ).Adj v.1 w.1 ∧ colour cK v.1 w.1 = cK (cc i v)) ↔ w = uperm h i v := by
    constructor
    · intro hh; exact J_unique h _ v w hh
    · rintro rfl; exact J_spec h _ v
  by_cases hw : w = uperm h i v
  · rw [if_pos hw]; exact if_pos (key.mpr hw)
  · rw [if_neg hw]; exact if_neg (fun hh => hw (key.mp hh))

end L52
end sec_Fib

section sec_Walk

open Matrix

namespace L52
open RenyiGapFreeGirth

section MatSec
variable {V : Type*} [Fintype V] [DecidableEq V]


theorem pm_mul (σ τ : Equiv.Perm V) : pm σ * pm τ = pm (σ * τ) := by
  ext w v
  simp only [pm, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ v)]
  · simp only [if_true, mul_one]
    rfl
  · intro b _ hb; simp [hb]
  · simp

theorem pm_one : pm (1 : Equiv.Perm V) = 1 := by
  ext w v
  simp only [pm, Matrix.one_apply, Equiv.Perm.one_apply]
  rfl

theorem pm_inv (σ : Equiv.Perm V) : (pm σ)⁻¹ = pm σ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [pm_mul, mul_inv_cancel, pm_one])

def pmHom : Equiv.Perm V →* Matrix V V ℝ where
  toFun := pm
  map_one' := pm_one
  map_mul' σ τ := (pm_mul σ τ).symm

theorem trace_pm (σ : Equiv.Perm V) :
    (pm σ).trace = ((Finset.univ.filter (fun v => σ v = v)).card : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, pm]
  rw [Finset.sum_boole]
  congr 2
  ext v
  simp [eq_comm]

theorem wordEval_pm {ι : Type*} [DecidableEq ι] (u : ι → Equiv.Perm V) (w : FreeGroup ι) :
    wordEval (fun i => pm (u i)) w =
      pm ((w.toWord.map fun a => if a.2 then u a.1 else (u a.1)⁻¹).prod) := by
  unfold wordEval
  have : (fun a : ι × Bool => if a.2 then pm (u a.1) else (pm (u a.1))⁻¹) =
      (pmHom : Equiv.Perm V →* Matrix V V ℝ) ∘ (fun a => if a.2 then u a.1 else (u a.1)⁻¹) := by
    funext a
    rcases a with ⟨i, _ | _⟩ <;> simp [pmHom, pm_inv]
  rw [this, ← List.map_map, ← map_list_prod]
  rfl

end MatSec

theorem path_closed {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (huv : u = v) : p.length = 0 := by
  subst huv
  exact SimpleGraph.Walk.length_eq_zero_iff.mpr (SimpleGraph.Walk.isPath_iff_nil.mp hp)


section WalkSec
variable {ℓ : ℕ} (h : Hyp ℓ)

/-- The permutation of a letter `(i, ε)`. -/
noncomputable def sl (a : Fin 128 × Bool) : Equiv.Perm (Vfib ℓ) :=
  if a.2 then uperm h a.1 else (uperm h a.1)⁻¹

/-- The colour index of the edge used by the letter `a` at the vertex `v`. -/
def col (a : Fin 128 × Bool) (v : Vfib ℓ) : Fin 256 := if a.2 then cc a.1 v else cc' a.1 v

theorem sl_eq (a : Fin 128 × Bool) (v : Vfib ℓ) : sl h a v = J h (col a v) v := by
  rcases a with ⟨i, _ | _⟩
  · show (uperm h i)⁻¹ v = J h (cc' i v) v
    rfl
  · show uperm h i v = J h (cc i v) v
    rfl

theorem sl_adj (a : Fin 128 × Bool) (v : Vfib ℓ) : (fibreGraph ℓ).Adj v (sl h a v) := by
  rw [sl_eq]; exact (J_spec h _ v).1

omit h in
theorem col_inj (a b : Fin 128 × Bool) (v : Vfib ℓ) (hc : col a v = col b v) : a = b := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> cases hv : v.1.1 <;>
    simp [col, cc, cc', hv, Fin.ext_iff] at hc
  all_goals first
    | exact Prod.ext (Fin.ext (by omega)) rfl
    | omega

omit h in
theorem col_flip (a : Fin 128 × Bool) (v y : Vfib ℓ) (hy : y.1.1 ≠ v.1.1) :
    col (a.1, !a.2) y = col a v := by
  rcases a with ⟨i, _ | _⟩ <;> cases hv : v.1.1 <;> cases hy' : y.1.1 <;> simp_all [col, cc, cc']

theorem nonbacktrack (hinj : Function.Injective cK) (a b : Fin 128 × Bool) (x : Vfib ℓ)
    (hx : sl h a (sl h b x) = x) : a = (b.1, !b.2) := by
  have h1 := J_spec h (col b x) x
  rw [← sl_eq h b x] at h1
  have h2 := J_spec h (col a (sl h b x)) (sl h b x)
  rw [← sl_eq h a (sl h b x), hx] at h2
  have hcls : (sl h b x).1.1 ≠ x.1.1 := adj_tag_ne h1.1
  apply col_inj a (b.1, !b.2) (sl h b x)
  rw [col_flip b x _ hcls]
  apply hinj
  rw [← h2.2, colour_comm, h1.2]

noncomputable def ep (x : Vfib ℓ) : List (Fin 128 × Bool) → Vfib ℓ
  | [] => x
  | a :: l => sl h a (ep x l)

/-- The walk driven by a word. -/
noncomputable def walk (x : Vfib ℓ) :
    (l : List (Fin 128 × Bool)) → (fibreGraph ℓ).Walk x (ep h x l)
  | [] => SimpleGraph.Walk.nil
  | a :: l => (walk x l).concat (sl_adj h a (ep h x l))

theorem walk_length (x : Vfib ℓ) (l : List (Fin 128 × Bool)) :
    (walk h x l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((walk h x l).concat (sl_adj h a (ep h x l))).length = _
    rw [SimpleGraph.Walk.length_concat, ih, List.length_cons]

theorem ep_eq (x : Vfib ℓ) (l : List (Fin 128 × Bool)) :
    ep h x l = (l.map (sl h)).prod x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← ih]
    rfl

theorem walk_isPath (hinj : Function.Injective cK) (L : ℕ)
    (hgirth : (L : ℕ∞) < (fibreGraph ℓ).egirth) :
    ∀ (l : List (Fin 128 × Bool)), FreeGroup.IsReduced l → l.length ≤ L →
      ∀ x, (walk h x l).IsPath := by
  intro l
  induction l with
  | nil => intro _ _ x; exact SimpleGraph.Walk.IsPath.nil
  | cons a l ih =>
    intro hred hlen x
    have hred' : FreeGroup.IsReduced l := by
      cases l with
      | nil => exact FreeGroup.IsReduced.nil
      | cons b l' => exact (FreeGroup.isReduced_cons_cons.mp hred).2
    have hlen' : l.length ≤ L := by simp at hlen; omega
    have hp := ih hred' hlen' x
    show ((walk h x l).concat (sl_adj h a (ep h x l))).IsPath
    rw [SimpleGraph.Walk.concat_isPath_iff]
    refine ⟨hp, fun hz' => ?_⟩
    by_cases he : s(ep h x l, sl h a (ep h x l)) ∈ (walk h x l).edges
    · cases l with
      | nil =>
        rw [show (walk h x []).edges = [] from rfl] at he
        exact absurd he (List.not_mem_nil)
      | cons b l' =>
        have hp' : ((walk h x l').concat (sl_adj h b (ep h x l'))).IsPath := hp
        rw [SimpleGraph.Walk.concat_isPath_iff] at hp'
        have he' : s(ep h x (b :: l'), sl h a (ep h x (b :: l'))) ∈
            ((walk h x l').concat (sl_adj h b (ep h x l'))).edges := he
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at he'
        rcases he' with he' | he'
        · exact hp'.2 ((walk h x l').fst_mem_support_of_mem_edges he')
        · have hy : sl h a (sl h b (ep h x l')) = ep h x l' := by
            rw [Sym2.eq_iff] at he'
            rcases he' with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1.symm (sl_adj h b (ep h x l')).ne
            · exact h2
          have hab := nonbacktrack h hinj a b _ hy
          have := (FreeGroup.isReduced_cons_cons.mp hred).1
          rw [hab] at this
          simp at this
    · have hq : ((walk h x l).dropUntil _ hz').IsPath := hp.dropUntil hz'
      have hcyc : (SimpleGraph.Walk.cons (sl_adj h a (ep h x l))
          ((walk h x l).dropUntil _ hz')).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        exact ⟨hq, fun hmem => he ((walk h x l).edges_dropUntil_subset_edges hz' hmem)⟩
      have hle := SimpleGraph.egirth_le_length hcyc
      have hlen2 : (SimpleGraph.Walk.cons (sl_adj h a (ep h x l))
          ((walk h x l).dropUntil _ hz')).length ≤ L := by
        rw [SimpleGraph.Walk.length_cons]
        have := (walk h x l).length_dropUntil_le_length hz'
        rw [walk_length] at this
        simp at hlen; omega
      have : (fibreGraph ℓ).egirth ≤ L := le_trans hle (by exact_mod_cast hlen2)
      exact absurd hgirth (not_lt.mpr this)

theorem no_fixed (hinj : Function.Injective cK) (L : ℕ)
    (hgirth : (L : ℕ∞) < (fibreGraph ℓ).egirth)
    (w : FreeGroup (Fin 128)) (hw : w.norm ≤ L) (hw1 : w ≠ 1) (v : Vfib ℓ) :
    (w.toWord.map (sl h)).prod v ≠ v := by
  intro hfix
  have hp := walk_isPath h hinj L hgirth w.toWord FreeGroup.isReduced_toWord hw v
  rw [← ep_eq] at hfix
  have hlen := path_closed _ hp hfix.symm
  rw [walk_length] at hlen
  exact hw1 (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hlen))

end WalkSec

end L52
end sec_Walk

open Matrix
open RenyiGapFreeGirth

open L52 in
/-- **Lemma 5.2 (Raw short-word traces)**, reduced to Proposition 5.1. -/
theorem solution (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w : FreeGroup (Fin 128)) (hw : w.norm ≤ 4 * ℓ) :
    ntr (wordEval (rawPerm ℓ) w) = if w = 1 then 1 else 0 := by
  have h51 := proposition_5_1 ℓ hℓ
  have h : Hyp ℓ := fun v => (h51.2.1 v).2
  have h256 : ∀ v : Vfib ℓ, Nat.card ((fibreGraph ℓ).neighborSet v) = 256 :=
    fun v => (h51.2.1 v).1
  have hcard : Fintype.card (Vfib ℓ) = 2 ^ (24 * ℓ - 7) := h51.2.2.2.2.2.2
  have hpos : 0 < Fintype.card (Vfib ℓ) := by rw [hcard]; positivity
  have hne : Nonempty (Vfib ℓ) := Fintype.card_pos_iff.mp hpos
  have hinj := cK_inj hℓ h h256 hne
  have hgirth : ((4 * ℓ : ℕ) : ℕ∞) < (fibreGraph ℓ).egirth :=
    lt_of_lt_of_le (by exact_mod_cast (show 4 * ℓ < 4 * ℓ + 2 by omega)) h51.2.2.1
  have hP : rawPerm ℓ = fun i => pm (uperm h i) := funext (rawPerm_eq h)
  rw [hP, wordEval_pm]
  show ntr (pm ((w.toWord.map (sl h)).prod)) = _
  have hV : (Fintype.card (Vfib ℓ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold ntr
  rw [trace_pm]
  split_ifs with hw1
  · subst hw1
    rw [FreeGroup.toWord_one, List.map_nil, List.prod_nil]
    have hU : (Finset.univ.filter (fun v : Vfib ℓ => (1 : Equiv.Perm (Vfib ℓ)) v = v))
        = Finset.univ := by
      ext v; simp
    rw [hU, Finset.card_univ]
    field_simp
  · have hempty : Finset.univ.filter
        (fun v => (w.toWord.map (sl h)).prod v = v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro v _
      exact no_fixed h hinj (4 * ℓ) hgirth w hw hw1 v
    rw [hempty]
    simp
