-- Prove2me | solution 1 for PottsCIZeroFree.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T10:03:17.461953+00:00
-- url     : https://prove2.me/submissions/fb86ff7f-744d-40e7-ab49-1dc386ee613a

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Theorems.hex_35.hex_6f.Thm_PottsCIZeroFree_lemma_2_1
import Theorems.hex_a0.hex_91.Thm_PottsCIZeroFree_lemma_3_1
import Theorems.hex_53.hex_eb.Thm_PottsCIZeroFree_lemma_3_3

open Classical

-- BEGIN SEC3 LIB
set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

noncomputable section

variable {V : Type*} [Fintype V]

/-! ## Free balls and shells -/

/-- `B_r(v)`: the free vertices at distance `≤ r` from `v` in the free graph `G^τ`. -/
def s3Ball (G : SimpleGraph V) (Λ : Set V) (v : V) : ℕ → Set V
  | 0 => {v}
  | r + 1 => s3Ball G Λ v r ∪ {w | w ∉ Λ ∧ ∃ u ∈ s3Ball G Λ v r, G.Adj u w}

/-- `S_r(v) = B_r(v) \ B_{r-1}(v)`. -/
def s3Shell (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) : Set V :=
  s3Ball G Λ v r \ s3Ball G Λ v (r - 1)

theorem s3_mem_ball_zero (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) :
    v ∈ s3Ball G Λ v r := by
  induction r with
  | zero => exact Set.mem_singleton v
  | succ r ih => exact Or.inl ih

theorem s3_ball_subset_free (G : SimpleGraph V) {Λ : Set V} {v : V} (hv : v ∉ Λ) (r : ℕ) :
    s3Ball G Λ v r ⊆ Λᶜ := by
  induction r with
  | zero => intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hv
  | succ r ih =>
    rintro w (hw | hw)
    · exact ih hw
    · exact hw.1

theorem s3_ball_mono (G : SimpleGraph V) (Λ : Set V) (v : V) {r r' : ℕ} (h : r ≤ r') :
    s3Ball G Λ v r ⊆ s3Ball G Λ v r' := by
  have hmono : Monotone (s3Ball G Λ v) :=
    monotone_nat_of_le_succ fun n => fun w hw => Or.inl hw
  exact hmono h

/-- No free vertex outside `B_{r+1}(v)` is adjacent to `B_r(v)`. -/
theorem s3_ball_adj (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) {u w : V}
    (hu : u ∈ s3Ball G Λ v r) (hw : w ∉ Λ) (h : G.Adj u w) : w ∈ s3Ball G Λ v (r + 1) := Or.inr ⟨hw, u, hu, h⟩

theorem s3_ball_card (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ) (Λ : Set V) (v : V)
    (r : ℕ) : (s3Ball G Λ v r).ncard ≤ (Δ + 1) ^ r := by
  induction r with
  | zero => simp [s3Ball]
  | succ r ih =>
    have hsub : s3Ball G Λ v (r + 1) ⊆
        ⋃ u ∈ (s3Ball G Λ v r).toFinset, insert u (G.neighborSet u) := by
      rintro w (hw | ⟨_, u, hu, hadj⟩)
      · exact Set.mem_biUnion (Set.mem_toFinset.mpr hw) (Set.mem_insert w _)
      · exact Set.mem_biUnion (Set.mem_toFinset.mpr hu) (Set.mem_insert_of_mem _ hadj)
    calc (s3Ball G Λ v (r + 1)).ncard
        ≤ (⋃ u ∈ (s3Ball G Λ v r).toFinset, insert u (G.neighborSet u)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ u ∈ (s3Ball G Λ v r).toFinset, (insert u (G.neighborSet u)).ncard :=
          Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _u ∈ (s3Ball G Λ v r).toFinset, (Δ + 1) := by
          apply Finset.sum_le_sum
          intro u _
          exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (hG u) 1)
      _ = (s3Ball G Λ v r).ncard * (Δ + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (r + 1) := (pow_succ _ _).symm

theorem s3_shell_subset_ball (G : SimpleGraph V) (Λ : Set V) (v : V) (r : ℕ) :
    s3Shell G Λ v r ⊆ s3Ball G Λ v r := Set.sdiff_subset

theorem s3_not_mem_shell (G : SimpleGraph V) (Λ : Set V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    v ∉ s3Shell G Λ v r := fun h => h.2 (s3_mem_ball_zero G Λ v (r - 1))

theorem s3_shell_disjoint (G : SimpleGraph V) (Λ : Set V) (v : V) {r r' : ℕ} (h : r ≠ r') :
    Disjoint (s3Shell G Λ v r) (s3Shell G Λ v r') := by
  have key : ∀ {r r' : ℕ}, r < r' → Disjoint (s3Shell G Λ v r) (s3Shell G Λ v r') := by
    intro r r' hlt
    refine Set.disjoint_left.mpr fun w hw hw' => hw'.2 ?_
    exact s3_ball_mono G Λ v (by omega : r ≤ r' - 1) hw.1
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact key hlt
  · exact (key hlt).symm

/-! ## Basic facts on pinned partition functions -/

/-- `pinExp` counts the monochromatic edges of `τ ∪ φ` not inside `Λ`. -/
theorem s3aux_pinExp_eq (G : SimpleGraph V) (A : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ A} → Fin q) :
    pinExp G A τ φ = {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag ∧
      ¬ (∀ w ∈ e, w ∈ A)}.ncard := by
  unfold pinExp monoCount pinnedMono
  have hext : ∀ e : Sym2 V, (∀ w ∈ e, w ∈ A) → e.map (extend A τ φ) = e.map τ :=
    fun e he => Sym2.map_congr fun w hw => by simp [extend, he w hw]
  have hsplit : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag} =
      {e | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ A) ∧ (e.map τ).IsDiag} ∪
      {e | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ A)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨he, hd⟩
      by_cases hA : ∀ w ∈ e, w ∈ A
      · exact Or.inl ⟨he, hA, by rwa [hext e hA] at hd⟩
      · exact Or.inr ⟨he, hd, hA⟩
    · rintro (⟨he, hA, hd⟩ | ⟨he, hd, _⟩)
      · exact ⟨he, by rwa [hext e hA]⟩
      · exact ⟨he, hd⟩
  have hdisj : Disjoint {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ A) ∧ (e.map τ).IsDiag}
      {e | e ∈ G.edgeSet ∧ (e.map (extend A τ φ)).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ A)} :=
    Set.disjoint_left.mpr fun e h1 h2 => h2.2.2 h1.2.1
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  omega

theorem s3aux_pinExp_congr (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {τ τ' : V → Fin q}
    (h : ∀ w ∈ Λ, τ w = τ' w) (φ : {v // v ∉ Λ} → Fin q) :
    pinExp G Λ τ φ = pinExp G Λ τ' φ := by
  have hext : extend Λ τ φ = extend Λ τ' φ := by
    funext w
    by_cases hw : w ∈ Λ
    · simp [extend, hw, h w hw]
    · simp [extend, hw]
  rw [s3aux_pinExp_eq, s3aux_pinExp_eq, hext]

/-- Sums over `univ` do not depend on the `Fintype` instance. -/
theorem s3aux_sum_inst {α M : Type*} [AddCommMonoid M] (i1 i2 : Fintype α) (f : α → M) :
    @Finset.sum α M _ (@Finset.univ α i1) f = @Finset.sum α M _ (@Finset.univ α i2) f := by
  rw [Subsingleton.elim i1 i2]

theorem s3aux_card_free (A : Set V) [Fintype {u // u ∉ A}] :
    Fintype.card {u // u ∉ A} = (Aᶜ).ncard := by
  rw [Fintype.card_eq_nat_card]; rfl

/-- `Ẑ^τ_G` only reads `τ` on `Λ`. -/
theorem s3_normPinnedPoly_congr (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {τ τ' : V → Fin q}
    (h : ∀ w ∈ Λ, τ w = τ' w) : normPinnedPoly G Λ τ = normPinnedPoly G Λ τ' := by
  unfold normPinnedPoly
  exact Finset.sum_congr rfl fun φ _ => by rw [s3aux_pinExp_congr G Λ h φ]

theorem s3_eval_real (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (x : ℝ) :
    (normPinnedPoly G Λ τ).eval (x : ℂ) = (normPinnedAt G Λ τ x : ℂ) := by
  unfold normPinnedPoly normPinnedAt
  rw [Polynomial.eval_finsetSum]
  push_cast
  simp

theorem s3_normPinnedAt_nonneg (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ normPinnedAt G Λ τ x :=
  Finset.sum_nonneg fun φ _ => pow_nonneg hx _

theorem s3_normPinnedAt_pos (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (hq : 0 < q)
    (τ : V → Fin q) {x : ℝ} (hx : 0 < x) : 0 < normPinnedAt G Λ τ x := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact Finset.sum_pos (fun φ _ => pow_pos hx _) Finset.univ_nonempty

/-- Splitting off the color of `v`. -/
def s3aux_splitEquiv (Λ : Set V) {q : ℕ} {v : V} (hv : v ∉ Λ) :
    ({u // u ∉ Λ} → Fin q) ≃ Fin q × ({u // u ∉ childSet Λ v} → Fin q) where
  toFun φ := (φ ⟨v, hv⟩, fun u => φ ⟨u.1, fun h => u.2 (Set.mem_insert_of_mem _ h)⟩)
  invFun p u := if h : u.1 = v then p.1 else
    p.2 ⟨u.1, fun h' => (Set.mem_insert_iff.mp h').elim h u.2⟩
  left_inv φ := by
    funext u
    by_cases h : u.1 = v
    · simp only [dif_pos h]; congr 1; exact Subtype.ext h.symm
    · simp only [dif_neg h]
  right_inv p := by
    rcases p with ⟨a, ψ⟩
    refine Prod.ext ?_ ?_
    · simp
    · funext u
      have : u.1 ≠ v := fun h => u.2 (by rw [h]; exact Set.mem_insert _ _)
      simp only [dif_neg this]

theorem s3aux_color_exp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) (a : Fin q) (ψ : {u // u ∉ childSet Λ v} → Fin q) :
    pinExp G Λ τ ((s3aux_splitEquiv Λ hv).symm (a, ψ)) =
      boundaryCount G Λ τ v a + pinExp G (childSet Λ v) (childPin τ v a) ψ := by
  set φ := (s3aux_splitEquiv Λ hv).symm (a, ψ) with hφ
  have hσ : extend Λ τ φ = extend (childSet Λ v) (childPin τ v a) ψ := by
    funext u
    by_cases hu : u ∈ Λ
    · have huv : u ≠ v := fun h => hv (h ▸ hu)
      have hu' : u ∈ childSet Λ v := Set.mem_insert_of_mem _ hu
      simp [extend, hu, hu', childPin, Function.update_of_ne huv]
    · by_cases huv : u = v
      · rw [huv]
        have hv' : v ∈ childSet Λ v := Set.mem_insert _ _
        simp [extend, hv, hv', childPin, hφ, s3aux_splitEquiv]
      · have hu' : u ∉ childSet Λ v := fun h => (Set.mem_insert_iff.mp h).elim huv hu
        simp [extend, hu, hu', hφ, s3aux_splitEquiv, huv]
  rw [s3aux_pinExp_eq, s3aux_pinExp_eq, hσ]
  set σ := extend (childSet Λ v) (childPin τ v a) ψ with hσdef
  have hσv : σ v = a := by simp [hσdef, extend, childSet, childPin]
  have hσΛ : ∀ p ∈ Λ, σ p = τ p := fun p hp => by
    have hpv : p ≠ v := fun h => hv (h ▸ hp)
    simp [hσdef, extend, childSet, childPin, hp, Function.update_of_ne hpv]
  have hTb : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ (∀ w ∈ e, w ∈ childSet Λ v) ∧
      ¬ (∀ w ∈ e, w ∈ Λ)} = (fun p => s(v, p)) '' {p : V | p ∈ Λ ∧ G.Adj v p ∧ τ p = a} := by
    ext e
    constructor
    · rintro ⟨he, hd, hin, hnot⟩
      induction e using Sym2.ind with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
        have hx := hin x (Sym2.mem_mk_left x y)
        have hy := hin y (Sym2.mem_mk_right x y)
        by_cases hxΛ : x ∈ Λ
        · have hyΛ : y ∉ Λ := fun hyΛ => hnot fun w hw =>
            (Sym2.mem_iff.mp hw).elim (fun h => h ▸ hxΛ) (fun h => h ▸ hyΛ)
          have hyv : y = v := (Set.mem_insert_iff.mp hy).resolve_right hyΛ
          rw [hyv] at he hd
          refine ⟨x, ⟨hxΛ, he.symm, ?_⟩, ?_⟩
          · rw [← hσΛ x hxΛ, hd, hσv]
          · rw [hyv]; exact Sym2.eq_swap
        · have hxv : x = v := (Set.mem_insert_iff.mp hx).resolve_right hxΛ
          rw [hxv] at he hd
          have hyΛ : y ∈ Λ := (Set.mem_insert_iff.mp hy).resolve_left (G.ne_of_adj he).symm
          refine ⟨y, ⟨hyΛ, he, ?_⟩, ?_⟩
          · rw [← hσΛ y hyΛ, ← hd, hσv]
          · rw [hxv]
    · rintro ⟨p, ⟨hp, hadj, hτ⟩, rfl⟩
      refine ⟨hadj, ?_, ?_, ?_⟩
      · rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hσv, hσΛ p hp, hτ]
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hp
      · intro h
        exact hv (h v (Sym2.mem_mk_left v p))
  have hsplit : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ Λ)} =
      {e | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ (∀ w ∈ e, w ∈ childSet Λ v) ∧
        ¬ (∀ w ∈ e, w ∈ Λ)} ∪
      {e | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ childSet Λ v)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨he, hd, hn⟩
      by_cases hc : ∀ w ∈ e, w ∈ childSet Λ v
      · exact Or.inl ⟨he, hd, hc, hn⟩
      · exact Or.inr ⟨he, hd, hc⟩
    · rintro (⟨he, hd, _, hn⟩ | ⟨he, hd, hc⟩)
      · exact ⟨he, hd, hn⟩
      · exact ⟨he, hd, fun h => hc fun w hw => Set.mem_insert_of_mem _ (h w hw)⟩
  have hdisj : Disjoint {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧
        (∀ w ∈ e, w ∈ childSet Λ v) ∧ ¬ (∀ w ∈ e, w ∈ Λ)}
      {e | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧ ¬ (∀ w ∈ e, w ∈ childSet Λ v)} :=
    Set.disjoint_left.mpr fun e h1 h2 => h2.2.2 h1.2.2.1
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hTb,
    Set.ncard_image_of_injective _ (fun p p' h => Sym2.congr_right.mp h)]
  rfl

/-- Display (8), the color recursion: `Ẑ^τ_G = Σ_a z^{b_v^τ(a)} Ẑ^{τ^{v=a}}_G`. -/
theorem s3_color_rec (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) :
    normPinnedPoly G Λ τ =
      ∑ a : Fin q, Polynomial.X ^ boundaryCount G Λ τ v a *
        normPinnedPoly G (childSet Λ v) (childPin τ v a) := by
  unfold normPinnedPoly
  rw [Fintype.sum_equiv (s3aux_splitEquiv Λ hv) _
    (fun p => Polynomial.X ^ pinExp G Λ τ ((s3aux_splitEquiv Λ hv).symm p))
    (fun φ => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [s3aux_color_exp, pow_add]

/-- The free vertex count drops by one in a child. -/
theorem s3_card_child (Λ : Set V) {v : V} (hv : v ∉ Λ) :
    Fintype.card {u // u ∉ childSet Λ v} + 1 = Fintype.card {u // u ∉ Λ} := by
  rw [s3aux_card_free, s3aux_card_free]
  have h : (childSet Λ v)ᶜ = Λᶜ \ {v} := by
    ext u
    simp only [childSet, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    tauto
  rw [h]
  exact Set.ncard_sdiff_singleton_add_one hv

/-! ## The separator identity (14) -/

/-- The exterior pinning `τ_ξ` on `Λ ∪ B_r(v)`: `ξ` on the shell `S_r(v)`, `τ` elsewhere. -/
def s3ExtPin (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) : V → Fin q :=
  fun w => if h : w ∈ s3Shell G Λ v r then ξ ⟨w, h⟩ else τ w

/-- The local coloring used by `D_{c,ξ}`: `τ` on `Λ`, `c` at `v`, `φ` on `U`, `ξ` on `S`. -/
def s3LocCol (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) : V → Fin q :=
  fun w => if hS : w ∈ s3Shell G Λ v r then ξ ⟨w, hS⟩
    else if hU : w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v then φ ⟨w, hU⟩
    else if w = v then c else τ w

/-- The exponent of `D_{c,ξ}`: monochromatic edges `e ⊆ Λ ∪ B_r(v)` with `e ⊄ Λ ∪ {v}`. -/
def s3LocExp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) : ℕ :=
  {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
      ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φ)).IsDiag}.ncard

/-- The interior polynomial `D_{c,ξ}` of (14). -/
def s3D (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) : Polynomial ℂ :=
  ∑ φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q,
    Polynomial.X ^ s3LocExp G Λ τ v r c ξ φ

/-! ### Splitting a child coloring into interior, shell and exterior parts -/

theorem s3aux_shell_free {G : SimpleGraph V} {Λ : Set V} {v : V} (hv : v ∉ Λ) {r : ℕ} {w : V}
    (hw : w ∈ s3Shell G Λ v r) : w ∉ childSet Λ v := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · rw [h] at hw; exact hw.2 (s3_mem_ball_zero G Λ v (r - 1))
  · exact s3_ball_subset_free G hv r hw.1 h

theorem s3aux_inner_free {G : SimpleGraph V} {Λ : Set V} {v : V} (hv : v ∉ Λ) {r : ℕ} {w : V}
    (hw : w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v) : w ∉ childSet Λ v := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · exact hw.2 h
  · exact s3_ball_subset_free G hv (r - 1) hw.1 h

theorem s3aux_ext_free {G : SimpleGraph V} {Λ : Set V} {v : V} {r : ℕ} {w : V}
    (hw : w ∉ Λ ∪ s3Ball G Λ v r) : w ∉ childSet Λ v := by
  intro h
  rcases Set.mem_insert_iff.mp h with h | h
  · rw [h] at hw; exact hw (Or.inr (s3_mem_ball_zero G Λ v r))
  · exact hw (Or.inl h)

theorem s3aux_rest_free {G : SimpleGraph V} {Λ : Set V} {v : V} {r : ℕ} {w : V}
    (hw : w ∉ childSet Λ v) (hS : w ∉ s3Shell G Λ v r)
    (hU : ¬ (w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v)) : w ∉ Λ ∪ s3Ball G Λ v r := by
  rintro (h | h)
  · exact hw (Set.mem_insert_of_mem _ h)
  · by_cases hm : w ∈ s3Ball G Λ v (r - 1)
    · exact hU ⟨hm, fun h' => hw (by rw [h']; exact Set.mem_insert _ _)⟩
    · exact hS ⟨h, hm⟩

/-- Child colorings `↔` (shell, interior, exterior) colorings. -/
def s3aux_sepEquiv (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {v : V} (hv : v ∉ Λ) (r : ℕ) :
    ({u // u ∉ childSet Λ v} → Fin q) ≃
      ({w // w ∈ s3Shell G Λ v r} → Fin q) ×
        (({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) ×
          ({u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q)) where
  toFun φ := (fun s => φ ⟨s.1, s3aux_shell_free hv s.2⟩,
    fun u => φ ⟨u.1, s3aux_inner_free hv u.2⟩, fun x => φ ⟨x.1, s3aux_ext_free x.2⟩)
  invFun t u := if hS : u.1 ∈ s3Shell G Λ v r then t.1 ⟨u.1, hS⟩
    else if hU : u.1 ∈ s3Ball G Λ v (r - 1) ∧ u.1 ≠ v then t.2.1 ⟨u.1, hU⟩
    else t.2.2 ⟨u.1, s3aux_rest_free u.2 hS hU⟩
  left_inv φ := by
    funext u
    dsimp only
    split_ifs <;> rfl
  right_inv t := by
    rcases t with ⟨ξ, φU, φE⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext s
      simp [s.2]
    · funext u
      have h1 : u.1 ∉ s3Shell G Λ v r := fun h => h.2 u.2.1
      simp [h1, u.2]
    · funext x
      have h1 : x.1 ∉ s3Shell G Λ v r := fun h => x.2 (Or.inr h.1)
      have h2 : ¬ (x.1 ∈ s3Ball G Λ v (r - 1) ∧ x.1 ≠ v) :=
        fun h => x.2 (Or.inr (s3_ball_mono G Λ v (Nat.sub_le r 1) h.1))
      simp [h1, h2]

/-- The exponent splits into the interior and the exterior exponents. -/
theorem s3aux_sep_exp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (φU : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q)
    (φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q) :
    pinExp G (childSet Λ v) (childPin τ v c) ((s3aux_sepEquiv G Λ hv r).symm (ξ, φU, φE)) =
      s3LocExp G Λ τ v r c ξ φU +
        pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE := by
  set φ := (s3aux_sepEquiv G Λ hv r).symm (ξ, φU, φE) with hφ
  set σ := extend (childSet Λ v) (childPin τ v c) φ with hσ
  have hBr : s3Ball G Λ v (r - 1 + 1) = s3Ball G Λ v r := by rw [Nat.sub_add_cancel hr]
  have hBsub : s3Ball G Λ v (r - 1) ⊆ s3Ball G Λ v r := s3_ball_mono G Λ v (Nat.sub_le r 1)
  -- (i) `σ` agrees with the local coloring on `Λ ∪ B_r`
  have hloc : ∀ w ∈ Λ ∪ s3Ball G Λ v r, σ w = s3LocCol G Λ τ v r c ξ φU w := by
    intro w hw
    by_cases hwΛ : w ∈ Λ
    · have hwv : w ≠ v := fun h => hv (h ▸ hwΛ)
      have hwS : w ∉ s3Shell G Λ v r := fun h => s3_ball_subset_free G hv r h.1 hwΛ
      have hwU : ¬ (w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v) :=
        fun h => s3_ball_subset_free G hv (r - 1) h.1 hwΛ
      have hwc : w ∈ childSet Λ v := Set.mem_insert_of_mem _ hwΛ
      have hwB' : w ∉ s3Ball G Λ v (r - 1) := fun h => s3_ball_subset_free G hv (r - 1) h hwΛ
      simp [hσ, extend, hwc, childPin, Function.update_of_ne hwv, s3LocCol, hwS, hwB', hwv]
    · have hwB : w ∈ s3Ball G Λ v r := hw.resolve_left hwΛ
      by_cases hwv : w = v
      · rw [hwv]
        have hvc : v ∈ childSet Λ v := Set.mem_insert _ _
        have hvS : v ∉ s3Shell G Λ v r := fun h => h.2 (s3_mem_ball_zero G Λ v (r - 1))
        simp [hσ, extend, hvc, childPin, s3LocCol, hvS]
      · have hwc : w ∉ childSet Λ v := fun h => (Set.mem_insert_iff.mp h).elim hwv hwΛ
        by_cases hwS : w ∈ s3Shell G Λ v r
        · simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, s3LocCol, hwS]
        · have hwU : w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v :=
            ⟨by by_contra h; exact hwS ⟨hwB, h⟩, hwv⟩
          simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, s3LocCol, hwS, hwU]
  -- (ii) `σ` agrees with the exterior coloring off `B_{r-1}`
  have hext : ∀ w, w ∉ s3Ball G Λ v (r - 1) →
      σ w = extend (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE w := by
    intro w hw
    by_cases hwΛ : w ∈ Λ
    · have hwv : w ≠ v := fun h => hv (h ▸ hwΛ)
      have hwS : w ∉ s3Shell G Λ v r := fun h => s3_ball_subset_free G hv r h.1 hwΛ
      have hwc : w ∈ childSet Λ v := Set.mem_insert_of_mem _ hwΛ
      have hwL : w ∈ Λ ∪ s3Ball G Λ v r := Or.inl hwΛ
      simp [hσ, extend, hwc, childPin, Function.update_of_ne hwv, hwL, s3ExtPin, hwS]
    · have hwv : w ≠ v := fun h => hw (h ▸ s3_mem_ball_zero G Λ v (r - 1))
      have hwc : w ∉ childSet Λ v := fun h => (Set.mem_insert_iff.mp h).elim hwv hwΛ
      by_cases hwB : w ∈ s3Ball G Λ v r
      · have hwS : w ∈ s3Shell G Λ v r := ⟨hwB, hw⟩
        have hwL : w ∈ Λ ∪ s3Ball G Λ v r := Or.inr hwB
        simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, hwS, hwL, s3ExtPin]
      · have hwL : w ∉ Λ ∪ s3Ball G Λ v r := fun h => h.elim hwΛ hwB
        have hwS : w ∉ s3Shell G Λ v r := fun h => hwB h.1
        have hwU : ¬ (w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v) := fun h => hw h.1
        simp [hσ, extend, hwc, hφ, s3aux_sepEquiv, hwS, hwU, hwL]
  -- exterior edges avoid `B_{r-1}`
  have hfar : ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) →
      ∀ w ∈ e, w ∉ s3Ball G Λ v (r - 1) := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he hn w hw hwB
      rw [SimpleGraph.mem_edgeSet] at he
      have key : ∀ a b, G.Adj a b → a ∈ s3Ball G Λ v (r - 1) → b ∈ Λ ∪ s3Ball G Λ v r := by
        intro a b hab ha
        by_cases hbΛ : b ∈ Λ
        · exact Or.inl hbΛ
        · exact Or.inr (by rw [← hBr]; exact s3_ball_adj G Λ v (r - 1) ha hbΛ hab)
      have hxy : x ∈ Λ ∪ s3Ball G Λ v r ∧ y ∈ Λ ∪ s3Ball G Λ v r := by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨Or.inr (hBsub hwB), key _ _ he hwB⟩
        · exact ⟨key _ _ he.symm hwB, Or.inr (hBsub hwB)⟩
      exact hn fun u hu => (Sym2.mem_iff.mp hu).elim (fun h => h ▸ hxy.1) (fun h => h ▸ hxy.2)
  rw [s3aux_pinExp_eq, s3aux_pinExp_eq]
  have hsplit : {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map σ).IsDiag ∧
      ¬ (∀ w ∈ e, w ∈ childSet Λ v)} =
      {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
        ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φU)).IsDiag} ∪
      {e : Sym2 V | e ∈ G.edgeSet ∧
        (e.map (extend (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE)).IsDiag ∧
        ¬ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r)} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨he, hd, hn⟩
      by_cases hin : ∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r
      · refine Or.inl ⟨he, hin, hn, ?_⟩
        rwa [Sym2.map_congr (fun w hw => hloc w (hin w hw))] at hd
      · refine Or.inr ⟨he, ?_, hin⟩
        rwa [Sym2.map_congr (fun w hw => hext w (hfar e he hin w hw))] at hd
    · rintro (⟨he, hin, hn, hd⟩ | ⟨he, hd, hnin⟩)
      · refine ⟨he, ?_, hn⟩
        rwa [Sym2.map_congr (fun w hw => hloc w (hin w hw))]
      · refine ⟨he, ?_, fun h => hnin fun w hw => ?_⟩
        · rwa [Sym2.map_congr (fun w hw => hext w (hfar e he hnin w hw))]
        · rcases Set.mem_insert_iff.mp (h w hw) with h' | h'
          · rw [h']; exact Or.inr (s3_mem_ball_zero G Λ v r)
          · exact Or.inl h'
  have hdisj : Disjoint {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
        ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φU)).IsDiag}
      {e : Sym2 V | e ∈ G.edgeSet ∧
        (e.map (extend (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE)).IsDiag ∧
        ¬ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r)} :=
    Set.disjoint_left.mpr fun e h1 h2 => h2.2.2 h1.2.1
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rfl

/-- The fiber of a shell coloring `ξ`, in any commutative semiring. -/
theorem s3aux_fiber {R : Type*} [CommSemiring R] (y : R) (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) {v : V} (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    ∑ φ : {u // u ∉ childSet Λ v} → Fin q,
      (if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
        y ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) =
    (∑ φU : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q, y ^ s3LocExp G Λ τ v r c ξ φU) *
    (∑ φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q,
      y ^ pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE) := by
  rw [Fintype.sum_equiv (s3aux_sepEquiv G Λ hv r) _
    (fun t => if t.1 = ξ then
      y ^ pinExp G (childSet Λ v) (childPin τ v c) ((s3aux_sepEquiv G Λ hv r).symm t) else 0)
    (fun φ => by simp), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun φU _ => Finset.sum_congr rfl fun φE _ => ?_
  rw [s3aux_sep_exp G Λ τ hv hr c ξ φU φE, pow_add]

theorem s3aux_sep_sum {R : Type*} [CommSemiring R] (y : R) (G : SimpleGraph V) (Λ : Set V)
    {q : ℕ} (τ : V → Fin q) {v : V} (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) :
    ∑ φ : {u // u ∉ childSet Λ v} → Fin q, y ^ pinExp G (childSet Λ v) (childPin τ v c) φ =
      ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
        (∑ φU : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q,
          y ^ s3LocExp G Λ τ v r c ξ φU) *
        (∑ φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q,
          y ^ pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE) := by
  calc ∑ φ : {u // u ∉ childSet Λ v} → Fin q, y ^ pinExp G (childSet Λ v) (childPin τ v c) φ
      = ∑ φ : {u // u ∉ childSet Λ v} → Fin q, ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
          (if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
            y ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp
    _ = ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q, ∑ φ : {u // u ∉ childSet Λ v} → Fin q,
          (if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
            y ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun ξ _ => s3aux_fiber y G Λ τ hv hr c ξ

/-- The separator identity (14). -/
theorem s3_separator (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) :
    normPinnedPoly G (childSet Λ v) (childPin τ v c) =
      ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
        s3D G Λ τ v r c ξ * normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) := by
  unfold normPinnedPoly s3D
  rw [s3aux_sep_sum (Polynomial.X : Polynomial ℂ) G Λ τ hv hr c]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  exact s3aux_sum_inst _ _ _

/-- Real version of `D`. -/
def s3DAt (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) (x : ℝ) : ℝ :=
  ∑ φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q, x ^ s3LocExp G Λ τ v r c ξ φ

theorem s3_D_eval_real (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V)
    (r : ℕ) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) (x : ℝ) :
    (s3D G Λ τ v r c ξ).eval (x : ℂ) = (s3DAt G Λ τ v r c ξ x : ℂ) := by
  unfold s3D s3DAt
  rw [Polynomial.eval_finsetSum]
  push_cast
  simp

/-- Real separator identity. -/
theorem s3_separator_real (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) (x : ℝ) :
    normPinnedAt G (childSet Λ v) (childPin τ v c) x =
      ∑ ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
        s3DAt G Λ τ v r c ξ x * normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x := by
  unfold normPinnedAt s3DAt
  rw [s3aux_sep_sum x G Λ τ hv hr c]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  exact s3aux_sum_inst _ _ _

/-! ## Shell marginals and the shell-sum bound (13) -/

/-- The shell marginal `ν_c = ν_c^{(r)}` of (15) at a real base point `x`. -/
def s3Nu (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (x : ℝ) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) : ℝ :=
  s3DAt G Λ τ v r c ξ x * normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x /
    normPinnedAt G (childSet Λ v) (childPin τ v c) x

theorem s3_nu_dist (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x) :
    MarkovMixing.IsDist (s3Nu G Λ τ v r c x) := by
  refine ⟨fun ξ => div_nonneg (mul_nonneg (Finset.sum_nonneg fun φ _ => pow_nonneg hx _)
    (s3_normPinnedAt_nonneg _ _ _ hx)) hpos.le, ?_⟩
  unfold s3Nu
  rw [← Finset.sum_div, ← s3_separator_real G Λ τ hv hr c x, div_self hpos.ne']

/-! ### Couplings (helpers copied from the Lemma 4.2 solution) and pushforwards -/

section s3aux_transport

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem s3aux_W_le_cost {ρ : Ω → Ω → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : Ω → ℝ}
    {π : Ω × Ω → ℝ} (hπ : MarkovMixing.IsCoupling μ ν π) :
    MarkovMixing.transportDist ρ μ ν ≤ ∑ p : Ω × Ω, ρ p.1 p.2 * π p := by
  unfold MarkovMixing.transportDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)
  · exact ⟨π, hπ, rfl⟩

theorem s3aux_prod_coupling {μ ν : Ω → ℝ} (hμ : MarkovMixing.IsDist μ)
    (hν : MarkovMixing.IsDist ν) :
    MarkovMixing.IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hν.2, hμ.2]
  · intro x
    simp [← Finset.mul_sum, hν.2]
  · intro y
    simp [← Finset.sum_mul, hμ.2]

theorem s3aux_exists_coupling_lt (ρ : Ω → Ω → ℝ) {μ ν : Ω → ℝ} (hμ : MarkovMixing.IsDist μ)
    (hν : MarkovMixing.IsDist ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Ω × Ω → ℝ, MarkovMixing.IsCoupling μ ν π ∧
      ∑ p : Ω × Ω, ρ p.1 p.2 * π p < MarkovMixing.transportDist ρ μ ν + ε := by
  have hne : ({e : ℝ | ∃ π : Ω × Ω → ℝ, MarkovMixing.IsCoupling μ ν π ∧
      e = ∑ p : Ω × Ω, ρ p.1 p.2 * π p}).Nonempty :=
    ⟨_, _, s3aux_prod_coupling hμ hν, rfl⟩
  obtain ⟨e, ⟨π, hπ, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨π, hπ, he⟩

/-- Pushing a coupling forward along `f` bounds the transport cost of the image laws. -/
theorem s3aux_W_push_le {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (ρ : Ξ → Ξ → ℝ) (hρ : ∀ a b, 0 ≤ ρ a b) (f : Ω → Ξ) {μ μ' : Ω → ℝ} {π : Ω × Ω → ℝ}
    (hπ : MarkovMixing.IsCoupling μ μ' π) {ν ν' : Ξ → ℝ}
    (hν : ∀ ξ, ν ξ = ∑ φ, if f φ = ξ then μ φ else 0)
    (hν' : ∀ ξ, ν' ξ = ∑ φ, if f φ = ξ then μ' φ else 0) :
    MarkovMixing.transportDist ρ ν ν' ≤ ∑ p : Ω × Ω, ρ (f p.1) (f p.2) * π p := by
  have hsingle : ∀ (p : Ω × Ω) (w : Ξ × Ξ → ℝ),
      ∑ t : Ξ × Ξ, w t * (if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) =
        w (f p.1, f p.2) * π p := by
    intro p w
    rw [Finset.sum_eq_single (f p.1, f p.2)]
    · simp
    · intro t _ ht
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact ht (Prod.ext h1.symm h2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoup : MarkovMixing.IsCoupling ν ν'
      (fun t => ∑ p : Ω × Ω, if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) := by
    refine ⟨⟨fun t => Finset.sum_nonneg fun p _ => ?_, ?_⟩, ?_, ?_⟩
    · split_ifs
      · exact hπ.1.1 p
      · exact le_refl 0
    · rw [Finset.sum_comm, ← hπ.1.2]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := hsingle p (fun _ => 1)
      simp only [one_mul] at this
      exact this
    · intro ξ
      rw [hν ξ]
      calc ∑ y : Ξ, ∑ p : Ω × Ω, (if f p.1 = (ξ, y).1 ∧ f p.2 = (ξ, y).2 then π p else 0)
          = ∑ p : Ω × Ω, if f p.1 = ξ then π p else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h : f p.1 = ξ
            · rw [if_pos h, Finset.sum_eq_single (f p.2)]
              · simp [h]
              · intro b _ hb
                rw [if_neg]
                rintro ⟨-, h2⟩
                exact hb h2.symm
              · intro hh; exact absurd (Finset.mem_univ _) hh
            · rw [if_neg h]
              exact Finset.sum_eq_zero fun b _ => if_neg fun h' => h h'.1
        _ = ∑ φ, if f φ = ξ then μ φ else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun φ _ => ?_
            by_cases h : f φ = ξ
            · simp only [if_pos h]; exact hπ.2.1 φ
            · simp [h]
    · intro ξ'
      rw [hν' ξ']
      calc ∑ x : Ξ, ∑ p : Ω × Ω, (if f p.1 = (x, ξ').1 ∧ f p.2 = (x, ξ').2 then π p else 0)
          = ∑ p : Ω × Ω, if f p.2 = ξ' then π p else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h : f p.2 = ξ'
            · rw [if_pos h, Finset.sum_eq_single (f p.1)]
              · simp [h]
              · intro b _ hb
                rw [if_neg]
                rintro ⟨h1, -⟩
                exact hb h1.symm
              · intro hh; exact absurd (Finset.mem_univ _) hh
            · rw [if_neg h]
              exact Finset.sum_eq_zero fun b _ => if_neg fun h' => h h'.2
        _ = ∑ φ, if f φ = ξ' then μ' φ else 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun φ' _ => ?_
            by_cases h : f φ' = ξ'
            · simp only [if_pos h]; exact hπ.2.2 φ'
            · simp [h]
  calc MarkovMixing.transportDist ρ ν ν'
      ≤ ∑ t : Ξ × Ξ, ρ t.1 t.2 *
          (∑ p : Ω × Ω, if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) :=
        s3aux_W_le_cost hρ hcoup
    _ = ∑ p : Ω × Ω, ∑ t : Ξ × Ξ, ρ t.1 t.2 *
          (if f p.1 = t.1 ∧ f p.2 = t.2 then π p else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ p : Ω × Ω, ρ (f p.1) (f p.2) * π p :=
        Finset.sum_congr rfl fun p _ => hsingle p (fun t => ρ t.1 t.2)

end s3aux_transport

theorem s3aux_ham_eq {α : Type*} [Fintype α] {q : ℕ} (σ σ' : α → Fin q) :
    ham σ σ' = ((Finset.univ.filter fun u => σ u ≠ σ' u).card : ℝ) := by
  unfold ham
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

/-- The Hamming distances on the disjoint shells add up to at most the full distance. -/
theorem s3aux_ham_shells (G : SimpleGraph V) (Λ : Set V) {q : ℕ} {v : V} (hv : v ∉ Λ) (L : ℕ)
    (φ φ' : {u // u ∉ childSet Λ v} → Fin q) :
    ∑ r ∈ Finset.Icc 2 (L + 1),
        ham (s3aux_sepEquiv G Λ hv r φ).1 (s3aux_sepEquiv G Λ hv r φ').1 ≤ ham φ φ' := by
  simp only [s3aux_ham_eq]
  have h1 : ∀ r, ((Finset.univ.filter fun s : {w // w ∈ s3Shell G Λ v r} =>
      (s3aux_sepEquiv G Λ hv r φ).1 s ≠ (s3aux_sepEquiv G Λ hv r φ').1 s).card : ℝ) ≤
      ((Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
        u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card : ℝ) := by
    intro r
    have hle : (Finset.univ.filter fun s : {w // w ∈ s3Shell G Λ v r} =>
        (s3aux_sepEquiv G Λ hv r φ).1 s ≠ (s3aux_sepEquiv G Λ hv r φ').1 s).card ≤
        (Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
          u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card :=
      Finset.card_le_card_of_injOn
        (fun s : {w // w ∈ s3Shell G Λ v r} =>
          (⟨s.1, s3aux_shell_free hv s.2⟩ : {u // u ∉ childSet Λ v}))
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, (Finset.mem_filter.mp hs).2⟩)
        (fun s _ s' _ h => Subtype.ext (congrArg Subtype.val h :))
    exact_mod_cast hle
  have h2 : ∑ r ∈ Finset.Icc 2 (L + 1), (Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
        u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card =
      ((Finset.Icc 2 (L + 1)).biUnion fun r => Finset.univ.filter
        fun u : {u // u ∉ childSet Λ v} => u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card := by
    refine (Finset.card_biUnion ?_).symm
    intro r _ r' _ hrr'
    exact Finset.disjoint_left.mpr fun u hu hu' =>
      Set.disjoint_left.mp (s3_shell_disjoint G Λ v hrr') (Finset.mem_filter.mp hu).2.1
        (Finset.mem_filter.mp hu').2.1
  have h3 : ((Finset.Icc 2 (L + 1)).biUnion fun r => Finset.univ.filter
        fun u : {u // u ∉ childSet Λ v} => u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card ≤
      (Finset.univ.filter fun u => φ u ≠ φ' u).card := by
    apply Finset.card_le_card
    intro u hu
    obtain ⟨r, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
  calc _ ≤ ∑ r ∈ Finset.Icc 2 (L + 1), ((Finset.univ.filter fun u : {u // u ∉ childSet Λ v} =>
        u.1 ∈ s3Shell G Λ v r ∧ φ u ≠ φ' u).card : ℝ) := Finset.sum_le_sum fun r _ => h1 r
    _ ≤ _ := by
        rw [← Nat.cast_sum, h2]
        exact_mod_cast h3

theorem s3aux_childLaw_dist (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V)
    (c : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hc : 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x) :
    MarkovMixing.IsDist (childLaw G Λ τ v c x) := by
  refine ⟨fun φ => div_nonneg (pow_nonneg hx _) hc.le, ?_⟩
  unfold childLaw pinnedGibbs
  rw [← Finset.sum_div]
  exact div_self hc.ne'

theorem s3aux_nu_push (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q) (x : ℝ)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    s3Nu G Λ τ v r c x ξ =
      ∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then childLaw G Λ τ v c x φ else 0 := by
  have hfib := s3aux_fiber x G Λ τ hv hr c ξ
  have hZ : normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) x =
      ∑ φE : {u // u ∉ Λ ∪ s3Ball G Λ v r} → Fin q,
        x ^ pinExp G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) φE := by
    unfold normPinnedAt
    exact s3aux_sum_inst _ _ _
  have hdiv : (∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then childLaw G Λ τ v c x φ else 0) =
      (∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then
        x ^ pinExp G (childSet Λ v) (childPin τ v c) φ else 0) /
        normPinnedAt G (childSet Λ v) (childPin τ v c) x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold childLaw pinnedGibbs
    split_ifs <;> simp
  rw [hdiv, hfib]
  unfold s3Nu
  rw [hZ]
  rfl

/-- (13): the shell marginals of the two child laws over the `L` shells `r = 2, …, L+1` have
total Hamming transport cost at most `W_{1,Ham}` of the child laws. -/
theorem s3_shell_sum (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) (a b : Fin q) {x : ℝ} (hx : 0 ≤ x)
    (hpa : 0 < normPinnedAt G (childSet Λ v) (childPin τ v a) x)
    (hpb : 0 < normPinnedAt G (childSet Λ v) (childPin τ v b) x) (L : ℕ) :
    ∑ r ∈ Finset.Icc 2 (L + 1),
        MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
          (s3Nu G Λ τ v r b x) ≤
      childW1 G Λ τ v a b x := by
  have hdist : ∀ c, 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) x →
      MarkovMixing.IsDist (childLaw G Λ τ v c x) :=
    fun c hc => s3aux_childLaw_dist G Λ τ v c hx hc
  have hpush : ∀ c, ∀ r, 1 ≤ r → ∀ ξ, s3Nu G Λ τ v r c x ξ =
      ∑ φ, if (s3aux_sepEquiv G Λ hv r φ).1 = ξ then childLaw G Λ τ v c x φ else 0 :=
    fun c r hr ξ => s3aux_nu_push G Λ τ hv hr c x ξ
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨π, hπ, hcost⟩ :=
    s3aux_exists_coupling_lt (fun σ σ' => ham σ σ') (hdist a hpa) (hdist b hpb) hε
  calc ∑ r ∈ Finset.Icc 2 (L + 1),
        MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a x)
          (s3Nu G Λ τ v r b x)
      ≤ ∑ r ∈ Finset.Icc 2 (L + 1), ∑ p, ham (s3aux_sepEquiv G Λ hv r p.1).1
          (s3aux_sepEquiv G Λ hv r p.2).1 * π p := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := le_trans (by norm_num) (Finset.mem_Icc.mp hr).1
        exact s3aux_W_push_le _ (fun _ _ => Nat.cast_nonneg _)
          (fun φ => (s3aux_sepEquiv G Λ hv r φ).1)
          hπ (hpush a r hr1) (hpush b r hr1)
    _ = ∑ p, (∑ r ∈ Finset.Icc 2 (L + 1), ham (s3aux_sepEquiv G Λ hv r p.1).1
          (s3aux_sepEquiv G Λ hv r p.2).1) * π p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ p, ham p.1 p.2 * π p := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (s3aux_ham_shells G Λ hv L p.1 p.2) (hπ.1.1 p)
    _ < childW1 G Λ τ v a b x + ε := hcost

/-! ## Exterior instances are one-vertex children of a smaller instance -/

/-- For a shell vertex `w` and a shell coloring `ξ`, the exterior instance of `ξ` and that of
`update ξ w b` are the two children at `w` of the instance `((Λ ∪ B_r) \ {w}, τ_ξ)`, which has
fewer free vertices than `(Λ, τ)`. -/
theorem s3_ext_child (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q)
    (w : {w // w ∈ s3Shell G Λ v r}) (b : Fin q) :
    w.1 ∉ (Λ ∪ s3Ball G Λ v r) \ {w.1} ∧
    normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r (Function.update ξ w b)) =
      normPinnedPoly G (childSet ((Λ ∪ s3Ball G Λ v r) \ {w.1}) w.1)
        (childPin (s3ExtPin G Λ τ v r ξ) w.1 b) ∧
    normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r (Function.update ξ w b)) =
      normPinnedAt G (childSet ((Λ ∪ s3Ball G Λ v r) \ {w.1}) w.1)
        (childPin (s3ExtPin G Λ τ v r ξ) w.1 b) ∧
    Fintype.card {u // u ∉ (Λ ∪ s3Ball G Λ v r) \ {w.1}} + 1 ≤
      Fintype.card {u // u ∉ Λ} := by
  have hwS : w.1 ∈ s3Shell G Λ v r := w.2
  have hwB : w.1 ∈ s3Ball G Λ v r := hwS.1
  have hset : childSet ((Λ ∪ s3Ball G Λ v r) \ {w.1}) w.1 = Λ ∪ s3Ball G Λ v r := by
    ext u
    simp only [childSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · rw [h]; exact Or.inr hwB
      · exact h
    · intro h
      by_cases hu : u = w.1
      · exact Or.inl hu
      · exact Or.inr ⟨h, hu⟩
  have hpin : s3ExtPin G Λ τ v r (Function.update ξ w b) =
      childPin (s3ExtPin G Λ τ v r ξ) w.1 b := by
    funext u
    by_cases hu : u = w.1
    · subst hu
      simp [s3ExtPin, childPin, hwS]
    · rw [childPin, Function.update_of_ne hu]
      unfold s3ExtPin
      by_cases huS : u ∈ s3Shell G Λ v r
      · rw [dif_pos huS, dif_pos huS, Function.update_of_ne]
        intro h
        exact hu (congrArg Subtype.val h)
      · rw [dif_neg huS, dif_neg huS]
  refine ⟨fun h => h.2 rfl, by rw [hset, hpin], by rw [hset, hpin], ?_⟩
  rw [s3aux_card_free, s3aux_card_free, ← Set.ncard_sdiff_singleton_add_one (show v ∈ Λᶜ from hv)]
  have hsub : ((Λ ∪ s3Ball G Λ v r) \ {w.1})ᶜ ⊆ Λᶜ \ {v} := by
    intro u hu
    have hu' : u ∈ Λ ∪ s3Ball G Λ v r → u = w.1 := fun h => by
      by_contra hne
      exact hu ⟨h, hne⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have huw := hu' (Or.inl h)
      rw [huw] at h
      exact s3_ball_subset_free G hv r hwB h
    · have huv : u = v := h
      have huw := hu' (Or.inr (by rw [huv]; exact s3_mem_ball_zero G Λ v r))
      rw [← huw, huv] at hwS
      exact s3_not_mem_shell G Λ v hr hwS
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- The exterior instance has fewer free vertices than the child. -/
theorem s3_card_ext (G : SimpleGraph V) (Λ : Set V) {v : V} (hv : v ∉ Λ) (r : ℕ) :
    Fintype.card {u // u ∉ Λ ∪ s3Ball G Λ v r} + 1 ≤ Fintype.card {u // u ∉ Λ} := by
  rw [s3aux_card_free, s3aux_card_free, ← Set.ncard_sdiff_singleton_add_one (show v ∈ Λᶜ from hv)]
  have hsub : (Λ ∪ s3Ball G Λ v r)ᶜ ⊆ Λᶜ \ {v} := by
    intro u hu
    refine ⟨fun h => hu (Or.inl h), fun h => hu (Or.inr ?_)⟩
    have huv : u = v := h
    rw [huv]
    exact s3_mem_ball_zero G Λ v r
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-! ## Local bounds on `D_{c,ξ}` -/

/-- Number of terms and degree of `D_{c,ξ}`: at most `q^((Δ+1)^r)` colorings of `U`, each
exponent at most `Δ (Δ+1)^r`. -/
theorem s3_D_shape (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ) (Λ : Set V) {q : ℕ}
    (hq : 0 < q) (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    Fintype.card ({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) ≤ q ^ ((Δ + 1) ^ r) ∧
    ∀ φ, s3LocExp G Λ τ v r c ξ φ ≤ Δ * (Δ + 1) ^ r := by
  constructor
  · rw [Fintype.card_fun, Fintype.card_fin]
    apply Nat.pow_le_pow_right hq
    calc Fintype.card {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v}
        ≤ Fintype.card {w // w ∈ s3Ball G Λ v (r - 1)} :=
          Fintype.card_le_of_injective (fun u => ⟨u.1, u.2.1⟩)
            (fun a b h => Subtype.ext (congrArg Subtype.val h :))
      _ = (s3Ball G Λ v (r - 1)).ncard := by rw [Fintype.card_eq_nat_card]; rfl
      _ ≤ (Δ + 1) ^ (r - 1) := s3_ball_card G Δ hG Λ v (r - 1)
      _ ≤ (Δ + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le r 1)
  · intro φ
    unfold s3LocExp
    have hsub : {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ ∪ s3Ball G Λ v r) ∧
        ¬ (∀ w ∈ e, w ∈ insert v Λ) ∧ (e.map (s3LocCol G Λ τ v r c ξ φ)).IsDiag} ⊆
        ⋃ u ∈ (s3Ball G Λ v r).toFinset, G.incidenceSet u := by
      rintro e ⟨he, hin, hn, -⟩
      push Not at hn
      obtain ⟨w, hw, hwn⟩ := hn
      have hwB : w ∈ s3Ball G Λ v r :=
        (hin w hw).resolve_left (fun h => hwn (Set.mem_insert_of_mem _ h))
      exact Set.mem_biUnion (Set.mem_toFinset.mpr hwB) ⟨he, hw⟩
    calc _ ≤ (⋃ u ∈ (s3Ball G Λ v r).toFinset, G.incidenceSet u).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ u ∈ (s3Ball G Λ v r).toFinset, (G.incidenceSet u).ncard :=
          Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _u ∈ (s3Ball G Λ v r).toFinset, Δ := Finset.sum_le_sum fun u _ => by
          rw [← Nat.card_coe_set_eq, Nat.card_congr (G.incidenceSetEquivNeighborSet u),
            Nat.card_coe_set_eq]
          exact hG u
      _ = (s3Ball G Λ v r).ncard * Δ := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ (Δ + 1) ^ r * Δ := Nat.mul_le_mul_right _ (s3_ball_card G Δ hG Λ v r)
      _ = Δ * (Δ + 1) ^ r := mul_comm _ _

theorem s3aux_pow_sub_le {x z : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z - x‖ ≤ 1) {m M : ℕ} (hm : m ≤ M) :
    ‖z ^ m - x ^ m‖ ≤ (M : ℝ) * 2 ^ M * ‖z - x‖ := by
  have hz2 : ‖z‖ ≤ 2 := by
    calc ‖z‖ = ‖(z - x) + x‖ := by ring_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖∑ i ∈ Finset.range m, z ^ i * x ^ (m - 1 - i)‖
      ≤ ∑ i ∈ Finset.range m, ‖z ^ i * x ^ (m - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, (2 : ℝ) ^ M := Finset.sum_le_sum fun i hi => by
        rw [norm_mul, norm_pow, norm_pow]
        have hi' : i ≤ M := (Finset.mem_range.mp hi).le.trans hm
        calc ‖z‖ ^ i * ‖x‖ ^ (m - 1 - i) ≤ 2 ^ i * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz2 i)
                (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (by positivity)
          _ ≤ 2 ^ M := by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) hi'
    _ = m * 2 ^ M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ M * 2 ^ M := by gcongr

/-- Generic perturbation bound for `P = Σ_{φ ∈ ι} X^{e φ}` near a point of the unit disc. -/
theorem s3_sumpow_perturb {ι : Type*} [Fintype ι] (e : ι → ℕ) (K M : ℕ)
    (hK : Fintype.card ι ≤ K) (hM : ∀ i, e i ≤ M) {x z : ℂ} (hx : ‖x‖ ≤ 1)
    (hz : ‖z - x‖ ≤ 1) :
    ‖(∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval z - (∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval x‖
      ≤ (K : ℝ) * M * 2 ^ M * ‖z - x‖ := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib]
  have hnn : 0 ≤ (M : ℝ) * 2 ^ M * ‖z - x‖ := by positivity
  calc ‖∑ i, (z ^ e i - x ^ e i)‖ ≤ ∑ i, ‖z ^ e i - x ^ e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, (M : ℝ) * 2 ^ M * ‖z - x‖ :=
        Finset.sum_le_sum fun i _ => s3aux_pow_sub_le hx hz (hM i)
    _ = Fintype.card ι * ((M : ℝ) * 2 ^ M * ‖z - x‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * ((M : ℝ) * 2 ^ M * ‖z - x‖) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hnn
    _ = _ := by ring

/-- Generic lower bound at a real point of `[δ, 1]`. -/
theorem s3_sumpow_lower {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℕ) (M : ℕ)
    (hM : ∀ i, e i ≤ M) {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc δ 1) :
    δ ^ M ≤ ∑ i, x ^ e i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hx0 : 0 < x := lt_of_lt_of_le hδ hx.1
  calc δ ^ M ≤ x ^ M := pow_le_pow_left₀ hδ.le hx.1 M
    _ ≤ x ^ e i₀ := pow_le_pow_of_le_one hx0.le hx.2 (hM i₀)
    _ ≤ ∑ i, x ^ e i := Finset.single_le_sum (f := fun i => x ^ e i)
        (fun i _ => pow_nonneg hx0.le _) (Finset.mem_univ i₀)

/-- Generic bound near `0`: `|P(z) − P(0)| ≤ |ι| |z|` for `|z| ≤ 1`. -/
theorem s3_sumpow_zero {ι : Type*} [Fintype ι] (e : ι → ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval z - (∑ i, Polynomial.X ^ e i : Polynomial ℂ).eval 0‖
      ≤ (Fintype.card ι : ℝ) * ‖z‖ := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (z ^ e i - 0 ^ e i)‖ ≤ ∑ i, ‖z ^ e i - 0 ^ e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖z‖ := Finset.sum_le_sum fun i _ => by
        rcases Nat.eq_zero_or_pos (e i) with h | h
        · rw [h]; simp
        · rw [zero_pow h.ne', sub_zero, norm_pow]
          calc ‖z‖ ^ e i ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hz h
            _ = ‖z‖ := pow_one _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `D_{c,ξ}(0)` is a natural number (the number of hard-feasible interior colorings). -/
theorem s3_DAt_zero_nat (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V)
    (r : ℕ) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    ∃ k : ℕ, s3DAt G Λ τ v r c ξ 0 = k := by
  refine ⟨∑ φ : {w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q,
    0 ^ s3LocExp G Λ τ v r c ξ φ, ?_⟩
  unfold s3DAt
  push_cast
  rfl

/-! ## Continued logarithms of the exterior ratios (branch uniqueness, abstract form) -/

/-- Branch uniqueness on a ball: a continuous `k` with `exp ∘ k = 1` and `k x₀ = 0` is `0`. -/
theorem s3aux_log_unique {x₀ : ℂ} {ε : ℝ} {k : ℂ → ℂ} (hk : ContinuousOn k (Metric.ball x₀ ε))
    (h0 : k x₀ = 0) (h1 : ∀ z ∈ Metric.ball x₀ ε, Complex.exp (k z) = 1) :
    ∀ z ∈ Metric.ball x₀ ε, k z = 0 := by
  intro z hz
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hfc : ContinuousOn (fun w => (k w / (2 * Real.pi * Complex.I)).re) (Metric.ball x₀ ε) :=
    Complex.continuous_re.comp_continuousOn (hk.div_const _)
  have hint : ∀ w ∈ Metric.ball x₀ ε, ∃ n : ℤ, k w = n * (2 * Real.pi * Complex.I) ∧
      (k w / (2 * Real.pi * Complex.I)).re = n := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h1 w hw)
    refine ⟨n, hn, ?_⟩
    rw [hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
    simp
  have hpre : IsPreconnected (Metric.ball x₀ ε) := (convex_ball x₀ ε).isPreconnected
  have hnoint : ∀ w ∈ Metric.ball x₀ ε, ∀ m : ℤ,
      (k w / (2 * Real.pi * Complex.I)).re = (m : ℝ) + 1 / 2 → False := by
    intro w hw m hm
    obtain ⟨m', -, hm'⟩ := hint w hw
    rw [hm'] at hm
    have h2 : (2 * m' : ℝ) = 2 * m + 1 := by linarith
    have h3 : 2 * m' = 2 * m + 1 := by exact_mod_cast h2
    omega
  obtain ⟨n, hn, hfn⟩ := hint z hz
  have hf0 : (k x₀ / (2 * Real.pi * Complex.I)).re = 0 := by simp [h0]
  by_contra hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact hne hn
  rcases lt_or_gt_of_ne hn0 with hlt | hgt
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hmem : ((-1 : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc ((k z / (2 * Real.pi * Complex.I)).re)
        ((k x₀ / (2 * Real.pi * Complex.I)).re) := by
      rw [hfn, hf0]; constructor <;> push_cast <;> linarith
    obtain ⟨w, hw, hfw⟩ := hpre.intermediate_value hz hx₀ hfc hmem
    exact hnoint w hw (-1) hfw
  · have hge : (1 : ℝ) ≤ n := by exact_mod_cast hgt
    have hmem : ((0 : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc ((k x₀ / (2 * Real.pi * Complex.I)).re)
        ((k z / (2 * Real.pi * Complex.I)).re) := by
      rw [hfn, hf0]; constructor <;> push_cast <;> linarith
    obtain ⟨w, hw, hfw⟩ := hpre.intermediate_value hx₀ hz hfc hmem
    exact hnoint w hw 0 hfw

/-- Abstract exterior-response lemma. `F ξ` is the exterior ratio
`Ẑ^{τ_ξ}(z)/Ẑ^{τ_ξ}(x₀)` of the shell coloring `ξ`; `hstep` is the inductive one-vertex response
bound (a continued logarithm of `F (update ξ w b) / F ξ` of modulus `≤ α` on the disc). Then
there is a family of continued logarithms `h ξ` (all vanishing at `x₀`) whose differences are the
logarithms of the ratios and are `α`-Lipschitz for the Hamming distance (paper: "Summing along a
Hamming path", with branch uniqueness on the connected disc). -/
theorem s3_ext_log {S : Type*} [Fintype S] [DecidableEq S] {q : ℕ} (F : (S → Fin q) → ℂ → ℂ)
    (x₀ : ℂ) (ε α : ℝ) (hα : 0 ≤ α)
    (hcont : ∀ ξ, ContinuousOn (F ξ) (Metric.ball x₀ ε))
    (hne : ∀ ξ, ∀ z ∈ Metric.ball x₀ ε, F ξ z ≠ 0)
    (h1 : ∀ ξ, F ξ x₀ = 1)
    (hstep : ∀ (ξ : S → Fin q) (w : S) (b : Fin q), ∃ g : ℂ → ℂ,
      ContinuousOn g (Metric.ball x₀ ε) ∧ g x₀ = 0 ∧
      ∀ z ∈ Metric.ball x₀ ε,
        Complex.exp (g z) = F (Function.update ξ w b) z / F ξ z ∧ ‖g z‖ ≤ α) :
    ∃ h : (S → Fin q) → ℂ → ℂ,
      (∀ ξ, ContinuousOn (h ξ) (Metric.ball x₀ ε) ∧ h ξ x₀ = 0) ∧
      ∀ z ∈ Metric.ball x₀ ε, ∀ ξ ξ',
        Complex.exp (h ξ z - h ξ' z) = F ξ z / F ξ' z ∧ ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  rcases isEmpty_or_nonempty (S → Fin q) with hE | ⟨⟨ξ₀⟩⟩
  · exact ⟨fun _ _ => 0, fun ξ => (hE.false ξ).elim, fun z _ ξ => (hE.false ξ).elim⟩
  choose g hgc hg0 hg using hstep
  -- a continuous logarithm of `F ξ / F ξ₀`, built along a path of single-coordinate changes
  have hex : ∀ ξ : S → Fin q, ∃ L : ℂ → ℂ, ContinuousOn L (Metric.ball x₀ ε) ∧ L x₀ = 0 ∧
      ∀ z ∈ Metric.ball x₀ ε, Complex.exp (L z) = F ξ z / F ξ₀ z := by
    suffices H : ∀ n : ℕ, ∀ ξ : S → Fin q,
        (Finset.univ.filter fun s => ξ s ≠ ξ₀ s).card = n →
        ∃ L : ℂ → ℂ, ContinuousOn L (Metric.ball x₀ ε) ∧ L x₀ = 0 ∧
          ∀ z ∈ Metric.ball x₀ ε, Complex.exp (L z) = F ξ z / F ξ₀ z from
      fun ξ => H _ ξ rfl
    intro n
    induction n with
    | zero =>
      intro ξ hξ
      have hξξ : ξ = ξ₀ := by
        funext s
        by_contra hs
        have hmem : s ∈ Finset.univ.filter fun s => ξ s ≠ ξ₀ s := by simp [hs]
        rw [Finset.card_eq_zero.mp hξ] at hmem
        simp at hmem
      rw [hξξ]
      exact ⟨fun _ => 0, continuousOn_const, rfl, fun z hz => by
        rw [Complex.exp_zero, div_self (hne _ z hz)]⟩
    | succ n ih =>
      intro ξ hξ
      obtain ⟨s, hs⟩ : (Finset.univ.filter fun s => ξ s ≠ ξ₀ s).Nonempty := by
        rw [← Finset.card_pos, hξ]; exact Nat.succ_pos n
      have hcard : (Finset.univ.filter fun t => Function.update ξ s (ξ₀ s) t ≠ ξ₀ t).card = n := by
        have hset : (Finset.univ.filter fun t => Function.update ξ s (ξ₀ s) t ≠ ξ₀ t) =
            (Finset.univ.filter fun t => ξ t ≠ ξ₀ t).erase s := by
          ext t
          by_cases hts : t = s
          · rw [hts]; simp
          · simp [hts]
        rw [hset, Finset.card_erase_of_mem hs, hξ]; rfl
      obtain ⟨L, hLc, hL0, hL⟩ := ih _ hcard
      have hξeq : Function.update (Function.update ξ s (ξ₀ s)) s (ξ s) = ξ := by
        rw [Function.update_idem, Function.update_eq_self]
      refine ⟨fun z => L z + g (Function.update ξ s (ξ₀ s)) s (ξ s) z, hLc.add (hgc _ _ _),
        by simp [hL0, hg0], fun z hz => ?_⟩
      rw [Complex.exp_add, hL z hz, (hg _ s (ξ s) z hz).1, hξeq, div_mul_div_comm,
        mul_comm (F (Function.update ξ s (ξ₀ s)) z) (F ξ z),
        mul_div_mul_right _ _ (hne _ z hz)]
  choose h hhc hh0 hh using hex
  refine ⟨h, fun ξ => ⟨hhc ξ, hh0 ξ⟩, ?_⟩
  have hexp : ∀ z ∈ Metric.ball x₀ ε, ∀ ξ ξ',
      Complex.exp (h ξ z - h ξ' z) = F ξ z / F ξ' z := by
    intro z hz ξ ξ'
    rw [Complex.exp_sub, hh ξ z hz, hh ξ' z hz]
    field_simp [hne ξ z hz, hne ξ' z hz, hne ξ₀ z hz]
  -- one coordinate: the difference is exactly the step logarithm (branch uniqueness)
  have hone : ∀ ξ (w : S) (b : Fin q), ∀ z ∈ Metric.ball x₀ ε,
      h (Function.update ξ w b) z - h ξ z = g ξ w b z := by
    intro ξ w b
    have hk := s3aux_log_unique (k := fun z => h (Function.update ξ w b) z - h ξ z - g ξ w b z)
      (((hhc _).sub (hhc _)).sub (hgc _ _ _)) (by simp [hh0, hg0]) (fun z hz => by
        rw [Complex.exp_sub, hexp z hz, (hg ξ w b z hz).1, div_self]
        exact div_ne_zero (hne _ z hz) (hne _ z hz))
    intro z hz
    have := hk z hz
    linear_combination this
  have hlip : ∀ n : ℕ, ∀ ξ ξ' : S → Fin q, (Finset.univ.filter fun s => ξ s ≠ ξ' s).card = n →
      ∀ z ∈ Metric.ball x₀ ε, ‖h ξ z - h ξ' z‖ ≤ α * n := by
    intro n
    induction n with
    | zero =>
      intro ξ ξ' hξ z hz
      have hξξ : ξ = ξ' := by
        funext s
        by_contra hs
        have hmem : s ∈ Finset.univ.filter fun s => ξ s ≠ ξ' s := by simp [hs]
        rw [Finset.card_eq_zero.mp hξ] at hmem
        simp at hmem
      rw [hξξ]; simp
    | succ n ih =>
      intro ξ ξ' hξ z hz
      obtain ⟨s, hs⟩ : (Finset.univ.filter fun s => ξ s ≠ ξ' s).Nonempty := by
        rw [← Finset.card_pos, hξ]; exact Nat.succ_pos n
      have hcard : (Finset.univ.filter fun t => Function.update ξ s (ξ' s) t ≠ ξ' t).card = n := by
        have hset : (Finset.univ.filter fun t => Function.update ξ s (ξ' s) t ≠ ξ' t) =
            (Finset.univ.filter fun t => ξ t ≠ ξ' t).erase s := by
          ext t
          by_cases hts : t = s
          · rw [hts]; simp
          · simp [hts]
        rw [hset, Finset.card_erase_of_mem hs, hξ]; rfl
      have h1 : ‖h (Function.update ξ s (ξ' s)) z - h ξ z‖ ≤ α := by
        rw [hone ξ s (ξ' s) z hz]; exact (hg ξ s (ξ' s) z hz).2
      have h2 := ih _ ξ' hcard z hz
      calc ‖h ξ z - h ξ' z‖ = ‖(h (Function.update ξ s (ξ' s)) z - h ξ' z) -
            (h (Function.update ξ s (ξ' s)) z - h ξ z)‖ := by ring_nf
        _ ≤ ‖h (Function.update ξ s (ξ' s)) z - h ξ' z‖ +
            ‖h (Function.update ξ s (ξ' s)) z - h ξ z‖ := norm_sub_le _ _
        _ ≤ α * n + α := add_le_add h2 h1
        _ = α * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  intro z hz ξ ξ'
  refine ⟨hexp z hz ξ ξ', ?_⟩
  rw [s3aux_ham_eq]
  exact hlip _ ξ ξ' rfl z hz

end

end PottsCIZeroFree


namespace PottsCIZeroFree

noncomputable section

/-! ## 1. Constants and their elementary inequalities -/

/-- The number of shells `L = ⌈64 C₀⌉ + 1` (so `C₀ ≤ L/64`). -/
def p34L (C₀ : ℝ) : ℕ := ⌈64 * C₀⌉₊ + 1

/-- `s = (Δ+1)^(L+1)` bounds `|S_r(v)|` and `|B_{r-1}(v)|` for `r ≤ L+1`. -/
def p34s (Δ : ℕ) (C₀ : ℝ) : ℕ := (Δ + 1) ^ (p34L C₀ + 1)

/-- The logarithmic budget `α = 1/(16 s)`. -/
def p34α (Δ : ℕ) (C₀ : ℝ) : ℝ := 1 / (16 * (p34s Δ C₀ : ℝ))

/-- The error constant `K = 2 q^(2s) H_*^s` with `H_* = q^Δ`. -/
def p34K (q Δ : ℕ) (C₀ : ℝ) : ℝ :=
  2 * (q : ℝ) ^ (p34s Δ C₀ + p34s Δ C₀) * ((q : ℝ) ^ Δ) ^ p34s Δ C₀

/-- The radius `ρ₀`. -/
def p34ρ (q Δ : ℕ) (C₀ : ℝ) : ℝ :=
  min (min 1 (p34α Δ C₀ / (16 * p34K q Δ C₀))) (1 / (4 * (q : ℝ) * (q : ℝ) ^ Δ))

theorem p34_s_pos (Δ : ℕ) (C₀ : ℝ) : 1 ≤ p34s Δ C₀ :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem p34_α_pos (Δ : ℕ) (C₀ : ℝ) : 0 < p34α Δ C₀ := by
  unfold p34α
  have : (1 : ℝ) ≤ p34s Δ C₀ := by exact_mod_cast p34_s_pos Δ C₀
  positivity

theorem p34_α_mul_s (Δ : ℕ) (C₀ : ℝ) : p34α Δ C₀ * p34s Δ C₀ ≤ 1 / 16 := by
  unfold p34α
  have : (1 : ℝ) ≤ p34s Δ C₀ := by exact_mod_cast p34_s_pos Δ C₀
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem p34_α_le (Δ : ℕ) (C₀ : ℝ) : p34α Δ C₀ ≤ 1 / 16 := by
  have h1 := p34_α_mul_s Δ C₀
  have h2 : (1 : ℝ) ≤ p34s Δ C₀ := by exact_mod_cast p34_s_pos Δ C₀
  have h3 := p34_α_pos Δ C₀
  nlinarith

theorem p34_K_pos (q Δ : ℕ) (hq : 1 ≤ q) (C₀ : ℝ) : 0 < p34K q Δ C₀ := by
  unfold p34K
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  positivity

theorem p34_ρ_pos (q Δ : ℕ) (hq : 1 ≤ q) (C₀ : ℝ) : 0 < p34ρ q Δ C₀ := by
  unfold p34ρ
  have := p34_K_pos q Δ hq C₀
  have := p34_α_pos Δ C₀
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact lt_min (lt_min one_pos (by positivity)) (by positivity)

theorem p34_ρ_le_one (q Δ : ℕ) (C₀ : ℝ) : p34ρ q Δ C₀ ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem p34_Kρ (q Δ : ℕ) (hq : 1 ≤ q) (C₀ : ℝ) :
    p34K q Δ C₀ * p34ρ q Δ C₀ ≤ p34α Δ C₀ / 16 := by
  have hK := p34_K_pos q Δ hq C₀
  have h : p34ρ q Δ C₀ ≤ p34α Δ C₀ / (16 * p34K q Δ C₀) :=
    (min_le_left _ _).trans (min_le_right _ _)
  calc p34K q Δ C₀ * p34ρ q Δ C₀ ≤ p34K q Δ C₀ * (p34α Δ C₀ / (16 * p34K q Δ C₀)) :=
        mul_le_mul_of_nonneg_left h hK.le
    _ = p34α Δ C₀ / 16 := by field_simp

theorem p34_qHρ (q Δ : ℕ) (hq : 1 ≤ q) (C₀ : ℝ) :
    4 * (q : ℝ) * (q : ℝ) ^ Δ * p34ρ q Δ C₀ ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : p34ρ q Δ C₀ ≤ 1 / (4 * (q : ℝ) * (q : ℝ) ^ Δ) := min_le_right _ _
  have hpos : 0 < 4 * (q : ℝ) * (q : ℝ) ^ Δ := by positivity
  calc 4 * (q : ℝ) * (q : ℝ) ^ Δ * p34ρ q Δ C₀
        ≤ 4 * (q : ℝ) * (q : ℝ) ^ Δ * (1 / (4 * (q : ℝ) * (q : ℝ) ^ Δ)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = 1 := by field_simp

theorem p34_L_ge (C₀ : ℝ) : 1 ≤ p34L C₀ ∧ C₀ ≤ (p34L C₀ : ℝ) / 64 := by
  unfold p34L
  refine ⟨by omega, ?_⟩
  have := Nat.le_ceil (64 * C₀)
  push_cast
  linarith

/-! ## 2. Complex-analysis helpers -/

theorem p34_exp_sub_one {w : ℂ} (hw : ‖w‖ ≤ 1 / 16) : ‖Complex.exp w - 1‖ ≤ 1 / 8 := by
  have := Complex.norm_exp_sub_one_le (x := w) (by linarith)
  linarith

theorem p34_norm_exp_le_two {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖Complex.exp w‖ ≤ 2 := by
  have h := Complex.norm_exp_sub_one_le (x := w) (by linarith)
  have h2 := norm_add_le (Complex.exp w - 1) 1
  rw [sub_add_cancel, norm_one] at h2
  linarith

theorem p34_norm_log_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  have h := Complex.norm_log_one_add_le (z := w) (by linarith)
  have h0 := norm_nonneg w
  have h1 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

theorem p34_re_pos {w : ℂ} (hw : ‖w - 1‖ < 1) : 0 < w.re := by
  have h := Complex.abs_re_le_norm (w - 1)
  rw [Complex.sub_re, Complex.one_re] at h
  have := neg_abs_le (w.re - 1)
  linarith

theorem p34_slit {w : ℂ} (hw : ‖w - 1‖ < 1) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (p34_re_pos hw))

theorem p34_re_exp_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (Complex.exp w).re := by
  rw [Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have h1 := Complex.abs_im_le_norm w
  have h2 := Real.pi_gt_three
  have h3 := neg_abs_le w.im
  have h4 := le_abs_self w.im
  constructor <;> linarith

theorem p34_norm3 (A B C : ℂ) : ‖A + B - C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by
  have h1 := norm_sub_le (A + B) C
  have h2 := norm_add_le A B
  linarith

/-- An average of `exp u` with `|u| ≤ 1/16` is within `1/8` of `1`. -/
theorem p34_m_near {X : Type*} [Fintype X] (ν : X → ℝ) (hν : MarkovMixing.IsDist ν)
    (u : X → ℂ) (hu : ∀ ξ, ‖u ξ‖ ≤ 1 / 16) :
    ‖(∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) - 1‖ ≤ 1 / 8 := by
  have hsum : (∑ ξ, (ν ξ : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hν.2, Complex.ofReal_one]
  have hrw : (∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) - 1 =
      ∑ ξ, (ν ξ : ℂ) * (Complex.exp (u ξ) - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  rw [hrw]
  calc ‖∑ ξ, (ν ξ : ℂ) * (Complex.exp (u ξ) - 1)‖
        ≤ ∑ ξ, ‖(ν ξ : ℂ) * (Complex.exp (u ξ) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ ξ, ν ξ * (1 / 8) := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν.1 ξ)]
      exact mul_le_mul_of_nonneg_left (p34_exp_sub_one (hu ξ)) (hν.1 ξ)
    _ = 1 / 8 := by rw [← Finset.sum_mul, hν.2]; ring

/-! ## 3. Hamming distance and Hamming paths -/

theorem p34_ham_eq {S : Type*} [Fintype S] {q : ℕ} (ξ ξ' : S → Fin q) :
    ham ξ ξ' = (hammingDist ξ ξ' : ℝ) := by
  unfold ham hammingDist
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

/-- Iterating a one-coordinate comparison along a Hamming path. -/
theorem p34_path {S : Type*} [Fintype S] [DecidableEq S] {q : ℕ} (f : (S → Fin q) → ℝ)
    (H : ℝ) (hH : 1 ≤ H) (hf0 : ∀ ξ, 0 ≤ f ξ)
    (hf : ∀ ξ w b, f (Function.update ξ w b) ≤ H * f ξ) :
    ∀ n, ∀ ξ ξ', hammingDist ξ ξ' = n → f ξ ≤ H ^ n * f ξ' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ξ ξ' hn
    by_cases h0 : n = 0
    · subst h0
      rw [hammingDist_eq_zero] at hn
      subst hn
      simp
    · have hne : ξ ≠ ξ' := by
        intro h
        subst h
        simp at hn
        omega
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
      have hlt : hammingDist ξ (Function.update ξ' w (ξ w)) < n := by
        rw [← hn]
        unfold hammingDist
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w, by simp [hw], by simp⟩
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          intro heq
          apply hu
          by_cases huw : u = w
          · subst huw
            simp
          · rw [Function.update_of_ne huw]
            exact heq
      have h1 := ih _ hlt ξ (Function.update ξ' w (ξ w)) rfl
      have h2 := hf ξ' w (ξ w)
      have hle : hammingDist ξ (Function.update ξ' w (ξ w)) + 1 ≤ n := hlt
      calc f ξ ≤ H ^ hammingDist ξ (Function.update ξ' w (ξ w)) *
            f (Function.update ξ' w (ξ w)) := h1
        _ ≤ H ^ hammingDist ξ (Function.update ξ' w (ξ w)) * (H * f ξ') :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = H ^ (hammingDist ξ (Function.update ξ' w (ξ w)) + 1) * f ξ' := by ring
        _ ≤ H ^ n * f ξ' :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH hle) (hf0 _)

/-- Transport distances agree for pointwise-equal costs (the `Fintype` instance is irrelevant). -/
theorem p34_td_congr {W : Type*} (i1 i2 : Fintype W)
    (ρ1 ρ2 : W → W → ℝ) (h : ∀ x y, ρ1 x y = ρ2 x y) (μ ν : W → ℝ) :
    @MarkovMixing.transportDist W i1 ρ1 μ ν = @MarkovMixing.transportDist W i2 ρ2 μ ν := by
  have : ρ1 = ρ2 := funext fun x => funext fun y => h x y
  subst this
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

/-- Lemma 3.1 with `η = η' = 0`, for the Hamming cost on colorings. -/
theorem p34_cavg {S : Type*} [Fintype S] [DecidableEq S] {q : ℕ} (νa νb : (S → Fin q) → ℝ)
    (ha : MarkovMixing.IsDist νa) (hb : MarkovMixing.IsDist νb) (α : ℝ) (hα : 0 ≤ α)
    (u : (S → Fin q) → ℂ) (h10 : ∀ ξ ξ', ‖u ξ - u ξ'‖ ≤ α * ham ξ ξ')
    (h11 : ∀ ξ ξ', ‖u ξ - u ξ'‖ ≤ 1 / 8) (ξs : S → Fin q) :
    ‖Complex.log (∑ ξ, (νa ξ : ℂ) * Complex.exp (u ξ - u ξs)) -
        Complex.log (∑ ξ, (νb ξ : ℂ) * Complex.exp (u ξ - u ξs))‖ ≤
      2 * α * MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') νa νb := by
  have key := (lemma_3_1 (X := Hamming (fun _ : S => Fin q)) νa νb ha hb α 0 hα
    ⟨le_rfl, by norm_num⟩ u 0 0 (fun ξ ξ' => by
      rw [Hamming.dist_eq_hammingDist]
      have h1 := h10 ξ ξ'
      have h2 := p34_ham_eq (S := S) (q := q) ξ ξ'
      rw [h2] at h1
      exact h1) h11 (fun ξ => by simp)).2.2 ξs
  simp only [Pi.zero_apply, add_zero, mul_zero] at key
  convert key using 3
  · congr! 1
  · congr! 1
  · exact p34_td_congr (W := S → Fin q) _ _ _ _ (fun x y =>
      (p34_ham_eq x y).trans (Hamming.dist_eq_hammingDist (β := fun _ : S => Fin q) x y).symm) νa νb

/-- Comparison of cardinalities with possibly different `Fintype` instances. -/
theorem p34_card_lt {A B : Type*} (i1 i1' : Fintype A) (i2 i2' : Fintype B)
    (h : @Fintype.card A i1 + 1 ≤ @Fintype.card B i2) :
    @Fintype.card A i1' < @Fintype.card B i2' := by
  rw [Subsingleton.elim i1' i1, Subsingleton.elim i2' i2]
  omega

/-! ## 4. Pinned partition functions: responses and exterior ratios -/

variable {V : Type*} [Fintype V]

theorem p34_card_shell (G : SimpleGraph V) (Δ : ℕ) (hG : MaxDegLE G Δ) (Λ : Set V) (v : V)
    (r : ℕ) : Fintype.card {w // w ∈ s3Shell G Λ v r} ≤ (Δ + 1) ^ r := by
  have h1 : Fintype.card {w // w ∈ s3Shell G Λ v r} = (s3Shell G Λ v r).ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq _
  rw [h1]
  exact (Set.ncard_le_ncard (s3_shell_subset_ball G Λ v r) (Set.toFinite _)).trans
    (s3_ball_card G Δ hG Λ v r)

theorem p34_eval_zero (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) :
    (normPinnedPoly G Λ τ).eval 0 = (normPinnedAt G Λ τ 0 : ℂ) := by
  have := s3_eval_real G Λ τ 0
  rwa [Complex.ofReal_zero] at this

theorem p34_pos0 (q Δ : ℕ) (hΔ : 0 < Δ) (hq : Δ + 1 ≤ q) (G : SimpleGraph V)
    (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) : 0 < normPinnedAt G Λ τ 0 :=
  (lemma_2_1 q Δ hΔ hq G hG Λ τ).2

/-- The normalized child ratio `R_c(z) = Ẑ^{τ^{v=c}}(z) / Ẑ^{τ^{v=c}}(0)`. -/
def p34R (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (c : Fin q)
    (z : ℂ) : ℂ :=
  (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval z /
    (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ)

/-- Zero-freeness on the disc. -/
def p34Zf (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (ρ : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) ρ, (normPinnedPoly G Λ τ).eval z ≠ 0

/-- The response bound (19): a continuous logarithm of `R_a/R_b`, vanishing at `0`, of
modulus `≤ α`. -/
def p34Resp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (ρ α : ℝ) : Prop :=
  ∀ v, v ∉ Λ → ∀ a b : Fin q, ∃ g : ℂ → ℂ, ContinuousOn g (Metric.ball 0 ρ) ∧ g 0 = 0 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      Complex.exp (g z) = p34R G Λ τ v a z / p34R G Λ τ v b z ∧ ‖g z‖ ≤ α

/-- The exterior ratio `F_ξ(z) = Ẑ^{τ_ξ}(z) / Ẑ^{τ_ξ}(0)`. -/
def p34F (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) (z : ℂ) : ℂ :=
  (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval z /
    (normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 : ℂ)

/-- The main term `M_c = E_{ν_c}[e^{h - h(ξs)}]`. -/
def p34m (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (z : ℂ) : ℂ :=
  ∑ ξ, (s3Nu G Λ τ v r c 0 ξ : ℂ) * Complex.exp (h ξ z - h ξs z)

/-- The error term `E_c`. -/
def p34e (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ) (c : Fin q)
    (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (z : ℂ) : ℂ :=
  ∑ ξ, ((s3D G Λ τ v r c ξ).eval z - (s3D G Λ τ v r c ξ).eval 0) *
    (normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 : ℂ) *
    Complex.exp (h ξ z - h ξs z) / (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ)

/-- Shell choice: some shell `r ∈ [2, L+1]` has shell-marginal cost `≤ 1/64`. -/
theorem p34_shell (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) (a b : Fin q)
    (hpa : 0 < normPinnedAt G (childSet Λ v) (childPin τ v a) 0)
    (hpb : 0 < normPinnedAt G (childSet Λ v) (childPin τ v b) 0)
    (C : ℝ) (hW : childW1 G Λ τ v a b 0 ≤ C) (L : ℕ) (hL : 1 ≤ L) (hCL : C ≤ (L : ℝ) / 64) :
    ∃ r, 2 ≤ r ∧ r ≤ L + 1 ∧
      MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a 0)
        (s3Nu G Λ τ v r b 0) ≤ 1 / 64 := by
  have hsum := s3_shell_sum G Λ τ hv a b (x := 0) le_rfl hpa hpb L
  have hcard : (Finset.Icc 2 (L + 1)).card = L := by
    rw [Nat.card_Icc]; omega
  have hne : (Finset.Icc 2 (L + 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hle : ∑ r ∈ Finset.Icc 2 (L + 1),
      MarkovMixing.transportDist (fun ξ ξ' => ham ξ ξ') (s3Nu G Λ τ v r a 0)
        (s3Nu G Λ τ v r b 0) ≤ ∑ r ∈ Finset.Icc 2 (L + 1), (1 / 64 : ℝ) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    linarith
  obtain ⟨r, hr, hr'⟩ := Finset.exists_le_of_sum_le hne hle
  rw [Finset.mem_Icc] at hr
  exact ⟨r, hr.1, hr.2, hr'⟩

/-- Continued logarithms of the exterior ratios (via the API lemma `s3_ext_log`). -/
theorem p34_ext_h (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (ρ α : ℝ) (hα : 0 ≤ α)
    (hpos : ∀ ξ, 0 < normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0)
    (hZ : ∀ ξ, p34Zf G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) ρ)
    (hR : ∀ ξ (w : {w // w ∈ s3Shell G Λ v r}),
      p34Resp G ((Λ ∪ s3Ball G Λ v r) \ {w.1}) (s3ExtPin G Λ τ v r ξ) ρ α) :
    ∃ h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ,
      (∀ ξ, ContinuousOn (h ξ) (Metric.ball 0 ρ) ∧ h ξ 0 = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ ξ ξ',
        Complex.exp (h ξ z - h ξ' z) = p34F G Λ τ v r ξ z / p34F G Λ τ v r ξ' z ∧
        ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  apply s3_ext_log (p34F G Λ τ v r) 0 ρ α hα
  · intro ξ
    unfold p34F
    exact ((Polynomial.continuous _).div_const _).continuousOn
  · intro ξ z hz
    unfold p34F
    exact div_ne_zero (hZ ξ z hz) (by exact_mod_cast (hpos ξ).ne')
  · intro ξ
    unfold p34F
    rw [p34_eval_zero]
    exact div_self (by exact_mod_cast (hpos ξ).ne')
  · intro ξ w b
    have hc := s3_ext_child G Λ τ hv hr ξ w b
    have hc' := s3_ext_child G Λ τ hv hr ξ w (ξ w)
    rw [Function.update_eq_self] at hc'
    obtain ⟨g, hgc, hg0, hg⟩ := hR ξ w w.1 hc.1 b (ξ w)
    refine ⟨g, hgc, hg0, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hg z hz
    refine ⟨?_, h2⟩
    rw [h1]
    unfold p34R p34F
    rw [hc.2.1, hc.2.2.1, hc'.2.1, hc'.2.2.1]

/-- `Ẑ^{τ_ξ}(0) ≤ H_*^s Ẑ^{τ^{v=c}}(0)`: Lemma 3.3 along a Hamming path to a shell coloring
`ξ_c` with `D_{c,ξ_c}(0) ≥ 1`. -/
theorem p34_ext0_le (q Δ : ℕ) (hΔ : 0 < Δ) (hq : Δ + 1 ≤ q) (G : SimpleGraph V)
    (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) {v : V} (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) (hs : (Δ + 1) ^ r ≤ s) (c : Fin q) (ξ : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 ≤
      ((q : ℝ) ^ Δ) ^ s * normPinnedAt G (childSet Λ v) (childPin τ v c) 0 := by
  set f : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℝ :=
    fun ξ => normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 with hf
  have hH : (1 : ℝ) ≤ (q : ℝ) ^ Δ := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hf0 : ∀ ξ, 0 ≤ f ξ := fun ξ => (p34_pos0 q Δ hΔ hq G hG _ _).le
  have hstep : ∀ ξ w b, f (Function.update ξ w b) ≤ (q : ℝ) ^ Δ * f ξ := by
    intro ξ w b
    have hc := s3_ext_child G Λ τ hv hr ξ w b
    have hc' := s3_ext_child G Λ τ hv hr ξ w (ξ w)
    rw [Function.update_eq_self] at hc'
    simp only [hf]
    rw [hc.2.2.1, hc'.2.2.1]
    exact lemma_3_3 q Δ hΔ hq G hG _ _ w.1 hc.1 b (ξ w)
  have hsep := s3_separator_real G Λ τ hv hr c 0
  have hC0 := p34_pos0 q Δ hΔ hq G hG (childSet Λ v) (childPin τ v c)
  have hterm0 : ∀ ξ', 0 ≤ s3DAt G Λ τ v r c ξ' 0 * f ξ' := by
    intro ξ'
    obtain ⟨k, hk⟩ := s3_DAt_zero_nat G Λ τ v r c ξ'
    rw [hk]
    exact mul_nonneg (Nat.cast_nonneg _) (hf0 ξ')
  obtain ⟨ξc, hξc⟩ : ∃ ξc, 0 < s3DAt G Λ τ v r c ξc 0 * f ξc := by
    by_contra hcon
    push Not at hcon
    have : normPinnedAt G (childSet Λ v) (childPin τ v c) 0 ≤ 0 := by
      rw [hsep]
      exact Finset.sum_nonpos (fun i _ => hcon i)
    linarith
  have hfc : f ξc ≤ normPinnedAt G (childSet Λ v) (childPin τ v c) 0 := by
    obtain ⟨k, hk⟩ := s3_DAt_zero_nat G Λ τ v r c ξc
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [hk] at hξc
      simp at hξc
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    calc f ξc ≤ (k : ℝ) * f ξc := le_mul_of_one_le_left (hf0 ξc) hk1
      _ = s3DAt G Λ τ v r c ξc 0 * f ξc := by rw [hk]
      _ ≤ ∑ ξ', s3DAt G Λ τ v r c ξ' 0 * f ξ' :=
          Finset.single_le_sum (f := fun ξ' => s3DAt G Λ τ v r c ξ' 0 * f ξ')
            (fun i _ => hterm0 i) (Finset.mem_univ ξc)
      _ = _ := hsep.symm
  have hpath := p34_path f ((q : ℝ) ^ Δ) hH hf0 hstep _ ξ ξc rfl
  have hd : hammingDist ξ ξc ≤ s :=
    hammingDist_le_card_fintype.trans ((p34_card_shell G Δ hG Λ v r).trans hs)
  calc f ξ ≤ ((q : ℝ) ^ Δ) ^ hammingDist ξ ξc * f ξc := hpath
    _ ≤ ((q : ℝ) ^ Δ) ^ s * f ξc :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH hd) (hf0 _)
    _ ≤ ((q : ℝ) ^ Δ) ^ s * normPinnedAt G (childSet Λ v) (childPin τ v c) 0 :=
        mul_le_mul_of_nonneg_left hfc (by positivity)

/-- Pure algebra of one term of the separator identity. -/
theorem p34_alg (Fs ex Dz D0 Ez E0 C0 : ℂ) (hE0 : E0 ≠ 0) (hC0 : C0 ≠ 0)
    (hF : Fs * ex = Ez / E0) :
    Dz * Ez / C0 = Fs * (D0 * E0 / C0 * ex + (Dz - D0) * E0 * ex / C0) := by
  have : Fs * (D0 * E0 / C0 * ex + (Dz - D0) * E0 * ex / C0) = (Fs * ex) * (Dz * E0 / C0) := by
    ring
  rw [this, hF]
  field_simp

/-- The separator identity split into main term and error: `R_c = F_{ξs} (M_c + E_c)`. -/
theorem p34_decomp (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) {v : V}
    (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r) (c : Fin q)
    (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (z : ℂ)
    (hext : ∀ ξ, 0 < normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0)
    (hchild : 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) 0)
    (hFs : p34F G Λ τ v r ξs z ≠ 0)
    (hexp : ∀ ξ, Complex.exp (h ξ z - h ξs z) = p34F G Λ τ v r ξ z / p34F G Λ τ v r ξs z) :
    p34R G Λ τ v c z =
      p34F G Λ τ v r ξs z * (p34m G Λ τ v r c h ξs z + p34e G Λ τ v r c h ξs z) := by
  unfold p34R p34m p34e
  rw [s3_separator G Λ τ hv hr c, Polynomial.eval_finsetSum, Finset.sum_div,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  have hE : (normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 : ℂ) ≠ 0 := by
    exact_mod_cast (hext ξ).ne'
  have hC : (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) ≠ 0 := by
    exact_mod_cast hchild.ne'
  have hFξ : p34F G Λ τ v r ξs z * Complex.exp (h ξ z - h ξs z) =
      (normPinnedPoly G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).eval z /
        (normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 : ℂ) := by
    rw [hexp ξ, mul_div_cancel₀ _ hFs]
    rfl
  have hD0 : (s3D G Λ τ v r c ξ).eval 0 = (s3DAt G Λ τ v r c ξ 0 : ℂ) := by
    have := s3_D_eval_real G Λ τ v r c ξ 0
    rwa [Complex.ofReal_zero] at this
  rw [Polynomial.eval_mul]
  unfold s3Nu
  rw [hD0]
  push_cast
  exact p34_alg _ _ _ _ _ _ _ hE hC hFξ

theorem p34_m_cont (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (ρ : ℝ)
    (hc : ∀ ξ, ContinuousOn (h ξ) (Metric.ball 0 ρ)) :
    ContinuousOn (p34m G Λ τ v r c h ξs) (Metric.ball 0 ρ) := by
  unfold p34m
  apply continuousOn_finsetSum
  intro ξ _
  exact continuousOn_const.mul ((hc ξ).sub (hc ξs)).cexp

theorem p34_e_cont (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (ρ : ℝ)
    (hc : ∀ ξ, ContinuousOn (h ξ) (Metric.ball 0 ρ)) :
    ContinuousOn (p34e G Λ τ v r c h ξs) (Metric.ball 0 ρ) := by
  unfold p34e
  apply continuousOn_finsetSum
  intro ξ _
  exact ((((Polynomial.continuous _).continuousOn.sub continuousOn_const).mul
    continuousOn_const).mul ((hc ξ).sub (hc ξs)).cexp).div_const _

theorem p34_m_zero (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (h0 : ∀ ξ, h ξ 0 = 0)
    (hν : MarkovMixing.IsDist (s3Nu G Λ τ v r c 0)) :
    p34m G Λ τ v r c h ξs 0 = 1 := by
  unfold p34m
  simp only [h0, sub_self, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, hν.2, Complex.ofReal_one]

theorem p34_e_zero (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (v : V) (r : ℕ)
    (c : Fin q) (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) :
    p34e G Λ τ v r c h ξs 0 = 0 := by
  unfold p34e
  simp

/-- `|E_c(z)| ≤ 2 q^(2s) H_*^s |z|`. -/
theorem p34_e_bound (q Δ : ℕ) (hΔ : 0 < Δ) (hq : Δ + 1 ≤ q) (G : SimpleGraph V)
    (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) {v : V} (hv : v ∉ Λ) {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) (hs : (Δ + 1) ^ r ≤ s) (c : Fin q)
    (h : ({w // w ∈ s3Shell G Λ v r} → Fin q) → ℂ → ℂ)
    (ξs : {w // w ∈ s3Shell G Λ v r} → Fin q) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hh : ∀ ξ, ‖h ξ z - h ξs z‖ ≤ 1 / 16) :
    ‖p34e G Λ τ v r c h ξs z‖ ≤ 2 * (q : ℝ) ^ (s + s) * ((q : ℝ) ^ Δ) ^ s * ‖z‖ := by
  have hC0 := p34_pos0 q Δ hΔ hq G hG (childSet Λ v) (childPin τ v c)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hterm : ∀ ξ, ‖((s3D G Λ τ v r c ξ).eval z - (s3D G Λ τ v r c ξ).eval 0) *
      (normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 : ℂ) *
      Complex.exp (h ξ z - h ξs z) / (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ)‖ ≤
      2 * (q : ℝ) ^ s * ((q : ℝ) ^ Δ) ^ s * ‖z‖ := by
    intro ξ
    have hD : ‖(s3D G Λ τ v r c ξ).eval z - (s3D G Λ τ v r c ξ).eval 0‖ ≤ (q : ℝ) ^ s * ‖z‖ := by
      have h1 := s3_sumpow_zero (s3LocExp G Λ τ v r c ξ) hz
      have h2 := (s3_D_shape G Δ hG Λ (by omega) τ v r c ξ).1
      have h3 : (Fintype.card ({w // w ∈ s3Ball G Λ v (r - 1) ∧ w ≠ v} → Fin q) : ℝ) ≤
          (q : ℝ) ^ s := by
        have : q ^ ((Δ + 1) ^ r) ≤ q ^ s := Nat.pow_le_pow_right (by omega) hs
        exact_mod_cast h2.trans this
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have hE := p34_ext0_le q Δ hΔ hq G hG Λ τ hv hr s hs c ξ
    have hE0 := (p34_pos0 q Δ hΔ hq G hG (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ)).le
    have hX : ‖Complex.exp (h ξ z - h ξs z)‖ ≤ 2 :=
      p34_norm_exp_le_two (by linarith [hh ξ])
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hE0, Real.norm_of_nonneg hC0.le, div_le_iff₀ hC0]
    have hHs : (0 : ℝ) ≤ ((q : ℝ) ^ Δ) ^ s := by positivity
    calc ‖(s3D G Λ τ v r c ξ).eval z - (s3D G Λ τ v r c ξ).eval 0‖ *
          normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 *
          ‖Complex.exp (h ξ z - h ξs z)‖
        ≤ ((q : ℝ) ^ s * ‖z‖) *
          (((q : ℝ) ^ Δ) ^ s * normPinnedAt G (childSet Λ v) (childPin τ v c) 0) * 2 :=
          mul_le_mul (mul_le_mul hD hE hE0 (by positivity)) hX (norm_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hHs hC0.le))
      _ = 2 * (q : ℝ) ^ s * ((q : ℝ) ^ Δ) ^ s * ‖z‖ *
          normPinnedAt G (childSet Λ v) (childPin τ v c) 0 := by ring
  have hcard : (Fintype.card ({w // w ∈ s3Shell G Λ v r} → Fin q) : ℝ) ≤ (q : ℝ) ^ s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have : q ^ Fintype.card {w // w ∈ s3Shell G Λ v r} ≤ q ^ s :=
      Nat.pow_le_pow_right (by omega) ((p34_card_shell G Δ hG Λ v r).trans hs)
    exact_mod_cast this
  unfold p34e
  calc _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _ξ : {w // w ∈ s3Shell G Λ v r} → Fin q,
          2 * (q : ℝ) ^ s * ((q : ℝ) ^ Δ) ^ s * ‖z‖ :=
        Finset.sum_le_sum (fun ξ _ => hterm ξ)
    _ = (Fintype.card ({w // w ∈ s3Shell G Λ v r} → Fin q) : ℝ) *
          (2 * (q : ℝ) ^ s * ((q : ℝ) ^ Δ) ^ s * ‖z‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ s * (2 * (q : ℝ) ^ s * ((q : ℝ) ^ Δ) ^ s * ‖z‖) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (q : ℝ) ^ (s + s) * ((q : ℝ) ^ Δ) ^ s * ‖z‖ := by ring

/-- Assembly of the response logarithm
`g = Log M_a - Log M_b + Log(1 + E_a/M_a) - Log(1 + E_b/M_b)`. -/
theorem p34_assemble (ρ α K : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hKρ : K * ρ ≤ α / 16) (Fs ma mb ea eb Ra Rb : ℂ → ℂ)
    (hRa : ∀ z ∈ Metric.ball (0 : ℂ) ρ, Ra z = Fs z * (ma z + ea z))
    (hRb : ∀ z ∈ Metric.ball (0 : ℂ) ρ, Rb z = Fs z * (mb z + eb z))
    (hFs : ∀ z ∈ Metric.ball (0 : ℂ) ρ, Fs z ≠ 0)
    (hma : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖ma z - 1‖ ≤ 1 / 8)
    (hmb : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖mb z - 1‖ ≤ 1 / 8)
    (hea : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖ea z‖ ≤ K * ‖z‖)
    (heb : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖eb z‖ ≤ K * ‖z‖)
    (hlog : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖Complex.log (ma z) - Complex.log (mb z)‖ ≤ α / 32)
    (hcma : ContinuousOn ma (Metric.ball 0 ρ)) (hcmb : ContinuousOn mb (Metric.ball 0 ρ))
    (hcea : ContinuousOn ea (Metric.ball 0 ρ)) (hceb : ContinuousOn eb (Metric.ball 0 ρ))
    (hma0 : ma 0 = 1) (hmb0 : mb 0 = 1) (hea0 : ea 0 = 0) (heb0 : eb 0 = 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g (Metric.ball 0 ρ) ∧ g 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ρ, Complex.exp (g z) = Ra z / Rb z ∧ ‖g z‖ ≤ α := by
  have hm_ne : ∀ m : ℂ, ‖m - 1‖ ≤ 1 / 8 → m ≠ 0 := by
    intro m hm h0
    rw [h0, zero_sub, norm_neg, norm_one] at hm
    norm_num at hm
  have hm_norm : ∀ m : ℂ, ‖m - 1‖ ≤ 1 / 8 → 7 / 8 ≤ ‖m‖ := by
    intro m hm
    have h1 := norm_sub_norm_le (1 : ℂ) m
    rw [norm_sub_rev, norm_one] at h1
    linarith
  have hquot : ∀ m e : ℂ, ‖m - 1‖ ≤ 1 / 8 → ‖e‖ ≤ α / 16 → ‖e / m‖ ≤ α / 14 := by
    intro m e hm he
    have h7 := hm_norm m hm
    rw [norm_div, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ α / 14)
    linarith
  have heK : ∀ (e : ℂ → ℂ), (∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖e z‖ ≤ K * ‖z‖) →
      ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖e z‖ ≤ α / 16 := by
    intro e he z hz
    have hz' : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
    have := mul_le_mul_of_nonneg_left hz'.le hK
    linarith [he z hz]
  have hqa : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖ea z / ma z‖ ≤ α / 14 :=
    fun z hz => hquot _ _ (hma z hz) (heK ea hea z hz)
  have hqb : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖eb z / mb z‖ ≤ α / 14 :=
    fun z hz => hquot _ _ (hmb z hz) (heK eb heb z hz)
  have hslit1 : ∀ w : ℂ, ‖w‖ ≤ α / 14 → 1 + w ∈ Complex.slitPlane := by
    intro w hw
    apply p34_slit
    rw [add_sub_cancel_left]
    linarith
  have hne1 : ∀ w : ℂ, ‖w‖ ≤ α / 14 → 1 + w ≠ 0 := by
    intro w hw h0
    have : w = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hw
    linarith
  refine ⟨fun z => Complex.log (ma z) - Complex.log (mb z) + Complex.log (1 + ea z / ma z) -
      Complex.log (1 + eb z / mb z), ?_, ?_, ?_⟩
  · have hsa : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ma z ∈ Complex.slitPlane :=
      fun z hz => p34_slit (by linarith [hma z hz])
    have hsb : ∀ z ∈ Metric.ball (0 : ℂ) ρ, mb z ∈ Complex.slitPlane :=
      fun z hz => p34_slit (by linarith [hmb z hz])
    refine (((hcma.clog hsa).sub (hcmb.clog hsb)).add ?_).sub ?_
    · exact (continuousOn_const.add (hcea.div hcma (fun z hz => hm_ne _ (hma z hz)))).clog
        (fun z hz => hslit1 _ (hqa z hz))
    · exact (continuousOn_const.add (hceb.div hcmb (fun z hz => hm_ne _ (hmb z hz)))).clog
        (fun z hz => hslit1 _ (hqb z hz))
  · simp [hma0, hmb0, hea0, heb0]
  · intro z hz
    have hmaz := hm_ne _ (hma z hz)
    have hmbz := hm_ne _ (hmb z hz)
    have h1a := hne1 _ (hqa z hz)
    have h1b := hne1 _ (hqb z hz)
    refine ⟨?_, ?_⟩
    · simp only [Complex.exp_sub, Complex.exp_add, Complex.exp_log hmaz, Complex.exp_log hmbz,
        Complex.exp_log h1a, Complex.exp_log h1b]
      rw [hRa z hz, hRb z hz, mul_div_mul_left _ _ (hFs z hz)]
      have e1 : ma z * (1 + ea z / ma z) = ma z + ea z := by field_simp
      have e2 : mb z * (1 + eb z / mb z) = mb z + eb z := by field_simp
      rw [← e1, ← e2, div_mul_eq_mul_div, div_div]
    · have hla := p34_norm_log_one_add (w := ea z / ma z) (by linarith [hqa z hz])
      have hlb := p34_norm_log_one_add (w := eb z / mb z) (by linarith [hqb z hz])
      have h3 := p34_norm3 (Complex.log (ma z) - Complex.log (mb z))
        (Complex.log (1 + ea z / ma z)) (Complex.log (1 + eb z / mb z))
      have := hlog z hz
      have := hqa z hz
      have := hqb z hz
      show ‖Complex.log (ma z) - Complex.log (mb z) + Complex.log (1 + ea z / ma z) -
        Complex.log (1 + eb z / mb z)‖ ≤ α
      linarith

/-! ## 5. The response step (R) -/

theorem p34_resp_step (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q) (C₀ : ℝ)
    (G : SimpleGraph V) (hG : MaxDegLE G Δ)
    (hCI : ∀ (Λ : Set V) (τ : V → Fin q) (v : V), v ∉ Λ → ∀ a b, childW1 G Λ τ v a b 0 ≤ C₀)
    (Λ : Set V) (τ : V → Fin q)
    (IHZ : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} → p34Zf G Λ' τ' (p34ρ q Δ C₀))
    (IHR : ∀ (Λ' : Set V) (τ' : V → Fin q),
      Fintype.card {u // u ∉ Λ'} < Fintype.card {u // u ∉ Λ} →
        p34Resp G Λ' τ' (p34ρ q Δ C₀) (p34α Δ C₀)) :
    p34Resp G Λ τ (p34ρ q Δ C₀) (p34α Δ C₀) := by
  intro v hv a b
  have hΔ0 : 0 < Δ := by omega
  have hq1 : 1 ≤ q := by omega
  have hα0 := p34_α_pos Δ C₀
  have hαs := p34_α_mul_s Δ C₀
  have hα16 := p34_α_le Δ C₀
  have hρ1 := p34_ρ_le_one q Δ C₀
  have hKρ := p34_Kρ q Δ hq1 C₀
  have hK0 := p34_K_pos q Δ hq1 C₀
  obtain ⟨hL1, hCL⟩ := p34_L_ge C₀
  have hpos : ∀ c, 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) 0 :=
    fun c => p34_pos0 q Δ hΔ0 hq G hG _ _
  obtain ⟨r, hr2, hrL, hW⟩ := p34_shell G Λ τ hv a b (hpos a) (hpos b) C₀
    (hCI Λ τ v hv a b) (p34L C₀) hL1 hCL
  have hr1 : 1 ≤ r := by omega
  have hrs : (Δ + 1) ^ r ≤ p34s Δ C₀ := Nat.pow_le_pow_right (by omega) hrL
  have hext : ∀ ξ, 0 < normPinnedAt G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) 0 :=
    fun ξ => p34_pos0 q Δ hΔ0 hq G hG _ _
  have hZext : ∀ ξ, p34Zf G (Λ ∪ s3Ball G Λ v r) (s3ExtPin G Λ τ v r ξ) (p34ρ q Δ C₀) :=
    fun ξ => IHZ _ _ (p34_card_lt _ _ _ _ (s3_card_ext G Λ hv r))
  obtain ⟨h, hh0, hh⟩ := p34_ext_h G Λ τ hv hr1 (p34ρ q Δ C₀) (p34α Δ C₀) hα0.le hext hZext
    (fun ξ w => IHR _ _ (p34_card_lt _ _ _ _ (s3_ext_child G Λ τ hv hr1 ξ w (ξ w)).2.2.2))
  have hcardS : (Fintype.card {w // w ∈ s3Shell G Λ v r} : ℝ) ≤ p34s Δ C₀ := by
    exact_mod_cast (p34_card_shell G Δ hG Λ v r).trans hrs
  have hlip : ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀), ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ 1 / 16 := by
    intro z hz ξ ξ'
    have h1 := (hh z hz ξ ξ').2
    have h2 : ham ξ ξ' ≤ p34s Δ C₀ := by
      rw [p34_ham_eq]
      exact (Nat.cast_le.mpr hammingDist_le_card_fintype).trans hcardS
    calc ‖h ξ z - h ξ' z‖ ≤ p34α Δ C₀ * ham ξ ξ' := h1
      _ ≤ p34α Δ C₀ * p34s Δ C₀ := mul_le_mul_of_nonneg_left h2 hα0.le
      _ ≤ 1 / 16 := hαs
  let ξs : {w // w ∈ s3Shell G Λ v r} → Fin q := fun _ => ⟨0, by omega⟩
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀), ‖z‖ ≤ 1 :=
    fun z hz => (mem_ball_zero_iff.mp hz).le.trans hρ1
  have hFs : ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀), p34F G Λ τ v r ξs z ≠ 0 := by
    intro z hz
    unfold p34F
    exact div_ne_zero (hZext ξs z hz) (by exact_mod_cast (hext ξs).ne')
  have hdec : ∀ c, ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀), p34R G Λ τ v c z =
      p34F G Λ τ v r ξs z * (p34m G Λ τ v r c h ξs z + p34e G Λ τ v r c h ξs z) :=
    fun c z hz => p34_decomp G Λ τ hv hr1 c h ξs z hext (hpos c) (hFs z hz)
      (fun ξ => (hh z hz ξ ξs).1)
  have hν : ∀ c, MarkovMixing.IsDist (s3Nu G Λ τ v r c 0) :=
    fun c => s3_nu_dist G Λ τ hv hr1 c le_rfl (hpos c)
  have hmn : ∀ c, ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀),
      ‖p34m G Λ τ v r c h ξs z - 1‖ ≤ 1 / 8 :=
    fun c z hz => p34_m_near _ (hν c) (fun ξ => h ξ z - h ξs z) (fun ξ => hlip z hz ξ ξs)
  have hen : ∀ c, ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀),
      ‖p34e G Λ τ v r c h ξs z‖ ≤ p34K q Δ C₀ * ‖z‖ :=
    fun c z hz => p34_e_bound q Δ hΔ0 hq G hG Λ τ hv hr1 (p34s Δ C₀) hrs c h ξs z (hball z hz)
      (fun ξ => hlip z hz ξ ξs)
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) (p34ρ q Δ C₀),
      ‖Complex.log (p34m G Λ τ v r a h ξs z) - Complex.log (p34m G Λ τ v r b h ξs z)‖ ≤
        p34α Δ C₀ / 32 := by
    intro z hz
    have key := p34_cavg (s3Nu G Λ τ v r a 0) (s3Nu G Λ τ v r b 0) (hν a) (hν b) (p34α Δ C₀)
      hα0.le (fun ξ => h ξ z) (fun ξ ξ' => (hh z hz ξ ξ').2)
      (fun ξ ξ' => (hlip z hz ξ ξ').trans (by norm_num)) ξs
    calc _ ≤ _ := key
      _ ≤ 2 * p34α Δ C₀ * (1 / 64) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = p34α Δ C₀ / 32 := by ring
  exact p34_assemble (p34ρ q Δ C₀) (p34α Δ C₀) (p34K q Δ C₀) hα0.le (by linarith) hK0.le hKρ
    (p34F G Λ τ v r ξs) (p34m G Λ τ v r a h ξs) (p34m G Λ τ v r b h ξs)
    (p34e G Λ τ v r a h ξs) (p34e G Λ τ v r b h ξs) (p34R G Λ τ v a) (p34R G Λ τ v b)
    (hdec a) (hdec b) hFs (hmn a) (hmn b) (hen a) (hen b) hlog
    (p34_m_cont G Λ τ v r a h ξs _ (fun ξ => (hh0 ξ).1))
    (p34_m_cont G Λ τ v r b h ξs _ (fun ξ => (hh0 ξ).1))
    (p34_e_cont G Λ τ v r a h ξs _ (fun ξ => (hh0 ξ).1))
    (p34_e_cont G Λ τ v r b h ξs _ (fun ξ => (hh0 ξ).1))
    (p34_m_zero G Λ τ v r a h ξs (fun ξ => (hh0 ξ).2) (hν a))
    (p34_m_zero G Λ τ v r b h ξs (fun ξ => (hh0 ξ).2) (hν b))
    (p34_e_zero G Λ τ v r a h ξs) (p34_e_zero G Λ τ v r b h ξs)

/-! ## 6. The parent step (Z) -/

theorem p34_zero_step (q Δ : ℕ) (hΔ : 0 < Δ) (hq : Δ + 1 ≤ q) (G : SimpleGraph V)
    (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (ρ α : ℝ) (hρ1 : ρ ≤ 1)
    (hα : α ≤ 1 / 16) (hqρ : 4 * (q : ℝ) * (q : ℝ) ^ Δ * ρ ≤ 1)
    (hR : p34Resp G Λ τ ρ α) : p34Zf G Λ τ ρ := by
  intro z hz
  have hz' : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
  by_cases hfree : ∃ v, v ∉ Λ
  · obtain ⟨v, hv⟩ := hfree
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, boundaryCount G Λ τ v a₀ = 0 := by
      have h1 := (lemma_2_1 q Δ hΔ hq G hG Λ τ).1 v hv
      have h2 : (hardList G Λ τ v).Nonempty := by
        apply Set.nonempty_of_ncard_ne_zero
        omega
      obtain ⟨a₀, ha₀⟩ := h2
      exact ⟨a₀, ha₀⟩
    choose g _hgc _hg0 hg using fun c => hR v hv c a₀
    have hC0 : ∀ c, 0 < normPinnedAt G (childSet Λ v) (childPin τ v c) 0 :=
      fun c => p34_pos0 q Δ hΔ hq G hG _ _
    have hRa0 : p34R G Λ τ v a₀ z ≠ 0 := by
      intro h0
      have := (hg a₀ z hz).1
      rw [h0, div_zero] at this
      exact Complex.exp_ne_zero _ this
    have hchild : ∀ c, (normPinnedPoly G (childSet Λ v) (childPin τ v c)).eval z =
        p34R G Λ τ v a₀ z *
          ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) * Complex.exp (g c z)) := by
      intro c
      have hc : (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) ≠ 0 := by
        exact_mod_cast (hC0 c).ne'
      rw [(hg c z hz).1]
      have e1 : p34R G Λ τ v a₀ z *
          ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) *
            (p34R G Λ τ v c z / p34R G Λ τ v a₀ z)) =
          (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) * p34R G Λ τ v c z := by
        field_simp
      rw [e1]
      unfold p34R
      field_simp
    have hsum : (normPinnedPoly G Λ τ).eval z = p34R G Λ τ v a₀ z *
        ∑ c, z ^ boundaryCount G Λ τ v c *
          ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) * Complex.exp (g c z)) := by
      rw [s3_color_rec G Λ τ hv, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hchild c]
      ring
    rw [hsum]
    refine mul_ne_zero hRa0 ?_
    set A := normPinnedAt G (childSet Λ v) (childPin τ v a₀) 0 with hAdef
    have hA : 0 < A := hC0 a₀
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hX0 : 0 ≤ 2 * (q : ℝ) ^ Δ * ‖z‖ * A :=
      mul_nonneg (by positivity) hA.le
    have hterm : ∀ c, (if c = a₀ then A else 0) - 2 * (q : ℝ) ^ Δ * ‖z‖ * A ≤
        (z ^ boundaryCount G Λ τ v c *
          ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) *
            Complex.exp (g c z))).re := by
      intro c
      have hgn : ‖g c z‖ ≤ 1 / 16 := (hg c z hz).2.trans hα
      by_cases hc : c = a₀
      · subst hc
        have he : Complex.exp (g c z) = 1 := by rw [(hg c z hz).1, div_self hRa0]
        rw [if_pos rfl, ha₀, pow_zero, he, mul_one, one_mul, Complex.ofReal_re]
        linarith
      · rw [if_neg hc, zero_sub]
        by_cases hb : boundaryCount G Λ τ v c = 0
        · rw [hb, pow_zero, one_mul, Complex.re_ofReal_mul]
          have h1 := p34_re_exp_nonneg (w := g c z) (by linarith)
          have h2 := mul_nonneg (hC0 c).le h1
          linarith
        · have hzb : ‖z‖ ^ boundaryCount G Λ τ v c ≤ ‖z‖ :=
            pow_le_of_le_one (norm_nonneg _) (by linarith) hb
          have h33 := lemma_3_3 q Δ hΔ hq G hG Λ τ v hv c a₀
          have hX := p34_norm_exp_le_two (w := g c z) (by linarith)
          have hnorm : ‖z ^ boundaryCount G Λ τ v c *
              ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) *
                Complex.exp (g c z))‖ ≤ 2 * (q : ℝ) ^ Δ * ‖z‖ * A := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (hC0 c).le]
            calc ‖z‖ ^ boundaryCount G Λ τ v c *
                  (normPinnedAt G (childSet Λ v) (childPin τ v c) 0 * ‖Complex.exp (g c z)‖)
                ≤ ‖z‖ * ((q : ℝ) ^ Δ * A * 2) :=
                  mul_le_mul hzb (mul_le_mul h33 hX (norm_nonneg _)
                    (mul_nonneg (by positivity) hA.le))
                    (mul_nonneg (hC0 c).le (norm_nonneg _)) (norm_nonneg _)
              _ = 2 * (q : ℝ) ^ Δ * ‖z‖ * A := by ring
          have h1 := Complex.abs_re_le_norm (z ^ boundaryCount G Λ τ v c *
              ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) * Complex.exp (g c z)))
          have h2 := neg_abs_le (z ^ boundaryCount G Λ τ v c *
              ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) *
                Complex.exp (g c z))).re
          linarith
    have hre : 0 < (∑ c, z ^ boundaryCount G Λ τ v c *
        ((normPinnedAt G (childSet Λ v) (childPin τ v c) 0 : ℂ) * Complex.exp (g c z))).re := by
      rw [Complex.re_sum]
      have h1 := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hterm c)
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a₀ (fun _ => A),
        if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have hz4 : 4 * (q : ℝ) * (q : ℝ) ^ Δ * ‖z‖ ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hz'.le (by positivity)) hqρ
      have h2 : (q : ℝ) * (2 * (q : ℝ) ^ Δ * ‖z‖ * A) ≤ A / 2 := by
        have := mul_le_mul_of_nonneg_right hz4 hA.le
        nlinarith
      linarith
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  · push Not at hfree
    have : IsEmpty {u // u ∉ Λ} := ⟨fun u => u.2 (hfree u.1)⟩
    have h21 := (lemma_2_1 q Δ hΔ hq G hG Λ τ).2
    unfold normPinnedAt at h21
    unfold normPinnedPoly
    rw [Polynomial.eval_finsetSum]
    rw [Fintype.sum_unique] at h21 ⊢
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hexp : pinExp G Λ τ default = 0 := by
      by_contra hne
      rw [zero_pow hne] at h21
      exact lt_irrefl _ h21
    rw [hexp, pow_zero]
    exact one_ne_zero

/-! ## 7. Strong induction on the number of free vertices -/

theorem p34_main (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q) (C₀ : ℝ)
    (G : SimpleGraph V) (hG : MaxDegLE G Δ)
    (hCI : ∀ (Λ : Set V) (τ : V → Fin q) (v : V), v ∉ Λ → ∀ a b, childW1 G Λ τ v a b 0 ≤ C₀) :
    ∀ k (Λ : Set V) (τ : V → Fin q), Fintype.card {u // u ∉ Λ} = k →
      p34Zf G Λ τ (p34ρ q Δ C₀) ∧ p34Resp G Λ τ (p34ρ q Δ C₀) (p34α Δ C₀) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Λ τ hk
    have hR : p34Resp G Λ τ (p34ρ q Δ C₀) (p34α Δ C₀) :=
      p34_resp_step q Δ hΔ hq C₀ G hG hCI Λ τ
        (fun Λ' τ' hlt => (ih _ (by omega) Λ' τ' rfl).1)
        (fun Λ' τ' hlt => (ih _ (by omega) Λ' τ' rfl).2)
    exact ⟨p34_zero_step q Δ (by omega) hq G hG Λ τ _ _ (p34_ρ_le_one q Δ C₀)
      (p34_α_le Δ C₀) (p34_qHρ q Δ (by omega) C₀) hR, hR⟩

end

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ 𝒢 : GraphClass, DegBounded 𝒢 Δ → ClosedInduced 𝒢 →
        CouplingIndependent q 𝒢 C₀ {0} →
        ∀ n (G : SimpleGraph (Fin n)), 𝒢 n G →
          ∀ (Λ : Set (Fin n)) (τ : Fin n → Fin q), ∀ z : ℂ, ‖z‖ < ρ₀ →
            (normPinnedPoly G Λ τ).eval z ≠ 0 := by
  refine ⟨p34ρ q Δ C₀, p34_ρ_pos q Δ (by omega) C₀, ?_⟩
  intro 𝒢 hdeg _ hCI n G hG Λ τ z hz
  exact (p34_main q Δ hΔ hq C₀ G (hdeg n G hG)
    (fun Λ τ v hv a b => (hCI n G hG Λ τ v hv a b 0 (Set.mem_singleton 0)).2.2) _ Λ τ rfl).1 z
    (mem_ball_zero_iff.mpr hz)
