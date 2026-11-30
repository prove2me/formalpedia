-- Prove2me | solution 1 for QStateSearch.QS4.hybrid_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:03.373163+00:00
-- url     : https://prove2.me/submissions/4097a9a5-3a89-4120-adf1-373b00ca5ef0

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_df.hex_36.Def_QStateSearch_proverBits
import Definitions.hex_f1.hex_4f.Def_QStateSearch_AccW
import Definitions.hex_74.hex_b7.Def_QStateSearch_val
import Definitions.hex_93.hex_d1.Def_QStateSearch_refl
import Definitions.hex_9a.hex_47.Def_QStateSearch_fid
import Definitions.hex_54.hex_60.Def_QStateSearch_overlap
import Definitions.hex_44.hex_8f.Def_QStateSearch_bitsBefore
import Definitions.hex_83.hex_65.Def_QStateSearch_consistent
import Definitions.hex_2b.hex_8c.Def_QStateSearch_prefixBranch
import Definitions.hex_74.hex_3a.Def_QStateSearch_prefixTranscripts
import Definitions.hex_8b.hex_fd.Def_QStateSearch_IsMeasurableProverFamily
import Definitions.hex_3b.hex_a1.Def_QStateSearch_hyb

-- ===== from Solutions/QS4_CoreProof.lean =====

/-!
# Core model lemmas for the QStateSearch protocol model (shared by all QS4 pieces).

Proved version of QS4_Core (same statements).
Everything here is in namespace `QStateSearch.QS4`.
-/

open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Kraus completeness of every verifier message of a step list. -/
def KrausOK (l : List (Step D W)) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ), Step.vmsg m K ∈ l → ∑ a, (K a)ᴴ * K a = 1

theorem krausOK_verifier (V : Verifier D W) : KrausOK V.steps := V.kraus_complete

/-- Number of query steps of a step list. -/
def nq (l : List (Step D W)) : ℕ :=
  l.countP fun s => match s with
    | .query => true
    | _ => false

theorem numQueries_eq_nq (V : Verifier D W) : numQueries V = nq V.steps := rfl

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem krausOK_tail {s : Step D W} {l : List (Step D W)} (h : KrausOK (s :: l)) : KrausOK l :=
  fun m K hm => h m K (List.mem_cons_of_mem _ hm)

theorem mem_transcripts_prefix' {l : List (Step D W)} {h g : List ℕ} :
    g ∈ transcripts l h → h <+: g := by
  induction l generalizing h with
  | nil => intro hg; simp [transcripts] at hg; subst hg; exact List.prefix_refl _
  | cons st rest ih =>
    cases st with
    | unitary U => intro hg; exact ih hg
    | query => intro hg; exact ih hg
    | vmsg m K =>
      intro hg
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)
    | pmsg b U =>
      intro hg
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)

theorem prefix_append_single_inj {h g : List ℕ} {x y : ℕ} (hx : h ++ [x] <+: g)
    (hy : h ++ [y] <+: g) : x = y := by
  have := List.prefix_of_prefix_length_le hx hy (by simp)
  have h2 : h ++ [x] = h ++ [y] := List.IsPrefix.eq_of_length this (by simp)
  simpa using h2

theorem branch_eq_zero' (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ) (g : List ℕ) (hg : g ∉ transcripts l h) :
    branch O P l φ h s g = 0 := by
  induction l generalizing φ h s with
  | nil =>
    simp only [transcripts, Finset.mem_singleton] at hg
    simp [branch, hg]
  | cons st rest ih =>
    cases st with
    | unitary U => exact ih _ _ _ hg
    | query => exact ih _ _ _ hg
    | vmsg m K =>
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [branch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)
    | pmsg b U =>
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      exact ih _ _ _ (hg _)

theorem mem_prefixTranscripts_prefix' {l : List (Step D W)} {t : ℕ} {h g : List ℕ} :
    g ∈ prefixTranscripts l t h → h <+: g := by
  induction l generalizing h t with
  | nil => intro hg; simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | cons st rest ih =>
    cases st with
    | unitary U => intro hg; exact ih hg
    | query =>
      cases t with
      | zero => intro hg; simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
      | succ t => intro hg; exact ih hg
    | vmsg m K =>
      intro hg
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)
    | pmsg b U =>
      intro hg
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)

theorem prefixBranch_eq_zero' (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ)
    (hg : g ∉ prefixTranscripts l t h) : prefixBranch l t φ h g = 0 := by
  induction l generalizing φ h t with
  | nil =>
    simp only [prefixTranscripts, Finset.mem_singleton] at hg
    simp [prefixBranch, hg]
  | cons st rest ih =>
    cases st with
    | unitary U => exact ih _ _ _ hg
    | query =>
      cases t with
      | zero =>
        simp only [prefixTranscripts, Finset.mem_singleton] at hg
        simp [prefixBranch, hg]
      | succ t => exact ih _ _ _ hg
    | vmsg m K =>
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)
    | pmsg b U =>
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)

/-! matrix facts -/

theorem inner_mulVec_of (M : Matrix (Reg D W) (Reg D W) ℂ) (hM : Mᴴ * M = 1) (φ φ' : Reg D W → ℂ) :
    star (M *ᵥ φ) ⬝ᵥ (M *ᵥ φ') = star φ ⬝ᵥ φ' := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

theorem unitary_ct_mul {n : Type} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  have := (mem_unitaryGroup_iff'.mp U.2)
  exact this

omit [Fintype W] in
theorem ctrlQuery_one : ctrlQuery (W := W) (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  simp only [ctrlQuery, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hw : w = w' <;> by_cases hi : i = i' <;> simp [hc, hw, hi]

theorem ctrlQuery_ct_mul (O : Matrix (Fin D) (Fin D) ℂ) (hO : Oᴴ * O = 1) :
    (ctrlQuery (W := W) O)ᴴ * ctrlQuery (W := W) O = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  have hOij : ∀ i i', ∑ k, star (O k i) * O k i' = if i = i' then 1 else 0 := by
    intro i i'
    have := congrFun (congrFun hO i) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlQuery, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hc : c = c'
  · subst hc
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
      fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, true_and, if_true]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
        by_cases hi : i = i' <;> simp [hi, eq_comm]
      · simp only [Fin.mk_one, Fin.isValue, true_and, one_ne_zero, if_false]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
        simpa using hOij i i'
    · rw [if_neg (by simp [hw])]
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro v _
      by_cases h1 : b = c <;> by_cases h2 : v = w <;> simp_all
  · rw [if_neg (by simp [hc])]
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro v _
    by_cases h1 : b = c <;> by_cases h2 : b = c' <;> simp_all

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem transcripts_disjoint (l : List (Step D W)) (h : List ℕ) {x y : ℕ} (hxy : x ≠ y) :
    Disjoint (transcripts l (h ++ [x])) (transcripts l (h ++ [y])) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hxy (prefix_append_single_inj (mem_transcripts_prefix' h1) (mem_transcripts_prefix' h2))

theorem prefixTranscripts_disjoint (l : List (Step D W)) (t : ℕ) (h : List ℕ) {x y : ℕ}
    (hxy : x ≠ y) :
    Disjoint (prefixTranscripts l t (h ++ [x])) (prefixTranscripts l t (h ++ [y])) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hxy (prefix_append_single_inj (mem_prefixTranscripts_prefix' h1)
    (mem_prefixTranscripts_prefix' h2))

theorem pwd_transcripts (l : List (Step D W)) (h : List ℕ) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun a : Fin m => transcripts l (h ++ [a.val])) := by
  intro a _ b _ hab
  exact transcripts_disjoint l h (fun e => hab (Fin.ext e))

theorem pwd_prefixTranscripts (l : List (Step D W)) (t : ℕ) (h : List ℕ) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun a : Fin m => prefixTranscripts l t (h ++ [a.val])) := by
  intro a _ b _ hab
  exact prefixTranscripts_disjoint l t h (fun e => hab (Fin.ext e))

/-- For `g` in the `a`-th subtree, only the `a`-th term of a vmsg-sum is nonzero. -/
theorem branch_sum_single (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (rest : List (Step D W))
    {m : ℕ} (ψ : Fin m → Reg D W → ℂ) (h : List ℕ) (s : ℕ) (a : Fin m) (g : List ℕ)
    (hg : g ∈ transcripts rest (h ++ [a.val])) :
    ∑ a', branch O P rest (ψ a') (h ++ [a'.val]) s g = branch O P rest (ψ a) (h ++ [a.val]) s g := by
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    apply branch_eq_zero'
    intro hg'
    exact hb (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg')
      (mem_transcripts_prefix' hg)))
  · simp

theorem prefixBranch_sum_single (rest : List (Step D W)) (t : ℕ)
    {m : ℕ} (ψ : Fin m → Reg D W → ℂ) (h : List ℕ) (a : Fin m) (g : List ℕ)
    (hg : g ∈ prefixTranscripts rest t (h ++ [a.val])) :
    ∑ a', prefixBranch rest t (ψ a') (h ++ [a'.val]) g = prefixBranch rest t (ψ a) (h ++ [a.val]) g := by
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    apply prefixBranch_eq_zero'
    intro hg'
    exact hb (Fin.ext (prefix_append_single_inj (mem_prefixTranscripts_prefix' hg')
      (mem_prefixTranscripts_prefix' hg)))
  · simp

theorem kraus_inner {m : ℕ} (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (φ φ' : Reg D W → ℂ) :
    ∑ a, star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') = star φ ⬝ᵥ φ' := by
  have : ∀ a, star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') = star φ ⬝ᵥ (((K a)ᴴ * K a) *ᵥ φ') := by
    intro a
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  simp_rw [this, ← dotProduct_sum]
  rw [← Matrix.sum_mulVec, hK, one_mulVec]

theorem branch_inner' (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (hK : KrausOK l) (s : ℕ) (hO : ∀ s', s ≤ s' → O s' = O' s')
    (hU : ∀ s', s ≤ s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ φ' : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ' h s g
      = star φ ⬝ᵥ φ' := by
  induction l generalizing φ φ' h s with
  | nil => simp [transcripts, branch]
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    cases st with
    | unitary U =>
      simp only [transcripts, branch]
      rw [ih hK' s hO hU]
      exact inner_mulVec_of _ (unitary_ct_mul U) φ φ'
    | query =>
      simp only [transcripts, branch]
      rw [ih hK' (s + 1) (fun s' hs' => hO s' (by omega)) (fun s' hs' => hU s' (by omega))]
      rw [← hO s le_rfl]
      exact inner_mulVec_of _ (ctrlQuery_ct_mul _ (mem_unitaryGroup_iff'.mp (hU s le_rfl))) φ φ'
    | vmsg m K =>
      simp only [transcripts, branch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h m)]
      have : ∀ a : Fin m, ∑ g ∈ transcripts rest (h ++ [a.val]),
          star (∑ a', branch O P rest (K a' *ᵥ φ) (h ++ [a'.val]) s g) ⬝ᵥ
            (∑ a', branch O' P rest (K a' *ᵥ φ') (h ++ [a'.val]) s g)
          = star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') := by
        intro a
        rw [← ih hK' s hO hU (K a *ᵥ φ) (K a *ᵥ φ') (h ++ [a.val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [branch_sum_single O P rest (fun a' => K a' *ᵥ φ) h s a g hg,
          branch_sum_single O' P rest (fun a' => K a' *ᵥ φ') h s a g hg]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      exact kraus_inner K (hK m K (by simp)) φ φ'
    | pmsg b U =>
      simp only [transcripts, branch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b)]
      · rw [ih hK' s hO hU]
        exact inner_mulVec_of _ (unitary_ct_mul _) φ φ'
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [branch_eq_zero' O P rest _ _ s g]
        · simp
        · intro hg'
          exact hz (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg)
            (mem_transcripts_prefix' hg')))
      · simp

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem consistent_nil_right' (P : Prover) [Fintype W] [DecidableEq W] (l : List (Step D W)) (hp : List ℕ) :
    consistent P l hp [] = true := by
  cases l <;> simp [consistent]

theorem consistent_unitary' (P : Prover) (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.unitary U :: rest) hp hr = consistent P rest hp hr := by
  cases hr with
  | nil => simp [consistent_nil_right']
  | cons x hr => simp [consistent]

theorem consistent_query' (P : Prover) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.query :: rest) hp hr = consistent P rest hp hr := by
  cases hr with
  | nil => simp [consistent_nil_right']
  | cons x hr => simp [consistent]

theorem nq_cons_query (rest : List (Step D W)) : nq (.query :: rest) = nq rest + 1 := by
  simp [nq]

theorem nq_cons_unitary (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.unitary U :: rest) = nq rest := by
  simp [nq]

theorem nq_cons_vmsg (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.vmsg m K :: rest) = nq rest := by
  simp [nq]

theorem nq_cons_pmsg (b : ℕ) (U : Fin (2 ^ b) → Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.pmsg b U :: rest) = nq rest := by
  simp [nq]

theorem drop_of_prefix {h g : List ℕ} {x : ℕ} (hg : h ++ [x] <+: g) :
    g.drop h.length = x :: g.drop (h ++ [x]).length := by
  obtain ⟨r, rfl⟩ := hg
  simp

theorem dot_self_eq (φ : Reg D W → ℂ) : star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.conj_mul']

theorem branch_inner_hyb_gen (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (l : List (Step D W)) (hK : KrausOK l) (s t' : ℕ) (ht : t' < nq l)
    (hpre : ∀ s', s' < s + t' → O s' = 1 ∧ O' s' = 1)
    (hpost : ∀ s', s + t' < s' → O s' = O' s')
    (hU : ∀ s', s + t' < s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ h s g
      = ∑ g ∈ prefixTranscripts l t' h,
          if consistent P l h (g.drop h.length) then
            star (ctrlQuery (O (s + t')) *ᵥ prefixBranch l t' φ h g) ⬝ᵥ
              (ctrlQuery (O' (s + t')) *ᵥ prefixBranch l t' φ h g)
          else 0 := by
  induction l generalizing φ h s t' with
  | nil => simp [nq] at ht
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    cases st with
    | unitary U =>
      rw [nq_cons_unitary] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch, consistent_unitary']
      exact ih hK' s t' ht hpre hpost hU _ h
    | query =>
      cases t' with
      | zero =>
        simp only [transcripts, branch, prefixTranscripts, prefixBranch, Nat.add_zero,
          Finset.sum_singleton, List.drop_length, consistent_nil_right', if_true]
        rw [branch_inner' O O' P rest hK' (s + 1) (fun s' hs' => hpost s' (by omega))
          (fun s' hs' => hU s' (by omega))]
      | succ t' =>
        rw [nq_cons_query] at ht
        have h1 := hpre s (by omega)
        simp only [transcripts, branch, prefixTranscripts, prefixBranch, consistent_query']
        rw [h1.1, h1.2]
        have e : s + (t' + 1) = s + 1 + t' := by omega
        rw [e]
        exact ih hK' (s + 1) t' (by omega) (fun s' hs' => hpre s' (by omega))
          (fun s' hs' => hpost s' (by omega)) (fun s' hs' => hU s' (by omega)) _ h
    | vmsg m K =>
      rw [nq_cons_vmsg] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h m),
        Finset.sum_biUnion (pwd_prefixTranscripts rest t' h m)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_congr rfl (fun g hg => by
        rw [branch_sum_single O P rest (fun a' => K a' *ᵥ φ) h s a g hg,
          branch_sum_single O' P rest (fun a' => K a' *ᵥ φ) h s a g hg])]
      rw [ih hK' s t' ht hpre hpost hU (K a *ᵥ φ) (h ++ [a.val])]
      apply Finset.sum_congr rfl
      intro g hg
      rw [prefixBranch_sum_single rest t' (fun a' => K a' *ᵥ φ) h a g hg,
        drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
      simp [consistent]
    | pmsg b U =>
      rw [nq_cons_pmsg] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h (2 ^ b)),
        Finset.sum_biUnion (pwd_prefixTranscripts rest t' h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b), Finset.sum_eq_single (P h b)]
      · rw [ih hK' s t' ht hpre hpost hU _ (h ++ [(P h b).val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t' (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
          (P h b) g hg, drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e).symm
        simp [consistent, this]
      · simp
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [branch_eq_zero' O P rest _ _ s g]
        · simp
        · intro hg'
          exact hz (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg)
            (mem_transcripts_prefix' hg')))
      · simp

theorem prefix_weights_gen' (P : Prover) (l : List (Step D W)) (hK : KrausOK l) (t : ℕ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ prefixTranscripts l t h,
        (if consistent P l h (g.drop h.length) then ∑ x, ‖prefixBranch l t φ h g x‖ ^ 2 else 0)
      = ∑ x, ‖φ x‖ ^ 2 := by
  induction l generalizing φ h t with
  | nil => simp [prefixTranscripts, prefixBranch, consistent_nil_right']
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    have normU : ∀ M : Matrix (Reg D W) (Reg D W) ℂ, Mᴴ * M = 1 →
        ∑ x, ‖(M *ᵥ φ) x‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 := by
      intro M hM
      have := inner_mulVec_of M hM φ φ
      rw [dot_self_eq, dot_self_eq] at this
      exact_mod_cast this
    cases st with
    | unitary U =>
      simp only [prefixTranscripts, prefixBranch, consistent_unitary']
      rw [ih hK' t _ h, normU _ (unitary_ct_mul U)]
    | query =>
      cases t with
      | zero =>
        simp [prefixTranscripts, prefixBranch, consistent_nil_right']
      | succ t =>
        simp only [prefixTranscripts, prefixBranch, consistent_query']
        rw [ih hK' t _ h, ctrlQuery_one, one_mulVec]
    | vmsg m K =>
      simp only [prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_prefixTranscripts rest t h m)]
      have : ∀ a : Fin m, ∑ g ∈ prefixTranscripts rest t (h ++ [a.val]),
          (if consistent P (.vmsg m K :: rest) h (g.drop h.length) then
            ∑ x, ‖(∑ a', prefixBranch rest t (K a' *ᵥ φ) (h ++ [a'.val]) g) x‖ ^ 2 else 0)
          = ∑ x, ‖(K a *ᵥ φ) x‖ ^ 2 := by
        intro a
        rw [← ih hK' t (K a *ᵥ φ) (h ++ [a.val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t (fun a' => K a' *ᵥ φ) h a g hg,
          drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      have hk := kraus_inner K (hK m K (by simp)) φ φ
      simp_rw [dot_self_eq] at hk
      exact_mod_cast hk
    | pmsg b U =>
      simp only [prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_prefixTranscripts rest t h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b)]
      · rw [← normU _ (unitary_ct_mul (U (P h b))), ← ih hK' t _ (h ++ [(P h b).val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
          (P h b) g hg, drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e).symm
        simp [consistent, this]
      · simp

end QStateSearch.QS4


open Matrix MeasureTheory
open scoped ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem acc_nonneg_le_one' (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ s, O s ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) :
    0 ≤ acc V O P ∧ acc V O P ≤ 1 := by
  have hpsd := V.accept_psd
  have hle := V.accept_le_one
  have key : ∀ v : Reg D W → ℂ, 0 ≤ (star v ⬝ᵥ (V.accept *ᵥ v)).re ∧
      (star v ⬝ᵥ (V.accept *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
    intro v
    have h1 := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    have h2 := (Complex.nonneg_iff.mp (hle.dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at h2
    exact ⟨h1, by linarith⟩
  have htot : ∑ g ∈ transcripts V.steps [],
      (star (branch O P V.steps V.init [] 0 g) ⬝ᵥ branch O P V.steps V.init [] 0 g).re = 1 := by
    rw [← Complex.re_sum, branch_inner' O O P V.steps (krausOK_verifier V) 0 (fun _ _ => rfl)
      (fun s _ => hU s), dot_self_eq, V.init_norm]
    simp
  unfold acc
  constructor
  · exact Finset.sum_nonneg fun g _ => (key _).1
  · calc _ ≤ _ := Finset.sum_le_sum fun g _ => (key _).2
      _ = 1 := htot

theorem branch_congr (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ)
    (hO : ∀ s', s ≤ s' → s' < s + nq l → O s' = O' s') :
    branch O P l φ h s = branch O' P l φ h s := by
  induction l generalizing φ h s with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | unitary U =>
      rw [nq_cons_unitary] at hO
      simp only [branch]; exact ih _ _ _ hO
    | query =>
      rw [nq_cons_query] at hO
      simp only [branch]
      rw [hO s le_rfl (by omega)]
      exact ih _ _ _ (fun s' h1 h2 => hO s' (by omega) (by omega))
    | vmsg m K =>
      rw [nq_cons_vmsg] at hO
      simp only [branch]
      funext g
      exact Finset.sum_congr rfl fun a _ => by rw [ih _ _ _ hO]
    | pmsg b U =>
      rw [nq_cons_pmsg] at hO
      simp only [branch]; exact ih _ _ _ hO

theorem acc_congr' (V : Verifier D W) (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (hO : ∀ s, s < numQueries V → O s = O' s) : acc V O P = acc V O' P := by
  unfold acc
  rw [branch_congr O O' P V.steps V.init [] 0 (fun s' _ h2 => hO s' (by simpa [numQueries_eq_nq] using h2))]

theorem dot_self_eq_fin (ψ : Fin D → ℂ) : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.conj_mul']

theorem refl_mem_unitary' (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    refl ψ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  have hs : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq ψ
    rw [hψ] at this
    have h2 := congrArg (· ^ 2) this
    simp only [one_pow] at h2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    exact h2.symm
  have hn : star (⇑ψ) ⬝ᵥ (⇑ψ) = 1 := by
    rw [dot_self_eq_fin]; exact_mod_cast hs
  set Q := vecMulVec (⇑ψ) (star ⇑ψ) with hQdef
  have hQ : Q * Q = Q := by
    rw [hQdef, vecMulVec_mul_vecMulVec, hn, one_smul]
  have hQh : Qᴴ = Q := by
    rw [hQdef, conjTranspose_vecMulVec, star_star]
  rw [mem_unitaryGroup_iff']
  unfold refl
  rw [← hQdef, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, hQh]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hQ]
  module

theorem continuous_refl' : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => refl ψ := by
  unfold refl
  have hc : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => (⇑ψ : Fin D → ℂ) :=
    PiLp.continuous_ofLp 2 _
  exact continuous_const.sub (Continuous.const_smul (hc.matrix_vecMulVec (continuous_star.comp hc)) (2 : ℂ))

theorem continuous_ctrlQuery {X : Type*} [TopologicalSpace X] (O : X → Matrix (Fin D) (Fin D) ℂ)
    (hO : Continuous O) : Continuous fun x => ctrlQuery (W := W) (O x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [ctrlQuery, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact hO.matrix_elem _ _
  · exact continuous_const

theorem continuous_branch {X : Type*} [TopologicalSpace X] (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hO : ∀ s, Continuous fun x => O x s) (P : Prover) (l : List (Step D W)) :
    ∀ (φ : X → Reg D W → ℂ), Continuous φ → ∀ (h : List ℕ) (s : ℕ) (g : List ℕ),
      Continuous fun x => branch (O x) P l (φ x) h s g := by
  induction l with
  | nil =>
    intro φ hφ h s g
    simp only [branch]
    split_ifs
    · exact hφ
    · exact continuous_const
  | cons st rest ih =>
    intro φ hφ h s g
    cases st with
    | unitary U => exact ih _ (continuous_const.matrix_mulVec hφ) _ _ _
    | query => exact ih _ ((continuous_ctrlQuery _ (hO s)).matrix_mulVec hφ) _ _ _
    | vmsg m K =>
      simp only [branch]
      exact continuous_finsetSum _ fun a _ => ih _ (continuous_const.matrix_mulVec hφ) _ _ _
    | pmsg b U => exact ih _ (continuous_const.matrix_mulVec hφ) _ _ _

theorem continuous_acc' {X : Type*} [TopologicalSpace X] (V : Verifier D W)
    (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ) (hO : ∀ s, Continuous fun x => O x s) (P : Prover) :
    Continuous fun x => acc V (O x) P := by
  unfold acc
  refine continuous_finsetSum _ fun g _ => ?_
  have hb := continuous_branch O hO P V.steps (fun _ => V.init) continuous_const [] 0 g
  exact Complex.continuous_re.comp (hb.star.dotProduct (continuous_const.matrix_mulVec hb))

/-- Queried (transcript, length) pairs. -/
def queries : List (Step D W) → List ℕ → Finset (List ℕ × ℕ)
  | [], _ => ∅
  | .unitary _ :: rest, h => queries rest h
  | .query :: rest, h => queries rest h
  | .vmsg m _ :: rest, h => Finset.univ.biUnion fun a : Fin m => queries rest (h ++ [a.val])
  | .pmsg b _ :: rest, h =>
      insert (h, b) (Finset.univ.biUnion fun z : Fin (2 ^ b) => queries rest (h ++ [z.val]))

theorem branch_eq_of_agree (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P P' : Prover)
    (l : List (Step D W)) (h : List ℕ)
    (hag : ∀ x ∈ queries l h, P x.1 x.2 = P' x.1 x.2) (φ : Reg D W → ℂ) (s : ℕ) :
    branch O P l φ h s = branch O P' l φ h s := by
  induction l generalizing φ h s with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | unitary U => simp only [branch]; exact ih _ hag _ _
    | query => simp only [branch]; exact ih _ hag _ _
    | vmsg m K =>
      simp only [branch]
      funext g
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih (h ++ [a.val]) (fun x hx => hag x (by
        simp only [queries, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨a, hx⟩))]
    | pmsg b U =>
      simp only [branch]
      have e : P h b = P' h b := hag (h, b) (by simp [queries])
      rw [e]
      exact ih _ (fun x hx => hag x (by
        simp only [queries, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inr ⟨P' h b, hx⟩)) _ _

theorem finite_provers' (V : Verifier D W) : ∃ S : Finset Prover, ∀ P : Prover, ∃ P' ∈ S,
    ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := by
  classical
  let Q := queries V.steps []
  let rep : ((x : Q) → Fin (2 ^ x.1.2)) → Prover := fun k h b =>
    if hx : (h, b) ∈ Q then k ⟨(h, b), hx⟩ else ⟨0, Nat.two_pow_pos b⟩
  refine ⟨Finset.univ.image rep, fun P => ⟨rep (fun x => P x.1.1 x.1.2),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), fun O => ?_⟩⟩
  apply branch_eq_of_agree
  intro x hx
  obtain ⟨h, b⟩ := x
  simp [rep, Q, hx]

end QStateSearch.QS4

open Matrix MeasureTheory
open scoped ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-! ## Support / prefix structure -/

theorem mem_transcripts_prefix {l : List (Step D W)} {h g : List ℕ} :
    g ∈ transcripts l h → h <+: g := mem_transcripts_prefix'

theorem branch_eq_zero (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ) (g : List ℕ) (hg : g ∉ transcripts l h) :
    branch O P l φ h s g = 0 := branch_eq_zero' O P l φ h s g hg

theorem mem_prefixTranscripts_prefix {l : List (Step D W)} {t : ℕ} {h g : List ℕ} :
    g ∈ prefixTranscripts l t h → h <+: g := mem_prefixTranscripts_prefix'

theorem prefixBranch_eq_zero (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ)
    (hg : g ∉ prefixTranscripts l t h) : prefixBranch l t φ h g = 0 := prefixBranch_eq_zero' l t φ h g hg

/-! ## Isometry of the run (fixed deterministic prover) -/

/-- The run is an isometry: inner products are preserved, summed over complete transcripts,
when the two schedules agree and are unitary on all slots `≥ s`. -/
theorem branch_inner (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (hK : KrausOK l) (s : ℕ) (hO : ∀ s', s ≤ s' → O s' = O' s')
    (hU : ∀ s', s ≤ s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ φ' : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ' h s g
      = star φ ⬝ᵥ φ' := branch_inner' O O' P l hK s hO hU φ φ' h

/-- Hybrid inner product: two schedules that are the identity before slot `t` and agree
(and are unitary) after slot `t`. The total inner product of the two final runs is the sum over
identity-prefix transcripts consistent with `P` of the inner products of the two query outputs. -/
theorem branch_inner_hyb (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (l : List (Step D W)) (hK : KrausOK l) (t : ℕ) (ht : t < nq l)
    (hpre : ∀ s', s' < t → O s' = 1 ∧ O' s' = 1)
    (hpost : ∀ s', t < s' → O s' = O' s')
    (hU : ∀ s', t < s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ : Reg D W → ℂ) :
    ∑ g ∈ transcripts l [], star (branch O P l φ [] 0 g) ⬝ᵥ branch O' P l φ [] 0 g
      = ∑ g ∈ prefixTranscripts l t [],
          if consistent P l [] g then
            star (ctrlQuery (O t) *ᵥ prefixBranch l t φ [] g) ⬝ᵥ
              (ctrlQuery (O' t) *ᵥ prefixBranch l t φ [] g)
          else 0 := by
  have := branch_inner_hyb_gen O O' P l hK 0 t ht (by simpa using hpre) (by simpa using hpost)
    (by simpa using hU) φ []
  simpa using this

/-- Weights of the identity-prefix execution against a fixed prover sum to the squared norm of
the start vector (general prefix `h`). -/
theorem prefix_weights_gen (P : Prover) (l : List (Step D W)) (hK : KrausOK l) (t : ℕ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ prefixTranscripts l t h,
        (if consistent P l h (g.drop h.length) then ∑ x, ‖prefixBranch l t φ h g x‖ ^ 2 else 0)
      = ∑ x, ‖φ x‖ ^ 2 := prefix_weights_gen' P l hK t φ h

theorem prefix_weights (P : Prover) (V : Verifier D W) (t : ℕ) :
    ∑ g ∈ prefixTranscripts V.steps t [],
        (if consistent P V.steps [] g then ∑ x, ‖prefixBranch V.steps t V.init [] g x‖ ^ 2 else 0)
      = 1 := by
  have := prefix_weights_gen P V.steps (krausOK_verifier V) t V.init []
  simpa [V.init_norm] using this

/-! ## Acceptance probabilities -/

theorem acc_nonneg_le_one (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ s, O s ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) :
    0 ≤ acc V O P ∧ acc V O P ≤ 1 := acc_nonneg_le_one' V O hU P

/-- The run only looks at the slots `< numQueries V`. -/
theorem acc_congr (V : Verifier D W) (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (hO : ∀ s, s < numQueries V → O s = O' s) : acc V O P = acc V O' P := acc_congr' V O O' P hO

/-- Only finitely many provers matter: every prover has the same runs as one from a fixed
finite set. -/
theorem finite_provers (V : Verifier D W) : ∃ S : Finset Prover, ∀ P : Prover, ∃ P' ∈ S,
    ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := finite_provers' V

theorem refl_mem_unitary (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    refl ψ ∈ Matrix.unitaryGroup (Fin D) ℂ := refl_mem_unitary' ψ hψ

theorem continuous_refl : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => refl ψ := continuous_refl'

/-- Continuity of acceptance probabilities in the oracle schedule entries. -/
theorem continuous_acc {X : Type*} [TopologicalSpace X] (V : Verifier D W)
    (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ) (hO : ∀ s, Continuous fun x => O x s) (P : Prover) :
    Continuous fun x => acc V (O x) P := continuous_acc' V O hO P

end QStateSearch.QS4

-- ===== from Solutions/QS4_HybA.lean =====

open Matrix
open scoped ComplexOrder

namespace QStateSearch.QS4

/-- PSD form on families of vectors indexed by a finset of transcripts. -/
noncomputable def psdForm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (s : Finset (List ℕ))
    (a b : List ℕ → n → ℂ) : ℂ :=
  ∑ h ∈ s, star (a h) ⬝ᵥ (A *ᵥ b h)

@[instance_reducible] noncomputable def psdCore {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (s : Finset (List ℕ)) : PreInnerProductSpace.Core ℂ (List ℕ → n → ℂ) where
  inner a b := psdForm A s a b
  conj_inner_symm a b := by
    simp only [psdForm, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [starRingEnd_apply, star_dotProduct, star_star, star_mulVec, hA.isHermitian.eq,
      ← dotProduct_mulVec]
  re_inner_nonneg a := by
    simp only [psdForm, map_sum]
    exact Finset.sum_nonneg fun h _ => hA.re_dotProduct_nonneg (a h)
  add_left a b c := by
    simp only [psdForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [star_add, add_dotProduct]
  smul_left a b r := by
    simp only [psdForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Pi.smul_apply, star_smul, smul_dotProduct, smul_eq_mul, starRingEnd_apply]

theorem psdForm_cs {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (s : Finset (List ℕ)) (a b : List ℕ → n → ℂ) :
    ‖psdForm A s a b‖ ^ 2 ≤ (psdForm A s a a).re * (psdForm A s b b).re := by
  let _ := psdCore A hA s
  have h1 := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) a b
  have h2 : psdForm A s b a = star (psdForm A s a b) := by
    have := (psdCore A hA s).conj_inner_symm a b
    change starRingEnd ℂ (psdForm A s b a) = psdForm A s a b at this
    rw [← this, starRingEnd_apply, star_star]
  have h3 : ‖psdForm A s b a‖ = ‖psdForm A s a b‖ := by rw [h2, norm_star]
  change ‖psdForm A s a b‖ * ‖psdForm A s b a‖ ≤ (psdForm A s a a).re * (psdForm A s b b).re at h1
  rw [h3] at h1
  nlinarith [h1]

theorem psdForm_re_nonneg {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (s : Finset (List ℕ)) (a : List ℕ → n → ℂ) : 0 ≤ (psdForm A s a a).re := by
  simp only [psdForm, Complex.re_sum]
  exact Finset.sum_nonneg fun h _ => hA.re_dotProduct_nonneg (a h)

/-- Algebra: `(x - y)^2 ≤ 1 - F^2` when `F ≤ √(xy) + √((1-x)(1-y))`. -/
theorem fid_algebra (x y F : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hF0 : 0 ≤ F) (hF : F ≤ Real.sqrt x * Real.sqrt y + Real.sqrt (1 - x) * Real.sqrt (1 - y)) :
    (x - y) ^ 2 ≤ 1 - F ^ 2 := by
  set p := Real.sqrt x
  set q := Real.sqrt y
  set p' := Real.sqrt (1 - x)
  set q' := Real.sqrt (1 - y)
  have hp : p ^ 2 = x := Real.sq_sqrt hx0
  have hq : q ^ 2 = y := Real.sq_sqrt hy0
  have hp' : p' ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hq' : q' ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  have p0 : 0 ≤ p := Real.sqrt_nonneg _
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have p'0 : 0 ≤ p' := Real.sqrt_nonneg _
  have q'0 : 0 ≤ q' := Real.sqrt_nonneg _
  have hG : 1 - (p * q + p' * q') ^ 2 = (p * q' - p' * q) ^ 2 := by
    have : (p ^ 2 + p' ^ 2) * (q ^ 2 + q' ^ 2) = 1 := by rw [hp, hp', hq, hq']; ring
    nlinarith [this]
  have hxy : x - y = (p * q' - p' * q) * (p * q' + p' * q) := by
    rw [← hp, ← hq]
    have e1 : p ^ 2 = p ^ 2 * (q ^ 2 + q' ^ 2) := by rw [hq, hq']; ring
    have e2 : q ^ 2 = q ^ 2 * (p ^ 2 + p' ^ 2) := by rw [hp, hp']; ring
    rw [e1]; nth_rewrite 2 [e2]; ring
  have hS : (p * q' + p' * q) ^ 2 ≤ 1 := by
    have : (p ^ 2 + p' ^ 2) * (q' ^ 2 + q ^ 2) = 1 := by rw [hp, hp', hq, hq']; ring
    nlinarith [sq_nonneg (p * q - p' * q')]
  have hF2 : F ^ 2 ≤ (p * q + p' * q') ^ 2 := by
    exact pow_le_pow_left₀ hF0 hF 2
  rw [hxy, mul_pow]
  have : 0 ≤ (p * q' - p' * q) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hS this]

/-- Abstract fidelity / distinguishing inequality for a finite family of vectors. -/
theorem fid_ineq {n : Type} [Fintype n] [DecidableEq n] (s : Finset (List ℕ)) (a b : List ℕ → n → ℂ)
    (A : Matrix n n ℂ) (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (ha : ∑ h ∈ s, star (a h) ⬝ᵥ a h = 1) (hb : ∑ h ∈ s, star (b h) ⬝ᵥ b h = 1) :
    |(∑ h ∈ s, (star (a h) ⬝ᵥ (A *ᵥ a h)).re) - ∑ h ∈ s, (star (b h) ⬝ᵥ (A *ᵥ b h)).re|
      ≤ Real.sqrt (1 - ‖∑ h ∈ s, star (a h) ⬝ᵥ b h‖ ^ 2) := by
  set x := ∑ h ∈ s, (star (a h) ⬝ᵥ (A *ᵥ a h)).re
  set y := ∑ h ∈ s, (star (b h) ⬝ᵥ (A *ᵥ b h)).re
  have hxA : x = (psdForm A s a a).re := by simp [x, psdForm]
  have hyA : y = (psdForm A s b b).re := by simp [y, psdForm]
  have split : ∀ c d : List ℕ → n → ℂ, ∑ h ∈ s, star (c h) ⬝ᵥ d h =
      psdForm A s c d + psdForm (1 - A) s c d := by
    intro c d
    simp only [psdForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [sub_mulVec, one_mulVec, dotProduct_sub]; ring
  have hx1 : 1 - x = (psdForm (1 - A) s a a).re := by
    have := split a a; rw [ha] at this
    have h' := congrArg Complex.re this
    simp only [Complex.add_re, Complex.one_re] at h'
    rw [hxA]; linarith
  have hy1 : 1 - y = (psdForm (1 - A) s b b).re := by
    have := split b b; rw [hb] at this
    have h' := congrArg Complex.re this
    simp only [Complex.add_re, Complex.one_re] at h'
    rw [hyA]; linarith
  have x0 : 0 ≤ x := hxA ▸ psdForm_re_nonneg A hA s a
  have y0 : 0 ≤ y := hyA ▸ psdForm_re_nonneg A hA s b
  have x1 : x ≤ 1 := by have := psdForm_re_nonneg (1 - A) hA1 s a; linarith
  have y1 : y ≤ 1 := by have := psdForm_re_nonneg (1 - A) hA1 s b; linarith
  have c1 : ‖psdForm A s a b‖ ≤ Real.sqrt x * Real.sqrt y := by
    rw [← Real.sqrt_mul x0, hxA, hyA]
    exact Real.le_sqrt_of_sq_le (psdForm_cs A hA s a b)
  have c2 : ‖psdForm (1 - A) s a b‖ ≤ Real.sqrt (1 - x) * Real.sqrt (1 - y) := by
    rw [← Real.sqrt_mul (by linarith), hx1, hy1]
    exact Real.le_sqrt_of_sq_le (psdForm_cs (1 - A) hA1 s a b)
  have hF : ‖∑ h ∈ s, star (a h) ⬝ᵥ b h‖ ≤
      Real.sqrt x * Real.sqrt y + Real.sqrt (1 - x) * Real.sqrt (1 - y) := by
    rw [split]; exact (norm_add_le _ _).trans (add_le_add c1 c2)
  apply Real.abs_le_sqrt
  exact fid_algebra x y _ x0 x1 y0 y1 (norm_nonneg _) hF

end QStateSearch.QS4

-- ===== from Solutions/QS4_Hyb.lean =====

open Matrix

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem ctrlQuery_mulVec_apply (O : Matrix (Fin D) (Fin D) ℂ) (φ : Reg D W → ℂ) (c : Fin 2)
    (i : Fin D) (w : W) :
    (ctrlQuery O *ᵥ φ) (c, i, w) = if c = 0 then φ (c, i, w) else ∑ j, O i j * φ (c, j, w) := by
  simp only [mulVec, dotProduct, ctrlQuery, Matrix.of_apply, Fintype.sum_prod_type]
  split_ifs with hc
  · subst hc
    simp [ite_and, Finset.sum_ite_eq]
  · simp [ite_and, Finset.sum_ite_eq]

theorem ctrlQuery_one_mulVec' (φ : Reg D W → ℂ) :
    ctrlQuery (W := W) (1 : Matrix (Fin D) (Fin D) ℂ) *ᵥ φ = φ := by
  funext ⟨c, i, w⟩
  rw [ctrlQuery_mulVec_apply]
  split_ifs <;> simp [Matrix.one_apply]

theorem star_dot_self {n : Type} [Fintype n] (φ : n → ℂ) :
    star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- The projected part `(|1⟩⟨1| ⊗ |ψ⟩⟨ψ| ⊗ I) φ`. -/
noncomputable def projPart (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) : Reg D W → ℂ :=
  fun x => if x.1 = 0 then 0 else ψ x.2.1 * ∑ j, star (ψ j) * φ (x.1, j, x.2.2)

theorem ctrlQuery_refl_mulVec (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) :
    ctrlQuery (W := W) (refl ψ) *ᵥ φ = φ - (2 : ℂ) • projPart ψ φ := by
  funext ⟨c, i, w⟩
  rw [ctrlQuery_mulVec_apply]
  simp only [projPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hc
  · simp
  · simp only [refl, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem ctrl_refl_inner (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) :
    star (ctrlQuery (W := W) (refl ψ) *ᵥ φ) ⬝ᵥ (ctrlQuery (W := W) 1 *ᵥ φ) =
      ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) - 2 * ((∑ w, ‖∑ i, star (ψ i) * φ (1, i, w)‖ ^ 2 : ℝ) : ℂ) := by
  rw [ctrlQuery_one_mulVec', ctrlQuery_refl_mulVec, star_sub, sub_dotProduct, star_dot_self,
    star_smul, smul_dotProduct, smul_eq_mul]
  congr 1
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  congr 1
  push_cast
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, projPart, Pi.star_apply]
  simp only [Fin.isValue, if_true, star_zero, zero_mul, Finset.sum_const_zero, zero_add,
    one_ne_zero, if_false]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Complex.conj_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', starRingEnd_apply]
  ring

theorem hyb_mem_unitary (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) (t s : ℕ) :
    hyb ψ t s ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  unfold hyb
  split_ifs
  · exact one_mem _
  · exact refl_mem_unitary ψ hψ

/-- One hybrid step. -/
theorem hybrid_one_step (V : Verifier D W) (P : Prover) (ψ : EuclideanSpace ℂ (Fin D))
    (hψ : ‖ψ‖ = 1) (s : ℕ) (hs : s < numQueries V) :
    |acc V (hyb ψ s) P - acc V (hyb ψ (s + 1)) P| ≤
      2 * Real.sqrt (∑ h ∈ prefixTranscripts V.steps s [],
        if consistent P V.steps [] h then overlap ψ (prefixBranch V.steps s V.init [] h) else 0) := by
  have hK := krausOK_verifier V
  have hinit : star V.init ⬝ᵥ V.init = 1 := by rw [star_dot_self, V.init_norm]; simp
  have ha := branch_inner (hyb ψ s) (hyb ψ s) P V.steps hK 0 (fun _ _ => rfl)
    (fun s' _ => hyb_mem_unitary ψ hψ s s') V.init V.init []
  have hb := branch_inner (hyb ψ (s + 1)) (hyb ψ (s + 1)) P V.steps hK 0 (fun _ _ => rfl)
    (fun s' _ => hyb_mem_unitary ψ hψ (s + 1) s') V.init V.init []
  rw [hinit] at ha hb
  have hab := branch_inner_hyb (hyb ψ s) (hyb ψ (s + 1)) P V.steps hK s hs
    (fun s' hs' => by simp [hyb, hs', Nat.lt_succ_of_lt hs'])
    (fun s' hs' => by
      have h1 : ¬ s' < s := by omega
      have h2 : ¬ s' < s + 1 := by omega
      simp [hyb, h1, h2])
    (fun s' _ => hyb_mem_unitary ψ hψ s s') V.init
  have fid := fid_ineq (transcripts V.steps [])
    (fun g => branch (hyb ψ s) P V.steps V.init [] 0 g)
    (fun g => branch (hyb ψ (s + 1)) P V.steps V.init [] 0 g)
    V.accept V.accept_psd V.accept_le_one ha hb
  have hs1 : hyb ψ s s = refl ψ := by simp [hyb]
  have hs2 : hyb ψ (s + 1) s = 1 := by simp [hyb]
  rw [hab, hs1, hs2] at fid
  -- the inner product
  set T := prefixTranscripts V.steps s []
  set wt : List ℕ → ℝ := fun g => ∑ x, ‖prefixBranch V.steps s V.init [] g x‖ ^ 2
  set u : List ℕ → ℝ := fun g =>
    ∑ w, ‖∑ i, star (ψ i) * prefixBranch V.steps s V.init [] g (1, i, w)‖ ^ 2
  set U1 : ℝ := ∑ g ∈ T, if consistent P V.steps [] g then u g else 0
  have hz : (∑ g ∈ T, if consistent P V.steps [] g then
      star (ctrlQuery (W := W) (refl ψ) *ᵥ prefixBranch V.steps s V.init [] g) ⬝ᵥ
        (ctrlQuery (W := W) 1 *ᵥ prefixBranch V.steps s V.init [] g) else 0) =
      ((1 - 2 * U1 : ℝ) : ℂ) := by
    have hw := prefix_weights P V s
    have e : ∀ g ∈ T, (if consistent P V.steps [] g then
        star (ctrlQuery (W := W) (refl ψ) *ᵥ prefixBranch V.steps s V.init [] g) ⬝ᵥ
          (ctrlQuery (W := W) 1 *ᵥ prefixBranch V.steps s V.init [] g) else 0) =
        (((if consistent P V.steps [] g then wt g else 0) -
          2 * (if consistent P V.steps [] g then u g else 0) : ℝ) : ℂ) := by
      intro g _
      split_ifs
      · rw [ctrl_refl_inner, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      · simp
    rw [Finset.sum_congr rfl e, ← Complex.ofReal_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
  rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs] at fid
  have u0 : ∀ g, 0 ≤ u g := fun g => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have U10 : 0 ≤ U1 := Finset.sum_nonneg fun g _ => by split_ifs; exacts [u0 g, le_rfl]
  have hUle : U1 ≤ ∑ h ∈ T,
      if consistent P V.steps [] h then overlap ψ (prefixBranch V.steps s V.init [] h) else 0 := by
    refine Finset.sum_le_sum fun g _ => ?_
    split_ifs
    · simp only [u, overlap, Fin.sum_univ_two]
      have : 0 ≤ ∑ w : W, ‖∑ i, star (ψ i) * prefixBranch V.steps s V.init [] g (0, i, w)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · exact le_rfl
  refine fid.trans ?_
  rw [Real.sqrt_le_iff]
  set Ut := ∑ h ∈ T,
      if consistent P V.steps [] h then overlap ψ (prefixBranch V.steps s V.init [] h) else 0
  have Ut0 : 0 ≤ Ut := U10.trans hUle
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt Ut0]
  nlinarith

theorem hybrid_pointwise' (V : Verifier D W) (P : Prover) (ψ : EuclideanSpace ℂ (Fin D))
    (hψ : ‖ψ‖ = 1) :
    |AccW V (refl ψ) P - AccW V 1 P| ≤
      ∑ s ∈ Finset.range (numQueries V), 2 * Real.sqrt (∑ h ∈ prefixTranscripts V.steps s [],
        if consistent P V.steps [] h then overlap ψ (prefixBranch V.steps s V.init [] h) else 0) := by
  have h0 : AccW V (refl ψ) P = acc V (hyb ψ 0) P := by
    unfold AccW; congr 1
  have hn : AccW V 1 P = acc V (hyb ψ (numQueries V)) P := by
    unfold AccW
    exact acc_congr V _ _ P (fun s' hs' => by simp [hyb, hs'])
  rw [h0, hn, ← Finset.sum_range_sub' (fun t => acc V (hyb ψ t) P)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  exact hybrid_one_step V P ψ hψ s (Finset.mem_range.mp hs)

end QStateSearch.QS4

theorem solution {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (V : QStateSearch.Verifier D W) (P : QStateSearch.Prover) (ψ : EuclideanSpace ℂ (Fin D))
    (hψ : ‖ψ‖ = 1) :
    |QStateSearch.AccW V (QStateSearch.refl ψ) P - QStateSearch.AccW V 1 P| ≤
      ∑ s ∈ Finset.range (QStateSearch.numQueries V), 2 * Real.sqrt
        (∑ h ∈ QStateSearch.prefixTranscripts V.steps s [],
          if QStateSearch.consistent P V.steps [] h then
            QStateSearch.overlap ψ (QStateSearch.prefixBranch V.steps s V.init [] h) else 0) :=
  QStateSearch.QS4.hybrid_pointwise' V P ψ hψ
