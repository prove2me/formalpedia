-- Prove2me | solution 1 for DetPermanentApprox.Main.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:40:16.067311+00:00
-- url     : https://prove2.me/submissions/82586e3e-0ed1-4f00-b067-c4e1c9900a58

import Mathlib
import Definitions.hex_08.hex_b2.Def_DetPermanentApprox_Main_Matchings
import Theorems.hex_e8.hex_ff.Thm_DetPermanentApprox_Main_eq_2_7_degree_bound

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace DEG
open DetPermanentApprox.Main
open EdmondsMatching65.Polyhedron (IsMatching)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Matchings all of whose edges lie inside `S`, as a sum over all edge sets. -/
def Within (G : DetPermanentApprox.Main.Graph V E) (S : Finset V) (M : Finset E) : Prop :=
  ∀ e ∈ M, ∀ x ∈ G.ends e, x ∈ S

open Classical in
noncomputable def rZ (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (S : Finset V) : ℝ :=
  ∑ M : Finset E, if IsMatching G M ∧ Within G S M then ∏ e ∈ M, w e else 0

open Classical in
/-- Weight of the matchings inside `S` that contain the edge `e`. -/
noncomputable def rX (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (S : Finset V) (e : E) : ℝ :=
  ∑ M : Finset E, if IsMatching G M ∧ Within G S M ∧ e ∈ M then ∏ f ∈ M, w f else 0

lemma sum_matching (G : DetPermanentApprox.Main.Graph V E) (f : Finset E → ℝ) :
    ∑ M : Matching G, f M.val =
      ∑ M : Finset E, (open Classical in if IsMatching G M then f M else 0) := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

lemma restrictedZ_eq (G : DetPermanentApprox.Main.Graph V E) (S : Finset V) (w : E → ℝ) :
    restrictedZ G S w = rZ G w S := by
  classical
  unfold restrictedZ rZ
  simp only [matchingWeight]
  rw [sum_matching G (fun M => if ∀ e ∈ M, ∀ v ∈ G.ends e, v ∈ S then ∏ e ∈ M, w e else 0)]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h1 : IsMatching G M <;> by_cases h2 : Within G S M <;>
    simp_all [Within, matchingWeight]

lemma Z_eq (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) : Z G w = rZ G w Finset.univ := by
  classical
  unfold Z MaxEntOCRS.partitionFn MaxEntOCRS.mdWeight rZ
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h1 : IsMatching G M <;> simp_all [Within]

lemma rZ_nonneg (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset V) :
    0 ≤ rZ G w S := by
  classical
  unfold rZ
  refine Finset.sum_nonneg fun M _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun e _ => hw e
  · exact le_rfl

lemma rX_nonneg (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset V) (e : E) :
    0 ≤ rX G w S e := by
  classical
  unfold rX
  refine Finset.sum_nonneg fun M _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun e _ => hw e
  · exact le_rfl

lemma rZ_mono (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {S T : Finset V}
    (hST : S ⊆ T) : rZ G w S ≤ rZ G w T := by
  classical
  unfold rZ
  refine Finset.sum_le_sum fun M _ => ?_
  by_cases h1 : IsMatching G M ∧ Within G S M
  · have h2 : IsMatching G M ∧ Within G T M :=
      ⟨h1.1, fun e he x hx => hST (h1.2 e he x hx)⟩
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs
    · exact Finset.prod_nonneg fun e _ => hw e
    · exact le_rfl

lemma one_le_rZ (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset V) :
    1 ≤ rZ G w S := by
  classical
  unfold rZ
  have h0 : (if IsMatching G (∅ : Finset E) ∧ Within G S ∅ then ∏ e ∈ (∅ : Finset E), w e
      else 0) = 1 := by
    rw [if_pos ⟨by simp [IsMatching], by simp [Within]⟩]; simp
  rw [← h0]
  refine Finset.single_le_sum (f := fun M => if IsMatching G M ∧ Within G S M then
    ∏ e ∈ M, w e else 0) (fun M _ => ?_) (Finset.mem_univ _)
  split_ifs
  · exact Finset.prod_nonneg fun e _ => hw e
  · exact le_rfl

/-- In a matching, at most one edge meets a given vertex. -/
lemma sum_incident_matching (G : DetPermanentApprox.Main.Graph V E) (M : Finset E) (hM : IsMatching G M) (v : V)
    (p : ℝ) :
    (∑ e : E, (open Classical in if v ∈ G.ends e ∧ e ∈ M then p else 0)) =
      (open Classical in if ∃ e ∈ M, v ∈ G.ends e then p else 0) := by
  classical
  by_cases h : ∃ e ∈ M, v ∈ G.ends e
  · obtain ⟨e0, he0, hv0⟩ := h
    rw [if_pos ⟨e0, he0, hv0⟩, Finset.sum_eq_single e0]
    · rw [if_pos ⟨hv0, he0⟩]
    · intro f _ hf
      rw [if_neg]
      rintro ⟨hvf, hfM⟩
      exact hM f hfM e0 he0 hf v hvf hv0
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg]
    rintro ⟨hvf, hfM⟩
    exact h ⟨f, hfM, hvf⟩

/-- Split according to whether `v` is covered. -/
lemma rZ_split (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (S : Finset V) (v : V) :
    rZ G w S = rZ G w (S.erase v) +
      ∑ e : E, (open Classical in if v ∈ G.ends e then rX G w S e else 0) := by
  classical
  unfold rZ rX
  have : ∀ e : E, (if v ∈ G.ends e then ∑ M : Finset E,
      (if IsMatching G M ∧ Within G S M ∧ e ∈ M then ∏ f ∈ M, w f else 0) else 0) =
      ∑ M : Finset E, (if v ∈ G.ends e then
        (if IsMatching G M ∧ Within G S M ∧ e ∈ M then ∏ f ∈ M, w f else 0) else 0) := by
    intro e; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hM : IsMatching G M ∧ Within G S M
  · have key := sum_incident_matching G M hM.1 v (∏ f ∈ M, w f)
    have hrw : ∀ e : E, (if v ∈ G.ends e then
        (if IsMatching G M ∧ Within G S M ∧ e ∈ M then ∏ f ∈ M, w f else 0) else 0) =
        (if v ∈ G.ends e ∧ e ∈ M then ∏ f ∈ M, w f else 0) := by
      intro e
      by_cases h1 : v ∈ G.ends e <;> by_cases h2 : e ∈ M <;> simp [h1, h2, hM]
    simp_rw [hrw, key]
    rw [if_pos hM]
    by_cases hc : ∃ e ∈ M, v ∈ G.ends e
    · rw [if_pos hc, if_neg]
      · simp
      · rintro ⟨_, hW⟩
        obtain ⟨e, he, hv⟩ := hc
        exact (Finset.mem_erase.1 (hW e he v hv)).1 rfl
    · rw [if_neg hc, if_pos]
      · simp
      · refine ⟨hM.1, fun e he x hx => Finset.mem_erase.2 ⟨?_, hM.2 e he x hx⟩⟩
        rintro rfl
        exact hc ⟨e, he, hx⟩
  · rw [if_neg hM, if_neg, zero_add]
    · refine (Finset.sum_eq_zero fun e _ => ?_).symm
      split_ifs with h1 h2
      · exact absurd ⟨h2.1, h2.2.1⟩ hM
      · rfl
      · rfl
    · rintro ⟨h1, h2⟩
      exact hM ⟨h1, fun e he x hx => Finset.mem_of_mem_erase (h2 e he x hx)⟩

/-- Toggle `e` in an edge set. -/
def toggle (e : E) : Finset E ≃ Finset E where
  toFun M := symmDiff M {e}
  invFun M := symmDiff M {e}
  left_inv M := by simp [symmDiff_symmDiff_cancel_right]
  right_inv M := by simp [symmDiff_symmDiff_cancel_right]

lemma sum_mem_eq_sum_insert (e : E) (f : Finset E → ℝ) :
    (∑ M : Finset E, (open Classical in if e ∈ M then f M else 0)) =
      ∑ M : Finset E, (open Classical in if e ∉ M then f (insert e M) else 0) := by
  classical
  rw [← (toggle e).sum_comp]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [toggle, Equiv.coe_fn_mk]
  by_cases he : e ∈ M
  · have : e ∉ symmDiff M {e} := by simp [Finset.mem_symmDiff, he]
    simp [this, he]
  · have h2 : symmDiff M {e} = insert e M := by
      ext x; by_cases hx : x = e <;> simp [Finset.mem_symmDiff, hx, he]
    simp [h2, he]

/-- Removing an edge `e = ab` from the matchings containing it. -/
lemma rX_eq (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (S : Finset V) (e : E) (a b : V)
    (hab : G.ends e = s(a, b)) (ha : a ∈ S) (hb : b ∈ S) :
    rX G w S e = w e * rZ G w ((S.erase a).erase b) := by
  classical
  unfold rX rZ
  rw [Finset.mul_sum]
  have h1 : ∀ M : Finset E, (if IsMatching G M ∧ Within G S M ∧ e ∈ M then ∏ f ∈ M, w f
      else 0) = if e ∈ M then (if IsMatching G M ∧ Within G S M then ∏ f ∈ M, w f else 0)
      else 0 := by
    intro M; by_cases h : e ∈ M <;> simp [h]
  simp_rw [h1]
  rw [sum_mem_eq_sum_insert e (fun M => if IsMatching G M ∧ Within G S M then
    ∏ f ∈ M, w f else 0)]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hae : a ∈ G.ends e := by rw [hab]; exact Sym2.mem_mk_left a b
  have hbe : b ∈ G.ends e := by rw [hab]; exact Sym2.mem_mk_right a b
  by_cases heM : e ∈ M
  · rw [if_neg (not_not.2 heM), if_neg, mul_zero]
    rintro ⟨_, hW⟩
    have := hW e heM a hae
    simp at this
  · rw [if_pos heM]
    have hiff : (IsMatching G (insert e M) ∧ Within G S (insert e M)) ↔
        (IsMatching G M ∧ Within G ((S.erase a).erase b) M) := by
      constructor
      · rintro ⟨hm, hw⟩
        refine ⟨fun f hf g hg hfg x hx => hm f (Finset.mem_insert_of_mem hf) g
          (Finset.mem_insert_of_mem hg) hfg x hx, fun f hf x hx => ?_⟩
        have hfe : f ≠ e := fun h => heM (h ▸ hf)
        have hxS := hw f (Finset.mem_insert_of_mem hf) x hx
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hxS⟩⟩
        · rintro rfl
          exact hm e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf)
            (Ne.symm hfe) x hbe hx
        · rintro rfl
          exact hm e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf)
            (Ne.symm hfe) x hae hx
      · rintro ⟨hm, hw⟩
        have hav : ∀ f ∈ M, ∀ x ∈ G.ends f, x ≠ a ∧ x ≠ b := by
          intro f hf x hx
          have := hw f hf x hx
          simp only [Finset.mem_erase] at this
          exact ⟨this.2.1, this.1⟩
        have hends : ∀ x ∈ G.ends e, x = a ∨ x = b := by
          intro x hx; rw [hab] at hx; exact Sym2.mem_iff.1 hx
        refine ⟨?_, ?_⟩
        · intro f hf g hg hfg x hxf hxg
          rcases Finset.mem_insert.1 hf with rfl | hf'
          · rcases Finset.mem_insert.1 hg with rfl | hg'
            · exact hfg rfl
            · rcases hends x hxf with rfl | rfl
              · exact (hav g hg' x hxg).1 rfl
              · exact (hav g hg' x hxg).2 rfl
          · rcases Finset.mem_insert.1 hg with rfl | hg'
            · rcases hends x hxg with rfl | rfl
              · exact (hav f hf' x hxf).1 rfl
              · exact (hav f hf' x hxf).2 rfl
            · exact hm f hf' g hg' hfg x hxf hxg
        · intro f hf x hx
          rcases Finset.mem_insert.1 hf with rfl | hf'
          · rcases hends x hx with rfl | rfl
            · exact ha
            · exact hb
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hw f hf' x hx))
    by_cases hc : IsMatching G M ∧ Within G ((S.erase a).erase b) M
    · rw [if_pos (hiff.2 hc), if_pos hc, Finset.prod_insert heM]
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc, mul_zero]

lemma rX_eq_zero (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (S : Finset V) (e : E) (x : V)
    (hx : x ∈ G.ends e) (hxS : x ∉ S) : rX G w S e = 0 := by
  classical
  unfold rX
  refine Finset.sum_eq_zero fun M _ => ?_
  rw [if_neg]
  rintro ⟨_, hW, heM⟩
  exact hxS (hW e heM x hx)

lemma rX_le (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset V) (v : V) (e : E)
    (hv : v ∈ G.ends e) : rX G w S e ≤ w e * rZ G w (S.erase v) := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
  have hab' : G.ends e = s(a, b) := hab.symm
  have hnn : 0 ≤ w e * rZ G w (S.erase v) := mul_nonneg (hw e) (rZ_nonneg G w hw _)
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · rw [rX_eq G w S e a b hab' ha hb]
      refine mul_le_mul_of_nonneg_left (rZ_mono G w hw ?_) (hw e)
      intro x hx
      rw [hab'] at hv
      simp only [Finset.mem_erase] at hx ⊢
      refine ⟨?_, hx.2.2⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hx.2.1
      · exact hx.1
    · rw [rX_eq_zero G w S e b (by rw [hab']; exact Sym2.mem_mk_right a b) hb]; exact hnn
  · rw [rX_eq_zero G w S e a (by rw [hab']; exact Sym2.mem_mk_left a b) ha]; exact hnn

/-- `Z_S ≤ (1 + d_v) Z_{S - v}`. -/
lemma rZ_le_mul (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (S : Finset V) (v : V) :
    rZ G w S ≤
      (1 + ∑ e : E, (open Classical in if v ∈ G.ends e then w e else 0)) * rZ G w (S.erase v) := by
  classical
  rw [rZ_split G w S v, add_mul, one_mul, Finset.sum_mul]
  gcongr with e
  by_cases hv : v ∈ G.ends e
  · rw [if_pos hv, if_pos hv]
    exact rX_le G w hw S v e hv
  · rw [if_neg hv, if_neg hv, zero_mul]

end DEG


open scoped BigOperators
set_option linter.unusedSectionVars false

namespace DEG
open DetPermanentApprox.Main
open EdmondsMatching65.Polyhedron (IsMatching)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Transport along an edge relabelling. -/
lemma rZ_transport {E' : Type} [Fintype E'] [DecidableEq E']
    (G : DetPermanentApprox.Main.Graph V E) (G' : DetPermanentApprox.Main.Graph V E')
    (w : E → ℝ) (w' : E' → ℝ) (f : E ≃ E') (hends : ∀ e, G'.ends (f e) = G.ends e)
    (hw : ∀ e, w' (f e) = w e) (S : Finset V) : rZ G' w' S = rZ G w S := by
  classical
  unfold rZ
  rw [← (Equiv.finsetCongr f).sum_comp]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hm : IsMatching G' (Equiv.finsetCongr f M) ↔ IsMatching G M := by
    rw [Equiv.finsetCongr_apply]
    constructor
    · intro h e he g hg heg x hx
      have := h (f e) (Finset.mem_map_of_mem _ he) (f g) (Finset.mem_map_of_mem _ hg)
        (fun h' => heg (f.injective h')) x
      rw [hends, hends] at this; exact this hx
    · intro h e' he' g' hg' heg x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hg'
      simp only [Equiv.coe_toEmbedding, hends] at hx ⊢
      exact h e he g hg (fun h' => heg (by rw [h'])) x hx
  have hW : Within G' S (Equiv.finsetCongr f M) ↔ Within G S M := by
    rw [Equiv.finsetCongr_apply]
    constructor
    · intro h e he x hx
      exact h (f e) (Finset.mem_map_of_mem _ he) x (by simpa [hends] using hx)
    · intro h e' he' x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he'
      simp only [Equiv.coe_toEmbedding, hends] at hx
      exact h e he x hx
  split_ifs with h1 h2 h2
  · rw [Equiv.finsetCongr_apply, Finset.prod_map]
    simp [hw]
  · exact absurd ⟨hm.1 h1.1, hW.1 h1.2⟩ h2
  · exact absurd ⟨hm.2 h2.1, hW.2 h2.2⟩ h1
  · rfl

/-- Weight of matchings covering `v`. -/
lemma sum_covered (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) (v : V) :
    ∑ M : Matching G, matchingWeight G w M * covered G M v =
      rZ G w Finset.univ - rZ G w (Finset.univ.erase v) := by
  classical
  simp only [matchingWeight, covered]
  rw [sum_matching G (fun M => (∏ e ∈ M, w e) * if ∃ e ∈ M, Incident G v e then 1 else 0)]
  unfold rZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hU : Within G Finset.univ M := fun _ _ _ _ => Finset.mem_univ _
  have hiff : Within G (Finset.univ.erase v) M ↔ ¬ ∃ e ∈ M, Incident G v e := by
    constructor
    · rintro hW' ⟨e, he, hv⟩
      have := hW' e he v hv
      simp at this
    · intro hc e he x hx
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      rintro rfl; exact hc ⟨e, he, hx⟩
  split_ifs <;> first | (exfalso; exact hiff.1 ‹IsMatching G M ∧ Within G (Finset.univ.erase v) M›.2 ‹∃ e ∈ M, Incident G v e›) | (exfalso; tauto) | ring

lemma fieldWeights_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ)
    (e : Support A) :
    fieldWeights (supportGraph A) (supportWeights A) θ e =
      A e.val.1 e.val.2 * Real.exp (θ (Sum.inl e.val.1) + θ (Sum.inr e.val.2)) := by
  unfold fieldWeights supportWeights
  congr 2
  show ∑ v ∈ (s(Sum.inl e.val.1, Sum.inr e.val.2) : Sym2 (Vertex n)).toFinset, θ v = _
  rw [Sym2.toFinset_mk_eq, Finset.sum_pair (by simp)]

lemma supportGraph_ends {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Support A) :
    (supportGraph A).ends e = s(Sum.inl e.val.1, Sum.inr e.val.2) := rfl

/-- Claim 2.5 transported to field weights. -/
lemma claim_field {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (θ : Vertex n → ℝ)
    (hclaim : ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ A i j) → ∀ (u v : Fin n),
      Z (supportGraph A) (supportWeights A) *
        restrictedZ (supportGraph A) ((Finset.univ.erase (Sum.inl u)).erase (Sum.inr v))
          (supportWeights A) ≥
      restrictedZ (supportGraph A) (Finset.univ.erase (Sum.inl u)) (supportWeights A) *
        restrictedZ (supportGraph A) (Finset.univ.erase (Sum.inr v)) (supportWeights A))
    (u v : Fin n) :
    let G := supportGraph A
    let w := fieldWeights (supportGraph A) (supportWeights A) θ
    rZ G w Finset.univ * rZ G w ((Finset.univ.erase (Sum.inl u)).erase (Sum.inr v)) ≥
      rZ G w (Finset.univ.erase (Sum.inl u)) * rZ G w (Finset.univ.erase (Sum.inr v)) := by
  intro G w
  set A' : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => A i j * Real.exp (θ (Sum.inl i) + θ (Sum.inr j)) with hA'def
  have hA' : ∀ i j, 0 ≤ A' i j := fun i j => mul_nonneg (hA i j) (Real.exp_pos _).le
  have h := hclaim A' hA' u v
  let f : Support A ≃ Support A' := Equiv.subtypeEquivRight (fun ij =>
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).symm)
  have hT : ∀ S, rZ (supportGraph A') (supportWeights A') S = rZ G w S := fun S =>
    rZ_transport G (supportGraph A') w (supportWeights A') f (fun e => rfl)
      (fun e => by
        show A' e.val.1 e.val.2 = fieldWeights (supportGraph A) (supportWeights A) θ e
        rw [fieldWeights_support]) S
  rw [Z_eq, restrictedZ_eq, restrictedZ_eq, restrictedZ_eq, hT, hT, hT, hT] at h
  exact h

end DEG


open DetPermanentApprox.Main DEG

namespace DEG

/-- `Z ≤ ∏_i (1 + d_{left i})` for any nonnegative weights on the support graph. -/
lemma rZ_le_prod_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Support A → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    rZ (supportGraph A) w Finset.univ ≤
      ∏ i : Fin n, (1 + ∑ e : Support A,
        (open Classical in if (Sum.inl i : Vertex n) ∈ (supportGraph A).ends e then w e else 0)) := by
  classical
  set G := supportGraph A
  set R : Finset (Vertex n) := Finset.univ.image Sum.inr
  have key : ∀ T : Finset (Fin n), rZ G w (R ∪ T.image Sum.inl) ≤
      ∏ i ∈ T, (1 + ∑ e : Support A,
        (if (Sum.inl i : Vertex n) ∈ G.ends e then w e else 0)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.image_empty, Finset.union_empty, Finset.prod_empty]
      unfold rZ
      rw [Finset.sum_eq_single (∅ : Finset (Support A))]
      · split_ifs <;> simp
      · intro M _ hM
        rw [if_neg]
        rintro ⟨_, hW⟩
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hM
        have := hW e he (Sum.inl e.val.1) (by
          rw [supportGraph_ends]; exact Sym2.mem_mk_left _ _)
        simp [R] at this
      · simp
    | insert i T hi ih =>
      rw [Finset.prod_insert hi]
      have hS : (R ∪ (insert i T).image Sum.inl).erase (Sum.inl i) = R ∪ T.image Sum.inl := by
        ext x
        rcases x with x | x
        · simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            R, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hx, h⟩
            rcases h with ⟨y, hy⟩ | ⟨y, hy, hyx⟩
            · cases hy
            · right
              rcases hy with rfl | hy
              · exact absurd hyx.symm hx
              · exact ⟨y, hy, hyx⟩
          · rintro (⟨y, hy⟩ | ⟨y, hy, hyx⟩)
            · cases hy
            · refine ⟨?_, Or.inr ⟨y, Or.inr hy, hyx⟩⟩
              intro hxi
              simp only [Sum.inl.injEq] at hxi hyx
              subst hxi; subst hyx; exact hi hy
        · simp [R]
      have h1 := rZ_le_mul G w hw (R ∪ (insert i T).image Sum.inl) (Sum.inl i)
      rw [hS] at h1
      refine h1.trans ?_
      have hnn : 0 ≤ 1 + ∑ e : Support A, (if (Sum.inl i : Vertex n) ∈ G.ends e then w e else 0) :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun e _ => by split_ifs; exact hw e; exact le_rfl)
      exact mul_le_mul_of_nonneg_left ih hnn
  have huniv : (Finset.univ : Finset (Vertex n)) = R ∪ (Finset.univ : Finset (Fin n)).image Sum.inl := by
    ext x; rcases x with x | x <;> simp [R]
  rw [huniv]
  exact key Finset.univ

end DEG

theorem solution {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (hs : TotalSupport A)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (θ : Vertex n → ℝ) (hθ : IsMinimizer (Phi A t) θ) :
    0 ≤ Real.log (Z (supportGraph A) (fieldWeights (supportGraph A) (supportWeights A) θ)) ∧
    Real.log (Z (supportGraph A) (fieldWeights (supportGraph A) (supportWeights A) θ)) ≤
      -2 * n * Real.log (1 - t) := by
  classical
  set w := fieldWeights (supportGraph A) (supportWeights A) θ with hw
  have hwnn : ∀ e, 0 ≤ w e := fun e => by
    rw [hw, fieldWeights_support]; exact mul_nonneg (hA _ _) (Real.exp_pos _).le
  have hZ1 : 1 ≤ Z (supportGraph A) w := by
    rw [Z_eq]; exact one_le_rZ _ w hwnn _
  refine ⟨Real.log_nonneg hZ1, ?_⟩
  have h1t : 0 < 1 - t := by linarith
  have hdeg : ∀ i : Fin n, 1 + ∑ e : Support A,
      (if (Sum.inl i : Vertex n) ∈ (supportGraph A).ends e then w e else 0) ≤ ((1 - t) ^ 2)⁻¹ := by
    intro i
    have h := eq_2_7_degree_bound hn A hA hp hs t ht ht1 θ hθ (Sum.inl i)
    have heq : (∑ e : Support A,
        (if (Sum.inl i : Vertex n) ∈ (supportGraph A).ends e then w e else 0)) =
        ∑ e : Support A, (if Incident (supportGraph A) (Sum.inl i) e then w e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold Incident; split_ifs <;> rfl
    rw [heq]
    have h2 : 1 + t / (1 - t) ^ 2 ≤ ((1 - t) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      have hp2 : 0 < ((1 - t) ^ 2)⁻¹ := by positivity
      have : 1 + t * ((1 - t) ^ 2)⁻¹ = (1 - t + t ^ 2) * ((1 - t) ^ 2)⁻¹ := by
        field_simp; ring
      rw [this]
      have : 1 - t + t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hprod := DEG.rZ_le_prod_left A w hwnn
  rw [← Z_eq] at hprod
  have hbound : Z (supportGraph A) w ≤ (((1 - t) ^ 2)⁻¹) ^ n := by
    refine hprod.trans ?_
    calc _ ≤ ∏ _i : Fin n, ((1 - t) ^ 2)⁻¹ := by
          refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => hdeg i)
          exact add_nonneg zero_le_one (Finset.sum_nonneg fun e _ => by
            split_ifs; exact hwnn e; exact le_rfl)
      _ = _ := by simp
  have hZpos : 0 < Z (supportGraph A) w := lt_of_lt_of_le one_pos hZ1
  calc Real.log (Z (supportGraph A) w) ≤ Real.log ((((1 - t) ^ 2)⁻¹) ^ n) :=
        Real.log_le_log hZpos hbound
    _ = -2 * n * Real.log (1 - t) := by
        rw [Real.log_pow, Real.log_inv, Real.log_pow]; push_cast; ring
