-- Prove2me | solution 1 for SimpleDynMech.cut_compact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:22:39.182665+00:00
-- url     : https://prove2.me/submissions/52e4933d-8941-4924-a8fe-2298644af40e

import Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture
open SimpleDynMech Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem validS (a : ℝ) (b : Bool) : MapsTo (singleStep a b) D D := by
  intro x _
  rcases srange a b x with h|h <;> simp_all [D]


private theorem cutSeq {ι : Type} [Countable ι] (a : ℕ → ι → ℝ) (ha : ∀ n i, a n i ∈ D)
    (b : ℕ → ι → Bool) :
    ∃ (c : ι → ℝ) (B : ι → Bool) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, c i ∈ D) ∧
    ∀ i x, Tendsto (fun n => singleStep (a (φ n) i) (b (φ n) i) x) atTop (𝓝 (singleStep (c i) (B i) x)) := by
  classical
  let A (n : ℕ) (i : ι) : unitInterval := ⟨_,ha n i⟩
  obtain ⟨c,φ,hφ,hc⟩ := CompactSpace.tendsto_subseq A
  let E (n : ℕ) (i : ι) := decide (singleStep (a (φ n) i) (b (φ n) i) (c i) = 0)
  obtain ⟨e,ψ,hψ,he⟩ := CompactSpace.tendsto_subseq E
  refine ⟨fun i => c i,e,φ ∘ ψ,hφ.comp hψ,fun i => (c i).2,?_⟩
  intro i x
  have hc' : Tendsto (fun n => a (φ (ψ n)) i) atTop (𝓝 ((c i):ℝ)) :=
    (continuous_subtype_val.tendsto _).comp (((tendsto_pi_nhds.mp hc) i).comp hψ.tendsto_atTop)
  rcases lt_trichotomy x ((c i):ℝ) with h|eq|h
  · have hh := hc'.eventually (lt_mem_nhds h)
    have H (y : ℝ) (B : Bool) (hy : x < y) : singleStep y B x = 0 := by
      cases B <;> simp [singleStep,hy.not_ge,hy.not_gt]
    rw [H _ _ h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with n hn using (H _ _ hn).symm
  · subst x
    have he' := ((tendsto_pi_nhds.mp he) i).eventually (isOpen_discrete ({e i} : Set Bool) |>.mem_nhds (mem_singleton (e i)))
    apply tendsto_const_nhds.congr'
    filter_upwards [he'] with n hn
    change decide (_ = 0) = e i at hn
    rw [← hn]
    dsimp only [Function.comp_apply]
    rcases srange (a (φ (ψ n)) i) (b (φ (ψ n)) i) (c i) with h|h
    · change _ = 0 at h; rw [h]; simp [singleStep]
    · change _ = 1 at h; rw [h]; simp [singleStep]
  · have hh := hc'.eventually (gt_mem_nhds h)
    have H (y : ℝ) (B : Bool) (hy : y < x) : singleStep y B x = 1 := by
      cases B <;> simp [singleStep,hy,hy.le]
    rw [H _ _ h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with n hn using (H _ _ hn).symm

theorem solution (T s : ℕ) (f : ℕ → Fin T → ℝ → ℝ) (hf : ∀ n t, CutMixture s (f n t)) :
    ∃ (g : Fin T → ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ t, CutMixture s (g t)) ∧
      ∀ t v, v ∈ Icc (0:ℝ) 1 → Tendsto (fun n => f (φ n) t v) atTop (𝓝 (g t v)) := by
  classical
  choose a b w ha hw hs he using hf
  let W (n : ℕ) (j : Fin T × Fin s) : unitInterval := ⟨w n j.1 j.2,hw _ _ _,by
    rw [← hs n j.1]
    exact Finset.single_le_sum (fun i _ => hw n j.1 i) (Finset.mem_univ j.2)⟩
  obtain ⟨c,B,φ,hφ,hc,hB⟩ := cutSeq (fun n (j : Fin T × Fin s) => a n j.1 j.2) (fun n j => ha n j.1 j.2) (fun n j => b n j.1 j.2)
  obtain ⟨z,ψ,hψ,hz⟩ := CompactSpace.tendsto_subseq (W ∘ φ)
  let g t x := ∑ i, (z (t,i):ℝ) * singleStep (c (t,i)) (B (t,i)) x
  have hlim (t i) : Tendsto (fun n => w (φ (ψ n)) t i) atTop (𝓝 (z (t,i):ℝ)) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hz (t,i))
  refine ⟨g,φ ∘ ψ,hφ.comp hψ,?_,?_⟩
  · intro t
    refine ⟨fun i => c (t,i),fun i => B (t,i),fun i => z (t,i),fun _ => hc _,fun _ => (z _).2.1,?_,fun _ _ => rfl⟩
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => hlim t i))
    simpa only [hs] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  · intro t v hv
    simp only [he _ t v hv]
    exact tendsto_finsetSum _ (fun i _ => (hlim t i).mul ((hB (t,i) v).comp hψ.tendsto_atTop))
