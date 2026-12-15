-- Prove2me | solution 1 for NoisyOWMPC.lemma_5_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:07.34161+00:00
-- url     : https://prove2.me/submissions/3e084b16-1b3b-4641-92db-3b44e49b5ff8

import Mathlib
import Definitions.hex_90.hex_86.Def_NoisyOWMPC_releaseTest
import Definitions.hex_58.hex_da.Def_NoisyOWMPC_concreteHalves
import Definitions.hex_d6.hex_83.Def_NoisyOWMPC_IsA8Family
import Definitions.hex_02.hex_80.Def_NoisyOWMPC_NoisePreserving
section

namespace NoisyOWMPC

open LaconicBarrier

/-- A **selector on `[N]` with seed length `κ_sel`** (Ishai, Lu, Zafar, STOC 2027 submission
(manuscript sha256 3a9569fa…), Definition 5.4, p.23): the protocol half (`Gen_sel`, `Guard_sel`,
`b_K`) and the proof-side algorithms `SampleSt_sel(1^λ) → st` (exact law `sampW λ`),
`Recons_sel(st, ξ) → K` and `Rec_sel(st, V, U) → L` for `U ⊆ V ⊆ [N]`. -/
structure Selector (N : ℕ → ℕ) extends SelHalf N where
  /-- the seed length `κ_sel` -/
  κ : ℕ → ℕ
  /-- the sampler states -/
  St : ℕ → Type
  [finSt : ∀ lam, Fintype (St lam)]
  /-- the law of `SampleSt_sel(1^λ)` -/
  sampW : (lam : ℕ) → St lam → ℝ
  /-- the encoding of a sampler state -/
  encSt : (lam : ℕ) → St lam → List Bool
  /-- `Recons_sel(st, ξ)` -/
  recons : (lam : ℕ) → St lam → (Fin (κ lam) → Bool) → Key lam
  /-- `Rec_sel(st, V, U)` -/
  recov : (lam : ℕ) → St lam → Finset (Fin (N lam)) → Finset (Fin (N lam)) → List (Fin (κ lam) → Bool)

attribute [instance] Selector.finSt

/-- The indicator-vector encoding of a set `U ⊆ [N]`. -/
def setEnc {N : ℕ} (U : Finset (Fin N)) : List Bool := List.ofFn fun v => decide (v ∈ U)

/-- The selector is a **recoverable selector with errors `(α_sel, δ_sel)`** (Definition 5.4,
(5.5)–(5.8), p.23), with efficient algorithms:
1. honest acceptance `Pr[Guard_sel(V) = 0] ≤ α_sel` and balance (5.6) for the fair set `V`;
2. sampling correctness (5.7): `Recons_sel(st, ξ) =ᵈ Gen_sel(1^λ)`;
3. recoverability (5.8): with `K = Recons_sel(st, ξ)`,
   `Pr_{st,ξ,V}[∃ U ⊆ V : Guard_sel(U) = 1 and b_K(U) ≠ b_K(V) and ξ ∉ Rec_sel(st, V, U)] ≤ δ_sel`;
4. efficiency: `κ_sel` polynomial, both samplers' laws probability distributions implementable
   within `2^{−λ}`, injective encodings, and deterministic polynomial-time `Guard_sel`, `b_K`,
   `Recons_sel`, `Rec_sel`. -/
def Selector.IsRecSelector {N : ℕ → ℕ} (S : Selector N) (αsel δsel : ℕ → ℝ) : Prop :=
  S.HonestAccept αsel ∧ S.Balanced ∧
  (∀ lam K, wprob (fun z : S.St lam × (Fin (S.κ lam) → Bool) => S.sampW lam z.1 * (1 / 2 : ℝ) ^ (S.κ lam))
    (fun z => S.recons lam z.1 z.2 = K) = S.genW lam K) ∧
  (∀ lam, wprob (fun z : (S.St lam × (Fin (S.κ lam) → Bool)) × Finset (Fin (N lam)) =>
      S.sampW lam z.1.1 * (1 / 2 : ℝ) ^ (S.κ lam) * fairW (N lam) z.2)
    (fun z => ∃ U ⊆ z.2, S.guard lam U = true ∧
      S.coin lam (S.recons lam z.1.1 z.1.2) U ≠ S.coin lam (S.recons lam z.1.1 z.1.2) z.2 ∧
      z.1.2 ∉ S.recov lam z.1.1 z.2 U) ≤ δsel lam) ∧
  PolyBounded N ∧ PolyBounded S.κ ∧ S.IsDist ∧
  (∀ lam, (∀ st, 0 ≤ S.sampW lam st) ∧ ∑ st, S.sampW lam st = 1) ∧
  (∀ lam, Function.Injective (S.enc lam)) ∧ (∀ lam, Function.Injective (S.encSt lam)) ∧
  Samplable (I := fun _ => Unit) (fun lam _ => S.genW lam) (fun lam _ => S.enc lam) (fun _ _ => []) ∧
  Samplable (I := fun _ => Unit) (fun lam _ => S.sampW lam) (fun lam _ => S.encSt lam)
    (fun _ _ => []) ∧
  PolyTimeOn (ι := (lam : ℕ) × Finset (Fin (N lam))) (fun z => [unary z.1, setEnc z.2])
    (fun z => [S.guard z.1 z.2]) ∧
  PolyTimeOn (ι := (lam : ℕ) × S.Key lam × Finset (Fin (N lam)))
    (fun z => [unary z.1, S.enc z.1 z.2.1, setEnc z.2.2]) (fun z => [S.coin z.1 z.2.1 z.2.2]) ∧
  PolyTimeOn (ι := (lam : ℕ) × S.St lam × (Fin (S.κ lam) → Bool))
    (fun z => [unary z.1, S.encSt z.1 z.2.1, bits z.2.2]) (fun z => S.enc z.1 (S.recons z.1 z.2.1 z.2.2)) ∧
  PolyTimeOn (ι := (lam : ℕ) × S.St lam × Finset (Fin (N lam)) × Finset (Fin (N lam)))
    (fun z => [unary z.1, S.encSt z.1 z.2.1, setEnc z.2.2.1, setEnc z.2.2.2])
    (fun z => QAdvFew.PoQOracle.tup ((S.recov z.1 z.2.1 z.2.2.1 z.2.2.2).map bits))

end NoisyOWMPC


end
section

namespace NoisyOWMPC

/-- The deletion budget `W = 3 r_N` (Ishai, Lu, Zafar, STOC 2027 submission (manuscript sha256
3a9569fa…), §5.2.3 Parameters, p.28). -/
noncomputable def wSel (N : ℕ) : ℕ := 3 * rN N

/-- The agreement `G_sel = ⌈m^{0.45}⌉` (p.28). -/
noncomputable def gSel (N : ℕ) : ℕ := ⌈(mSel N : ℝ) ^ ((45 : ℝ) / 100)⌉₊

/-- The hit threshold `τ_sel = ⌈γ_sel G_sel √t_sel / m⌉` (p.28). -/
noncomputable def tauSel (γsel : ℚ) (N : ℕ) : ℕ :=
  ⌈(γsel : ℝ) * gSel N * Real.sqrt (tSel N) / mSel N⌉₊

/-- The list-size bound `ℓ_sel = ⌈100 W/(τ_sel G_sel)⌉` (p.28). -/
noncomputable def ellSel (γsel : ℚ) (N : ℕ) : ℕ :=
  ⌈(100 * wSel N : ℝ) / ((tauSel γsel N : ℝ) * gSel N)⌉₊

/-- The selector expander `G_sel`: the layered `(m ℓ_sel, G_sel, L_out)`-list-recoverable graph of
the family `Gr` with `m` layers (p.28). -/
noncomputable def gSelG (Gr : (M ℓ G : ℕ) → LayeredGraph M) (γsel : ℚ) (N : ℕ) :
    LayeredGraph (mSel N) :=
  Gr (mSel N) (ellSel γsel N) (gSel N)

open Classical in
/-- The **recovery algorithm of the selector** (Construction 5.17, `Rec_sel`, p.29): put
`D = V ∖ U` and return the empty list if `|D| > W`; otherwise, with
`L^raw_j(D) = {ζ ∈ H_sel : |D ∩ S_{j,ζ}| ≥ τ_sel}` and `L_j(D) = L^raw_j(D)` if
`|L^raw_j(D)| ≤ ℓ_sel`, `∅` otherwise, return `Rec_{G_sel}(⋃_j {j} × L_j(D))`. -/
noncomputable def selRec (γsel : ℚ) {N : ℕ} (G : LayeredGraph (mSel N))
    (T : Fin (mSel N) → Fin G.h → {S : Finset (Fin (Nbar N)) // S.card = tSel N})
    (V U : Finset (Fin N)) : List (Fin G.κ → Bool) :=
  let D := V \ U
  if wSel N < D.card then [] else
  let raw : Fin (mSel N) → Finset (Fin G.h) := fun j =>
    Finset.univ.filter fun ζ => tauSel γsel N ≤ segCount N D j (T j ζ).1
  let L : Fin (mSel N) → Finset (Fin G.h) := fun j =>
    if (raw j).card ≤ ellSel γsel N then raw j else ∅
  G.recov (Finset.univ.filter fun p : Fin (mSel N) × Fin G.h => p.2 ∈ L p.1)

open Classical in
/-- **Construction 5.17 (Subset selector)** (Ishai, Lu, Zafar, STOC 2027 submission (manuscript
sha256 3a9569fa…), pp.28–29), with the parameters of §5.2.3, the hit-threshold constant `γ_sel`,
and the selector expander `G_sel` of the family `Gr`:
* `Gen_sel`, `Guard_sel`, `b_S`: the protocol half `selectorHalf`;
* `SampleSt_sel(1^λ)`: "For each `j ∈ [m]` and `ζ ∈ H_sel`, sample an independent uniform
  `t_sel`-subset `S_{j,ζ} ⊆ N_j`, and return the table `T = (S_{j,ζ})_{j,ζ}`" (uniform law on
  tables);
* `Recons_sel(T, ξ) = (S_{j,γ^sel_j(ξ)})_{j ∈ [m]}`; `Rec_sel(T, V, U)`: `selRec`.

**Formalization Note** Subsets of the segment `N_j` are subsets of `[N̄]` placed at the block
`j N̄, …, (j + 1) N̄ − 1` of `[N]` (`segCount`); a table entry is encoded by its indicator vector. -/
noncomputable def selectorTest (N : ℕ → ℕ) (Gr : (M ℓ G : ℕ) → LayeredGraph M) (γsel : ℚ) :
    Selector N where
  toSelHalf := selectorHalf N
  κ lam := (gSelG Gr γsel (N lam)).κ
  St lam := Fin (mSel (N lam)) → Fin (gSelG Gr γsel (N lam)).h →
    {S : Finset (Fin (Nbar (N lam))) // S.card = tSel (N lam)}
  finSt lam := inferInstance
  sampW lam := unifW _
  encSt lam T := (List.ofFn fun j => (List.ofFn fun ζ =>
    List.ofFn fun s => decide (s ∈ (T j ζ).1)).flatten).flatten
  recons lam T ξ := fun j => T j ((gSelG Gr γsel (N lam)).γ j ξ)
  recov lam T V U := selRec γsel (gSelG Gr γsel (N lam)) T V U

end NoisyOWMPC


end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {Y Z : Type} [Fintype Y] [Fintype Z] {t : ℕ}

def obsCount (d : Fin t → Y) (y : Y) := (univ.filter fun s => d s=y).card
def pairCount (d : Fin t → Y) (u : Fin t → Z) (y : Y) (z : Z) :=
  (univ.filter fun s => d s=y ∧ u s=z).card

def empiricalKernel (fallback : Y → Z) (d : Fin t → Y) (u : Fin t → Z) (y : Y) (z : Z) : ℝ :=
  if obsCount d y=0 then (if fallback y=z then 1 else 0) else (pairCount d u y z:ℝ)/obsCount d y

theorem pair_sum (d : Fin t → Y) (u : Fin t → Z) (y : Y) :
    ∑ z,pairCount d u y z=obsCount d y := by
  unfold pairCount obsCount
  simp_rw [← filter_filter]
  exact (card_eq_sum_card_fiberwise (f:=u) (fun _ _ => mem_univ _)).symm

theorem empirical_stochastic (fallback : Y → Z) (d : Fin t → Y) (u : Fin t → Z) :
    IsStoch (empiricalKernel fallback d u) := by
  constructor
  · intro y z; unfold empiricalKernel; split <;> first | split <;> positivity | positivity
  · intro y
    by_cases h : obsCount d y=0
    · simp [empiricalKernel,h]
    · simp [empiricalKernel,h,← sum_div,← Nat.cast_sum,pair_sum]

theorem pair_le_kernel (fallback : Y → Z) (d : Fin t → Y) (u : Fin t → Z) y z :
    (pairCount d u y z:ℝ) ≤ (t:ℝ)*empiricalKernel fallback d u y z := by
  have count : obsCount d y ≤ t := (card_filter_le ..).trans (by simp)
  have le : pairCount d u y z ≤ obsCount d y := by
    apply card_le_card; intro s hs; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩
  by_cases h : obsCount d y=0
  · have zero : pairCount d u y z=0 := by omega
    rw [zero,Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) ((empirical_stochastic fallback d u).1 y z)
  · calc
      _ = (obsCount d y:ℝ)*empiricalKernel fallback d u y z := by
        simp [empiricalKernel,h,field]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) ((empirical_stochastic fallback d u).1 y z)

theorem empirical_count (B : Y → Z → Prop) (d : Fin t → Y) (u : Fin t → Z) :
    (univ.filter fun s => B (d s) (u s)).card = ∑ y,∑ z,if B y z then pairCount d u y z else 0 := by
  let f := fun s => (d s,u s)
  have eq := card_eq_sum_card_fiberwise (s:=univ.filter fun s => B (d s) (u s))
    (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  rw [eq,Fintype.sum_prod_type]
  apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
  by_cases h : B y z
  · rw [if_pos h]; unfold pairCount; congr 1; ext s
    simp only [mem_filter,mem_univ,true_and,f,Prod.mk.injEq]; aesop
  · rw [if_neg h,card_eq_zero,eq_empty_iff_forall_notMem]
    intro s; simp only [mem_filter,mem_univ,true_and,f,Prod.mk.injEq]; aesop
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : (I → ℝ) →L[ℝ] E) (g : (I → ℝ) →L[ℝ] ℝ)

private def onFace (s : Finset I) (w : I → ℝ) := ∀ i, i ∉ s → w i = 0

private theorem face_rate (s : Finset I)
    (hn : ∀ w ∈ stdSimplex ℝ I, onFace s w → L w ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : I → ℝ, (∀ i,0 ≤ w i) → onFace s w → g w ≤ K*‖L w‖ := by
  let S := stdSimplex ℝ I ∩ {w | onFace s w}
  have closed : IsClosed {w | onFace s w} := by
    have eq : {w | onFace s w} = ⋂ i, ⋂ (_ : i ∉ s), {w : I → ℝ | w i=0} := by ext w; simp [onFace]
    rw [eq]; exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  have comp : IsCompact S := (isCompact_stdSimplex ℝ I).inter_right closed
  let f := fun w : I → ℝ => g w / ‖L w‖
  have cont : ContinuousOn f S := g.continuous.continuousOn.div L.continuous.norm.continuousOn
    (fun w hw => norm_ne_zero_iff.mpr (hn w hw.1 hw.2))
  obtain ⟨c,hc⟩ := (comp.image_of_continuousOn cont).bddAbove
  refine ⟨max 0 c,le_max_left _ _,?_⟩
  intro w hw hs
  let a := ∑ i,w i
  have ha : 0 ≤ a := sum_nonneg fun i _ => hw i
  by_cases az : a=0
  · have wz : w=0 := by
      funext i; apply le_antisymm _ (hw i)
      exact (single_le_sum (fun j _ => hw j) (mem_univ i)).trans az.le
    simp [wz]
  have ap : 0 < a := lt_of_le_of_ne ha (Ne.symm az)
  let u := a⁻¹ • w
  have hu : u ∈ S := by
    refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr ha) (hw i),?_⟩,?_⟩
    · change ∑ i,a⁻¹ * w i = 1
      rw [← mul_sum]; exact inv_mul_cancel₀ az
    · intro i hi; simp [u,hs i hi]
  have h := (hc (Set.mem_image_of_mem f hu)).trans (le_max_right 0 c)
  have h' := (div_le_iff₀ (norm_pos_iff.mpr (hn u hu.1 hu.2))).mp h
  have back : a • u = w := by simp [u,smul_smul,az]
  rw [← back,g.map_smul,L.map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ap,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h' ha]

/-- On a finite nonnegative cone, a linear statistic vanishing on nonnegative null
directions is bounded above linearly by the norm of the residual. -/
theorem finite_cone_rate
    (exactLaw : ∀ w : I → ℝ, (∀ i,0 ≤ w i) → L w=0 → g w=0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : I → ℝ, (∀ i,0 ≤ w i) → g w ≤ K*‖L w‖ := by
  classical
  suffices H : ∀ s : Finset I, ∃ K : ℝ, 0 ≤ K ∧ ∀ w : I → ℝ,
      (∀ i,0 ≤ w i) → onFace s w → g w ≤ K*‖L w‖ by
    obtain ⟨K,hK,h⟩ := H univ
    exact ⟨K,hK,fun w hw => h w hw (by simp [onFace])⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases good : ∀ w ∈ stdSimplex ℝ I, onFace s w → L w ≠ 0
    · exact face_rate L g s good
    push_neg at good
    obtain ⟨v,hv,supp,null⟩ := good
    have gain := exactLaw v hv.1 null
    have small (j : s) := ih (s.erase j.val) (erase_ssubset j.property)
    choose C non bound using small
    refine ⟨∑ j,C j,sum_nonneg (fun j _ => non j),?_⟩
    intro w hw hs
    let T := univ.filter (fun i => 0 < v i)
    have ne : T.Nonempty := by
      by_contra empty
      have z i : v i=0 := by
        apply le_antisymm _ (hv.1 i); by_contra! pos
        exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,pos⟩⟩
      have one := hv.2; simp [z] at one
    obtain ⟨j,hj,least⟩ := T.exists_min_image (fun i => w i / v i) ne
    have vp := (mem_filter.mp hj).2
    have js : j ∈ s := by by_contra h; exact vp.ne' (supp j h)
    let a := w j / v j
    let u := w - a • v
    have hu i : 0 ≤ u i := by
      change 0 ≤ w i - a * v i
      by_cases h : 0 < v i
      · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (least i (mem_filter.mpr ⟨mem_univ _,h⟩)))
      · simp [le_antisymm (le_of_not_gt h) (hv.1 i),hw i]
    have su : onFace (s.erase j) u := by
      intro i hi
      by_cases e : i=j
      · subst i; simp [u,a,div_mul_cancel₀ _ vp.ne']
      · have out : i ∉ s := fun inside => hi (mem_erase.mpr ⟨e,inside⟩)
        simp [u,hs i out,supp i out]
    have h := bound ⟨j,js⟩ u hu su
    simp only [u,map_sub,map_smul,null,gain,smul_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun i _ => non i) (mem_univ (⟨j,js⟩ : s))) (norm_nonneg _))
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Mass assigned to a specified set of full-observation/output transitions. -/
def transitionMass (bad : Y → Z → Prop) (K : Y → Z → ℝ) :=
  ∑ y,∑ z,if bad y z then K y z else 0

/-- A finite marginal constraint gives a linear stability bound for every class of
transitions excluded from the support of all exact stochastic solutions. -/
theorem kernel_stability (P : X → Y → ℝ) (T : X → Z → ℝ) (bad : Y → Z → Prop)
    (forbidden : ∀ K : Y → Z → ℝ, IsStoch K →
      (∀ x z,∑ y,P x y*K y z=T x z) → ∀ y z,bad y z → K y z=0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ K : Y → Z → ℝ, IsStoch K → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x z, |(∑ y,P x y*K y z)-T x z| ≤ ε) → transitionMass bad K ≤ H*ε := by
  classical
  let I := Option (Y × Z)
  let J := Y ⊕ (X × Z)
  let pr (a : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
  let L : (I → ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi (fun j => match j with
    | Sum.inl y => (∑ z,pr (some (y,z))) - pr none
    | Sum.inr (x,z) => (∑ y,P x y • pr (some (y,z))) - T x z • pr none)
  let g : (I → ℝ) →L[ℝ] ℝ := ∑ y,∑ z,if bad y z then pr (some (y,z)) else 0
  have row (w : I → ℝ) y : L w (.inl y) = (∑ z,w (some (y,z))) - w none := by
    simp [L,pr,ContinuousLinearMap.sum_apply]
  have law (w : I → ℝ) x z : L w (.inr (x,z)) =
      (∑ y,P x y*w (some (y,z))) - T x z*w none := by simp [L,pr,ContinuousLinearMap.sum_apply]
  have stat (w : I → ℝ) : g w = transitionMass bad (fun y z => w (some (y,z))) := by
    simp only [g,ContinuousLinearMap.sum_apply,transitionMass]
    apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    by_cases h : bad y z <;> simp [h,pr]
  have exactLaw (w : I → ℝ) (hw : ∀ a,0 ≤ w a) (null : L w=0) : g w=0 := by
    have rows y : ∑ z,w (some (y,z)) = w none := by
      apply sub_eq_zero.mp; rw [← row,null]; rfl
    have laws x z : ∑ y,P x y*w (some (y,z)) = T x z*w none := by
      apply sub_eq_zero.mp; rw [← law,null]; rfl
    rw [stat]; unfold transitionMass; apply sum_eq_zero; intro y _; apply sum_eq_zero; intro z _
    split
    · rename_i hb
      by_cases az : w none=0
      · apply le_antisymm _ (hw _)
        exact (single_le_sum (fun j _ => hw (some (y,j))) (mem_univ z)).trans (rows y ▸ az.le)
      let K := fun y z => w (some (y,z)) / w none
      have st : IsStoch K := ⟨fun a b => div_nonneg (hw _) (hw _),fun a => by
        simp [K,← sum_div,rows,az]⟩
      have hK x b : ∑ a,P x a * K a b = T x b := by
        simp only [K,mul_div_assoc',← sum_div,laws,mul_div_cancel_right₀ _ az]
      exact (div_eq_zero_iff.mp (forbidden K st hK y z hb)).resolve_right az
    · rfl
  obtain ⟨H,hH,h⟩ := finite_cone_rate L g exactLaw
  refine ⟨H,hH,?_⟩
  intro K st ε hε he
  let w : I → ℝ := fun a => match a with
    | none => 1
    | some (y,z) => K y z
  have nn (a : I) : 0 ≤ w a := by cases a with
    | none => exact zero_le_one
    | some a => exact st.1 _ _
  have b : ‖L w‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε).mpr; intro j
    cases j with
    | inl y => simpa [row,w,st.2] using hε
    | inr a => rcases a with ⟨x,z⟩; simpa [law,w,Real.norm_eq_abs] using he x z
  have final := (h w nn).trans (mul_le_mul_of_nonneg_left b hH)
  simpa only [stat,w] using final
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) {M : ℕ → ℕ} {l : ℕ} (G : LayeredGraph (M l))
abbrev State (X : Type) [Fintype X] (Y : Fin k → Type) (M : ℕ → ℕ) (l : ℕ) (G : LayeredGraph (M l)) := RelSt X Y M l G.h

def accepts (θ : Fin (tRel X M l) → X × Bool) (u : Fin (tRel X M l) → Y i) :=
  relCheck C apx i l θ u ∧ 0 ≤ relScore (β i) θ u

def candidates (st : State X Y M l G) (w : Fin (nRel X M l) → Y i) (j : Fin (M l)) :=
  if st.2.2.2.1 j = 1 then univ.filter fun a => accepts (M:=M) (l:=l) C apx β i (st.2.2.2.2 j a).1 (rowOf w j) else ∅

def kept (st : State X Y M l G) (w : Fin (nRel X M l) → Y i) (j : Fin (M l)) :=
  let A := candidates C apx β i G st w j
  if A.card ≤ M l ^ 8 then A else ∅

def rightSet (st : State X Y M l G) (w : Fin (nRel X M l) → Y i) :=
  univ.filter fun p : Fin (M l) × Fin G.h => p.2 ∈ kept C apx β i G st w p.1

theorem decoder_mem {L : ℕ} (hl : G.IsListRec (M l*M l^8) (gPar (M l)) L)
    (st : State X Y M l G) (h : st.2.1=false) (w : Fin (nRel X M l) → Y i) (f : Fin G.κ → Bool) :
    f ∈ relRec C apx β M i l G st w ↔ gPar (M l) ≤ G.hits (rightSet C apx β i G st w) f := by
  let K := kept C apx β i G st w
  have size (j) : (K j).card ≤ M l^8 := by dsimp only [K,kept]; split <;> simp_all
  have bound : (rightSet C apx β i G st w).card ≤ M l*M l^8 := by
    unfold rightSet
    rw [card_filter,Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : Fin (M l), M l^8 := by
        apply sum_le_sum; intro j _
        simpa only [←card_filter,filter_mem_eq_inter,univ_inter] using size j
      _ = _ := by simp
  unfold relRec
  simp only [h,Bool.false_eq_true,if_false]
  have mem : f ∈ G.recov (rightSet C apx β i G st w) ↔ gPar (M l) ≤ G.hits (rightSet C apx β i G st w) f := by
    rw [← List.mem_toFinset,hl.2.2.2 _ bound]; simp
  convert! mem using 1
  unfold rightSet kept candidates accepts
  congr!

def nonReject (st : State X Y M l G) := univ.filter fun j => st.2.2.2.1 j ≠ 1

def marginFail (st : State X Y M l G) : Prop :=
  st.2.1=false ∧ M l/2+1 < (nonReject G st).card+gPar (M l)

def overflow (st : State X Y M l G) : Prop :=
  ∃ (j : Fin (M l)) (u : Fin (tRel X M l) → Y i), st.2.2.2.1 j = 1 ∧
    M l^8 < (univ.filter fun a => accepts (M:=M) (l:=l) C apx β i (st.2.2.2.2 j a).1 u).card

theorem failure_cover {L : ℕ} (hl : G.IsListRec (M l*M l^8) (gPar (M l)) L)
    (st : State X Y M l G) (f : Fin G.κ → Bool) (h : st.2.1=false)
    (w : Fin (nRel X M l) → Y i)
    (pass : relQ C apx β i M l (fun j => st.2.2.2.2 j (G.γ j f)) w=true)
    (miss : f ∉ relRec C apx β M i l G st w) :
    marginFail G st ∨ overflow C apx β i G st := by
  by_contra! bad
  have margin : (nonReject G st).card + gPar (M l) ≤ M l/2+1 := by
    by_contra! fail; exact bad.1 ⟨h,fail⟩
  let wins := univ.filter fun j => accepts (M:=M) (l:=l) C apx β i (st.2.2.2.2 j (G.γ j f)).1 (rowOf w j)
  let hits := univ.filter fun j => (j,G.γ j f) ∈ rightSet C apx β i G st w
  have count : M l < 2*wins.card := by
    have hp := of_decide_eq_true (p := M l < 2 * _) pass
    convert! hp using 1
    unfold wins accepts rowOf
    congr!
  have cover : wins ⊆ nonReject G st ∪ hits := by
    intro j hj
    by_cases rej : st.2.2.2.1 j = 1
    · apply mem_union_right
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      change G.γ j f ∈ kept C apx β i G st w j
      have small : (candidates C apx β i G st w j).card ≤ M l^8 := by
        by_contra! big; apply bad.2; exact ⟨j,rowOf w j,rej,by simpa [candidates,rej] using big⟩
      rw [kept,if_pos small,candidates,if_pos rej]
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rej⟩)
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  apply miss
  apply (decoder_mem C apx β i G hl st h w f).2
  change gPar (M l) ≤ hits.card
  omega

theorem graph_ready (Gr : (m ℓ g : ℕ) → LayeredGraph m) (hGr : IsA8Family Gr 8 (2/5))
    (M : ℕ → ℕ) (hm : AdmissibleM M) : ∃ l₀, ∀ l ≥ l₀, ∃ L,
    (gRel Gr M l).IsListRec (M l*M l^8) (gPar (M l)) L := by
  obtain ⟨_,_,e,m₀,_,_,_,_,H⟩ := hGr
  refine ⟨max 1 m₀,?_⟩
  intro l hl
  obtain ⟨_,pow,large⟩ := hm.2 l
  have lpos : 1 ≤ l := (le_max_left _ _).trans hl
  have lm : l ≤ M l := (Nat.le_self_pow (by decide : 5 ≠ 0) l).trans large
  have mp := lpos.trans lm
  have mr : (1:ℝ) ≤ M l := by exact_mod_cast mp
  have gg : gPar (M l) ≤ M l := by
    apply Nat.ceil_le.mpr; simpa using Real.rpow_le_rpow_of_exponent_le mr (by norm_num : (2/5:ℝ) ≤ 1)
  refine ⟨M l^e,(H _ ((le_max_right _ _).trans (hl.trans lm)) pow _ _ (Nat.one_le_pow _ _ mp)
    (by push_cast; norm_num) ?_ gg).1⟩
  exact Nat.le_ceil _

end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section

/-- For independent labels, union over both the row query and the subsets
of labels that could witness overflow. -/
theorem independent_overflow {Q L A : Type} [Fintype Q] [Fintype L] [Fintype A]
    (W : L → A → ℝ) (hw : ∀ j a, 0 ≤ W j a) (norm : ∀ j, ∑ a, W j a=1)
    (hit : Q → L → A → Prop) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ y j, ∑ a, W j a * (if hit y j a then 1 else 0) ≤ b) (k : ℕ) :
    (∑ w : L → A, (∏ j, W j (w j)) *
      (if ∃ y, k ≤ (Finset.univ.filter fun j => hit y j (w j)).card then 1 else 0)) ≤
        Fintype.card Q * ((Fintype.card L).choose k : ℝ) * b^k := by
  let S := Finset.univ.powersetCard k (α := L)
  let I := fun (y : Q) (s : Finset L) (w : L → A) =>
    if ∀ j ∈ s, hit y j (w j) then (1:ℝ) else 0
  have non (y s w) : 0 ≤ I y s w := by unfold I; split <;> norm_num
  have cover (w : L → A) :
      (if ∃ y, k ≤ (Finset.univ.filter fun j => hit y j (w j)).card then (1:ℝ) else 0) ≤
      ∑ y, ∑ s ∈ S, I y s w := by
    split_ifs with yes
    · obtain ⟨y,hy⟩ := yes
      obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq hy
      have mem : s ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩
      have full : I y s w=1 := if_pos fun j hj => (Finset.mem_filter.mp (hs hj)).2
      rw [← full]
      exact (Finset.single_le_sum (fun u _ => non y u w) mem).trans
        (Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun u _ => non v u w) (Finset.mem_univ y))
    · exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun s _ => non y s w
  let P := fun w : L → A => ∏ j, W j (w j)
  have atom (y : Q) (s : Finset L) (hs : s ∈ S) : ∑ w, P w*I y s w ≤ b^k := by
    let g := fun j a => if j∈s → hit y j a then (1:ℝ) else 0
    have ident (w) : ∏ j, g j (w j) = I y s w := by simp [g,I,Fintype.prod_ite_zero]
    simp_rw [← ident]; dsimp only [P]; simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j a => W j a*g j a)]
    calc
      _ ≤ ∏ j, if j∈s then b else 1 := by
        apply Finset.prod_le_prod
        · intro j _; apply Finset.sum_nonneg; intro a _; apply mul_nonneg (hw j a)
          unfold g; split <;> norm_num
        · intro j _; by_cases hj : j∈s
          · simpa [g,hj] using h y j
          · simp [g,hj,norm]
      _ = _ := by simp [(Finset.mem_powersetCard.mp hs).2]
  calc
    _ ≤ ∑ w, ∑ y, ∑ s ∈ S, P w*I y s w := by
      apply Finset.sum_le_sum; intro w _
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cover w) (Finset.prod_nonneg fun j _ => hw j _)
    _ = ∑ y, ∑ s ∈ S, ∑ w, P w*I y s w := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_comm]
    _ ≤ ∑ _ : Q, ∑ _ ∈ S, b^k := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun s hs => atom y s hs
    _ = _ := by simp [S,mul_assoc]
end
end NoisyOWMPC.AccessGap

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section

/-- Conditional overflow for M independent rows and h columns per row. The
existential query is chosen after seeing every table entry. -/
theorem table_overflow_bound {A Q R S : Type} [Fintype A] [Fintype Q] [Fintype R] [Fintype S] (s : ℕ)
    (W : R → A → ℝ) (hw : ∀ j a, 0 ≤ W j a) (norm : ∀ j, ∑ a,W j a = 1)
    (hit : R → Q → A → Prop) (q : ℝ) (hq : 0 ≤ q)
    (bound : ∀ j u, ∑ a,W j a*(if hit j u a then 1 else 0) ≤ q) :
    (∑ v : R → S → A, (∏ j,∏ a,W j (v j a)) *
      (if ∃ j u, s ≤ (univ.filter fun a => hit j u (v j a)).card then 1 else 0)) ≤
      (Fintype.card R:ℝ)*((Fintype.card Q:ℝ)*(Fintype.card S).choose s*q^s) := by
  classical
  let P (j : R) (v : S → A) := ∃ u, s ≤ (univ.filter fun a => hit j u (v a)).card
  let U (j : R) (v : S → A) := ∏ a,W j (v a)
  let b : ℝ := (Fintype.card Q:ℝ)*(Fintype.card S).choose s*q^s
  have row (j : R) : (∑ v,U j v * (if P j v then 1 else 0)) ≤ b := by
    simpa only [U,P,b,Fintype.card_fin] using AccessGap.independent_overflow
      (fun (_ : S) a => W j a) (fun _ => hw j) (fun _ => norm j)
      (fun u _ a => hit j u a) q hq (fun u _ => bound j u) s
  have pos (j v) : 0 ≤ U j v := prod_nonneg (fun a _ => hw j (v a))
  have un (j) : ∑ v,U j v=1 := by
    dsimp [U]; rw [← Fintype.prod_sum (fun (_ : S) a => W j a)]; simp [norm]
  have total := AccessGap.independent_overflow U pos un (fun (_ : Unit) j v => P j v) b
    (by dsimp [b]; positivity) (fun _ j => by convert! row j using 1; congr!) 1
  simp only [Fintype.card_unit,Fintype.card_fin,Nat.choose_one_right,Nat.cast_one,one_mul,pow_one] at total
  apply le_trans _ total
  refine Finset.sum_le_sum ?_
  intro v _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun j _ => pos j (v j)))
  split_ifs with yes no no <;> try norm_num
  exfalso; apply no
  obtain ⟨j,u,hu⟩ := yes
  refine ⟨(),card_pos.mpr ⟨j,?_⟩⟩
  simp only [mem_filter,mem_univ,true_and]; exact ⟨u,hu⟩

end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ) (G : LayeredGraph (M l))

/-- Fix the reference secret and its full observation. A one-column tail for each query on
each rejected row controls overflow even when a query is chosen after seeing the table. -/
theorem conditional_overflow (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j)
    (q : ℝ) (hq : 0 ≤ q)
    (single : ∀ (j : Fin (M l)), rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1 →
      ∀ (u : Fin (tRel X M l) → Y i), (∑ π : Equiv.Perm (Fin (tRel X M l)), presW (rowOf d j) π *
        (if accepts (M:=M) (l:=l) C apx β i (permRow π (θ j).1) u then 1 else 0)) ≤ q) :
    (∑ v : Fin (M l) → Fin G.h → Equiv.Perm (Fin (tRel X M l)),
       (∏ j, ∏ a,presW (rowOf d j) (v j a)) *
        (if overflow C apx β i G (relStOf C apx β M i l G.h (θ,d,v)) then 1 else 0)) ≤
      (M l : ℝ) * ((Fintype.card (Y i):ℝ)^(tRel X M l) *
        (G.h.choose (M l^8+1):ℝ)*q^(M l^8+1)) := by
  let reject (j : Fin (M l)) := rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1
  let hit (j : Fin (M l)) (u : Fin (tRel X M l) → Y i) (π : Equiv.Perm (Fin (tRel X M l))) :=
    reject j ∧ accepts (M:=M) (l:=l) C apx β i (permRow π (θ j).1) u
  let W (j : Fin (M l)) (π : Equiv.Perm (Fin (tRel X M l))) := presW (rowOf d j) π
  have non j π : 0 ≤ W j π := by unfold W presW; split <;> positivity
  have norm j : ∑ π,W j π=1 := by
    have pos : (univ.filter (PresSets (rowOf d j))).Nonempty :=
      ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
    simp [W,presW,← sum_filter,(card_pos.mpr pos).ne']
  have col j u : (∑ π,W j π * (@ite ℝ (hit j u π) (propDecidable _) 1 0)) ≤ q := by
    by_cases h : reject j
    · simpa [W,hit,h] using single j h u
    · simpa [hit,h] using hq
  have eqv (v : Fin (M l) → Fin G.h → Equiv.Perm (Fin (tRel X M l))) :
      overflow C apx β i G (relStOf C apx β M i l G.h (θ,d,v)) ↔
      ∃ j u, M l^8+1 ≤ (univ.filter fun a => hit j u (v j a)).card := by
    constructor
    · rintro ⟨j,u,hj,hu⟩
      have rej : reject j := hj
      refine ⟨j,u,?_⟩
      simp [hit,rej,relStOf] at hu ⊢
      all_goals convert! hu using 1 <;> congr!
    · rintro ⟨j,u,hu⟩
      by_cases rej : reject j
      · refine ⟨j,u,rej,?_⟩
        simp [hit,rej,relStOf] at hu ⊢
        all_goals convert! hu using 1 <;> congr!
      · simp [hit,rej] at hu
  have T := table_overflow_bound (S:=Fin G.h) (M l^8+1) W non norm hit q hq col
  simp only [Fintype.card_fin,Fintype.card_fun,Nat.cast_pow] at T
  simp_rw [eqv]
  convert! T using 1 <;> congr!
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {X A Z : Type} {t : ℕ}

theorem score_preserved (β : X → A → Bool) (θ : Fin t → X × Bool) (d : Fin t → Z)
    (p : Z → A) (π : Equiv.Perm (Fin t)) (ok : PresSets d π) :
    relScore β (permRow π θ) (fun s => p (d s)) = relScore β θ (fun s => p (d s)) := by
  unfold relScore
  rw [← Equiv.sum_comp π]
  apply sum_congr rfl; intro s _
  simp only [permRow,Equiv.symm_apply_apply,ok s]

theorem score_gain_le (β : X → A → Bool) (θ : Fin t → X × Bool) (v w : Fin t → A) :
    relScore β θ w - relScore β θ v ≤
      ((univ.filter fun s => β (θ s).1 (v s) ≠ β (θ s).1 (w s)).card:ℤ) := by
  unfold relScore
  rw [← sum_sub_distrib,card_filter]; push_cast
  apply sum_le_sum; intro s _
  cases he : (θ s).2 <;> cases hv : β (θ s).1 (v s) <;> cases hw : β (θ s).1 (w s) <;> simp [he,hv,hw]

variable {k : ℕ} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
theorem passing_requires_changes (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ)
    (β : ∀ i,X → Y i → Bool) (M : ℕ → ℕ) (l : ℕ) (i : Fin k)
    (θ : Fin (tRel X M l) → X × Bool) (d : Fin (tRel X M l) → ∀ j,Y j)
    (u : Fin (tRel X M l) → Y i) (π : Equiv.Perm (Fin (tRel X M l))) (ok : PresSets d π)
    (rej : rowLabel C apx β i l θ (fun s => d s i) = 1)
    (pass : accepts (M:=M) (l:=l) C apx β i (permRow π θ) u) :
    bMar (tRel X M l) ≤ (univ.filter fun s =>
      β i (permRow π θ s).1 (d s i) ≠ β i (permRow π θ s).1 (u s)).card := by
  have low : relScore (β i) θ (fun s => d s i) ≤ -(bMar (tRel X M l):ℤ) := by
    unfold rowLabel at rej; split_ifs at rej <;> simp_all
  have h := score_gain_le (β i) (permRow π θ) (fun s => d s i) u
  rw [score_preserved (β i) θ d (fun y => y i) π ok] at h
  have pos := pass.2
  omega
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]

theorem preserved_on_support (C : ∀ i,DMC X (Y i)) (i : Fin k) (β : X → Y i → Bool)
    (hβ : NoisePreservingAt C i β) (K : (∀ j,Y j) → Y i → ℝ) (st : IsStoch K)
    (law : ∀ x z, ∑ y,jointP C x y * K y z = (C i).P x z)
    (x : X) (y : ∀ j,Y j) (z : Y i) (hy : 0 < jointP C x y) (hz : 0 < K y z) :
    β x z = β x (y i) := by
  let W (a : ∀ j,Y j) (b : Y i) := jointP C x a * K a b
  let I (a : ∀ j,Y j) (b : Y i) := if β x b = β x (a i) then (1:ℝ) else 0
  have non a b : 0 ≤ W a b := mul_nonneg (prod_nonneg fun j _ => (C j).nonneg _ _) (st.1 a b)
  have upper a b : W a b * I a b ≤ W a b := by unfold I; split <;> simp [non]
  have total : ∑ a,∑ b,W a b=1 := by
    rw [sum_comm]; simp only [W,law,DMC.sum_one]
  have same := hβ.2.1 K st law x
  change ∑ a,∑ b,W a b * I a b=1 at same
  by_contra neq
  have strict : W y z*I y z < W y z := by
    simp [I,neq,W,mul_pos hy hz]
  have inner : ∑ b,W y b*I y b < ∑ b,W y b :=
    sum_lt_sum (fun b _ => upper y b) ⟨z,mem_univ _,strict⟩
  have diff : ∑ a,∑ b,W a b*I a b < ∑ a,∑ b,W a b :=
    sum_lt_sum (fun a _ => sum_le_sum fun b _ => upper a b) ⟨y,mem_univ _,inner⟩
  linarith

/-- A supported query covered by any exactly channel-preserving postprocessing cannot
pass on a rejected row, even if the kernel is chosen after the row has been observed. -/
theorem no_pass_of_kernel (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ)
    (β : ∀ i,X → Y i → Bool) (M : ℕ → ℕ) (l : ℕ) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (θ : Fin (tRel X M l) → X × Bool)
    (d : Fin (tRel X M l) → ∀ j,Y j) (u : Fin (tRel X M l) → Y i)
    (supp : ∀ s,0 < jointP C (θ s).1 (d s))
    (K : (∀ j,Y j) → Y i → ℝ) (st : IsStoch K)
    (law : ∀ x z, ∑ y,jointP C x y * K y z = (C i).P x z)
    (covered : ∀ s,0 < K (d s) (u s))
    (rej : rowLabel C apx β i l θ (fun s => d s i) = 1)
    (π : Equiv.Perm (Fin (tRel X M l))) (ok : PresSets d π) :
    ¬ accepts (M:=M) (l:=l) C apx β i (permRow π θ) u := by
  intro pass
  have bits (s) : β i (permRow π θ s).1 (u s) = β i (permRow π θ s).1 (d s i) := by
    have hd : d (π.symm s) = d s := by simpa using (ok (π.symm s)).symm
    exact preserved_on_support C i (β i) hβ K st law _ _ _ (hd ▸ supp (π.symm s)) (covered s)
  have equal : relScore (β i) (permRow π θ) u = relScore (β i) θ (fun s => d s i) := by
    rw [← score_preserved (β i) θ d (fun y => y i) π ok]
    unfold relScore; simp only [bits]
  have pos := equal ▸ pass.2
  unfold rowLabel at rej
  split_ifs at rej <;> simp_all [accepts]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (i : Fin k) (β : X → Y i → Bool)

def unsafePair (y : ∀ j,Y j) (z : Y i) := ∃ x, 0 < jointP C x y ∧ β x z ≠ β x (y i)

/-- Total kernel mass on transitions capable of changing any supported input's bit
is at most a channel-dependent multiple of the largest marginal error. -/
theorem approximate_noise_preservation (hβ : NoisePreservingAt C i β) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ K : (∀ j,Y j) → Y i → ℝ, IsStoch K → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x z, |(∑ y,jointP C x y*K y z)-(C i).P x z| ≤ ε) →
        transitionMass (unsafePair C i β) K ≤ H*ε := by
  apply kernel_stability
  intro K st law y z hu
  obtain ⟨x,hx,changeBit⟩ := hu
  by_contra nz
  exact changeBit (preserved_on_support C i β hβ K st law x y z hx (lt_of_le_of_ne (st.1 y z) (Ne.symm nz)))
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (i : Fin k) (β : X → Y i → Bool)

private def bitR (b : Bool) : ℝ := if b then 1 else 0

/-- Change in the signed score averaged over a stochastic output on each
observation, with S the positive-minus-negative histogram on each (x,y) cell. -/
def kernelDrift (S : X → (∀ j,Y j) → ℝ) (K : (∀ j,Y j) → Y i → ℝ) :=
  ∑ x,∑ y,∑ z,S x y*K y z*(bitR (β x z)-bitR (β x (y i)))

theorem kernel_drift_rate (hβ : NoisePreservingAt C i β) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (S : X → (∀ j,Y j) → ℝ) (b : ℝ), 0 ≤ b →
      (∀ x y, S x y ≠ 0 → 0 < jointP C x y) → (∀ x y, |S x y| ≤ b) →
      ∀ K : (∀ j,Y j) → Y i → ℝ, IsStoch K → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x z, |(∑ y,jointP C x y*K y z)-(C i).P x z| ≤ ε) →
      |kernelDrift i β S K| ≤ Fintype.card X*b*(H*ε) := by
  obtain ⟨H,hH,rate⟩ := approximate_noise_preservation C i β hβ
  refine ⟨H,hH,?_⟩
  intro S b hb supp size K st ε he law
  let B := unsafePair C i β
  have cell x y z :
      |S x y*K y z*(bitR (β x z)-bitR (β x (y i)))| ≤ b*(if B y z then K y z else 0) := by
    by_cases same : β x z=β x (y i)
    · simp only [same,sub_self,mul_zero,abs_zero]
      split <;> first | positivity | exact mul_nonneg hb (st.1 y z)
    by_cases non : S x y=0
    · simp only [non,zero_mul,abs_zero]
      split <;> first | positivity | exact mul_nonneg hb (st.1 y z)
    have bad : B y z := ⟨x,supp x y non,same⟩
    have dif : |bitR (β x z)-bitR (β x (y i))| = 1 := by
      cases hl : β x z <;> cases hr : β x (y i) <;> simp_all [bitR]
    rw [if_pos bad,abs_mul,abs_mul,dif,mul_one,abs_of_nonneg (st.1 y z)]
    exact mul_le_mul_of_nonneg_right (size x y) (st.1 y z)
  have byX x : |∑ y,∑ z,S x y*K y z*(bitR (β x z)-bitR (β x (y i)))| ≤
      b * transitionMass B K := by
    unfold transitionMass; simp_rw [mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro y _
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun z _ => cell x y z))
  unfold kernelDrift
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _x : X,b*transitionMass B K := sum_le_sum (fun x _ => byX x)
    _ = Fintype.card X*b*transitionMass B K := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate K st ε he law) (by positivity)
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {Y Z : Type} {t : ℕ}

private theorem weight_one (d : Fin t → Y) : ∑ p : Equiv.Perm (Fin t),presW d p=1 := by
  have h : (univ.filter (PresSets d)).Nonempty :=
    ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  simp [presW,← sum_filter,(card_pos.mpr h).ne']

def posMean (d : Fin t → Y) (f : Fin t → ℝ) (r : Fin t) :=
  ∑ p : Equiv.Perm (Fin t),presW d p * f (p r)

private theorem mean_same (d : Fin t → Y) (f : Fin t → ℝ) (r s : Fin t)
    (eq : d r=d s) : posMean d f r=posMean d f s := by
  let e := Equiv.swap r s
  have he : PresSets d e := by
    intro j
    by_cases hr : j=r
    · subst j; simpa [e] using eq.symm
    by_cases hs : j=s
    · subst j; simpa [e] using eq
    simp [e,Equiv.swap_apply_of_ne_of_ne hr hs]
  have pres (p : Equiv.Perm (Fin t)) : PresSets d (p*e) ↔ PresSets d p := by
    constructor
    · intro h j; simpa [Equiv.Perm.mul_apply] using (h (e.symm j)).trans (he (e.symm j)).symm
    · intro h j; exact (h (e j)).trans (he j)
  unfold posMean
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight e)]
  apply sum_congr rfl; intro p _
  change presW d (p*e)*f ((p*e) r) = _
  simp [presW,pres,Equiv.Perm.mul_apply,e]

theorem shuffle_fibre_mean (d : Fin t → Y) (f : Fin t → ℝ) (r : Fin t) :
    (obsCount d (d r):ℝ)*posMean d f r = ∑ s,if d s=d r then f s else 0 := by
  have row (p : Equiv.Perm (Fin t)) (hp : PresSets d p) :
      (∑ s,if d s=d r then f (p s) else 0) = ∑ s,if d s=d r then f s else 0 := by
    conv_rhs => rw [← Equiv.sum_comp p]
    apply sum_congr rfl; intro s _
    change (if d s=d r then f (p s) else 0) = (if d (p s)=d r then f (p s) else 0)
    rw [hp s]
  calc
    _ = ∑ s, if d s=d r then posMean d f r else 0 := by simp [obsCount,← sum_filter]
    _ = ∑ s, if d s=d r then posMean d f s else 0 := by
      apply sum_congr rfl; intro s _; by_cases h : d s=d r
      · simpa only [if_pos h] using mean_same d f r s h.symm
      · simp [h]
    _ = ∑ p : Equiv.Perm (Fin t), presW d p * (∑ s,if d s=d r then f (p s) else 0) := by
      unfold posMean; simp_rw [mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro s _; split <;> simp_all
    _ = (∑ p : Equiv.Perm (Fin t),presW d p) * (∑ s,if d s=d r then f s else 0) := by
      rw [sum_mul]; apply sum_congr rfl; intro p _
      by_cases h : PresSets d p
      · rw [row p h]
      · simp [presW,h]
    _ = _ := by rw [weight_one,one_mul]

theorem shuffle_output_marginal [Fintype Y] [Fintype Z] (fallback : Y → Z)
    (d : Fin t → Y) (u : Fin t → Z) (r : Fin t) (z : Z) :
    posMean d (fun s => if u s=z then 1 else 0) r = empiricalKernel fallback d u (d r) z := by
  have non : obsCount d (d r) ≠ 0 := by
    unfold obsCount; apply Nat.ne_of_gt; apply card_pos.mpr; exact ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  simp only [empiricalKernel,if_neg non]
  apply (eq_div_iff (by exact_mod_cast non)).mpr
  rw [mul_comm,shuffle_fibre_mean]
  simp [pairCount,card_filter,ite_and]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {A Z : Type} [Fintype A] [Fintype Z] {t : ℕ}

theorem shuffle_additive_mean (fallback : A → Z) (d : Fin t → A) (u : Fin t → Z)
    (F : Fin t → Z → ℝ) :
    (∑ p : Equiv.Perm (Fin t),presW d p*(∑ r,F r (u (p r)))) =
      ∑ r,∑ z,empiricalKernel fallback d u (d r) z * F r z := by
  simp_rw [mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro r _
  simp_rw [← shuffle_output_marginal fallback, posMean,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  simp [mul_ite,ite_mul]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
def signedCell (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j) (x : X) (y : ∀ j,Y j) : ℝ :=
  ∑ r,if (θ r).1=x ∧ d r=y then (if (θ r).2 then 1 else -1) else 0

theorem shuffle_score_drift (i : Fin k) (β : X → Y i → Bool)
    (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j) (u : Fin t → Y i) :
    (∑ p : Equiv.Perm (Fin t),presW d p *
      ((relScore β (permRow p θ) u : ℝ) - (relScore β θ (fun s => d s i) : ℝ))) =
      kernelDrift i β (signedCell θ d) (empiricalKernel (fun y => y i) d u) := by
  let sign (r : Fin t) : ℝ := if (θ r).2 then 1 else -1
  let diff (x : X) (y : ∀ j,Y j) (z : Y i) : ℝ :=
    (if β x z then 1 else 0) - (if β x (y i) then 1 else 0)
  let K := empiricalKernel (fun y => y i) d u
  have gain (p : Equiv.Perm (Fin t)) :
      (relScore β (permRow p θ) u : ℝ) - (relScore β θ (fun s => d s i) : ℝ) =
      ∑ r,sign r*diff (θ r).1 (d r) (u (p r)) := by
    unfold relScore
    conv_lhs => lhs; arg 1; rw [← Equiv.sum_comp p]
    push_cast
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro r _
    simp [permRow,sign,diff,mul_sub]
  simp_rw [gain]
  rw [shuffle_additive_mean (fun y => y i) d u (fun r z => sign r*diff (θ r).1 (d r) z)]
  change _ = ∑ x,∑ y,∑ z,signedCell θ d x y*K y z*diff x y z
  unfold signedCell
  simp_rw [sum_mul]
  conv_rhs =>
    arg 2; intro x; arg 2; intro y; rw [sum_comm]
  conv_rhs =>
    arg 2; intro x; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro r _
  simp only [ite_mul,zero_mul,← sum_ite_irrel, sum_const_zero,ite_and]
  simp [K,sign,mul_comm,mul_assoc,mul_left_comm]
end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.Concentration
open Classical Real
noncomputable section

variable {A : Type} [Fintype A] {t : ℕ}
variable (W Z : Fin t → A → ℝ) (hw : ∀ s a, 0 ≤ W s a)
  (norm : ∀ s, ∑ a, W s a = 1)
  (center : ∀ s, ∑ a, W s a * Z s a = 0) (bound : ∀ s a, |Z s a| ≤ 1)
include hw norm center bound

theorem expMoment (q : ℝ) (hq : |q| ≤ 1) :
    ∑ w : Fin t → A, (∏ s, W s (w s)) * exp (q * ∑ s, Z s (w s)) ≤ exp (t * q^2) := by
  have single (s) : ∑ a, W s a * exp (q * Z s a) ≤ exp (q^2) := by
    calc
      _ ≤ ∑ a, W s a * (1 + q * Z s a + q^2) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (hw s a)
        have hb := bound s a
        have hm : |q * Z s a| ≤ |q| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
        have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hm.trans hq))).2
        have hs := sq_le_sq.mpr hm
        linarith
      _ = 1 + q^2 := by
        simp_rw [mul_add, mul_one, show ∀ a, W s a * (q * Z s a) = q * (W s a * Z s a) by intro; ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, norm, center]; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (q^2)]
  simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s a => W s a * exp (q * Z s a))]
  calc
    _ ≤ ∏ _ : Fin t, exp (q^2) := Finset.prod_le_prod
      (fun s _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw s a) (exp_pos _).le)
      (fun s _ => single s)
    _ = _ := by simp [Real.exp_nat_mul]

theorem absTail (q d : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ w : Fin t → A, (∏ s, W s (w s)) *
      (if d ≤ |∑ s, Z s (w s)| then 1 else 0)) ≤ 2 * exp (t*q^2-q*d) := by
  let S := fun w : Fin t → A => ∑ s, Z s (w s)
  let P := fun w : Fin t → A => ∏ s, W s (w s)
  have mom (v : ℝ) (hv : |v| ≤ 1) :
      (∑ w, P w * exp (v*S w)) ≤ exp (t*v^2) := expMoment W Z hw norm center bound v hv
  have H (w) : (if d ≤ |S w| then (1:ℝ) else 0) ≤
      (exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d)) := by
    split_ifs with h
    · rw [le_abs] at h
      rcases h with h | h
      · have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)
        have he := mul_le_mul_of_nonneg_right hh (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos ((-q)*S w)).le (exp_pos (-(q*d))).le]
      · have hh : q*d ≤ (-q)*S w := by nlinarith [mul_nonneg hq (show 0 ≤ -S w-d by linarith)]
        have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos (q*S w)).le (exp_pos (-(q*d))).le]
    · positivity
  calc
    _ ≤ ∑ w, P w * ((exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d))) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (H w) (Finset.prod_nonneg fun s _ => hw s _)
    _ = ((∑ w, P w * exp (q*S w)) + ∑ w, P w * exp ((-q)*S w)) * exp (-(q*d)) := by
      simp only [← mul_assoc, mul_add, Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    _ ≤ (exp (t*q^2) + exp (t*q^2)) * exp (-(q*d)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact add_le_add (mom q (by rwa [abs_of_nonneg hq])) (by simpa using mom (-q) (by simpa [abs_of_nonneg hq]))
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring
end
end NoisyOWMPC.Concentration

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Real
/-- Factorial amplification at a fixed load per column. The factor D accounts for
exponentially many possible queries. -/
theorem list_budget (h s : ℕ) (D q : ℝ) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (load : 2*exp 1*D*h*q ≤ s) :
    D^s * (h.choose s:ℝ)*q^s ≤ (1/2:ℝ)^s := by
  have de : 0 < D := by linarith
  have fac : 0 < (s.factorial:ℝ) := by positivity
  have H := Real.pow_div_factorial_le_exp (s:ℝ) (Nat.cast_nonneg _) s
  have exp_eq : exp (s:ℝ) = (exp 1)^s := by simpa using Real.exp_nat_mul 1 s
  rw [exp_eq,div_le_iff₀ fac] at H
  have hp : (2*D*(h:ℝ)*q)^s * (exp 1)^s ≤ (s:ℝ)^s := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); linarith
  have prod := (mul_le_mul_iff_left₀ (pow_pos (exp_pos 1) s)).mp
    (show (2*D*(h:ℝ)*q)^s * (exp 1)^s ≤ (s.factorial:ℝ)*(exp 1)^s by
      apply hp.trans; simpa only [mul_comm] using H)
  have bound := Nat.choose_le_pow_div (α:=ℝ) s h
  calc
    _ ≤ D^s * ((h:ℝ)^s / s.factorial) * q^s := by gcongr
    _ ≤ _ := by
      rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
      field_simp
      simp only [mul_pow] at prod
      simpa only [mul_comm,mul_left_comm,mul_assoc] using prod
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ) (G : LayeredGraph (M l))

def alphabetFactor (X A : Type) [Fintype X] [Fintype A] : ℝ :=
  (max 1 (Fintype.card A:ℝ))^(2*Fintype.card X)

def columnMass (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j)
    (j : Fin (M l)) (u : Fin (tRel X M l) → Y i) :=
  ∑ π : Equiv.Perm (Fin (tRel X M l)), presW (rowOf d j) π *
    (if accepts (M:=M) (l:=l) C apx β i (permRow π (θ j).1) u then (1:ℝ) else 0)

def threshold (X A : Type) [Fintype X] [Fintype A] (m h : ℕ) : ℝ :=
  (m^8+1:ℕ)/(2 * Real.exp 1 * alphabetFactor X A * max 1 (h:ℝ))

def exceptionalQuery (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j) : Prop :=
  ∃ (j : Fin (M l)), rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1 ∧
    ∃ u, threshold X (Y i) (M l) G.h < columnMass C apx β M i l θ d j u

theorem threshold_bound (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j)
    (ok : ¬ exceptionalQuery C apx β M i l G θ d) :
    (∑ v : Fin (M l) → Fin G.h → Equiv.Perm (Fin (tRel X M l)),
       (∏ j,∏ a,presW (rowOf d j) (v j a)) *
       (if overflow C apx β i G (relStOf C apx β M i l G.h (θ,d,v)) then 1 else 0)) ≤
       (M l:ℝ)*(1/2:ℝ)^(M l^8+1) := by
  let m := M l
  let D := alphabetFactor X (Y i)
  let q := threshold X (Y i) m G.h
  have hD : 1 ≤ D := one_le_pow₀ (le_max_left ..)
  have hd : 0 < D := by linarith
  have den : 0 < 2*Real.exp 1*D*max 1 (G.h:ℝ) := by positivity
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) den.le
  have hs : ∀ j, rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1 →
      ∀ u, columnMass C apx β M i l θ d j u ≤ q :=
    fun j hj u => le_of_not_gt (fun h => ok ⟨j,hj,u,h⟩)
  apply (conditional_overflow C apx β M i l G θ d q hq hs).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have queries : (Fintype.card (Y i):ℝ)^(tRel X M l) ≤ D^(m^8+1) := by
    unfold tRel; dsimp only [D,alphabetFactor]; rw [← pow_mul]
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) _)
    apply pow_le_pow_right₀ (le_max_left ..); dsimp only [m]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have load : 2*Real.exp 1*D*G.h*q ≤ (m^8+1:ℕ) := by
    calc
      _ ≤ (2*Real.exp 1*D*max 1 (G.h:ℝ))*q := by gcongr; exact le_max_right .. 
      _ = _ := by
        change _ * ((↑(m^8+1 : ℕ):ℝ)/(2*Real.exp 1*D*max 1 (G.h:ℝ))) = _
        rw [mul_comm,div_mul_cancel₀ _ den.ne']
  apply le_trans _ (list_budget G.h (m^8+1) D q hD hq load)
  gcongr
end
end NoisyOWMPC.ReleaseRecovery

end

section
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry
noncomputable section
open Classical
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

theorem perm_rows {t m : ℕ} {a b : Fin t → X × Bool} (ha : RelBalanced m a) (hb : RelBalanced m b) :
    ∃ e : Equiv.Perm (Fin t), ∀ s, b (e s) = a s := by
  have h (c : X × Bool) : Fintype.card {s // a s = c} = Fintype.card {s // b s = c} := by
    obtain ⟨x,u⟩ := c
    simpa only [Fintype.card_subtype] using (ha x u).trans (hb x u).symm
  let f := fun c => Fintype.equivOfCardEq (h c)
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

private theorem counts {t : ℕ} (e : Equiv.Perm (Fin t)) (p : Fin t → Prop) [d : DecidablePred p] [q : DecidablePred (fun s => p (e s))] :
    (Finset.univ.filter (fun s => p (e s))).card = (Finset.univ.filter p).card := by
  have eq : q = fun s => d (e s) := Subsingleton.elim _ _
  subst q
  simp only [Finset.card_filter]; exact Equiv.sum_comp e (fun j => if p j then (1:ℕ) else 0)

private theorem check_perm (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (i : Fin k) (lam t : ℕ) (e : Equiv.Perm (Fin t)) (b : Fin t → X × Bool) (w : Fin t → Y i) :
    relCheck C apx i lam (b ∘ e) (w ∘ e) ↔ relCheck C apx i lam b w := by
  unfold relCheck; simp only [Function.comp_apply]
  constructor <;> rintro ⟨pos,dev⟩
  · exact ⟨fun s => by simpa using pos (e.symm s),fun a z => by
      simpa only [counts e (fun s => (b s).1=a ∧ w s=z),counts e (fun s => (b s).1=a)] using dev a z⟩
  · exact ⟨fun s => pos (e s),fun a z => by
      simpa only [counts e (fun s => (b s).1=a ∧ w s=z),counts e (fun s => (b s).1=a)] using dev a z⟩

private theorem score_perm (i : Fin k) (β : X → Y i → Bool) {t : ℕ}
    (e : Equiv.Perm (Fin t)) (b : Fin t → X × Bool) (w : Fin t → Y i) :
    relScore β (b ∘ e) (w ∘ e) = relScore β b w := Equiv.sum_comp e (fun s => (if (b s).2 then (1:ℤ) else -1) * (if β (b s).1 (w s) then 1 else 0))

def accept (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ) (Θ : RelSec X M lam) : ℝ :=
  ∑ d : Fin (nRel X M lam) → Y i,
    (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
      (if relQ C apx β i M lam Θ d then 1 else 0)

theorem accept_eq (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ) (a b : RelSec X M lam) :
    accept C apx β i M lam a = accept C apx β i M lam b := by
  choose e he using fun j => perm_rows (a j).2 (b j).2
  let E : Equiv.Perm (Fin (nRel X M lam)) := finProdFinEquiv.symm.trans
    ((Equiv.prodCongrRight e).trans finProdFinEquiv)
  have coord (j s) : E (finProdFinEquiv (j,s)) = finProdFinEquiv (j,e j s) := by
    change finProdFinEquiv ((Equiv.prodCongrRight e) (finProdFinEquiv.symm (finProdFinEquiv (j,s)))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have word (p) : (releaseHalf C apx β M i).word lam b (E p) =
      (releaseHalf C apx β M i).word lam a p := by
    obtain ⟨⟨j,s⟩,rfl⟩ := finProdFinEquiv.surjective p
    simpa [coord,releaseHalf] using congrArg Prod.fst (he j s)
  have test (d : Fin (nRel X M lam) → Y i) :
      relQ C apx β i M lam a (d ∘ E) = relQ C apx β i M lam b d := by
    unfold relQ; congr 2
    congr 1
    apply congrArg Finset.card; apply Finset.filter_congr; intro j _
    let w := fun s => d (finProdFinEquiv (j,s))
    have row : (a j).1 = (b j).1 ∘ e j := funext (fun s => (he j s).symm)
    have words : (fun s => (d ∘ E) (finProdFinEquiv (j,s))) = w ∘ e j := by
      funext s; exact congrArg d (coord j s)
    rw [words,row]
    exact and_congr (check_perm C apx i lam _ (e j) (b j).1 w)
      (by rw [score_perm i (β i) (e j) (b j).1 w])
  unfold accept
  let D : Equiv.Perm (Fin (nRel X M lam) → Y i) := E.symm.arrowCongr (Equiv.refl _)
  rw [← Equiv.sum_comp D (fun d => (∏ s, (C i).P ((releaseHalf C apx β M i).word lam a s) (d s)) *
      (if relQ C apx β i M lam a d then 1 else 0))]
  apply Finset.sum_congr rfl; intro d _
  change (∏ s, (C i).P ((releaseHalf C apx β M i).word lam a s) (d (E s))) *
      (if relQ C apx β i M lam a (d ∘ E) then 1 else 0) = _
  rw [test]; congr 1
  simp_rw [← word]; exact Equiv.prod_comp E (fun s => (C i).P ((releaseHalf C apx β M i).word lam b s) (d s))
end
end NoisyOWMPC.ReleaseSymmetry

end

section
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

private def flip {m t : ℕ} (a : {θ : Fin t → X × Bool // RelBalanced m θ}) :
    {θ : Fin t → X × Bool // RelBalanced m θ} :=
  ⟨fun s => ((a.1 s).1,!(a.1 s).2),by
    intro x e; rw [← a.2 x (!e)]; congr 1
    apply Finset.filter_congr; intro j _
    cases hh : a.1 j with | mk u h => cases h <;> cases e <;> simp [hh]⟩

private theorem score_flip {m t : ℕ} (i : Fin k) (β : X → Y i → Bool)
    (a : {θ : Fin t → X × Bool // RelBalanced m θ}) (w : Fin t → Y i) :
    relScore β (flip a).1 w = -relScore β a.1 w := by
  unfold relScore; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
  cases e : (a.1 j).2 <;> cases z : β (a.1 j).1 (w j) <;> simp [flip,e,z]

variable (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ)
def bad (a : RelSec X M lam) (d : Fin (nRel X M lam) → Y i) : Prop :=
  ∃ j, let w := fun s => d (finProdFinEquiv (j,s))
       ¬relCheck C apx i lam (a j).1 w ∨ relScore (β i) (a j).1 w = 0

private theorem complement (a : RelSec X M lam) (d : Fin (nRel X M lam) → Y i)
    (hm : Odd (M lam)) (h : ¬bad C apx β i M lam a d) :
    relQ C apx β i M lam (fun j => flip (a j)) d = !relQ C apx β i M lam a d := by
  let w := fun (j : Fin (M lam)) s => d (finProdFinEquiv (j,s))
  let A := fun j => relCheck C apx i lam (a j).1 (w j) ∧ 0 ≤ relScore (β i) (a j).1 (w j)
  let B := fun j => relCheck C apx i lam (flip (a j)).1 (w j) ∧ 0 ≤ relScore (β i) (flip (a j)).1 (w j)
  have eq (j) : B j ↔ ¬A j := by
    have ok : relCheck C apx i lam (a j).1 (w j) := by by_contra e; exact h ⟨j,Or.inl e⟩
    have nz : relScore (β i) (a j).1 (w j) ≠ 0 := fun e => h ⟨j,Or.inr e⟩
    have ok' : relCheck C apx i lam (flip (a j)).1 (w j) := ok
    simp only [A,B,ok,ok',true_and,score_flip]; omega
  have ct : (Finset.univ.filter B).card + (Finset.univ.filter A).card = M lam := by
    simp_rw [show B = fun j => ¬A j from funext (fun j => propext (eq j))]
    rw [add_comm,Finset.card_filter_add_card_filter_not]; simp
  obtain ⟨q,hq⟩ := hm
  change decide (M lam < 2 * (Finset.univ.filter B).card) = !(decide (M lam < 2 * (Finset.univ.filter A).card))
  by_cases b : M lam < 2 * (Finset.univ.filter B).card
  · simp [b,show ¬M lam < 2 * (Finset.univ.filter A).card by omega]
  · simp [b,show M lam < 2 * (Finset.univ.filter A).card by omega]

def weight (a : RelSec X M lam) (d : Fin (nRel X M lam) → Y i) :=
  ∏ s, (C i).P ((releaseHalf C apx β M i).word lam a s) (d s)

def badMass (a : RelSec X M lam) := ∑ d, weight C apx β i M lam a d *
    (if bad C apx β i M lam a d then (1:ℝ) else 0)

/-- Union bound needs only the marginal estimate for each row. -/
theorem badMass_le_rows (a : RelSec X M lam) (B : ℝ)
    (rows : ∀ j : Fin (M lam), (∑ d : Fin (nRel X M lam) → Y i,
      weight C apx β i M lam a d * (if
        ¬relCheck C apx i lam (a j).1 (fun s => d (finProdFinEquiv (j,s))) ∨
          relScore (β i) (a j).1 (fun s => d (finProdFinEquiv (j,s)))=0 then 1 else 0)) ≤ B) :
    badMass C apx β i M lam a ≤ (M lam:ℝ)*B := by
  let E := fun (j : Fin (M lam)) (d : Fin (nRel X M lam) → Y i) =>
    ¬relCheck C apx i lam (a j).1 (fun s => d (finProdFinEquiv (j,s))) ∨
      relScore (β i) (a j).1 (fun s => d (finProdFinEquiv (j,s)))=0
  let I := fun j d => if E j d then (1:ℝ) else 0
  have nn (j d) : 0 ≤ I j d := by dsimp [I]; split <;> norm_num
  have indicator (d) : (if bad C apx β i M lam a d then (1:ℝ) else 0) ≤ ∑ j, I j d := by
    split
    · rename_i h; obtain ⟨j,hj⟩ := h
      have key : I j d=1 := if_pos hj
      exact key ▸ Finset.single_le_sum (fun j _ => nn j d) (Finset.mem_univ j)
    · exact Finset.sum_nonneg (fun j _ => nn j d)
  calc
    _ ≤ ∑ d, weight C apx β i M lam a d * ∑ j, I j d := Finset.sum_le_sum (fun d _ =>
      mul_le_mul_of_nonneg_left (indicator d) (Finset.prod_nonneg (fun _ _ => (C i).nonneg _ _)))
    _ = ∑ j, ∑ d, weight C apx β i M lam a d * I j d := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin (M lam), B := Finset.sum_le_sum (fun j _ => rows j)
    _ = _ := by simp

theorem bias_le_bad (a : RelSec X M lam) (hm : Odd (M lam)) :
    |accept C apx β i M lam a - 1/2| ≤ badMass C apx β i M lam a / 2 := by
  let W := weight C apx β i M lam a
  let Q := fun (s : RelSec X M lam) (d : Fin (nRel X M lam) → Y i) =>
    if relQ C apx β i M lam s d then (1:ℝ) else 0
  let b := fun j => flip (a j)
  have total : ∑ d, W d = 1 := by
    unfold W weight
    rw [← Fintype.prod_sum]; simp [(C i).sum_one]
  have same : (∑ d, W d * Q a d) = ∑ d, W d * Q b d := accept_eq C apx β i M lam a b
  have e : (∑ d, W d * (Q a d + Q b d - 1)) = 2 * accept C apx β i M lam a - 1 := by
    simp only [mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,← same,total]
    change accept C apx β i M lam a + accept C apx β i M lam a - 1 = _; ring
  have pt (d) : |W d * (Q a d + Q b d - 1)| ≤ W d *
      (if bad C apx β i M lam a d then 1 else 0) := by
    have nn : 0 ≤ W d := Finset.prod_nonneg (fun j _ => (C i).nonneg _ _)
    rw [abs_mul,abs_of_nonneg nn]; apply mul_le_mul_of_nonneg_left _ nn
    by_cases h : bad C apx β i M lam a d
    · simp only [if_pos h,Q]; split <;> split <;> norm_num
    · simp only [if_neg h,Q,b,complement C apx β i M lam a d hm h]; cases relQ C apx β i M lam a d <;> norm_num
  have h : |∑ d, W d * (Q a d + Q b d - 1)| ≤ badMass C apx β i M lam a :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d _ => pt d))
  rw [e,show 2 * accept C apx β i M lam a - 1 = 2*(accept C apx β i M lam a-1/2) by ring,abs_mul] at h
  change |(2:ℝ)| * _ ≤ badMass C apx β i M lam a at h
  norm_num at h; linarith
end
end NoisyOWMPC.ReleaseSymmetry

end

section
namespace NoisyOWMPC
open ReleaseSymmetry Classical
noncomputable section
/-- Lemma 5.12 assuming only a bound on tied scores and failed consistency checks. -/
theorem release_unbiased_of_bad_mass {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (errors : ∃ B : ℝ, 0 ≤ B ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      ∀ a : RelSec X M lam, badMass C apx β i M lam a ≤ B / (M lam : ℝ)^3) :
    ∃ K₁ : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam, ∃ p' : ℝ,
      (lam₀ ≤ lam → |p' - 1 / 2| ≤ K₁ / (M lam : ℝ) ^ 3) ∧
      ∀ Θ : RelSec X M lam,
        ∑ d : Fin (nRel X M lam) → Y i,
          (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
            (if relQ C apx β i M lam Θ d then 1 else 0) = p' := by
  obtain ⟨B,hB,H⟩ := errors
  refine ⟨B/2,fun M hm => ?_⟩
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,fun lam => ?_⟩
  by_cases ex : Nonempty (RelSec X M lam)
  · let a := Classical.choice ex
    refine ⟨accept C apx β i M lam a,fun hl => ?_,fun t => accept_eq C apx β i M lam t a⟩
    have h := bias_le_bad C apx β i M lam a (hm.2 lam).1
    calc
      _ ≤ badMass C apx β i M lam a / 2 := h
      _ ≤ (B / (M lam : ℝ)^3) / 2 := by gcongr; exact hn lam hl a
      _ = _ := by ring
  · exact ⟨1/2,fun _ => by simp; positivity,fun a => (ex ⟨a⟩).elim⟩
end
end NoisyOWMPC

end

section
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry
open Classical
noncomputable section

private theorem NoisyReleaseRow_marginal {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (W : J → A → ℝ)
    (one : ∀ j, ∑ a, W j a=1) (j : J) (f : A → ℝ) :
    (∑ z : J → A, (∏ u, W u (z u))*f (z j)) = ∑ a, W j a*f a := by
  let g := fun u a => if u=j then f a else 1
  have pf (z : J → A) : ∏ u, g u (z u) = f (z j) := by simp [g]
  have ev (u) : (∑ a, W u a * g u a) = if u=j then ∑ a, W j a*f a else 1 := by
    by_cases h : u=j <;> simp [g,h,one]
  simp_rw [← pf,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun u a => W u a * g u a)]; simp [ev]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
variable (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ)

def rowBad {t : ℕ} (θ : Fin t → X × Bool) : ℝ :=
  ∑ w : Fin t → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
    (if ¬relCheck C apx i lam θ w ∨ relScore (β i) θ w=0 then 1 else 0)

theorem whole_le_row_sum (a : RelSec X M lam) (B : ℝ)
    (row : ∀ j, rowBad C apx β i lam (a j).1 ≤ B) : badMass C apx β i M lam a ≤ (M lam : ℝ)*B := by
  apply badMass_le_rows; intro j
  let T := Fin (tRel X M lam)
  let J := Fin (M lam)
  let W := fun (j : J) (w : T → Y i) => ∏ s, (C i).P ((a j).1 s).1 (w s)
  let f := fun (w : T → Y i) => if ¬relCheck C apx i lam (a j).1 w ∨ relScore (β i) (a j).1 w=0 then (1:ℝ) else 0
  have norm (u) : ∑ w, W u w = 1 := by unfold W; rw [← Fintype.prod_sum]; simp [(C i).sum_one]
  let e : (J → T → Y i) ≃ (Fin (nRel X M lam) → Y i) :=
    (Equiv.curry J T (Y i)).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
  have bits (z : J → T → Y i) (q : J) (s : T) : e z (finProdFinEquiv (q,s))=z q s := by
    change z (finProdFinEquiv.symm (finProdFinEquiv (q,s))).1 _ = _
    simp
  have pw (z) : weight C apx β i M lam a (e z) = ∏ q, W q (z q) := by
    let P := fun s : Fin (nRel X M lam) => (C i).P ((releaseHalf C apx β M i).word lam a s) (e z s)
    calc
      _ = ∏ q : J × T, P (finProdFinEquiv q) := (Equiv.prod_comp finProdFinEquiv P).symm
      _ = _ := by
        rw [Fintype.prod_prod_type]; apply Finset.prod_congr rfl; intro q _
        apply Finset.prod_congr rfl; intro s _
        simp only [P,bits,releaseHalf,Equiv.symm_apply_apply]
  apply le_trans _ (row j)
  change (∑ d, weight C apx β i M lam a d * f (fun s => d (finProdFinEquiv (j,s)))) ≤ ∑ w, W j w * f w
  rw [← Equiv.sum_comp e,← NoisyReleaseRow_marginal W norm j f]
  simp only [pw,bits]; exact le_rfl

end
end NoisyOWMPC.ReleaseSymmetry

end

section
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry

/-- Squared anti-concentration estimate for the largest atom at even time. -/
theorem central_square (s : ℕ) :
    (s+1) * (Nat.centralBinom s)^2 ≤ 16^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h := Nat.succ_mul_centralBinom_succ s
    have eq := congrArg (fun z : ℕ => z^2) h
    have ratio : (2*s+1)^2*(s+2) ≤ 4*(s+1)^3 := by nlinarith
    have A := Nat.mul_le_mul_right (4*(Nat.centralBinom s)^2) ratio
    have B := Nat.mul_le_mul_right (16*(s+1)^2) ih
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
    rw [pow_succ (16:ℕ) s]
    nlinarith only [A,B,congrArg (fun z : ℕ => (s+2)*z) eq]

/-- A point mass of a fair walk at time k is at most the reciprocal
square root of floor(k/2)+1, written without divisions or square roots. -/
theorem walk_atom (k j : ℕ) :
    (k/2+1)*(k.choose j)^2 ≤ (2^k)^2 := by
  let s := k/2
  have even (l : ℕ) : (2*s).choose l ≤ Nat.centralBinom s := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.choose_le_middle l (2*s)
  have bound : k.choose j ≤ (if k=2*s then 1 else 2) * Nat.centralBinom s := by
    split_ifs with h
    · simpa [h] using even j
    · have odd : k=2*s+1 := by dsimp [s] at *; omega
      rw [odd]; cases j with
      | zero => simp; have := Nat.centralBinom_pos s; omega
      | succ j => rw [Nat.choose_succ_succ]; have := even j; have := even j.succ; omega
  have core := central_square s
  have power : (2^(2*s))^2 = 16^s := by rw [pow_mul,← pow_mul, Nat.mul_comm s 2,pow_mul]; norm_num
  change (s+1)*_ ≤ _
  by_cases e : k=2*s
  · simp only [if_pos e,one_mul] at bound
    calc
      _ ≤ (s+1)*(Nat.centralBinom s)^2 := by gcongr
      _ ≤ _ := core.trans (by rw [e,power])
  · simp only [if_neg e] at bound
    have odd : k=2*s+1 := by dsimp [s] at *; omega
    calc
      _ ≤ (s+1)*(2*Nat.centralBinom s)^2 := by gcongr
      _ = 4*((s+1)*(Nat.centralBinom s)^2) := by ring
      _ ≤ 4*16^s := Nat.mul_le_mul_left 4 core
      _ = _ := by rw [odd,pow_succ (2:ℕ) (2*s),mul_pow,power]; ring

end NoisyOWMPC.ReleaseSymmetry

end

section

namespace NoisyOWMPC.ReleaseSymmetry
open Finset
noncomputable section

def binWeight (r : ℝ) (n k : ℕ) : ℝ := r^k * (1-r)^(n-k) * n.choose k

private theorem bin_total (r : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), binWeight r n k = 1 := by
  unfold binWeight
  rw [← add_pow]; simp

/-- Multiplication by the success probability shifts the reciprocal-count
moment to a binomial tail with one extra trial. -/
theorem reciprocal_count (r : ℝ) (hr : 0 < r) (h1 : r ≤ 1) (n : ℕ) :
    (∑ k ∈ range (n+1), binWeight r n k / (k+1)) * ((n+1)*r) ≤ 1 := by
  rw [sum_mul]
  have next (k : ℕ) : binWeight r n k / (k+1) * (((n:ℝ)+1)*r) =
      binWeight r (n+1) (k+1) := by
    have hc : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*(k+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    unfold binWeight
    rw [Nat.add_sub_add_right, pow_succ r]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : (k:ℝ)+1 ≠ 0)]
    linear_combination r^k*(1-r)^(n-k)*r*hc
  simp_rw [next]
  have tot := bin_total r (n+1)
  rw [sum_range_succ' ] at tot
  have nn : 0 ≤ binWeight r (n+1) 0 := by unfold binWeight; positivity [sub_nonneg.mpr h1]
  linarith

/-- A sum of n independent steps that stay put with probability 1-r and
otherwise take a fair sign has every atom bounded in square by 2/((n+1)r).
The conditional atom may be evaluated at a different position for each k. -/
theorem thinned_walk_atom (r : ℝ) (hr : 0 < r) (h1 : r ≤ 1) (n : ℕ) (j : ℕ → ℕ) :
    (∑ k ∈ range (n+1), binWeight r n k * ((k.choose (j k):ℝ)/2^k))^2 *
      (((n:ℝ)+1)*r) ≤ 2 := by
  let W := binWeight r n
  let a := fun k : ℕ => (k.choose (j k):ℝ)/2^k
  have nn (k) : 0 ≤ W k := by dsimp [W,binWeight]; positivity [sub_nonneg.mpr h1]
  have atom (k : ℕ) : (k+1:ℝ)*(a k)^2 ≤ 2 := by
    have h := walk_atom k (j k)
    have h' : (((k/2:ℕ):ℝ)+1)*(k.choose (j k):ℝ)^2 ≤ ((2:ℝ)^k)^2 := by exact_mod_cast h
    have hk : (k:ℝ)+1 ≤ 2*(((k/2:ℕ):ℝ)+1) := by exact_mod_cast (show k+1≤2*(k/2+1) by omega)
    dsimp [a]; rw [div_pow, mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (k.choose (j k):ℝ))]
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n+1))
    (f := W) (g := fun k => W k * (a k)^2) (r := fun k => W k*a k)
    (fun k _ => nn k) (fun k _ => mul_nonneg (nn k) (sq_nonneg _)) (fun k _ => by apply le_of_eq; ring)
  have total : ∑ k ∈ range (n+1), W k = 1 := bin_total r n
  rw [total,one_mul] at cauchy
  have M : (∑ k ∈ range (n+1), W k * (a k)^2) ≤ 2 * ∑ k ∈ range (n+1), W k/(k+1) := by
    rw [mul_sum]; apply sum_le_sum; intro k _
    have h := mul_le_mul_of_nonneg_left (atom k) (nn k)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  have H := mul_le_mul_of_nonneg_right (cauchy.trans M) (show 0 ≤ ((n:ℝ)+1)*r by positivity)
  exact H.trans (by linarith [reciprocal_count r hr h1 n])
end
end NoisyOWMPC.ReleaseSymmetry

end

section
namespace NoisyOWMPC.ReleaseSymmetry
open Finset Polynomial
noncomputable section

def bernPoly (p : ℝ) : ℝ[X] := C p * X + C (1-p)

private theorem mix_poly (p : ℝ) : bernPoly p =
    C p * (X+1) + C (1-2*p) := by
  unfold bernPoly
  rw [mul_add, mul_one, add_assoc, ← map_add]
  congr 2; ring

/-- The smaller outcome probability can be realized by thinning a fair bit.
This proves an atom bound for the actual biased Bernoulli sum. -/
theorem bern_coeff_sq (p : ℝ) (hp : 0 < p) (hh : p ≤ 1/2) (n j : ℕ) :
    ((bernPoly p ^ n).coeff j)^2 * (((n:ℝ)+1)*(2*p)) ≤ 2 := by
  have E (k : ℕ) :
      ((C p * (X+1) : ℝ[X])^k * (C (1-2*p))^(n-k) * ↑(n.choose k)).coeff j =
        binWeight (2*p) n k * ((k.choose j:ℝ)/2^k) := by
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C,
      coeff_C_mul, coeff_X_add_one_pow]
    dsimp [binWeight]; rw [mul_pow]; field_simp
  have rep : (bernPoly p ^ n).coeff j =
      ∑ k ∈ range (n+1), binWeight (2*p) n k * ((k.choose j:ℝ)/2^k) := by
    rw [mix_poly, add_pow, finsetSum_coeff]; exact sum_congr rfl fun k _ => E k
  rw [rep]; exact thinned_walk_atom (2*p) (by positivity) (by linarith) n (fun _ => j)

/-- Multiplying a probability generating polynomial by a Bernoulli factor
preserves any uniform upper bound on its coefficients. -/
theorem bern_smooth (P : ℝ[X]) (b : ℝ) (hb : 0 ≤ b) (hP : ∀ j, P.coeff j ≤ b)
    (p : ℝ) (h : 0 ≤ p) (h' : p ≤ 1) (j : ℕ) : (P * bernPoly p).coeff j ≤ b := by
  have he : P * bernPoly p = (P*X) * C p + P * C (1-p) := by unfold bernPoly; ring
  rw [he,coeff_add,coeff_mul_C,coeff_mul_C]
  have shift : (P*X).coeff j ≤ b := by cases j <;> simp [hb,hP]
  nlinarith [mul_le_mul_of_nonneg_right shift h, mul_le_mul_of_nonneg_right (hP j) (sub_nonneg.mpr h')]

end
end NoisyOWMPC.ReleaseSymmetry

end

section

namespace NoisyOWMPC.ReleaseSymmetry
open Classical Polynomial
noncomputable section
variable {X A : Type} [Fintype A] (D : DMC X A) (β : X → A → Bool)

def scoreBit (v : X × Bool) (a : A) : Bool := if v.2 then β v.1 a else !(β v.1 a)
def bitProb (v : X × Bool) : ℝ := ∑ a, D.P v.1 a * (if scoreBit β v a then 1 else 0)

theorem bitProb_range (v : X × Bool) : 0 ≤ bitProb D β v ∧ bitProb D β v ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg _ _) (by split <;> norm_num)
  · rw [← D.sum_one v.1]
    apply Finset.sum_le_sum; intro a _
    apply mul_le_of_le_one_right (D.nonneg _ _); split <;> norm_num

theorem bitProb_flip (x : X) : bitProb D β (x,false) = 1-bitProb D β (x,true) := by
  rw [← D.sum_one x]; unfold bitProb; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  cases h : β x a <;> simp [scoreBit,h]

private theorem NoisyReleaseScoreLaw_bit_pgf (v : X × Bool) :
    (∑ a, C (D.P v.1 a) * (Polynomial.X : ℝ[X])^(if scoreBit β v a then 1 else 0 : ℕ)) =
      bernPoly (bitProb D β v) := by
  let b := fun a => if scoreBit β v a then (1:ℝ) else 0
  have h (a) : C (D.P v.1 a) * (Polynomial.X : ℝ[X])^(if scoreBit β v a then 1 else 0 : ℕ) =
      C (D.P v.1 a*b a)*Polynomial.X + C (D.P v.1 a - D.P v.1 a*b a) := by
    cases ha : scoreBit β v a <;> simp [b,ha]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, ← map_sum, Finset.sum_sub_distrib,D.sum_one]
  rfl

/-- The row score equals zero exactly when its shifted nonnegative count hits
the number of negative positions. Coefficient extraction preserves row weights. -/
theorem tie_coeff {t : ℕ} (θ : Fin t → X × Bool) :
    (∑ w : Fin t → A, (∏ s, D.P (θ s).1 (w s)) * (if relScore β θ w=0 then 1 else 0)) =
      (∏ s, bernPoly (bitProb D β (θ s))).coeff (∑ s, if (θ s).2 then 0 else 1) := by
  let b := fun s a => if scoreBit β (θ s) a then (1:ℕ) else 0
  let L := ∑ s, if (θ s).2 then (0:ℕ) else 1
  have score (w : Fin t → A) : relScore β θ w = ((∑ s, b s (w s) : ℕ):ℤ) - L := by
    dsimp [L]; push_cast; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _
    cases h : (θ s).2 <;> cases hb : β (θ s).1 (w s) <;> simp [scoreBit,b,h,hb]
  have ident (w : Fin t → A) : (∏ s, C (D.P (θ s).1 (w s)) * (Polynomial.X:ℝ[X])^b s (w s)) =
      C (∏ s, D.P (θ s).1 (w s)) * Polynomial.X^(∑ s, b s (w s)) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [← NoisyReleaseScoreLaw_bit_pgf D β]
  rw [Fintype.prod_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl; intro w _
  change _ = (∏ s, C (D.P (θ s).1 (w s)) * (Polynomial.X:ℝ[X])^b s (w s)).coeff L
  rw [ident,coeff_C_mul,coeff_X_pow,score]
  by_cases h : (∑ s, b s (w s)) = L
  · simp [h]
  · have h' : ((∑ s, b s (w s) : ℕ):ℤ) ≠ (L:ℤ) := by exact_mod_cast h
    rw [if_neg (sub_ne_zero.mpr h'), if_neg (Ne.symm h)]

end
end NoisyOWMPC.ReleaseSymmetry

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry Polynomial
noncomputable section
variable {X A : Type} [Fintype A] (D : DMC X A) (β : X → A → Bool)
private theorem NoisyReleaseScoreAtom_bit_pgf (v : X × Bool) :
    (∑ a, C (D.P v.1 a) * (Polynomial.X : ℝ[X])^(if scoreBit β v a then 1 else 0 : ℕ)) =
      bernPoly (bitProb D β v) := by
  let b := fun a => if scoreBit β v a then (1:ℝ) else 0
  have h (a) : C (D.P v.1 a) * (Polynomial.X : ℝ[X])^(if scoreBit β v a then 1 else 0 : ℕ) =
      C (D.P v.1 a*b a)*Polynomial.X + C (D.P v.1 a - D.P v.1 a*b a) := by
    cases ha : scoreBit β v a <;> simp [b,ha]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, ← map_sum, Finset.sum_sub_distrib,D.sum_one]
  rfl

/-- Coefficient law for the full shifted score. -/
theorem shifted_coeff {t : ℕ} (θ : Fin t → X × Bool) (j : ℕ) :
    (∑ w : Fin t → A, (∏ s, D.P (θ s).1 (w s)) * (if relScore β θ w + (∑ s, if (θ s).2 then (0:ℕ) else 1 : ℕ) = (j:ℤ) then 1 else 0)) =
      (∏ s, bernPoly (bitProb D β (θ s))).coeff j := by
  let b := fun s a => if scoreBit β (θ s) a then (1:ℕ) else 0
  let L := ∑ s, if (θ s).2 then (0:ℕ) else 1
  have score (w : Fin t → A) : relScore β θ w = ((∑ s, b s (w s) : ℕ):ℤ) - L := by
    dsimp [L]; push_cast; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _
    cases h : (θ s).2 <;> cases hb : β (θ s).1 (w s) <;> simp [scoreBit,b,h,hb]
  have ident (w : Fin t → A) : (∏ s, C (D.P (θ s).1 (w s)) * (Polynomial.X:ℝ[X])^b s (w s)) =
      C (∏ s, D.P (θ s).1 (w s)) * Polynomial.X^(∑ s, b s (w s)) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [← NoisyReleaseScoreAtom_bit_pgf D β]
  rw [Fintype.prod_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl; intro w _
  change _ = (∏ s, C (D.P (θ s).1 (w s)) * (Polynomial.X:ℝ[X])^b s (w s)).coeff j
  rw [ident,coeff_C_mul,coeff_X_pow,score]
  change _ * (if (↑(∑ s,b s (w s) : ℕ) : ℤ) - ↑L + ↑L = ↑j then _ else _) = _
  simp only [sub_add_cancel,Nat.cast_inj]
  by_cases h : (∑ s, b s (w s)) = j
  · simp [h]
  · simp [h,Ne.symm h]

private theorem product_smooth {T : Type} (f : T → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (P : ℝ[X]) (b : ℝ) (hb : 0 ≤ b) (H : ∀ j, P.coeff j ≤ b)
    (rest : Finset T) : ∀ j, (P * ∏ s ∈ rest, bernPoly (f s)).coeff j ≤ b := by
  classical
  induction rest using Finset.induction_on with
  | empty => simpa using H
  | insert a rest ha ih =>
    intro j
    rw [Finset.prod_insert ha]
    simpa [mul_comm,mul_assoc,mul_left_comm] using
      bern_smooth (P * ∏ s ∈ rest, bernPoly (f s)) b hb ih (f a) (hf a).1 (hf a).2 j

theorem score_atom {X A : Type} [Fintype A] (D : DMC X A) (β : X → A → Bool)
    (v : X × Bool) (hp : 0 < bitProb D β v) (hh : bitProb D β v ≤ 1/2)
    {t m : ℕ} (hm : 0 < m) (θ : Fin t → X × Bool) (bal : RelBalanced m θ) (z : ℤ) :
    (∑ w : Fin t → A, (∏ s, D.P (θ s).1 (w s)) * (if relScore β θ w = z then 1 else 0)) ≤
      Real.sqrt (1/bitProb D β v) / (m:ℝ)^4 := by
  let p := bitProb D β v
  let f := fun s => bitProb D β (θ s)
  let B := Real.sqrt (1/p) / (m:ℝ)^4
  have base (j : ℕ) : (bernPoly p ^ (m^8)).coeff j ≤ B := by
    have h := bern_coeff_sq p hp hh (m^8) j
    push_cast at h
    dsimp only [B]
    rw [le_div_iff₀ (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg ((bernPoly p ^ (m^8)).coeff j)) hp.le]
  have group : (∏ s ∈ Finset.univ.filter (fun s => θ s=v), bernPoly (f s)) = bernPoly p ^ (m^8) := by
    rw [Finset.prod_congr rfl (g := fun _ => bernPoly p) (by
      intro s hs
      have hv := (Finset.mem_filter.mp hs).2
      simp [f,p,hv]), Finset.prod_const]
    rcases v with ⟨x,e⟩
    rw [bal x e]
  let L := ∑ s, if (θ s).2 then (0:ℕ) else 1
  by_cases hz : 0 ≤ z + L
  · let j := (z + L).toNat
    have hj : (j:ℤ) = z + L := Int.toNat_of_nonneg hz
    have eq (w : Fin t → A) : relScore β θ w = z ↔ relScore β θ w + L = (j:ℤ) := by omega
    simp_rw [eq]
    rw [shifted_coeff D β θ j, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => θ s=v)
      (fun s => bernPoly (bitProb D β (θ s)))]
    change ((∏ s ∈ Finset.univ.filter (fun s => θ s=v), bernPoly (f s)) * _).coeff _ ≤ B
    rw [group]
    exact product_smooth f (fun s => bitProb_range D β (θ s)) _ B (by dsimp [B,p]; positivity) base _ _

  · have impossible (w : Fin t → A) : relScore β θ w ≠ z := by
      have low : -(L:ℤ) ≤ relScore β θ w := by
        dsimp only [L]; push_cast; rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum; intro s _
        cases h : (θ s).2 <;> cases h' : β (θ s).1 (w s) <;> simp [h,h']
      omega
    simp only [if_neg (impossible _),mul_zero,Finset.sum_const_zero]
    positivity
end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.Consistency
open Classical Real
noncomputable section
variable {X A : Type} [Fintype A] (C : DMC X A) {t : ℕ} (θ : Fin t → X × Bool)

def deviation (x : X) (z : A) (w : Fin t → A) : ℝ :=
  ((Finset.univ.filter fun s => (θ s).1=x ∧ w s=z).card : ℝ) -
  ((Finset.univ.filter fun s => (θ s).1=x).card : ℝ) * C.P x z

theorem count_tail (x : X) (z : A) (d q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ w : Fin t → A, (∏ s, C.P (θ s).1 (w s)) *
      (if d ≤ |deviation C θ x z w| then 1 else 0)) ≤ 2 * exp (t*q^2-q*d) := by
  let W := fun (s : Fin t) a => C.P (θ s).1 a
  let Z := fun (s : Fin t) (a : A) => (if (θ s).1=x ∧ a=z then (1:ℝ) else 0) -
    (if (θ s).1=x then C.P x z else 0)
  have pc : C.P x z ≤ 1 := by
    rw [← C.sum_one x]; exact Finset.single_le_sum (fun a _ => C.nonneg x a) (Finset.mem_univ z)
  have cent (s) : ∑ a, W s a * Z s a = 0 := by
    by_cases h : (θ s).1=x
    · simp [W,Z,h,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,C.sum_one,mul_ite]
    · simp [Z,h]
  have bnd (s a) : |Z s a| ≤ 1 := by
    by_cases h : (θ s).1=x <;> by_cases h' : a=z <;>
      simp [Z,h,h'] <;> try rw [abs_le] <;> constructor <;> linarith [C.nonneg x z]
  have ident (w) : ∑ s, Z s (w s) = deviation C θ x z w := by
    simp [Z,deviation,Finset.sum_sub_distrib,← Finset.sum_filter]
  simpa only [ident,W] using Concentration.absTail W Z (fun s => C.nonneg _) (fun s => C.sum_one _)
    cent bnd q d hq h1

variable {k : ℕ} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

/-- The probability of failing the mission's rational consistency check, including
its support condition. The error budget covers the displacement of its center. -/
theorem check_tail (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (hapx : IsApx C apx) (i : Fin k) (lam : ℕ) (θ : Fin t → X × Bool)
    (d q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (rounding : d + (t : ℝ) * 2 ^ (-(lam : ℤ)) ≤ (aTol t : ℝ)) :
    (∑ w : Fin t → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
      (if ¬relCheck C apx i lam θ w then 1 else 0)) ≤
        (Fintype.card X * Fintype.card (Y i) : ℝ) * (2 * exp (t*q^2-q*d)) := by
  let P := fun (w : Fin t → Y i) => ∏ s, (C i).P (θ s).1 (w s)
  let I := fun (w : Fin t → Y i) (xz : X × Y i) =>
    if d ≤ |deviation (C i) θ xz.1 xz.2 w| then (1:ℝ) else 0
  have hP (w) : 0 ≤ P w := Finset.prod_nonneg fun s _ => (C i).nonneg _ _
  have Ipos (w u) : 0 ≤ I w u := by unfold I; split <;> norm_num
  have cover (w) (hs : 0 < P w) (bad : ¬relCheck C apx i lam θ w) :
      ∃ u, I w u = 1 := by
    by_contra! hall
    apply bad
    constructor
    · intro s
      apply lt_of_le_of_ne ((C i).nonneg _ _)
      intro e
      have : P w = 0 := Finset.prod_eq_zero (Finset.mem_univ s) e.symm
      linarith
    · intro x z
      have hl := hall (x,z)
      have he : |deviation (C i) θ x z w| < d := by
        by_contra! hn
        exact hl (if_pos hn)
      let N := (Finset.univ.filter fun s => (θ s).1=x).card
      let n := (Finset.univ.filter fun s => (θ s).1=x ∧ w s=z).card
      have hn : N ≤ t := by simpa using Finset.card_filter_le Finset.univ (fun s => (θ s).1=x)
      obtain ⟨ha,hb⟩ := hapx.1 lam i x z
      have herr : 0 ≤ (N:ℝ) * ((apx lam i x z : ℝ) - (C i).P x z) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha)
      have herr' : (N:ℝ) * ((apx lam i x z : ℝ) - (C i).P x z) ≤ (t:ℝ)*2^(-(lam:ℤ)) :=
        mul_le_mul (by exact_mod_cast hn) (by linarith) (sub_nonneg.mpr ha) (Nat.cast_nonneg _)
      change |(n:ℝ) - (N:ℝ)*(C i).P x z| < d at he
      change |(n:ℚ) - (N:ℚ)*apx lam i x z| ≤ (aTol t : ℚ)
      have hh : |(n:ℝ) - (N:ℝ)*(apx lam i x z : ℝ)| ≤ (aTol t : ℝ) := by
        rw [abs_lt] at he; rw [abs_le]; constructor <;> linarith
      exact_mod_cast hh
  calc
    _ ≤ ∑ w, ∑ u, P w * I w u := by
      apply Finset.sum_le_sum; intro w _
      change P w * _ ≤ _
      rw [← Finset.mul_sum]
      by_cases hp : P w = 0
      · simp [hp]
      apply mul_le_mul_of_nonneg_left _ (hP w)
      split_ifs with bad
      · exact Finset.sum_nonneg fun u _ => Ipos w u
      · obtain ⟨u,hu⟩ := cover w (lt_of_le_of_ne (hP w) (Ne.symm hp)) bad
        rw [← hu]; exact Finset.single_le_sum (fun v _ => Ipos w v) (Finset.mem_univ u)
    _ = ∑ u, ∑ w, P w * I w u := Finset.sum_comm
    _ ≤ ∑ _ : X × Y i, 2 * exp (t*q^2-q*d) := by
      exact Finset.sum_le_sum fun u _ => count_tail (C i) θ u.1 u.2 d q hq h1
    _ = _ := by simp

end
end NoisyOWMPC.Consistency

end

section
namespace NoisyOWMPC.Consistency
open Classical Real Filter
open scoped Topology
noncomputable section

private theorem NoisyReleaseConsistencyRate_rounding_eventually (D : ℕ) (M : ℕ → ℕ) (hm : PolyBounded M) :
    ∃ n : ℕ, ∀ l ≥ n, (D : ℝ)*(M l : ℝ)^8 * 2^(-(l:ℤ)) ≤ 1/2 := by
  obtain ⟨c,hc⟩ := hm
  let e := c*8
  let K : ℝ := D * (3:ℝ)^e
  have H := (tendsto_const_nhds (x := K)).mul (tendsto_pow_const_div_const_pow_of_one_lt e (r := 2) (by norm_num))
  have H' : ∀ᶠ l : ℕ in atTop, K*((l:ℝ)^e / 2^l) < 1/2 :=
    H.eventually_lt_const (by simp)
  obtain ⟨n,hn⟩ := eventually_atTop.mp H'
  refine ⟨n+1,fun l hl => ?_⟩
  have hl' : 1 ≤ l := by omega
  have hl'' : l+2 ≤ 3*l := by omega
  have hp : M l ^ 8 ≤ (3*l)^e := by
    dsimp [e]; rw [pow_mul]
    gcongr
    exact (hc l).trans (Nat.pow_le_pow_left hl'' _)
  have hr : (M l:ℝ)^8 ≤ (3:ℝ)^e*(l:ℝ)^e := by exact_mod_cast (by simpa [mul_pow] using hp : M l ^ 8 ≤ 3^e*l^e)
  have Hn := (hn l (by omega)).le
  rw [zpow_neg, zpow_natCast]
  calc
    _ ≤ (D:ℝ)*((3:ℝ)^e*(l:ℝ)^e)*(2^l)⁻¹ := by gcongr
    _ = K*((l:ℝ)^e/2^l) := by dsimp [K]; ring
    _ ≤ _ := Hn

theorem check_rate {k : ℕ} {X : Type} [Fintype X] [Nonempty X]
    {Y : Fin k → Type} [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx) (i : Fin k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      ∀ θ : Fin (tRel X M lam) → X × Bool,
        (∑ w : Fin (tRel X M lam) → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
          (if ¬relCheck C apx i lam θ w then 1 else 0)) ≤ B / (M lam : ℝ)^4 := by
  let F : ℝ := Fintype.card X * Fintype.card (Y i)
  refine ⟨F*(2*120*16^5), by dsimp [F]; positivity, fun M hm => ?_⟩
  obtain ⟨n,hn⟩ := NoisyReleaseConsistencyRate_rounding_eventually (2*Fintype.card X) M hm.1.1
  refine ⟨n,fun lam hl θ => ?_⟩
  let t := tRel X M lam
  let m : ℝ := M lam
  let u := (t:ℝ) ^ ((1:ℝ)/20)
  have hm1 : 1 ≤ M lam := by obtain ⟨a,ha⟩ := (hm.2 lam).1; omega
  have hx := Fintype.card_pos (α := X)
  have ht : 1 ≤ t := by change 0 < 2 * Fintype.card X * M lam ^ 8; positivity
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 ≤ u := Real.one_le_rpow ht' (by norm_num)
  have pos : 0 < u := by linarith
  have h20 : u^20 = (t:ℝ) := by
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have h11 : u^11 = (t:ℝ)^((11:ℝ)/20) := by
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hceil : u^11 ≤ (aTol t : ℝ) := by rw [h11]; exact Nat.le_ceil _
  have small : (t:ℝ) * 2^(-(lam:ℤ)) ≤ 1/2 := by simpa [t,tRel] using hn lam hl
  have r := check_tail C apx hapx i lam θ (u^11/2) (1/(4*u^9)) (by positivity)
    (by apply (div_le_one (by positivity)).2; nlinarith [one_le_pow₀ hu (n := 9)])
    (by linarith [one_le_pow₀ hu (n := 11)])
  have ex : (t:ℝ)*(1/(4*u^9))^2 - 1/(4*u^9)*(u^11/2) = -(u^2/16) := by
    rw [← h20]; field_simp; ring
  have ep := Real.pow_div_factorial_le_exp (u^2/16) (show 0 ≤ u^2/16 by positivity) 5
  norm_num [Nat.factorial] at ep
  have invbound : exp (-(u^2/16)) * u^10 ≤ 120*16^5 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hm0 : 0 < m := by dsimp [m]; exact_mod_cast hm1
  have mt : m^8 ≤ (t:ℝ) := by
    dsimp [m,t,tRel]; push_cast
    have H : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast hx
    nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)*Fintype.card X-1 by linarith) (pow_nonneg (show 0 ≤ (M lam : ℝ) by positivity) 8)]
  have mu : m^4 ≤ u^10 := by
    have hsq : (m^4)^2 ≤ (u^10)^2 := by
      rw [← h20] at mt
      convert mt using 1 <;> ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  apply r.trans
  change F*(2*exp _) ≤ F*(2*120*16^5)/m^4
  rw [ex, le_div_iff₀ (pow_pos hm0 _)]
  have ha := (mul_le_mul_of_nonneg_left mu (exp_pos (-(u^2/16))).le).trans invbound
  have hf : 0 ≤ F := by dsimp [F]; positivity
  nlinarith [mul_nonneg hf (sub_nonneg.mpr ha)]
end
end NoisyOWMPC.Consistency

end

section

namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset ReleaseSymmetry
noncomputable section

theorem fragile_finite {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (lam : ℕ) {t m : ℕ} (hm : 0 < m) (θ : Fin t → X × Bool) (bal : RelBalanced m θ)
    (v : X × Bool) (hp : 0 < bitProb (C i) (β i) v) (hh : bitProb (C i) (β i) v ≤ 1/2)
    (B : ℝ) (check : (∑ w : Fin t → Y i, (∏ s,(C i).P (θ s).1 (w s)) *
      (if ¬relCheck C apx i lam θ w then 1 else 0)) ≤ B / (m:ℝ)^4) :
    (∑ w : Fin t → Y i, (∏ s,(C i).P (θ s).1 (w s)) *
      (if rowLabel C apx β i lam θ w = 2 then 1 else 0)) ≤
      (B + bMar t * Real.sqrt (1/bitProb (C i) (β i) v))/(m:ℝ)^4 := by
  let W (w : Fin t → Y i) := ∏ s,(C i).P (θ s).1 (w s)
  let F (w : Fin t → Y i) := if ¬relCheck C apx i lam θ w then (1:ℝ) else 0
  let I (a : ℕ) (w : Fin t → Y i) := if relScore (β i) θ w = -(a:ℤ) then (1:ℝ) else 0
  have non a w : 0 ≤ I a w := by unfold I; split <;> norm_num
  have cover (w : Fin t → Y i) :
      (if rowLabel C apx β i lam θ w = 2 then (1:ℝ) else 0) ≤ F w + ∑ a ∈ range (bMar t),I a w := by
    have nz := sum_nonneg (s:=range (bMar t)) (fun a _ => non a w)
    by_cases hf : ¬relCheck C apx i lam θ w
    · simp only [F,if_pos hf]; split <;> linarith
    simp only [F,if_neg hf,zero_add]
    by_cases lab : rowLabel C apx β i lam θ w = 2
    · rw [if_pos lab]
      have hs : relScore (β i) θ w < 0 ∧ -(bMar t:ℤ) < relScore (β i) θ w := by
        unfold rowLabel at lab
        split_ifs at lab <;> simp_all
      let a := (-relScore (β i) θ w).toNat
      have ea : (a:ℤ) = -relScore (β i) θ w := Int.toNat_of_nonneg (by omega)
      have mem : a ∈ range (bMar t) := mem_range.mpr (by omega)
      have one : I a w = 1 := if_pos (by omega)
      rw [← one]; exact single_le_sum (fun j _ => non j w) mem
    · simpa [lab] using nz
  calc
    _ ≤ ∑ w, W w * (F w + ∑ a ∈ range (bMar t),I a w) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (cover w) (prod_nonneg fun s _ => (C i).nonneg _ _)
    _ = (∑ w,W w * F w) + ∑ a ∈ range (bMar t), ∑ w,W w * I a w := by
      simp_rw [mul_add,mul_sum]; rw [sum_add_distrib,sum_comm (s:=univ) (t:=range (bMar t))]
    _ ≤ B/(m:ℝ)^4 + ∑ _a ∈ range (bMar t), Real.sqrt (1/bitProb (C i) (β i) v)/(m:ℝ)^4 :=
      add_le_add check (sum_le_sum fun a _ => score_atom (C i) (β i) v hp hh hm θ bal (-(a:ℤ)))
    _ = _ := by simp [nsmul_eq_mul]; ring

end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry
noncomputable section

/-- Honest fragile-label probability, uniform over balanced reference rows and with a constant
independent of the admissible growth function. -/
theorem fragile_rate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (hβ : NoisePreservingAt C i (β i)) (hapx : IsApx C apx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, AdmissibleM M → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      ∀ θ : Fin (tRel X M l) → X × Bool, RelBalanced (M l) θ →
        (∑ w : Fin (tRel X M l) → Y i, (∏ s,(C i).P (θ s).1 (w s)) *
          (if rowLabel C apx β i l θ w = 2 then 1 else 0)) ≤
          K * (M l : ℝ)^(-(4/5:ℝ)) := by
  obtain ⟨u,hu,hu'⟩ := hβ.1
  letI : Nonempty X := ⟨u⟩
  change 0 < bitProb (C i) (β i) (u,true) at hu
  change bitProb (C i) (β i) (u,true) < 1 at hu'
  obtain ⟨v,hp,hh⟩ : ∃ v : X × Bool, 0 < bitProb (C i) (β i) v ∧ bitProb (C i) (β i) v ≤ 1/2 := by
    by_cases h : bitProb (C i) (β i) (u,true) ≤ 1/2
    · exact ⟨(u,true),hu,h⟩
    · refine ⟨(u,false),?_,?_⟩ <;> rw [bitProb_flip] <;> linarith
  obtain ⟨B,hB,HB⟩ := Consistency.check_rate C apx hapx i
  let c : ℝ := (2 * (Fintype.card X:ℝ))^((2:ℝ)/5)
  let d := Real.sqrt (1/bitProb (C i) (β i) v)
  refine ⟨B+(c+1)*d,by dsimp [c,d]; positivity,?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := HB M hm
  refine ⟨n,?_⟩
  intro l hl θ bal
  have hm1 : 1 ≤ M l := (hm.2 l).1.elim fun a ha => by omega
  let m : ℝ := M l
  have m1 : 1 ≤ m := by dsimp [m]; exact_mod_cast hm1
  have mp : 0 < m := by linarith
  let x := m^((16:ℝ)/5)
  have hx : 1 ≤ x := Real.one_le_rpow m1 (by norm_num)
  have bt : (bMar (tRel X M l):ℝ) ≤ c*x + 1 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (tRel X M l:ℝ)^((2:ℝ)/5))).le.trans
    apply le_of_eq
    dsimp [tRel,c,x,m]; push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have h := fragile_finite C apx β i l hm1 θ bal v hp hh B (hn l hl θ)
  apply h.trans
  change (B+_ * d)/m^4 ≤ (B+(c+1)*d)*m^(-(4/5:ℝ))
  rw [div_le_iff₀ (pow_pos mp _),mul_assoc,← Real.rpow_natCast m 4,← Real.rpow_add mp]
  norm_num
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  change B + _ * d ≤ (B + (c+1)*d)*x
  nlinarith [mul_le_mul_of_nonneg_right bt hd,mul_nonneg hB (sub_nonneg.mpr hx),
    mul_nonneg hd (sub_nonneg.mpr hx)]
end
end NoisyOWMPC.ReleaseRecovery

end

section
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseRecovery
open ReleaseSymmetry
open Classical
noncomputable section

private theorem NoisyReleaseFragileCount_marginal {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (W : J → A → ℝ)
    (one : ∀ j, ∑ a, W j a=1) (j : J) (f : A → ℝ) :
    (∑ z : J → A, (∏ u, W u (z u))*f (z j)) = ∑ a, W j a*f a := by
  let g := fun u a => if u=j then f a else 1
  have pf (z : J → A) : ∏ u, g u (z u) = f (z j) := by simp [g]
  have ev (u) : (∑ a, W u a * g u a) = if u=j then ∑ a, W j a*f a else 1 := by
    by_cases h : u=j <;> simp [g,h,one]
  simp_rw [← pf,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun u a => W u a * g u a)]; simp [ev]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
variable (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ)

theorem honest_row_marginal (a : RelSec X M lam) (j : Fin (M lam))
    (f : (Fin (tRel X M lam) → Y i) → ℝ) :
    (∑ d, weight C apx β i M lam a d * f (rowOf d j)) =
    ∑ w, (∏ s, (C i).P ((a j).1 s).1 (w s)) * f w := by
  let T := Fin (tRel X M lam)
  let J := Fin (M lam)
  let W := fun (j : J) (w : T → Y i) => ∏ s, (C i).P ((a j).1 s).1 (w s)
  have norm (u) : ∑ w, W u w = 1 := by unfold W; rw [← Fintype.prod_sum]; simp [(C i).sum_one]
  let e : (J → T → Y i) ≃ (Fin (nRel X M lam) → Y i) :=
    (Equiv.curry J T (Y i)).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
  have bits (z : J → T → Y i) (q : J) (s : T) : e z (finProdFinEquiv (q,s))=z q s := by
    change z (finProdFinEquiv.symm (finProdFinEquiv (q,s))).1 _ = _
    simp
  have pw (z) : weight C apx β i M lam a (e z) = ∏ q, W q (z q) := by
    let P := fun s : Fin (nRel X M lam) => (C i).P ((releaseHalf C apx β M i).word lam a s) (e z s)
    calc
      _ = ∏ q : J × T, P (finProdFinEquiv q) := (Equiv.prod_comp finProdFinEquiv P).symm
      _ = _ := by
        rw [Fintype.prod_prod_type]; apply Finset.prod_congr rfl; intro q _
        apply Finset.prod_congr rfl; intro s _
        simp only [P,bits,releaseHalf,Equiv.symm_apply_apply]
  change (∑ d, weight C apx β i M lam a d * f (fun s => d (finProdFinEquiv (j,s)))) = ∑ w, W j w * f w
  rw [← Equiv.sum_comp e,← NoisyReleaseFragileCount_marginal W norm j f]
  simp only [pw,bits]

theorem many_fragile (a : RelSec X M lam) (g : ℕ) (hg : 0 < g) (p : ℝ)
    (row : ∀ j : Fin (M lam), (∑ w, (∏ s, (C i).P ((a j).1 s).1 (w s)) *
      (if rowLabel C apx β i lam (a j).1 w = 2 then 1 else 0)) ≤ p) :
    (∑ d, weight C apx β i M lam a d *
      (if g < (Finset.univ.filter fun j => rowLabel C apx β i lam (a j).1 (rowOf d j) = 2).card
       then 1 else 0)) ≤ (M lam : ℝ) * p / g := by
  let W := weight C apx β i M lam a
  let I (j : Fin (M lam)) (w : Fin (tRel X M lam) → Y i) :=
    if rowLabel C apx β i lam (a j).1 w = 2 then (1:ℝ) else 0
  have h (d : Fin (nRel X M lam) → Y i) :
      (if g < (Finset.univ.filter fun j => rowLabel C apx β i lam (a j).1 (rowOf d j) = 2).card
       then (1:ℝ) else 0) * g ≤ ∑ j, I j (rowOf d j) := by
    simp only [I,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    split <;> simp_all
    exact_mod_cast (by omega : g ≤ _)
  rw [le_div_iff₀ (by exact_mod_cast hg : (0:ℝ) < g),Finset.sum_mul]
  calc
    _ ≤ ∑ d, W d * ∑ j, I j (rowOf d j) := by
      apply Finset.sum_le_sum; intro d _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h d) (Finset.prod_nonneg fun s _ => (C i).nonneg _ _)
    _ = ∑ j, ∑ w, (∏ s,(C i).P ((a j).1 s).1 (w s))*I j w := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      exact honest_row_marginal C apx β i M lam a j (I j)
    _ ≤ ∑ _j : Fin (M lam), p := Finset.sum_le_sum fun j _ => row j
    _ = _ := by simp
end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry
noncomputable section

/-- Upper tail for the number of fragile rows conditional on any honest reference secret. -/
theorem fragile_count_rate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (hβ : NoisePreservingAt C i (β i)) (hapx : IsApx C apx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, AdmissibleM M → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      ∀ a : RelSec X M l,
        (∑ d, weight C apx β i M l a d *
          (if gPar (M l) < (Finset.univ.filter fun j => rowLabel C apx β i l (a j).1 (rowOf d j) = 2).card
           then 1 else 0)) ≤ K * (M l : ℝ)^(-(1/5:ℝ)) := by
  obtain ⟨K,hK,H⟩ := fragile_rate C apx β i hβ hapx
  refine ⟨K,hK,?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,?_⟩
  intro l hl a
  have hm1 : 1 ≤ M l := (hm.2 l).1.elim fun b hb => by omega
  have mp : 0 < (M l:ℝ) := by exact_mod_cast hm1
  have low : (M l:ℝ)^((2:ℝ)/5) ≤ gPar (M l) := Nat.le_ceil _
  have g : 0 < (gPar (M l):ℝ) := (Real.rpow_pos_of_pos mp _).trans_le low
  apply (many_fragile C apx β i M l a _ (by exact_mod_cast g) _ (fun j => hn l hl (a j).1 (a j).2)).trans
  rw [div_le_iff₀ g]
  apply le_trans _ (mul_le_mul_of_nonneg_left low (mul_nonneg hK (Real.rpow_nonneg mp.le _)))
  rw [mul_assoc,← Real.rpow_add mp]
  apply le_of_eq
  calc
    _ = K*((M l:ℝ)^((1:ℝ) + -(4/5:ℝ))) := by rw [Real.rpow_add mp,Real.rpow_one]; ring
    _ = _ := by norm_num
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ) (G : LayeredGraph (M l))

def labelCount (st : State X Y M l G) (a : Fin 3) := (univ.filter fun j => st.2.2.2.1 j = a).card

theorem margin_band (b : RelBase X Y M l G.h) (r : ℕ) :
    let st := relStOf C apx β M i l G.h b
    marginFail G st → r < labelCount M l G st 2 ∨
      (labelCount M l G st 0 ≤ M l / 2 ∧
       M l/2+1 < labelCount M l G st 0 + r + gPar (M l)) := by
  intro st hm
  by_cases many : r < labelCount M l G st 2
  · exact Or.inl many
  right
  have cover : nonReject G st ⊆ (univ.filter fun j => st.2.2.2.1 j = 0) ∪
      (univ.filter fun j => st.2.2.2.1 j = 2) := by
    intro j hj
    have hn := (mem_filter.mp hj).2
    simp only [mem_union,mem_filter,mem_univ,true_and]
    generalize he : st.2.2.2.1 j = a at *
    fin_cases a <;> simp_all
  have count : (nonReject G st).card ≤ labelCount M l G st 0 + labelCount M l G st 2 :=
    (card_le_card cover).trans (card_union_le _ _)
  refine ⟨?_,by have := hm.2; omega⟩
  have h := hm.1
  change relQ C apx β i M l b.1 (fun p => b.2.1 p i) = false at h
  simp only [relQ,decide_eq_false_iff_not,not_lt] at h
  have eq : labelCount M l G st 0 =
      (univ.filter fun j : Fin (M l) => relCheck C apx i l (b.1 j).1 (fun s => rowOf b.2.1 j s i) ∧
          0 ≤ relScore (β i) (b.1 j).1 (fun s => rowOf b.2.1 j s i)).card := by
    unfold labelCount
    congr 1; ext j
    simp only [mem_filter,mem_univ,true_and]
    change (rowLabel C apx β i l (b.1 j).1 (fun s => rowOf b.2.1 j s i) = 0) ↔ _
    unfold rowLabel; split_ifs <;> simp_all
  rw [eq]; unfold rowOf; omega
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
set_option synthInstance.maxSize 4096
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

/-- Events depending only on the reconstructed table of candidate rows can
be bounded directly under the original release sampler coins. -/
theorem seed_event (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i,X → Y i → Bool) (M : ℕ → ℕ) (i : Fin k) (Gr : (M ℓ G : ℕ) → LayeredGraph M)
    (lam : ℕ)
    (E : RelSt X Y M lam (gRel Gr M lam).h → Prop) :
    wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z => E z.1) =
      wprob (relBaseW C apx β M i lam (gRel Gr M lam).h) (fun b => E (relStOf C apx β M i lam (gRel Gr M lam).h b)) := by
  let G := gRel Gr M lam
  let W := relBaseW C apx β M i lam G.h
  let sample := fun st => wprob W (fun b => relStOf C apx β M i lam G.h b = st)
  unfold wprob
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ st, if E st then sample st else 0 := by
      apply Finset.sum_congr rfl; intro st _
      change (∑ _ : Fin G.κ → Bool, if E st then sample st*(1/2:ℝ)^G.κ else 0) = _
      by_cases h : E st
      · simp [h,nsmul_eq_mul,one_div,← mul_assoc,mul_comm,mul_left_comm]
      · simp [h]
    _ = ∑ st, ∑ b, if relStOf C apx β M i lam G.h b = st ∧ E st then W b else 0 := by
      apply Finset.sum_congr rfl; intro st _
      by_cases h : E st <;> simp [sample,wprob,h] <;> congr 1 <;> ext <;> simp
    _ = _ := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_eq_single (relStOf C apx β M i lam G.h b)]
      · simp [W,G]
      · intro st _ h; simp [Ne.symm h]
      · simp
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical
noncomputable section
set_option synthInstance.maxSize 4096
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (Gr : (m ℓ g : ℕ) → LayeredGraph m) (lam : ℕ)

def referenceMass (E : RelSt X Y M lam (gRel Gr M lam).h → Prop) : ℝ :=
  let h := (gRel Gr M lam).h
  wprob (relBaseW C apx β M i lam h) (fun b => E (relStOf C apx β M i lam h b))

theorem failure_mass {L : ℕ}
    (hg : (gRel Gr M lam).IsListRec (M lam * M lam^8) (gPar (M lam)) L) :
    wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z =>
          (releaseTest C apx β M i Gr).H lam z.1 = false ∧ ∃ w,
            (releaseTest C apx β M i Gr).test lam
              ((releaseTest C apx β M i Gr).recons lam z.1 z.2) w = true ∧
            z.2 ∉ (releaseTest C apx β M i Gr).recov lam z.1 w) ≤
      referenceMass C apx β M i Gr lam (marginFail (gRel Gr M lam)) +
      referenceMass C apx β M i Gr lam (overflow C apx β i (gRel Gr M lam)) := by
  unfold referenceMass
  rw [← seed_event,← seed_event]
  let G := gRel Gr M lam
  let W := relBaseW C apx β M i lam G.h
  let A := marginFail (X:=X) (Y:=Y) G
  let B := overflow C apx β i G
  let F (st : State X Y M lam G) (f : Fin G.κ → Bool) : Prop :=
    st.2.1 = false ∧ ∃ w, relQ C apx β i M lam (fun j => st.2.2.2.2 j (G.γ j f)) w = true ∧
       f ∉ relRec C apx β M i lam G st w
  have cover st f : F st f → A st ∨ B st := by
    rintro ⟨h,w,hp,hm⟩
    exact failure_cover C apx β i G hg st f h w hp hm
  unfold wprob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; rintro ⟨st,f⟩ _
  let p := wprob W (fun b => relStOf C apx β M i lam G.h b=st) * (1/2:ℝ)^G.κ
  have non (b) : 0 ≤ W b := by
    unfold W relBaseW
    apply mul_nonneg
    · apply mul_nonneg (by unfold unifW; positivity)
      exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (C _).nonneg _ _
    · apply Finset.prod_nonneg; intro j _; apply Finset.prod_nonneg; intro a _
      unfold presW; split <;> positivity
  have hp : 0 ≤ p := by
    apply mul_nonneg _ (by positivity); unfold wprob
    apply Finset.sum_nonneg; intro b _; split <;> first | apply non | exact le_rfl
  change (@ite ℝ (F st f) (propDecidable _) p 0) ≤ (@ite ℝ (A st) (propDecidable _) p 0) + (@ite ℝ (B st) (propDecidable _) p 0)
  specialize cover st f
  split_ifs <;> grind

end
/-- The release recovery target follows from the two explicit reference-experiment tails. -/
theorem construction_of_reference_tails {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i))
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hGr : IsA8Family Gr 8 (2 / 5))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (tails : ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      referenceMass C apx β M i Gr lam (marginFail (gRel Gr M lam)) +
      referenceMass C apx β M i Gr lam (overflow C apx β i (gRel Gr M lam)) ≤
       K * (M lam : ℝ) ^ (-(1 / 10 : ℝ))) :
    ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z =>
          (releaseTest C apx β M i Gr).H lam z.1 = false ∧ ∃ w,
            (releaseTest C apx β M i Gr).test lam
              ((releaseTest C apx β M i Gr).recons lam z.1 z.2) w = true ∧
            z.2 ∉ (releaseTest C apx β M i Gr).recov lam z.1 w) ≤
        K * (M lam : ℝ) ^ (-(1 / 10 : ℝ)) := by
  obtain ⟨K,hK⟩ := tails
  refine ⟨K,?_⟩
  intro M hM
  obtain ⟨a,ha⟩ := graph_ready Gr hGr M hM
  obtain ⟨b,hb⟩ := hK M hM
  refine ⟨max a b,?_⟩
  intro lam hl
  obtain ⟨L,hL⟩ := ha lam ((le_max_left _ _).trans hl)
  exact (failure_mass C apx β M i Gr lam hL).trans (hb lam ((le_max_right _ _).trans hl))
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k n : ℕ} {X : Type} {Y : Fin k → Type} [∀ j,Fintype (Y j)] {i : Fin k}

def splitOutputs (i : Fin k) (Y : Fin k → Type) : (∀ j, Y j) ≃ Y i × ZOut Y i where
  toFun w := (w i,fun j => w j)
  invFun v j := if h : j=i then h.symm ▸ v.1 else v.2 ⟨j,by simpa using h⟩
  left_inv w := by
    funext j; by_cases h : j=i
    · subst j; simp
    · simp [h]
  right_inv v := by
    apply Prod.ext
    · simp
    · funext j; simp [(Finset.mem_erase.mp j.property).1]

theorem joint_factor (C : ∀ j, DMC X (Y j)) (a : X) (w : ∀ j, Y j) :
    jointP C a w = (C i).P a (w i) * otherP C i a (fun j => w j) := by
  unfold jointP otherP
  rw [← Finset.prod_subtype (Finset.univ.erase i) (fun _ => Iff.rfl) (fun j => (C j).P a (w j))]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem observer_marginal (C : ∀ j, DMC X (Y j)) (x : Fin n → X) (F : (Fin n → ZOut Y i) → ℝ) :
    (∑ d : Fin n → ∀ j,Y j, (∏ s, jointP C (x s) (d s)) * F (fun s j => d s j)) =
      ∑ z, (∏ s, otherP C i (x s) (z s)) * F z := by
  let e := (Equiv.piCongrRight (fun _ : Fin n => splitOutputs i Y)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  have fac (d : Fin n → ∀ j,Y j) : (∏ s,jointP C (x s) (d s)) =
      (∏ s,(C i).P (x s) ((e d).1 s)) * ∏ s, otherP C i (x s) ((e d).2 s) := by
    simp_rw [joint_factor (i:=i)]; rw [Finset.prod_mul_distrib]; rfl
  simp_rw [fac]
  let f := (fun v : (Fin n → Y i) × (Fin n → ZOut Y i) =>
    (∏ s,(C i).P (x s) (v.1 s))*(∏ s,otherP C i (x s) (v.2 s))*F v.2)
  change (∑ d, f (e d)) = _
  rw [Equiv.sum_comp e f,Fintype.sum_prod_type,Finset.sum_comm]; dsimp only [f]
  apply Finset.sum_congr rfl; intro z _
  rw [← Finset.sum_mul,← Finset.sum_mul,← Fintype.prod_sum (fun s a => (C i).P (x s) a)]
  simp [DMC.sum_one]
end
end NoisyOWMPC.AccessGap

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry AccessGap
noncomputable section
set_option synthInstance.maxSize 4096
private theorem permutations_sum  {m t h : ℕ} {Z : Type} (z : Fin (m*t) → Z) :
    ∑ v : Fin m → Fin h → Equiv.Perm (Fin t), (∏ j, ∏ a, presW (rowOf z j) (v j a))=1 := by
  have one (j : Fin m) : ∑ e : Equiv.Perm (Fin t), presW (rowOf z j) e = 1 := by
    have non : (Finset.univ.filter (PresSets (rowOf z j))).Nonempty :=
      ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
    simp [presW,← Finset.sum_filter,(Finset.card_pos.mpr non).ne']
  rw [← Fintype.prod_sum (fun j (v : Fin h → Equiv.Perm (Fin t)) => ∏ l, presW (rowOf z j) (v l))]
  have inner (j : Fin m) : (∑ v : Fin h → Equiv.Perm (Fin t), ∏ l, presW (rowOf z j) (v l)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin h) e => presW (rowOf z j) e)]; simp [one]
  simp [inner]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
private theorem receiver_marginal {n : ℕ} (C : ∀ i,DMC X (Y i)) (i : Fin k) (x : Fin n → X)
    (F : (Fin n → Y i) → ℝ) :
    (∑ d : Fin n → ∀ j,Y j, (∏ s,jointP C (x s) (d s))*F (fun s => d s i)) =
      ∑ w, (∏ s,(C i).P (x s) (w s))*F w := by
  let e := (Equiv.piCongrRight (fun _ : Fin n => splitOutputs i Y)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  let f := fun v : (Fin n → Y i) × (Fin n → ZOut Y i) =>
    ((∏ s,(C i).P (x s) (v.1 s))*(∏ s,otherP C i (x s) (v.2 s)))*F v.1
  have fac (d : Fin n → ∀ j,Y j) : (∏ s,jointP C (x s) (d s)) =
      (∏ s,(C i).P (x s) ((e d).1 s)) * ∏ s, otherP C i (x s) ((e d).2 s) := by
    simp_rw [joint_factor (i:=i)]; rw [Finset.prod_mul_distrib]; rfl
  simp_rw [fac]
  change (∑ d, f (e d)) = _
  rw [Equiv.sum_comp e f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y _
  have norm : ∑ z : Fin n → ZOut Y i, (∏ s,otherP C i (x s) (z s)) = 1 := by
    rw [← Fintype.prod_sum (fun s a => otherP C i (x s) a)]
    have one (a : X) : ∑ z, otherP C i a z=1 := by unfold otherP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
    simp [one]
  dsimp only [f]; rw [← Finset.sum_mul,← Finset.mul_sum,norm,mul_one]

theorem reference_law (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (M : ℕ → ℕ) (l h : ℕ) (F : RelSec X M l → (Fin (nRel X M l) → Y i) → ℝ) :
    (∑ b : RelBase X Y M l h,relBaseW C apx β M i l h b * F b.1 (fun s => b.2.1 s i)) =
    ∑ θ,unifW _ θ * ∑ w,weight C apx β i M l θ w * F θ w := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro θ _
  rw [Fintype.sum_prod_type]
  let x := (releaseHalf C apx β M i).word l θ
  change _ = unifW _ θ * ∑ w,(∏ s,(C i).P (x s) (w s))*F θ w
  rw [← receiver_marginal C i x,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  let u := unifW _ θ
  let J := ∏ s,jointP C (x s) (d s)
  let R := F θ (fun s => d s i)
  let V := Fin (M l) → Fin h → Equiv.Perm (Fin (tRel X M l))
  let P (v : V) := ∏ j,∏ a,presW (rowOf d j) (v j a)
  change (∑ v : V, (u*J * P v)*R) = u*(J*R)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have norm : ∑ v : V,P v=1 := by convert! permutations_sum (h:=h) d using 1 <;> congr!
  rw [norm,mul_one,mul_assoc]
end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry
noncomputable section

/-- Upper tail for the number of fragile rows under the published reference sampler. -/
theorem reference_fragile_rate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (hβ : NoisePreservingAt C i (β i)) (hapx : IsApx C apx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, AdmissibleM M → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      ∀ Gr : (m ℓ g : ℕ) → LayeredGraph m, referenceMass C apx β M i Gr l
        (fun st => gPar (M l) < labelCount M l (gRel Gr M l) st 2) ≤ K*(M l:ℝ)^(-(1/5:ℝ)) := by
  obtain ⟨K,hK,H⟩ := fragile_count_rate C apx β i hβ hapx
  refine ⟨K,hK,?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,?_⟩
  intro l hl Gr
  let h := (gRel Gr M l).h
  let E (a : RelSec X M l) (w : Fin (nRel X M l) → Y i) : Prop :=
    gPar (M l) < (Finset.univ.filter fun j => rowLabel C apx β i l (a j).1 (rowOf w j) = 2).card
  let F (a : RelSec X M l) (w : Fin (nRel X M l) → Y i) := if E a w then (1:ℝ) else 0
  let B := K*(M l:ℝ)^(-(1/5:ℝ))
  have mass : referenceMass C apx β M i Gr l (fun st => gPar (M l) < labelCount M l (gRel Gr M l) st 2) =
      ∑ b : RelBase X Y M l h, relBaseW C apx β M i l h b * F b.1 (fun s => b.2.1 s i) := by
    unfold referenceMass wprob
    apply Finset.sum_congr rfl; intro b _
    have eq : (gPar (M l) < labelCount M l (gRel Gr M l) (relStOf C apx β M i l h b) 2) ↔
        E b.1 (fun s => b.2.1 s i) := by unfold E labelCount; rfl
    by_cases he : E b.1 (fun s => b.2.1 s i)
    · simp [h,F,he,eq.mpr he]
    · simp [h,F,he,mt eq.mp he]
  rw [mass, reference_law]
  calc
    _ ≤ ∑ a : RelSec X M l,unifW _ a * B := by
      apply Finset.sum_le_sum; intro a _
      apply mul_le_mul_of_nonneg_left _ (by unfold unifW; positivity)
      convert! hn l hl a using 1 <;> congr!
    _ ≤ B := by
      rw [← Finset.sum_mul]
      by_cases h0 : Fintype.card (RelSec X M l) = 0
      · simp [unifW,h0,B]; positivity
      · have hc : (Fintype.card (RelSec X M l):ℝ) ≠ 0 := by exact_mod_cast h0
        simp only [unifW,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ hc,one_mul,le_refl]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.SelectorRecovery
open Polynomial Finset NoisyOWMPC.ReleaseSymmetry
noncomputable section

/-- Sum of coefficients for strictly fewer than k winning rows. -/
def below (P : ℝ[X]) (k : ℕ) : ℝ := ∑ i ∈ range k, P.coeff i

private theorem step (P : ℝ[X]) (p : ℝ) (k : ℕ) :
    below (P * bernPoly p) (k+1) = below P (k+1) - p * P.coeff k := by
  have h : P * bernPoly p = (P*X)*C p + P*C (1-p) := by unfold bernPoly; ring
  have hs : below (P*X) (k+1) = below P k := by
    unfold below
    rw [sum_range_succ', coeff_mul_X_zero]
    simp
  unfold below at hs ⊢
  rw [h]
  simp only [coeff_add,coeff_mul_C,sum_add_distrib,← sum_mul,hs]
  rw [sum_range_succ]
  ring

private theorem smooth_pow (P : ℝ[X]) (p B : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ B) (h : ∀ j, P.coeff j ≤ B) (n j : ℕ) :
    (P * bernPoly p ^ n).coeff j ≤ B := by
  induction n generalizing j with
  | zero => simpa using h j
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact bern_smooth _ B hb ih p hp hp' j

private theorem atom {p B : ℝ} {m n : ℕ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/2)
    (h : m ≤ 2*(n+1)) (hb : 0 ≤ B) (scale : 8 ≤ (m:ℝ)*B^2) (j : ℕ) :
    (bernPoly p ^ n).coeff j ≤ B := by
  have a := bern_coeff_sq p (by linarith) hp' n j
  have hn : (m:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast h
  have weight : (m:ℝ) ≤ 4*(((n:ℝ)+1)*(2*p)) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sub_nonneg.mpr hp)]
  have sq : ((bernPoly p ^ n).coeff j)^2 * m ≤ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left weight (sq_nonneg ((bernPoly p ^ n).coeff j))]
  have hm : (0:ℝ) < m := by by_contra! z; nlinarith [mul_nonpos_of_nonpos_of_nonneg z (sq_nonneg B)]
  have cmp : ((bernPoly p ^ n).coeff j)^2 ≤ B^2 := by
    apply le_of_mul_le_mul_right _ hm
    linarith [mul_comm (m:ℝ) (B^2)]
  nlinarith

/-- Replacing all fair row votes by strong row votes costs at most m(1/2-p)B
in any lower tail, if B is at least sqrt(8/m). -/
theorem strong_vote_shift {p B : ℝ} {m : ℕ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/2)
    (hb : 0 ≤ B) (scale : 8 ≤ (m:ℝ)*B^2) (k : ℕ) :
    below (bernPoly p ^ m) (k+1) - below (bernPoly (1/2) ^ m) (k+1) ≤
      m*(1/2-p)*B := by
  let F (a b : ℕ) := below (bernPoly p ^ a * bernPoly (1/2) ^ b) (k+1)
  have all (a b : ℕ) (sum : a+b=m) : F a b - F 0 m ≤ a*(1/2-p)*B := by
    induction a generalizing b with
    | zero => subst m; simp [F]
    | succ a ih =>
      let P := bernPoly p ^ a * bernPoly (1/2) ^ b
      have bound : P.coeff k ≤ B := by
        by_cases h : b ≤ a
        · exact smooth_pow _ _ _ (by norm_num) (by norm_num) hb
            (atom hp hp' (by omega) hb scale) b k
        · dsimp [P]; rw [mul_comm]
          exact smooth_pow _ _ _ (by linarith) (by linarith) hb
            (atom (by norm_num) (by norm_num) (by omega) hb scale) a k
      have eq : F (a+1) b - F a (b+1) = (1/2-p)*P.coeff k := by
        dsimp [F]
        rw [pow_succ,pow_succ (bernPoly (1/2)) b,
          show bernPoly p ^ a * bernPoly p * bernPoly (1/2)^b=P*bernPoly p by dsimp [P];ring,
          ← mul_assoc,step,step]
        dsimp [P]; ring
      have prev := ih (b+1) (by omega)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hp')]
  simpa [F] using all m 0 (by omega)

/-- Widening the cutoff by d costs at most dB in the strong-row law. -/
theorem selector_vote_tail {p B : ℝ} {m : ℕ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/2)
    (hb : 0 ≤ B) (scale : 8 ≤ (m:ℝ)*B^2) (k d : ℕ) :
    below (bernPoly p ^ m) (k+1+d) - below (bernPoly (1/2) ^ m) (k+1) ≤
      (m*(1/2-p)+d)*B := by
  induction d with
  | zero => simpa using strong_vote_shift hp hp' hb scale k
  | succ d ih =>
    have h := atom hp hp' (by omega : m ≤ 2*(m+1)) hb scale (k+1+d)
    unfold below at ih ⊢
    rw [← Nat.add_assoc (k+1) d 1, sum_range_succ (n:=k+1+d)]
    push_cast
    linarith

end
end NoisyOWMPC.SelectorRecovery

end

section
namespace NoisyOWMPC

open Classical in
/-- The event of Lemma 5.21 for a table `T`, a seed `ξ` and an honest set `V`: simultaneously for
every `U ⊆ V` with `|V ∖ U| ≤ W`, `b_S(U) ≠ b_S(V) ⟹ ξ ∈ Rec_sel(T, V, U)`, with
`S = Recons_sel(T, ξ)` (Ishai, Lu, Zafar, STOC 2027 submission (manuscript sha256 3a9569fa…),
Lemma 5.21, p.29). -/
def selGood (N : ℕ → ℕ) (Gr : (M ℓ G : ℕ) → LayeredGraph M) (γsel : ℚ) (lam : ℕ)
    (T : (selectorTest N Gr γsel).St lam) (ξ : Fin ((selectorTest N Gr γsel).κ lam) → Bool)
    (V : Finset (Fin (N lam))) : Prop :=
  ∀ U ⊆ V, (V \ U).card ≤ wSel (N lam) →
    (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam T ξ) U ≠
      (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam T ξ) V →
    ξ ∈ (selectorTest N Gr γsel).recov lam T V U

end NoisyOWMPC

end

section
namespace NoisyOWMPC.SelectorRecovery
open Finset Classical Polynomial NoisyOWMPC.ReleaseSymmetry
noncomputable section

/-- Count successful independent trials by extracting a coefficient of the
product of their probability generating polynomials. -/
theorem iid_atom {A : Type} [Fintype A] (w : A → ℝ) (hw : ∑ a,w a=1)
    (P : A → Prop) (m k : ℕ) :
    wprob (fun f : Fin m → A => ∏ i,w (f i)) (fun f => (univ.filter (fun i => P (f i))).card=k) =
      (bernPoly (wprob w P)^m).coeff k := by
  let v (a : A) : ℕ := if P a then 1 else 0
  have pgf : (∑ a,C (w a)*(X:ℝ[X])^v a) = bernPoly (wprob w P) := by
    have e (a : A) : C (w a)*(X:ℝ[X])^v a =
        C (if P a then w a else 0)*X + C (w a-(if P a then w a else 0)) := by
      by_cases h : P a <;> simp [h,v]
    simp_rw [e]
    rw [sum_add_distrib,← sum_mul,← map_sum,← map_sum,sum_sub_distrib,hw]
    rfl
  rw [← pgf, show (∑ a,C (w a)*(X:ℝ[X])^v a)^m =
    ∏ _ : Fin m, ∑ a,C (w a)*(X:ℝ[X])^v a by simp, Fintype.prod_sum,finsetSum_coeff]
  unfold wprob
  apply sum_congr rfl; intro f _
  rw [prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,coeff_C_mul,coeff_X_pow]
  simp only [card_filter]
  change (if (∑ i,v (f i)) = k then _ else _) = _
  by_cases eq : (∑ i,v (f i))=k
  · simp [eq]
  · simp [eq,Ne.symm eq]

theorem iid_below {A : Type} [Fintype A] (w : A → ℝ) (hw : ∑ a,w a=1)
    (P : A → Prop) (m k : ℕ) :
    wprob (fun f : Fin m → A => ∏ i,w (f i)) (fun f => (univ.filter (fun i => P (f i))).card<k) =
      below (bernPoly (wprob w P)^m) k := by
  unfold below
  simp_rw [← iid_atom w hw P m]
  unfold wprob
  rw [sum_comm]
  apply sum_congr rfl; intro f _
  simp [sum_ite_eq, eq_comm]

end
end NoisyOWMPC.SelectorRecovery

end

section
namespace NoisyOWMPC.SelectorRecovery
open Finset Classical NoisyOWMPC.ReleaseSymmetry
noncomputable section

def rowCount {t : ℕ} (f : Fin t → Bool) := (univ.filter fun i => f i=true).card

theorem uniform_total' (A : Type) [Fintype A] [Nonempty A] : ∑ a,unifW A a=1 := by
  simp [unifW,nsmul_eq_mul,Fintype.card_ne_zero]

theorem uniform_function {A : Type} [Fintype A] (m : ℕ) :
    unifW (Fin m → A) = fun f => ∏ i,unifW A (f i) := by
  funext f; simp [unifW,one_div,inv_pow]

theorem prob_compl' {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    wprob (unifW A) P + wprob (unifW A) (fun x => ¬ P x) = 1 := by
  rw [← uniform_total' A]; unfold wprob; rw [← sum_add_distrib]
  apply sum_congr rfl; intro a _; by_cases h : P a <;> simp [h]

theorem row_below (t k : ℕ) :
    wprob (unifW (Fin t → Bool)) (fun f => rowCount f < k) = below (bernPoly (1/2)^t) k := by
  rw [uniform_function]
  have fair : wprob (unifW Bool) (fun b => b=true) = 1/2 := by
    simp [wprob,unifW,Fintype.sum_bool]
  rw [← fair]
  apply Eq.trans _ (iid_below _ (uniform_total' Bool) (fun b => b=true) t k)
  unfold rowCount
  congr!

private theorem fair_majority (t : ℕ) (odd : Odd t) :
    wprob (unifW (Fin t → Bool)) (fun f => t/2 < rowCount f) = 1/2 := by
  let flip : Equiv.Perm (Fin t → Bool) :=
    ⟨fun f i => !(f i),fun f i => !(f i),fun f => by simp,fun f => by simp⟩
  have split (f : Fin t → Bool) : rowCount f + rowCount (flip f) = t := by
    simpa [rowCount,flip,Bool.not_eq_true'] using
      (univ : Finset (Fin t)).card_filter_add_card_filter_not (fun i => f i=true)
  let P := fun f : Fin t → Bool => t/2 < rowCount f
  have sym : wprob (unifW _) P = wprob (unifW _) (fun f => ¬P f) := by
    unfold wprob
    rw [← Equiv.sum_comp flip]
    apply sum_congr rfl; intro f _
    have hh : P (flip f) ↔ ¬P f := by
      dsimp [P]; have := split f; obtain ⟨r,he⟩ := odd; omega
    by_cases h : P f <;> simp [hh,h,unifW]
  have tot := prob_compl' P
  change wprob _ P = _
  linarith

theorem row_parameters (t τ : ℕ) (odd : Odd t) :
    let p := wprob (unifW (Fin t → Bool)) (fun f => t/2+τ < rowCount f)
    wprob (unifW (Fin t → Bool)) (fun f => t/2 < rowCount f) = 1/2 ∧
      p ≤ 1/2 ∧ 1/2-p = below (bernPoly (1/2)^t) (t/2+1+τ) - below (bernPoly (1/2)^t) (t/2+1) := by
  dsimp only
  have maj := fair_majority t odd
  refine ⟨maj,?_,?_⟩
  · rw [←maj]; unfold wprob
    apply sum_le_sum; intro f _
    by_cases h : t/2+τ<rowCount f
    · simp [h,show t/2<rowCount f by omega]
    · simp only [if_neg h]; split <;> simp [unifW]
  · have eq (a b : ℕ) (hh : b=a+1) : wprob (unifW (Fin t→Bool)) (fun f => a<rowCount f) +
        below (bernPoly (1/2)^t) b = 1 := by
      rw [← row_below]
      have pred : (fun f : Fin t → Bool => rowCount f < b) = (fun f => ¬ a < rowCount f) := by
        funext f; apply propext; omega
      rw [pred]; exact prob_compl' _
    have e := eq (t/2+τ) (t/2+1+τ) (by omega)
    have e' := eq (t/2) (t/2+1) rfl
    linarith
end
end NoisyOWMPC.SelectorRecovery

end

section
namespace NoisyOWMPC.SelectorRecovery
open Real Filter Asymptotics
noncomputable section

abbrev Growth (f : ℕ → ℝ) (a : ℝ) := f =Θ[atTop] fun n : ℕ => (n:ℝ)^a

theorem growth_mul {f g : ℕ → ℝ} {a b c : ℝ} (hf : Growth f a) (hg : Growth g b)
    (h : a+b=c) : Growth (fun n => f n*g n) c := by
  subst c; apply (hf.mul hg).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (Real.rpow_add (by exact_mod_cast (by omega : 0<n)) _ _).symm

theorem growth_div {f g : ℕ → ℝ} {a b c : ℝ} (hf : Growth f a) (hg : Growth g b)
    (h : a-b=c) : Growth (fun n => f n/g n) c := by
  subst c; apply (hf.div hg).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (Real.rpow_sub (by exact_mod_cast (by omega : 0<n)) _ _).symm

theorem growth_rpow {f : ℕ → ℝ} {a b c : ℝ} (hf : Growth f a) (nn : ∀ n, 0 ≤ f n)
    (hb : 0 ≤ b) (h : a*b=c) : Growth (fun n => (f n)^b) c := by
  have A := hf.1.rpow hb (Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg n) a)
  have B := hf.2.rpow hb (Eventually.of_forall nn)
  subst c; constructor
  · simpa only [← Real.rpow_mul (Nat.cast_nonneg _)] using A
  · simpa only [← Real.rpow_mul (Nat.cast_nonneg _)] using B

theorem growth_tendsto {f : ℕ → ℝ} {a : ℝ} (hf : Growth f a) (nn : ∀ n, 0 ≤ f n)
    (ha : 0<a) : Tendsto f atTop atTop := by
  have h := hf.tendsto_norm_atTop_iff.mpr (by
    simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop))
  simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (nn _)] using h

private theorem rounded {f : ℕ → ℝ} {a : ℝ} (hf : Growth f a) (nn : ∀ n, 0 ≤ f n) (ha : 0<a) :
    Growth (fun n => (⌊f n⌋₊:ℝ)) a ∧ Growth (fun n => (⌈f n⌉₊:ℝ)) a := by
  have h := growth_tendsto hf nn ha
  exact ⟨(isEquivalent_nat_floor.comp_tendsto h).isTheta.trans hf,
         (isEquivalent_nat_ceil.comp_tendsto h).isTheta.trans hf⟩

theorem rows_growth : Growth (fun n => (mSel n:ℝ)) (26/100) := by
  have ev := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<26/100)).comp tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)^(26/100:ℝ)) atTop atTop).eventually_ge_atTop 4
  suffices U : ∀ᶠ n : ℕ in atTop, (mSel n:ℝ) ≤ (n:ℝ)^(26/100:ℝ) ∧ (n:ℝ)^(26/100:ℝ) ≤ 4*mSel n by
    constructor
    · apply IsBigO.of_bound 1; filter_upwards [U] with n h
      simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h.1
    · apply IsBigO.of_bound 4; filter_upwards [U] with n h
      simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h.2
  filter_upwards [ev,eventually_ge_atTop (1:ℕ)] with n hn hn'
  let a := (26/100:ℝ)*Real.logb 2 n
  have eq : (n:ℝ)^(26/100:ℝ) = (2:ℝ)^a := by
    dsimp [a]; rw [mul_comm (26/100:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 0<n))]
  have aq : 0 ≤ a := mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn'))
  have q := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.floor_le aq)
  have r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.lt_floor_add_one a).le
  rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one] at r
  have eq' : (q0 n:ℝ) = (2:ℝ)^⌊a⌋₊ := by simp [q0,a]
  have qq : 0 < q0 n := by unfold q0; positivity
  have mq : (mSel n:ℝ)+1 = q0 n := by exact_mod_cast (show mSel n+1=q0 n by unfold mSel; omega)
  rw [Real.rpow_natCast,← eq',← eq] at q
  rw [← eq',← eq] at r
  change 4 ≤ (n:ℝ)^(26/100:ℝ) at hn
  constructor <;> linarith

theorem subset_growth : Growth (fun n => (tSel n:ℝ)) (36/100) := by
  have ev := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<36/100)).comp tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)^(36/100:ℝ)) atTop atTop).eventually_ge_atTop 4
  have bounds : ∀ᶠ n : ℕ in atTop, (tSel n:ℝ) ≤ 2*(n:ℝ)^(36/100:ℝ) ∧ (n:ℝ)^(36/100:ℝ) ≤ 2*tSel n := by
    filter_upwards [ev] with n hn
    let x := (n:ℝ)^(36/100:ℝ)
    change 4 ≤ x at hn
    have l := Nat.floor_le (by linarith : 0 ≤ (x-1)/2)
    have u := Nat.lt_floor_add_one ((x-1)/2)
    dsimp only [tSel]; split <;> push_cast <;> dsimp [x] at * <;> constructor <;> linarith
  constructor <;> apply IsBigO.of_bound 2 <;> filter_upwards [bounds] with n h
  · simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h.1
  · simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h.2

theorem agreement_growth : Growth (fun n => (gSel n:ℝ)) (117/1000) :=
  (rounded (growth_rpow rows_growth (by intro; positivity) (by norm_num : (0:ℝ)≤45/100) (by norm_num))
    (by intro; positivity) (by norm_num)).2

theorem threshold_growth (γ : ℚ) (hg : 0<γ) : Growth (fun n => (tauSel γ n:ℝ)) (37/1000) := by
  have root : Growth (fun n => Real.sqrt (tSel n)) (18/100) := by
    simpa only [Real.sqrt_eq_rpow] using growth_rpow subset_growth (by intro; positivity)
      (by norm_num : 0≤1/(2:ℝ)) (by norm_num : (36/100:ℝ)*(1/2)=18/100)
  have A := growth_mul (IsTheta.const_mul_left (by exact_mod_cast hg.ne' : (γ:ℝ)≠0) agreement_growth) root rfl
  exact (rounded (growth_div A rows_growth (by norm_num)) (by intro; positivity) (by norm_num)).2

theorem segment_growth : Growth (fun n => (Nbar n:ℝ)) (74/100) := by
  have lin : Growth (fun n : ℕ => (n:ℝ)) 1 := by simpa only [Growth,Real.rpow_one] using (isTheta_rfl (f:=fun n : ℕ => (n:ℝ)) (l:=atTop))
  simpa only [Nat.floor_div_eq_div,Nbar] using
    (rounded (growth_div lin rows_growth (by norm_num : (1:ℝ)-26/100=74/100)) (by intro; positivity) (by norm_num)).1

theorem budget_growth : Growth (fun n => (wSel n:ℝ)) (51/100) := by
  have h := (rounded (isTheta_rfl (f:=fun n : ℕ => (n:ℝ)^((51:ℝ)/100))) (by intro; positivity) (by norm_num)).1
  simpa only [wSel,rN,Nat.cast_mul,Nat.cast_ofNat] using IsTheta.const_mul_left (by norm_num : (3:ℝ)≠0) h

theorem local_budget_growth : Growth (fun n => ((wSel n / gSel n : ℕ):ℝ)) (393/1000) := by
  simpa only [Nat.floor_div_eq_div] using
    (rounded (growth_div budget_growth agreement_growth (by norm_num : (51/100:ℝ)-117/1000=393/1000))
      (by intro; positivity) (by norm_num)).1

end
end NoisyOWMPC.SelectorRecovery

end

section
namespace NoisyOWMPC.SelectorRecovery
open Real Asymptotics Filter NoisyOWMPC.ReleaseSymmetry Finset Polynomial
noncomputable section

/-- The fair inner binomial puts at most 2d/sqrt(t) mass in any band of
d consecutive counts. -/
theorem inner_band_bound {t : ℕ} (ht : 0<t) (k d : ℕ) :
    below (bernPoly (1/2)^t) (k+d) - below (bernPoly (1/2)^t) k ≤ 2*d/Real.sqrt t := by
  have hr : (0:ℝ) < t := by exact_mod_cast ht
  have hs := Real.sqrt_pos.mpr hr
  have sq := Real.sq_sqrt hr.le
  have atom (j : ℕ) : (bernPoly (1/2)^t).coeff j ≤ 2/Real.sqrt t := by
    have a := bern_coeff_sq (1/2) (by norm_num) le_rfl t j
    rw [le_div_iff₀ hs]
    by_contra! bad
    have big := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) bad
    nlinarith [show ((bernPoly (1/2)^t).coeff j * Real.sqrt t)^2 =
      ((bernPoly (1/2)^t).coeff j)^2*t by rw [mul_pow,sq], sq_nonneg ((bernPoly (1/2)^t).coeff j)]
  induction d with
  | zero => simp
  | succ d ih =>
    unfold below at ih ⊢
    rw [← Nat.add_assoc, sum_range_succ]; push_cast
    linarith [atom (k+d),show 2*((d:ℝ)+1)/Real.sqrt t=2*d/Real.sqrt t+2/Real.sqrt t by ring]

/-- Uniform in the binomial success parameter p and in the cutoff k. -/
theorem vote_decay (γ : ℚ) (hg : 0<γ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ (p : ℝ), p ≤ 1/2 → 1/2-p ≤ 2*(tauSel γ n:ℝ)/Real.sqrt (tSel n) →
      ∀ k : ℕ, below (bernPoly p ^ mSel n) (k+1+(2*gSel n-1)) -
        below (bernPoly (1/2) ^ mSel n) (k+1) ≤ C*(n:ℝ)^(-(13/1000:ℝ)) := by
  have roots {f : ℕ → ℕ} {a c : ℝ} (H : Growth (fun n => (f n:ℝ)) a) (h : a*(1/2)=c) :
      Growth (fun n => Real.sqrt (f n)) c := by
    simpa only [Real.sqrt_eq_rpow] using growth_rpow H (fun _ => Nat.cast_nonneg _) (by norm_num) h
  have M := roots rows_growth (by norm_num : (26/100:ℝ)*(1/2)=13/100)
  have T := roots subset_growth (by norm_num : (36/100:ℝ)*(1/2)=18/100)
  let b := fun n => 2*(tauSel γ n:ℝ)/Real.sqrt (tSel n)
  have B : Growth b (-(143/1000)) := growth_div (IsTheta.const_mul_left (by norm_num : (2:ℝ)≠0) (threshold_growth γ hg)) T (by norm_num)
  have bz : Tendsto b atTop (nhds 0) := B.tendsto_zero_iff.mpr
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<143/1000)).comp tendsto_natCast_atTop_atTop)
  have first := growth_div (growth_mul rows_growth B rfl) M (by norm_num :
    (26/100:ℝ)+ -(143/1000)-13/100= -(13/1000))
  have second := growth_div agreement_growth M (by norm_num : (117/1000:ℝ)-13/100= -(13/1000))
  obtain ⟨C,hC⟩ := isBigO_iff.mp first.1
  obtain ⟨D,hD⟩ := isBigO_iff.mp second.1
  refine ⟨3*C+6*D,?_⟩
  filter_upwards [hC,hD,bz.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    (growth_tendsto rows_growth (fun n => Nat.cast_nonneg _) (by norm_num)).eventually_ge_atTop 1]
    with n hc hd hb hm
  intro p pp hp k
  have pos : (0:ℝ) < mSel n := by linarith
  have hs := Real.sqrt_pos.mpr pos
  have sq := Real.sq_sqrt pos.le
  have scale : 8 ≤ (mSel n:ℝ)*(3/Real.sqrt (mSel n))^2 := by rw [div_pow,sq]; field_simp; linarith
  have low : 1/4 ≤ p := by change 1/2-p ≤ b n at hp; linarith
  have tail := selector_vote_tail low pp (show 0≤3/Real.sqrt (mSel n) by positivity) scale k (2*gSel n-1)
  apply tail.trans
  have delta := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (mSel n))
  have wid : ((2*gSel n-1:ℕ):ℝ) ≤ 2*(gSel n:ℝ) := by exact_mod_cast Nat.sub_le (2*gSel n) 1
  have bound := mul_le_mul_of_nonneg_right (add_le_add delta wid) (show 0≤3/Real.sqrt (mSel n) by positivity)
  apply bound.trans
  have bn : 0 ≤ b n := by unfold b; positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (mSel n:ℝ)*b n/Real.sqrt (mSel n)),
    abs_of_nonneg (by positivity : 0 ≤ (gSel n:ℝ)/Real.sqrt (mSel n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hc hd
  change ((mSel n:ℝ)*b n+2*gSel n)*(3/Real.sqrt (mSel n)) ≤ _
  linarith [show ((mSel n:ℝ)*b n+2*gSel n)*(3/Real.sqrt (mSel n)) =
    3*((mSel n:ℝ)*b n/Real.sqrt (mSel n))+6*((gSel n:ℝ)/Real.sqrt (mSel n)) by ring]

end
end NoisyOWMPC.SelectorRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset ReleaseSymmetry SelectorRecovery
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
def flipRow {m t : ℕ} (a : {θ : Fin t → X × Bool // RelBalanced m θ}) :
    {θ : Fin t → X × Bool // RelBalanced m θ} :=
  ⟨fun s => ((a.1 s).1,!(a.1 s).2),by
    intro x e; rw [← a.2 x (!e)]; congr 1
    apply Finset.filter_congr; intro j _
    cases hh : a.1 j with | mk u h => cases h <;> cases e <;> simp [hh]⟩

theorem score_flip {m t : ℕ} (i : Fin k) (β : X → Y i → Bool)
    (a : {θ : Fin t → X × Bool // RelBalanced m θ}) (w : Fin t → Y i) :
    relScore β (flipRow a).1 w = -relScore β a.1 w := by
  unfold relScore; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
  cases e : (a.1 j).2 <;> cases z : β (a.1 j).1 (w j) <;> simp [flipRow,e,z]


theorem flip_twice {m t : ℕ} (a : {θ : Fin t → X × Bool // RelBalanced m θ}) :
    flipRow (flipRow a) = a := by apply Subtype.ext; funext s; simp [flipRow]

def twist {M : ℕ → ℕ} {l : ℕ} (bits : Fin (M l) → Bool) : Equiv.Perm (RelSec X M l) where
  toFun θ j := if bits j then flipRow (θ j) else θ j
  invFun θ j := if bits j then flipRow (θ j) else θ j
  left_inv θ := by funext j; cases h : bits j <;> simp [h,flip_twice]
  right_inv θ := by funext j; cases h : bits j <;> simp [h,flip_twice]

variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

theorem weight_twist (bits : Fin (M l) → Bool) (θ : RelSec X M l) (d : Fin (nRel X M l) → Y i) :
    weight C apx β i M l (twist bits θ) d = weight C apx β i M l θ d := by
  unfold weight
  apply prod_congr rfl; intro p _
  obtain ⟨⟨j,s⟩,rfl⟩ := finProdFinEquiv.surjective p
  simp only [releaseHalf,Equiv.symm_apply_apply]
  cases h : bits j <;> simp [twist,h,flipRow]

def votes (θ : RelSec X M l) (d : Fin (nRel X M l) → Y i) (j : Fin (M l)) : Bool :=
  decide (relCheck C apx i l (θ j).1 (rowOf d j) ∧ 0 ≤ relScore (β i) (θ j).1 (rowOf d j))

def mask {m : ℕ} (v : Fin m → Bool) : Equiv.Perm (Fin m → Bool) where
  toFun f j := if f j then !(v j) else v j
  invFun y j := if v j then !(y j) else y j
  left_inv f := by funext j; cases hv : v j <;> cases hf : f j <;> simp [hv,hf]
  right_inv y := by funext j; cases hv : v j <;> cases hy : y j <;> simp [hv,hy]

theorem votes_twist (bits : Fin (M l) → Bool) (θ : RelSec X M l) (d : Fin (nRel X M l) → Y i)
    (ok : ¬bad C apx β i M l θ d) :
    votes C apx β M i l (twist bits θ) d = mask (votes C apx β M i l θ d) bits := by
  funext j
  have hc : relCheck C apx i l (θ j).1 (rowOf d j) := by by_contra h; exact ok ⟨j,Or.inl h⟩
  have hn : relScore (β i) (θ j).1 (rowOf d j) ≠ 0 := fun h => ok ⟨j,Or.inr h⟩
  have hc' : relCheck C apx i l (flipRow (θ j)).1 (rowOf d j) := hc
  by_cases pos : 0 ≤ relScore (β i) (θ j).1 (rowOf d j)
  · have neg : ¬ 0 ≤ -relScore (β i) (θ j).1 (rowOf d j) := by omega
    cases h : bits j <;> simp [twist,votes,mask,h,hc,hc',score_flip i,pos,neg,show ¬ relScore (β i) (θ j).1 (rowOf d j) ≤ 0 by omega]
  · cases h : bits j <;> simp [twist,votes,mask,h,hc,hc',score_flip i,pos,show relScore (β i) (θ j).1 (rowOf d j) ≤ 0 by omega]

theorem mask_uniform {m : ℕ} (v : Fin m → Bool) (F : (Fin m → Bool) → ℝ) :
    (∑ bits,unifW _ bits * F (mask v bits)) = ∑ bits,unifW _ bits * F bits := by
  exact Equiv.sum_comp (mask v) (fun b => unifW _ b * F b)

end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset ReleaseSymmetry SelectorRecovery
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

theorem uniform_average_le {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ a,f a ≤ c) : (∑ a,unifW A a*f a) ≤ c := by
  calc
    _ ≤ ∑ a : A,unifW A a*c := sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (bound a) (by unfold unifW; positivity))
    _ ≤ c := by
      rw [← sum_mul]
      by_cases h : Fintype.card A=0
      · simp [unifW,h,hc]
      · have hn : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast h
        simp only [unifW,sum_const,card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ hn,one_mul,le_refl]

theorem vote_comparison (P : (Fin (M l) → Bool) → Prop) (B : ℝ) (hB : 0 ≤ B)
    (hbad : ∀ θ,badMass C apx β i M l θ ≤ B) :
    (∑ θ,unifW _ θ * ∑ d,weight C apx β i M l θ d *
      (if P (votes C apx β M i l θ d) then 1 else 0)) ≤
      wprob (unifW (Fin (M l) → Bool)) P + B := by
  let J := Fin (M l) → Bool
  let F (b : J) := if P b then (1:ℝ) else 0
  let W := weight C apx β i M l
  let V := votes C apx β M i l
  let Q := wprob (unifW J) P
  let T (u : J) θ d := F (V (twist u θ) d)
  have norm : ∑ u : J, unifW J u=1 := uniform_total' J
  have hf b : 0 ≤ F b ∧ F b ≤ 1 := by unfold F; split <;> norm_num
  have q0 : 0 ≤ Q := by unfold Q wprob; apply sum_nonneg; intro b _; split <;> simp [unifW]
  have law (u : J) : (∑ θ,unifW _ θ * ∑ d,W θ d * T u θ d) =
      ∑ θ,unifW _ θ * ∑ d,W θ d * F (V θ d) := by
    rw [← Equiv.sum_comp (twist u) (fun θ => unifW _ θ * ∑ d,W θ d * F (V θ d))]
    simp only [W,T,weight_twist,unifW]
  have localBound θ d : (∑ u : J,unifW J u * T u θ d) ≤
      Q + (if bad C apx β i M l θ d then 1 else 0) := by
    by_cases h : bad C apx β i M l θ d
    · rw [if_pos h]; exact (uniform_average_le _ 1 (by norm_num) (fun u => (hf _).2)).trans (by linarith)
    · simp only [if_neg h,add_zero,T,V,votes_twist C apx β M i l _ θ d h]
      have same : (∑ u : J,unifW J u * F (mask (V θ d) u)) = ∑ u : J,unifW J u*F u := by
        convert! mask_uniform (V θ d) F using 1 <;> congr!
      rw [show votes C apx β M i l θ d = V θ d from rfl,same]
      unfold Q wprob F; apply le_of_eq; apply sum_congr rfl; intro a _; split <;> simp_all
  let A := ∑ θ,unifW _ θ * ∑ d,W θ d * F (V θ d)
  change A ≤ Q + B
  have avg : A = ∑ u : J, unifW J u * (∑ θ,unifW _ θ * ∑ d,W θ d * T u θ d) := by
    simp_rw [law]; rw [← sum_mul,norm,one_mul]
  rw [avg]
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ θ,unifW _ θ * ∑ d,W θ d * ∑ u : J,unifW J u * T u θ d := by
      apply sum_congr rfl; intro θ _
      rw [sum_comm]; simp_rw [mul_sum]
      apply sum_congr rfl; intro d _; apply sum_congr rfl; intro u _; ring
    _ ≤ Q+B := by
      apply uniform_average_le _ _ (add_nonneg q0 hB); intro θ
      have wt : ∑ d,W θ d=1 := by unfold W weight; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
      calc
        _ ≤ ∑ d,W θ d*(Q+(if bad C apx β i M l θ d then 1 else 0)) :=
          sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (localBound θ d) (prod_nonneg fun s _ => (C i).nonneg _ _)
        _ = Q + badMass C apx β i M l θ := by simp_rw [mul_add]; rw [sum_add_distrib,← sum_mul,wt,one_mul]; rfl
        _ ≤ _ := add_le_add le_rfl (hbad θ)
end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry
noncomputable section

/-- Outside this exceptional event every row passes consistency and its score is nonzero. -/
theorem exceptional_rate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (hβ : NoisePreservingAt C i (β i)) (hapx : IsApx C apx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, AdmissibleM M → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      ∀ θ : RelSec X M l, badMass C apx β i M l θ ≤ K/(M l:ℝ)^3 := by
  obtain ⟨u,hu,hu'⟩ := hβ.1
  letI : Nonempty X := ⟨u⟩
  change 0 < bitProb (C i) (β i) (u,true) at hu
  change bitProb (C i) (β i) (u,true) < 1 at hu'
  obtain ⟨v,hp,hh⟩ : ∃ v : X × Bool, 0 < bitProb (C i) (β i) v ∧ bitProb (C i) (β i) v ≤ 1/2 := by
    by_cases h : bitProb (C i) (β i) (u,true) ≤ 1/2
    · exact ⟨(u,true),hu,h⟩
    · refine ⟨(u,false),?_,?_⟩ <;> rw [bitProb_flip] <;> linarith
  obtain ⟨B,hB,HB⟩ := Consistency.check_rate C apx hapx i
  let T := Real.sqrt (1/bitProb (C i) (β i) v)
  refine ⟨B+T,add_nonneg hB (Real.sqrt_nonneg _),?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := HB M hm
  refine ⟨n,?_⟩
  intro l hl θ
  have hm1 : 1 ≤ M l := (hm.2 l).1.elim fun a ha => by omega
  have nz : (M l:ℝ) ≠ 0 := by exact_mod_cast (by omega : M l ≠ 0)
  apply (whole_le_row_sum C apx β i M l θ ((B+T)/(M l:ℝ)^4) ?_).trans
  · apply le_of_eq; field_simp
  intro j
  rw [add_div]
  apply le_trans _ (add_le_add (hn l hl (θ j).1) (score_atom (C i) (β i) v hp hh hm1 (θ j).1 (θ j).2 0))
  unfold rowBad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro w _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => (C i).nonneg _ _)
  by_cases hc : relCheck C apx i l (θ j).1 w <;> by_cases ht : relScore (β i) (θ j).1 w=0 <;> simp [hc,ht]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset ReleaseSymmetry SelectorRecovery
noncomputable section

def voteBand (m n : ℕ) : Prop := n ≤ m/2 ∧ m/2+1 < n+2*gPar m

theorem fair_band (m : ℕ) (hm : 1 ≤ m) :
    wprob (unifW (Fin m → Bool)) (fun b => voteBand m (rowCount b)) ≤
      8*(m:ℝ)^(-(1/10:ℝ)) := by
  let k := m/2+1-2*gPar m
  let d := 2*gPar m
  have H := inner_band_bound hm k d
  rw [← row_below,← row_below] at H
  apply le_trans _ (le_trans H ?_)
  · unfold wprob
    rw [← sum_sub_distrib]
    apply sum_le_sum; intro b _
    have non : 0 ≤ unifW (Fin m → Bool) b := by unfold unifW; positivity
    by_cases hb : voteBand m (rowCount b)
    · have hi : rowCount b < k+d := by dsimp [k,d]; obtain ⟨h,_⟩ := hb; omega
      have lo : ¬rowCount b < k := by dsimp [k]; obtain ⟨_,h⟩ := hb; omega
      simp [hb,hi,lo]
    · by_cases lo : rowCount b < k
      · simp [hb,lo,show rowCount b < k+d by omega]
      · simp only [if_neg hb,if_neg lo,sub_zero]; split <;> linarith
  · have mp : 0 < (m:ℝ) := by exact_mod_cast hm
    have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hx : 1 ≤ (m:ℝ)^((2:ℝ)/5) := Real.one_le_rpow m1 (by norm_num)
    have ceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)^((2:ℝ)/5))).le
    have hg : (gPar m:ℝ) ≤ 2*(m:ℝ)^((2:ℝ)/5) := by unfold gPar; linarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr mp),Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add mp]
    dsimp [d]; push_cast; norm_num; linarith
end
end NoisyOWMPC.ReleaseRecovery

end

section

namespace NoisyOWMPC.ReleaseRecovery
open Classical ReleaseSymmetry
noncomputable section

theorem reference_band_rate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (hβ : NoisePreservingAt C i (β i)) (hapx : IsApx C apx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, AdmissibleM M → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      ∀ Gr : (m ℓ g : ℕ) → LayeredGraph m, referenceMass C apx β M i Gr l
        (fun st => voteBand (M l) (labelCount M l (gRel Gr M l) st 0)) ≤ K*(M l:ℝ)^(-(1/10:ℝ)) := by
  obtain ⟨K,hK,H⟩ := exceptional_rate C apx β i hβ hapx
  refine ⟨8+K,by linarith,?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,?_⟩
  intro l hl Gr
  let h := (gRel Gr M l).h
  let P (b : Fin (M l) → Bool) := voteBand (M l) (SelectorRecovery.rowCount b)
  let E (a : RelSec X M l) (w : Fin (nRel X M l) → Y i) := P (votes C apx β M i l a w)
  let F (a : RelSec X M l) (w : Fin (nRel X M l) → Y i) := if E a w then (1:ℝ) else 0
  have mass : referenceMass C apx β M i Gr l (fun st => voteBand (M l) (labelCount M l (gRel Gr M l) st 0)) =
      ∑ b : RelBase X Y M l h, relBaseW C apx β M i l h b * F b.1 (fun s => b.2.1 s i) := by
    unfold referenceMass wprob
    apply Finset.sum_congr rfl; intro b _
    have count : labelCount M l (gRel Gr M l) (relStOf C apx β M i l h b) 0 =
        SelectorRecovery.rowCount (votes C apx β M i l b.1 (fun s => b.2.1 s i)) := by
      unfold labelCount SelectorRecovery.rowCount
      congr 1; ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,votes,decide_eq_true_eq]
      let w : Fin (tRel X M l) → Y i := fun s => b.2.1 (finProdFinEquiv (j,s)) i
      change rowLabel C apx β i l (b.1 j).1 w = 0 ↔
        relCheck C apx i l (b.1 j).1 w ∧ 0 ≤ relScore (β i) (b.1 j).1 w
      unfold rowLabel; split_ifs <;> simp_all
    have eq : voteBand (M l) (labelCount M l (gRel Gr M l) (relStOf C apx β M i l h b) 0) ↔
        E b.1 (fun s => b.2.1 s i) := by rw [count]
    by_cases he : E b.1 (fun s => b.2.1 s i)
    · simp [h,F,he,eq.mpr he]
    · simp [h,F,he,mt eq.mp he]
  rw [mass, reference_law]
  have hm1 : 1 ≤ M l := (hm.2 l).1.elim fun a ha => by omega
  have m1 : 1 ≤ (M l:ℝ) := by exact_mod_cast hm1
  have mp : 0 < (M l:ℝ) := by linarith
  apply (vote_comparison C apx β M i l P (K/(M l:ℝ)^3) (by positivity) (hn l hl)).trans
  rw [add_mul]
  apply add_le_add (fair_band _ hm1)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [← Real.rpow_natCast (M l:ℝ) 3,← Real.rpow_neg mp.le]
  apply Real.rpow_le_rpow_of_exponent_le m1; norm_num
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section

theorem margin_rate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
    (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (i : Fin k) (hβ : NoisePreservingAt C i (β i)) (hapx : IsApx C apx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, AdmissibleM M → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      ∀ Gr : (m ℓ g : ℕ) → LayeredGraph m, referenceMass C apx β M i Gr l
        (marginFail (gRel Gr M l)) ≤ K*(M l:ℝ)^(-(1/10:ℝ)) := by
  obtain ⟨A,hA,HA⟩ := reference_fragile_rate C apx β i hβ hapx
  obtain ⟨B,hB,HB⟩ := reference_band_rate C apx β i hβ hapx
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro M hm
  obtain ⟨a,ha⟩ := HA M hm
  obtain ⟨b,hb⟩ := HB M hm
  refine ⟨max a b,?_⟩
  intro l hl Gr
  let G := gRel Gr M l
  have m1 : (1:ℝ) ≤ M l := by exact_mod_cast ((hm.2 l).1.elim fun n hn => by omega : 1 ≤ M l)
  rw [add_mul]
  apply le_trans _ (add_le_add ((ha l ((le_max_left _ _).trans hl) Gr).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m1 (by norm_num : -(1/5:ℝ) ≤ -(1/10:ℝ))) hA))
    (hb l ((le_max_right _ _).trans hl) Gr))
  unfold referenceMass wprob
  rw [← sum_add_distrib]; apply sum_le_sum; intro z _
  let st := relStOf C apx β M i l G.h z
  let W := relBaseW C apx β M i l G.h z
  have non : 0 ≤ W := by
    unfold W relBaseW; apply mul_nonneg
    · apply mul_nonneg (by unfold unifW; positivity)
      exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => (C _).nonneg _ _
    · apply prod_nonneg; intro j _; apply prod_nonneg; intro a _
      unfold presW; split <;> positivity
  have cover : marginFail G st → gPar (M l) < labelCount M l G st 2 ∨
      voteBand (M l) (labelCount M l G st 0) := by
    intro h
    rcases margin_band C apx β M i l G z (gPar (M l)) h with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h.1,by simpa only [two_mul,Nat.add_assoc] using h.2⟩
  change (@ite ℝ (marginFail G st) (propDecidable _) W 0) ≤
    (@ite ℝ (_ < labelCount M l G st 2) (propDecidable _) W 0) +
    (@ite ℝ (voteBand (M l) (labelCount M l G st 0)) (propDecidable _) W 0)
  split_ifs <;> grind
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
/-- The sole remaining probabilistic hypothesis concerns overflow on rejected rows. -/
theorem construction_of_overflow_tail {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i))
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hGr : IsA8Family Gr 8 (2 / 5))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (overflow_tail : ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      referenceMass C apx β M i Gr lam (overflow C apx β i (gRel Gr M lam)) ≤
       K * (M lam : ℝ) ^ (-(1 / 10 : ℝ))) :
    ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z =>
          (releaseTest C apx β M i Gr).H lam z.1 = false ∧ ∃ w,
            (releaseTest C apx β M i Gr).test lam
              ((releaseTest C apx β M i Gr).recons lam z.1 z.2) w = true ∧
            z.2 ∉ (releaseTest C apx β M i Gr).recov lam z.1 w) ≤
        K * (M lam : ℝ) ^ (-(1 / 10 : ℝ)) := by
  apply construction_of_reference_tails C β i hβ Gr hGr apx hapx
  obtain ⟨A,_,HA⟩ := margin_rate C apx β i hβ hapx
  obtain ⟨B,HB⟩ := overflow_tail
  refine ⟨A+B,?_⟩
  intro M hm
  obtain ⟨a,ha⟩ := HA M hm
  obtain ⟨b,hb⟩ := HB M hm
  refine ⟨max a b,?_⟩
  intro l hl
  rw [add_mul]
  exact add_le_add (ha l ((le_max_left _ _).trans hl) Gr) (hb l ((le_max_right _ _).trans hl))
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
set_option synthInstance.maxSize 4096
private theorem table_sum  {m t h : ℕ} {Z : Type} (z : Fin (m*t) → Z) :
    ∑ v : Fin m → Fin h → Equiv.Perm (Fin t), (∏ j, ∏ a, presW (rowOf z j) (v j a))=1 := by
  have one (j : Fin m) : ∑ e : Equiv.Perm (Fin t), presW (rowOf z j) e = 1 := by
    have non : (Finset.univ.filter (PresSets (rowOf z j))).Nonempty :=
      ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
    simp [presW,← Finset.sum_filter,(Finset.card_pos.mpr non).ne']
  rw [← Fintype.prod_sum (fun j (v : Fin h → Equiv.Perm (Fin t)) => ∏ l, presW (rowOf z j) (v l))]
  have inner (j : Fin m) : (∑ v : Fin h → Equiv.Perm (Fin t), ∏ l, presW (rowOf z j) (v l)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin h) e => presW (rowOf z j) e)]; simp [one]
  simp [inner]


variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

def outerWeight (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j) :=
  unifW _ θ * ∏ s,jointP C ((releaseHalf C apx β M i).word l θ s) (d s)

def exceptionalMass (G : LayeredGraph (M l)) :=
  ∑ θ,∑ d,outerWeight C apx β M i l θ d *
    (if exceptionalQuery C apx β M i l G θ d then (1:ℝ) else 0)

/-- Only the reference secret and the unpermuted observation enter the exceptional event. -/
theorem overflow_from_columns (Gr : (m ℓ g : ℕ) → LayeredGraph m) :
    referenceMass C apx β M i Gr l (overflow C apx β i (gRel Gr M l)) ≤
    exceptionalMass C apx β M i l (gRel Gr M l) + (M l:ℝ)*(1/2:ℝ)^(M l^8+1) := by
  let G := gRel Gr M l
  let V := Fin (M l) → Fin G.h → Equiv.Perm (Fin (tRel X M l))
  let P (d : Fin (nRel X M l) → ∀ j,Y j) (v : V) := ∏ j,∏ a,presW (rowOf d j) (v j a)
  let F (θ : RelSec X M l) d (v : V) := if overflow C apx β i G (relStOf C apx β M i l G.h (θ,d,v)) then (1:ℝ) else 0
  let E := exceptionalQuery C apx β M i l G
  let W := outerWeight C apx β M i l
  let b := (M l:ℝ)*(1/2:ℝ)^(M l^8+1)
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have w0 θ d : 0 ≤ W θ d := mul_nonneg (by unfold unifW; positivity)
    (prod_nonneg fun _ _ => prod_nonneg fun j _ => (C j).nonneg _ _)
  have bound θ d : (∑ v : V,P d v*F θ d v) ≤ (if E θ d then 1 else 0)+b := by
    by_cases he : E θ d
    · rw [if_pos he]
      have norm : ∑ v : V,P d v=1 := by convert! table_sum (h:=G.h) d using 1 <;> congr!
      apply le_trans _ (by linarith : (1:ℝ) ≤ 1+b)
      rw [← norm]
      apply sum_le_sum; intro v _
      apply mul_le_of_le_one_right
      · apply prod_nonneg; intro j _; apply prod_nonneg; intro a _; unfold presW; split <;> positivity
      · dsimp only [F]; split <;> norm_num
    · rw [if_neg he,zero_add]
      convert! threshold_bound C apx β M i l G θ d he using 1 <;> congr!
  have normD θ : ∑ d,W θ d=unifW _ θ := by
    unfold W outerWeight; rw [← mul_sum,← Fintype.prod_sum]
    have one (x : X) : ∑ y,jointP C x y=1 := by unfold jointP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
    simp [one]
  have eq : referenceMass C apx β M i Gr l (overflow C apx β i G) =
      ∑ θ, ∑ d,W θ d * ∑ v : V,P d v * F θ d v := by
    unfold referenceMass wprob
    rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro θ _
    rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro d _
    rw [mul_sum]; apply sum_congr rfl; intro v _
    let A := overflow C apx β i G (relStOf C apx β M i l G.h (θ,d,v))
    change (@ite ℝ A (propDecidable _) (W θ d * P d v) 0) = W θ d * (P d v * F θ d v)
    by_cases h : A
    · rw [if_pos h,show F θ d v = 1 from if_pos h]; simp
    · rw [if_neg h,show F θ d v = 0 from if_neg h]; simp
  rw [eq]
  calc
    _ ≤ ∑ θ,∑ d,W θ d*((if E θ d then 1 else 0)+b) :=
      sum_le_sum fun θ _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (bound θ d) (w0 θ d)
    _ = exceptionalMass C apx β M i l G + ∑ θ : RelSec X M l,unifW _ θ * b := by
      simp_rw [mul_add,sum_add_distrib,← sum_mul,normD]; rfl
    _ ≤ _ := add_le_add le_rfl (uniform_average_le (fun _ : RelSec X M l => b) b b0 (fun _ => le_rfl))
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset Real
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) {t m : ℕ}

def strataGood (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j) (r : ℝ) :=
  ∀ a : X × Bool, ∀ y, |(pairCount θ d a y:ℝ)-(obsCount θ a:ℝ)*jointP C a.1 y| ≤ r

theorem stratum_tail (θ : Fin t → X × Bool) (a : X × Bool) (y : ∀ j,Y j) (q r : ℝ)
    (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ d : Fin t → ∀ j,Y j,(∏ s,jointP C (θ s).1 (d s)) *
      (if r ≤ |(pairCount θ d a y:ℝ)-(obsCount θ a:ℝ)*jointP C a.1 y| then 1 else 0)) ≤
      2*exp (t*q^2-q*r) := by
  let W := fun s => jointP C (θ s).1
  let P := jointP C a.1 y
  let Z := fun s (v : ∀ j,Y j) => if θ s=a then (if v=y then (1:ℝ) else 0)-P else 0
  have hw s v : 0 ≤ W s v := prod_nonneg fun j _ => (C j).nonneg _ _
  have norm (x : X) : ∑ v,jointP C x v=1 := by unfold jointP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
  have hp : 0 ≤ P := prod_nonneg fun j _ => (C j).nonneg _ _
  have hp1 : P ≤ 1 := by rw [← norm a.1]; exact single_le_sum (f:=jointP C a.1) (fun b _ => prod_nonneg fun j _ => (C j).nonneg _ _) (mem_univ y)
  have center s : ∑ v,W s v*Z s v=0 := by
    by_cases h : θ s=a
    · simp [W,Z,h,mul_sub,sum_sub_distrib,mul_ite,← sum_mul,norm,P]
    · simp [Z,h]
  have bound s v : |Z s v| ≤ 1 := by
    by_cases h : θ s=a <;> by_cases e : v=y <;> simp [Z,h,e,abs_le] <;> constructor <;> linarith
  have eq (d : Fin t → ∀ j,Y j) : (∑ s,Z s (d s)) =
      (pairCount θ d a y:ℝ)-(obsCount θ a:ℝ)*P := by
    simp only [pairCount,obsCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,
      ← sum_sub_distrib]
    apply sum_congr rfl; intro s _
    by_cases h : θ s=a <;> by_cases e : d s=y <;> simp [Z,h,e]
  simpa only [eq] using Concentration.absTail W Z hw (fun s => norm _) center bound q r hq h1

theorem strata_failure (θ : Fin t → X × Bool) (q r : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ d : Fin t → ∀ j,Y j,(∏ s,jointP C (θ s).1 (d s)) *
      (if strataGood C θ d r then 0 else 1)) ≤
      (Fintype.card (X × Bool):ℝ)*Fintype.card (∀ j,Y j)*(2*exp (t*q^2-q*r)) := by
  let B := (X × Bool) × (∀ j,Y j)
  let I := fun (b : B) (d : Fin t → ∀ j,Y j) =>
    if r ≤ |(pairCount θ d b.1 b.2:ℝ)-(obsCount θ b.1:ℝ)*jointP C b.1.1 b.2| then (1:ℝ) else 0
  have pos b d : 0 ≤ I b d := by dsimp [I]; split <;> norm_num
  have cover d : (if strataGood C θ d r then (0:ℝ) else 1) ≤ ∑ b,I b d := by
    split
    · exact sum_nonneg (fun b _ => pos b d)
    · rename_i h; unfold strataGood at h; push_neg at h; obtain ⟨a,y,hy⟩ := h
      exact (show (1:ℝ)=I (a,y) d from (if_pos hy.le).symm).le.trans
        (single_le_sum (fun b _ => pos b d) (mem_univ _))
  let W := fun d : Fin t → ∀ j,Y j => ∏ s,jointP C (θ s).1 (d s)
  calc
    _ ≤ ∑ d,W d * ∑ b,I b d := sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (cover d)
      (prod_nonneg fun s _ => prod_nonneg fun j _ => (C j).nonneg _ _)
    _ = ∑ b,∑ d,W d*I b d := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _b : B,2*exp (t*q^2-q*r) := sum_le_sum fun b _ => stratum_tail C θ b.1 b.2 q r hq h1
    _ = _ := by simp [B,mul_assoc]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open ReleaseSymmetry
open Classical
noncomputable section

private theorem NoisyReleaseHonestTable_marginal {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (W : J → A → ℝ)
    (one : ∀ j, ∑ a, W j a=1) (j : J) (f : A → ℝ) :
    (∑ z : J → A, (∏ u, W u (z u))*f (z j)) = ∑ a, W j a*f a := by
  let g := fun u a => if u=j then f a else 1
  have pf (z : J → A) : ∏ u, g u (z u) = f (z j) := by simp [g]
  have ev (u) : (∑ a, W u a * g u a) = if u=j then ∑ a, W j a*f a else 1 := by
    by_cases h : u=j <;> simp [g,h,one]
  simp_rw [← pf,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun u a => W u a * g u a)]; simp [ev]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
variable (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ)

set_option maxHeartbeats 2000000 in
theorem joint_row_marginal (a : RelSec X M lam) (j : Fin (M lam))
    (f : (Fin (tRel X M lam) → (∀ j,Y j)) → ℝ) :
    (∑ d, (∏ s,jointP C ((releaseHalf C apx β M i).word lam a s) (d s)) * f (rowOf d j)) =
    ∑ w, (∏ s, jointP C ((a j).1 s).1 (w s)) * f w := by
  let T := Fin (tRel X M lam)
  let J := Fin (M lam)
  let W := fun (j : J) (w : T → (∀ j,Y j)) => ∏ s, jointP C ((a j).1 s).1 (w s)
  have law (x : X) : ∑ y,jointP C x y=1 := by unfold jointP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
  have norm (u) : ∑ w, W u w = 1 := by unfold W; rw [← Fintype.prod_sum]; simp [law]
  let e : (J → T → (∀ j,Y j)) ≃ (Fin (nRel X M lam) → (∀ j,Y j)) :=
    (Equiv.curry J T (∀ j,Y j)).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
  have bits (z : J → T → (∀ j,Y j)) (q : J) (s : T) : e z (finProdFinEquiv (q,s))=z q s := by
    change z (finProdFinEquiv.symm (finProdFinEquiv (q,s))).1 _ = _
    simp
  have pw (z) : (∏ s,jointP C ((releaseHalf C apx β M i).word lam a s) (e z s)) = ∏ q, W q (z q) := by
    let P := fun s : Fin (nRel X M lam) => jointP C ((releaseHalf C apx β M i).word lam a s) (e z s)
    calc
      _ = ∏ q : J × T, P (finProdFinEquiv q) := (Equiv.prod_comp finProdFinEquiv P).symm
      _ = _ := by
        rw [Fintype.prod_prod_type]; apply Finset.prod_congr rfl; intro q _
        apply Finset.prod_congr rfl; intro s _
        simp only [P,bits,releaseHalf,Equiv.symm_apply_apply]
  change (∑ d : Fin (nRel X M lam) → ∀ j,Y j, (∏ s,jointP C ((releaseHalf C apx β M i).word lam a s) (d s)) * f (fun s => d (finProdFinEquiv (j,s)))) = ∑ w, W j w * f w
  rw [← Equiv.sum_comp e,← NoisyReleaseHonestTable_marginal W norm j f]
  simp only [pw,bits]


open Finset Real
theorem outer_strata_failure (q r : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ θ,∑ d,outerWeight C apx β M i lam θ d *
      (if ∃ j, ¬ strataGood C (θ j).1 (rowOf d j) r then 1 else 0)) ≤
      (M lam:ℝ) * ((Fintype.card (X × Bool):ℝ)*Fintype.card (∀ j,Y j)*
        (2*exp ((tRel X M lam:ℝ)*q^2-q*r))) := by
  let B := (Fintype.card (X × Bool):ℝ)*Fintype.card (∀ j,Y j)*(2*exp ((tRel X M lam:ℝ)*q^2-q*r))
  have row (θ : RelSec X M lam) :
      (∑ d : Fin (nRel X M lam) → ∀ j,Y j,(∏ s,jointP C ((releaseHalf C apx β M i).word lam θ s) (d s)) *
        (if ∃ j, ¬ strataGood C (θ j).1 (rowOf d j) r then 1 else 0)) ≤ (M lam:ℝ)*B := by
    let W := fun d : Fin (nRel X M lam) → ∀ j,Y j => ∏ s,jointP C ((releaseHalf C apx β M i).word lam θ s) (d s)
    let I := fun (j : Fin (M lam)) w => if strataGood C (θ j).1 w r then (0:ℝ) else 1
    have pos j w : 0 ≤ I j w := by dsimp [I]; split <;> norm_num
    have cover (d : Fin (nRel X M lam) → ∀ j,Y j) :
        (if ∃ j, ¬ strataGood C (θ j).1 (rowOf d j) r then (1:ℝ) else 0) ≤ ∑ j,I j (rowOf d j) := by
      split
      · rename_i h; obtain ⟨j,hj⟩ := h
        exact (show (1:ℝ)=I j (rowOf d j) from (if_neg hj).symm).le.trans
          (single_le_sum (fun a _ => pos a _) (mem_univ _))
      · exact sum_nonneg (fun j _ => pos j _)
    calc
      _ ≤ ∑ d,W d*∑ j,I j (rowOf d j) := sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (cover d)
        (prod_nonneg fun s _ => prod_nonneg fun j _ => (C j).nonneg _ _)
      _ = ∑ j,∑ d,W d*I j (rowOf d j) := by simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _j : Fin (M lam),B := by
        apply sum_le_sum; intro j _
        change (∑ d, (∏ s,jointP C ((releaseHalf C apx β M i).word lam θ s) (d s))*I j (rowOf d j)) ≤ B
        rw [joint_row_marginal C apx β i M lam θ j (I j)]
        exact strata_failure C (θ j).1 q r hq h1
      _ = _ := by simp
  unfold outerWeight; simp_rw [mul_assoc,← mul_sum]
  apply le_trans (sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left (row θ) (show 0 ≤ unifW _ θ by unfold unifW; positivity)))
  rw [← sum_mul]
  by_cases h : Fintype.card (RelSec X M lam)=0
  · simp [unifW,h,B]; positivity
  · have nz : (Fintype.card (RelSec X M lam):ℝ) ≠ 0 := by exact_mod_cast h
    simp only [unifW,sum_const,card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ nz,one_mul,B] <;> ring_nf <;> exact le_rfl
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) {t m : ℕ}

private theorem twoSigns (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j) (x : X) (y : ∀ j,Y j) :
    (pairCount (fun s => (θ s).1) d x y:ℝ) =
      (pairCount θ d (x,true) y:ℝ)+(pairCount θ d (x,false) y:ℝ) ∧
    signedCell θ d x y = (pairCount θ d (x,true) y:ℝ)-(pairCount θ d (x,false) y:ℝ) := by
  simp only [signedCell,pairCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ← sum_add_distrib,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro s _ <;>
    rcases h : θ s with ⟨a,b⟩ <;> cases b <;> by_cases e : a=x <;> by_cases v : d s=y <;> simp [h,e,v]

theorem balanced_input_count (θ : Fin t → X × Bool) (bal : RelBalanced m θ) (x : X) :
    obsCount (fun s => (θ s).1) x = 2*m^8 := by
  rw [two_mul]
  trans (univ.filter fun s => θ s=(x,true)).card + (univ.filter fun s => θ s=(x,false)).card
  swap
  · rw [bal x true,bal x false]
  simp only [obsCount,card_filter,← sum_add_distrib]
  apply sum_congr rfl; intro s _; rcases h : θ s with ⟨a,b⟩; cases b <;> by_cases e : a=x <;> simp [e,h]

theorem simultaneous_histograms (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j)
    (bal : RelBalanced m θ) {r : ℝ} (good : strataGood C θ d r) (x : X) (y : ∀ j,Y j) :
    |(obsCount (fun s => (θ s).1) x:ℝ)*jointP C x y - pairCount (fun s => (θ s).1) d x y| ≤ 2*r ∧
      |signedCell θ d x y| ≤ 2*r := by
  have h (b : Bool) := good (x,b) y
  have n b : obsCount θ (x,b)=m^8 := by
    rw [← bal x b]; unfold obsCount; congr 1; ext s; simp
  simp only [n] at h
  rw [balanced_input_count θ bal,twoSigns θ d x y |>.1,twoSigns θ d x y |>.2]
  push_cast at *
  rcases abs_le.mp (h true) with ⟨ht,ht'⟩
  rcases abs_le.mp (h false) with ⟨hf,hf'⟩
  constructor <;> rw [abs_le] <;> constructor <;> linarith
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset Real
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (apx : ℕ → ∀ j,X → Y j → ℚ) (β : ∀ j,X → Y j → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

def refRadius (X : Type) [Fintype X] (m : ℕ) : ℝ := (2*(Fintype.card X:ℝ)+1)*(m:ℝ)^5

theorem outer_strata_rate (hm : 1 ≤ M l) :
    (∑ θ,∑ d,outerWeight C apx β M i l θ d *
      (if ∃ j, ¬ strataGood C (θ j).1 (rowOf d j) (refRadius X (M l)) then 1 else 0)) ≤
      (M l:ℝ)*((Fintype.card (X × Bool):ℝ)*Fintype.card (∀ j,Y j)*(2*exp (-((M l:ℝ)^2)))) := by
  let m : ℝ := M l
  have m1 : 1 ≤ m := by dsimp [m]; exact_mod_cast hm
  have mp : 0 < m := by linarith
  have h := outer_strata_failure C apx β i M l (1/m^3) (refRadius X (M l)) (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ m1))
  have eq : (tRel X M l:ℝ)*(1/m^3)^2-(1/m^3)*refRadius X (M l) = -(m^2) := by
    unfold tRel refRadius; push_cast; change (2*(Fintype.card X:ℝ)*m^8)*(1/m^3)^2-(1/m^3)*((2*(Fintype.card X:ℝ)+1)*m^5) = _
    field_simp; ring
  simpa only [eq] using h
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.TypeSize
open Classical
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A]

def count (x : I → A) (a : A) := Fintype.card {s // x s=a}

def Same (x : I → A) := {w : I → A // count w = count x}

private def restrictPerm {x w : I → A} (e : Equiv.Perm I) (he : ∀ s, w (e s)=x s) (a : A) :
    {s // x s=a} ≃ {s // w s=a} where
  toFun s := ⟨e s,(he s).trans s.2⟩
  invFun s := ⟨e.symm s,by simpa using (he (e.symm s)).symm.trans (by simpa using s.2)⟩
  left_inv s := Subtype.ext (e.symm_apply_apply _)
  right_inv s := Subtype.ext (e.apply_symm_apply _)

private theorem fiber_heq {x w v : I → A}
    (f : ∀ a, {s // x s=a} ≃ {s // w s=a}) (g : ∀ a, {s // x s=a} ≃ {s // v s=a})
    (h : w=v) (H : ∀ a s, (f a s : I) = (g a s : I)) : HEq f g := by
  subst v; apply heq_of_eq; funext a; ext s; exact H a s

private def decompose (x : I → A) : Equiv.Perm I ≃
    (Σ w : Same x, ∀ a, {s // x s=a} ≃ {s // w.1 s=a}) where
  toFun e :=
    let w := x ∘ e.symm
    let h : ∀ s, w (e s)=x s := by intro s; simp [w]
    ⟨⟨w,funext fun a => (Fintype.card_congr (restrictPerm e h a)).symm⟩,restrictPerm e h⟩
  invFun v := Equiv.ofFiberEquiv v.2
  left_inv e := by ext s; rfl
  right_inv := by
    rintro ⟨⟨w,hw⟩,f⟩
    let e := Equiv.ofFiberEquiv f
    have he : x ∘ e.symm = w := by
      funext s; have hh : w (e (e.symm s)) = x (e.symm s) := Equiv.ofFiberEquiv_map f _
      simpa using hh.symm
    apply Sigma.ext
    · exact Subtype.ext he
    · apply fiber_heq _ f he
      intro a s
      rcases s with ⟨s,hs⟩
      subst a
      rfl

instance (x : I → A) : Fintype (Same x) := inferInstanceAs (Fintype {w : I → A // count w = count x})

theorem type_card (x : I → A) :
    Fintype.card (Same x) * (∏ a, (count x a).factorial) = (Fintype.card I).factorial := by
  rw [← Fintype.card_perm, Fintype.card_congr (decompose x), Fintype.card_sigma]
  have h (w : Same x) : Fintype.card (∀ a, {s // x s=a} ≃ {s // w.1 s=a}) =
      ∏ a, (count x a).factorial := by
    rw [Fintype.card_pi]; apply Finset.prod_congr rfl; intro a _
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun w.2 a).symm)
  simp [h]
end
end NoisyOWMPC.TypeSize

end

section
namespace NoisyOWMPC.TypeSize
open Classical
noncomputable section

private theorem factorial_upper (n b : ℕ) (h : b ≤ n) :
    n.factorial ≤ b.factorial*n^(n-b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
    calc
      _ ≤ (b+d+1)*(b.factorial*(b+d)^d) := Nat.mul_le_mul_left _ ih
      _ = b.factorial * ((b+d)^d * (b+d+1)) := by ring
      _ ≤ _ := by gcongr <;> omega

private theorem poisson_mode (n b : ℕ) : n^b*n.factorial ≤ n^n*b.factorial := by
  rcases le_total n b with h|h
  · have H := Nat.mul_le_mul_left (n^n) (Nat.factorial_mul_pow_sub_le_factorial h)
    convert H using 1
    conv_lhs => rw [← Nat.add_sub_of_le h]
    rw [Nat.pow_add]; ring
  · have H := Nat.mul_le_mul_left (n^b) (factorial_upper n b h)
    apply H.trans
    rw [← Nat.mul_assoc, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le h]

variable {I A : Type} [Fintype I] [Fintype A]
def multiplicity (x w : I → A) : ℕ := Fintype.card (Same w) * ∏ a, (count x a)^(count w a)

theorem empirical_mode (x w : I → A) : multiplicity x w ≤ multiplicity x x := by
  let D := fun u : I → A => ∏ a, (count u a).factorial
  let V := fun u : I → A => ∏ a, (count x a)^(count u a)
  have pos (u) : 0 < D u := Finset.prod_pos fun a _ => Nat.factorial_pos _
  have H : V w * D x ≤ V x * D w := by
    dsimp only [V,D]; simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun a _ => poisson_mode _ _
  have hh := Nat.mul_le_mul_left (Fintype.card (Same x)*Fintype.card (Same w)) H
  change Fintype.card (Same w)*V w ≤ Fintype.card (Same x)*V x
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (Fintype.card I))
  calc
    _ = (Fintype.card (Same x)*Fintype.card (Same w))*(V w*D x) := by rw [← type_card x]; dsimp [D]; ring
    _ ≤ _ := hh
    _ = _ := by rw [← type_card w]; dsimp [D]; ring

def empirical (x : I → A) (a : A) : ℝ := (count x a:ℝ)/Fintype.card I

theorem empirical_type_mass (x : I → A) :
    1 ≤ ((Fintype.card I+1 : ℝ)^Fintype.card A) *
      ∑ w : I → A, if count w = count x then ∏ i, empirical x (w i) else 0 := by
  let N := Fintype.card I
  let code := fun (w : I → A) (a : A) => (⟨count w a, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩ : Fin (N+1))
  have eq (u v : I → A) : code u = code v ↔ count u = count v := by
    constructor
    · intro h; funext a; exact congrArg Fin.val (congrFun h a)
    · intro h; funext a; exact Fin.ext (congrFun h a)
  let P := fun w : I → A => ∏ i, empirical x (w i)
  have mass (v : I → A) : (∑ w : I → A, if count w=count v then P w else 0) =
      (multiplicity x v:ℝ)/(N:ℝ)^N := by
    have same (w : I → A) (h : count w=count v) : P w = (∏ a, ((count x a:ℝ)^(count v a)))/(N:ℝ)^N := by
      dsimp [P,empirical,N]; rw [Finset.prod_div_distrib,← Fintype.prod_fiberwise' w (fun a => (count x a:ℝ))]
      simp only [Finset.prod_const,Finset.card_univ]; change (∏ a, (count x a:ℝ)^count w a)/_ = _
      rw [h]
    rw [← Finset.sum_filter]; calc
      _ = ∑ _w ∈ Finset.univ.filter (fun w : I → A => count w=count v),
          (∏ a, ((count x a:ℝ)^(count v a)))/(N:ℝ)^N :=
        Finset.sum_congr rfl fun w hw => same w (Finset.mem_filter.mp hw).2
      _ = _ := by
        have hc : Fintype.card (Same v) = (Finset.univ.filter fun w : I → A => count w=count v).card := Fintype.card_subtype _
        simp [multiplicity,hc,nsmul_eq_mul,mul_div_assoc]
  have total : ∑ w, P w = 1 := by
    dsimp [P]; rw [← Fintype.prod_sum (fun (_ : I) a => empirical x a)]
    by_cases hN : N=0
    · simp [N] at hN; letI := Fintype.card_eq_zero_iff.mp hN; simp
    · have counts : ∑ a, count x a = N := by
        simpa [count,N] using Fintype.sum_fiberwise' x (fun _ => (1:ℕ))
      have ps : ∑ a, empirical x a=1 := by
        dsimp [empirical]; rw [← Finset.sum_div,← Nat.cast_sum,counts]; exact div_self (by exact_mod_cast hN)
      simp [ps]
  conv_lhs => rw [← total, ← Finset.sum_fiberwise Finset.univ code (fun w => P w)]
  calc
    _ ≤ ∑ _ : A → Fin (N+1), ∑ w, if count w=count x then P w else 0 := by
      apply Finset.sum_le_sum; intro u _
      by_cases h : ∃ v, code v=u
      · obtain ⟨v,rfl⟩ := h
        rw [Finset.sum_filter]; simp_rw [eq]; rw [mass,mass]
        gcongr; exact_mod_cast empirical_mode x v
      · have emp : (Finset.univ.filter fun w => code w=u)=∅ := by
          ext w; simp; exact fun he => h ⟨w,he⟩
        rw [emp,Finset.sum_empty,mass]; positivity
    _ = _ := by simp [N,nsmul_eq_mul,P]
end
end NoisyOWMPC.TypeSize

end

section
namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {A Z : Type} [Fintype A] [Fintype Z] {t : ℕ}

private theorem typed_transitive (z : Fin t → Z) (x w : Fin t → A)
    (h : accWeight x z = accWeight w z) :
    ∃ e : Equiv.Perm (Fin t), PresSets z e ∧ permRow e x = w := by
  let f := fun s => (x s,z s)
  let g := fun s => (w s,z s)
  have H (u : A × Z) : Fintype.card {s // f s = u} = Fintype.card {s // g s = u} := by
    rcases u with ⟨a,c⟩
    simpa [Fintype.card_subtype,f,g,Prod.mk.injEq,accWeight] using
      congrArg Fin.val (congrFun (congrFun h a) c)
  let E := fun u => Fintype.equivOfCardEq (H u)
  let e := Equiv.ofFiberEquiv E
  have he (s) : g (e s) = f s := Equiv.ofFiberEquiv_map E s
  refine ⟨e,fun s => congrArg Prod.snd (he s),funext fun s => ?_⟩
  simpa [f,g,permRow] using (congrArg Prod.fst (he (e.symm s))).symm

private theorem weight_perm (z : Fin t → Z) (e : Equiv.Perm (Fin t)) (he : PresSets z e)
    (w : Fin t → A) : accWeight (permRow e w) z = accWeight w z := by
  funext a c; apply Fin.ext
  change (Finset.univ.filter fun s => permRow e w s=a ∧ z s=c).card = (Finset.univ.filter fun s => w s=a ∧ z s=c).card
  simp only [Finset.card_filter]; rw [← Equiv.sum_comp e]; simp [Function.comp_def,permRow,show ∀ s, z (e s) = z s from he]

def permMean (z : Fin t → Z) (x : Fin t → A) (F : (Fin t → A) → ℝ) :=
  ∑ e : Equiv.Perm (Fin t), presW z e * F (permRow e x)

private theorem normalize (z : Fin t → Z) : ∑ e : Equiv.Perm (Fin t), presW z e = 1 := by
  have h : (Finset.univ.filter (PresSets z)).Nonempty :=
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
  simp [presW,← Finset.sum_filter,Finset.card_pos.mpr h |>.ne']

private theorem mean_perm (z : Fin t → Z) (x : Fin t → A) (F : (Fin t → A) → ℝ)
    (e : Equiv.Perm (Fin t)) (he : PresSets z e) : permMean z (permRow e x) F = permMean z x F := by
  let b : Equiv.Perm (Equiv.Perm (Fin t)) := Equiv.mulRight e
  have pres (p : Equiv.Perm (Fin t)) : PresSets z (p*e) ↔ PresSets z p := by
    constructor
    · intro h s
      simpa [Equiv.Perm.mul_apply] using (h (e.symm s)).trans (he (e.symm s)).symm
    · intro h s; exact (h (e s)).trans (he s)
  unfold permMean
  conv_rhs => rw [← Equiv.sum_comp b]
  apply Finset.sum_congr rfl; intro p _
  change _ = presW z (p*e) * _
  simp only [presW,pres]; rfl

/-- Exact unnormalized conditioning identity. For any product weights depending
only on the stratum and any statistic, conditioning on the observed joint
counts gives the same expectation as the mission's permutation sampler. -/
theorem perm_condition (z : Fin t → Z) (x : Fin t → A) (P : Z → A → ℝ) (F : (Fin t → A) → ℝ) :
    (∑ w : Fin t → A, if accWeight w z = accWeight x z then ∏ s, P (z s) (w s) else 0) *
      permMean z x F =
    ∑ w : Fin t → A, (if accWeight w z = accWeight x z then ∏ s, P (z s) (w s) else 0) * F w := by
  let mass := fun w : Fin t → A => if accWeight w z = accWeight x z then ∏ s, P (z s) (w s) else 0
  have inv (e : Equiv.Perm (Fin t)) (he : PresSets z e) (w) : mass (permRow e w) = mass w := by
    dsimp [mass]; rw [weight_perm z e he]; split_ifs <;> try rfl
    rw [← Equiv.prod_comp e]; simp [Function.comp_def,permRow,show ∀ s, z (e s) = z s from he]
  have H (w) : mass w * permMean z x F = mass w * permMean z w F := by
    by_cases h : accWeight w z = accWeight x z
    · obtain ⟨e,he,hw⟩ := typed_transitive z x w h.symm
      rw [← hw,mean_perm z x F e he]
    · simp [mass,h]
  have J (e : Equiv.Perm (Fin t)) (he : PresSets z e) :
      ∑ w, mass w * F (permRow e w) = ∑ w, mass w * F w := by
    let b : Equiv.Perm (Fin t → A) := e.arrowCongr (Equiv.refl _)
    conv_rhs => rw [← Equiv.sum_comp b]
    exact Finset.sum_congr rfl fun w _ => congrArg (· * F (permRow e w)) (inv e he w).symm
  change (∑ w, mass w)*_ = _
  rw [Finset.sum_mul]; simp_rw [H,permMean,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e : Equiv.Perm (Fin t), presW z e * ∑ w, mass w*F w := by
      apply Finset.sum_congr rfl; intro e _
      by_cases h : PresSets z e
      · rw [← J e h,Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
      · simp [presW,h]
    _ = _ := by rw [← Finset.sum_mul,normalize,one_mul]
end
end NoisyOWMPC.AccessGap

end

section
namespace NoisyOWMPC.AccessGap
open Classical TypeSize
noncomputable section
variable {A Z : Type} [Fintype A] [Fintype Z] {t : ℕ}

abbrev Part (z : Fin t → Z) (c : Z) := {s // z s=c}

def localWord (z : Fin t → Z) (x : Fin t → A) (c : Z) (s : Part z c) := x s

def partLaw (z : Fin t → Z) (x : Fin t → A) (c : Z) := empirical (localWord z x c)

theorem local_count (z : Fin t → Z) (x : Fin t → A) (a : A) (c : Z) :
    count (localWord z x c) a = ((accWeight x z a c):ℕ) := by
  unfold count localWord Part
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun s => z s=c) (fun s => x s=a))]
  simp only [Fintype.card_subtype,accWeight]; simp [and_comm]

private def splitWord (z : Fin t → Z) : (Fin t → A) ≃ (∀ c, Part z c → A) where
  toFun w := localWord z w
  invFun v := fun s => v (z s) ⟨s,rfl⟩
  left_inv _ := rfl
  right_inv v := by funext c s; rcases s with ⟨s,rfl⟩; rfl

theorem stratified_mass (z : Fin t → Z) (x : Fin t → A) :
    1 ≤ ((t+1:ℝ)^(Fintype.card A*Fintype.card Z)) *
      ∑ w : Fin t → A, if accWeight w z=accWeight x z then ∏ s, partLaw z x (z s) (w s) else 0 := by
  let W := fun c (v : Part z c → A) => if count v = count (localWord z x c)
    then ∏ s, partLaw z x c (v s) else 0
  have ident (w : Fin t → A) : (∏ c, W c (localWord z w c)) =
      if accWeight w z=accWeight x z then ∏ s, partLaw z x (z s) (w s) else 0 := by
    have eq : (∀ c, count (localWord z w c) = count (localWord z x c)) ↔ accWeight w z=accWeight x z := by
      simp only [funext_iff,Fin.ext_iff,local_count]; exact forall_comm
    dsimp only [W]; simp only [Fintype.prod_ite_zero,eq]
    congr 1
    rw [← Fintype.prod_fiberwise z (fun s => partLaw z x (z s) (w s))]
    apply Finset.prod_congr rfl; intro c _
    apply Finset.prod_congr rfl; intro s _
    rw [s.2]; rfl
  have factor : (∑ w : Fin t → A, if accWeight w z=accWeight x z then ∏ s, partLaw z x (z s) (w s) else 0) =
      ∏ c, ∑ v, W c v := by
    simp_rw [← ident]
    rw [Fintype.prod_sum]
    exact Equiv.sum_comp (splitWord z) (fun v => ∏ c, W c (v c))
  have power : (t+1:ℝ)^(Fintype.card A*Fintype.card Z) = ∏ _ : Z, (t+1:ℝ)^Fintype.card A := by simp [pow_mul]
  rw [factor,power]
  rw [← Finset.prod_mul_distrib]
  apply Finset.one_le_prod; intro c _
  have low : 1 ≤ ((Fintype.card (Part z c)+1:ℝ)^Fintype.card A) * ∑ v, W c v := by
    dsimp only [W,partLaw]
    convert! empirical_type_mass (localWord z x c) using 2
    congr 1 <;> ext <;> simp
  apply low.trans
  have h : Fintype.card (Part z c) ≤ t := by simpa using Fintype.card_subtype_le (fun s => z s=c)
  change _ * (∑ v, W c v) ≤ _ * (∑ v, W c v)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun v _ => by dsimp [W,partLaw,empirical]; split <;> positivity)
  gcongr

theorem perm_event_le (z : Fin t → Z) (x : Fin t → A) (bad : (Fin t → A) → Prop) :
    permMean z x (fun w => if bad w then 1 else 0) ≤
      (t+1:ℝ)^(Fintype.card A*Fintype.card Z) *
        ∑ w : Fin t → A, (∏ s, partLaw z x (z s) (w s))*(if bad w then 1 else 0) := by
  let F := fun w => if bad w then (1:ℝ) else 0
  have hf (w) : 0 ≤ F w := by unfold F; split <;> norm_num
  have nn : 0 ≤ permMean z x F := Finset.sum_nonneg fun e _ =>
    mul_nonneg (by unfold presW; split <;> positivity) (hf _)
  have h := mul_le_mul_of_nonneg_right (stratified_mass z x) nn
  rw [one_mul,mul_assoc,perm_condition] at h
  apply h.trans; apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro w _
  apply mul_le_mul_of_nonneg_right _ (hf w)
  split <;> first | exact le_rfl | apply Finset.prod_nonneg; intro s _; unfold partLaw empirical; positivity
end
end NoisyOWMPC.AccessGap

end

section

namespace NoisyOWMPC.Concentration
open Classical Real
noncomputable section

variable {A : Type} [Fintype A] {t : ℕ}
variable (W Z : Fin t → A → ℝ) (hw : ∀ s a, 0 ≤ W s a)
  (norm : ∀ s, ∑ a, W s a = 1)
  (center : ∀ s, ∑ a, W s a * Z s a = 0) (bound : ∀ s a, |Z s a| ≤ 1)
variable (active : Finset (Fin t)) (off : ∀ s ∉ active, ∀ a, W s a ≠ 0 → Z s a=0)
include hw norm center bound off

theorem sparseMoment (q : ℝ) (hq : |q| ≤ 1) :
    ∑ w : Fin t → A, (∏ s, W s (w s)) * exp (q * ∑ s, Z s (w s)) ≤ exp (active.card * q^2) := by
  have single (s) : ∑ a, W s a * exp (q * Z s a) ≤ exp (q^2) := by
    calc
      _ ≤ ∑ a, W s a * (1 + q * Z s a + q^2) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (hw s a)
        have hb := bound s a
        have hm : |q * Z s a| ≤ |q| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
        have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hm.trans hq))).2
        have hs := sq_le_sq.mpr hm
        linarith
      _ = 1 + q^2 := by
        simp_rw [mul_add, mul_one, show ∀ a, W s a * (q * Z s a) = q * (W s a * Z s a) by intro; ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, norm, center]; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (q^2)]
  simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s a => W s a * exp (q * Z s a))]
  calc
    _ ≤ ∏ s, (if s ∈ active then exp (q^2) else 1) := by
      apply Finset.prod_le_prod (fun s _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw s a) (exp_pos _).le)
      intro s _; by_cases h : s ∈ active
      · simpa [h] using single s
      · rw [if_neg h,← norm s]
        apply Finset.sum_le_sum; intro a _
        by_cases ha : W s a=0
        · simp [ha]
        · simp [off s h a ha]
    _ = _ := by simp [← Finset.prod_filter, Real.exp_nat_mul]

theorem sparseTail (q d : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ w : Fin t → A, (∏ s, W s (w s)) *
      (if d ≤ |∑ s, Z s (w s)| then 1 else 0)) ≤ 2 * exp (active.card*q^2-q*d) := by
  let S := fun w : Fin t → A => ∑ s, Z s (w s)
  let P := fun w : Fin t → A => ∏ s, W s (w s)
  have mom (v : ℝ) (hv : |v| ≤ 1) :
      (∑ w, P w * exp (v*S w)) ≤ exp (active.card*v^2) := sparseMoment W Z hw norm center bound active off v hv
  have H (w) : (if d ≤ |S w| then (1:ℝ) else 0) ≤
      (exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d)) := by
    split_ifs with h
    · rw [le_abs] at h
      rcases h with h | h
      · have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)
        have he := mul_le_mul_of_nonneg_right hh (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos ((-q)*S w)).le (exp_pos (-(q*d))).le]
      · have hh : q*d ≤ (-q)*S w := by nlinarith [mul_nonneg hq (show 0 ≤ -S w-d by linarith)]
        have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos (q*S w)).le (exp_pos (-(q*d))).le]
    · positivity
  calc
    _ ≤ ∑ w, P w * ((exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d))) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (H w) (Finset.prod_nonneg fun s _ => hw s _)
    _ = ((∑ w, P w * exp (q*S w)) + ∑ w, P w * exp ((-q)*S w)) * exp (-(q*d)) := by
      simp only [← mul_assoc, mul_add, Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    _ ≤ (exp (active.card*q^2) + exp (active.card*q^2)) * exp (-(q*d)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact add_le_add (mom q (by rwa [abs_of_nonneg hq])) (by simpa using mom (-q) (by simpa [abs_of_nonneg hq]))
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring
end
end NoisyOWMPC.Concentration

namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] {t : ℕ}

/-- Conditioning on all fibre histograms costs only a polynomial factor. The
exponential moment counts positions with nonzero supported increments. -/
theorem sparse_shuffle_tail (d : Fin t → B) (x : Fin t → A) (V : Fin t → A → ℝ)
    (active : Finset (Fin t))
    (norm : ∀ s, ∑ a, partLaw d x (d s) a = 1)
    (center : ∀ s, ∑ a, partLaw d x (d s) a * V s a = 0)
    (bound : ∀ s a, |V s a| ≤ 1)
    (off : ∀ s ∉ active, ∀ a, partLaw d x (d s) a ≠ 0 → V s a=0)
    (q D : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    permMean d x (fun w => if D ≤ |∑ s,V s (w s)| then 1 else 0) ≤
      (t+1:ℝ)^(Fintype.card A*Fintype.card B) * (2*exp (active.card*q^2-q*D)) := by
  apply (perm_event_le d x _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Concentration.sparseTail _ _ (fun s a => by unfold partLaw TypeSize.empirical; positivity)
    norm center bound active off q D hq h1
end
end NoisyOWMPC.AccessGap

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset AccessGap TypeSize
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] {t : ℕ}

private theorem w_inv (d : Fin t → B) (p : Equiv.Perm (Fin t)) : presW d p⁻¹ = presW d p := by
  have inv (g : Equiv.Perm (Fin t)) (h : PresSets d g) : PresSets d g⁻¹ := by
    intro j; simpa using (h (g.symm j)).symm
  have eq : PresSets d p⁻¹ ↔ PresSets d p := ⟨fun h => by simpa using inv p⁻¹ h,inv p⟩
  simp [presW,eq]

private theorem actualLaw (fb : B → A) (d : Fin t → B) (x : Fin t → A) (s : Fin t) (a : A) :
    empiricalKernel fb d x (d s) a = partLaw d x (d s) a := by
  have non : obsCount d (d s) ≠ 0 := by
    unfold obsCount; apply Nat.ne_of_gt; apply card_pos.mpr; exact ⟨s,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [empiricalKernel,if_neg non]; simp [partLaw,empirical,local_count,accWeight,pairCount,obsCount,AccessGap.Part,Fintype.card_subtype,and_comm]

theorem shuffle_center (d : Fin t → B) (x : Fin t → A) (F : Fin t → A → ℝ) :
    permMean d x (fun w => ∑ s,F s (w s)) = ∑ s,∑ a,partLaw d x (d s) a*F s a := by
  cases isEmpty_or_nonempty (Fin t) with
  | inl h => simp [permMean]
  | inr h =>
    let fb : B → A := fun _ => x (Classical.choice h)
    unfold permMean
    conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin t)))]
    change (∑ p : Equiv.Perm (Fin t),presW d p⁻¹ * ∑ s,F s (x (p s))) = _
    simp_rw [w_inv]
    rw [shuffle_additive_mean fb]
    simp_rw [actualLaw]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset AccessGap TypeSize Real
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] {t : ℕ}

theorem sparse_centered_shuffle (d : Fin t → B) (x : Fin t → A) (F : Fin t → A → ℝ)
    (active : Finset (Fin t)) (rangeF : ∀ s a, |F s a| ≤ 1)
    (off : ∀ s ∉ active, ∀ r, d r=d s → F s (x r)=0)
    (q D : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    let μ := permMean d x (fun w => ∑ s,F s (w s))
    permMean d x (fun w => if D ≤ |(∑ s,F s (w s))-μ| then 1 else 0) ≤
      (t+1:ℝ)^(Fintype.card A*Fintype.card B) * (2*exp (active.card*q^2-q*(D/2))) := by
  dsimp only
  let W := fun s => partLaw d x (d s)
  let m := fun s => ∑ a,W s a*F s a
  let V := fun s a => (F s a-m s)/2
  have hw s a : 0 ≤ W s a := by dsimp [W,partLaw,empirical]; positivity
  have norm s : ∑ a,W s a=1 := by
    haveI : Nonempty (AccessGap.Part d (d s)) := ⟨⟨s,rfl⟩⟩
    dsimp [W,partLaw,empirical]; rw [← sum_div,← Nat.cast_sum]
    have H : ∑ a,count (localWord d x (d s)) a = Fintype.card (AccessGap.Part d (d s)) := by
      simpa [count] using Fintype.sum_fiberwise' (localWord d x (d s)) (fun _ => (1:ℕ))
    rw [H,div_self]; positivity
  have cent s : ∑ a,W s a*V s a=0 := by
    simp only [V,mul_div_assoc',mul_sub,← sum_div,sum_sub_distrib,← sum_mul,norm,one_mul,m,sub_self,zero_div]
  have small s : |m s| ≤ 1 := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [← norm s]; apply sum_le_sum; intro a _
    rw [abs_mul,abs_of_nonneg (hw s a)]
    exact mul_le_of_le_one_right (hw s a) (rangeF s a)
  have bound s a : |V s a| ≤ 1 := by
    dsimp only [V]; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := abs_sub_le (F s a) 0 (m s)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [rangeF s a,small s]
  have skip s (hs : s ∉ active) (a) (ha : W s a ≠ 0) : F s a=0 := by
    have nz : count (localWord d x (d s)) a ≠ 0 := by intro h; exact ha (by simp [W,partLaw,empirical,h])
    obtain ⟨⟨⟨r,hr⟩,hx⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero nz)
    exact (show x r=a from hx) ▸ off s hs r hr
  have vanish s (hs : s ∉ active) a (ha : W s a ≠ 0) : V s a=0 := by
    have zero : m s=0 := by
      apply sum_eq_zero; intro b _
      by_cases h : W s b=0
      · simp [h]
      · simp [skip s hs b h]
    simp [V,skip s hs a ha,zero]
  have h := sparse_shuffle_tail d x V active norm cent bound vanish q (D/2) hq h1
  rw [shuffle_center]
  convert h using 1
  congr 1; funext w
  have eq : (∑ s,V s (w s)) = ((∑ s,F s (w s))-(∑ s,m s))/2 := by simp [V,← sum_div,sum_sub_distrib]
  rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp [m,W,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset AccessGap Real
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (apx : ℕ → ∀ j,X → Y j → ℚ) (β : ∀ j,X → Y j → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

/-- A single failing expected histogram cell suffices to bound column mass,
even when the score margin does not exclude the query. -/
theorem column_check_tail (θ : RelSec X M l) (data : Fin (nRel X M l) → ∀ j,Y j)
    (j : Fin (M l)) (u : Fin (tRel X M l) → Y i) (x : X) (z : Y i)
    (q D : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    let t := tRel X M l
    let d := rowOf data j
    let T := (θ j).1
    let n := (univ.filter fun s => (T s).1=x).card
    let F := fun (s : Fin t) (a : X × Bool) => if a.1=x ∧ u s=z then (1:ℝ) else 0
    let ν := permMean d T (fun w => ∑ s,F s (w s))
    D + aTol t ≤ |ν - n*(apx l i x z:ℝ)| →
    columnMass C apx β M i l θ data j u ≤ (t+1:ℝ)^(Fintype.card (X × Bool)*Fintype.card (∀ a,Y a)) *
      (2*exp ((t:ℝ)*q^2-q*(D/2))) := by
  intro t d T n F ν far
  have b s a : |F s a| ≤ 1 := by dsimp [F]; split <;> norm_num
  have tail := sparse_centered_shuffle d T F univ b (by simp) q D hq h1
  dsimp only at tail
  rw [card_univ,Fintype.card_fin] at tail
  apply le_trans _ tail
  unfold columnMass permMean
  apply sum_le_sum; intro p _
  apply mul_le_mul_of_nonneg_left _ (by unfold presW; split <;> positivity)
  dsimp only
  split_ifs with pass big <;> try norm_num
  exfalso; apply big
  let w := permRow p T
  have nSame : (univ.filter fun s => (w s).1=x).card=n := by
    unfold n; simp only [card_filter]; rw [← Equiv.sum_comp p]; simp [w,permRow]
  have chk := pass.1.2 x z
  change |((univ.filter fun s => (w s).1=x ∧ u s=z).card:ℚ) -
    ((univ.filter fun s => (w s).1=x).card:ℚ)*apx l i x z| ≤ (aTol t:ℚ) at chk
  rw [nSame] at chk
  have realChk : |((univ.filter fun s => (w s).1=x ∧ u s=z).card:ℝ) -
    (n:ℝ)*(apx l i x z:ℝ)| ≤ (aTol t:ℝ) := by exact_mod_cast chk
  have eq : (∑ s,F s (w s)) = ((univ.filter fun s => (w s).1=x ∧ u s=z).card:ℝ) := by
    simp [F]; congr 1
  change D ≤ |(∑ s,F s (w s))-ν|
  rw [← eq] at realChk
  have tri := abs_sub_le ν (∑ s,F s (w s)) ((n:ℝ)*(apx l i x z:ℝ))
  rw [abs_sub_comm ν (∑ s,F s (w s))] at tri
  linarith
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset AccessGap
noncomputable section
variable {X Y Z : Type} [Fintype Y] [Fintype Z] {t : ℕ}

theorem shuffle_cell_mean (fb : Y → Z) (d : Fin t → Y) (θ : Fin t → X × Bool)
    (u : Fin t → Z) (x : X) (z : Z) :
    permMean d θ (fun w => ∑ s, if (w s).1=x ∧ u s=z then (1:ℝ) else 0) =
      ∑ y,(pairCount (fun s => (θ s).1) d x y:ℝ)*empiricalKernel fb d u y z := by
  let F := fun r (a : Z) => if (θ r).1=x ∧ a=z then (1:ℝ) else 0
  have eq p : (∑ s,if (permRow p θ s).1=x ∧ u s=z then (1:ℝ) else 0) =
      ∑ r,F r (u (p r)) := by
    rw [← Equiv.sum_comp p]; simp [F,permRow]
  unfold permMean; dsimp only; simp_rw [eq]
  rw [shuffle_additive_mean fb]
  unfold pairCount
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun y s =>
    (if (θ s).1=x ∧ d s=y then (1:ℝ) else 0)*empiricalKernel fb d u y z)]
  apply sum_congr rfl; intro r _
  by_cases h : (θ r).1=x <;> simp [F,h,mul_ite,ite_mul]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {X Y Z : Type} [Fintype Y] [Fintype Z]

/-- Compare a theoretical output marginal to one observed column. Here n is the
reference joint histogram and c is the column's input/output histogram. The
second error measures the deviation of c from the fibre-averaged histogram. -/
theorem defect_of_count_errors
    (P : X → Y → ℝ) (T : X → Z → ℝ) (K : Y → Z → ℝ) (st : IsStoch K)
    (N : X → ℝ) (n : X → Y → ℝ) (c : X → Z → ℝ) (r q a : ℝ)
    (hN : ∀ x, 0 ≤ N x)
    (ref : ∀ x y, |N x * P x y - n x y| ≤ r)
    (col : ∀ x z, |(∑ y,n x y * K y z) - c x z| ≤ q)
    (chk : ∀ x z, |c x z - N x * T x z| ≤ a) (x : X) (z : Z) :
    N x * |(∑ y,P x y * K y z) - T x z| ≤ Fintype.card Y*r+q+a := by
  have one y : K y z ≤ 1 := (single_le_sum (fun j _ => st.1 y j) (mem_univ z)).trans_eq (st.2 y)
  have cells : |∑ y,(N x * P x y - n x y) * K y z| ≤ Fintype.card Y*r := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _y : Y,r := by
        apply sum_le_sum; intro y _
        rw [abs_mul,abs_of_nonneg (st.1 y z)]
        exact (mul_le_mul_of_nonneg_right (ref x y) (st.1 y z)).trans
          (by simpa using mul_le_mul_of_nonneg_left (one y) ((abs_nonneg _).trans (ref x y)))
      _ = _ := by simp
  let A := ∑ y,(N x * P x y - n x y) * K y z
  let B := (∑ y,n x y * K y z) - c x z
  let D := c x z - N x * T x z
  have splitSum : N x*((∑ y,P x y*K y z)-T x z)=A+B+D := by
    simp only [A,B,D,mul_sub,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]; ring
  rw [← abs_of_nonneg (hN x),← abs_mul,splitSum]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add cells (col x z))) (chk x z))
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset AccessGap Real
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (apx : ℕ → ∀ j,X → Y j → ℚ) (β : ∀ j,X → Y j → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

theorem column_tail_of_marginal_defect (θ : RelSec X M l) (data : Fin (nRel X M l) → ∀ j,Y j)
    (j : Fin (M l)) (u : Fin (tRel X M l) → Y i) (r D q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    let t := tRel X M l
    let d := rowOf data j
    let T := (θ j).1
    let N := fun x => ((univ.filter fun s => (T s).1=x).card:ℝ)
    let n := fun x y => (pairCount (fun s => (T s).1) d x y:ℝ)
    let K := empiricalKernel (fun y => y i) d u
    (∀ x y, |N x*jointP C x y-n x y| ≤ r) →
    (∃ x z,Fintype.card (∀ j,Y j)*r + (aTol t+D) <
      N x*|(∑ y,jointP C x y*K y z)-(apx l i x z:ℝ)|) →
    columnMass C apx β M i l θ data j u ≤ (t+1:ℝ)^(Fintype.card (X × Bool)*Fintype.card (∀ a,Y a)) *
      (2*exp ((t:ℝ)*q^2-q*(D/2))) := by
  intro t d T N n K ref large
  let c := fun x z => ∑ y,n x y*K y z
  obtain ⟨x,z,far⟩ : ∃ x z, D + aTol t ≤ |c x z - N x*(apx l i x z:ℝ)| := by
    by_contra! near
    obtain ⟨x,z,hxz⟩ := large
    have chk a b : |c a b-N a*(apx l i a b:ℝ)| ≤ D + aTol t := (near a b).le
    have h := defect_of_count_errors (jointP C) (fun a b => (apx l i a b:ℝ)) K
      (empirical_stochastic _ _ _) N n c r 0 (D+aTol t) (fun a => Nat.cast_nonneg _) ref
      (fun a b => by simp [c]) chk x z
    linarith
  apply column_check_tail C apx β M i l θ data j u x z q D hq h1
  dsimp only
  rw [shuffle_cell_mean (fun y => y i)]
  exact far
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (apx : ℕ → ∀ i,X → Y i → ℚ) (β : ∀ i,X → Y i → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

theorem column_zero_of_few_sensitive (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j)
    (j : Fin (M l)) (u : Fin (tRel X M l) → Y i)
    (rej : rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1)
    (few : (univ.filter fun s => ∃ r, rowOf d j r = rowOf d j s ∧
      β i ((θ j).1 r).1 (rowOf d j s i) ≠ β i ((θ j).1 r).1 (u s)).card < bMar (tRel X M l)) :
    columnMass C apx β M i l θ d j u = 0 := by
  unfold columnMass; apply sum_eq_zero; intro π _
  by_cases ok : PresSets (rowOf d j) π
  · have fail : ¬ accepts (M:=M) (l:=l) C apx β i (permRow π (θ j).1) u := by
      intro pass
      have big := passing_requires_changes C apx β M l i (θ j).1 (rowOf d j) u π ok rej pass
      apply (Nat.not_le_of_lt few) (big.trans (card_le_card ?_))
      intro s hs
      have h := (mem_filter.mp hs).2
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      refine ⟨π.symm s,?_,h⟩
      simpa using (ok (π.symm s)).symm
    simp [fail]
  · simp [presW,ok]

theorem column_zero_of_close (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j)
    (j : Fin (M l)) (u : Fin (tRel X M l) → Y i)
    (rej : rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1)
    (near : (univ.filter fun s => rowOf d j s i ≠ u s).card < bMar (tRel X M l)) :
    columnMass C apx β M i l θ d j u = 0 := by
  unfold columnMass; apply sum_eq_zero; intro π _
  by_cases ok : PresSets (rowOf d j) π
  · have fail : ¬ accepts (M:=M) (l:=l) C apx β i (permRow π (θ j).1) u := by
      intro pass
      have big := passing_requires_changes C apx β M l i (θ j).1 (rowOf d j) u π ok rej pass
      apply (Nat.not_le_of_lt near) (big.trans (card_le_card ?_))
      intro s hs; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      intro equ; exact (mem_filter.mp hs).2 (congrArg _ equ)
    simp [fail]
  · simp [presW,ok]
end
end NoisyOWMPC.ReleaseRecovery


end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (i : Fin k) (β : X → Y i → Bool)

def sensitiveCount {t : ℕ} (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j) (u : Fin t → Y i) :=
  (univ.filter fun s => ∃ r,d r=d s ∧ β (θ r).1 (d s i) ≠ β (θ r).1 (u s)).card

/-- The same channel constant handles all row lengths, reference observations and queries.
Every position counted here could change a bit under some observation-preserving shuffle. -/
theorem sensitive_count_rate (hβ : NoisePreservingAt C i β) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (t : ℕ) (θ : Fin t → X × Bool) (d : Fin t → ∀ j,Y j)
      (u : Fin t → Y i), (∀ s,0 < jointP C (θ s).1 (d s)) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x z, |(∑ y,jointP C x y * empiricalKernel (fun y => y i) d u y z) - (C i).P x z| ≤ ε) →
      (sensitiveCount i β θ d u:ℝ) ≤ (t:ℝ)*H*ε := by
  obtain ⟨H,hH,bound⟩ := approximate_noise_preservation C i β hβ
  refine ⟨H,hH,?_⟩
  intro t θ d u supp ε hε he
  let B := unsafePair C i β
  let K := empiricalKernel (fun y => y i) d u
  have le : sensitiveCount i β θ d u ≤ (univ.filter fun s => B (d s) (u s)).card := by
    apply card_le_card; intro s hs
    obtain ⟨r,hr,hb⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _, (θ r).1,hr ▸ supp r,Ne.symm hb⟩
  have eq := empirical_count B d u
  rw [eq] at le
  calc
    _ ≤ ((∑ y,∑ z,if B y z then pairCount d u y z else 0 : ℕ):ℝ) := by exact_mod_cast le
    _ ≤ t * transitionMass B K := by
      unfold transitionMass; push_cast; simp_rw [mul_sum]
      apply sum_le_sum; intro y _; apply sum_le_sum; intro z _
      by_cases h : B y z
      · simpa only [if_pos h] using pair_le_kernel (fun y => y i) d u y z
      · simp [h]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bound K (empirical_stochastic _ d u) ε hε he) (Nat.cast_nonneg _)
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]
variable (C : ∀ i,DMC X (Y i)) (i : Fin k) (β : ∀ j,X → Y j → Bool)

/-- On a supported rejected row, a sufficiently small marginal defect rules out
acceptance by every observation-preserving permutation. -/
theorem column_zero_of_small_defect (hβ : NoisePreservingAt C i (β i)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (apx : ℕ → ∀ j,X → Y j → ℚ) (M : ℕ → ℕ) (l : ℕ)
      (θ : RelSec X M l) (d : Fin (nRel X M l) → ∀ j,Y j) (j : Fin (M l))
      (u : Fin (tRel X M l) → Y i) (ε : ℝ), 0 ≤ ε →
      (∀ s,0 < jointP C ((θ j).1 s).1 (rowOf d j s)) →
      rowLabel C apx β i l (θ j).1 (fun s => rowOf d j s i) = 1 →
      (∀ x z, |(∑ y,jointP C x y * empiricalKernel (fun y => y i) (rowOf d j) u y z) -
        (C i).P x z| ≤ ε) →
      (tRel X M l:ℝ)*H*ε < bMar (tRel X M l) → columnMass C apx β M i l θ d j u = 0 := by
  obtain ⟨H,hH,bound⟩ := sensitive_count_rate C i (β i) hβ
  refine ⟨H,hH,?_⟩
  intro apx M l θ d j u ε he supp rej defect small
  apply column_zero_of_few_sensitive C apx β M i l θ d j u rej
  have few := (bound _ (θ j).1 (rowOf d j) u supp ε he defect).trans_lt small
  exact_mod_cast few
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset AccessGap Real
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (apx : ℕ → ∀ j,X → Y j → ℚ) (β : ∀ j,X → Y j → Bool)
    (M : ℕ → ℕ) (i : Fin k) (l : ℕ)

theorem rejected_column_tail (θ : RelSec X M l) (data : Fin (nRel X M l) → ∀ j,Y j)
    (j : Fin (M l)) (u : Fin (tRel X M l) → Y i)
    (rej : rowLabel C apx β i l (θ j).1 (fun s => rowOf data j s i)=1)
    (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    let d := rowOf data j
    let T := (θ j).1
    let t := tRel X M l
    let μ := kernelDrift i (β i) (signedCell T d) (empiricalKernel (fun y => y i) d u)
    columnMass C apx β M i l θ data j u ≤ (t+1:ℝ)^(Fintype.card (X × Bool)*Fintype.card (∀ a,Y a)) *
      (2*exp ((sensitiveCount i (β i) T d u:ℝ)*q^2-q*((bMar t-μ)/2))) := by
  dsimp only
  let d := rowOf data j
  let T := (θ j).1
  let v := fun s => d s i
  let bit := fun (b : Bool) => if b then (1:ℝ) else 0
  let F := fun s (a : X × Bool) => (if a.2 then (1:ℝ) else -1) *
    (bit (β i a.1 (u s))-bit (β i a.1 (v s)))
  let active := univ.filter (fun s => ∃ r,d r=d s ∧ β i (T r).1 (v s) ≠ β i (T r).1 (u s))
  let μ := kernelDrift i (β i) (signedCell T d) (empiricalKernel (fun y => y i) d u)
  have raw (w : Fin (tRel X M l) → X × Bool) :
      (∑ s,F s (w s)) = (relScore (β i) w u:ℝ) - (relScore (β i) w v:ℝ) := by
    unfold relScore; push_cast; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro s _; simp [F,bit,mul_sub]
  have avg : permMean d T (fun w => ∑ s,F s (w s))=μ := by
    unfold μ; rw [← shuffle_score_drift]; unfold permMean
    apply sum_congr rfl; intro p _
    by_cases h : PresSets d p
    · dsimp only
      rw [raw (permRow p T),score_preserved (β i) T d (fun y => y i) p h]
    · simp [presW,h]
  have bound s a : |F s a| ≤ 1 := by
    dsimp only [F,bit]; split <;> split <;> split <;> norm_num
  have off s (hs : s ∉ active) r (eq : d r=d s) : F s (T r)=0 := by
    have same : β i (T r).1 (v s)=β i (T r).1 (u s) := by
      by_contra ne; exact hs (mem_filter.mpr ⟨mem_univ _,r,eq,ne⟩)
    simp [F,same]
  have tail := sparse_centered_shuffle d T F active bound off q ((bMar (tRel X M l):ℝ)-μ) hq h1
  dsimp only at tail; rw [avg] at tail
  apply le_trans _ tail
  unfold columnMass permMean
  apply sum_le_sum; intro p _
  by_cases h : PresSets d p
  · apply mul_le_mul_of_nonneg_left _ (by unfold presW; split <;> positivity)
    dsimp only
    split_ifs with pass big <;> try norm_num
    exfalso; apply big
    have low : relScore (β i) T v ≤ -(bMar (tRel X M l):ℤ) := by
      unfold rowLabel at rej; split_ifs at rej <;> simp_all [T,v,d]
    have pos := pass.2
    rw [raw,score_preserved (β i) T d (fun y => y i) p h]
    apply le_trans _ (le_abs_self _)
    have hpos : (0:ℝ) ≤ relScore (β i) (permRow p T) u := by exact_mod_cast pos
    have hlow : (relScore (β i) T v:ℝ) ≤ -(bMar (tRel X M l):ℝ) := by exact_mod_cast low
    linarith
  · change presW d p * _ ≤ presW d p * _
    simp [presW,h]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset Real
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ j,Fintype (Y j)]
variable (C : ∀ j,DMC X (Y j)) (i : Fin k) (β : ∀ j,X → Y j → Bool)

def columnEnvelope (X Y : Type) [Fintype X] [Fintype Y] (t : ℕ) (Hs Hd r ε qs qc D : ℝ) :=
  (t+1:ℝ)^(Fintype.card (X × Bool)*Fintype.card Y) * (2 * exp (max
    ((t:ℝ)*Hs*ε*qs^2 - qs*((bMar t-(Fintype.card X:ℝ)*(2*r)*(Hd*ε))/2))
    ((t:ℝ)*qc^2 - qc*(D/2))))

theorem regular_column_bound (hβ : NoisePreservingAt C i (β i)) :
    ∃ Hs Hd : ℝ, 0 ≤ Hs ∧ 0 ≤ Hd ∧
    ∀ (apx : ℕ → ∀ j,X → Y j → ℚ), IsApx C apx →
    ∀ (M : ℕ → ℕ) (l : ℕ) (θ : RelSec X M l) (data : Fin (nRel X M l) → ∀ j,Y j)
      (j : Fin (M l)) (u : Fin (tRel X M l) → Y i) (r ε qs qc D : ℝ),
    0 ≤ qs → qs ≤ 1 → 0 ≤ qc → qc ≤ 1 → 0 ≤ r → 0 ≤ ε → 1 ≤ M l →
    (∀ s,0 < jointP C ((θ j).1 s).1 (rowOf data j s)) →
    strataGood C (θ j).1 (rowOf data j) r →
    rowLabel C apx β i l (θ j).1 (fun s => rowOf data j s i)=1 →
    (Fintype.card (∀ j,Y j):ℝ)*(2*r)+(aTol (tRel X M l)+D) ≤
      2*(M l:ℝ)^8*(ε-2^(-(l:ℤ))) →
    columnMass C apx β M i l θ data j u ≤ columnEnvelope X (∀ j,Y j) (tRel X M l) Hs Hd r ε qs qc D := by
  obtain ⟨Hs,hs,rate⟩ := sensitive_count_rate C i (β i) hβ
  obtain ⟨Hd,hd,drift⟩ := kernel_drift_rate C i (β i) hβ
  refine ⟨Hs,Hd,hs,hd,?_⟩
  intro apx hapx M l θ data j u r ε qs qc D hqs sq hqc cq hr he hm supp good rej gap
  let T := (θ j).1
  let d := rowOf data j
  let t := tRel X M l
  let K := empiricalKernel (fun y => y i) d u
  have pair := simultaneous_histograms C T d (θ j).2 good
  by_cases near : ∀ x z, |(∑ y,jointP C x y*K y z)-(C i).P x z| ≤ ε
  · have count := rate t T d u supp ε he near
    have support x y (nz : signedCell T d x y ≠ 0) : 0 < jointP C x y := by
      by_contra none; apply nz; unfold signedCell; apply sum_eq_zero; intro s _
      split
      · rename_i eq; obtain ⟨h,g⟩ := eq
        have pos := supp s; change 0 < jointP C (T s).1 (d s) at pos
        rw [h,g] at pos; contradiction
      · rfl
    have mu := (le_abs_self _).trans (drift _ (2*r) (by linarith) support (fun x y => (pair x y).2)
      K (empirical_stochastic _ _ _) ε he near)
    apply (rejected_column_tail C apx β M i l θ data j u rej qs hqs sq).trans
    unfold columnEnvelope
    gcongr
    apply le_trans _ (le_max_left _ _)
    gcongr
  · push_neg at near
    obtain ⟨x,z,hxz⟩ := near
    have up := (hapx.1 l i x z).2
    have lo := (hapx.1 l i x z).1
    have tri := abs_sub_le (∑ y,jointP C x y*K y z) (apx l i x z:ℝ) ((C i).P x z)
    rw [abs_of_nonneg (sub_nonneg.mpr lo)] at tri
    have big : ε-2^(-(l:ℤ)) < |(∑ y,jointP C x y*K y z)-(apx l i x z:ℝ)| := by linarith
    have mpos : 0 < (M l:ℝ) := by exact_mod_cast (by omega : 0 < M l)
    have large := gap.trans_lt (mul_lt_mul_of_pos_left big (by positivity : 0 < 2*(M l:ℝ)^8))
    have check := column_tail_of_marginal_defect C apx β M i l θ data j u (2*r) D qc hqc cq
      (fun x y => (pair x y).1) ⟨x,z,by
        have n := balanced_input_count T (θ j).2 x
        change _ < (obsCount (fun s => (T s).1) x:ℝ)*_
        rw [n]; push_cast; exact large⟩
    apply check.trans
    unfold columnEnvelope; gcongr; exact le_max_right _ _
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Real
theorem amplification_remainder (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ)*(1/2:ℝ)^(m^8+1) ≤ (m:ℝ)^(-(1/10:ℝ)) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have h2 : m^2 ≤ m^8 := Nat.pow_le_pow_right hm (by decide)
  have ex : m*2 ≤ m^8+1 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
    nlinarith [Nat.zero_le (a^2)]
  have big : m^2 ≤ 2^(m^8+1) := by
    calc
      _ ≤ (2^m)^2 := Nat.pow_le_pow_left (m.lt_two_pow_self.le) 2
      _ = 2^(m*2) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ex
  have hr : (m:ℝ)^2 ≤ (2:ℝ)^(m^8+1) := by exact_mod_cast big
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le m1 (by norm_num : (-1:ℝ) ≤ -(1/10:ℝ)))
  rw [Real.rpow_neg_one, ← one_div,le_div_iff₀ mp,div_pow,one_pow]
  field_simp
  nlinarith only [hr]

end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Real
/-- It suffices to bound an event of the honest secret and observation alone: a rejected row
admits a fixed query whose one-permutation acceptance rate exceeds the explicit threshold. -/
theorem construction_of_exceptional_reference {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i))
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hGr : IsA8Family Gr 8 (2 / 5))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (rare_reference : ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      exceptionalMass C apx β M i lam (gRel Gr M lam) ≤
       K * (M lam : ℝ) ^ (-(1 / 10 : ℝ))) :
    ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z =>
          (releaseTest C apx β M i Gr).H lam z.1 = false ∧ ∃ w,
            (releaseTest C apx β M i Gr).test lam
              ((releaseTest C apx β M i Gr).recons lam z.1 z.2) w = true ∧
            z.2 ∉ (releaseTest C apx β M i Gr).recov lam z.1 w) ≤
        K * (M lam : ℝ) ^ (-(1 / 10 : ℝ)) := by
  apply construction_of_overflow_tail C β i hβ Gr hGr apx hapx
  obtain ⟨K,H⟩ := rare_reference
  refine ⟨K+1,?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,?_⟩
  intro l hl
  have hm1 : 1 ≤ M l := (hm.2 l).1.elim fun a ha => by omega
  rw [add_mul,one_mul]
  exact (overflow_from_columns C apx β M i l Gr).trans (add_le_add (hn l hl) (amplification_remainder _ hm1))
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Finset Real
noncomputable section
set_option maxHeartbeats 1500000 in
theorem construction_of_numeric_envelope {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i))
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hGr : IsA8Family Gr 8 (2 / 5))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (numeric : ∀ Hs Hd : ℝ, 0 ≤ Hs → 0 ≤ Hd → ∀ M : ℕ → ℕ, AdmissibleM M →
      ∃ n : ℕ, ∀ l ≥ n, ∃ ε qs qc D : ℝ, 0 ≤ qs ∧ qs ≤ 1 ∧ 0 ≤ qc ∧ qc ≤ 1 ∧ 0 ≤ ε ∧
        (Fintype.card (∀ j,Y j):ℝ)*(2*refRadius X (M l))+(aTol (tRel X M l)+D) ≤
          2*(M l:ℝ)^8*(ε-2^(-(l:ℤ))) ∧
        columnEnvelope X (∀ j,Y j) (tRel X M l) Hs Hd (refRadius X (M l)) ε qs qc D ≤
          threshold X (Y i) (M l) (gRel Gr M l).h) :
    ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z =>
          (releaseTest C apx β M i Gr).H lam z.1 = false ∧ ∃ w,
            (releaseTest C apx β M i Gr).test lam
              ((releaseTest C apx β M i Gr).recons lam z.1 z.2) w = true ∧
            z.2 ∉ (releaseTest C apx β M i Gr).recov lam z.1 w) ≤
        K * (M lam : ℝ) ^ (-(1 / 10 : ℝ)) := by
  obtain ⟨Hs,Hd,hs,hd,bound⟩ := regular_column_bound C i β hβ
  apply construction_of_exceptional_reference C β i hβ Gr hGr apx hapx
  let A := (Fintype.card (X × Bool):ℝ)*Fintype.card (∀ j,Y j)
  refine ⟨2*A,?_⟩
  intro M hm
  obtain ⟨n,hn⟩ := numeric Hs Hd hs hd M hm
  refine ⟨n,?_⟩
  intro l hl
  obtain ⟨ε,qs,qc,D,hqs,sq,hqc,cq,he,gap,env⟩ := hn l hl
  have m1 : 1 ≤ M l := by obtain ⟨b,hb⟩ := (hm.2 l).1; omega
  let m : ℝ := M l
  have one : 1 ≤ m := by dsimp [m]; exact_mod_cast m1
  have mp : 0 < m := by linarith
  apply le_trans _ ((outer_strata_rate C apx β M i l m1).trans ?_)
  · unfold exceptionalMass; apply sum_le_sum; intro θ _; apply sum_le_sum; intro d _
    by_cases zero : outerWeight C apx β M i l θ d=0
    · simp [zero]
    have supp j s : 0 < jointP C ((θ j).1 s).1 (rowOf d j s) := by
      apply lt_of_le_of_ne (prod_nonneg fun a _ => (C a).nonneg _ _) _
      intro bad; apply zero; unfold outerWeight; apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ (finProdFinEquiv (j,s)))
      simpa [releaseHalf,rowOf,jointP] using bad.symm
    have inc (ev : exceptionalQuery C apx β M i l (gRel Gr M l) θ d) :
        ∃ j, ¬ strataGood C (θ j).1 (rowOf d j) (refRadius X (M l)) := by
      obtain ⟨j,rej,u,large⟩ := ev
      refine ⟨j,fun good => (not_lt_of_ge ((bound apx hapx M l θ d j u _ ε qs qc D
        hqs sq hqc cq (by unfold refRadius; positivity) he m1 (supp j) good rej gap).trans env)) large⟩
    have non : 0 ≤ outerWeight C apx β M i l θ d := mul_nonneg (by unfold unifW; positivity)
      (prod_nonneg fun s _ => prod_nonneg fun j _ => (C j).nonneg _ _)
    apply mul_le_mul_of_nonneg_left _ non
    by_cases ev : exceptionalQuery C apx β M i l (gRel Gr M l) θ d
    · rw [if_pos ev,if_pos (inc ev)]
    · rw [if_neg ev]; split <;> norm_num
  · change m*(A*(2*exp (-(m^2)))) ≤ 2*A*m^(-(1/10:ℝ))
    have e : exp (-(m^2))*m^2 ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      linarith [add_one_le_exp (m^2)]
    have small : m*exp (-(m^2)) ≤ m⁻¹ := by
      rw [← one_div,le_div_iff₀ mp]; nlinarith only [e]
    have conv : m⁻¹ ≤ m^(-(1/10:ℝ)) := by
      rw [← Real.rpow_neg_one]; apply Real.rpow_le_rpow_of_exponent_le one; norm_num
    have h := mul_le_mul_of_nonneg_left (small.trans conv) (by dsimp [A]; positivity : 0 ≤ 2*A)
    linarith only [h]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Classical Real Filter
noncomputable section

theorem margin_scales (c m : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    (aTol (c*m^8):ℝ) ≤ ((c:ℝ)+1)*(m:ℝ)^5 ∧ (m:ℝ)^3 ≤ bMar (c*m^8) := by
  have cm : (1:ℝ) ≤ c := by exact_mod_cast hc
  have mm : (1:ℝ) ≤ m := by exact_mod_cast hm
  have scale (p : ℝ) : ((c*m^8:ℕ):ℝ)^p = (c:ℝ)^p * (m:ℝ)^(8*p) := by
    push_cast; rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast (m:ℝ) 8,← Real.rpow_mul (by positivity)]
    norm_num
  constructor
  · apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((c*m^8:ℕ):ℝ)^((11:ℝ)/20))).le.trans
    rw [scale]
    have h : (c:ℝ)^((11:ℝ)/20) ≤ c := by simpa using Real.rpow_le_rpow_of_exponent_le cm (show (11:ℝ)/20 ≤ 1 by norm_num)
    have h' : (m:ℝ)^(8*((11:ℝ)/20)) ≤ (m:ℝ)^5 := by
      rw [← Real.rpow_natCast (m:ℝ) 5]; apply Real.rpow_le_rpow_of_exponent_le mm; norm_num
    nlinarith [mul_le_mul h h' (by positivity) (by positivity),one_le_pow₀ mm (n:=5)]
  · apply le_trans _ (Nat.le_ceil (((c*m^8:ℕ):ℝ)^((2:ℝ)/5)))
    rw [scale]
    have h : (m:ℝ)^3 ≤ (m:ℝ)^(8*((2:ℝ)/5)) := by
      rw [← Real.rpow_natCast (m:ℝ) 3]; apply Real.rpow_le_rpow_of_exponent_le mm; norm_num
    exact h.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow cm (by norm_num)))

/-- A polynomial number of columns and any fixed type-conditioning loss are
absorbed by exponential decay in the number of rows. -/
theorem graph_threshold_eventually (X A : Type) [Fintype X] [Fintype A] (c p e : ℕ)
    (a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ h ≤ m^e, (((c*m^8:ℕ):ℝ)+1)^p * (2*exp (-a*m)) ≤ threshold X A m h := by
  let L : ℝ := ((c:ℝ)+1)^p * 2 * (2*exp 1*alphabetFactor X A)
  have hA : 0 < alphabetFactor X A := by unfold alphabetFactor; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8*p+e:ℕ) a ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,H⟩ := eventually_atTop.mp (lim.eventually_lt_const (by positivity : (0:ℝ)<1/L))
  refine ⟨n+1,?_⟩
  intro m hm h hh
  have hm1 : 1 ≤ m := by omega
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have b := (H m (by omega)).le
  change (m:ℝ)^((8*p+e:ℕ):ℝ)*exp (-a*m) ≤ 1/L at b
  rw [Real.rpow_natCast,le_div_iff₀ hL,pow_add,pow_mul] at b
  have f : (((c*m^8:ℕ):ℝ)+1)^p ≤ (((c:ℝ)+1)*(m:ℝ)^8)^p := by
    apply pow_le_pow_left₀ (by positivity); push_cast; nlinarith [one_le_pow₀ one (n:=8)]
  have g : max 1 (h:ℝ) ≤ (m:ℝ)^e := max_le (one_le_pow₀ one) (by exact_mod_cast hh)
  unfold threshold; apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((((c:ℝ)+1)*(m:ℝ)^8)^p*(2*exp (-a*m))) * (2*exp 1*alphabetFactor X A*(m:ℝ)^e) := by gcongr
    _ ≤ 1 := by rw [mul_pow]; dsimp [L] at b; linarith only [b]
    _ ≤ _ := by push_cast; linarith [pow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) 8]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Real
noncomputable section

/-- Uniform finite-parameter estimates for the two branches of the column bound. -/
theorem tune_columns (c x y hs hd : ℝ) (hc : 1 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs0 : 0 ≤ hs) (hd0 : 0 ≤ hd) :
    ∃ a > (0:ℝ), ∃ n : ℕ, ∀ (m atol bt δ : ℝ), (n:ℝ) ≤ m → 1 ≤ m →
      atol ≤ (c+1)*m^5 → m^3 ≤ bt → δ*m^3 ≤ 1 →
      ∃ ε qs qc D : ℝ, 0 ≤ qs ∧ qs ≤ 1 ∧ 0 ≤ qc ∧ qc ≤ 1 ∧ 0 ≤ ε ∧
      y*(2*((c+1)*m^5))+(atol+D) ≤ 2*m^8*(ε-δ) ∧
      max (c*m^8*hs*ε*qs^2-qs*((bt-x*(2*((c+1)*m^5))*(hd*ε))/2))
        (c*m^8*qc^2-qc*(D/2)) ≤ -a*m := by
  let E := (2*y+6)*(c+1)+1
  let B := 8*(c*hs*E+1)
  let J := x*2*(c+1)*hd*E
  have cp : 0 < c := by linarith
  have ep : 0 < E := by dsimp [E]; positivity
  have B1 : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg (mul_nonneg cp.le hs0) ep.le]
  have bp : 0 < B := by linarith
  refine ⟨1/(8*B),by positivity,⌈2*J⌉₊,?_⟩
  intro m atol bt δ hn hm hat hbt hr
  have mp : 0 < m := by linarith
  have hJ : 2*J ≤ m := (Nat.le_ceil _).trans hn
  have pp : 0 < B*m^2 := by positivity
  have qs1 : 1/(B*m^2) ≤ 1 := (div_le_one pp).mpr
    (one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ hm))
  refine ⟨E/m^3,1/(B*m^2),1/m^3,4*(c+1)*m^5,by positivity,qs1,by positivity,
    (div_le_one (by positivity)).mpr (one_le_pow₀ hm),by positivity,?_,?_⟩
  · have eq : 2*m^8*(E/m^3-δ) = (2*E-2*(δ*m^3))*m^5 := by field_simp <;> ring
    rw [eq]
    have sc : y*(2*(c+1))+(c+1)+4*(c+1) ≤ 2*E-2*(δ*m^3) := by
      dsimp [E]; nlinarith [mul_nonneg hy (by linarith : 0 ≤ c+1)]
    nlinarith [mul_le_mul_of_nonneg_right sc (pow_nonneg mp.le 5)]
  · apply max_le
    · have drift : x*(2*((c+1)*m^5))*(hd*(E/m^3)) ≤ m^3/2 := by
        have eq : x*(2*((c+1)*m^5))*(hd*(E/m^3)) = J*m^2 := by dsimp [J]; field_simp <;> ring
        rw [eq]; nlinarith [mul_le_mul_of_nonneg_right hJ (sq_nonneg m)]
      have shift : m^3/4 ≤ (bt-x*(2*((c+1)*m^5))*(hd*(E/m^3)))/2 := by linarith
      apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left shift (by positivity : 0 ≤ 1/(B*m^2))) _)
      have eq : c*m^8*hs*(E/m^3)*(1/(B*m^2))^2 - 1/(B*m^2)*(m^3/4) =
          (c*hs*E-B/4)*m/B^2 := by field_simp <;> ring
      rw [eq,div_le_iff₀ (sq_pos_of_pos bp)]
      have back : -(1/(8*B))*m*B^2 = -(B/8)*m := by field_simp <;> ring
      rw [back]; apply mul_le_mul_of_nonneg_right _ mp.le; dsimp [B]; linarith
    · have eq : c*m^8*(1/m^3)^2 - (1/m^3)*(4*(c+1)*m^5/2) = -(c+2)*m^2 := by field_simp <;> ring
      rw [eq]
      have aa : 1/(8*B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right aa mp.le,mul_le_mul_of_nonneg_right hm mp.le,
        mul_nonneg cp.le (sq_nonneg m)]
end
end NoisyOWMPC.ReleaseRecovery

end

section
namespace NoisyOWMPC.ReleaseRecovery
open Filter Real
open scoped Topology
private theorem NoisyReleaseFullRecovery_rounding_eventually (D : ℕ) (M : ℕ → ℕ) (hm : PolyBounded M) :
    ∃ n : ℕ, ∀ l ≥ n, (D : ℝ)*(M l : ℝ)^8 * 2^(-(l:ℤ)) ≤ 1/2 := by
  obtain ⟨c,hc⟩ := hm
  let e := c*8
  let K : ℝ := D * (3:ℝ)^e
  have H := (tendsto_const_nhds (x := K)).mul (tendsto_pow_const_div_const_pow_of_one_lt e (r := 2) (by norm_num))
  have H' : ∀ᶠ l : ℕ in atTop, K*((l:ℝ)^e / 2^l) < 1/2 :=
    H.eventually_lt_const (by simp)
  obtain ⟨n,hn⟩ := eventually_atTop.mp H'
  refine ⟨n+1,fun l hl => ?_⟩
  have hl' : 1 ≤ l := by omega
  have hl'' : l+2 ≤ 3*l := by omega
  have hp : M l ^ 8 ≤ (3*l)^e := by
    dsimp [e]; rw [pow_mul]
    gcongr
    exact (hc l).trans (Nat.pow_le_pow_left hl'' _)
  have hr : (M l:ℝ)^8 ≤ (3:ℝ)^e*(l:ℝ)^e := by exact_mod_cast (by simpa [mul_pow] using hp : M l ^ 8 ≤ 3^e*l^e)
  have Hn := (hn l (by omega)).le
  rw [zpow_neg, zpow_natCast]
  calc
    _ ≤ (D:ℝ)*((3:ℝ)^e*(l:ℝ)^e)*(2^l)⁻¹ := by gcongr
    _ = K*((l:ℝ)^e/2^l) := by dsimp [K]; ring
    _ ≤ _ := Hn


end NoisyOWMPC.ReleaseRecovery
open NoisyOWMPC

/-- **Lemma 5.15 (Recoverability of the release test)** (Ishai, Lu, Zafar, STOC 2027 submission
(manuscript sha256 3a9569fa…), Lemma 5.15, p.28, in the setting of Lemma 5.10, p.26): "In the
seeded experiment of Construction 5.11,
`Pr_{st,σ}[H(st) = 0 and ∃ w : Q_{Recons(st,σ)}(w) = 1 and σ ∉ Rec(st, w)] ≤ δ_rel`,
`δ_rel = O(M^{−1/10})`."

Setting: receiver `i` with a bit `β_i` satisfying noise preservation (Definition 4.5), Construction
5.11 with the release expander of a family as in Corollary A.8 with `(c, γ) = (8, 2/5)` (p.26),
rational approximations `apx`, and every polynomial `M ≥ λ⁵` with `M + 1` a power of two.

**Formalization Note** `O(M^{−1/10})` is `K M^{−1/10}` for a constant `K` (depending on the channel,
`β`, the expander family and `apx`, not on `M`) and all large `λ`. -/
theorem solution {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i))
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hGr : IsA8Family Gr 8 (2 / 5))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx) :
    ∃ K : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      wprob ((releaseTest C apx β M i Gr).seedW lam) (fun z =>
          (releaseTest C apx β M i Gr).H lam z.1 = false ∧ ∃ w,
            (releaseTest C apx β M i Gr).test lam
              ((releaseTest C apx β M i Gr).recons lam z.1 z.2) w = true ∧
            z.2 ∉ (releaseTest C apx β M i Gr).recov lam z.1 w) ≤
        K * (M lam : ℝ) ^ (-(1 / 10 : ℝ)) := by
  classical
  apply ReleaseRecovery.construction_of_numeric_envelope C β i hβ Gr hGr apx hapx
  intro hs hd hhs hhd M hm
  haveI : Nonempty X := ⟨hβ.1.choose⟩
  let c := 2*Fintype.card X
  have hc : 1 ≤ c := by have h := Fintype.card_pos (α:=X); dsimp [c]; omega
  let p := Fintype.card (X × Bool)*Fintype.card (∀ j,Y j)
  obtain ⟨a,ha,n,hnum⟩ := ReleaseRecovery.tune_columns c (Fintype.card X) (Fintype.card (∀ j,Y j))
    hs hd (by exact_mod_cast hc) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hhs hhd
  obtain ⟨K₁,K₂,e,m₀,hK₁,hK₂,_,_,H⟩ := hGr
  obtain ⟨n₁,henv⟩ := ReleaseRecovery.graph_threshold_eventually X (Y i) c p e a ha
  obtain ⟨n₂,hδ⟩ := ReleaseRecovery.NoisyReleaseFullRecovery_rounding_eventually 1 M hm.1.1
  refine ⟨n+n₁+n₂+m₀+1,?_⟩
  intro l hl
  have grow := (hm.2 l).2.2
  have gl : l ≤ l^5 := Nat.le_self_pow (by decide) _
  have hm1 : 1 ≤ M l := by omega
  have mm : (1:ℝ) ≤ M l := by exact_mod_cast hm1
  have gp : gPar (M l) ≤ M l := by
    apply Nat.ceil_le.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le mm (show (2:ℝ)/5 ≤ 1 by norm_num)
  have graph := (H _ (by omega : m₀ ≤ M l) (hm.2 l).2.1 (M l ^ 8) (gPar (M l))
    (one_le_pow₀ hm1) (by push_cast; norm_num) (Nat.le_ceil _) gp).2.2.2
  obtain ⟨hat,hbt⟩ := ReleaseRecovery.margin_scales c (M l) hc hm1
  have rr := hδ l (by omega)
  have δ : (2:ℝ)^(-(l:ℤ))*(M l:ℝ)^3 ≤ 1 := by
    have le := pow_le_pow_right₀ mm (by decide : 3 ≤ 8)
    nlinarith [mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (2:ℝ)^(-(l:ℤ)))]
  obtain ⟨ε,qs,qc,D,hs0,hs1,hc0,hc1,he,gap,ex⟩ := hnum (M l) (aTol (tRel X M l)) (bMar (tRel X M l))
    (2^(-(l:ℤ))) (by exact_mod_cast (by omega : n ≤ M l)) mm hat hbt δ
  have rad : ReleaseRecovery.refRadius X (M l) = ((c:ℝ)+1)*(M l:ℝ)^5 := by simp [c,ReleaseRecovery.refRadius]
  refine ⟨ε,qs,qc,D,hs0,hs1,hc0,hc1,he,?_,?_⟩
  · rwa [rad]
  · apply le_trans _ (henv (M l) (by omega) _ graph)
    unfold ReleaseRecovery.columnEnvelope
    rw [rad]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    simpa only [tRel,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,c] using ex




end

#print axioms solution
