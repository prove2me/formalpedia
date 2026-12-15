-- Prove2me | solution 1 for NoisyOWMPC.lemma_5_21
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:09:53.695406+00:00
-- url     : https://prove2.me/submissions/0d588086-8e0d-4ea8-9ac6-dcbcd43d798b

import Mathlib
import Definitions.hex_eb.hex_7c.Def_NoisyOWMPC_selectorTest
import Definitions.hex_58.hex_da.Def_NoisyOWMPC_concreteHalves
import Definitions.hex_d6.hex_83.Def_NoisyOWMPC_IsA8Family
namespace NoisyOWMPC

open Classical in
/-- The event of Lemma 5.21 for a table `T`, a seed `ξ` and an honest set `V`: simultaneously for
every `U ⊆ V` with `|V ∖ U| ≤ W`, `b_S(U) ≠ b_S(V) ⟹ ξ ∈ Rec_sel(T, V, U)`, with
`S = Recons_sel(T, ξ)` (Ishai, Lu, Zafar, STOC 2027 submission (manuscript sha256 3a9569fa…),
Lemma 5.21, p.29). -/
def selectorRecoveryEvent (N : ℕ → ℕ) (Gr : (M ℓ G : ℕ) → LayeredGraph M) (γsel : ℚ) (lam : ℕ)
    (T : (selectorTest N Gr γsel).St lam) (ξ : Fin ((selectorTest N Gr γsel).κ lam) → Bool)
    (V : Finset (Fin (N lam))) : Prop :=
  ∀ U ⊆ V, (V \ U).card ≤ wSel (N lam) →
    (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam T ξ) U ≠
      (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam T ξ) V →
    ξ ∈ (selectorTest N Gr γsel).recov lam T V U

end NoisyOWMPC

namespace NoisyOWMPC.SelectorRecovery
open Classical
noncomputable section
variable {n : ℕ} (γ : ℚ) (G : LayeredGraph (mSel n))
abbrev Table (G : LayeredGraph (mSel n)) := Fin (mSel n) → Fin G.h →
    {S : Finset (Fin (Nbar n)) // S.card = tSel n}
def raw (T : Table G) (D : Finset (Fin n)) (j : Fin (mSel n)) :=
  Finset.univ.filter fun a => tauSel γ n ≤ segCount n D j (T j a).1
def kept (T : Table G) (D : Finset (Fin n)) (j : Fin (mSel n)) :=
  if (raw γ G T D j).card ≤ ellSel γ n then raw γ G T D j else ∅
def rightSet (T : Table G) (D : Finset (Fin n)) :=
  Finset.univ.filter fun p : Fin (mSel n) × Fin G.h => p.2 ∈ kept γ G T D p.1

theorem right_size (T : Table G) (D : Finset (Fin n)) :
    (rightSet γ G T D).card ≤ mSel n * ellSel γ n := by
  have count (j : Fin (mSel n)) : (kept γ G T D j).card ≤ ellSel γ n := by unfold kept; split <;> simp_all
  unfold rightSet
  rw [Finset.card_filter,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin (mSel n), ellSel γ n := by
      apply Finset.sum_le_sum; intro j _
      simpa using count j
    _ = _ := by simp

theorem mem_selRec {L : ℕ} (hG : G.IsListRec (mSel n * ellSel γ n) (gSel n) L)
    (T : Table G) (V U : Finset (Fin n)) (budget : (V \ U).card ≤ wSel n) (f : Fin G.κ → Bool) :
    f ∈ selRec γ G T V U ↔ gSel n ≤ G.hits (rightSet γ G T (V \ U)) f := by
  change f ∈ (if wSel n < (V \ U).card then [] else G.recov (rightSet γ G T (V \ U))) ↔ _
  rw [if_neg (not_lt.mpr budget),← List.mem_toFinset,hG.2.2.2 _ (right_size γ G T _)]
  simp

def shift (p : Fin (mSel n) → Equiv.Perm (Fin G.h)) : Equiv.Perm (Table G) where
  toFun T j a := T j (p j a)
  invFun T j a := T j ((p j).symm a)
  left_inv _ := by funext j a; simp
  right_inv _ := by funext j a; simp

theorem raw_shift (p : Fin (mSel n) → Equiv.Perm (Fin G.h)) (T : Table G) (D : Finset (Fin n)) (j) :
    raw γ G (shift G p T) D j = (raw γ G T D j).map (p j).symm.toEmbedding := by
  ext a
  simp [raw,shift]; exact Finset.mem_filter.trans (by simp)

theorem kept_shift (p : Fin (mSel n) → Equiv.Perm (Fin G.h)) (T : Table G) (D : Finset (Fin n)) (j a) :
    a ∈ kept γ G (shift G p T) D j ↔ p j a ∈ kept γ G T D j := by
  unfold kept
  rw [raw_shift]; simp only [Finset.card_map]
  split <;> simp

def swaps (f g : Fin G.κ → Bool) (j : Fin (mSel n)) := Equiv.swap (G.γ j f) (G.γ j g)

theorem shifted_hits (T : Table G) (D : Finset (Fin n)) (f g : Fin G.κ → Bool) :
    G.hits (rightSet γ G (shift G (swaps G f g) T) D) f =
      G.hits (rightSet γ G T D) g := by
  unfold LayeredGraph.hits rightSet
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,kept_shift,swaps,Equiv.swap_apply_left]

theorem good_shift {N : ℕ → ℕ} {Gr : (m ℓ G : ℕ) → LayeredGraph m} (lam : ℕ)
    (f g : Fin (gSelG Gr γ (N lam)).κ → Bool)
    {L : ℕ} (hG : (gSelG Gr γ (N lam)).IsListRec (mSel (N lam)*ellSel γ (N lam)) (gSel (N lam)) L)
    (T : Table (gSelG Gr γ (N lam))) (V : Finset (Fin (N lam))) :
    let A := gSelG Gr γ (N lam)
    selectorRecoveryEvent N Gr γ lam (shift A (swaps A f g) T) f V ↔ selectorRecoveryEvent N Gr γ lam T g V := by
  intro A
  have key : (selectorTest N Gr γ).recons lam (shift A (swaps A f g) T) f =
      (selectorTest N Gr γ).recons lam T g := by
    funext j; change T j (Equiv.swap (A.γ j f) (A.γ j g) (A.γ j f)) = T j (A.γ j g)
    rw [Equiv.swap_apply_left]
  unfold selectorRecoveryEvent
  rw [key]
  apply forall_congr'; intro U
  apply forall_congr'; intro _
  apply forall_congr'; intro budget
  apply forall_congr'; intro _
  change f ∈ selRec γ A _ V U ↔ g ∈ selRec γ A _ V U
  rw [mem_selRec γ A hG _ _ _ budget,mem_selRec γ A hG _ _ _ budget,shifted_hits]
end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Classical
noncomputable section
variable {n : ℕ}
private theorem seg_mono {U V : Finset (Fin n)} (sub : U ⊆ V) (j) (S) :
    segCount n U j S ≤ segCount n V j S := by
  apply Finset.card_le_card; intro a ha
  obtain ⟨ha,v,hv,eq⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha,v,sub hv,eq⟩

private theorem seg_cover (V U : Finset (Fin n)) (j) (S) :
    segCount n V j S ≤ segCount n U j S + segCount n (V \ U) j S := by
  unfold segCount
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card; intro a ha
  obtain ⟨hs,v,hv,eq⟩ := Finset.mem_filter.mp ha
  by_cases hu : v ∈ U
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,v,hu,eq⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,v,Finset.mem_sdiff.mpr ⟨hv,hu⟩,eq⟩)

def wins (K : SelKey n) (V : Finset (Fin n)) :=
  Finset.univ.filter fun j => tSel n < 2*segCount n V j (K j).1

def strong (γ : ℚ) (K : SelKey n) (V : Finset (Fin n)) :=
  Finset.univ.filter fun j => tSel n + 2*tauSel γ n ≤ 2*segCount n V j (K j).1

def clipped (γ : ℚ) (G : LayeredGraph (mSel n)) (T : Table G) (D : Finset (Fin n)) :=
  Finset.univ.filter fun j => ellSel γ n < (raw γ G T D j).card

/-- A coin flip after deletions forces enough retained hits if the original
vote has enough strong positive rows and few rows are clipped. -/
theorem margin_recovers (γ : ℚ) (G : LayeredGraph (mSel n)) {L : ℕ}
    (hl : G.IsListRec (mSel n*ellSel γ n) (gSel n) L) (T : Table G) (f : Fin G.κ → Bool)
    (V U : Finset (Fin n)) (sub : U ⊆ V) (budget : (V \ U).card ≤ wSel n)
    (margin : let K := fun j => T j (G.γ j f)
              selCoin n K V=false ∨ mSel n/2+2*gSel n ≤ (strong γ K V).card)
    (hc : (clipped γ G T (V \ U)).card ≤ gSel n)
    (flip : selCoin n (fun j => T j (G.γ j f)) U ≠ selCoin n (fun j => T j (G.γ j f)) V) :
    f ∈ selRec γ G T V U := by
  let K := fun j => T j (G.γ j f)
  let D := V \ U
  have mono : (wins K U).card ≤ (wins K V).card := by
    apply Finset.card_le_card; intro j hj
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le h (Nat.mul_le_mul_left _ (seg_mono sub _ _))⟩
  change decide (mSel n < 2*(wins K U).card) ≠ decide (mSel n < 2*(wins K V).card) at flip
  have lo : (wins K U).card ≤ mSel n/2 := by
    by_contra H; have u : mSel n < 2*(wins K U).card := by omega
    have v : mSel n < 2*(wins K V).card := by omega
    simp [u,v] at flip
  have pos : mSel n < 2*(wins K V).card := by
    by_contra H; have u : ¬ mSel n < 2*(wins K U).card := by omega
    simp [u,H] at flip
  have count : mSel n/2+2*gSel n ≤ (strong γ K V).card := by
    rcases margin with h|h
    · change decide (mSel n < 2*(wins K V).card)=false at h; simp [pos] at h
    · exact h
  let hits := Finset.univ.filter fun j => (j,G.γ j f) ∈ rightSet γ G T D
  have cover : strong γ K V ⊆ (wins K U ∪ clipped γ G T D) ∪ hits := by
    intro j hj
    by_cases win : j ∈ wins K U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ win)
    by_cases clip : j ∈ clipped γ G T D
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ clip)
    apply Finset.mem_union_right
    have u : 2*segCount n U j (K j).1 ≤ tSel n := by simpa [wins] using win
    have v : tSel n+2*tauSel γ n ≤ 2*segCount n V j (K j).1 := (Finset.mem_filter.mp hj).2
    have cut := seg_cover V U j (K j).1
    have hit : tauSel γ n ≤ segCount n D j (K j).1 := by dsimp [D]; omega
    have ok : (raw γ G T D j).card ≤ ellSel γ n := by simpa [clipped] using clip
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    change G.γ j f ∈ kept γ G T D j
    rw [kept,if_pos ok]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  have c₁ := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have c₂ := Finset.card_union_le (wins K U) (clipped γ G T D)
  apply (mem_selRec γ G hl T V U budget f).2
  change gSel n ≤ hits.card
  change (clipped γ G T D).card ≤ gSel n at hc
  omega
end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Classical
noncomputable section
variable {n : ℕ}
def bucket (D : Finset (Fin n)) (j : Fin (mSel n)) := D.filter fun v => v.val / Nbar n = j.val

theorem seg_bucket (D : Finset (Fin n)) (j) (S) :
    segCount n (bucket D j) j S = segCount n D j S := by
  unfold segCount; congr 1
  ext a; simp only [Finset.mem_filter,bucket]
  constructor
  · rintro ⟨hs,v,⟨hd,_⟩,hv⟩; exact ⟨hs,v,hd,hv⟩
  · rintro ⟨hs,v,hd,hv⟩
    refine ⟨hs,v,⟨hd,?_⟩,hv⟩
    rw [hv,Nat.mul_comm j.val,Nat.mul_add_div (by omega : 0 < Nbar n),Nat.div_eq_of_lt a.isLt,Nat.add_zero]

theorem bucket_sum_le (D : Finset (Fin n)) (J : Finset (Fin (mSel n))) :
    ∑ j ∈ J,(bucket D j).card ≤ D.card := by
  have eq := Finset.sum_card_fiberwise_eq_card_filter D (J.map Fin.valEmbedding) (fun v => v.val / Nbar n)
  rw [Finset.sum_map] at eq
  exact eq.trans_le (Finset.card_filter_le _ _)

/-- Per-row table sparsity at the average deletion budget per required hit. -/
def locallySparse (γ : ℚ) (G : LayeredGraph (mSel n)) (T : Table G) : Prop :=
  ∀ j (E : Finset (Fin n)), gSel n*E.card ≤ wSel n → (raw γ G T E j).card ≤ ellSel γ n

theorem few_clipped (γ : ℚ) (G : LayeredGraph (mSel n)) (T : Table G) (ht : locallySparse γ G T)
    (D : Finset (Fin n)) (hw : D.card ≤ wSel n) : (clipped γ G T D).card ≤ gSel n := by
  let J := clipped γ G T D
  have heavy (j) (hj : j ∈ J) : wSel n+1 ≤ gSel n*(bucket D j).card := by
    by_contra! small
    have hh := ht j (bucket D j) (by omega)
    have eq : raw γ G T (bucket D j) j = raw γ G T D j := by unfold raw; simp_rw [seg_bucket]
    rw [eq] at hh; exact (not_lt.mpr hh) (Finset.mem_filter.mp hj).2
  have bound := Finset.sum_le_sum heavy
  rw [← Finset.mul_sum] at bound
  have b : J.card*(wSel n+1) ≤ gSel n*wSel n := by
    simpa using bound.trans (Nat.mul_le_mul_left _ ((bucket_sum_le D J).trans hw))
  change J.card ≤ gSel n
  by_contra! bad
  nlinarith [Nat.mul_le_mul_right (wSel n) bad.le]

def certified (γ : ℚ) (G : LayeredGraph (mSel n)) (T : Table G) (f : Fin G.κ → Bool) (V : Finset (Fin n)) : Prop :=
  let K := fun j => T j (G.γ j f)
  locallySparse γ G T ∧ (selCoin n K V=false ∨ mSel n/2+2*gSel n ≤ (strong γ K V).card)

theorem good_of_certified (N : ℕ → ℕ) (Gr : (m ℓ G : ℕ) → LayeredGraph m) (γ : ℚ) (l : ℕ)
    {L : ℕ} (hl : (gSelG Gr γ (N l)).IsListRec (mSel (N l)*ellSel γ (N l)) (gSel (N l)) L)
    (T : Table (gSelG Gr γ (N l))) (f : Fin ((selectorTest N Gr γ).κ l) → Bool) (V : Finset (Fin (N l)))
    (good : certified γ (gSelG Gr γ (N l)) T f V) : selectorRecoveryEvent N Gr γ l T f V := by
  intro U sub budget flip
  exact margin_recovers γ _ hl T f V U sub budget good.2 (few_clipped γ _ T good.1 _ budget) flip
end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Classical
noncomputable section
variable (N : ℕ → ℕ) (Gr : (m ℓ g : ℕ) → LayeredGraph m) (γ : ℚ) (l : ℕ)

def fixedSuccess (f : Fin ((selectorTest N Gr γ).κ l) → Bool) :=
  wprob (fun z : (selectorTest N Gr γ).St l × Finset (Fin (N l)) =>
    (selectorTest N Gr γ).sampW l z.1 * fairW (N l) z.2) (fun z => selectorRecoveryEvent N Gr γ l z.1 f z.2)

def jointSuccess :=
  wprob (fun z : ((selectorTest N Gr γ).St l × (Fin ((selectorTest N Gr γ).κ l) → Bool)) × Finset (Fin (N l)) =>
    (selectorTest N Gr γ).sampW l z.1.1 * (1/2:ℝ)^((selectorTest N Gr γ).κ l) * fairW (N l) z.2)
    (fun z => selectorRecoveryEvent N Gr γ l z.1.1 z.1.2 z.2)

theorem fixed_seed_equal {L : ℕ}
    (hG : (gSelG Gr γ (N l)).IsListRec (mSel (N l)*ellSel γ (N l)) (gSel (N l)) L)
    (f g : Fin ((selectorTest N Gr γ).κ l) → Bool) : fixedSuccess N Gr γ l f = fixedSuccess N Gr γ l g := by
  let A := gSelG Gr γ (N l)
  let e : Equiv.Perm ((selectorTest N Gr γ).St l × Finset (Fin (N l))) :=
    Equiv.prodCongr (shift A (swaps A f g)) (Equiv.refl _)
  let F := fun (z : (selectorTest N Gr γ).St l × Finset (Fin (N l))) =>
    if selectorRecoveryEvent N Gr γ l z.1 f z.2 then (selectorTest N Gr γ).sampW l z.1 * fairW (N l) z.2 else 0
  change (∑ z,F z)=_
  rw [← Equiv.sum_comp e F]
  unfold fixedSuccess wprob
  apply Finset.sum_congr rfl; rintro ⟨T,V⟩ _
  change (if selectorRecoveryEvent N Gr γ l (shift A (swaps A f g) T) f V then _ else _) = _
  rw [show selectorRecoveryEvent N Gr γ l (shift A (swaps A f g) T) f V ↔ selectorRecoveryEvent N Gr γ l T g V from good_shift γ l f g hG T V]
  rfl

theorem average_fixed :
    jointSuccess N Gr γ l = ∑ f,(1/2:ℝ)^((selectorTest N Gr γ).κ l) * fixedSuccess N Gr γ l f := by
  let K := (selectorTest N Gr γ).κ l
  let W := fun (T : (selectorTest N Gr γ).St l) (f : Fin K → Bool) (V : Finset (Fin (N l))) =>
    if selectorRecoveryEvent N Gr γ l T f V then (selectorTest N Gr γ).sampW l T * fairW (N l) V else 0
  unfold jointSuccess wprob
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  unfold fixedSuccess wprob; rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro T _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro V _
  by_cases hh : selectorRecoveryEvent N Gr γ l T f V <;> simp [hh] <;> ring

theorem joint_eq_fixed {L : ℕ}
    (hG : (gSelG Gr γ (N l)).IsListRec (mSel (N l)*ellSel γ (N l)) (gSel (N l)) L)
    (g : Fin ((selectorTest N Gr γ).κ l) → Bool) : jointSuccess N Gr γ l = fixedSuccess N Gr γ l g := by
  rw [average_fixed]
  calc
    _ = ∑ _ : Fin ((selectorTest N Gr γ).κ l) → Bool,
        (1/2:ℝ)^((selectorTest N Gr γ).κ l) * fixedSuccess N Gr γ l g := by
      apply Finset.sum_congr rfl; intro f _; rw [fixed_seed_equal N Gr γ l hG f g]
    _ = _ := by simp [nsmul_eq_mul,← mul_assoc,one_div,inv_pow]

end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Real Filter Classical
noncomputable section

private theorem row_scale {n : ℕ} (hn : 0<n) :
    (n:ℝ)^((26:ℝ)/100) ≤ 2*((mSel n:ℝ)+1) := by
  let a := (26/100:ℝ)*Real.logb 2 n
  have lower := Nat.lt_floor_add_one a
  have hq : 0 < q0 n := by unfold q0; positivity
  have m : mSel n+1=q0 n := by unfold mSel; omega
  rw [show (mSel n:ℝ)+1=(q0 n:ℝ) by exact_mod_cast m]
  calc
    _ = (2:ℝ)^a := by
      dsimp [a]; rw [mul_comm (26/100:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) (by exact_mod_cast hn)]
    _ ≤ (2:ℝ)^((⌊a⌋₊:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) lower.le
    _ = _ := by rw [Real.rpow_add (by norm_num)]; simp [q0,a,mul_comm]

theorem selector_graph_parameters (γ : ℚ) (hγ : 0<γ) (Gr : (m ℓ g : ℕ) → LayeredGraph m)
    (hf : IsA8Family Gr 2 (2/5)) : ∃ e n₀ : ℕ, ∀ n ≥ n₀,
      (gSelG Gr γ n).IsListRec (mSel n * ellSel γ n) (gSel n) (mSel n ^ e) ∧ (gSelG Gr γ n).h ≤ mSel n ^ e := by
  obtain ⟨_,_,e,m₀,_,_,_,_,H⟩ := hf
  have grow (s : ℝ) (hs : 0<s) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ)^s :=
    ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  refine ⟨e,?_⟩
  apply eventually_atTop.mp
  filter_upwards [grow (26/100) (by norm_num) (4*(m₀+1:ℝ)),
    grow (1/100) (by norm_num) 4800, eventually_ge_atTop (1:ℕ)] with n big extra hn
  have sc := row_scale (by omega : 0<n)
  have mb : m₀ ≤ mSel n := by exact_mod_cast (show (m₀:ℝ) ≤ mSel n by linarith)
  have mpos : 1 ≤ mSel n := by exact_mod_cast (show (1:ℝ) ≤ mSel n by linarith [show (0:ℝ) ≤ m₀ by positivity])
  have mr : (1:ℝ) ≤ mSel n := by exact_mod_cast mpos
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have gm : gSel n ≤ mSel n := by
    apply Nat.ceil_le.mpr; simpa using Real.rpow_le_rpow_of_exponent_le mr (by norm_num : (45/100:ℝ) ≤ 1)
  have gl : (mSel n:ℝ)^((2:ℝ)/5) ≤ gSel n :=
    (Real.rpow_le_rpow_of_exponent_le mr (by norm_num : (2/5:ℝ) ≤ 45/100)).trans (Nat.le_ceil _)
  have gr : (0:ℝ) < gSel n := (Real.rpow_pos_of_pos (by linarith) _).trans_le gl
  have ts : 0<tSel n := by dsimp [tSel]; split <;> omega
  have tp : 0<tauSel γ n := by unfold tauSel; apply Nat.ceil_pos.mpr; positivity
  have den : (1:ℝ) ≤ (tauSel γ n:ℝ)*gSel n := by exact_mod_cast (Nat.mul_pos tp (show 0 < gSel n by exact_mod_cast gr))
  have rn : 1 ≤ rN n := Nat.le_floor (by simpa using Real.one_le_rpow nr (by norm_num : (0:ℝ) ≤ 51/100))
  have wp : 0 < wSel n := by unfold wSel; omega
  have lp : 1 ≤ ellSel γ n := by unfold ellSel; apply Nat.ceil_pos.mpr; positivity
  have bigM : (n:ℝ)^((26:ℝ)/100) ≤ 4*mSel n := by linarith
  have sq := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) bigM 2
  have ex : ((n:ℝ)^((26:ℝ)/100))^2 = (n:ℝ)^((51:ℝ)/100)*(n:ℝ)^((1:ℝ)/100) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity)]; norm_num
  rw [ex] at sq
  have wr : (wSel n:ℝ) ≤ 3*(n:ℝ)^((51:ℝ)/100) := by
    unfold wSel rN; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have ub : ellSel γ n ≤ mSel n ^ 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    apply (div_le_iff₀ (by linarith : (0:ℝ)<(tauSel γ n:ℝ)*gSel n)).mpr
    nlinarith [mul_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ n) (51/100:ℝ)) (sub_nonneg.mpr extra),
      mul_nonneg (sq_nonneg (mSel n:ℝ)) (sub_nonneg.mpr den)]
  have power : ∃ t, mSel n + 1 = 2^t := by
    refine ⟨⌊26/100*Real.logb 2 n⌋₊,?_⟩
    have pp : 0 < q0 n := by unfold q0; positivity
    change q0 n - 1 + 1 = q0 n; omega
  have inst := H (mSel n) mb power (ellSel γ n) (gSel n) lp (by
    rw [Real.rpow_two]; exact_mod_cast ub) gl gm
  exact ⟨inst.1,inst.2.2.2⟩

theorem selector_graph_eventually (γ : ℚ) (hγ : 0<γ) (Gr : (m ℓ g : ℕ) → LayeredGraph m)
    (hf : IsA8Family Gr 2 (2/5)) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ L : ℕ,
      (gSelG Gr γ n).IsListRec (mSel n * ellSel γ n) (gSel n) L := by
  obtain ⟨e,n₀,H⟩ := selector_graph_parameters γ hγ Gr hf
  exact ⟨n₀,fun n hn => ⟨mSel n ^ e,(H n hn).1⟩⟩
end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Classical
noncomputable section

def certProb (N : ℕ → ℕ) (Gr : (m ℓ g : ℕ) → LayeredGraph m) (γ : ℚ) (l : ℕ) :=
  wprob (fun z : (selectorTest N Gr γ).St l × Finset (Fin (N l)) =>
    (selectorTest N Gr γ).sampW l z.1 * fairW (N l) z.2)
    (fun z => certified γ (gSelG Gr γ (N l)) z.1 (fun _ => false) z.2)

theorem cert_le_fixed (N : ℕ → ℕ) (Gr : (m ℓ g : ℕ) → LayeredGraph m) (γ : ℚ) (l : ℕ)
    {L : ℕ} (hl : (gSelG Gr γ (N l)).IsListRec (mSel (N l)*ellSel γ (N l)) (gSel (N l)) L) :
    certProb N Gr γ l ≤ fixedSuccess N Gr γ l (fun _ => false) := by
  unfold certProb fixedSuccess wprob
  apply Finset.sum_le_sum
  intro z _
  by_cases h : certified γ (gSelG Gr γ (N l)) z.1 (fun _ => false) z.2
  · simp [h, good_of_certified N Gr γ l hl z.1 (fun _ => false) z.2 h]
  · simp only [if_neg h]
    split
    · change 0 ≤ unifW _ z.1 * fairW _ z.2
      unfold unifW fairW
      positivity
    · exact le_rfl

theorem construction_of_canonical_certificate
    (bound :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γsel : ℚ, 0 < γsel → (γsel : ℝ) < γ₀ →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
        ∃ K : ℝ, ∀ N : ℕ → ℕ, AdmissibleN N → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
            certProb N Gr γsel lam) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γsel : ℚ, 0 < γsel → (γsel : ℝ) < γ₀ →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
        ∃ K : ℝ, ∀ N : ℕ → ℕ, AdmissibleN N → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
            wprob (fun z : ((selectorTest N Gr γsel).St lam ×
                (Fin ((selectorTest N Gr γsel).κ lam) → Bool)) × Finset (Fin (N lam)) =>
                (selectorTest N Gr γsel).sampW lam z.1.1 *
                  (1 / 2 : ℝ) ^ ((selectorTest N Gr γsel).κ lam) * fairW (N lam) z.2)
              (fun z => selectorRecoveryEvent N Gr γsel lam z.1.1 z.1.2 z.2) ∧
          ∀ ξ : Fin ((selectorTest N Gr γsel).κ lam) → Bool,
            1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
              wprob (fun z : (selectorTest N Gr γsel).St lam × Finset (Fin (N lam)) =>
                  (selectorTest N Gr γsel).sampW lam z.1 * fairW (N lam) z.2)
                (fun z => selectorRecoveryEvent N Gr γsel lam z.1 ξ z.2) := by
  obtain ⟨γ₀,hpos,B⟩ := bound
  refine ⟨γ₀,hpos,?_⟩
  intro γ hg hsmall Gr hGr
  obtain ⟨K,hK⟩ := B γ hg hsmall Gr hGr
  obtain ⟨n₀,hn⟩ := selector_graph_eventually γ hg Gr hGr
  refine ⟨K,?_⟩
  intro N hN
  obtain ⟨l₀,hl⟩ := hK N hN
  refine ⟨max l₀ n₀,?_⟩
  intro l hlarge
  obtain ⟨L,hG⟩ := hn (N l) ((le_max_right l₀ n₀).trans (hlarge.trans (hN.2 l).2))
  have c := (hl l ((le_max_left l₀ n₀).trans hlarge)).trans (cert_le_fixed N Gr γ l hG)
  constructor
  · change _ ≤ jointSuccess N Gr γ l
    rw [joint_eq_fixed N Gr γ l hG (fun _ => false)]
    exact c
  · intro f
    change _ ≤ fixedSuccess N Gr γ l f
    rw [fixed_seed_equal N Gr γ l hG f (fun _ => false)]
    exact c
end
end NoisyOWMPC.SelectorRecovery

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


namespace NoisyOWMPC.SelectorRecovery
open Finset Classical
noncomputable section

abbrev Sample (b t : ℕ) := {S : Finset (Fin b) // S.card = t}

def containing {b t : ℕ} (R : Finset (Fin b)) : Finset (Sample b t) :=
  univ.filter fun S => R ⊆ S.val

theorem containing_count {b t : ℕ} (R : Finset (Fin b)) :
    (containing (t:=t) R).card ≤ (b-R.card).choose (t-R.card) := by
  let A := ((univ : Finset (Fin b)) \ R).powersetCard (t-R.card)
  have le : (containing (t:=t) R).card ≤ A.card := by
    apply card_le_card_of_injOn (fun S : Sample b t => S.val \ R)
    · intro S h
      have sub := (mem_filter.mp h).2
      apply mem_powersetCard.mpr
      exact ⟨sdiff_subset_sdiff (subset_univ _) (Subset.rfl), by rw [card_sdiff_of_subset sub,S.property]⟩
    · intro S h T g eq
      have s := (mem_filter.mp h).2
      have t' := (mem_filter.mp g).2
      apply Subtype.ext
      simpa [sdiff_union_of_subset s,sdiff_union_of_subset t'] using congrArg (fun V : Finset (Fin b) => V ∪ R) eq
  simpa [A,card_sdiff_of_subset] using le

def hitting {b : ℕ} (t τ : ℕ) (E : Finset (Fin b)) : Finset (Sample b t) :=
  univ.filter fun S => τ ≤ (S.val ∩ E).card

theorem hitting_count {b : ℕ} (t τ : ℕ) (E : Finset (Fin b)) :
    (hitting t τ E).card ≤ E.card.choose τ * (b-τ).choose (t-τ) := by
  let C := E.powersetCard τ
  have cover : hitting t τ E ⊆ C.biUnion (containing (t:=t)) := by
    intro S h
    obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨R,mem_powersetCard.mpr ⟨hR.trans inter_subset_right,hr⟩,
      mem_filter.mpr ⟨mem_univ _, hR.trans inter_subset_left⟩⟩
  have ub := card_biUnion_le_card_mul C (containing (t:=t)) ((b-τ).choose (t-τ)) (by
    intro R hr; simpa [(mem_powersetCard.mp hr).2] using containing_count (t:=t) R)
  simpa [C] using (card_le_card cover).trans ub

private theorem falling_ratio {t b : ℕ} (ht : t ≤ b) (k : ℕ) :
    t.descFactorial k * b^k ≤ b.descFactorial k * t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have fac : (t-k)*b ≤ (b-k)*t := by
      by_cases h : k ≤ t
      · have hb := h.trans ht
        nlinarith [Nat.sub_add_cancel h,Nat.sub_add_cancel hb,
          Nat.mul_le_mul_left k ht,congrArg (· * b) (Nat.sub_add_cancel h),
          congrArg (· * t) (Nat.sub_add_cancel hb)]
      · simp [Nat.sub_eq_zero_of_le (by omega : t ≤ k)]
    simpa only [Nat.descFactorial_succ,pow_succ] using
      (show (t-k)*t.descFactorial k*(b^k*b) ≤ (b-k)*b.descFactorial k*(t^k*t) by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul fac ih)

theorem hypergeom_hit_bound {b t τ : ℕ} (hb : 0 < b) (ht : t ≤ b) (hτ : τ ≤ t)
    (E : Finset (Fin b)) :
    ((hitting t τ E).card : ℝ) / b.choose t ≤ E.card.choose τ * ((t:ℝ)/b)^τ := by
  have c₁ := hitting_count t τ E
  have c₂ : t.choose τ * b^τ ≤ b.choose τ * t^τ := by
    have h := falling_ratio ht τ
    simp only [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)
  have id := @Nat.choose_mul b t τ hτ
  have c₃ : (b-τ).choose (t-τ) * b^τ ≤ b.choose t * t^τ := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hτ.trans ht))
    calc
      _ = (b.choose t * t.choose τ)*b^τ := by rw [id]; ac_rfl
      _ ≤ b.choose t * (b.choose τ * t^τ) := by simpa [mul_assoc] using Nat.mul_le_mul_left (b.choose t) c₂
      _ = _ := by ac_rfl
  have final : (hitting t τ E).card * b^τ ≤ E.card.choose τ * (b.choose t * t^τ) :=
    (Nat.mul_le_mul_right _ c₁).trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (E.card.choose τ) c₃)
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos ht) (by positivity)]
  exact_mod_cast (by simpa [mul_assoc,mul_comm,mul_left_comm] using final :
    (hitting t τ E).card * b^τ ≤ E.card.choose τ*t^τ*b.choose t)

end
end NoisyOWMPC.SelectorRecovery


namespace NoisyOWMPC.SelectorRecovery
open Finset Classical
noncomputable section
set_option maxHeartbeats 220000

private def density {α : Type} [Fintype α] (A : Finset α) : ℝ := A.card / (Fintype.card α : ℝ)

private theorem union_le {α ι : Type} [Fintype α] [DecidableEq α] (J : Finset ι)
    (A : ι → Finset α) (q : ℝ) (h : ∀ i ∈ J, density (A i) ≤ q) :
    density (J.biUnion A) ≤ J.card*q := by
  unfold density at *
  calc
    _ ≤ (∑ i ∈ J, ((A i).card:ℝ)) / Fintype.card α := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_biUnion_le : (J.biUnion A).card ≤ ∑ i ∈ J,(A i).card)
    _ = ∑ i ∈ J, ((A i).card:ℝ)/Fintype.card α := Finset.sum_div _ _ _
    _ ≤ ∑ _ ∈ J,q := sum_le_sum h
    _ = _ := by simp

private theorem uniform_density {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    wprob (unifW α) P = density (univ.filter P) := by
  unfold wprob unifW density
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl; intro x _
  by_cases h : P x <;> simp [h]

private theorem density_mono {α : Type} [Fintype α] {A C : Finset α} (h : A ⊆ C) :
    density A ≤ density C := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by positivity)

private theorem full {α : Type} [Fintype α] [Nonempty α] : density (univ : Finset α) = 1 := by
  simp [density,Fintype.card_ne_zero]

private def localSet {n : ℕ} (E : Finset (Fin n)) (j : Fin (mSel n)) : Finset (Fin (Nbar n)) :=
  univ.filter fun a => ∃ v ∈ E, v.val = j.val*Nbar n+a.val

private theorem local_size {n : ℕ} (E : Finset (Fin n)) (j : Fin (mSel n)) :
    (localSet E j).card ≤ E.card := by
  have h : (localSet E j).card ≤ (E.image Fin.val).card := by
    apply card_le_card_of_injOn (fun a : Fin (Nbar n) => j.val*Nbar n+a.val)
    · intro a ha; exact mem_image.mpr (mem_filter.mp ha).2
    · intro a _ b _ eq; exact Fin.ext (Nat.add_left_cancel eq)
  exact h.trans card_image_le

private theorem seg_local {n : ℕ} (E : Finset (Fin n)) (j : Fin (mSel n)) (S) :
    segCount n E j S = (S ∩ localSet E j).card := by
  unfold segCount
  congr 1; ext; simp [localSet]

/-- Uniform probability of a table failing local sparsity. All factors are
finite and the budget is padded to a global set of size d. -/
theorem selector_sparse_failure {n : ℕ} (γ : ℚ) (G : LayeredGraph (mSel n)) (d : ℕ)
    (hd : d ≤ n) (budget : ∀ k, gSel n*k ≤ wSel n → k ≤ d)
    (hb : 0 < Nbar n) (ht : tSel n ≤ Nbar n) (hτ : tauSel γ n ≤ tSel n) :
    wprob (unifW (Table G)) (fun T => ¬ locallySparse γ G T) ≤
      mSel n * (n.choose d : ℝ) * G.h.choose (ellSel γ n+1) *
      ((d.choose (tauSel γ n):ℝ) * ((tSel n:ℝ)/Nbar n)^(tauSel γ n))^(ellSel γ n+1) := by
  let s := ellSel γ n+1
  let q : ℝ := d.choose (tauSel γ n) * ((tSel n:ℝ)/Nbar n)^(tauSel γ n)
  let Ds := (univ : Finset (Fin n)).powersetCard d
  let Hs := (univ : Finset (Fin G.h)).powersetCard s
  have inst : Nonempty (Sample (Nbar n) (tSel n)) := Fintype.card_pos_iff.mp (by
    simpa [Sample,Fintype.card_finset_len] using Nat.choose_pos ht)
  let row (j) (D : Finset (Fin n)) (H : Finset (Fin G.h)) :=
    Fintype.piFinset fun a => if a ∈ H then hitting (tSel n) (tauSel γ n) (localSet D j) else univ
  let box (j : Fin (mSel n)) (D : Finset (Fin n)) (H : Finset (Fin G.h)) :=
    Fintype.piFinset fun i : Fin (mSel n) => if i=j then row j D H else univ
  have box_le (j D H) (hd' : D ∈ Ds) (hh : H ∈ Hs) : density (box j D H) ≤ q^s := by
    have hD := (mem_powersetCard.mp hd').2
    have hH := (mem_powersetCard.mp hh).2
    have one : density (hitting (tSel n) (tauSel γ n) (localSet D j)) ≤ q := by
      unfold density; rw [show Fintype.card (Sample (Nbar n) (tSel n)) = (Nbar n).choose (tSel n) by simp [Sample,Fintype.card_finset_len]]
      apply (hypergeom_hit_bound hb ht hτ _).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.choose_le_choose _ ((local_size D j).trans_eq hD)
    have outer : density (box j D H) = density (row j D H) := by
      calc
        _ = ∏ i : Fin (mSel n), density (if i=j then row j D H else univ)  := by
          unfold box density
          rw [Fintype.card_piFinset,Fintype.card_pi]
          simp only [Nat.cast_prod,prod_div_distrib]
        _ = _ := by simp only [apply_ite density,full,prod_ite_eq',mem_univ,if_true]
    have inner : density (row j D H) = density (hitting (tSel n) (tauSel γ n) (localSet D j))^s := by
      calc
        _ = ∏ a : Fin G.h, density (if a ∈ H then hitting (tSel n) (tauSel γ n) (localSet D j) else univ)  := by
          unfold row density
          rw [Fintype.card_piFinset,Fintype.card_pi]
          simp only [Nat.cast_prod,prod_div_distrib]
        _ = _ := by simp only [apply_ite density,full,prod_ite_mem_eq,prod_const,hH]
    rw [outer,inner]
    exact pow_le_pow_left₀ (by unfold density; positivity) one _
  let bad := (univ : Finset (Table G)).filter fun T => ¬ locallySparse γ G T
  have cover : bad ⊆ univ.biUnion (fun j => Ds.biUnion fun D => Hs.biUnion (box j D)) := by
    intro T hT
    have badT := (mem_filter.mp hT).2
    unfold locallySparse at badT
    push Not at badT
    obtain ⟨j,E,hE,hits⟩ := badT
    obtain ⟨D,hED,hD⟩ := exists_superset_card_eq (budget _ hE) (by simpa using hd)
    obtain ⟨H,hH,hs⟩ := exists_subset_card_eq (show s ≤ (raw γ G T E j).card from hits)
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,mem_biUnion.mpr ⟨D,mem_powersetCard.mpr ⟨subset_univ _,hD⟩,
      mem_biUnion.mpr ⟨H,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,?_⟩⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro i; split_ifs with hij
    · subst i; apply Fintype.mem_piFinset.mpr; intro a; split_ifs with ha
      · have hit := (mem_filter.mp (hH ha)).2
        apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        rw [seg_local] at hit
        apply hit.trans (card_le_card (inter_subset_inter_left ?_))
        intro u hu
        obtain ⟨v,hv,eq⟩ := (mem_filter.mp hu).2
        exact mem_filter.mpr ⟨mem_univ _,v,hED hv,eq⟩
      · exact mem_univ _
    · exact mem_univ _
  have den : wprob (unifW (Table G)) (fun T => ¬ locallySparse γ G T) = density bad := uniform_density _
  rw [den]
  let A := fun j => Ds.biUnion fun D => Hs.biUnion (box j D)
  have oneRow (j : Fin (mSel n)) (D) (hD : D ∈ Ds) :
      density (Hs.biUnion (box j D)) ≤ Hs.card * q^s :=
    union_le Hs (box j D) (q^s) (fun H hH => box_le j D H hD hH)
  have rowBound (j : Fin (mSel n)) : density (A j) ≤ Ds.card * (Hs.card*q^s) :=
    union_le Ds (fun D => Hs.biUnion (box j D)) _ (oneRow j)
  have result := (density_mono cover).trans (union_le univ A _ (fun j _ => rowBound j))
  simpa only [Ds,Hs,card_powersetCard,card_univ,Fintype.card_fin,s,q,mul_assoc] using result
end
end NoisyOWMPC.SelectorRecovery


namespace NoisyOWMPC.SelectorRecovery

/-- Binomial coefficient bound with the denominator needed in the selector
sparsity estimate. -/
theorem choose_exp_bound (d k : ℕ) (hk : 0 < k) :
    (d.choose k : ℝ) ≤ (Real.exp 1 * d / k)^k := by
  have fac := Real.pow_div_factorial_le_exp (x:=(k:ℝ)) (by positivity) k
  rw [show Real.exp (k:ℝ) = Real.exp 1 ^ k by simpa using Real.exp_nat_mul 1 k] at fac
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have fpos : (0:ℝ) < k.factorial := by positivity
  have rat : (1:ℝ)/k.factorial ≤ (Real.exp 1)^k / (k:ℝ)^k := by
    rw [div_le_div_iff₀ fpos (by positivity)]
    simpa using (div_le_iff₀ fpos).mp fac
  apply (Nat.choose_le_pow_div k d).trans
  calc
    (d:ℝ)^k / k.factorial = (d:ℝ)^k * (1/k.factorial) := by ring
    _ ≤ (d:ℝ)^k * ((Real.exp 1)^k / (k:ℝ)^k) := mul_le_mul_of_nonneg_left rat (by positivity)
    _ = _ := by rw [div_pow,mul_pow]; ring
end NoisyOWMPC.SelectorRecovery


namespace NoisyOWMPC.SelectorRecovery
open Classical
noncomputable section

/-- The probability of violating the simultaneous sparsity condition, with
the actual averaged deletion budget and no binomial coefficients. -/
theorem sparse_budget_bound {n : ℕ} (γ : ℚ) (G : LayeredGraph (mSel n))
    (hg : 0 < gSel n) (hd : wSel n / gSel n ≤ n) (hb : 0 < Nbar n)
    (ht : tSel n ≤ Nbar n) (hp : 0 < tauSel γ n) (hτ : tauSel γ n ≤ tSel n) :
    let d := wSel n / gSel n
    let s := ellSel γ n + 1
    let τ := tauSel γ n
    wprob (unifW (Table G)) (fun T => ¬ locallySparse γ G T) ≤
      mSel n * (n:ℝ)^d *
      ((G.h:ℝ) * ((Real.exp 1 * d / τ)*((tSel n:ℝ)/Nbar n))^τ)^s := by
  let d := wSel n / gSel n
  let s := ellSel γ n + 1
  let τ := tauSel γ n
  have bound := selector_sparse_failure γ G d hd (fun k hk => (Nat.le_div_iff_mul_le hg).mpr (by simpa [mul_comm] using hk)) hb ht hτ
  let u : ℝ := Real.exp 1 * d / τ
  let v : ℝ := (tSel n:ℝ)/Nbar n
  have ht' : (d.choose τ:ℝ)*v^τ ≤ (u*v)^τ := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (choose_exp_bound d τ hp) (by dsimp [v]; positivity)
  have hn : (n.choose d:ℝ) ≤ (n:ℝ)^d := by exact_mod_cast Nat.choose_le_pow n d
  have hh : (G.h.choose s:ℝ) ≤ (G.h:ℝ)^s := by exact_mod_cast Nat.choose_le_pow G.h s
  apply bound.trans
  change (mSel n:ℝ) * n.choose d * G.h.choose s * ((d.choose τ:ℝ)*v^τ)^s ≤
    mSel n * (n:ℝ)^d * ((G.h:ℝ)*(u*v)^τ)^s
  conv_rhs => rw [mul_pow,← mul_assoc]
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have front := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (mSel n:ℝ))
  apply mul_le_mul (mul_le_mul front hh (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) ht' s) (by positivity) (by positivity)
end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Real Filter Asymptotics Classical
noncomputable section

theorem growth_less {f g : ℕ → ℝ} {a b : ℝ} (hf : Growth f a) (hg : Growth g b)
    (h : a<b) (pos : ∀ᶠ n in atTop, 0 < g n) : ∀ᶠ n in atTop, f n ≤ g n := by
  have r := growth_div hf hg (by ring : a-b= -(b-a))
  have zero := r.tendsto_zero_iff.mpr ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [zero.eventually_le_const (by norm_num : (0:ℝ)<1),pos] with n hn hp
  simpa using (div_le_iff₀ hp).mp hn

private theorem decaying_product {x μ : ℝ} {e d τ s : ℕ}
    (hx : 1≤x) (hμ : 0≤μ) (ub : μ ≤ x^(-(2/100:ℝ)))
    (big : (200:ℝ)*e ≤ τ) (pack : (100:ℝ)*d ≤ (τ:ℝ)*s) (hd : 4≤d) :
    x*x^d*(x^e*μ^τ)^s ≤ x^(-(1:ℝ)) := by
  have pos := lt_of_lt_of_le zero_lt_one hx
  calc
    _ ≤ x*x^d*(x^e*(x^(-(2/100:ℝ)))^τ)^s := by gcongr
    _ = x^((1+(d:ℝ))+((e:ℝ)+(-(2/100:ℝ))*(τ:ℝ))*(s:ℝ)) := by
      rw [Real.rpow_add pos, Real.rpow_add pos,Real.rpow_one,Real.rpow_natCast,
        Real.rpow_mul pos.le,Real.rpow_natCast,Real.rpow_add pos,Real.rpow_natCast,
        Real.rpow_mul pos.le,Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hx
      have d4 : (4:ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg s)]

theorem sparse_failure_decay (γ : ℚ) (hg : 0<γ) (Gr : (m ℓ g : ℕ) → LayeredGraph m)
    (hf : IsA8Family Gr 2 (2/5)) :
    ∀ᶠ n : ℕ in atTop, wprob (unifW (Table (gSelG Gr γ n))) (fun T => ¬ locallySparse γ (gSelG Gr γ n) T)
      ≤ (n:ℝ)^(-(1:ℝ)) := by
  let d := fun n => wSel n / gSel n
  let τ := tauSel γ
  let μ := fun n => (Real.exp 1 * d n / τ n) * ((tSel n:ℝ)/Nbar n)
  have mu_scale : Growth μ (-(24/1000)) := growth_mul
    (growth_div (IsTheta.const_mul_left (Real.exp_ne_zero _) local_budget_growth) (threshold_growth γ hg) rfl)
    (growth_div subset_growth segment_growth rfl) (by norm_num)
  have lin : Growth (fun n : ℕ => (n:ℝ)) 1 := by simpa only [Growth,Real.rpow_one] using (isTheta_rfl (f:=fun n : ℕ => (n:ℝ)) (l:=atTop))
  have natpos : ∀ᶠ n : ℕ in atTop, (0:ℝ)<n := by filter_upwards [eventually_ge_atTop (1:ℕ)] with n h; exact_mod_cast (by omega : 0<n)
  have boundMu := growth_less mu_scale (isTheta_rfl (f:=fun n : ℕ => (n:ℝ)^(-(2/100:ℝ)))) (by norm_num)
    (natpos.mono fun n hn => Real.rpow_pos_of_pos hn _)
  have tend {f : ℕ → ℕ} {a : ℝ} (H : Growth (fun n => (f n:ℝ)) a) (ha : 0<a) (c : ℝ) :
      ∀ᶠ n in atTop, c ≤ (f n:ℝ) := (growth_tendsto H (fun _ => by positivity) ha).eventually_ge_atTop c
  obtain ⟨e,n₀,graph⟩ := selector_graph_parameters γ hg Gr hf
  have bpos := (tend segment_growth (by norm_num) 1).mono fun n h => (by linarith : 0 < (Nbar n:ℝ))
  have tpos := (tend subset_growth (by norm_num) 1).mono fun n h => (by linarith : 0 < (tSel n:ℝ))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (1:ℕ), boundMu,
    growth_less rows_growth lin (by norm_num) natpos, growth_less local_budget_growth lin (by norm_num) natpos,
    growth_less subset_growth segment_growth (by norm_num) bpos, growth_less (threshold_growth γ hg) subset_growth (by norm_num) tpos,
    bpos,tend agreement_growth (by norm_num) 1,tend (threshold_growth γ hg) (by norm_num) (200*(e:ℝ)+1),
    tend local_budget_growth (by norm_num) 4] with n hn h1 hu hm hd ht hτ hb hG hτe hd4
  have gp : 0 < gSel n := by exact_mod_cast (by linarith : (0:ℝ)<gSel n)
  have tp : 0 < τ n := by dsimp [τ]; exact_mod_cast (by linarith [(Nat.cast_nonneg e : (0:ℝ)≤e)] : (0:ℝ)<tauSel γ n)
  let s := ellSel γ n + 1
  have small := sparse_budget_bound γ (gSelG Gr γ n) gp (by exact_mod_cast hd)
    (by exact_mod_cast hb) (by exact_mod_cast ht) tp (by exact_mod_cast hτ)
  have pack : (100:ℝ)*d n ≤ (τ n:ℝ)*s := by
    have h₁ : (d n:ℝ)*gSel n ≤ wSel n := by exact_mod_cast Nat.div_mul_le_self (wSel n) (gSel n)
    have h₂ := Nat.le_ceil ((100*(wSel n:ℝ))/((τ n:ℝ)*gSel n))
    have den : (0:ℝ) < (τ n:ℝ)*gSel n := by positivity
    have h₃ := (div_le_iff₀ den).mp h₂
    change 100*(wSel n:ℝ) ≤ (ellSel γ n:ℝ)*((τ n:ℝ)*gSel n) at h₃
    have h₄ : 100*(d n:ℝ) ≤ (τ n:ℝ)*ellSel γ n := by
      apply le_of_mul_le_mul_right _ (by exact_mod_cast gp : (0:ℝ)<gSel n)
      linarith [show (τ n:ℝ)*ellSel γ n*gSel n = (ellSel γ n:ℝ)*((τ n:ℝ)*gSel n) by ring,
        show 100*(d n:ℝ)*gSel n=100*((d n:ℝ)*gSel n) by ring]
    dsimp [s]; push_cast; nlinarith [(Nat.cast_nonneg (τ n) : (0:ℝ) ≤ τ n)]
  have gh : ((gSelG Gr γ n).h:ℝ) ≤ (n:ℝ)^e := by exact_mod_cast (graph n hn).2.trans (Nat.pow_le_pow_left (by exact_mod_cast hm) e)
  apply small.trans
  change (mSel n:ℝ)*(n:ℝ)^d n*(((gSelG Gr γ n).h:ℝ)*(μ n)^τ n)^s ≤ _
  calc
    _ ≤ (n:ℝ)*(n:ℝ)^d n*((n:ℝ)^e*(μ n)^τ n)^s := by
      have nn : 0 ≤ μ n := by dsimp [μ]; positivity
      gcongr
    _ ≤ _ := decaying_product (by exact_mod_cast h1) (by dsimp [μ]; positivity) hu
      (by dsimp [τ]; linarith) pack (by exact_mod_cast hd4)

end
end NoisyOWMPC.SelectorRecovery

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

namespace NoisyOWMPC.SelectorRecovery
open Real Asymptotics Filter Classical Finset NoisyOWMPC.ReleaseSymmetry
noncomputable section

private theorem product_success {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∑ x,u x=1) (hv : ∑ y,v y=1)
    (upos : ∀ x, 0 ≤ u x) (vpos : ∀ y, 0 ≤ v y)
    (S : A → Prop) (M : A → B → Prop) (ε : ℝ) (h : ∀ x, wprob v (fun y => ¬ M x y) ≤ ε) :
    1-wprob u (fun x => ¬ S x)-ε ≤ wprob (fun z : A × B => u z.1*v z.2) (fun z => S z.1 ∧ M z.1 z.2) := by
  have comp {I : Type} [Fintype I] (p : I → ℝ) (P : I → Prop) :
      wprob p P + wprob p (fun i => ¬ P i) = ∑ i,p i := by
    unfold wprob; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases hh : P i <;> simp [hh]
  have C := comp u S
  rw [hu] at C
  rw [show 1-wprob u (fun x => ¬ S x)-ε=wprob u S-(∑ x,u x)*ε by rw [hu]; linarith]
  unfold wprob
  rw [sum_mul,← sum_sub_distrib,Fintype.sum_prod_type]
  apply sum_le_sum; intro x _
  have m := comp v (M x)
  rw [hv] at m
  have err := h x
  have ep : 0 ≤ ε := (show 0 ≤ wprob v (fun y => ¬ M x y) by unfold wprob; apply sum_nonneg; intro y _; split <;> simp [vpos]).trans err
  by_cases sx : S x
  · simp only [sx,if_true,true_and]
    have f : (∑ y, if M x y then u x*v y else 0) = u x*wprob v (M x) := by
      unfold wprob; rw [mul_sum]; apply sum_congr rfl; intro y _; split <;> simp_all
    rw [f]; nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1-ε ≤ wprob v (M x)) (upos x)]
  · simp [sx,mul_nonneg (upos x) ep]

def voteMargin {n : ℕ} (γ : ℚ) (K : SelKey n) (V : Finset (Fin n)) : Prop :=
  selCoin n K V=false ∨ mSel n/2+2*gSel n ≤ (strong γ K V).card

/-- Finite binomial law for a deterministic selection of disjoint rows. -/
def honestVoteLaw (γ : ℚ) (n : ℕ) : Prop := ∀ K : SelKey n, ∃ p : ℝ, p ≤ 1/2 ∧
  1/2-p = below (bernPoly (1/2) ^ tSel n) (tSel n/2+1+tauSel γ n) -
    below (bernPoly (1/2) ^ tSel n) (tSel n/2+1) ∧
  wprob (fairW n) (fun V => ¬voteMargin γ K V) =
    below (bernPoly p ^ mSel n) (mSel n/2+1+(2*gSel n-1)) -
    below (bernPoly (1/2) ^ mSel n) (mSel n/2+1)

theorem construction_of_honest_vote_law
    (law : ∀ γ : ℚ, 0 < γ → (γ:ℝ)<1 → ∀ᶠ n : ℕ in atTop, honestVoteLaw γ n) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γsel : ℚ, 0 < γsel → (γsel : ℝ) < γ₀ →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
        ∃ K : ℝ, ∀ N : ℕ → ℕ, AdmissibleN N → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
            wprob (fun z : ((selectorTest N Gr γsel).St lam ×
                (Fin ((selectorTest N Gr γsel).κ lam) → Bool)) × Finset (Fin (N lam)) =>
                (selectorTest N Gr γsel).sampW lam z.1.1 *
                  (1 / 2 : ℝ) ^ ((selectorTest N Gr γsel).κ lam) * fairW (N lam) z.2)
              (fun z => selectorRecoveryEvent N Gr γsel lam z.1.1 z.1.2 z.2) ∧
          ∀ ξ : Fin ((selectorTest N Gr γsel).κ lam) → Bool,
            1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
              wprob (fun z : (selectorTest N Gr γsel).St lam × Finset (Fin (N lam)) =>
                  (selectorTest N Gr γsel).sampW lam z.1 * fairW (N lam) z.2)
                (fun z => selectorRecoveryEvent N Gr γsel lam z.1 ξ z.2) := by
  apply construction_of_canonical_certificate
  refine ⟨1,by norm_num,?_⟩
  intro γ hg hs Gr hGr
  obtain ⟨C,c⟩ := vote_decay γ hg
  refine ⟨1+C,?_⟩
  have bp := (growth_tendsto segment_growth (fun n => Nat.cast_nonneg _) (by norm_num)).eventually_ge_atTop 1
  have tb := growth_less subset_growth segment_growth (by norm_num) (bp.mono fun n h => (by linarith : 0<(Nbar n:ℝ)))
  have ev := (law γ hg hs).and ((sparse_failure_decay γ hg Gr hGr).and (c.and (tb.and (eventually_ge_atTop (1:ℕ)))))
  obtain ⟨n₀,H⟩ := eventually_atTop.mp ev
  intro N hN
  refine ⟨n₀,?_⟩
  intro l hl
  let n := N l
  obtain ⟨L,S,c',ht,hn⟩ := H n (hl.trans (hN.2 l).2)
  let G := gSelG Gr γ n
  have sub : tSel n ≤ Nbar n := by exact_mod_cast ht
  have inst : Nonempty (Sample (Nbar n) (tSel n)) := Fintype.card_pos_iff.mp (by
    simpa [Sample,Fintype.card_finset_len] using Nat.choose_pos sub)
  have uniform (A : Type) [Fintype A] [Nonempty A] : ∑ x,unifW A x=1 := by
    simp [unifW,nsmul_eq_mul,Fintype.card_ne_zero]
  have success := product_success (unifW (Table G)) (fairW n)
    (uniform _)
    (by simp [fairW,nsmul_eq_mul,one_div,inv_pow])
    (fun x => by unfold unifW; positivity) (fun y => by unfold fairW; positivity)
    (locallySparse γ G) (fun T => voteMargin γ (fun j => T j (G.γ j (fun _ => false))))
    (C*(n:ℝ)^(-(13/1000:ℝ))) (by
      intro T
      obtain ⟨p,ph,weak,eq⟩ := L (fun j => T j (G.γ j (fun _ => false)))
      rw [eq]
      have ts : 0<tSel n := by dsimp [tSel]; split <;> omega
      exact c' p ph (weak.trans_le (inner_band_bound ts _ _)) _)
  apply le_trans _ success
  have cmp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) (by norm_num : -(1:ℝ) ≤ -(13/1000))
  change 1-(1+C)*(n:ℝ)^(-(13/1000:ℝ)) ≤ 1-wprob _ _-C*(n:ℝ)^(-(13/1000:ℝ))
  dsimp [G] at *
  linarith
end
end NoisyOWMPC.SelectorRecovery

namespace NoisyOWMPC.SelectorRecovery
open Classical Finset
noncomputable section

def keyPos {n : ℕ} (K : SelKey n) : Fin (mSel n) × Fin (tSel n) ↪ Fin n where
  toFun v := ⟨v.1.val*Nbar n + ((K v.1).val.orderEmbOfFin (K v.1).property v.2).val, by
    let j := v.1
    let a := (K j).val.orderEmbOfFin (K j).property v.2
    have lt := a.isLt
    have h := Nat.mul_le_mul_right (Nbar n) j.isLt
    have endpos : mSel n*Nbar n ≤ n := by simpa [Nbar,mul_comm] using Nat.div_mul_le_self n (mSel n)
    change j.val*Nbar n+a.val<n
    rw [Nat.succ_mul] at h
    omega⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    let u := (K i).val.orderEmbOfFin (K i).property a
    let v := (K j).val.orderEmbOfFin (K j).property b
    have he : i.val*Nbar n+u.val=j.val*Nbar n+v.val := congrArg Fin.val eq
    have hb : 0 < Nbar n := by have := u.isLt; omega
    have dd := congrArg (· / Nbar n) he
    simp only [Nat.mul_comm _ (Nbar n), Nat.mul_add_div hb,Nat.div_eq_of_lt u.isLt,
      Nat.div_eq_of_lt v.isLt,Nat.add_zero] at dd
    cases Fin.ext dd
    have uv := Fin.ext (Nat.add_left_cancel he)
    have ab := ((K i).val.orderEmbOfFin (K i).property).injective uv
    cases ab; rfl

theorem keyPos_count {n : ℕ} (K : SelKey n) (V : Finset (Fin n)) (j) :
    segCount n V j (K j).val =
      (univ.filter fun i : Fin (tSel n) => keyPos K (j,i) ∈ V).card := by
  let e := (K j).val.orderEmbOfFin (K j).property
  have im : univ.map e.toEmbedding = (K j).val := map_orderEmbOfFin_univ _ _
  unfold segCount; rw [← im,filter_map,card_map]; congr 1
  ext i; simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨v,hv,eq⟩; exact (Fin.ext eq : v=keyPos K (j,i)) ▸ hv
  · intro hi; exact ⟨keyPos K (j,i),hi,rfl⟩

private def bitEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun V i := decide (i ∈ V)
  invFun f := univ.filter fun i => f i=true
  left_inv V := by ext i; simp
  right_inv f := by funext i; cases h : f i <;> simp [h]

private theorem uniform_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (P : B → Prop) :
    wprob (unifW A) (fun a => P (e a)) = wprob (unifW B) P := by
  unfold wprob unifW
  rw [Fintype.card_congr e]
  exact e.sum_comp (fun b => if P b then 1/(Fintype.card B:ℝ) else 0)

private theorem uniform_first {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (P : A → Prop) :
    wprob (unifW (A×B)) (fun z => P z.1) = wprob (unifW A) P := by
  unfold wprob unifW; rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro a _
  by_cases h : P a
  · simp [h,nsmul_eq_mul,one_div,mul_inv_rev,Fintype.card_ne_zero,mul_assoc]
  · simp [h]

theorem fair_projection {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (e : I ↪ Fin n) (P : (I → Bool) → Prop) :
    wprob (fairW n) (fun V => P (fun i => decide (e i ∈ V))) = wprob (unifW (I → Bool)) P := by
  let R := Set.range e
  let J := {j : Fin n // j ∉ R}
  let b : I ⊕ J ≃ Fin n := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl J)).trans
    (Equiv.sumCompl (· ∈ R))
  let z := ((bitEquiv n).trans (b.symm.arrowCongr (Equiv.refl Bool))).trans
    (Equiv.sumArrowEquivProdArrow I J Bool)
  have eq : fairW n = unifW (Finset (Fin n)) := by funext V; simp [fairW,unifW,one_div,inv_pow]
  rw [eq]
  exact (uniform_equiv z (fun v => P v.1)).trans (uniform_first (B:=J → Bool) P)

private theorem curry_uniform (m t : ℕ) (P : (Fin m → Fin t → Bool) → Prop) :
    wprob (unifW (Fin m × Fin t → Bool)) (fun f => P (fun i j => f (i,j))) = wprob (unifW _) P :=
  uniform_equiv (Equiv.curry (Fin m) (Fin t) Bool) P

attribute [local irreducible] wprob unifW in
theorem fair_rows {n m t : ℕ} (e : Fin m × Fin t ↪ Fin n) (P : (Fin m → Fin t → Bool) → Prop) :
    wprob (fairW n) (fun V => P (fun j i => decide (e (j,i) ∈ V))) = wprob (unifW _) P := by
  have h := fair_projection (n:=n) (I:=Fin m × Fin t) e (fun f => P (fun j i => f (j,i)))
  calc
    _ = _ := h
    _ = _ := by convert! curry_uniform m t P using 1 <;> congr!
end
end NoisyOWMPC.SelectorRecovery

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

namespace NoisyOWMPC.SelectorRecovery
open Finset Filter Classical NoisyOWMPC.ReleaseSymmetry
noncomputable section

theorem honest_vote_law_exact (γ : ℚ) (n : ℕ) (hg : 0<gSel n) (hp : 0<tauSel γ n) : honestVoteLaw γ n := by
  let m := mSel n
  let t := tSel n
  let τ := tauSel γ n
  let g := gSel n
  let R := Fin t → Bool
  let win := fun f : R => t/2 < rowCount f
  let strongWin := fun f : R => t/2+τ < rowCount f
  let X (f : Fin m → R) := (univ.filter fun j => win (f j)).card
  let Y (f : Fin m → R) := (univ.filter fun j => strongWin (f j)).card
  let k := m/2
  let c := k+1+(2*g-1)
  have odd : Odd t := by
    dsimp [t,tSel]; split
    · refine ⟨⌊((n:ℝ)^(36/100:ℝ)-1)/2⌋₊+1,?_⟩; omega
    · refine ⟨⌊((n:ℝ)^(36/100:ℝ)-1)/2⌋₊,?_⟩; omega
  have od := odd; obtain ⟨u,hu⟩ := od
  have par := row_parameters t τ odd
  let w := unifW (Fin m → R)
  let p := wprob (unifW R) strongWin
  have lower (f : Fin m → R) : Y f ≤ X f := by
    apply card_le_card; intro j h; apply mem_filter.mpr
    have hh := (mem_filter.mp h).2
    exact ⟨mem_univ _,lt_of_le_of_lt (Nat.le_add_right _ _) hh⟩
  have outer (P : R → Prop) [DecidablePred P] (a : ℕ) :
      wprob w (fun f => (univ.filter (fun j => P (f j))).card<a) =
        below (bernPoly (wprob (unifW R) P)^m) a := by
    dsimp [w]; rw [uniform_function]; apply Eq.trans _ (iid_below _ (uniform_total' R) P m a); congr!
  have lo : wprob w (fun f => X f<k+1) = below (bernPoly (1/2)^m) (k+1) := by
    rw [←par.1]; dsimp only [X]; convert! outer win (k+1) using 1 <;> congr!
  have hi : wprob w (fun f => Y f<c) = below (bernPoly p^m) c := by
    dsimp only [Y]; convert! outer strongWin c using 1 <;> congr!
  have diff : wprob w (fun f => k<X f ∧ Y f<c) = below (bernPoly p^m) c - below (bernPoly (1/2)^m) (k+1) := by
    rw [←hi,←lo,eq_sub_iff_add_eq]; unfold wprob; rw [←sum_add_distrib]
    apply sum_congr rfl; intro f _
    have le := lower f
    have gc : k<c := by dsimp [c,g]; omega
    by_cases h : k < X f
    · have z : ¬ X f<k+1 := by omega
      simp [h,z]
    · have z : X f<k+1 := by omega
      have y : Y f<c := by omega
      simp [h,z,y]
  intro K
  refine ⟨p,par.2.1,par.2.2,?_⟩
  let bits := fun (V : Finset (Fin n)) (j : Fin m) (i : Fin t) => decide (keyPos K (j,i) ∈ V)
  have eq (V) : ¬voteMargin γ K V ↔ k<X (bits V) ∧ Y (bits V)<c := by
    have count (j) : segCount n V j (K j).val = rowCount (bits V j) := by
      simp [keyPos_count,rowCount,bits]; congr!
    have ow : (univ.filter fun j => tSel n < 2*segCount n V j (K j).val) =
        univ.filter (fun j => win (bits V j)) := by
      ext j; simp only [mem_filter,mem_univ,true_and,count,win]; change (t<_) ↔ _; omega
    have sw : strong γ K V = univ.filter (fun j => strongWin (bits V j)) := by
      ext j; simp only [strong,mem_filter,mem_univ,true_and,count,strongWin]
      change t+2*τ ≤ _ ↔ _; omega
    simp only [voteMargin,selCoin,ow,sw,decide_eq_false_iff_not,not_or,not_not,not_le]
    change (m < 2*X (bits V) ∧ Y (bits V) < m/2+2*g) ↔ k<X (bits V) ∧ Y (bits V)<c
    dsimp [k,c]; change 0<g at hg; omega
  calc
    _ = wprob (fairW n) (fun V => k<X (bits V) ∧ Y (bits V)<c) := by
      unfold wprob; apply sum_congr rfl; intro V _; by_cases h : ¬voteMargin γ K V
      · simp [h,(eq V).mp h]
      · simp [h,not_congr (eq V) |>.mp h]
    _ = wprob w (fun f => k<X f ∧ Y f<c) := by
      exact fair_rows (keyPos K) (fun f => k<X f ∧ Y f<c)
    _ = _ := diff

theorem selector_recoverability :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γsel : ℚ, 0 < γsel → (γsel : ℝ) < γ₀ →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
        ∃ K : ℝ, ∀ N : ℕ → ℕ, AdmissibleN N → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
            wprob (fun z : ((selectorTest N Gr γsel).St lam ×
                (Fin ((selectorTest N Gr γsel).κ lam) → Bool)) × Finset (Fin (N lam)) =>
                (selectorTest N Gr γsel).sampW lam z.1.1 *
                  (1 / 2 : ℝ) ^ ((selectorTest N Gr γsel).κ lam) * fairW (N lam) z.2)
              (fun z => selectorRecoveryEvent N Gr γsel lam z.1.1 z.1.2 z.2) ∧
          ∀ ξ : Fin ((selectorTest N Gr γsel).κ lam) → Bool,
            1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
              wprob (fun z : (selectorTest N Gr γsel).St lam × Finset (Fin (N lam)) =>
                  (selectorTest N Gr γsel).sampW lam z.1 * fairW (N lam) z.2)
                (fun z => selectorRecoveryEvent N Gr γsel lam z.1 ξ z.2) := by
  apply construction_of_honest_vote_law
  intro γ hg _
  have gp := (growth_tendsto agreement_growth (fun n => Nat.cast_nonneg _) (by norm_num)).eventually_ge_atTop 1
  have tp := (growth_tendsto (threshold_growth γ hg) (fun n => Nat.cast_nonneg _) (by norm_num)).eventually_ge_atTop 1
  filter_upwards [gp,tp] with n g t
  exact honest_vote_law_exact γ n (by exact_mod_cast (by linarith : (0:ℝ)<gSel n))
    (by exact_mod_cast (by linarith : (0:ℝ)<tauSel γ n))
end
end NoisyOWMPC.SelectorRecovery

open NoisyOWMPC
open Classical in
theorem solution :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γsel : ℚ, 0 < γsel → (γsel : ℝ) < γ₀ →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
        ∃ K : ℝ, ∀ N : ℕ → ℕ, AdmissibleN N → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
            wprob (fun z : ((selectorTest N Gr γsel).St lam ×
                (Fin ((selectorTest N Gr γsel).κ lam) → Bool)) × Finset (Fin (N lam)) =>
                (selectorTest N Gr γsel).sampW lam z.1.1 *
                  (1 / 2 : ℝ) ^ ((selectorTest N Gr γsel).κ lam) * fairW (N lam) z.2)
              (fun z => 
                ∀ U ⊆ z.2, (z.2 \ U).card ≤ wSel (N lam) →
                    (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam z.1.1 z.1.2) U ≠
                      (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam z.1.1 z.1.2) z.2 →
                    z.1.2 ∈ (selectorTest N Gr γsel).recov lam z.1.1 z.2 U) ∧
          ∀ ξ : Fin ((selectorTest N Gr γsel).κ lam) → Bool,
            1 - K * (N lam : ℝ) ^ (-(13 / 1000 : ℝ)) ≤
              wprob (fun z : (selectorTest N Gr γsel).St lam × Finset (Fin (N lam)) =>
                  (selectorTest N Gr γsel).sampW lam z.1 * fairW (N lam) z.2)
                (fun z => 
                  ∀ U ⊆ z.2, (z.2 \ U).card ≤ wSel (N lam) →
                      (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam z.1 ξ) U ≠
                        (selectorTest N Gr γsel).coin lam ((selectorTest N Gr γsel).recons lam z.1 ξ) z.2 →
                      ξ ∈ (selectorTest N Gr γsel).recov lam z.1 z.2 U) := by
  exact SelectorRecovery.selector_recoverability
