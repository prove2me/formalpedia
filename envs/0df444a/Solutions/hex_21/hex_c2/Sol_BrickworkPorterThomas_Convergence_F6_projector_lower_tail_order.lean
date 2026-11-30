-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.F6_projector_lower_tail_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:36.575265+00:00
-- url     : https://prove2.me/submissions/518bdfe0-2e2a-458f-9cf1-45d09333edaa

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_da.hex_0d.Thm_BrickworkPorterThomas_Convergence_design_mass_moments
import Theorems.hex_72.hex_ba.Thm_BrickworkPorterThomas_Convergence_haar_mass_centered_moment
open MeasureTheory
open scoped ComplexConjugate
namespace BPT_F6
open BrickworkPorterThomas.Convergence
def Agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x y : Bits N) : Prop := ∀ q, q ∉ Set.range e → x q = y q
lemma mem_range_two {N : ℕ} (e : Fin 2 ↪ Fin N) (q : Fin N) :
    q ∈ Set.range e ↔ q = e 0 ∨ q = e 1 := by
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a <;> simp
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
lemma liftGate_eq {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) (x y : Bits N) :
    liftGate e G x y = @ite _ (Agree e x y) (Classical.propDecidable _) (G (x ∘ e) (y ∘ e)) 0 := by
  unfold liftGate Agree; split_ifs <;> rfl
lemma lift_mul_lift_apply {N : ℕ} (e f : Fin 2 ↪ Fin N) (hef : ∀ a b, e a ≠ f b)
    (G H : QMat 2) (x y : Bits N) :
    (liftGate e G * liftGate f H) x y =
      @ite _ (∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q) (Classical.propDecidable _)
        (G (x ∘ e) (y ∘ e) * H (x ∘ f) (y ∘ f)) 0 := by
  classical
  have hfe : ∀ b, f b ∉ Set.range e := by
    rintro b ⟨a, ha⟩; exact hef a b ha
  have hef' : ∀ a, e a ∉ Set.range f := by
    rintro a ⟨b, hb⟩; exact hef a b hb.symm
  let z1 : Bits N := fun q => if q ∈ Set.range e then y q else x q
  have hz1e : z1 ∘ e = y ∘ e := by funext a; simp only [z1, Function.comp_apply, Set.mem_range_self, if_true]
  have hz1f : z1 ∘ f = x ∘ f := by funext b; simp only [z1, Function.comp_apply, if_neg (hfe b)]
  rw [Matrix.mul_apply, Finset.sum_eq_single z1]
  · simp only [liftGate_eq, hz1e, hz1f]
    have hA : Agree e x z1 := fun q hq => by simp only [z1, if_neg hq]
    rw [if_pos hA]
    by_cases hC : ∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q
    · have hB : Agree f z1 y := by
        intro q hq
        by_cases hqe : q ∈ Set.range e
        · simp only [z1, if_pos hqe]
        · simp only [z1, if_neg hqe]; exact hC q hqe hq
      rw [if_pos hB, if_pos hC]
    · have hB : ¬ Agree f z1 y := by
        intro hB; apply hC; intro q hqe hqf
        have := hB q hqf; simp only [z1, if_neg hqe] at this; exact this
      rw [if_neg hB, if_neg hC]; simp
  · intro z _ hz
    simp only [liftGate_eq]
    by_cases h1 : Agree e x z
    · by_cases h2 : Agree f z y
      · exfalso; apply hz; funext q
        by_cases hqe : q ∈ Set.range e
        · have hqf : q ∉ Set.range f := by
            obtain ⟨a, rfl⟩ := hqe; exact hef' a
          simp only [z1, if_pos hqe]; exact h2 q hqf
        · simp only [z1, if_neg hqe]; exact (h1 q hqe).symm
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
lemma liftGate_comm {N : ℕ} (e f : Fin 2 ↪ Fin N) (hef : ∀ a b, e a ≠ f b) (G H : QMat 2) :
    liftGate e G * liftGate f H = liftGate f H * liftGate e G := by
  classical
  ext x y
  rw [lift_mul_lift_apply e f hef, lift_mul_lift_apply f e (fun a b h => hef b a h.symm)]
  by_cases hC : ∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q
  · have hC' : ∀ q, q ∉ Set.range f → q ∉ Set.range e → x q = y q := fun q h1 h2 => hC q h2 h1
    rw [if_pos hC, if_pos hC', mul_comm]
  · have hC' : ¬ ∀ q, q ∉ Set.range f → q ∉ Set.range e → x q = y q :=
      fun h => hC fun q h1 h2 => h q h2 h1
    rw [if_neg hC, if_neg hC']
def ins {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : Bits N :=
  fun q => if q = e 0 then w 0 else if q = e 1 then w 1 else x q
lemma ins_comp {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : ins e w x ∘ e = w := by
  funext a; fin_cases a
  · simp [ins]
  · have : e 1 ≠ e 0 := fun h => by simpa using e.injective h
    simp [ins, this]
lemma agree_ins {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : Agree e x (ins e w x) := by
  intro q hq
  rw [mem_range_two] at hq; push Not at hq
  simp [ins, hq.1, hq.2]
lemma ins_of_agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x z : Bits N) (h : Agree e x z) :
    ins e (z ∘ e) x = z := by
  funext q
  by_cases h0 : q = e 0
  · subst h0; simp [ins]
  by_cases h1 : q = e 1
  · subst h1; simp [ins, h0]
  · have hq : q ∉ Set.range e := by rw [mem_range_two]; tauto
    simp [ins, h0, h1, h q hq]
lemma agree_trans {N : ℕ} (e : Fin 2 ↪ Fin N) {x y z : Bits N} (h1 : Agree e x y) (h2 : Agree e y z) :
    Agree e x z := fun q hq => (h1 q hq).trans (h2 q hq)
lemma agree_symm {N : ℕ} (e : Fin 2 ↪ Fin N) {x y : Bits N} (h1 : Agree e x y) : Agree e y x :=
  fun q hq => (h1 q hq).symm
open Classical in
lemma sum_agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x : Bits N) (φ : Bits 2 → ℂ) :
    ∑ z ∈ Finset.univ.filter (fun z => Agree e x z), φ (z ∘ e) = ∑ w, φ w := by
  apply Finset.sum_nbij' (fun z => z ∘ e) (fun w => ins e w x)
  · intro z _; exact Finset.mem_univ _
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq]
    exact agree_ins e w x
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hz
    exact ins_of_agree e x z hz
  · intro w _; exact ins_comp e w x
  · intro z _; rfl
lemma liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (G H : QMat 2) :
    liftGate e G * liftGate e H = liftGate e (G * H) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : Agree e x y
  · rw [liftGate_eq e (G * H), if_pos hxy, Matrix.mul_apply]
    rw [← sum_agree e x (fun w => G (x ∘ e) w * H w (y ∘ e))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [liftGate_eq]
    by_cases hz : Agree e x z
    · rw [if_pos hz, if_pos (agree_trans e (agree_symm e hz) hxy), if_pos hz]
    · rw [if_neg hz, if_neg hz]; simp
  · rw [liftGate_eq e (G * H), if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [liftGate_eq]
    by_cases hz : Agree e x z
    · have : ¬ Agree e z y := fun h => hxy (agree_trans e hz h)
      rw [if_neg this]; simp
    · rw [if_neg hz]; simp
lemma liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  classical
  ext x y
  rw [liftGate_eq]
  by_cases hxy : x = y
  · subst hxy; simp [Agree]
  · rw [Matrix.one_apply_ne hxy]
    by_cases h : Agree e x y
    · rw [if_pos h]
      have : x ∘ e ≠ y ∘ e := by
        intro h2; apply hxy; funext q
        by_cases hq : q ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hq; exact congrFun h2 a
        · exact h q hq
      exact Matrix.one_apply_ne this
    · rw [if_neg h]
lemma liftGate_conjTranspose {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) :
    (liftGate e G).conjTranspose = liftGate e G.conjTranspose := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply, liftGate_eq, liftGate_eq]
  by_cases h : Agree e x y
  · rw [if_pos (agree_symm e h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (agree_symm e h')), if_neg h]; simp
lemma liftGate_unitary {N : ℕ} (e : Fin 2 ↪ Fin N) (G : SU4) :
    (liftGate e G.val).conjTranspose * liftGate e G.val = 1 := by
  rw [liftGate_conjTranspose, liftGate_mul]
  have : (G.val).conjTranspose * G.val = 1 := by
    have := (Matrix.mem_specialUnitaryGroup_iff.mp G.2).1
    exact Matrix.mem_unitaryGroup_iff'.mp this
  rw [this, liftGate_one]
lemma continuous_liftGate {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous fun G : QMat 2 => liftGate e G := by
  classical
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [liftGate_eq]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
lemma sum_normSq_eq {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ((∑ y, ‖c y‖ ^ 2 : ℝ) : ℂ) = dotProduct (star c) c := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma isometry_sum {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.conjTranspose * A = 1) (w : ι → ℂ) :
    ∑ y, ‖(Matrix.mulVec A w) y‖ ^ 2 = ∑ y, ‖w y‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_normSq_eq, sum_normSq_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
lemma mass_invariant {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.conjTranspose * A = 1) (T : Finset ι)
    (hT : ∀ y z, A y z ≠ 0 → (y ∈ T ↔ z ∈ T)) (v : ι → ℂ) :
    ∑ y ∈ T, ‖(Matrix.mulVec A v) y‖ ^ 2 = ∑ y ∈ T, ‖v y‖ ^ 2 := by
  classical
  let w : ι → ℂ := fun z => if z ∈ T then v z else 0
  have h1 : ∀ y ∈ T, (Matrix.mulVec A v) y = (Matrix.mulVec A w) y := by
    intro y hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ T
    · simp [w, hz]
    · by_cases hA0 : A y z = 0
      · simp [hA0]
      · exact absurd ((hT y z hA0).mp hy) hz
  have h2 : ∀ y, y ∉ T → (Matrix.mulVec A w) y = 0 := by
    intro y hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ T
    · by_cases hA0 : A y z = 0
      · simp [hA0]
      · exact absurd ((hT y z hA0).mpr hz) hy
    · simp [w, hz]
  have h3 : ∑ y ∈ T, ‖(Matrix.mulVec A v) y‖ ^ 2 = ∑ y, ‖(Matrix.mulVec A w) y‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun y hy => by rw [h1 y hy]
    · intro y _ hy; rw [h2 y hy]; simp
  rw [h3, isometry_sum A hA w, ← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun y hy => by simp [w, hy]
  · intro y _ hy; simp [w, hy]
lemma two_mul_mod (M p : ℕ) (hp : p < M) :
    (2 * p + 2) % (2 * M) = if 2 * p + 2 < 2 * M then 2 * p + 2 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : 2 * p + 2 = 2 * M := by omega
    rw [this, Nat.mod_self]
lemma bp_val (M l : ℕ) (p : Fin M) (a : Fin 2) :
    (ShallowShadows.ShadowNorm.brickPair M l p a).val =
      if l % 2 = 0 then 2 * p.val + a.val
      else if a = 0 then 2 * p.val + 1 else (2 * p.val + 2) % (2 * M) := by
  unfold ShallowShadows.ShadowNorm.brickPair
  split_ifs with h1 h2 <;> fin_cases a <;> first | rfl | simp_all
lemma brickPair_disjoint (M l : ℕ) (p q : Fin M) (hpq : p ≠ q) (a b : Fin 2) :
    ShallowShadows.ShadowNorm.brickPair M l p a ≠ ShallowShadows.ShadowNorm.brickPair M l q b := by
  have hp := p.isLt; have hq := q.isLt
  have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  intro h
  have h2 := congrArg Fin.val h
  rw [bp_val, bp_val, two_mul_mod M _ hp, two_mul_mod M _ hq] at h2
  have ha := a.isLt; have hb := b.isLt
  fin_cases a <;> fin_cases b <;> simp at h2 <;> split_ifs at h2 <;> omega
lemma layer_split_list {K : ℕ} {α : Type} [DecidableEq α] (F F' : α → QMat K) (p : α) :
    ∀ L : List α, L.Nodup → p ∈ L → (∀ q ∈ L, q ≠ p → F' q = F q) → F' p = 1 →
      (∀ q ∈ L, q ≠ p → Commute (F p) (F q)) →
      (L.map F).prod = F p * (L.map F').prod
  | [], _, hp, _, _, _ => by simp at hp
  | a :: L, hnd, hp, hF', hF'p, hc => by
    rw [List.nodup_cons] at hnd
    by_cases ha : a = p
    · subst ha
      have : L.map F' = L.map F := List.map_congr_left fun q hq =>
        hF' q (List.mem_cons_of_mem _ hq) (fun h => hnd.1 (h ▸ hq))
      simp [this, hF'p]
    · have hpL : p ∈ L := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := layer_split_list F F' p L hnd.2 hpL (fun q hq hqp => hF' q (List.mem_cons_of_mem _ hq) hqp)
        hF'p (fun q hq hqp => hc q (List.mem_cons_of_mem _ hq) hqp)
      simp only [List.map_cons, List.prod_cons]
      rw [ih, hF' a List.mem_cons_self ha, ← mul_assoc, ← mul_assoc,
        (hc a List.mem_cons_self ha).eq]
abbrev bp (M l : ℕ) (p : Fin M) : Fin 2 ↪ Fin (2 * M) := ShallowShadows.ShadowNorm.brickPair M l p
lemma layer_split (M l : ℕ) (g g' : Fin M → SU4) (p : Fin M)
    (hg' : ∀ q, q ≠ p → g' q = g q) (hp : g' p = 1) :
    layerMat M l g = liftGate (bp M l p) (g p).val * layerMat M l g' := by
  unfold layerMat
  apply layer_split_list (fun q => liftGate (bp M l q) (g q).val)
    (fun q => liftGate (bp M l q) (g' q).val) p
  · exact List.nodup_finRange M
  · exact List.mem_finRange p
  · intro q _ hq; simp only [hg' q hq]
  · simp only [hp, OneMemClass.coe_one, liftGate_one]
  · intro q _ hq; exact liftGate_comm _ _ (brickPair_disjoint M l p q (Ne.symm hq)) _ _
lemma circuit_succ (M l : ℕ) (g : Gates M (l + 1)) :
    circuitMat M (l + 1) g = layerMat M l (g (Fin.last l)) * circuitMat M l (fun j => g j.castSucc) := by
  unfold circuitMat
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_last, Fin.coe_castSucc]
lemma circuit_decomp (M l : ℕ) (g : Gates M (l + 1)) (p : Fin M) :
    circuitMat M (l + 1) g = liftGate (bp M l p) (g (Fin.last l) p).val * restCircuit g p := by
  unfold restCircuit
  have hpre : (fun j : Fin l => removeFinal g p j.castSucc) = (fun j => g j.castSucc) := by
    funext j q
    have := Fin.castSucc_ne_last j
    simp [removeFinal, this]
  rw [circuit_succ, circuit_succ, hpre,
    layer_split M l (g (Fin.last l)) (removeFinal g p (Fin.last l)) p, mul_assoc]
  · intro q hq; simp [removeFinal, hq]
  · simp [removeFinal]
lemma mem_finalPair (M l : ℕ) (p : Fin M) (a : Fin 2) : bp M l p a ∈ finalPair M l p := by
  unfold finalPair; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
open Classical in
lemma mass_rest (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
  rw [circuit_decomp M l g p]
  have h := mass_invariant (liftGate (bp M l p) (g (Fin.last l) p).val)
    (liftGate_unitary _ _) (Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q))
    ?_ (fun z => restCircuit g p z (zeroBits (2 * M)))
  · simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  · intro y z hyz
    rw [liftGate_eq] at hyz
    by_cases hag : Agree (bp M l p) y z
    · have key : ∀ q, q ∉ S → y q = z q := by
        intro q hq
        apply hag q
        rintro ⟨a, rfl⟩
        exact hq (hS (mem_finalPair M l p a))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h q hq; rw [← key q hq]; exact h q hq
      · intro h q hq; rw [key q hq]; exact h q hq
    · rw [if_neg hag] at hyz; exact absurd rfl hyz
open Classical in
lemma marginal_eq_filter (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
  unfold marginalMass
  apply Finset.sum_nbij' (fun z => glue S z x) (fun y => fun q => y q.val)
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro q hq; simp [glue, hq]
  · intro y _; exact Finset.mem_univ _
  · intro z _; funext q; simp [glue, q.2]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter] at hy
    funext q
    by_cases hq : q ∈ S
    · simp [glue, hq]
    · simp [glue, hq, hy q hq]
  · intro z _; rfl
open Classical in
theorem marg_eq (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M)))
    (x : Bits (2 * M)) (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 := by
  rw [marginal_eq_filter, mass_rest M l p S x hS g]
instance haar_prob {ι : Type} [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (haarSU ι) :=
  ⟨Measure.haarMeasure_self⟩
instance scQ (n : ℕ) : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Bits n → Bits n → ℂ))
instance scSU4 : SecondCountableTopology SU4 :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance scL (M : ℕ) : SecondCountableTopology (Fin M → SU4) := inferInstance
instance omL (M : ℕ) : OpensMeasurableSpace (Fin M → SU4) := inferInstance
instance omG (M l : ℕ) : OpensMeasurableSpace (Gates M l) := inferInstance
lemma continuous_layerMat (M j : ℕ) : Continuous fun g : Fin M → SU4 => layerMat M j g := by
  unfold layerMat
  exact continuous_list_prod _ fun i _ =>
    (continuous_liftGate _).comp (continuous_subtype_val.comp (continuous_apply i))
lemma continuous_foldl (M : ℕ) {l : ℕ} : ∀ (L : List (Fin l)) (U0 : Gates M l → QMat (2 * M)),
    Continuous U0 →
    Continuous fun g => L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) (U0 g)
  | [], _, h => h
  | a :: L, U0, h => continuous_foldl M L _
      (((continuous_layerMat M a.val).comp (continuous_apply a)).mul h)
lemma continuous_circuitMat (M l : ℕ) : Continuous (circuitMat M l) :=
  continuous_foldl M _ (fun _ => 1) continuous_const
lemma measurable_circuitMat (M l : ℕ) : Measurable (circuitMat M l) :=
  (continuous_circuitMat M l).measurable
lemma integrable_cont {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ) (hc : Continuous h) :
    Integrable h μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
instance circuitLaw_prob (M l : ℕ) : IsProbabilityMeasure (circuitLaw M l) :=
  Measure.isProbabilityMeasure_map (measurable_circuitMat M l).aemeasurable
instance haarLaw_prob (N : ℕ) : IsProbabilityMeasure (haarLaw N) :=
  Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable
lemma integrable_circuitLaw (M l : ℕ) (h : QMat (2 * M) → ℝ) (hc : Continuous h) :
    Integrable h (circuitLaw M l) :=
  (integrable_map_measure hc.measurable.aestronglyMeasurable
    (measurable_circuitMat M l).aemeasurable).mpr
    (integrable_cont _ _ (hc.comp (continuous_circuitMat M l)))
lemma integrable_haarLaw (N : ℕ) (h : QMat N → ℝ) (hc : Continuous h) :
    Integrable h (haarLaw N) :=
  (integrable_map_measure hc.measurable.aestronglyMeasurable
    continuous_subtype_val.measurable.aemeasurable).mpr
    (integrable_cont _ _ (hc.comp continuous_subtype_val))
lemma integral_circuitLaw (M l : ℕ) (h : QMat (2 * M) → ℝ) (hc : Continuous h) :
    ∫ U, h U ∂circuitLaw M l = ∫ g, h (circuitMat M l g) ∂gateLaw M l :=
  integral_map (measurable_circuitMat M l).aemeasurable hc.measurable.aestronglyMeasurable
lemma continuous_mass {N : ℕ} (T : Finset (Bits N)) :
    Continuous fun U : QMat N => ∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 :=
  continuous_finsetSum _ fun y _ =>
    (((continuous_apply (zeroBits N)).comp (continuous_apply y)).norm).pow 2
lemma centered_diff {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) (F : X → ℝ) (G : Y → ℝ)
    (hF : ∀ m : ℕ, Integrable (fun x => F x ^ m) μ) (hG : ∀ m : ℕ, Integrable (fun y => G y ^ m) ν)
    (a ε : ℝ) (ha : 0 ≤ a) (j : ℕ) (hd : ∀ m ≤ j, |∫ x, F x ^ m ∂μ - ∫ y, G y ^ m ∂ν| ≤ ε) :
    |∫ x, (F x - a) ^ j ∂μ - ∫ y, (G y - a) ^ j ∂ν| ≤ (1 + a) ^ j * ε := by
  have expand : ∀ t : ℝ, (t - a) ^ j =
      ∑ m ∈ Finset.range (j + 1), t ^ m * (-a) ^ (j - m) * (j.choose m : ℝ) := by
    intro t; rw [sub_eq_add_neg, add_pow]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun m _ => ((hF m).mul_const _).mul_const _),
    integral_finsetSum _ (fun m _ => ((hG m).mul_const _).mul_const _), ← Finset.sum_sub_distrib]
  simp_rw [integral_mul_const, ← sub_mul]
  have h1a : (1 + a) ^ j = ∑ m ∈ Finset.range (j + 1), a ^ (j - m) * (j.choose m : ℝ) := by
    rw [add_pow]; simp
  rw [h1a, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm' : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg ha, Nat.abs_cast]
  have := hd m hm'
  have h0 : 0 ≤ a ^ (j - m) * (j.choose m : ℝ) := by positivity
  nlinarith [abs_nonneg (∫ x, F x ^ m ∂μ - ∫ y, G y ^ m ∂ν)]
end BPT_F6
namespace BPT_F6
open BrickworkPorterThomas.Convergence
open Classical in
lemma card_T (M : ℕ) (S : Finset (Fin (2 * M))) (x : Bits (2 * M)) :
    (Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q)).card = 2 ^ S.card := by
  have h1 : (Finset.univ : Finset (S → Fin 2)).card = 2 ^ S.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [← h1]; symm
  apply Finset.card_nbij' (fun z => glue S z x) (fun y => fun q => y q.val)
  · intro z _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    intro q hq; simp [glue, hq]
  · intro y _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro z _; funext q; simp [glue, q.2]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
    funext q
    by_cases hq : q ∈ S
    · simp [glue, hq]
    · simp [glue, hq, hy q hq]
lemma card_finalPair (M l : ℕ) (p : Fin M) : (finalPair M l p).card = 2 := by
  unfold finalPair; rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
set_option maxHeartbeats 1000000 in
open Classical in
theorem tail_general (M l k j : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (hS : finalPair M l p ⊆ S) (hj : 2 ≤ j) (hjeven : Even j) (hjk : j ≤ k)
    (hdesign : IsApproxDesign (circuitLaw M (l + 1)) k (designTol M k)) :
    gateLaw M (l + 1) {g | marginalMass p S x g < (2 : ℝ) ^ S.card / (2 * (2 : ℝ) ^ (2 * M))} ≤
      ENNReal.ofReal ((2 : ℝ) ^ j * j.factorial / ((2 : ℝ) ^ S.card) ^ (j / 2)) := by
  set T := Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q) with hTdef
  set d : ℝ := (2 : ℝ) ^ (2 * M) with hd
  set r : ℝ := (2 : ℝ) ^ S.card with hr
  have hTcard : (T.card : ℝ) = r := by rw [hTdef, card_T]; push_cast; rfl
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hdpos : 0 < d := by linarith
  have hS2 : 2 ≤ S.card := by
    have := Finset.card_le_card hS; rwa [card_finalPair] at this
  have hSn : S.card ≤ 2 * M := by
    have := Finset.card_le_univ S; simpa using this
  have hr4 : 4 ≤ r := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ S.card := pow_le_pow_right₀ (by norm_num) hS2
    norm_num at this; linarith
  have hrd : r ≤ d := pow_le_pow_right₀ (by norm_num) hSn
  set a : ℝ := (T.card : ℝ) / (2 : ℝ) ^ (2 * M) with ha_def
  have ha' : a = r / d := by rw [ha_def, hTcard]
  have ha0 : 0 ≤ a := by rw [ha']; positivity
  have ha1 : a ≤ 1 := by rw [ha', div_le_one hdpos]; exact hrd
  set f : QMat (2 * M) → ℝ := fun U => ∑ y ∈ T, ‖U y (zeroBits (2 * M))‖ ^ 2 with hf
  have hfc : Continuous f := continuous_mass T
  have hset : {g | marginalMass p S x g < r / (2 * d)} =
      {g | f (circuitMat M (l + 1) g) < a / 2} := by
    ext g
    simp only [Set.mem_setOf_eq]
    rw [marg_eq M l p S x hS g, ha']
    have : r / d / 2 = r / (2 * d) := by field_simp
    rw [this]
  rw [hset]
  obtain ⟨h, rfl⟩ := hjeven
  have hh2 : (h + h) / 2 = h := by omega
  rw [hh2]
  set Z : Gates M (l + 1) → ℝ := fun g => (f (circuitMat M (l + 1) g) - a) ^ (h + h) with hZ
  have hsub : {g | f (circuitMat M (l + 1) g) < a / 2} ⊆ {g | (a / 2) ^ (h + h) ≤ Z g} := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    have : (f (circuitMat M (l + 1) g) - a) ^ (h + h) = (a - f (circuitMat M (l + 1) g)) ^ (h + h) := by
      rw [← neg_sub, Even.neg_pow ⟨h, rfl⟩]
    simp only [hZ]
    rw [this]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hZc : Continuous Z := ((hfc.comp (continuous_circuitMat M (l + 1))).sub continuous_const).pow _
  have hZint : Integrable Z (gateLaw M (l + 1)) := integrable_cont _ _ hZc
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun g => Even.pow_nonneg ⟨h, rfl⟩ _) hZint ((a / 2) ^ (h + h))
  have hint : ∫ g, (f (circuitMat M (l + 1) g) - a) ^ (h + h) ∂gateLaw M (l + 1) =
      ∫ U, (f U - a) ^ (h + h) ∂circuitLaw M (l + 1) :=
    (integral_circuitLaw M (l + 1) (fun U => (f U - a) ^ (h + h))
      ((hfc.sub continuous_const).pow _)).symm
  have hdiff := centered_diff (circuitLaw M (l + 1)) (haarLaw (2 * M)) f f
    (fun m => integrable_circuitLaw _ _ _ (hfc.pow m)) (fun m => integrable_haarLaw _ _ (hfc.pow m))
    a (designError (circuitLaw M (l + 1)) k) ha0 (h + h)
    (fun m hm => BrickworkPorterThomas.Convergence.design_mass_moments M (l + 1) k m T
      (le_trans hm hjk))
  have hhaar := BrickworkPorterThomas.Convergence.haar_mass_centered_moment (2 * M) T (h + h) hj
    ⟨h, rfl⟩
  rw [hh2] at hhaar
  have hhaar' : ∫ U, (f U - a) ^ (h + h) ∂haarLaw (2 * M) ≤
      ((h + h).factorial : ℝ) * r ^ h / (2 * d ^ (h + h)) := by
    rw [← hTcard]; exact hhaar
  have hε : designError (circuitLaw M (l + 1)) k ≤ (d⁻¹) ^ k := hdesign
  have hεk : (d⁻¹) ^ k ≤ (d⁻¹) ^ (h + h) :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) hjk
  have h1a : (1 + a) ^ (h + h) ≤ 2 ^ (h + h) := pow_le_pow_left₀ (by linarith) (by linarith) _
  set P := (gateLaw M (l + 1)).real {g | (a / 2) ^ (h + h) ≤ Z g} with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hmain : (a / 2) ^ (h + h) * P ≤
      ((h + h).factorial : ℝ) * r ^ h / (2 * d ^ (h + h)) + 2 ^ (h + h) * (d⁻¹) ^ (h + h) := by
    have hεnn : 0 ≤ designError (circuitLaw M (l + 1)) k := le_trans (abs_nonneg _)
      (BrickworkPorterThomas.Convergence.design_mass_moments M (l + 1) k 0 T (Nat.zero_le _))
    have e1 := (abs_le.mp hdiff).2
    have : (1 + a) ^ (h + h) * designError (circuitLaw M (l + 1)) k ≤ 2 ^ (h + h) * (d⁻¹) ^ (h + h) :=
      mul_le_mul h1a (hε.trans hεk) hεnn (by positivity)
    calc (a / 2) ^ (h + h) * P ≤ ∫ g, (f (circuitMat M (l + 1) g) - a) ^ (h + h) ∂gateLaw M (l + 1) := hmark
      _ ≤ _ := by rw [hint]; linarith
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
  have hmono : (gateLaw M (l + 1) {g | f (circuitMat M (l + 1) g) < a / 2}).toReal ≤ P :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  refine hmono.trans ?_
  set ρ : ℝ := r ^ h with hρ
  set Q : ℝ := (4 : ℝ) ^ h with hQ
  set D : ℝ := d ^ (h + h) with hD
  set F : ℝ := ((h + h).factorial : ℝ) with hF
  have hDpos : 0 < D := by positivity
  have hρQ : Q ≤ ρ := pow_le_pow_left₀ (by norm_num) hr4 h
  have hQpos : 0 < Q := by positivity
  have hF2 : 2 ≤ F := by
    have : 2 ≤ (h + h).factorial := by
      have h1 : (2 : ℕ).factorial ≤ (h + h).factorial := Nat.factorial_le (by omega)
      simpa using h1
    simp only [hF]; exact_mod_cast this
  have e2 : (2 : ℝ) ^ (h + h) = Q := by rw [hQ, pow_add, ← mul_pow]; norm_num
  have e3 : (a / 2) ^ (h + h) = ρ ^ 2 / (Q * D) := by
    have hdne : d ≠ 0 := hdpos.ne'
    rw [ha', hρ, hD, ← e2, div_div, div_pow, mul_pow, ← pow_mul, mul_comm (2 ^ (h + h)) (d ^ (h + h))]
    ring
  have e4 : (d⁻¹) ^ (h + h) = 1 / D := by rw [hD, inv_pow, one_div]
  rw [e3, e4, e2] at hmain
  rw [e2]
  have hmain' : ρ ^ 2 * P ≤ Q * F * ρ / 2 + Q ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmain (le_of_lt (mul_pos hQpos hDpos))
    have l1 : Q * D * (ρ ^ 2 / (Q * D) * P) = ρ ^ 2 * P := by field_simp
    have l2 : Q * D * (F * ρ / (2 * D) + Q * (1 / D)) = Q * F * ρ / 2 + Q ^ 2 := by field_simp
    linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le hQpos hρQ
  rw [le_div_iff₀ hρpos]
  have hFρ : 2 * Q ≤ F * ρ := by nlinarith
  have : ρ * (P * ρ) ≤ ρ * (Q * F) := by nlinarith
  nlinarith
end BPT_F6
namespace BPT_F6
open BrickworkPorterThomas.Convergence
lemma finalPair_sub (M l : ℕ) (p i : Fin M) : finalPair M l p ⊆ expandedInterval M l p i := by
  intro q hq
  unfold finalPair at hq
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hq
  unfold expandedInterval
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hb := (bp M l p 0).isLt
  have hi := i.isLt
  have hp := p.isLt
  have hv0 := bp_val M l p 0
  have hv1 := bp_val M l p 1
  rw [two_mul_mod M _ hp] at hv1
  fin_cases a
  · refine ⟨2 * i.val, by omega, ?_⟩
    show (bp M l p 0).val = _
    have : (bp M l p 0).val + 2 * M - 2 * i.val + 2 * i.val = (bp M l p 0).val + 2 * M := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · refine ⟨2 * i.val + 1, by omega, ?_⟩
    show (bp M l p 1).val = _
    have : (bp M l p 0).val + 2 * M - 2 * i.val + (2 * i.val + 1) = (bp M l p 0).val + 1 + 2 * M := by
      omega
    rw [this, Nat.add_mod_right, hv1, hv0]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hl : l % 2 = 0
    · simp only [hl, if_true, Fin.val_zero, Fin.val_one, add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [hl, if_false, h10, if_true]
      rw [show 2 * p.val + 1 + 1 = 2 * p.val + 2 by ring, two_mul_mod M _ hp]
end BPT_F6
open BrickworkPorterThomas.Convergence in
theorem solution (M l k j : ℕ) (p i : Fin M)
    (x : Bits (2 * M)) (hM : 1 ≤ M) (hj : 2 ≤ j) (hjeven : Even j) (hjk : j ≤ k)
    (hdesign : IsApproxDesign (circuitLaw M (l + 1)) k (designTol M k)) :
    let S := expandedInterval M l p i
    gateLaw M (l + 1)
        {g | marginalMass p S x g < (2 : ℝ) ^ S.card / (2 * (2 : ℝ) ^ (2 * M))} ≤
      ENNReal.ofReal ((2 : ℝ) ^ j * j.factorial / ((2 : ℝ) ^ S.card) ^ (j / 2)) := by
  intro S
  exact BPT_F6.tail_general M l k j p S x (BPT_F6.finalPair_sub M l p i) hj hjeven hjk hdesign
