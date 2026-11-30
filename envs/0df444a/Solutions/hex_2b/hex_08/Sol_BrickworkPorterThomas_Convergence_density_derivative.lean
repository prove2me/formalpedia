-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.density_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:30:46.287786+00:00
-- url     : https://prove2.me/submissions/a8ec7ea1-51ae-424b-88b2-49fb2a82d03b

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
import Theorems.hex_43.hex_58.Thm_BrickworkPorterThomas_Convergence_haar_mass_law
import Theorems.hex_d6.hex_48.Thm_BrickworkPorterThomas_Convergence_output_basic
open MeasureTheory
open scoped ComplexConjugate
namespace BPT_F9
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
lemma su_unitary (G : SU4) : (G.val).conjTranspose * G.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp G.2).1
instance haar_left {ι : Type} [Fintype ι] [DecidableEq ι] : (haarSU ι).IsMulLeftInvariant := by
  unfold haarSU; infer_instance
def tw {M l : ℕ} (p : Fin M) (H : SU4) (g : Gates M (l + 1)) : Gates M (l + 1) :=
  fun j q => if j = Fin.last l ∧ q = p then H * g j q else g j q
lemma continuous_tw {M l : ℕ} (p : Fin M) :
    Continuous fun x : SU4 × Gates M (l + 1) => tw p x.1 x.2 := by
  refine continuous_pi fun j => continuous_pi fun q => ?_
  by_cases h : j = Fin.last l ∧ q = p
  · simp only [tw, if_pos h]
    exact continuous_fst.mul ((continuous_apply q).comp ((continuous_apply j).comp continuous_snd))
  · simp only [tw, if_neg h]
    exact (continuous_apply q).comp ((continuous_apply j).comp continuous_snd)
lemma gateLaw_tw {M l : ℕ} (p : Fin M) (H : SU4) :
    (gateLaw M (l + 1)).map (tw p H) = gateLaw M (l + 1) := by
  unfold gateLaw
  have h1 : tw (l := l) p H = fun (g : Gates M (l + 1)) j =>
      (fun (r : Fin M → SU4) q => if j = Fin.last l ∧ q = p then H * r q else r q) (g j) := rfl
  have hcont : ∀ j : Fin (l + 1), Continuous
      (fun (r : Fin M → SU4) q => if j = Fin.last l ∧ q = p then H * r q else r q) := by
    intro j
    refine continuous_pi fun q => ?_
    by_cases h : j = Fin.last l ∧ q = p
    · simp only [if_pos h]
      exact continuous_const.mul (continuous_apply q)
    · simp only [if_neg h]
      exact continuous_apply q
  rw [h1, Measure.pi_map_pi (fun j => (hcont j).measurable.aemeasurable)]
  congr 1; funext j
  have h2 : (fun (r : Fin M → SU4) q => if j = Fin.last l ∧ q = p then H * r q else r q) =
      fun r q => (fun (G : SU4) => if j = Fin.last l ∧ q = p then H * G else G) (r q) := by
    funext r q; by_cases h : j = Fin.last l ∧ q = p <;> simp [h]
  have hc2 : ∀ q : Fin M, Continuous (fun (G : SU4) => if j = Fin.last l ∧ q = p then H * G else G) := by
    intro q
    by_cases h : j = Fin.last l ∧ q = p
    · simp only [if_pos h]; exact continuous_const.mul continuous_id
    · simp only [if_neg h]; exact continuous_id
  rw [h2, Measure.pi_map_pi (fun q => (hc2 q).measurable.aemeasurable)]
  congr 1; funext q
  by_cases h : j = Fin.last l ∧ q = p
  · simp only [if_pos h]
    exact map_mul_left_eq_self _ H
  · simp only [if_neg h]
    exact Measure.map_id
noncomputable def Fo {M l : ℕ} (b : Bits (2 * M)) (g : Gates M (l + 1)) : ℝ :=
  outProb b (circuitMat M (l + 1) g)
lemma continuous_Fo {M l : ℕ} (b : Bits (2 * M)) : Continuous (Fo (l := l) b) := by
  unfold Fo outProb
  exact (((continuous_apply (zeroBits (2 * M))).comp (continuous_apply b)).comp
    (continuous_circuitMat M (l + 1))).norm.pow 2
lemma outputLaw_eq {M l : ℕ} (b : Bits (2 * M)) (p : Fin M) (A : Set ℝ) (hA : MeasurableSet A) :
    outputLaw M (l + 1) b A =
      ∫⁻ g, ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) A ∂gateLaw M (l + 1) := by
  have hc : Continuous fun x : SU4 × Gates M (l + 1) => Fo b (tw p x.1 x.2) :=
    (continuous_Fo b).comp (continuous_tw p)
  have hS : MeasurableSet ((fun x : SU4 × Gates M (l + 1) => Fo b (tw p x.1 x.2)) ⁻¹' A) :=
    hc.measurable hA
  have e0 : outputLaw M (l + 1) b = (gateLaw M (l + 1)).map (Fo b) := rfl
  have e1 : ∀ H : SU4, gateLaw M (l + 1) ((fun g => (H, g)) ⁻¹'
      ((fun x : SU4 × Gates M (l + 1) => Fo b (tw p x.1 x.2)) ⁻¹' A)) = outputLaw M (l + 1) b A := by
    intro H
    have hm : Measurable (tw (l := l) p H) :=
      ((continuous_tw p).comp (continuous_const.prodMk continuous_id)).measurable
    calc gateLaw M (l + 1) ((fun g => (H, g)) ⁻¹'
          ((fun x : SU4 × Gates M (l + 1) => Fo b (tw p x.1 x.2)) ⁻¹' A))
          = gateLaw M (l + 1) (tw p H ⁻¹' (Fo b ⁻¹' A)) := rfl
      _ = ((gateLaw M (l + 1)).map (tw p H)) (Fo b ⁻¹' A) :=
          (Measure.map_apply hm ((continuous_Fo b).measurable hA)).symm
      _ = gateLaw M (l + 1) (Fo b ⁻¹' A) := by rw [gateLaw_tw]
      _ = outputLaw M (l + 1) b A := by rw [e0, Measure.map_apply (continuous_Fo b).measurable hA]
  calc outputLaw M (l + 1) b A = ∫⁻ _H, outputLaw M (l + 1) b A ∂haarSU (Bits 2) := by simp
    _ = ((haarSU (Bits 2)).prod (gateLaw M (l + 1)))
          ((fun x : SU4 × Gates M (l + 1) => Fo b (tw p x.1 x.2)) ⁻¹' A) := by
        rw [Measure.prod_apply hS]; simp_rw [e1]
    _ = ∫⁻ g, haarSU (Bits 2) ((fun H => (H, g)) ⁻¹'
          ((fun x : SU4 × Gates M (l + 1) => Fo b (tw p x.1 x.2)) ⁻¹' A)) ∂gateLaw M (l + 1) :=
        Measure.prod_apply_symm hS
    _ = _ := by
        refine lintegral_congr fun g => ?_
        have hm : Measurable fun H : SU4 => Fo b (tw p H g) :=
          ((continuous_Fo b).comp ((continuous_tw p).comp (continuous_id.prodMk continuous_const))).measurable
        rw [Measure.map_apply hm hA]
        rfl
lemma restCircuit_tw {M l : ℕ} (p : Fin M) (H : SU4) (g : Gates M (l + 1)) :
    restCircuit (tw p H g) p = restCircuit g p := by
  unfold restCircuit
  congr 1
  funext j q
  unfold removeFinal tw
  by_cases h : j = Fin.last l ∧ q = p <;> simp [h]
lemma tw_last {M l : ℕ} (p : Fin M) (H : SU4) (g : Gates M (l + 1)) :
    tw p H g (Fin.last l) p = H * g (Fin.last l) p := by
  simp [tw]
def vv {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1)) : Bits 2 → ℂ :=
  fun w => restCircuit g p (ins (bp M l p) w b) (zeroBits (2 * M))
lemma entry_eq {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1)) (X : QMat 2) :
    (liftGate (bp M l p) X * restCircuit g p) b (zeroBits (2 * M)) =
      (Matrix.mulVec X (vv p b g)) (b ∘ bp M l p) := by
  classical
  rw [Matrix.mul_apply]
  have h := sum_agree (bp M l p) b (fun w => X (b ∘ bp M l p) w * vv p b g w)
  simp only [Matrix.mulVec, dotProduct]
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [liftGate_eq]
  by_cases hz : Agree (bp M l p) b z
  · rw [if_pos hz, if_pos hz]; unfold vv; rw [ins_of_agree _ _ _ hz]
  · rw [if_neg hz, if_neg hz, zero_mul]
lemma agree_of_fp {M l : ℕ} (p : Fin M) (b y : Bits (2 * M))
    (hy : ∀ q, q ∉ finalPair M l p → y q = b q) : Agree (bp M l p) b y := by
  intro q hq
  refine (hy q fun hm => hq ?_).symm
  unfold finalPair at hm
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hm
  exact ⟨a, rfl⟩
lemma R_eq {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1)) :
    finalGateMass p b g = ∑ w, ‖vv p b g w‖ ^ 2 := by
  classical
  unfold finalGateMass
  rw [marginal_eq_filter]
  apply Finset.sum_nbij' (fun y => y ∘ bp M l p) (fun w => ins (bp M l p) w b)
  · intro y _; exact Finset.mem_univ _
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq]
    intro q hq
    refine (agree_ins (bp M l p) w b q ?_).symm
    rintro ⟨a, rfl⟩
    exact hq (mem_finalPair M l p a)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hy
    exact ins_of_agree _ _ _ (agree_of_fp p b y hy)
  · intro w _; exact ins_comp _ _ _
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hy
    unfold vv; rw [ins_of_agree _ _ _ (agree_of_fp p b y hy)]
lemma kernel_eq {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1))
    (hR : 0 < finalGateMass p b g) :
    (haarSU (Bits 2)).map (fun H => Fo b (tw p H g)) =
      (ProbabilityTheory.betaMeasure 1 3).map (fun x => finalGateMass p b g * x) := by
  set R := finalGateMass p b g with hRdef
  set G := g (Fin.last l) p with hG
  set w' := Matrix.mulVec G.val (vv p b g) with hw'def
  have hw' : ∑ y, ‖w' y‖ ^ 2 = R := by rw [hw'def, isometry_sum _ (su_unitary G), hRdef, R_eq]
  set c : ℂ := (((Real.sqrt R)⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ ^ 2 * R = 1 := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hR.le,
      inv_mul_cancel₀ hR.ne']
  set u : Bits 2 → ℂ := c • w' with hudef
  have hu : ∑ y, ‖u y‖ ^ 2 = 1 := by
    simp only [hudef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hw', hcn]
  set a := b ∘ bp M l p with ha
  have key : ∀ H : SU4, Fo b (tw p H g) =
      R * ∑ y ∈ ({a} : Finset (Bits 2)), ‖(Matrix.mulVec H.val u) y‖ ^ 2 := by
    intro H
    rw [Finset.sum_singleton]
    unfold Fo outProb
    rw [circuit_decomp M l (tw p H g) p, restCircuit_tw, tw_last, entry_eq]
    have e : Matrix.mulVec H.val u = c • Matrix.mulVec (H * G).val (vv p b g) := by
      rw [hudef, Matrix.mulVec_smul, hw'def, Matrix.mulVec_mulVec]
      rfl
    rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_assoc, mul_comm R, hcn, one_mul]
  have hT1 : 0 < ({a} : Finset (Bits 2)).card := by simp
  have hT2 : ({a} : Finset (Bits 2)).card < 2 ^ 2 := by rw [Finset.card_singleton]; norm_num
  have hlaw := (haar_mass_law 2 u hu {a} hT1 hT2).1
  have h3 : ((2 ^ 2 - ({a} : Finset (Bits 2)).card : ℕ) : ℝ) = 3 := by
    rw [Finset.card_singleton]; norm_num
  rw [h3, Finset.card_singleton, Nat.cast_one] at hlaw
  have hc1 : Continuous fun H : SU4 =>
      ∑ y ∈ ({a} : Finset (Bits 2)), ‖(Matrix.mulVec H.val u) y‖ ^ 2 :=
    continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).comp (continuous_subtype_val.matrix_mulVec continuous_const)).norm.pow 2
  calc (haarSU (Bits 2)).map (fun H => Fo b (tw p H g)) =
        (haarSU (Bits 2)).map ((fun x => R * x) ∘ fun H : SU4 =>
          ∑ y ∈ ({a} : Finset (Bits 2)), ‖(Matrix.mulVec H.val u) y‖ ^ 2) := by
        congr 1; funext H; exact key H
    _ = ((haarSU (Bits 2)).map fun H : SU4 =>
          ∑ y ∈ ({a} : Finset (Bits 2)), ‖(Matrix.mulVec H.val u) y‖ ^ 2).map (fun x => R * x) :=
        (Measure.map_map (measurable_const_mul R) hc1.measurable).symm
    _ = _ := by rw [hlaw]
lemma continuous_R {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) :
    Continuous fun g : Gates M (l + 1) => finalGateMass p b g := by
  have hrf : Continuous fun g : Gates M (l + 1) => removeFinal g p := by
    refine continuous_pi fun j => continuous_pi fun q => ?_
    by_cases h : j = Fin.last l ∧ q = p
    · simp only [removeFinal, if_pos h]; exact continuous_const
    · simp only [removeFinal, if_neg h]
      exact (continuous_apply q).comp (continuous_apply j)
  unfold finalGateMass marginalMass restCircuit
  exact continuous_finsetSum _ fun z _ => (((continuous_apply _).comp (continuous_apply _)).comp
    ((continuous_circuitMat M (l + 1)).comp hrf)).norm.pow 2
lemma liftGate_mem {N : ℕ} (e : Fin 2 ↪ Fin N) (G : SU4) :
    liftGate e G.val ∈ Matrix.unitaryGroup (Bits N) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (liftGate_unitary e G)
lemma layerMat_mem (M j : ℕ) (g : Fin M → SU4) :
    layerMat M j g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold layerMat
  apply Submonoid.list_prod_mem
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  exact liftGate_mem _ _
lemma circuitMat_mem (M l : ℕ) (g : Gates M l) :
    circuitMat M l g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold circuitMat
  suffices ∀ (L : List (Fin l)) (U : QMat (2 * M)), U ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ →
      L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) U ∈
        Matrix.unitaryGroup (Bits (2 * M)) ℂ from this _ _ (Submonoid.one_mem _)
  intro L
  induction L with
  | nil => intro U hU; exact hU
  | cons a L ih => intro U hU; exact ih _ (Submonoid.mul_mem _ (layerMat_mem _ _ _) hU)
lemma col_norm {N : ℕ} {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (z : Bits N) :
    ∑ y, ‖U y z‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) z) z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ y, (star (U y z) * U y z) = ((∑ y, ‖U y z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
  rw [h2] at h
  exact_mod_cast h
lemma R_le_one {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1)) :
    finalGateMass p b g ≤ 1 := by
  classical
  rw [R_eq]
  have hU := circuitMat_mem M (l + 1) (removeFinal g p)
  have hinj : ∀ w1 ∈ (Finset.univ : Finset (Bits 2)), ∀ w2 ∈ (Finset.univ : Finset (Bits 2)),
      ins (bp M l p) w1 b = ins (bp M l p) w2 b → w1 = w2 := by
    intro w1 _ w2 _ h
    have := congrArg (fun y => y ∘ bp M l p) h
    rwa [ins_comp, ins_comp] at this
  calc ∑ w, ‖vv p b g w‖ ^ 2
      = ∑ y ∈ Finset.univ.image (fun w => ins (bp M l p) w b),
          ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
        rw [Finset.sum_image hinj]; rfl
    _ ≤ ∑ y, ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = 1 := col_norm hU _
lemma R_nonneg {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1)) :
    0 ≤ finalGateMass p b g := by
  unfold finalGateMass marginalMass
  exact Finset.sum_nonneg fun _ _ => by positivity
noncomputable def phi (r x : ℝ) : ℝ := if 0 ≤ x ∧ x < r then 3 * (1 - x / r) ^ 2 / r else 0
noncomputable def hh (r t : ℝ) : ℝ := if 0 ≤ t ∧ t < r then 6 * (1 - t / r) / r ^ 2 else 0
lemma measurable_phi : Measurable (fun q : ℝ × ℝ => phi q.1 q.2) := by
  unfold phi
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
lemma measurable_hh : Measurable (fun q : ℝ × ℝ => hh q.1 q.2) := by
  unfold hh
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
lemma phi_nonneg (r x : ℝ) : 0 ≤ phi r x := by
  unfold phi
  split_ifs with h
  · have : 0 < r := by linarith [h.1, h.2]
    positivity
  · exact le_rfl
lemma hh_nonneg (r t : ℝ) : 0 ≤ hh r t := by
  unfold hh
  split_ifs with h
  · have hr : 0 < r := by linarith [h.1, h.2]
    have : t / r < 1 := (div_lt_one hr).mpr h.2
    have : 0 ≤ 1 - t / r := by linarith
    positivity
  · exact le_rfl
lemma hh_le (r t : ℝ) (hr : 0 < r) : hh r t ≤ 6 / r ^ 2 := by
  unfold hh
  split_ifs with h
  · have : 0 ≤ t / r := div_nonneg h.1 hr.le
    have h1 : 1 - t / r ≤ 1 := by linarith
    have : 0 < r ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right this]; linarith
  · positivity
lemma phi_anti (r x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : phi r y ≤ phi r x := by
  unfold phi
  by_cases hy : y < r
  · have hxr : x < r := lt_of_le_of_lt hxy hy
    have hr : 0 < r := by linarith
    rw [if_pos ⟨le_trans hx hxy, hy⟩, if_pos ⟨hx, hxr⟩]
    have h1 : 0 ≤ 1 - y / r := by
      have : y / r < 1 := (div_lt_one hr).mpr hy
      linarith
    have h2 : 1 - y / r ≤ 1 - x / r := by
      have : x / r ≤ y / r := div_le_div_of_nonneg_right hxy hr.le
      linarith
    have : (1 - y / r) ^ 2 ≤ (1 - x / r) ^ 2 := pow_le_pow_left₀ h1 h2 2
    gcongr
  · rw [if_neg (fun h => hy h.2)]; exact phi_nonneg r x
lemma phi_zero_val (r : ℝ) (hr : 0 < r) : phi r 0 = 3 / r := by
  simp [phi, hr]
lemma phi_one (r : ℝ) (hr : r ≤ 1) : phi r 1 = 0 := by
  unfold phi; rw [if_neg]; intro h; linarith [h.2]
lemma ofReal_phi_le (r x : ℝ) : ENNReal.ofReal (phi r x) ≤ 3 * (ENNReal.ofReal r)⁻¹ := by
  by_cases hr : 0 < r
  · by_cases hx : 0 ≤ x
    · calc ENNReal.ofReal (phi r x) ≤ ENNReal.ofReal (phi r 0) :=
            ENNReal.ofReal_le_ofReal (phi_anti r 0 x le_rfl hx)
        _ = 3 * (ENNReal.ofReal r)⁻¹ := by
            rw [phi_zero_val r hr, ENNReal.ofReal_div_of_pos hr, div_eq_mul_inv]; simp
    · have : phi r x = 0 := by unfold phi; rw [if_neg]; intro h; exact hx h.1
      rw [this]; simp
  · have : ENNReal.ofReal r = 0 := ENNReal.ofReal_eq_zero.2 (not_lt.mp hr)
    rw [this, ENNReal.inv_zero, ENNReal.mul_top (by norm_num)]; exact le_top
lemma ofReal_phi_zero (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (phi r 0) = 3 * (ENNReal.ofReal r)⁻¹ := by
  rw [phi_zero_val r hr, ENNReal.ofReal_div_of_pos hr, div_eq_mul_inv]; simp
lemma hh_intble (r : ℝ) (hr : 0 < r) (a b : ℝ) : IntervalIntegrable (hh r) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 6 / r ^ 2) measure_Ioc_lt_top.ne ?_ ?_
  · exact (measurable_hh.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg r t)]; exact hh_le r t hr
lemma hh_integral (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    ∫ t in (0:ℝ)..x, hh r t = phi r 0 - phi r x := by
  set m := min x r with hm
  have hm0 : 0 ≤ m := le_min hx hr.le
  have hmr : m ≤ r := min_le_right _ _
  have hmx : m ≤ x := min_le_left _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh_intble r hr 0 m) (hh_intble r hr m x)]
  have e1 : ∫ t in (0:ℝ)..m, hh r t = ∫ t in (0:ℝ)..m, 6 * (1 - t / r) / r ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hm0] at ht
    simp only [hh]
    by_cases htr : t < r
    · rw [if_pos ⟨ht.1, htr⟩]
    · have : t = r := le_antisymm (ht.2.trans hmr) (not_lt.mp htr)
      rw [if_neg (fun h => htr h.2), this, div_self hr.ne']; ring
  have e2 : ∫ t in m..x, hh r t = 0 := by
    by_cases hxr : x < r
    · have : m = x := min_eq_left hxr.le
      rw [this, intervalIntegral.integral_same]
    · have : m = r := min_eq_right (not_lt.mp hxr)
      rw [this]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => ?_)]
      · simp
      · rw [Set.uIcc_of_le (not_lt.mp hxr)] at ht
        simp only [hh]; rw [if_neg]; intro h; linarith [ht.1, h.2]
  have hQ : ∀ t ∈ Set.uIcc (0:ℝ) m, HasDerivAt (fun t => -(3 * (1 - t / r) ^ 2 / r))
      (6 * (1 - t / r) / r ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun t => 1 - t / r) (-(1 / r)) t := by
      simpa using ((hasDerivAt_id t).div_const r).const_sub 1
    have h2 := (((h1.pow 2).const_mul 3).div_const r).neg
    exact h2.congr_deriv (by push_cast; ring)
  rw [e1, e2, add_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [phi_zero_val r hr]
  by_cases hxr : x < r
  · have : m = x := min_eq_left hxr.le
    rw [this]; simp only [phi, if_pos (And.intro hx hxr)]; ring
  · have : m = r := min_eq_right (not_lt.mp hxr)
    rw [this]; simp only [phi, if_neg (fun h : 0 ≤ x ∧ x < r => hxr h.2)]
    rw [div_self hr.ne']; ring
lemma phi_ftc (r x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (phi r 0) = ENNReal.ofReal (phi r x) + ∫⁻ t in Set.Ioc 0 x, ENNReal.ofReal (hh r t) := by
  by_cases hr : 0 < r
  · have hi : IntegrableOn (hh r) (Set.Ioc 0 x) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (hh_intble r hr 0 x)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (hh_nonneg r)),
      ← intervalIntegral.integral_of_le hx, hh_integral r x hr hx,
      ← ENNReal.ofReal_add (phi_nonneg r x) (by linarith [phi_anti r 0 x le_rfl hx])]
    congr 1; ring
  · have h0 : ∀ y, phi r y = 0 := fun y => by
      unfold phi; rw [if_neg]; intro h; exact hr (by linarith [h.1, h.2])
    rw [h0, h0, setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ENNReal))
      (fun t ht => by
        simp only [hh]; rw [if_neg]; · simp
        intro h; exact hr (by linarith [h.1, h.2]))]
    simp
lemma beta13 : ProbabilityTheory.beta 1 3 = 1 / 3 := by
  unfold ProbabilityTheory.beta
  rw [show (3:ℝ) = (2:ℕ) + 1 by norm_num, show (1:ℝ) + ((2:ℕ) + 1) = (3:ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_one]
  norm_num [Nat.factorial]
lemma kernel_density (r : ℝ) (hr : 0 < r) (B : Set ℝ) (hB : MeasurableSet B) :
    ((ProbabilityTheory.betaMeasure 1 3).map (fun x => r * x)) B =
      ∫⁻ x in B, ENNReal.ofReal (phi r x) := by
  rw [Measure.map_apply (measurable_const_mul r) hB, ProbabilityTheory.betaMeasure,
    withDensity_apply _ (measurable_const_mul r hB)]
  have hm : Measurable (fun x : ℝ => r * x) := measurable_const_mul r
  set G : ℝ → ENNReal := B.indicator (fun y => ProbabilityTheory.betaPDF 1 3 (y / r)) with hG
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ hB
    unfold ProbabilityTheory.betaPDF ProbabilityTheory.betaPDFReal
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.ite ?_ ((measurable_const.mul ((measurable_id.div_const r).pow_const _)).mul
      ((measurable_const.sub (measurable_id.div_const r)).pow_const _)) measurable_const
    exact (measurableSet_lt measurable_const (measurable_id.div_const r)).inter
      (measurableSet_lt (measurable_id.div_const r) measurable_const)
  have e1 : ∫⁻ x in (fun x => r * x) ⁻¹' B, ProbabilityTheory.betaPDF 1 3 x =
      ∫⁻ x, G (r * x) := by
    rw [← lintegral_indicator (hm hB)]
    congr 1; funext x
    simp only [hG, Set.indicator, Set.mem_preimage, mul_div_cancel_left₀ x hr.ne']
    rfl
  have e2 : ∫⁻ x, G (r * x) = ENNReal.ofReal |r⁻¹| * ∫⁻ y, G y := by
    rw [← lintegral_map hGm hm, Real.map_volume_mul_left hr.ne', lintegral_smul_measure]
    rfl
  rw [e1, e2, ← lintegral_indicator hB, ← lintegral_const_mul _ hGm]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with y hy
  simp only [hG, Set.indicator]
  split_ifs with hyB
  · rw [abs_of_pos (inv_pos.mpr hr), ProbabilityTheory.betaPDF_eq, beta13,
      ← ENNReal.ofReal_mul (inv_pos.mpr hr).le]
    congr 1
    simp only [phi]
    by_cases hc : 0 < y / r ∧ y / r < 1
    · have h1 : 0 ≤ y ∧ y < r := by
        have := (div_pos_iff_of_pos_right hr).mp hc.1
        exact ⟨this.le, (div_lt_one hr).mp hc.2⟩
      rw [if_pos hc, if_pos h1]
      norm_num
      field_simp
    · have h1 : ¬ (0 ≤ y ∧ y < r) := by
        rintro ⟨h0, h1⟩
        exact hc ⟨div_pos (lt_of_le_of_ne h0 (Ne.symm hy)) hr, (div_lt_one hr).mpr h1⟩
      rw [if_neg hc, if_neg h1, mul_zero]
  · simp
lemma ac_of_dist_eq {f g : ℝ → ℝ} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc a b, dist (f x) (f y) = dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at *
  refine hg.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  refine Filter.Eventually.of_forall fun E hE => ?_
  exact Finset.sum_congr rfl fun i hi => (h _ (hE.1 i hi).1 _ (hE.1 i hi).2).symm
lemma deriv_nonpos_of_anti {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (0:ℝ) 1) : deriv f x ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · refine hd.hasDerivAt.hasDerivWithinAt.nonpos_of_antitoneOn ?_ hf
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    have hd1 : 0 < min (ε / 2) ((1 - x) / 2) := lt_min (by linarith) (by linarith [hx.2])
    refine ⟨x + min (ε / 2) ((1 - x) / 2), ⟨hεU ?_, ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd1]
      linarith [min_le_left (ε / 2) ((1 - x) / 2)]
    · linarith [hx.1]
    · linarith [min_le_right (ε / 2) ((1 - x) / 2), hx.2]
    · linarith
  · rw [deriv_zero_of_not_differentiableAt hd]
end BPT_F9
open BrickworkPorterThomas.Convergence BPT_F9 in
theorem solution : ∀ K : ℝ,
    ∀ (M l : ℕ) (b : Bits (2 * M)) (p : Fin M), 1 ≤ M →
      ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ (2 * M)) →
      ∃ f : ℝ → ℝ, IsDensity f ∧ SupportedInUnit f ∧
        outputLaw M (l + 1) b = densityLaw f ∧ AntitoneOn f (Set.Icc 0 1) ∧
        AbsolutelyContinuousOnInterval f 0 1 ∧
        ENNReal.ofReal (∫ x in (0 : ℝ)..1, |deriv f x|) =
          3 * ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) ∧
        (∫ x in (0 : ℝ)..1, |deriv f x|) ≤ 3 * K * (2 : ℝ) ^ (2 * M) := by
  intro K M l b p hM hK
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) :=
    ⟨_, rfl⟩
  rw [← hIdef] at hK ⊢
  have hRm : Measurable fun g : Gates M (l + 1) => finalGateMass p b g := (continuous_R p b).measurable
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hinvm : Measurable fun g : Gates M (l + 1) => (ENNReal.ofReal (finalGateMass p b g))⁻¹ :=
    (ENNReal.measurable_ofReal.comp hRm).inv
  have hRpos : ∀ᵐ g ∂gateLaw M (l + 1), 0 < finalGateMass p b g := by
    filter_upwards [ae_lt_top hinvm (hIdef ▸ hIfin)] with g hg
    by_contra h
    push Not at h
    rw [ENNReal.ofReal_eq_zero.2 h, ENNReal.inv_zero] at hg
    exact lt_irrefl _ hg
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ENNReal, F = fun x =>
      ∫⁻ g, ENNReal.ofReal (phi (finalGateMass p b g) x) ∂gateLaw M (l + 1) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ENNReal, H = fun t =>
      ∫⁻ g, ENNReal.ofReal (hh (finalGateMass p b g) t) ∂gateLaw M (l + 1) := ⟨_, rfl⟩
  have hjF : Measurable fun q : ℝ × Gates M (l + 1) => ENNReal.ofReal (phi (finalGateMass p b q.2) q.1) :=
    ENNReal.measurable_ofReal.comp (measurable_phi.comp ((hRm.comp measurable_snd).prodMk measurable_fst))
  have hjH : Measurable fun q : ℝ × Gates M (l + 1) => ENNReal.ofReal (hh (finalGateMass p b q.2) q.1) :=
    ENNReal.measurable_ofReal.comp (measurable_hh.comp ((hRm.comp measurable_snd).prodMk measurable_fst))
  have hFm : Measurable F := by rw [hFdef]; exact hjF.lintegral_prod_right'
  have hHm : Measurable H := by rw [hHdef]; exact hjH.lintegral_prod_right'
  have hF_le : ∀ x, F x ≤ 3 * I := by
    intro x
    rw [hFdef, hIdef, ← lintegral_const_mul 3 hinvm]
    exact lintegral_mono fun g => ofReal_phi_le _ _
  have hFfin : ∀ x, F x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hIfin) (hF_le x)
  have hF0 : F 0 = 3 * I := by
    rw [hFdef, hIdef, ← lintegral_const_mul 3 hinvm]
    refine lintegral_congr_ae ?_
    filter_upwards [hRpos] with g hg
    exact ofReal_phi_zero _ hg
  have hF1 : F 1 = 0 := by
    have : ∀ g : Gates M (l + 1), phi (finalGateMass p b g) 1 = 0 := fun g =>
      phi_one _ (R_le_one p b g)
    rw [hFdef]; simp [this]
  have hFanti : ∀ x y, 0 ≤ x → x ≤ y → F y ≤ F x := by
    intro x y hx hxy
    rw [hFdef]
    exact lintegral_mono fun g => ENNReal.ofReal_le_ofReal (phi_anti _ x y hx hxy)
  have hFTC : ∀ x, 0 ≤ x → F 0 = F x + ∫⁻ t in Set.Ioc 0 x, H t := by
    intro x hx
    have hgx : Measurable fun g : Gates M (l + 1) => ENNReal.ofReal (phi (finalGateMass p b g) x) :=
      ENNReal.measurable_ofReal.comp (measurable_phi.comp (hRm.prodMk measurable_const))
    rw [hFdef, hHdef]
    simp only
    rw [lintegral_congr fun g => phi_ftc (finalGateMass p b g) x hx, lintegral_add_left hgx]
    congr 1
    refine lintegral_lintegral_swap ?_
    exact (ENNReal.measurable_ofReal.comp (measurable_hh.comp
      ((hRm.comp measurable_fst).prodMk measurable_snd))).aemeasurable
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = Set.indicator (Set.Icc (0:ℝ) 1) (fun x => (F x).toReal) :=
    ⟨_, rfl⟩
  have hfm : Measurable f := by rw [hfdef]; exact hFm.ennreal_toReal.indicator measurableSet_Icc
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x; rw [hfdef]; exact Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x
  have hfIcc : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = (F x).toReal := fun x hx => by
    rw [hfdef, Set.indicator_of_mem hx]
  have hofReal_f : ∀ x, ENNReal.ofReal (f x) = Set.indicator (Set.Icc 0 1) F x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · rw [hfIcc x hx, Set.indicator_of_mem hx, ENNReal.ofReal_toReal (hFfin x)]
    · rw [hfdef, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  obtain ⟨hprob, hsupp, -⟩ := output_basic M (l + 1) b
  have hlaw : outputLaw M (l + 1) b = densityLaw f := by
    ext A hA
    have hB : MeasurableSet (A ∩ Set.Icc (0:ℝ) 1) := hA.inter measurableSet_Icc
    rw [densityLaw, withDensity_apply _ hA]
    simp_rw [hofReal_f]
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_comm (Set.Icc (0:ℝ) 1) A]
    rw [← measure_inter_add_sdiff A measurableSet_Icc]
    have hdiff : outputLaw M (l + 1) b (A \ Set.Icc 0 1) = 0 :=
      measure_mono_null (fun x hx => hx.2) hsupp
    rw [hdiff, add_zero, outputLaw_eq b p _ hB]
    calc ∫⁻ g, ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) (A ∩ Set.Icc 0 1) ∂gateLaw M (l + 1)
        = ∫⁻ g, (∫⁻ x in A ∩ Set.Icc 0 1, ENNReal.ofReal (phi (finalGateMass p b g) x))
            ∂gateLaw M (l + 1) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hRpos] with g hg
          rw [kernel_eq p b g hg, kernel_density _ hg _ hB]
      _ = ∫⁻ x in A ∩ Set.Icc 0 1, ∫⁻ g, ENNReal.ofReal (phi (finalGateMass p b g) x)
            ∂gateLaw M (l + 1) := by
          refine lintegral_lintegral_swap ?_
          exact (ENNReal.measurable_ofReal.comp (measurable_phi.comp
            ((hRm.comp measurable_fst).prodMk measurable_snd))).aemeasurable
      _ = ∫⁻ x in A ∩ Set.Icc 0 1, F x := by rw [hFdef]
  rw [hlaw] at hprob
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have := hprob.measure_univ
    rwa [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hfi : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : (fun x => ‖f x‖ₑ) = fun x => ENNReal.ofReal (f x) := by
      funext x; rw [Real.enorm_eq_ofReal (hf0 x)]
    rw [this, hlin]; exact ENNReal.one_lt_top
  have hf1 : ∫ x, f x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfm.aestronglyMeasurable, hlin, ENNReal.toReal_one]
  have hD : IsDensity f := ⟨hfm, hf0, hfi, hf1⟩
  have hSU : SupportedInUnit f := fun x hx => by rw [hfdef, Set.indicator_of_notMem hx]
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    intro x hx y hy hxy
    rw [hfIcc x hx, hfIcc y hy]
    exact ENNReal.toReal_mono (hFfin x) (hFanti x y hx.1 hxy)
  have hHint : ∫⁻ t in Set.Ioc 0 1, H t ≠ ⊤ := by
    have := hFTC 1 zero_le_one
    exact ne_top_of_le_ne_top (hFfin 0) (this ▸ le_add_self)
  have hHi : IntervalIntegrable (fun t => (H t).toReal) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hHint
  have h0mem : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hrep : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = f 0 - ∫ t in (0:ℝ)..x, (H t).toReal := by
    intro x hx
    have hL : ∫⁻ t in Set.Ioc 0 x, H t ≠ ⊤ :=
      ne_top_of_le_ne_top hHint (lintegral_mono_set (Set.Ioc_subset_Ioc_right hx.2))
    rw [hfIcc x hx, hfIcc 0 h0mem, intervalIntegral.integral_of_le hx.1,
      integral_toReal hHm.aemeasurable (ae_lt_top hHm hL), hFTC x hx.1,
      ENNReal.toReal_add (hFfin x) hL]
    ring
  have hAC : AbsolutelyContinuousOnInterval f 0 1 := by
    have hG := hHi.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (by rw [Set.uIcc_of_le zero_le_one]; exact h0mem)
    refine ac_of_dist_eq hG fun x hx y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx hy
    rw [hrep x hx, hrep y hy, Real.dist_eq, Real.dist_eq]
    rw [show f 0 - (∫ t in (0:ℝ)..x, (H t).toReal) - (f 0 - ∫ t in (0:ℝ)..y, (H t).toReal) =
      -((∫ t in (0:ℝ)..x, (H t).toReal) - ∫ t in (0:ℝ)..y, (H t).toReal) by ring, abs_neg]
  have hfone : f 1 = 0 := by rw [hfIcc 1 ⟨zero_le_one, le_rfl⟩, hF1, ENNReal.toReal_zero]
  have hderiv_int : ∫ x in (0:ℝ)..1, |deriv f x| = f 0 - f 1 := by
    have h1 : ∫ x in (0:ℝ)..1, |deriv f x| = ∫ x in (0:ℝ)..1, -deriv f x := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx1 hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact abs_of_nonpos (deriv_nonpos_of_anti hanti ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩)
    rw [h1, intervalIntegral.integral_neg, hAC.integral_deriv_eq_sub]; ring
  have hI1 : 1 ≤ I := by
    rw [hIdef]
    calc (1 : ENNReal) = ∫⁻ _g, 1 ∂gateLaw M (l + 1) := by simp
      _ ≤ _ := lintegral_mono fun g =>
          ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr (R_le_one p b g))
  refine ⟨f, hD, hSU, hlaw, hanti, hAC, ?_, ?_⟩
  · rw [hderiv_int, hfone, sub_zero, hfIcc 0 h0mem, ENNReal.ofReal_toReal (hFfin 0), hF0]
  · have hKd : 1 ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (2 * M)) := hI1.trans hK
    have hKd0 : 0 ≤ K * (2 : ℝ) ^ (2 * M) := by
      by_contra h
      push Not at h
      rw [ENNReal.ofReal_of_nonpos h.le] at hKd
      simp at hKd
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
    rw [ENNReal.toReal_ofReal hKd0] at h2
    rw [hderiv_int, hfone, sub_zero, hfIcc 0 h0mem, hF0, ENNReal.toReal_mul]
    norm_num
    linarith
