-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.output_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:56:08.888454+00:00
-- url     : https://prove2.me/submissions/4f463ae5-eb82-4b37-9a07-20690f8439cf

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_43.hex_58.Thm_BrickworkPorterThomas_Convergence_haar_mass_law
import Theorems.hex_18.hex_71.Thm_BrickworkPorterThomas_Convergence_beta_shift
open MeasureTheory
open scoped ComplexConjugate
namespace BPT_F8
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
lemma tv_apply {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : Set ℝ)
    (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ FoundationsRL.DECLower.tvDist μ ν := by
  unfold FoundationsRL.DECLower.tvDist
  refine le_ciSup (f := fun s : {s : Set ℝ // MeasurableSet s} => |(μ s.1).toReal - (ν s.1).toReal|)
    ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩ ⟨A, hA⟩
  rintro _ ⟨s, rfl⟩
  have h1 : (μ s.1).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h2 : (ν s.1).toReal ≤ (ν Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h3 : 0 ≤ (μ s.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (ν s.1).toReal := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩
lemma enn_of_abs {x y : ENNReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) {c : ℝ}
    (h : |x.toReal - y.toReal| ≤ c) : x ≤ y + ENNReal.ofReal c := by
  calc x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    _ ≤ ENNReal.ofReal (y.toReal + c) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (x.toReal - y.toReal)])
    _ ≤ ENNReal.ofReal y.toReal + ENNReal.ofReal c := ENNReal.ofReal_add_le
    _ = y + ENNReal.ofReal c := by rw [ENNReal.ofReal_toReal hy]
lemma kernel_bound {M l : ℕ} (p : Fin M) (b : Bits (2 * M)) (g : Gates M (l + 1)) (s : ℝ)
    (hs : s ≠ 0) (A : Set ℝ) (hA : MeasurableSet A) :
    ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) A ≤
      ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) ((· + s) ⁻¹' A) +
        ENNReal.ofReal (3 * |s|) * (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∧
    ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) ((· + s) ⁻¹' A) ≤
      ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) A +
        ENNReal.ofReal (3 * |s|) * (ENNReal.ofReal (finalGateMass p b g))⁻¹ := by
  set μ := (haarSU (Bits 2)).map fun H => Fo b (tw p H g) with hμ
  by_cases hR : 0 < finalGateMass p b g
  · have hm : Measurable fun H : SU4 => Fo b (tw p H g) :=
      ((continuous_Fo b).comp ((continuous_tw p).comp (continuous_id.prodMk continuous_const))).measurable
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
    haveI : IsProbabilityMeasure (μ.map (· + s)) :=
      Measure.isProbabilityMeasure_map (measurable_add_const s).aemeasurable
    have htv : FoundationsRL.DECLower.tvDist μ (μ.map (· + s)) ≤ 3 * |s| / finalGateMass p b g := by
      rw [hμ, kernel_eq p b g hR]
      have := beta_shift 4 (by norm_num) (finalGateMass p b g) hR s
      have h43 : ((4 - 1 : ℕ) : ℝ) = 3 := by norm_num
      rw [h43] at this
      exact this
    have hab := (tv_apply A hA).trans htv
    rw [Measure.map_apply (measurable_add_const s) hA] at hab
    have e : ENNReal.ofReal (3 * |s| / finalGateMass p b g) =
        ENNReal.ofReal (3 * |s|) * (ENNReal.ofReal (finalGateMass p b g))⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hR, div_eq_mul_inv]
    rw [← e]
    exact ⟨enn_of_abs (measure_ne_top _ _) (measure_ne_top _ _) hab,
      enn_of_abs (measure_ne_top _ _) (measure_ne_top _ _) (by rw [abs_sub_comm]; exact hab)⟩
  · have h0 : ENNReal.ofReal (finalGateMass p b g) = 0 := ENNReal.ofReal_eq_zero.2 (not_lt.mp hR)
    have hpos : ENNReal.ofReal (3 * |s|) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]  
      have := abs_pos.mpr hs; linarith
    rw [h0, ENNReal.inv_zero, ENNReal.mul_top hpos, add_top, add_top]
    exact ⟨le_top, le_top⟩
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
end BPT_F8
open BrickworkPorterThomas.Convergence BPT_F8 in
theorem solution (M l : ℕ) (b : Bits (2 * M)) (p : Fin M) (K : ℝ) (hM : 1 ≤ M)
    (hK : ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) ≤
      ENNReal.ofReal (K * (2 : ℝ) ^ (2 * M))) (s : ℝ) :
    FoundationsRL.DECLower.tvDist (outputLaw M (l + 1) b) ((outputLaw M (l + 1) b).map (· + s)) ≤
      3 * K * (2 : ℝ) ^ (2 * M) * |s| := by
  haveI : Nonempty {A : Set ℝ // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  by_cases hs : s = 0
  · subst hs
    have e : (outputLaw M (l + 1) b).map (· + (0 : ℝ)) = outputLaw M (l + 1) b := by
      simp only [add_zero]; exact Measure.map_id
    rw [e]
    unfold FoundationsRL.DECLower.tvDist
    simp
  have hRm : AEMeasurable (fun g => (ENNReal.ofReal (finalGateMass p b g))⁻¹) (gateLaw M (l + 1)) :=
    (ENNReal.measurable_ofReal.comp (continuous_R (l := l) p b).measurable).inv.aemeasurable
  have hpos : 0 < ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) := by
    rw [pos_iff_ne_zero]; intro h0
    rw [lintegral_eq_zero_iff' hRm] at h0
    haveI : (ae (gateLaw M (l + 1))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g, hg⟩ := h0.exists
    simp at hg
  have hK0 : 0 ≤ K * (2 : ℝ) ^ (2 * M) := by
    by_contra hneg
    push Not at hneg
    have := hK.trans_eq (ENNReal.ofReal_of_nonpos hneg.le)
    exact absurd this (not_le.mpr hpos)
  set c := 3 * |s| * (K * (2 : ℝ) ^ (2 * M)) with hc
  have hc0 : 0 ≤ c := by positivity
  have bound : ∀ A : Set ℝ, MeasurableSet A →
      outputLaw M (l + 1) b A ≤ outputLaw M (l + 1) b ((· + s) ⁻¹' A) + ENNReal.ofReal c ∧
      outputLaw M (l + 1) b ((· + s) ⁻¹' A) ≤ outputLaw M (l + 1) b A + ENNReal.ofReal c := by
    intro A hA
    have hA' : MeasurableSet ((· + s) ⁻¹' A) := measurable_add_const s hA
    rw [outputLaw_eq b p A hA, outputLaw_eq b p _ hA', hc, ENNReal.ofReal_mul (by positivity)]
    constructor
    · calc _ ≤ ∫⁻ g, (((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) ((· + s) ⁻¹' A) +
              ENNReal.ofReal (3 * |s|) * (ENNReal.ofReal (finalGateMass p b g))⁻¹) ∂gateLaw M (l + 1) :=
            lintegral_mono fun g => (kernel_bound p b g s hs A hA).1
        _ = (∫⁻ g, ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) ((· + s) ⁻¹' A) ∂gateLaw M (l + 1)) +
              ENNReal.ofReal (3 * |s|) * ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) := by
            rw [lintegral_add_right' _ (hRm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by gcongr
    · calc _ ≤ ∫⁻ g, (((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) A +
              ENNReal.ofReal (3 * |s|) * (ENNReal.ofReal (finalGateMass p b g))⁻¹) ∂gateLaw M (l + 1) :=
            lintegral_mono fun g => (kernel_bound p b g s hs A hA).2
        _ = (∫⁻ g, ((haarSU (Bits 2)).map fun H => Fo b (tw p H g)) A ∂gateLaw M (l + 1)) +
              ENNReal.ofReal (3 * |s|) * ∫⁻ g, (ENNReal.ofReal (finalGateMass p b g))⁻¹ ∂gateLaw M (l + 1) := by
            rw [lintegral_add_right' _ (hRm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by gcongr
  haveI : IsProbabilityMeasure (outputLaw M (l + 1) b) :=
    Measure.isProbabilityMeasure_map (continuous_Fo (l := l) b).measurable.aemeasurable
  unfold FoundationsRL.DECLower.tvDist
  refine ciSup_le fun A => ?_
  obtain ⟨h1, h2⟩ := bound A.1 A.2
  rw [Measure.map_apply (measurable_add_const s) A.2]
  have t1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
  have t2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc0] at t1 t2
  have : c = 3 * K * (2 : ℝ) ^ (2 * M) * |s| := by rw [hc]; ring
  rw [← this]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
