-- Prove2me | Definitions.hex_2b.hex_f1.Def_CB_85
-- name    : CB_85
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:22:06.544858+00:00
-- url     : https://prove2.me/theorems/2bf1d84e-77f9-5ba6-b2b6-2e328b745c74
-- title:
--   Coordinating Boundaries library, part 85
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.CAvg`, `Solutions.COLWIT.CPoly` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_84`, `Definitions.Def_CB_23`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_72.hex_ba.Def_CB_84
import Definitions.hex_01.hex_3d.Def_CB_23

section
namespace CoordBoundaries.Throughput.M2.CC
open Alg Smp
theorem avgC_congr_len (R : ℕ) (f g : List Bool → ℝ) (h : ∀ x : List Bool, x.length = R → f x = g x) :
    avgC R f = avgC R g := by
  unfold avgC
  congr 1
  exact Finset.sum_congr rfl fun d _ => h _ (List.length_ofFn)
theorem avgC_mono (R : ℕ) (f g : List Bool → ℝ) (h : ∀ x : List Bool, x.length = R → f x ≤ g x) :
    avgC R f ≤ avgC R g := by
  unfold avgC
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun d _ => h _ (List.length_ofFn)
theorem avgC_mul_const (R : ℕ) (f : List Bool → ℝ) (c : ℝ) :
    avgC R (fun x => f x * c) = avgC R f * c := by
  unfold avgC
  rw [← Finset.sum_mul, div_mul_eq_mul_div]
theorem avgC_add_fun (R : ℕ) (f g : List Bool → ℝ) :
    avgC R (fun x => f x + g x) = avgC R f + avgC R g := by
  unfold avgC
  rw [Finset.sum_add_distrib, add_div]
theorem avgC_sub_fun (R : ℕ) (f g : List Bool → ℝ) :
    avgC R (fun x => f x - g x) = avgC R f - avgC R g := by
  unfold avgC
  rw [Finset.sum_sub_distrib, sub_div]
theorem avgC_list_sum {β : Type} (R : ℕ) (Ss : List β) (h : β → List Bool → ℝ) :
    avgC R (fun x => (Ss.map (fun S => h S x)).sum) = (Ss.map (fun S => avgC R (h S))).sum := by
  induction Ss with
  | nil => simp [avgC_const]
  | cons S Ss ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [avgC_add_fun, ih]
theorem avgC_prefix (M R : ℕ) (f : List Bool → ℝ) (hf : ∀ x : List Bool, f x = f (x.take M))
    (hMR : M ≤ R) : avgC R f = avgC M f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hMR
  rw [avgC_add]
  apply avgC_congr_len
  intro x hx
  have : ∀ y : List Bool, f (x ++ y) = f x := fun y => by rw [hf, List.take_left' hx]
  simp only [this, avgC_const]
noncomputable def unif (n L : ℕ) (F : List ℕ → ℝ) : ℝ :=
  (∑ u : Fin n → Fin L, F (List.ofFn (fun i => (u i : ℕ)))) / (L : ℝ) ^ n
theorem unif_succ (n L : ℕ) (F : List ℕ → ℝ) :
    unif (n + 1) L F = (∑ v ∈ Finset.range L, unif n L (fun l => F (v :: l))) / L := by
  unfold unif
  rw [Finset.sum_range (fun v => (∑ u : Fin n → Fin L, F (v :: List.ofFn (fun i => (u i : ℕ)))) /
    (L : ℝ) ^ n)]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin L)).sum_comp, Fintype.sum_prod_type]
  rw [← Finset.sum_div, div_div, pow_succ, mul_comm ((L : ℝ) ^ n)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [List.ofFn_succ]
  simp [Fin.consEquiv]
theorem genCol_avg (a : ℕ) : ∀ (n : ℕ) (F : List ℕ → ℝ),
    avgC (n * a) (fun cs => F (genCol n a cs)) = unif n (2 ^ a) F := by
  intro n
  induction n with
  | zero =>
    intro F
    simp only [Nat.zero_mul, genCol, avgC_const, unif, pow_zero, div_one]
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    intro F
    rw [show (n + 1) * a = a + n * a by ring, avgC_add, unif_succ]
    have h1 : ∀ x : List Bool, x.length = a →
        avgC (n * a) (fun y => F (genCol (n + 1) a (x ++ y))) =
          unif n (2 ^ a) (fun l => F (bitsVal x :: l)) := by
      intro x hx
      rw [← ih (fun l => F (bitsVal x :: l))]
      apply avgC_congr_len
      intro y _
      simp only [genCol, List.take_left' hx, List.drop_left' hx]
    rw [avgC_congr_len a _ _ h1]
    unfold avgC
    rw [sum_bitsVal a (fun u => unif n (2 ^ a) (fun l => F (u :: l)))]
    push_cast
    ring
theorem genAll_avg (n a : ℕ) (G : List ℕ → ℝ) : ∀ r : ℕ,
    avgC (r * (n * a)) (fun cs => ((genAll r n a cs).map G).prod) =
      (avgC (n * a) (fun cs => G (genCol n a cs))) ^ r := by
  intro r
  induction r with
  | zero => simp [genAll, avgC_const]
  | succ r ih =>
    rw [show (r + 1) * (n * a) = n * a + r * (n * a) by ring, avgC_add, pow_succ, mul_comm _
      (avgC (n * a) _)]
    have h1 : ∀ x : List Bool, x.length = n * a →
        avgC (r * (n * a)) (fun y => ((genAll (r + 1) n a (x ++ y)).map G).prod) =
          G (genCol n a x) * (avgC (n * a) (fun cs => G (genCol n a cs))) ^ r := by
      intro x hx
      rw [← ih]
      rw [mul_comm (G (genCol n a x)), ← avgC_mul_const]
      apply avgC_congr_len
      intro y _
      simp only [genAll, List.map_cons, List.prod_cons, genCol_append n a x y (le_of_eq hx.symm),
        List.drop_left' hx]
      ring
    rw [avgC_congr_len _ _ _ h1, avgC_mul_const]
end CoordBoundaries.Throughput.M2.CC
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2.CC
open Alg Smp
abbrev encCI : ℕ × ℕ × ℕ × ℕ × List Bool ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encUnary encBits)))
abbrev encGS : List ℕ × List Bool ↪ List Bool := encPair (encList encNat) encBits
abbrev encOS : List (List ℕ) × List Bool ↪ List Bool := encPair (encList (encList encNat)) encBits
abbrev encNA : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary
theorem gstep_poly : ComputableInPolyTime (fun p : ℕ × (List ℕ × List Bool) => gstep p.1 p.2)
    (encPair encUnary encGS) encGS := by
  have hu : ComputableInPolyTime (fun p : ℕ × (List ℕ × List Bool) => bitsVal (p.2.2.take p.1))
      (encPair encUnary encGS) encNat := by
    simp only [bitsVal_eq_ofBits]
    exact (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.bitsToNat).comp (by fun_prop)
  unfold gstep
  fun_prop
theorem encNat_len_le (v a : ℕ) (h : v < 2 ^ a) : (encNat v).length ≤ a := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.2 h
theorem gstep_growth (a : ℕ) (st : List ℕ × List Bool) :
    (encGS (gstep a st)).length ≤ (encGS st).length + (4 * a + 2) := by
  unfold gstep
  simp only [encGS, length_encPair, encList_snoc_length]
  have h1 : (encNat (bitsVal (st.2.take a))).length ≤ a :=
    encNat_len_le _ _ (lt_of_lt_of_le (bitsVal_lt _)
      (Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _)))
  have h2 : (encBits (st.2.drop a)).length ≤ (encBits st.2).length := by
    simp [encBits]
  omega
theorem encListNat_le (a : ℕ) : ∀ (c : List ℕ), (∀ v ∈ c, v < 2 ^ a) →
    (encList encNat c).length ≤ c.length * (2 * a + 1) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro _; show (([] : List ℕ).flatMap (frame ∘ encNat)).length ≤ _; simp
  | append_singleton c v ih =>
    intro h
    rw [encList_snoc_length, List.length_append, List.length_singleton]
    have h1 := ih (fun w hw => h w (List.mem_append_left _ hw))
    have h2 := encNat_len_le v a (h v (List.mem_append_right _ (List.mem_singleton_self _)))
    nlinarith
theorem encListL_snoc_length (l : List (List ℕ)) (c : List ℕ) :
    (encList (encList encNat) (l ++ [c])).length =
      (encList (encList encNat) l).length + 2 * (encList encNat c).length + 1 := by
  show ((l ++ [c]).flatMap (frame ∘ encList encNat)).length =
    (l.flatMap (frame ∘ encList encNat)).length + _ + 1
  rw [List.flatMap_append, List.length_append]
  simp [length_frame]
  omega
theorem ostep_growth (n a : ℕ) (st : List (List ℕ) × List Bool) :
    (encOS (ostep n a st)).length ≤ (encOS st).length + (4 * (n * (2 * a + 1)) + 2) := by
  unfold ostep
  rw [gstep_iter]
  simp only [encOS, length_encPair, encListL_snoc_length, List.nil_append]
  have h1 := encListNat_le a (genCol n a st.2) (genCol_lt n a st.2)
  rw [genCol_length] at h1
  have h2 : (encBits (st.2.drop (n * a))).length ≤ (encBits st.2).length := by
    simp [encBits]
  omega
theorem ostep_poly : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × (List (List ℕ) × List Bool) => ostep p.1.1 p.1.2 p.2)
    (encPair encNA encOS) encOS := by
  have hin : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℕ) × List Bool) => (gstep p.1.2)^[p.1.1] ([], p.2.2))
      (encPair encNA encOS) encGS := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth
      (par := fun p : (ℕ × ℕ) × (List (List ℕ) × List Bool) => p.1.2)
      (count := fun p => p.1.1) (init := fun p => (([] : List ℕ), p.2.2)) (step := gstep)
      (encPar := encUnary) (by fun_prop) (by fun_prop) (by fun_prop) gstep_poly
      (growth := fun p => 4 * p.1.2 + 2) ?_ (fun p st => gstep_growth _ _)
    refine PolyBounded.of_forall_le 6 1 fun p => ?_
    have h1 : (encUnary p.1.2).length ≤ (encNA p.1).length := length_le_encPair_right _ _ _
    have h2 : (encNA p.1).length ≤ (encPair encNA encOS p).length := length_le_encPair_left _ _ _
    simp only [encUnary_apply, List.length_replicate] at h1
    simp only [pow_one]
    omega
  unfold ostep
  fun_prop
theorem colA_le (K fuel : ℕ) : colA K fuel ≤ 2 * fuel := by
  unfold colA
  exact le_trans (Nat.log_le_self 2 _) (by omega)
theorem col_poly : ComputableInPolyTime col encCI (encList (encList encNat)) := by
  have hq : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => x.1) encCI encNat := by
    fun_prop
  have hK : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => x.2.1) encCI encNat := by
    fun_prop
  have hn : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => x.2.2.1) encCI encNat := by
    fun_prop
  have hfU : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => x.2.2.2.1) encCI
      encUnary := by fun_prop
  have hfB : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => x.2.2.2.1) encCI
      encNat := ComputableInPolyTime.unary_to_binary.comp hfU
  have hmK : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => min x.2.1 x.2.2.2.1)
      encCI encUnary := by
    have e : (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => min x.2.1 x.2.2.2.1) =
        fun x => min x.2.2.2.1 x.2.1 := funext fun _ => min_comm _ _
    rw [e]; exact ComputableInPolyTime.binary_min_unary' hfU hK
  have hmKB : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => min x.2.1 x.2.2.2.1)
      encCI encNat := ComputableInPolyTime.unary_to_binary.comp hmK
  have hA : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => colA x.2.1 x.2.2.2.1)
      encCI encUnary := by
    unfold colA
    exact ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hmKB)
  have hAB : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => colA x.2.1 x.2.2.2.1)
      encCI encNat := ComputableInPolyTime.unary_to_binary.comp hA
  have hR : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => colR x.1 x.2.1 x.2.2.1 x.2.2.2.1) encCI encNat := by
    unfold colR
    exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4) hmK) hn) hq
  have hnU : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => minU x.2.2.1 x.2.2.2.1)
      encCI encUnary := by
    have e : (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => minU x.2.2.1 x.2.2.2.1) =
        fun x => min x.2.2.2.1 x.2.2.1 := funext fun _ => by rw [minU_eq, min_comm]
    rw [e]; exact ComputableInPolyTime.binary_min_unary' hfU hn
  have hRU : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => minU (colR x.1 x.2.1 x.2.2.1 x.2.2.2.1) x.2.2.2.1)
      encCI encUnary := by
    have e : (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => minU (colR x.1 x.2.1 x.2.2.1 x.2.2.2.1)
        x.2.2.2.1) = fun x => min x.2.2.2.1 (colR x.1 x.2.1 x.2.2.1 x.2.2.2.1) :=
      funext fun _ => by rw [minU_eq, min_comm]
    rw [e]; exact ComputableInPolyTime.binary_min_unary' hfU hR
  have hG : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => guard x.1 x.2.1 x.2.2.1 x.2.2.2.1) encCI encBool := by
    unfold guard
    refine ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hK)
        (ComputableInPolyTime.binary_le' hK hfB))
        (ComputableInPolyTime.binary_le' hn hfB))
        (ComputableInPolyTime.binary_le' hR hfB))
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_mul' hR
          (ComputableInPolyTime.binary_mul' hn hAB)) hfB)
  have hinit : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => (([] : List (List ℕ)), x.2.2.2.2.take x.2.2.2.1))
      encCI encOS := by fun_prop
  have hpb : PolyBounded (fun x => (encCI x).length)
      (fun x : ℕ × ℕ × ℕ × ℕ × List Bool => 4 * (x.2.2.2.1 * (4 * x.2.2.2.1 + 1)) + 2) := by
    refine PolyBounded.of_forall_le 30 2 fun x => ?_
    have h1 : (encUnary x.2.2.2.1).length ≤ (encCI x).length := by
      refine le_trans ?_ (length_le_encPair_right _ _ _)
      refine le_trans ?_ (length_le_encPair_right _ _ _)
      refine le_trans ?_ (length_le_encPair_right _ _ _)
      exact length_le_encPair_left _ _ _
    simp only [encUnary_apply, List.length_replicate] at h1
    nlinarith
  have hit := ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := fun x : ℕ × ℕ × ℕ × ℕ × List Bool => (minU x.2.2.1 x.2.2.2.1, colA x.2.1 x.2.2.2.1))
    (count := fun x => minU (colR x.1 x.2.1 x.2.2.1 x.2.2.2.1) x.2.2.2.1)
    (init := fun x => (([] : List (List ℕ)), x.2.2.2.2.take x.2.2.2.1))
    (step := fun p => ostep p.1 p.2) (encPar := encNA) (encState := encOS)
    (hnU.prod hA) hRU hinit ostep_poly
    (growth := fun x => 4 * (x.2.2.2.1 * (4 * x.2.2.2.1 + 1)) + 2) hpb
    (fun x st => by
      refine le_trans (ostep_growth _ _ st) (Nat.add_le_add_left ?_ _)
      have h1 : minU x.2.2.1 x.2.2.2.1 ≤ x.2.2.2.1 := by rw [minU_eq]; exact min_le_right _ _
      have h2 := colA_le x.2.1 x.2.2.2.1
      have h3 : 2 * colA x.2.1 x.2.2.2.1 + 1 ≤ 4 * x.2.2.2.1 + 1 := by omega
      have := Nat.mul_le_mul h1 h3
      show 4 * (minU x.2.2.1 x.2.2.2.1 * (2 * colA x.2.1 x.2.2.2.1 + 1)) + 2 ≤ _
      omega)
  unfold col
  exact ComputableInPolyTime.ite hG ((ComputableInPolyTime.fst _ _).comp hit)
    (ComputableInPolyTime.const [])
end CoordBoundaries.Throughput.M2.CC
end


