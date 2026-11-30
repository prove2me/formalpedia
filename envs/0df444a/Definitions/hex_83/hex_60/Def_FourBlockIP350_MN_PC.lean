-- Prove2me | Definitions.hex_83.hex_60.Def_FourBlockIP350_MN_PC
-- name    : FourBlockIP350_MN_PC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:42:31.384174+00:00
-- url     : https://prove2.me/theorems/8360e896-c810-40f3-a64d-6a9b78406397
-- title:
--   Correctness of the finite-bounds 4-block solver (Theorem 5.2)
-- statement:
--   Correctness of the finite-bounds core of the 4-block algorithm: Sections 3–5 of the paper, culminating in Theorem 5.2 (Solving instances with finite bounds).
--
--   Let $vw$ satisfy $\mathrm{VWSpec}$ and $m$ satisfy $\mathrm{CMSpec}$. For a 4-block instance with finite bounds and a padding word that is long enough, the procedure $\mathrm{fbL}(vw,m)$ returns an optimal solution, or correctly reports infeasibility. The proof follows the paper:
--
--   1. the penalized value function $J$ of Section 3 agrees with the optimal value of the inner program at feasible global vectors and dominates it elsewhere, so its minimizers solve the original program (Lemma 3.1, exact penalty; Lemma 3.2, value and witness oracle);
--   2. on every residue class modulo the period $M$ given by the integer decomposition property, $J$ is discrete convic (Lemma 4.1, Lemma 4.2 and Corollary 4.3, the optimization period $M=kN$), and the search can be restricted to a Euclidean ball of explicit radius (Lemma 5.1);
--   3. minimizing over each residue class with $m$ and taking the best candidate gives a global minimizer.
--
--   The definition also contains list and encoding lemmas (block order, residuals, digit expansions) used in these steps.
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, Lemmas 3.1-5.1 and Theorem 5.2 (pp. 7-15)

import Mathlib
import Definitions.hex_96.hex_e8.Def_FourBlockIP350_MN_Spec
import Theorems.hex_70.hex_44.Thm_FourBlockIP350_Main_exact_penalty
import Theorems.hex_40.hex_78.Thm_FourBlockIP350_Main_optimization_period
import Theorems.hex_d6.hex_e0.Thm_FourBlockIP350_Main_IDP_idpPeriod_spec
namespace FourBlockIP350.MN.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN
open scoped BigOperators
theorem convic_of_convexExt' {d : ℕ} (h : ZVec d → ℝ) (hh : ConvexExtensible h)
    (D : Set (ZVec d)) : DiscreteConvic D h := by
  obtain ⟨H, hH, hHe⟩ := hh
  intro y _ z _ hc
  obtain ⟨a, p, lam, hp, hz⟩ := hc
  choose x hx using fun i => (hp i).1
  have hl : ∀ i, 0 ≤ lam i := fun i => (hp i).2
  set s := ∑ i, lam i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hl i
  have hpos : 0 < 1 + s := by linarith
  have hcomb : ∀ j, (realVec z) j + ∑ i, lam i * (realVec (x i)) j = (1 + s) * (realVec y) j := by
    intro j
    have h1 : realVec z - realVec y = ∑ i, lam i • (realVec y - realVec (x i)) := by
      rw [hz]; refine Finset.sum_congr rfl fun i _ => ?_; rw [(hx i).2.2]
    have h2 := congrFun h1 j
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib] at h2
    rw [← Finset.sum_mul] at h2
    rw [add_mul, one_mul]
    linarith
  let w : Option (Fin a) → ℝ := fun o => match o with
    | none => 1 / (1 + s)
    | some i => lam i / (1 + s)
  let P : Option (Fin a) → RVec d := fun o => match o with
    | none => realVec z
    | some i => realVec (x i)
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin a))), 0 ≤ w o := by
    intro o _
    cases o with
    | none => exact div_nonneg zero_le_one hpos.le
    | some i => exact div_nonneg (hl i) hpos.le
  have hw1 : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w]
    rw [← Finset.sum_div, ← hs, ← add_div, div_self hpos.ne']
  have hcen : ∑ o, w o • P o = realVec y := by
    funext j
    rw [Fintype.sum_option]
    simp only [w, P, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have := hcomb j
    have e : ∑ i, lam i / (1 + s) * realVec (x i) j = (∑ i, lam i * realVec (x i) j) / (1 + s) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e]
    field_simp
    linarith
  have hJ := hH.map_sum_le (p := P) hw0 hw1 (fun _ _ => Set.mem_univ _)
  rw [hcen, Fintype.sum_option] at hJ
  simp only [w, P, smul_eq_mul, hHe] at hJ
  have hJ2 : (1 + s) * h y ≤ h z + ∑ i, lam i * h (x i) := by
    have e : ∑ i, lam i / (1 + s) * h (x i) = (∑ i, lam i * h (x i)) / (1 + s) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e] at hJ
    have : 1 / (1 + s) * h z + (∑ i, lam i * h (x i)) / (1 + s) =
        (h z + ∑ i, lam i * h (x i)) / (1 + s) := by ring
    rw [this, le_div_iff₀ hpos] at hJ
    linarith
  have hJ3 : ∑ i, lam i * h (x i) ≤ s * h y := by
    rw [hs, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2.1 (hl i)
  nlinarith
theorem sum_flatMap' {α : Type} (l : List α) (g : α → List ℤ) :
    (l.flatMap g).sum = (l.map (fun a => (g a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem sum_blockOrder {k n : ℕ} (f : BlockRow k n → ℤ) :
    ((blockOrder k n).map f).sum = ∑ r, f r := by
  unfold blockOrder
  rw [List.map_append, List.sum_append, List.map_flatMap, sum_flatMap', Fintype.sum_prod_type,
    Fintype.sum_option, Fin.sum_univ_def, Fin.sum_univ_def (f := fun i => ∑ c, f (some i, c))]
  congr 1
  · rw [List.map_map]; rfl
  · congr 1
    apply List.map_congr_left
    intro i _
    rw [List.map_map, Fin.sum_univ_def]
    rfl
theorem sumAbs_blockOrder {k n : ℕ} (f : BlockRow k n → ℤ) :
    sumAbs ((blockOrder k n).map f) = ∑ r, |f r| := by
  unfold sumAbs; rw [List.map_map]; exact sum_blockOrder _
theorem sumAbs_nonneg' (l : List ℤ) : 0 ≤ sumAbs l :=
  List.sum_nonneg (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y)
theorem sumAbsN_cast (l : List ℤ) : ((sumAbsN l : ℕ) : ℤ) = sumAbs l := by
  unfold sumAbsN; exact Int.toNat_of_nonneg (sumAbs_nonneg' l)
theorem sumAbs_flatMap {α : Type} (l : List α) (g : α → List ℤ) :
    sumAbs (l.flatMap g) = (l.map fun a => sumAbs (g a)).sum := by
  unfold sumAbs
  rw [List.map_flatMap, sum_flatMap']
theorem epOf_snd (o : Option ℤ) : (epOf o).2 = o.getD 0 := by cases o <;> rfl
theorem epOf_fst (o : Option ℤ) : (epOf o).1 = o.isSome := by cases o <;> rfl
section data
variable {k n : ℕ} (I : FourBlock k n)
theorem d4_k : (data4 I).k = k := rfl
theorem d4_n : (data4 I).n = n := rfl
theorem d4_rows : (data4 I).rows =
    (blockOrder k n).map (fun r => (blockOrder k n).map (fun j => I.program.matrix r j)) := rfl
theorem d4_b : (data4 I).b = (blockOrder k n).map I.b := rfl
theorem d4_c : (data4 I).c = (blockOrder k n).map I.c := rfl
theorem d4_lo : (data4 I).lo = (blockOrder k n).map (fun j => epOf (I.lower j)) := rfl
theorem d4_hi : (data4 I).hi = (blockOrder k n).map (fun j => epOf (I.upper j)) := rfl
theorem S_eq : ((sumAbsN ((data4 I).rows.flatMap id) : ℕ) : ℤ) =
    ∑ r, ∑ j, |I.program.matrix r j| := by
  rw [sumAbsN_cast, d4_rows, List.flatMap_map]
  simp only [id]
  rw [sumAbs_flatMap]
  rw [List.map_congr_left (g := fun r => ∑ j, |I.program.matrix r j|)
    (fun r _ => sumAbs_blockOrder _)]
  exact sum_blockOrder _
theorem Llo_eq : ((sumAbsN ((data4 I).lo.map Prod.snd) : ℕ) : ℤ) = ∑ j, |lo I j| := by
  rw [sumAbsN_cast, d4_lo, List.map_map]
  have : (Prod.snd ∘ fun j => epOf (I.lower j)) = lo I := by
    funext j; simp [Function.comp, epOf_snd, lo]
  rw [this]; exact sumAbs_blockOrder _
theorem Lhi_eq : ((sumAbsN ((data4 I).hi.map Prod.snd) : ℕ) : ℤ) = ∑ j, |hi I j| := by
  rw [sumAbsN_cast, d4_hi, List.map_map]
  have : (Prod.snd ∘ fun j => epOf (I.upper j)) = hi I := by
    funext j; simp [Function.comp, epOf_snd, hi]
  rw [this]; exact sumAbs_blockOrder _
theorem c_eq : ((sumAbsN (data4 I).c : ℕ) : ℤ) = ∑ j, |I.c j| := by
  rw [sumAbsN_cast, d4_c]; exact sumAbs_blockOrder _
theorem b_eq : ((sumAbsN (data4 I).b : ℕ) : ℤ) = ∑ r, |I.b r| := by
  rw [sumAbsN_cast, d4_b]; exact sumAbs_blockOrder _
end data
theorem program_mulVec_join {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    I.program.matrix.mulVec (joinPoint x y) = I.Z.mulVec x + I.localPart.matrix.mulVec y := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type (f := fun j : LocalCol k n =>
    I.localPart.matrix r j * y j)]
  rfl
theorem residual_eq {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    Main.residual I x y = I.b - I.program.matrix.mulVec (joinPoint x y) := by
  rw [program_mulVec_join]; unfold Main.residual; abel
theorem residual_eq_zero_iff {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    Main.residual I x y = 0 ↔ I.program.matrix.mulVec (joinPoint x y) = I.b := by
  rw [residual_eq, sub_eq_zero, eq_comm]
theorem F_bounds' {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (I : FourBlock k n) (hbox : GoodBox I)
    (x : ZVec k) (X : ℕ) (hx : ∀ j, |x j| ≤ (X : ℤ)) :
    -(tL (data4 I) X : ℝ) ≤ realF I x ∧ realF I x ≤ tL (data4 I) X := by
  obtain ⟨y, hyb, hyF⟩ := ((exact_penalty hk hn I hbox).1 x)
  have hrF : realF I x = (penalized I x y : ℝ) := by
    unfold realF; rw [hyF]; rfl
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = ∑ j, |lo I j| + ∑ j, |hi I j| := ⟨_, rfl⟩
  obtain ⟨cS, hcS⟩ : ∃ cS : ℤ, cS = ∑ j, |I.c j| := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ r, ∑ j, |I.program.matrix r j| := ⟨_, rfl⟩
  obtain ⟨bS, hbS⟩ : ∃ bS : ℤ, bS = ∑ r, |I.b r| := ⟨_, rfl⟩
  set z := joinPoint x y with hzdef
  have hL0 : 0 ≤ L := by
    rw [hL]; exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hloj : ∀ j, |lo I j| + |hi I j| ≤ L := by
    intro j; rw [hL]
    exact add_le_add (Finset.single_le_sum (f := fun j => |lo I j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun j => |hi I j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hz : ∀ j, |z j| ≤ (X : ℤ) + L := by
    rintro ⟨o, c⟩
    cases o with
    | none => have := hx c; show |x c| ≤ _; linarith
    | some i =>
      show |y (i, c)| ≤ _
      have h1 := hyb (i, c)
      have h2 := hloj (some i, c)
      have hX : (0 : ℤ) ≤ X := by positivity
      rw [abs_le]
      constructor
      · have := neg_abs_le (lo I (some i, c)); have := abs_nonneg (hi I (some i, c)); linarith
      · have := le_abs_self (hi I (some i, c)); have := abs_nonneg (lo I (some i, c)); linarith
  have hX0 : (0 : ℤ) ≤ X := by positivity
  have hXL : (0 : ℤ) ≤ X + L := by linarith
  have hobj : |Objective I.program z| ≤ cS * (X + L) := by
    unfold Objective
    calc |∑ j, I.program.cost j * z j| ≤ ∑ j, |I.program.cost j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |I.c j| * (X + L) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = cS * (X + L) := by rw [hcS, Finset.sum_mul]
  have hres : ∑ r, |Main.residual I x y r| ≤ bS + S * (X + L) := by
    rw [residual_eq]
    have : ∀ r, |(I.b - I.program.matrix.mulVec z) r| ≤ |I.b r| + (∑ j, |I.program.matrix r j|) * (X + L) := by
      intro r
      simp only [Pi.sub_apply]
      calc |I.b r - I.program.matrix.mulVec z r| ≤ |I.b r| + |I.program.matrix.mulVec z r| := abs_sub _ _
        _ ≤ |I.b r| + (∑ j, |I.program.matrix r j|) * (X + L) := by
          gcongr
          unfold Matrix.mulVec dotProduct
          calc |∑ j, I.program.matrix r j * z j| ≤ ∑ j, |I.program.matrix r j * z j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j, |I.program.matrix r j| * (X + L) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
            _ = (∑ j, |I.program.matrix r j|) * (X + L) := by rw [Finset.sum_mul]
    calc ∑ r, |(I.b - I.program.matrix.mulVec z) r| ≤ ∑ r, (|I.b r| + (∑ j, |I.program.matrix r j|) * (X + L)) :=
          Finset.sum_le_sum fun r _ => this r
      _ = bS + S * (X + L) := by rw [Finset.sum_add_distrib, hbS, hS, Finset.sum_mul]
  have hres0 : 0 ≤ ∑ r, |Main.residual I x y r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hvar0 : 0 ≤ variation I := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hbox.2 j))
  have hvar : variation I ≤ cS * L := by
    unfold variation; rw [hcS, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have := hloj j; have := le_abs_self (hi I j); have := neg_abs_le (lo I j); linarith
  have hK0 : 0 ≤ penaltyCoefficient I := by unfold penaltyCoefficient; linarith
  have hK : penaltyCoefficient I ≤ cS * L + 1 := by unfold penaltyCoefficient; linarith
  have hcS0 : 0 ≤ cS := hcS ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbS0 : 0 ≤ bS := hbS ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT : ((tL (data4 I) X : ℕ) : ℤ) = cS * (X + L) + (cS * L + 1) * (bS + S * (X + L)) := by
    simp only [tL]
    push_cast
    rw [S_eq, Llo_eq, Lhi_eq, c_eq, b_eq, hcS, hL, hS, hbS]
  have hpen : penalized I x y = Objective I.program z +
      penaltyCoefficient I * ∑ r, |Main.residual I x y r| := rfl
  have hup : penalized I x y ≤ cS * (X + L) + (cS * L + 1) * (bS + S * (X + L)) := by
    rw [hpen]
    have h1 := (abs_le.1 hobj).2
    have h2 : penaltyCoefficient I * ∑ r, |Main.residual I x y r| ≤
        (cS * L + 1) * (bS + S * (X + L)) := by
      calc penaltyCoefficient I * ∑ r, |Main.residual I x y r|
          ≤ (cS * L + 1) * ∑ r, |Main.residual I x y r| := mul_le_mul_of_nonneg_right hK hres0
        _ ≤ (cS * L + 1) * (bS + S * (X + L)) :=
          mul_le_mul_of_nonneg_left hres (by have := mul_nonneg hcS0 hL0; linarith)
    linarith
  have hlow : -(cS * (X + L) + (cS * L + 1) * (bS + S * (X + L))) ≤ penalized I x y := by
    rw [hpen]
    have h1 := (abs_le.1 hobj).1
    have h2 : 0 ≤ penaltyCoefficient I * ∑ r, |Main.residual I x y r| := mul_nonneg hK0 hres0
    have h3 : 0 ≤ (cS * L + 1) * (bS + S * (X + L)) :=
      mul_nonneg (by have := mul_nonneg hcS0 hL0; linarith) (add_nonneg hbS0 (mul_nonneg hS0 hXL))
    linarith
  rw [hrF]
  have e : ((tL (data4 I) X : ℕ) : ℝ) = (((tL (data4 I) X : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
  rw [e, hT]
  constructor
  · have := hlow; exact_mod_cast (by push_cast; exact_mod_cast this :
      ((-(cS * (X + L) + (cS * L + 1) * (bS + S * (X + L))) : ℤ) : ℝ) ≤ (penalized I x y : ℝ))
  · exact_mod_cast hup
end FourBlockIP350.MN.C
namespace FourBlockIP350.MN.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN
open scoped BigOperators
theorem rngL_eq' {e : ℕ} {p : List Unit} (h : e ≤ p.length) : rngL e p = List.range e := by
  unfold rngL
  rw [show p.length = e + (p.length - e) by omega, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (by intro a ha; simpa using ha)]
  rw [List.filter_eq_nil_iff.2 (by intro a ha; simp at ha ⊢; omega)]
  simp
theorem foldl_mul_const' (m : ℕ) : ∀ (l : List ℕ) (c : ℕ),
    l.foldl (fun acc _ => acc * m) c = c * m ^ l.length
  | [], c => by simp
  | _ :: l, c => by
    rw [List.foldl_cons, foldl_mul_const' m l, List.length_cons, pow_succ]; ring
theorem powL_eq' {m e : ℕ} {p : List Unit} (h : e ≤ p.length) : powL (m, e, p) = m ^ e := by
  unfold powL; simp only; rw [rngL_eq' h, foldl_mul_const']; simp
theorem lcm_range' : ∀ K : ℕ,
    (List.range K).foldl (fun acc i => acc * (i + 1) / Nat.gcd acc (i + 1)) 1 = idpLcm K
  | 0 => by simp [idpLcm]
  | K + 1 => by
    rw [List.range_succ, List.foldl_append, lcm_range' K]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold idpLcm
    rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
      ext x; simp; omega, Finset.lcm_insert]
    simp only [id]
    rw [lcm_eq_nat_lcm, Nat.lcm_comm]
    rfl
theorem lcmL_eq' {K : ℕ} {p : List Unit} (h : K ≤ p.length) : lcmL (K, p) = idpLcm K := by
  unfold lcmL; simp only; rw [rngL_eq' h, lcm_range']
theorem two_pow_ge' (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le
theorem K1_le' (k Δ : ℕ) :
    (2 * (4 * k + 1) * (2 * (k + k) * Δ + 1) ^ (k + k) + 1) ^ k ≤ 2 ^ idpcKap k Δ := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (k + k) * Δ + 1 := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨U, hU0⟩ : ∃ U, U = B ^ (k + k) := ⟨_, rfl⟩
  have hU : U ≤ 2 ^ (B * (k + k)) := by
    rw [hU0, pow_mul]; exact Nat.pow_le_pow_left (two_pow_ge' B) _
  have hU1 : 1 ≤ U := by rw [hU0]; exact Nat.one_le_pow _ _ (by omega)
  rw [← hU0]
  have hA : 2 * (4 * k + 1) * U + 1 ≤ 2 ^ (8 * k + 3 + B * (k + k)) := by
    have h8 := two_pow_ge' (8 * k + 3)
    have e : 2 * (4 * k + 1) * U + 1 ≤ (8 * k + 3) * U := by nlinarith
    calc 2 * (4 * k + 1) * U + 1 ≤ (8 * k + 3) * U := e
      _ ≤ 2 ^ (8 * k + 3) * 2 ^ (B * (k + k)) := Nat.mul_le_mul h8 hU
      _ = 2 ^ (8 * k + 3 + B * (k + k)) := (pow_add _ _ _).symm
  calc (2 * (4 * k + 1) * U + 1) ^ k ≤ (2 ^ (8 * k + 3 + B * (k + k))) ^ k :=
        Nat.pow_le_pow_left hA _
    _ = 2 ^ ((8 * k + 3 + B * (k + k)) * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ idpcKap k Δ := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold idpcKap
        rw [hB]
        have hk : k ≤ k + Δ + 2 := by omega
        have hd : Δ ≤ k + Δ + 2 := by omega
        obtain ⟨s, hs⟩ : ∃ s, s = k + Δ + 2 := ⟨_, rfl⟩
        rw [← hs]; rw [← hs] at hk hd
        have hs1 : 1 ≤ s := by omega
        have e1 : k * k ≤ s * s := Nat.mul_le_mul hk hk
        have e2 : k * k * k * Δ ≤ s * s * s * s :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 hk) hd
        have e0 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
        have e3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs1
        have e4 : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ hs1
        have ex : (8 * k + 3 + (2 * (k + k) * Δ + 1) * (k + k)) * k =
            8 * (k * k * k * Δ) + 10 * (k * k) + 3 * k := by ring
        rw [ex]
        omega
theorem K2_le' (k Δ : ℕ) : (2 * (4 * k + 1) * Δ + 1) ^ k ≤ 2 ^ idpcKap k Δ := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (4 * k + 1) * Δ + 1 := ⟨_, rfl⟩
  rw [← hA]
  calc A ^ k ≤ (2 ^ A) ^ k := Nat.pow_le_pow_left (two_pow_ge' A) _
    _ = 2 ^ (A * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ idpcKap k Δ := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold idpcKap
        rw [hA]
        have hk : k ≤ k + Δ + 2 := by omega
        have hd : Δ ≤ k + Δ + 2 := by omega
        obtain ⟨s, hs⟩ : ∃ s, s = k + Δ + 2 := ⟨_, rfl⟩
        rw [← hs]; rw [← hs] at hk hd
        have hs1 : 1 ≤ s := by omega
        have e1 : k * k ≤ s * s := Nat.mul_le_mul hk hk
        have e2 : k * k * Δ ≤ s * s * s := Nat.mul_le_mul e1 hd
        have e5 : k * Δ ≤ s * s := Nat.mul_le_mul hk hd
        have e0 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
        have e3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs1
        have e4 : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ hs1
        have ex : (2 * (4 * k + 1) * Δ + 1) * k = 8 * (k * k * Δ) + 2 * (k * Δ) + k := by ring
        rw [ex]
        omega
theorem kk_le' (k Δ : ℕ) : k + k ≤ 2 ^ idpcKap k Δ := by
  have := two_pow_ge' (idpcKap k Δ)
  have : k + k ≤ idpcKap k Δ := by
    unfold idpcKap
    obtain ⟨s, hs⟩ : ∃ s, s = k + Δ + 2 := ⟨_, rfl⟩
    rw [← hs]
    have hs1 : 1 ≤ s := by omega
    have e0 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
    have e3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs1
    have e4 : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ hs1
    omega
  omega
theorem perL_eq' {k Δ : ℕ} {p : List Unit} (hl : 2 ^ idpcKap k Δ ≤ p.length) :
    perL k Δ p = idpPeriod k Δ := by
  have hkk := kk_le' k Δ
  unfold perL idpPeriod
  rw [powL_eq' (by omega), powL_eq' (by omega), powL_eq' (by omega),
    lcmL_eq' (by have := K1_le' k Δ; omega), lcmL_eq' (by have := K2_le' k Δ; omega)]
theorem idpcKap_mono (a : ℕ) {b b' : ℕ} (h : b ≤ b') : idpcKap a b ≤ idpcKap a b' := by
  unfold idpcKap
  have : a + b + 2 ≤ a + b' + 2 := by omega
  gcongr
theorem idpLcm_pos (K : ℕ) : 0 < idpLcm K := by
  unfold idpLcm
  apply Nat.pos_of_ne_zero
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  simp at h
theorem KL_mono {K K' : ℕ} (h : K ≤ K') : K * idpLcm K ≤ K' * idpLcm K' :=
  Nat.mul_le_mul h (Nat.le_of_dvd (idpLcm_pos _)
    (Finset.lcm_mono (Finset.Icc_subset_Icc_right h)))
theorem idpPeriod_mono (k : ℕ) {Δ Δ' : ℕ} (h : Δ ≤ Δ') : idpPeriod k Δ ≤ idpPeriod k Δ' := by
  unfold idpPeriod
  simp only
  apply Nat.mul_le_mul (KL_mono ?_) (Nat.mul_le_mul_right _ (KL_mono ?_)) <;> gcongr
theorem foldl_max_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a
  | [], a => le_refl a
  | x :: l, a => le_trans (le_max_left a x) (foldl_max_ge l (max a x))
theorem le_foldl_max : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => by simp at h
  | y :: l, a, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a x) (foldl_max_ge l _)
    · exact le_foldl_max l _ x h
theorem foldl_max_le : ∀ (l : List ℕ) (a B : ℕ), a ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max a ≤ B
  | [], _, _, ha, _ => ha
  | y :: l, a, B, ha, h => by
    rw [List.foldl_cons]
    exact foldl_max_le l _ B (max_le ha (h y (by simp))) (fun x hx => h x (by simp [hx]))
theorem le_maxNat {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ maxNat l := le_foldl_max l 0 x h
theorem maxNat_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : maxNat l ≤ B :=
  foldl_max_le l 0 B (Nat.zero_le _) h
theorem ofDigits_lt' {M : ℕ} : ∀ L : List ℕ, (∀ d ∈ L, d < M) → Nat.ofDigits M L < M ^ L.length
  | [], _ => by simp
  | d :: L, h => by
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have h1 := ofDigits_lt' L (fun x hx => h x (by simp [hx]))
    have h2 := h d (by simp)
    nlinarith
theorem dfold_len (M : ℕ) : ∀ (l : List ℕ) (acc : List ℕ × ℕ),
    (l.foldl (fun acc _ => (acc.1 ++ [acc.2 % M], acc.2 / M)) acc).1.length =
      acc.1.length + l.length
  | [], acc => by simp
  | _ :: l, acc => by
    rw [List.foldl_cons, dfold_len M l]; simp; omega
theorem dfold_lt (M : ℕ) (hM : 0 < M) : ∀ (l : List ℕ) (acc : List ℕ × ℕ),
    (∀ d ∈ acc.1, d < M) →
      ∀ d ∈ (l.foldl (fun acc _ => (acc.1 ++ [acc.2 % M], acc.2 / M)) acc).1, d < M
  | [], acc, h => by simpa using h
  | _ :: l, acc, h => by
    rw [List.foldl_cons]
    apply dfold_lt M hM l
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact h d hd
    · exact Nat.mod_lt _ hM
theorem dfold_exact (M : ℕ) : ∀ (L l acc : List ℕ) (s : ℕ), l.length = L.length →
    (∀ d ∈ L, d < M) →
    l.foldl (fun acc _ => (acc.1 ++ [acc.2 % M], acc.2 / M))
      (acc, Nat.ofDigits M L + M ^ L.length * s) = (acc ++ L, s)
  | [], [], acc, s, _, _ => by simp
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | d :: L, _ :: l, acc, s, hl, hd => by
    rw [List.foldl_cons]
    have hdM : d < M := hd d (by simp)
    have hM : 0 < M := by omega
    have e : Nat.ofDigits M (d :: L) + M ^ (d :: L).length * s =
        d + M * (Nat.ofDigits M L + M ^ L.length * s) := by
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ]; ring
    rw [e]
    simp only
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdM, Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt hdM, zero_add]
    rw [dfold_exact M L l (acc ++ [d]) s (by simpa using hl)
      (fun x hx => hd x (by simp [hx]))]
    simp
theorem digitsQ_len (M k i : ℕ) : (digitsQ M k i).1.length = k := by
  unfold digitsQ; rw [dfold_len]; simp
theorem digitsQ_lt {M : ℕ} (hM : 0 < M) (k i : ℕ) : ∀ d ∈ (digitsQ M k i).1, d < M := by
  unfold digitsQ; exact dfold_lt M hM _ _ (by simp)
theorem digitsQ_ofDigits {M : ℕ} (L : List ℕ) (hL : ∀ d ∈ L, d < M) :
    digitsQ M L.length (Nat.ofDigits M L) = (L, 0) := by
  unfold digitsQ
  have := dfold_exact M L (List.range L.length) [] 0 (by simp) hL
  simpa using this
abbrev Cand := Bool × ℤ × List ℤ × List ℤ
def bstep (acc c : Cand) : Cand :=
  if c.1 && (!acc.1 || decide (c.2.1 < acc.2.1)) then c else acc
theorem bestCand_eq (cs : List Cand) : bestCand cs = cs.foldl bstep (false, 0, [], []) := rfl
theorem bstep_flag (acc c : Cand) : (bstep acc c).1 = (acc.1 || c.1) := by
  unfold bstep
  cases h1 : c.1 <;> cases h2 : acc.1 <;> by_cases h3 : c.2.1 < acc.2.1 <;> simp [h1, h2, h3]
theorem bstep_cases (acc c : Cand) : bstep acc c = acc ∨ (bstep acc c = c ∧ c.1 = true) := by
  unfold bstep
  by_cases h : (c.1 && (!acc.1 || decide (c.2.1 < acc.2.1))) = true
  · right; rw [if_pos h]; simp only [Bool.and_eq_true] at h; exact ⟨rfl, h.1⟩
  · left; rw [if_neg h]
theorem bstep_le_acc (acc c : Cand) (h : acc.1 = true) : (bstep acc c).2.1 ≤ acc.2.1 := by
  unfold bstep
  by_cases hc : (c.1 && (!acc.1 || decide (c.2.1 < acc.2.1))) = true
  · rw [if_pos hc]; simp [h] at hc; exact hc.2.le
  · rw [if_neg hc]
theorem bstep_le_c (acc c : Cand) (h : c.1 = true) : (bstep acc c).2.1 ≤ c.2.1 := by
  unfold bstep
  by_cases hc : (c.1 && (!acc.1 || decide (c.2.1 < acc.2.1))) = true
  · rw [if_pos hc]
  · rw [if_neg hc]
    cases ha : acc.1
    · simp [h, ha] at hc
    · simp [h, ha] at hc; exact hc
theorem bfold_flag : ∀ (l : List Cand) (acc : Cand),
    (l.foldl bstep acc).1 = (acc.1 || l.any (fun c => c.1))
  | [], acc => by simp
  | c :: l, acc => by
    rw [List.foldl_cons, bfold_flag l, bstep_flag]; simp [Bool.or_assoc]
theorem bfold_P (P : Cand → Prop) : ∀ (l : List Cand) (acc : Cand),
    (acc.1 = true → P acc) → (∀ c ∈ l, c.1 = true → P c) →
      (l.foldl bstep acc).1 = true → P (l.foldl bstep acc)
  | [], acc, ha, _, h => ha h
  | c :: l, acc, ha, hl, h => by
    rw [List.foldl_cons] at h ⊢
    apply bfold_P P l _ _ (fun c' hc' => hl c' (by simp [hc'])) h
    intro hb
    rcases bstep_cases acc c with e | ⟨e, hc⟩
    · rw [e] at hb ⊢; exact ha hb
    · rw [e]; exact hl c (by simp) hc
theorem bfold_le : ∀ (l : List Cand) (acc : Cand), (l.foldl bstep acc).1 = true →
    (acc.1 = true → (l.foldl bstep acc).2.1 ≤ acc.2.1) ∧
      ∀ c ∈ l, c.1 = true → (l.foldl bstep acc).2.1 ≤ c.2.1
  | [], acc, _ => ⟨fun _ => le_refl _, fun c hc => by simp at hc⟩
  | c :: l, acc, h => by
    rw [List.foldl_cons] at h ⊢
    obtain ⟨ih1, ih2⟩ := bfold_le l (bstep acc c) h
    refine ⟨fun ha => ?_, fun c' hc' hc1 => ?_⟩
    · exact le_trans (ih1 (by rw [bstep_flag, ha]; rfl)) (bstep_le_acc acc c ha)
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · exact le_trans (ih1 (by rw [bstep_flag, hc1]; simp)) (bstep_le_c acc c' hc1)
      · exact ih2 c' hc' hc1
theorem ceil_le_iff' {a v M : ℤ} (hM : 0 < M) : -((-a) / M) ≤ v ↔ a ≤ v * M := by
  rw [neg_le, Int.le_ediv_iff_mul_le hM]
  constructor <;> intro h <;> linarith
theorem le_floor_iff' {a v M : ℤ} (hM : 0 < M) : v ≤ a / M ↔ v * M ≤ a :=
  Int.le_ediv_iff_mul_le hM
theorem map_zip_ofFn {α β γ : Type} {k : ℕ} (a : Fin k → α) (b : Fin k → β) (g : α × β → γ) :
    ((List.ofFn a).zip (List.ofFn b)).map g = List.ofFn (fun j => g (a j, b j)) := by
  apply List.ext_getElem <;> simp
theorem zip_ofFn' {α β : Type} {k : ℕ} (a : Fin k → α) (b : Fin k → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun j => (a j, b j)) := by
  apply List.ext_getElem <;> simp
theorem vadd_ofFn {k : ℕ} (a b : ZVec k) : vadd (List.ofFn a) (List.ofFn b) = List.ofFn (a + b) := by
  unfold vadd; rw [map_zip_ofFn]; rfl
theorem vsub_ofFn {k : ℕ} (a b : ZVec k) : vsub (List.ofFn a) (List.ofFn b) = List.ofFn (a - b) := by
  unfold vsub; rw [map_zip_ofFn]; rfl
theorem smulL_ofFn {k : ℕ} (t : ℤ) (a : ZVec k) : smulL t (List.ofFn a) = List.ofFn (t • a) := by
  unfold smulL; rw [List.map_ofFn]; rfl
theorem dist_sum_ofFn {k : ℕ} (w R : ZVec k) :
    (((List.ofFn w).zip (List.ofFn R)).map fun p => distL p.1 p.2).sum =
      ∑ j, distL (w j) (R j) := by
  rw [map_zip_ofFn, List.sum_ofFn]
theorem filter_empty_ofFn {k : ℕ} (a b : ZVec k) :
    (((List.ofFn a).zip (List.ofFn b)).filter fun p : ℤ × ℤ => decide (p.2 < p.1)).isEmpty = true
      ↔ ∀ j, a j ≤ b j := by
  rw [zip_ofFn', List.isEmpty_iff, List.filter_eq_nil_iff]
  constructor
  · intro h j
    have := h (a j, b j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    simpa using this
  · intro h p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simpa using h j
theorem eq_ofFn_of_length {α : Type} (l : List α) {k : ℕ} (h : l.length = k) :
    ∃ f : Fin k → α, l = List.ofFn f := by
  subst h; exact ⟨fun j => l.get j, (List.ofFn_get l).symm⟩
theorem distL_nonneg (t R : ℤ) : 0 ≤ distL t R := le_max_left _ _
theorem distL_eq_zero {t R : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ R) : distL t R = 0 := by
  unfold distL; apply le_antisymm _ (le_max_left _ _)
  exact max_le (le_refl _) (max_le (by linarith) (by linarith))
theorem distL_pos {t R : ℤ} (h : distL t R = 0) : 0 ≤ t ∧ t ≤ R := by
  unfold distL at h
  have h1 := le_max_left (-t) (t - R)
  have h2 := le_max_right (-t) (t - R)
  have h3 := le_max_right 0 (max (-t) (t - R))
  constructor <;> linarith
theorem convexOn_distSum {d : ℕ} (R : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun u : RVec d => ∑ j, max 0 (max (-u j) (u j - R j))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hx0 := le_max_left 0 (max (-x j) (x j - R j))
  have hx1 := le_max_right 0 (max (-x j) (x j - R j))
  have hy0 := le_max_left 0 (max (-y j) (y j - R j))
  have hy1 := le_max_right 0 (max (-y j) (y j - R j))
  have hx2 := le_max_left (-x j) (x j - R j)
  have hx3 := le_max_right (-x j) (x j - R j)
  have hy2 := le_max_left (-y j) (y j - R j)
  have hy3 := le_max_right (-y j) (y j - R j)
  apply max_le
  · exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  · apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (le_trans hx2 hx1) ha,
        mul_le_mul_of_nonneg_left (le_trans hy2 hy1) hb]
    · have e : a * x j + b * y j - R j = a * (x j - R j) + b * (y j - R j) := by
        linear_combination (R j) * hab
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (le_trans hx3 hx1) ha,
        mul_le_mul_of_nonneg_left (le_trans hy3 hy1) hb]
end FourBlockIP350.MN.C
namespace FourBlockIP350.MN.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN
open scoped BigOperators
theorem mem_blockOrder' {k n : ℕ} (j : BlockRow k n) : j ∈ blockOrder k n := by
  rcases j with ⟨_ | i, r⟩ <;> simp [blockOrder]
theorem take_blockOrder {α : Type} {k n : ℕ} (f : BlockRow k n → α) :
    ((blockOrder k n).map f).take k = List.ofFn (fun j => f (none, j)) := by
  unfold blockOrder
  rw [List.map_append, List.take_left' (by simp), List.map_map, List.ofFn_eq_map]
  rfl
theorem drop_blockOrder {α : Type} {k n : ℕ} (f : BlockRow k n → α) :
    ((blockOrder k n).map f).drop k =
      (List.finRange n).flatMap (fun i => (List.finRange k).map (fun c => f (some i, c))) := by
  unfold blockOrder
  rw [List.map_append, List.drop_left' (by simp), List.map_flatMap]
  simp [List.map_map, Function.comp_def]
theorem blockOrder_join {k n : ℕ} (x : ZVec k) (y : LocalCol k n → ℤ) :
    List.ofFn x ++ vecOf y = (blockOrder k n).map (joinPoint x y) := by
  unfold blockOrder vecOf localOrder
  rw [List.map_append, List.map_map, List.map_flatMap, List.map_flatMap, List.ofFn_eq_map]
  simp [Function.comp_def, joinPoint]
theorem dotL_map' {α : Type} (l : List α) (f g : α → ℤ) :
    dotL (l.map f) (l.map g) = (l.map (fun a => f a * g a)).sum := by
  unfold dotL; rw [List.zip_map', List.map_map]; rfl
theorem mvL_blockOrder {k n : ℕ} (I : FourBlock k n) (w : BlockRow k n → ℤ) :
    mvL (data4 I).rows ((blockOrder k n).map w) =
      (blockOrder k n).map (I.program.matrix.mulVec w) := by
  unfold mvL
  rw [d4_rows, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  rw [dotL_map', sum_blockOrder]
  rfl
theorem map_blockOrder_inj {k n : ℕ} (f g : BlockRow k n → ℤ) :
    (blockOrder k n).map f = (blockOrder k n).map g ↔ f = g := by
  rw [List.map_inj_left]
  exact ⟨fun h => funext fun j => h j (mem_blockOrder' j), fun h j _ => by rw [h]⟩
theorem maxLocL_le {k n Δ : ℕ} (I : FourBlock k n) (hI : I.localPart.Bounded Δ) :
    maxLocL (data4 I) ≤ Δ := by
  unfold maxLocL
  rw [d4_rows, d4_k]
  apply maxNat_le
  intro x hx
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hrow
  apply maxNat_le
  intro e he
  rw [drop_blockOrder] at he
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
  obtain ⟨i, _, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
  show (I.localPart.matrix r (i, c)).natAbs ≤ Δ
  rcases r with ⟨_ | i', a⟩
  · have := (hI i a c).1
    simp only [NFold.matrix]
    zify; simpa using this
  · simp only [NFold.matrix]
    split_ifs with h
    · subst h
      have := (hI i' a c).2
      zify; simpa using this
    · simp
theorem bounded_maxLocL {k n : ℕ} (I : FourBlock k n) :
    I.localPart.Bounded (maxLocL (data4 I)) := by
  have key : ∀ (r : BlockRow k n) (i : Fin n) (c : Fin k),
      (I.localPart.matrix r (i, c)).natAbs ≤ maxLocL (data4 I) := by
    intro r i c
    unfold maxLocL
    rw [d4_rows, d4_k]
    refine le_trans ?_ (le_maxNat (List.mem_map.2 ⟨_, List.mem_map.2 ⟨r, mem_blockOrder' r, rfl⟩,
      rfl⟩))
    apply le_maxNat
    rw [drop_blockOrder]
    exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_finRange _,
      List.mem_map.2 ⟨c, List.mem_finRange _, rfl⟩⟩, rfl⟩
  intro i a b
  have h1 := key (none, a) i b
  have h2 := key (some i, a) i b
  simp only [NFold.matrix, if_true] at h1 h2
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  · rw [Int.abs_eq_natAbs]; exact_mod_cast h2
theorem bounded_mono {k n Δ Δ' : ℕ} (I : FourBlock k n) (hI : I.localPart.Bounded Δ)
    (h : Δ ≤ Δ') : I.localPart.Bounded Δ' := by
  intro i a b
  have h' : (Δ : ℤ) ≤ Δ' := by exact_mod_cast h
  exact ⟨le_trans (hI i a b).1 h', le_trans (hI i a b).2 h'⟩
theorem lower_eq_some' {k n : ℕ} (I : FourBlock k n) (hF : FiniteBounds I) (j : BlockCol k n) :
    I.lower j = some (lo I j) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hF.1 j)
  simp [lo, ha]
theorem upper_eq_some' {k n : ℕ} (I : FourBlock k n) (hF : FiniteBounds I) (j : BlockCol k n) :
    I.upper j = some (hi I j) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hF.2 j)
  simp [hi, ha]
theorem box_true_iff {k n : ℕ} (I : FourBlock k n) :
    boxNonemptyE (data4 I) = true ↔ ∀ j, ¬ (hi I j < lo I j) := by
  unfold boxNonemptyE
  rw [d4_lo, d4_hi, List.zip_map', List.isEmpty_iff, List.filter_eq_nil_iff]
  constructor
  · intro h j
    have := h _ (List.mem_map.2 ⟨j, mem_blockOrder' j, rfl⟩)
    simpa [epOf_snd, lo, hi] using this
  · intro h p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
    simpa [epOf_snd, lo, hi] using h j
theorem goodBox_of_box {k n : ℕ} (I : FourBlock k n) (hfin : FiniteBounds I)
    (h : boxNonemptyE (data4 I) = true) : GoodBox I :=
  ⟨hfin, fun j => not_lt.1 ((box_true_iff I).1 h j)⟩
theorem infeasible_of_box {k n : ℕ} (I : FourBlock k n) (hfin : FiniteBounds I)
    (h : ¬ boxNonemptyE (data4 I) = true) : ¬ ∃ z, Feasible I.program z := by
  rintro ⟨z, -, hl, hu⟩
  rw [box_true_iff] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  have h1 := hl j (lo I j) (lower_eq_some' I hfin j)
  have h2 := hu j (hi I j) (upper_eq_some' I hfin j)
  omega
theorem globalBox_decomp {k n N : ℕ} (hk : 0 < k) (hN : 0 < N) (I : FourBlock k n)
    (x : ZVec k) (hx : GlobalBox I x) :
    ∃ q u : ZVec k, (∀ j, 0 ≤ q j ∧ q j < (period k N : ℤ)) ∧
      x = q + (period k N : ℤ) • u ∧ ResidueBox I N q u := by
  have hM : (0 : ℤ) < (period k N : ℤ) := by unfold period; positivity
  refine ⟨fun j => x j % (period k N : ℤ), fun j => x j / (period k N : ℤ), fun j =>
    ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩, ?_, ?_⟩
  · funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv _ _).symm
  · intro j
    have e := Int.emod_add_mul_ediv (x j) (period k N : ℤ)
    unfold alpha beta
    rw [ceil_le_iff' hM, le_floor_iff' hM]
    constructor
    · have := (hx j).1; linarith [mul_comm (x j / (period k N : ℤ)) (period k N : ℤ)]
    · have := (hx j).2; linarith [mul_comm (x j / (period k N : ℤ)) (period k N : ℤ)]
theorem globalBox_of_residue {k n N : ℕ} (hk : 0 < k) (hN : 0 < N) (I : FourBlock k n)
    (q u : ZVec k) (hu : ResidueBox I N q u) : GlobalBox I (q + (period k N : ℤ) • u) := by
  have hM : (0 : ℤ) < (period k N : ℤ) := by unfold period; positivity
  intro j
  have h := hu j
  unfold alpha beta at h
  rw [ceil_le_iff' hM, le_floor_iff' hM] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · linarith [mul_comm (u j) (period k N : ℤ)]
  · linarith [mul_comm (u j) (period k N : ℤ)]
theorem realF_of_F {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (v : ℤ)
    (h : F I x = ((v : ℝ) : EReal)) : realF I x = v := by
  unfold realF; rw [h, EReal.toReal_coe]
theorem F_eq_realF {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (I : FourBlock k n) (hbox : GoodBox I)
    (x : ZVec k) : F I x = ((realF I x : ℝ) : EReal) := by
  obtain ⟨y, -, hy⟩ := (exact_penalty hk hn I hbox).1 x
  rw [realF_of_F I x _ hy, hy]
theorem cm_apply (vw : VW) (cmin : CM) (hcm : CMSpec dCtx rhoCtx (jtL vw) cmin) {k : ℕ}
    (ctx : Ctx) (hd : ctx.D.k = k) (hk : 0 < k) (pad : List Unit)
    (hpc : convNeed k ≤ pad.length)
    (hconv : DiscreteConvic (BallLattice k (rhoCtx ctx))
      (fun w => ((jtL vw (ctx, List.ofFn w) : ℤ) : ℝ))) :
    ∃ z : ZVec k, cmin (ctx, pad) = List.ofFn z ∧ z ∈ BallLattice k (rhoCtx ctx) ∧
      ∀ w ∈ BallLattice k (rhoCtx ctx), jtL vw (ctx, List.ofFn z) ≤ jtL vw (ctx, List.ofFn w) := by
  have h := hcm ctx pad
  unfold dCtx at h
  rw [hd] at h
  exact h hk hpc hconv
theorem sumAbs_ofFn {k : ℕ} (a : ZVec k) : sumAbs (List.ofFn a) = ∑ j, |a j| := by
  unfold sumAbs; rw [List.map_ofFn, List.sum_ofFn]; rfl
theorem jtL_eq (vw : VW) (hvw : VWSpec vw) {k n Δ : ℕ} (hk : 0 < k) (hn : 0 < n) (hΔ : 0 < Δ)
    (I : FourBlock k n) (hI : I.localPart.Bounded Δ) (hbox : GoodBox I) (ctx : Ctx)
    (xs R : ZVec k) (hD : ctx.D = data4 I) (hxs : ctx.xs = List.ofFn xs)
    (hR : ctx.R = List.ofFn R) (hpv : vwNeed k Δ ≤ ctx.pad.length) (w : ZVec k) :
    ∃ y, Attains I (xs + (ctx.M : ℤ) • w) y ∧
      ((jtL vw (ctx, List.ofFn w) : ℤ) : ℝ) = realF I (xs + (ctx.M : ℤ) • w) +
        (((2 * (tL (data4 I) (sumAbsN (List.ofFn xs) + ctx.M * rhoCtx ctx) : ℤ) + 1) *
          ∑ j, distL (w j) (R j) : ℤ) : ℝ) := by
  obtain ⟨y, v, hA, hF, he⟩ := hvw k n Δ hk hn hΔ I hI hbox (xs + (ctx.M : ℤ) • w) ctx.pad hpv
  refine ⟨y, hA, ?_⟩
  unfold jtL
  simp only []
  rw [hD, hxs, hR, smulL_ofFn, vadd_ofFn, dist_sum_ofFn, he, realF_of_F I _ v hF]
  push_cast
  ring
end FourBlockIP350.MN.C
namespace FourBlockIP350.MN.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN
open scoped BigOperators
theorem convext_J {k : ℕ} (J : ZVec k → ℤ) (f : ZVec k → ℝ) (hf : ConvexExtensible f)
    (R : ZVec k) (C : ℤ) (hC : 0 ≤ C)
    (hJ : ∀ w, (J w : ℝ) = f w + ((C * ∑ j, distL (w j) (R j) : ℤ) : ℝ)) :
    ConvexExtensible (fun w => (J w : ℝ)) := by
  obtain ⟨H1, hH1, hH1e⟩ := hf
  have hC' : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  refine ⟨H1 + fun u => (C : ℝ) • ∑ j, max 0 (max (-u j) (u j - (R j : ℝ))),
    hH1.add ((convexOn_distSum (fun j => (R j : ℝ))).smul hC'), ?_⟩
  intro w
  simp only [Pi.add_apply, smul_eq_mul]
  rw [hJ w, hH1e w]
  unfold distL
  push_cast
  rfl
theorem ball_abs {k : ℕ} {ρ : ℕ} {w : ZVec k} (hw : w ∈ BallLattice k (ρ : ℝ)) (j : Fin k) :
    |w j| ≤ (ρ : ℤ) := by
  have h : (w j : ℝ) ^ 2 ≤ ∑ i, (w i : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun i => (w i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : (w j : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := le_trans h hw
  have h3 := sq_le_sq.1 h2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ρ : ℝ))] at h3
  exact_mod_cast h3
theorem lemma51_core {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (I : FourBlock k n) (hbox : GoodBox I)
    (J : ZVec k → ℤ) (xs R : ZVec k) (M ρ T Rm : ℕ) (hR0 : ∀ j, 0 ≤ R j)
    (hT : T = tL (data4 I) (sumAbsN (List.ofFn xs) + M * ρ))
    (hRm : ∀ j, R j ≤ (Rm : ℤ)) (hρ : k * Rm ≤ ρ)
    (hJ : ∀ w, (J w : ℝ) = realF I (xs + (M : ℤ) • w) +
      (((2 * (T : ℤ) + 1) * ∑ j, distL (w j) (R j) : ℤ) : ℝ))
    (z : ZVec k) (hzB : z ∈ BallLattice k (ρ : ℝ))
    (hzmin : ∀ w ∈ BallLattice k (ρ : ℝ), J z ≤ J w) :
    (∀ j, 0 ≤ z j ∧ z j ≤ R j) ∧
      ∀ w : ZVec k, (∀ j, 0 ≤ w j ∧ w j ≤ R j) →
        realF I (xs + (M : ℤ) • z) ≤ realF I (xs + (M : ℤ) • w) := by
  have hFb : ∀ w ∈ BallLattice k (ρ : ℝ), -(T : ℝ) ≤ realF I (xs + (M : ℤ) • w) ∧
      realF I (xs + (M : ℤ) • w) ≤ T := by
    intro w hw
    rw [hT]
    apply F_bounds' hk hn I hbox
    intro j
    have h1 := ball_abs hw j
    have h2 : |xs j| ≤ ∑ i, |xs i| :=
      Finset.single_le_sum (f := fun i => |xs i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have hX : (((sumAbsN (List.ofFn xs) + M * ρ : ℕ)) : ℤ) = (∑ i, |xs i|) + (M : ℤ) * ρ := by
      push_cast; rw [sumAbsN_cast, sumAbs_ofFn]
    rw [hX]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : |(M : ℤ) * w j| ≤ (M : ℤ) * ρ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ M)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc |xs j + (M : ℤ) * w j| ≤ |xs j| + |(M : ℤ) * w j| := abs_add_le _ _
      _ ≤ _ := add_le_add h2 h3
  have hboxB : ∀ w : ZVec k, (∀ j, 0 ≤ w j ∧ w j ≤ R j) → w ∈ BallLattice k (ρ : ℝ) := by
    intro w hw
    show (∑ j, (w j : ℝ) ^ 2) ≤ (ρ : ℝ) ^ 2
    have h1 : ∀ j, (w j : ℝ) ^ 2 ≤ (Rm : ℝ) ^ 2 := by
      intro j
      have a1 : (0 : ℝ) ≤ w j := by exact_mod_cast (hw j).1
      have a2 : (w j : ℝ) ≤ Rm := by exact_mod_cast le_trans (hw j).2 (hRm j)
      exact pow_le_pow_left₀ a1 a2 2
    have h2 : (∑ j, (w j : ℝ) ^ 2) ≤ (k : ℝ) * (Rm : ℝ) ^ 2 := by
      calc (∑ j, (w j : ℝ) ^ 2) ≤ ∑ _j : Fin k, (Rm : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => h1 j
        _ = (k : ℝ) * (Rm : ℝ) ^ 2 := by simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : ((k : ℝ) * Rm) ≤ ρ := by exact_mod_cast hρ
    have h4 : (0 : ℝ) ≤ (k : ℝ) * Rm := by positivity
    have h5 : ((k : ℝ) * Rm) ^ 2 ≤ (ρ : ℝ) ^ 2 := pow_le_pow_left₀ h4 h3 2
    have h6 : (k : ℝ) * (Rm : ℝ) ^ 2 ≤ ((k : ℝ) * Rm) ^ 2 := by
      have : (0 : ℝ) ≤ (Rm : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have hdist0 : ∀ w : ZVec k, (∀ j, 0 ≤ w j ∧ w j ≤ R j) → ∑ j, distL (w j) (R j) = 0 := by
    intro w hw
    exact Finset.sum_eq_zero fun j _ => distL_eq_zero (hw j).1 (hw j).2
  have h0box : ∀ j, 0 ≤ (0 : ZVec k) j ∧ (0 : ZVec k) j ≤ R j := fun j => ⟨le_refl _, hR0 j⟩
  have hS0 : ∑ j, distL (z j) (R j) = 0 := by
    have hz0 := hzmin 0 (hboxB 0 h0box)
    have hz0' : (J z : ℝ) ≤ (J 0 : ℝ) := by exact_mod_cast hz0
    rw [hJ z, hJ 0, hdist0 0 h0box] at hz0'
    have hb1 := (hFb z hzB).1
    have hb2 := (hFb 0 (hboxB 0 h0box)).2
    have hS : (((2 * (T : ℤ) + 1) * ∑ j, distL (z j) (R j) : ℤ) : ℝ) ≤ 2 * (T : ℝ) := by
      push_cast at hz0' ⊢; linarith
    have hS' : (2 * (T : ℤ) + 1) * ∑ j, distL (z j) (R j) ≤ 2 * (T : ℤ) := by exact_mod_cast hS
    have hnn : 0 ≤ ∑ j, distL (z j) (R j) := Finset.sum_nonneg fun j _ => distL_nonneg _ _
    by_contra hne
    have h1 : 1 ≤ ∑ j, distL (z j) (R j) := by omega
    have hT0 : (0 : ℤ) ≤ T := by positivity
    nlinarith
  have hzbox : ∀ j, 0 ≤ z j ∧ z j ≤ R j := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => distL_nonneg (z i) (R i))).1 hS0 j
      (Finset.mem_univ j)
    exact distL_pos this
  refine ⟨hzbox, fun w hw => ?_⟩
  have h := hzmin w (hboxB w hw)
  have h' : (J z : ℝ) ≤ (J w : ℝ) := by exact_mod_cast h
  rw [hJ z, hJ w, hdist0 w hw, hS0] at h'
  simpa using h'
end FourBlockIP350.MN.C
namespace FourBlockIP350.MN.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN
open scoped BigOperators
theorem resCand_spec (vw : VW) (hvw : VWSpec vw) (cmin : CM)
    (hcm : CMSpec dCtx rhoCtx (jtL vw) cmin)
    {k n Δ N : ℕ} (hk : 0 < k) (hn : 0 < n) (hΔ : 0 < Δ) (I : FourBlock k n)
    (hI : I.localPart.Bounded Δ) (hbox : GoodBox I) (pad : List Unit)
    (hpv : vwNeed k Δ ≤ pad.length) (hpc : convNeed k ≤ pad.length) (hN : 0 < N)
    (hconv : ∀ q' : ZVec k, ConvexExtensible (Fq I N q')) (q : ZVec k) :
    ((resCand vw cmin (data4 I) pad (k * N) (List.ofFn q)).1 = true ↔
        ∃ u, ResidueBox I N q u) ∧
    ((resCand vw cmin (data4 I) pad (k * N) (List.ofFn q)).1 = true →
      ∃ (x : ZVec k) (y : LocalCol k n → ℤ) (v : ℤ),
        resCand vw cmin (data4 I) pad (k * N) (List.ofFn q) = (true, v, List.ofFn x, vecOf y) ∧
        Attains I x y ∧ F I x = ((v : ℝ) : EReal) ∧ GlobalBox I x ∧
        ∀ u, ResidueBox I N q u → (v : ℝ) ≤ realF I (q + (period k N : ℤ) • u)) := by
  have hlo : ((data4 I).lo.take (data4 I).k).map Prod.snd =
      List.ofFn (fun j => lo I (none, j)) := by
    rw [d4_lo, d4_k, take_blockOrder, List.map_ofFn]
    congr 1; funext j; simp [epOf_snd, lo]
  have hhi : ((data4 I).hi.take (data4 I).k).map Prod.snd =
      List.ofFn (fun j => hi I (none, j)) := by
    rw [d4_hi, d4_k, take_blockOrder, List.map_ofFn]
    congr 1; funext j; simp [epOf_snd, hi]
  have hal : ((List.ofFn (fun j => lo I (none, j))).zip (List.ofFn q)).map
      (fun p : ℤ × ℤ => -((-(p.1 - p.2)) / ((k * N : ℕ) : ℤ))) = List.ofFn (alpha I N q) := by
    rw [map_zip_ofFn]; rfl
  have hbe : ((List.ofFn (fun j => hi I (none, j))).zip (List.ofFn q)).map
      (fun p : ℤ × ℤ => (p.1 - p.2) / ((k * N : ℕ) : ℤ)) = List.ofFn (beta I N q) := by
    rw [map_zip_ofFn]; rfl
  unfold resCand
  simp only []
  rw [hlo, hhi, hal, hbe]
  by_cases hc : ∀ j, alpha I N q j ≤ beta I N q j
  swap
  · rw [if_neg (fun h => hc ((filter_empty_ofFn _ _).1 h))]
    refine ⟨?_, fun h => absurd h (by simp)⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨u, hu⟩
    exact hc fun j => le_trans (hu j).1 (hu j).2
  rw [if_pos ((filter_empty_ofFn _ _).2 hc)]
  rw [vsub_ofFn, smulL_ofFn, vadd_ofFn]
  obtain ⟨ctx, hctx⟩ : ∃ ctx : Ctx, ctx = (data4 I,
      List.ofFn (q + ((k * N : ℕ) : ℤ) • alpha I N q), k * N,
      List.ofFn (beta I N q - alpha I N q), pad) := ⟨_, rfl⟩
  rw [← hctx]
  have hD : ctx.D = data4 I := by rw [hctx]; rfl
  have hxs : ctx.xs = List.ofFn (q + ((k * N : ℕ) : ℤ) • alpha I N q) := by rw [hctx]; rfl
  have hR : ctx.R = List.ofFn (beta I N q - alpha I N q) := by rw [hctx]; rfl
  have hM : ctx.M = k * N := by rw [hctx]; rfl
  have hpad : ctx.pad = pad := by rw [hctx]; rfl
  obtain ⟨xs, hxs0⟩ : ∃ xs : ZVec k, xs = q + ((k * N : ℕ) : ℤ) • alpha I N q := ⟨_, rfl⟩
  obtain ⟨R, hR0⟩ : ∃ R : ZVec k, R = beta I N q - alpha I N q := ⟨_, rfl⟩
  rw [← hxs0] at hxs
  rw [← hR0] at hR
  have hRnn : ∀ j, 0 ≤ R j := by
    intro j; rw [hR0]; simp only [Pi.sub_apply]; linarith [hc j]
  obtain ⟨ρ, hρ0⟩ : ∃ ρ : ℕ, ρ = rhoCtx ctx := ⟨_, rfl⟩
  obtain ⟨T, hT0⟩ : ∃ T : ℕ, T = tL (data4 I) (sumAbsN (List.ofFn xs) + k * N * ρ) := ⟨_, rfl⟩
  have hJ : ∀ w : ZVec k, ((jtL vw (ctx, List.ofFn w) : ℤ) : ℝ) =
      realF I (xs + ((k * N : ℕ) : ℤ) • w) +
        (((2 * (T : ℤ) + 1) * ∑ j, distL (w j) (R j) : ℤ) : ℝ) := by
    intro w
    obtain ⟨_, _, h⟩ := jtL_eq vw hvw hk hn hΔ I hI hbox ctx xs R hD hxs hR
      (by rw [hpad]; exact hpv) w
    rw [h, hM, hT0, hρ0]
  have hconvJ : ConvexExtensible (fun w : ZVec k => ((jtL vw (ctx, List.ofFn w) : ℤ) : ℝ)) :=
    convext_J (fun w => jtL vw (ctx, List.ofFn w)) (Fq I N xs) (hconv xs) R (2 * (T : ℤ) + 1)
      (by positivity) (fun w => hJ w)
  obtain ⟨z, hz, hzB, hzmin⟩ := cm_apply vw cmin hcm ctx (by rw [hD]; rfl) hk pad hpc
    (convic_of_convexExt' _ hconvJ _)
  rw [← hρ0] at hzB hzmin
  obtain ⟨Rm, hRm0⟩ : ∃ Rm : ℕ, Rm = maxNat ((List.ofFn R).map Int.toNat) := ⟨_, rfl⟩
  have hRm : ∀ j, R j ≤ (Rm : ℤ) := by
    intro j
    have h1 : (R j).toNat ≤ Rm := by
      rw [hRm0]; apply le_maxNat; rw [List.map_ofFn]; exact List.mem_ofFn.2 ⟨j, rfl⟩
    have h2 : ((R j).toNat : ℤ) = R j := Int.toNat_of_nonneg (hRnn j)
    omega
  have hρ : k * Rm ≤ ρ := by
    rw [hρ0, hRm0]; unfold rhoCtx; rw [hR, hD]; exact le_max_right _ _
  obtain ⟨hzbox, hzopt⟩ := lemma51_core hk hn I hbox (fun w => jtL vw (ctx, List.ofFn w)) xs R
    (k * N) ρ T Rm hRnn hT0 hRm hρ (fun w => hJ w) z hzB hzmin
  rw [hz, vadd_ofFn, smulL_ofFn, vadd_ofFn]
  obtain ⟨y, v, hA, hF, he⟩ := hvw k n Δ hk hn hΔ I hI hbox
    (q + ((k * N : ℕ) : ℤ) • (alpha I N q + z)) pad hpv
  rw [he]
  have hxeq : q + ((k * N : ℕ) : ℤ) • (alpha I N q + z) = xs + ((k * N : ℕ) : ℤ) • z := by
    rw [hxs0, smul_add, add_assoc]
  have hres : ResidueBox I N q (alpha I N q + z) := by
    intro j
    have := hzbox j
    have hRj : R j = beta I N q j - alpha I N q j := by rw [hR0]; rfl
    simp only [Pi.add_apply]
    constructor <;> linarith
  refine ⟨by simp; exact ⟨alpha I N q, fun j => ⟨le_refl _, hc j⟩⟩, fun _ => ?_⟩
  refine ⟨_, y, v, rfl, hA, hF, globalBox_of_residue hk hN I q _ hres, ?_⟩
  intro u hu
  have hw : ∀ j, 0 ≤ (u - alpha I N q) j ∧ (u - alpha I N q) j ≤ R j := by
    intro j
    have := hu j
    have hRj : R j = beta I N q j - alpha I N q j := by rw [hR0]; rfl
    simp only [Pi.sub_apply]
    constructor <;> linarith
  have h1 := hzopt (u - alpha I N q) hw
  have h2 : xs + ((k * N : ℕ) : ℤ) • (u - alpha I N q) = q + (period k N : ℤ) • u := by
    rw [hxs0, smul_sub]; unfold period; abel
  rw [h2, ← hxeq, realF_of_F I _ v hF] at h1
  exact h1
end FourBlockIP350.MN.C
namespace FourBlockIP350.MN.C
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN
open scoped BigOperators
attribute [local irreducible] convNeed
theorem castL_eq (l : List ℕ) :
    ((l.map fun d => (d : ℤ)) : List ℤ) = l.map (fun d : ℕ => (d : ℤ)) := by
  simp
  exact List.map_eq_flatMap.symm
theorem fb_correct' (vw : VW) (hvw : VWSpec vw) (cmin : CM)
    (hcm : CMSpec dCtx rhoCtx (jtL vw) cmin)
    {k n Δ : ℕ} (hk : 0 < k) (hn : 0 < n) (I : FourBlock k n) (hI : I.localPart.Bounded Δ)
    (hfin : FiniteBounds I) (pad : List Unit) (hpad : fbNeed k (Δ + 1) ≤ pad.length) :
    ((fbL vw cmin (data4 I) pad).1 = true →
      ∃ z, Optimal I.program z ∧ (fbL vw cmin (data4 I) pad).2.1 = (blockOrder k n).map z ∧
        (fbL vw cmin (data4 I) pad).2.2 = Objective I.program z) ∧
    ((fbL vw cmin (data4 I) pad).1 = false → ¬ ∃ z, Feasible I.program z) := by
  by_cases hb : boxNonemptyE (data4 I) = true
  swap
  · have e : fbL vw cmin (data4 I) pad = (false, [], 0) := by unfold fbL; rw [if_neg hb]
    rw [e]
    exact ⟨fun h => absurd h (by simp), fun _ => infeasible_of_box I hfin hb⟩
  have hbox := goodBox_of_box I hfin hb
  unfold fbNeed at hpad
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = 2 ^ idpcKap (3 * k) (Δ + 1) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = (k * idpPeriod (3 * k) (Δ + 1)) ^ k := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3, A3 = vwNeed k (Δ + 1) := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ A4, A4 = convNeed k := ⟨_, rfl⟩
  rw [← hA1, ← hA2, ← hA3, ← hA4] at hpad
  have hpv : vwNeed k (Δ + 1) ≤ pad.length := by rw [← hA3]; omega
  have hpc : convNeed k ≤ pad.length := by rw [← hA4]; omega
  have hpI : 2 ^ idpcKap (3 * k) (Δ + 1) ≤ pad.length := by rw [← hA1]; omega
  have hpM : (k * idpPeriod (3 * k) (Δ + 1)) ^ k ≤ pad.length := by rw [← hA2]; omega
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ', Δ' = maxLocL (data4 I) + 1 := ⟨_, rfl⟩
  have hΔ'le : Δ' ≤ Δ + 1 := by rw [hΔ']; have := maxLocL_le I hI; omega
  have hΔ'pos : 0 < Δ' := by omega
  have hIΔ' : I.localPart.Bounded Δ' := bounded_mono I (bounded_maxLocL I) (by omega)
  have hIΔ1 : I.localPart.Bounded (Δ + 1) := bounded_mono I hI (by omega)
  obtain ⟨N, hN0⟩ : ∃ N, N = idpPeriod (3 * k) Δ' := ⟨_, rfl⟩
  have hper : perL (3 * k) Δ' pad = N := by
    rw [hN0]
    apply perL_eq'
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (idpcKap_mono _ hΔ'le)) hpI
  obtain ⟨C, c, -, -, hspec⟩ := IDP.idpPeriod_spec
  obtain ⟨hNpos, -, hdil⟩ := hspec (3 * k) Δ' (by omega) hΔ'pos
  rw [← hN0] at hNpos hdil
  have hconv : ∀ q' : ZVec k, ConvexExtensible (Fq I N q') := fun q' =>
    optimization_period hk hn hΔ'pos hNpos hdil I hIΔ' hbox q'
  have hNle : N ≤ idpPeriod (3 * k) (Δ + 1) := by rw [hN0]; exact idpPeriod_mono _ hΔ'le
  have hMk : (k * N) ^ k ≤ pad.length :=
    le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hNle) _) hpM
  obtain ⟨cands, hcands⟩ : ∃ cands : List Cand, cands =
      ((List.range pad.length).filter fun i => decide ((digitsQ (k * N) k i).2 = 0)).map
        fun i => resCand vw cmin (data4 I) pad (k * N)
          ((digitsQ (k * N) k i).1.map fun d => (d : ℤ)) := ⟨_, rfl⟩
  have e : fbL vw cmin (data4 I) pad =
      if (bestCand cands).1 && decide (mvL (data4 I).rows
          ((bestCand cands).2.2.1 ++ (bestCand cands).2.2.2) = (data4 I).b) then
        (true, (bestCand cands).2.2.1 ++ (bestCand cands).2.2.2, (bestCand cands).2.1)
      else (false, [], 0) := by
    subst hcands
    simp only [fbL, hb, if_true, d4_k, ← hΔ', hper]
  have hspecq := fun q => resCand_spec vw hvw cmin hcm hk hn (Nat.succ_pos Δ) I hIΔ1 hbox pad
    hpv hpc hNpos hconv q
  let P : Cand → Prop := fun c => ∃ (x : ZVec k) (y : LocalCol k n → ℤ) (v : ℤ),
    c = (true, v, List.ofFn x, vecOf y) ∧ Attains I x y ∧ F I x = ((v : ℝ) : EReal) ∧
      GlobalBox I x
  have hP1 : ∀ c ∈ cands, c.1 = true → P c := by
    intro c hc hc1
    rw [hcands] at hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    have hlen : ((digitsQ (k * N) k i).1.map fun d => (d : ℤ)).length = k := by
      rw [castL_eq, List.length_map, digitsQ_len]
    obtain ⟨q, hq⟩ := eq_ofFn_of_length _ hlen
    rw [hq] at hc1 ⊢
    obtain ⟨x, y, v, h1, h2, h3, h4, -⟩ := (hspecq q).2 hc1
    exact ⟨x, y, v, h1, h2, h3, h4⟩
  have hP2 : ∀ x', GlobalBox I x' → ∃ c ∈ cands, c.1 = true ∧ (c.2.1 : ℝ) ≤ realF I x' := by
    intro x' hx'
    obtain ⟨q, u, hq, hx'e, hu⟩ := globalBox_decomp hk hNpos I x' hx'
    obtain ⟨L, hL0⟩ : ∃ L : List ℕ, L = List.ofFn (fun j => (q j).toNat) := ⟨_, rfl⟩
    have hL : ∀ d ∈ L, d < k * N := by
      intro d hd
      rw [hL0] at hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hd
      have h1 := hq j
      have h2 : (period k N : ℤ) = ((k * N : ℕ) : ℤ) := rfl
      omega
    have hLlen : L.length = k := by rw [hL0, List.length_ofFn]
    have hi : Nat.ofDigits (k * N) L < pad.length := by
      have := ofDigits_lt' L hL
      rw [hLlen] at this
      omega
    have hdig : digitsQ (k * N) k (Nat.ofDigits (k * N) L) = (L, 0) := by
      have := digitsQ_ofDigits L hL
      rwa [hLlen] at this
    have hmapL : L.map (fun d : ℕ => (d : ℤ)) = List.ofFn q := by
      rw [hL0, List.map_ofFn]
      congr 1
      funext j
      exact Int.toNat_of_nonneg (hq j).1
    have hmem : resCand vw cmin (data4 I) pad (k * N) (List.ofFn q) ∈ cands := by
      rw [hcands]
      refine List.mem_map.2 ⟨Nat.ofDigits (k * N) L, List.mem_filter.2
        ⟨List.mem_range.2 hi, by simp [hdig]⟩, ?_⟩
      rw [hdig]
      simp only
      rw [castL_eq, hmapL]
    have hflag := (hspecq q).1.2 ⟨u, hu⟩
    obtain ⟨x, y, v, hc, -, -, -, hmin⟩ := (hspecq q).2 hflag
    refine ⟨_, hmem, hflag, ?_⟩
    rw [hc, hx'e]
    exact hmin u hu
  have hflag : (bestCand cands).1 = true := by
    obtain ⟨c, hc, hc1, -⟩ := hP2 (fun j => lo I (none, j)) (fun j => ⟨le_refl _, hbox.2 _⟩)
    rw [bestCand_eq, bfold_flag]
    simp only [Bool.false_or]
    exact List.any_eq_true.2 ⟨c, hc, hc1⟩
  obtain ⟨x, y, v, hbest, hA, hF, hxG⟩ := bfold_P P cands (false, 0, [], [])
    (fun h => absurd h (by simp)) hP1 (by rw [← bestCand_eq]; exact hflag)
  rw [← bestCand_eq] at hbest
  have hle := (bfold_le cands (false, 0, [], []) (by rw [← bestCand_eq]; exact hflag)).2
  rw [← bestCand_eq, hbest] at hle
  have hmin : ∀ x', GlobalBox I x' → F I x ≤ F I x' := by
    intro x' hx'
    obtain ⟨c, hc, hc1, hcv⟩ := hP2 x' hx'
    have h1 : (v : ℝ) ≤ realF I x' := le_trans (by exact_mod_cast hle c hc hc1) hcv
    rw [hF, F_eq_realF hk hn I hbox x']
    exact EReal.coe_le_coe_iff.2 h1
  have ep := (exact_penalty hk hn I hbox).2 x hxG hmin y hA
  rw [e, hbest]
  by_cases hres : I.program.matrix.mulVec (joinPoint x y) = I.b
  · have hd : mvL (data4 I).rows (List.ofFn x ++ vecOf y) = (data4 I).b := by
      rw [blockOrder_join, mvL_blockOrder, d4_b, hres]
    rw [if_pos (by simp [hd])]
    have hres0 := (residual_eq_zero_iff I x y).2 hres
    have hfeas : ∃ z, Feasible I.program z := ep.1.2 ⟨hres0, hA.1⟩
    refine ⟨fun _ => ⟨joinPoint x y, ep.2 hfeas, blockOrder_join x y, ?_⟩,
      fun h => absurd h (by simp)⟩
    have hv : (v : ℝ) = (penalized I x y : ℝ) := by
      have := hF.symm.trans hA.2
      exact EReal.coe_eq_coe_iff.1 this
    have hv' : v = penalized I x y := by exact_mod_cast hv
    show v = Objective I.program (joinPoint x y)
    rw [hv']
    unfold penalized
    rw [hres0]
    simp
  · have hd : ¬ mvL (data4 I).rows (List.ofFn x ++ vecOf y) = (data4 I).b := by
      rw [blockOrder_join, mvL_blockOrder, d4_b, map_blockOrder_inj]
      exact hres
    rw [if_neg (by simp [hd])]
    refine ⟨fun h => absurd h (by simp), fun _ hfeas => ?_⟩
    exact hres ((residual_eq_zero_iff I x y).1 (ep.1.1 hfeas).1)
end FourBlockIP350.MN.C


