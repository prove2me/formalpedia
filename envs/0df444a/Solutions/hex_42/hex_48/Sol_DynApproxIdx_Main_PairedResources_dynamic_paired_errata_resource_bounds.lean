-- Prove2me | solution 1 for DynApproxIdx.Main.PairedResources.dynamic_paired_errata_resource_bounds
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-17T23:50:03.939271+00:00
-- url     : https://prove2.me/submissions/f98f601b-231b-4b41-8883-f784cab652ca

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction

namespace DynApproxIdx.Main.PairedResources

private theorem split_product (c L : ℝ) (i j : ℕ) :
    F c L i * F c L j = ((i+j).choose i : ℝ) * F c L (i+j) := by
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hsum : ((i+j).factorial : ℝ) ≠ 0 := by positivity
  unfold F
  rw [Nat.cast_add_choose ℝ, pow_add]
  field_simp [hi, hj, hsum]

private theorem sum_split_products (c L : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), F c L i * F c L (k-i)) = F (2*c) L k := by
  calc
    _ = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * F c L k := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := by simpa using hi
      simpa only [Nat.add_sub_of_le hik] using split_product c L i (k-i)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      rw [F, F, show 2*c*L = 2*(c*L) by ring, mul_pow]
      ring

private theorem sum_cross_le {c L A B : ℝ} {k : ℕ} {a b : ℕ → ℝ}
    (leftNonneg : ∀ i ≤ k, 0 ≤ a i) (rightNonneg : ∀ i ≤ k, 0 ≤ b i)
    (left : ∀ i ≤ k, a i ≤ A * F c L i) (right : ∀ i ≤ k, b i ≤ B * F c L i) :
    (∑ i ∈ Finset.range (k+1), a i * b (k-i)) ≤ (A*B) * F (2*c) L k := by
  rw [← sum_split_products c L k, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := by simpa using hi
  have hright := right (k-i) (Nat.sub_le k i)
  calc
    _ ≤ (A * F c L i) * (B * F c L (k-i)) :=
      mul_le_mul (left i hik) hright (rightNonneg (k-i) (Nat.sub_le k i))
        ((leftNonneg i hik).trans (left i hik))
    _ = _ := by ring

private theorem unit_le_F (c L : ℝ) (i : ℕ) (cap : (i : ℝ) ≤ c*L) : 1 ≤ F c L i := by
  have factorial : (i.factorial : ℝ) ≤ (i : ℝ)^i := by exact_mod_cast Nat.factorial_le_pow i
  unfold F
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < i.factorial)).2 (by
    simpa only [one_mul] using factorial.trans (pow_le_pow_left₀ (by positivity) cap i))

private theorem sum_split_addends_le (c L : ℝ) (k : ℕ) (cap : (k : ℝ) ≤ c*L) :
    (∑ i ∈ Finset.range (k+1), (F c L i + F c L (k-i))) ≤ 2 * F (2*c) L k := by
  rw [← sum_split_products c L k, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := by simpa using hi
  have left := unit_le_F c L i ((by exact_mod_cast hik : (i : ℝ) ≤ k).trans cap)
  have right := unit_le_F c L (k-i) ((by exact_mod_cast Nat.sub_le k i : ((k-i : ℕ) : ℝ) ≤ k).trans cap)
  have l := le_mul_of_one_le_right (zero_le_one.trans left) right
  have r := le_mul_of_one_le_left (zero_le_one.trans right) left
  simpa only [two_mul] using add_le_add l r

private theorem build_slice_quota {B T : ℕ} {charge : ℝ} (hB : 0 < B) (hT : (T : ℝ) ≤ (B : ℝ)*charge) :
    T ≤ B*(T/B+1) ∧ ((T/B+1 : ℕ) : ℝ) ≤ charge+1 := by
  have modlt := Nat.mod_lt T hB
  have split := Nat.mod_add_div T B
  have times : B*(T/B) + B = B*(T/B+1) := by rw [Nat.mul_succ]
  have hcount : B*(T/B) ≤ T := by omega
  have hreal : (B : ℝ)*((T/B : ℕ) : ℝ) ≤ T := by exact_mod_cast hcount
  have pos : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨by omega, ?_⟩
  simp only [Nat.cast_add, Nat.cast_one]
  exact add_le_add (le_of_mul_le_mul_left (hreal.trans hT) pos) le_rfl

end DynApproxIdx.Main.PairedResources

namespace DynApproxIdx.Main.PairedResources

private theorem split_charge_le {c L A B unit : ℝ} {k : ℕ} {side copies : ℕ → ℝ}
    (cap : (k : ℝ) ≤ c*L) (hA : 0 ≤ A) (hunit : 0 ≤ unit)
    (hs : ∀ i ≤ k, side i ≤ A * F c L i)
    (hn : ∀ i ≤ k, 0 ≤ copies i) (hb : ∀ i ≤ k, copies i ≤ B * F c L i) :
    splitCharge side copies unit k ≤ (2*A + unit*B^2) * F (2*c) L k := by
  have sideTotal : (∑ i ∈ Finset.range (k+1), (side i + side (k-i))) ≤
      (2*A) * F (2*c) L k := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), A * (F c L i + F c L (k-i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have h : i ≤ k := by simpa using hi
        rw [mul_add]
        exact add_le_add (hs i h) (hs (k-i) (Nat.sub_le k i))
      _ ≤ (2*A) * F (2*c) L k := by
        rw [← Finset.mul_sum]
        calc
          _ ≤ A * (2 * F (2*c) L k) := mul_le_mul_of_nonneg_left (sum_split_addends_le c L k cap) hA
          _ = _ := by ring
  have pairs := sum_cross_le (c:=c) (L:=L) (A:=B) (B:=B) hn hn hb hb
  rw [splitCharge, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    _ ≤ 2*A * F (2*c) L k + unit * ((B*B) * F (2*c) L k) :=
      add_le_add sideTotal (mul_le_mul_of_nonneg_left pairs hunit)
    _ = _ := by ring

private theorem delete_charge_le {c L B : ℝ} {k : ℕ} {data : StaticProfile}
    (hunit : 0 ≤ data.erasePoint) (hn : ∀ i ≤ k, 0 ≤ data.copies i)
    (hb : ∀ i ≤ k, data.copies i ≤ B * F c L i) :
    deleteCharge data k ≤ data.erasePoint * B^2 * F (2*c) L k := by
  rw [deleteCharge, ← Finset.mul_sum]
  calc
    _ ≤ data.erasePoint * ((B*B) * F (2*c) L k) :=
      mul_le_mul_of_nonneg_left (sum_cross_le hn hn hb hb) hunit
    _ = _ := by ring

private theorem uniform_static_charges {c L U : ℝ} {k : ℕ} (data : StaticProfile)
    (cap : (k : ℝ) ≤ c*L) (hU : 1 ≤ U)
    (hbuild : ∀ i ≤ k, data.build i ≤ U * F c L i)
    (hstorage : ∀ i ≤ k, data.storage i ≤ U * F c L i)
    (hquery : ∀ i ≤ k, data.query i ≤ U * F c L i)
    (copiesNonneg : ∀ i ≤ k, 0 ≤ data.copies i)
    (rangesNonneg : ∀ i ≤ k, 0 ≤ data.ranges i)
    (hcopies : ∀ i ≤ k, data.copies i ≤ U * F c L i)
    (hranges : ∀ i ≤ k, data.ranges i ≤ U * F c L i)
    (pointBuild : 0 ≤ data.buildPoint ∧ data.buildPoint ≤ U)
    (pointSpace : 0 ≤ data.storePoint ∧ data.storePoint ≤ U)
    (pointDelete : 0 ≤ data.erasePoint ∧ data.erasePoint ≤ U)
    (rectangle : 0 ≤ data.testRectangle ∧ data.testRectangle ≤ U) :
    buildCharge data k ≤ 3*U^3 * F (2*c) L k ∧
    spaceCharge data k ≤ 3*U^3 * F (2*c) L k ∧
    deleteCharge data k ≤ U^3 * F (2*c) L k ∧
    queryCharge data k ≤ 3*U^3 * F (2*c) L k := by
  have hU₀ := zero_le_one.trans hU
  have f₁ : 1 ≤ F (2*c) L k := unit_le_F _ _ _ (by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith)
  have f₀ := zero_le_one.trans f₁
  have bound {unit : ℝ} (hu : unit ≤ U) : (2*U+unit*U^2)*F (2*c) L k ≤ 3*U^3*F (2*c) L k := by
    have u₃ : U ≤ U^3 := le_self_pow₀ hU (by decide)
    have û := mul_le_mul_of_nonneg_right hu (sq_nonneg U)
    exact mul_le_mul_of_nonneg_right (by nlinarith) f₀
  have deleteBound : data.erasePoint*U^2 * F (2*c) L k ≤ U^3 * F (2*c) L k := by
    have h := mul_le_mul_of_nonneg_right pointDelete.2 (sq_nonneg U)
    exact mul_le_mul_of_nonneg_right (by nlinarith) f₀
  exact ⟨(split_charge_le cap hU₀ pointBuild.1 hbuild copiesNonneg hcopies).trans (bound pointBuild.2),
    (split_charge_le cap hU₀ pointSpace.1 hstorage copiesNonneg hcopies).trans (bound pointSpace.2),
    (delete_charge_le pointDelete.1 copiesNonneg hcopies).trans deleteBound,
    (split_charge_le cap hU₀ rectangle.1 hquery rangesNonneg hranges).trans (bound rectangle.2)⟩

private theorem level_geometric (d : ℕ) : (∑ j ∈ Finset.range d, blockLength j) + 1 = 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ, blockLength]
    omega

private theorem level_total_length {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ Finset.range (levels N), blockLength j) ≤ 2*N := by
  have bound := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hN.ne')
  calc
    _ ≤ (∑ j ∈ Finset.range (levels N), blockLength j)+1 := Nat.le_succ _
    _ = 2 ^ Nat.log 2 N * 2 := by simpa only [levels, pow_succ] using level_geometric (levels N)
    _ ≤ 2*N := by simpa only [Nat.mul_comm] using bound

private theorem levels_le {N : ℕ} (hN : 0 < N) : (levels N : ℝ) ≤ 2 * Real.logb 2 (max 2 N : ℝ) := by
  have y : (2 : ℝ)^(Nat.log 2 N) ≤ (max 2 N : ℝ) := by
    exact_mod_cast ((Nat.pow_log_le_self 2 hN.ne').trans (le_max_right 2 N))
  have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0 < (2 : ℝ)^(Nat.log 2 N)) y
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  have one : (1 : ℝ) ≤ Real.logb 2 (max 2 N : ℝ) := by
    rw [← Real.logb_self_eq_one (b:=2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)
  unfold levels
  push_cast
  linarith

private theorem total_space_le {N : ℕ} {coefficient : ℝ} {completed : ℕ → Finset ℕ}
    {used : ℕ → ℕ → ℝ} {pending : ℕ → ℝ}
    (hN : 0 < N) (hC : 0 ≤ coefficient) (count : ∀ j < levels N, (completed j).card ≤ 5)
    (each : ∀ j < levels N, ∀ b ∈ completed j, used j b ≤ (blockLength j : ℝ)*coefficient)
    (unfinished : ∀ j < levels N, pending j ≤ (blockLength j : ℝ)*coefficient) :
    (∑ j ∈ Finset.range (levels N), ((∑ b ∈ completed j, used j b) + pending j)) ≤
      12*(N : ℝ)*coefficient := by
  calc
    _ ≤ ∑ j ∈ Finset.range (levels N), 6 * ((blockLength j : ℝ)*coefficient) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have completedBound : (∑ b ∈ completed j, used j b) ≤ 5*((blockLength j : ℝ)*coefficient) := by
        calc
          _ ≤ ∑ _b ∈ completed j, (blockLength j : ℝ)*coefficient := Finset.sum_le_sum (each j hj')
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast count j hj') (by positivity)
      exact (add_le_add completedBound (unfinished j hj')).trans_eq (by ring)
    _ = 6 * (↑(∑ j ∈ Finset.range (levels N), blockLength j) : ℝ)*coefficient := by
      simp only [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      have h : (↑(∑ j ∈ Finset.range (levels N), blockLength j) : ℝ) ≤ 2*(N : ℝ) := by
        exact_mod_cast level_total_length hN
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 6)) hC).trans_eq
        (by ring)

private theorem update_work_le {N : ℕ} {build erase book : ℝ} {ticks : ℕ → ℕ}
    (staticBuild : ∀ j < levels N, (ticks j : ℝ) ≤ (blockLength j : ℝ)*build) :
    (∑ j ∈ Finset.range (levels N), (((ticks j / blockLength j + 1 : ℕ) : ℝ) + erase + book)) ≤
       (levels N : ℝ)*(build+1+erase+book) ∧
    (∑ _j ∈ Finset.range (levels N), (erase+book)) ≤ (levels N : ℝ)*(erase+book) := by
  constructor
  · calc
      _ ≤ ∑ _j ∈ Finset.range (levels N), (build+1+erase+book) := by
        apply Finset.sum_le_sum
        intro j hj
        have pos : 0 < blockLength j := by unfold blockLength; positivity
        have h := (build_slice_quota pos (staticBuild j (Finset.mem_range.mp hj))).2
        exact add_le_add (add_le_add h le_rfl) le_rfl
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem query_work_le {N k homes : ℕ} {edit : Bool} {setup emit ingress : ℝ}
    {work : ℕ → ℝ} {hits : ℕ → ℕ}
    (setupNonneg : 0 ≤ setup) (nhomes : homes ≤ 5*levels N+1)
    (each : ∀ b < homes, work b ≤ setup + emit * ((k+1)*duplicates edit k : ℕ) * hits b) :
    ingress + (∑ b ∈ Finset.range homes, work b) ≤
      ingress + (5*(levels N : ℝ)+1)*setup +
        emit * ((k+1)*duplicates edit k : ℕ) * (∑ b ∈ Finset.range homes, hits b : ℕ) := by
  have hh : (homes : ℝ) ≤ 5*(levels N : ℝ)+1 := by exact_mod_cast nhomes
  have each' : (∑ b ∈ Finset.range homes, work b) ≤ homes*setup +
      emit * ((k+1)*duplicates edit k : ℕ) * (∑ b ∈ Finset.range homes, hits b : ℕ) := by
    calc
      _ ≤ ∑ b ∈ Finset.range homes, (setup + emit * ((k+1)*duplicates edit k : ℕ) * hits b) :=
        Finset.sum_le_sum fun b hb => each b (Finset.mem_range.mp hb)
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_right hh setupNonneg]

private theorem normalized_updates {N k : ℕ} {c U book : ℝ} {ticks : ℕ → ℕ} {data : StaticProfile}
    (hN : 0 < N) (hU : 1 ≤ U)
    (cap : (k : ℝ) ≤ c * Real.logb 2 (max 2 N : ℝ))
    (hbuild : buildCharge data k ≤ 3*U^3 * F (2*c) (Real.logb 2 (max 2 N : ℝ)) k)
    (hdelete : deleteCharge data k ≤ U^3 * F (2*c) (Real.logb 2 (max 2 N : ℝ)) k)
    (hbook : book ≤ U^3 * F (2*c) (Real.logb 2 (max 2 N : ℝ)) k)
    (build : ∀ j < levels N, (ticks j : ℝ) ≤ (blockLength j : ℝ)*buildCharge data k) :
    let L := Real.logb 2 (max 2 N : ℝ)
    let F' := F (2*c) L k
    (∑ j ∈ Finset.range (levels N), (((ticks j / blockLength j + 1 : ℕ) : ℝ) + deleteCharge data k + book)) ≤
      12*L*U^3*F' ∧
    (∑ _j ∈ Finset.range (levels N), (deleteCharge data k+book)) ≤ 4*L*U^3*F' := by
  dsimp only
  set L := Real.logb 2 (max 2 N : ℝ)
  set G := F (2*c) L k
  have hf : 1 ≤ G := unit_le_F _ _ _ (by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith)
  have hu : 1 ≤ U^3 := one_le_pow₀ hU
  have h1 : 1 ≤ U^3*G := by
    exact le_trans hu (le_mul_of_one_le_right (zero_le_one.trans hu) hf)
  have hD : (levels N : ℝ) ≤ 2*L := levels_le hN
  obtain ⟨ins, del⟩ := update_work_le build (erase:=deleteCharge data k) (book:=book)
  constructor
  · calc
      _ ≤ (levels N : ℝ)*(buildCharge data k+1+deleteCharge data k+book) := ins
      _ ≤ (levels N : ℝ)*(6*U^3*G) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2*L*(6*U^3*G) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (levels N : ℝ)*(deleteCharge data k+book) := del
      _ ≤ (levels N : ℝ)*(2*U^3*G) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2*L*(2*U^3*G) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring

private theorem normalized_space {N k : ℕ} {c U : ℝ} {data : StaticProfile}
    {completed : ℕ → Finset ℕ} {used : ℕ → ℕ → ℝ} {pending : ℕ → ℝ}
    (hN : 0 < N) (hU : 1 ≤ U)
    (cap : (k : ℝ) ≤ c * Real.logb 2 (max 2 N : ℝ))
    (hspace : spaceCharge data k ≤ 3*U^3 * F (2*c) (Real.logb 2 (max 2 N : ℝ)) k)
    (count : ∀ j < levels N, (completed j).card ≤ 5)
    (each : ∀ j < levels N, ∀ b ∈ completed j, used j b ≤ (blockLength j : ℝ)*spaceCharge data k)
    (unfinished : ∀ j < levels N, pending j ≤ (blockLength j : ℝ)*spaceCharge data k) :
    (∑ j ∈ Finset.range (levels N), ((∑ b ∈ completed j, used j b) + pending j)) ≤
      36*(N : ℝ)*U^3*F (2*c) (Real.logb 2 (max 2 N : ℝ)) k := by
  set L := Real.logb 2 (max 2 N : ℝ)
  set G := F (2*c) L k
  have hf : 1 ≤ G := unit_le_F _ _ _ (by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith)
  have peak := total_space_le (coefficient:=3*U^3*G) hN (by positivity) count
    (fun j hj b hb => (each j hj b hb).trans (mul_le_mul_of_nonneg_left hspace (by positivity)))
    (fun j hj => (unfinished j hj).trans (mul_le_mul_of_nonneg_left hspace (by positivity)))
  exact peak.trans_eq (by ring)

private theorem normalized_query {N k homes : ℕ} {c U emit ingress : ℝ} {edit : Bool} {data : StaticProfile}
    {work : ℕ → ℝ} {hits : ℕ → ℕ}
    (hN : 0 < N) (hU : 1 ≤ U) (cap : (k : ℝ) ≤ c * Real.logb 2 (max 2 N : ℝ))
    (hsetup : queryCharge data k ≤ 3*U^3 * F (2*c) (Real.logb 2 (max 2 N : ℝ)) k)
    (nhomes : homes ≤ 5*levels N+1)
    (each : ∀ b < homes, work b ≤ queryCharge data k + emit * ((k+1)*duplicates edit k : ℕ) * hits b) :
    let L := Real.logb 2 (max 2 N : ℝ)
    ingress + (∑ b ∈ Finset.range homes, work b) ≤
      ingress + 33*L*U^3*F (2*c) L k +
        emit * ((k+1)*duplicates edit k : ℕ) * (∑ b ∈ Finset.range homes, hits b : ℕ) := by
  dsimp only
  set L := Real.logb 2 (max 2 N : ℝ)
  set G := F (2*c) L k
  have hf : 1 ≤ G := unit_le_F _ _ _ (by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith)
  have L₁ : 1 ≤ L := by
    have hmax : (2 : ℝ) ≤ max (2 : ℝ) (N : ℝ) := le_max_left _ _
    change 1 ≤ Real.logb 2 (max 2 N : ℝ)
    rw [← Real.logb_self_eq_one (b:=2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hmax
  have charge := query_work_le (ingress:=ingress) (setup:=3*U^3*G) (emit:=emit) (by positivity) nhomes
      (fun b hb => (each b hb).trans (add_le_add hsetup le_rfl))
  have hD : (levels N : ℝ) ≤ 2*L := levels_le hN
  have hterm : (5*(levels N : ℝ)+1)*(3*U^3*G) ≤ 33*L*U^3*G := by
    calc
      _ ≤ (11*L)*(3*U^3*G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  exact charge.trans (add_le_add (add_le_add le_rfl hterm) le_rfl)

end DynApproxIdx.Main.PairedResources

open DynApproxIdx.Main.PairedResources

theorem solution
    {N k homes : ℕ} {c L U book emit ingress : ℝ} {edit : Bool}
    (data : StaticProfile)
    (completed : ℕ → Finset ℕ) (used : ℕ → ℕ → ℝ) (pending : ℕ → ℝ)
    (ticks : ℕ → ℕ) (work : ℕ → ℝ) (hits reported : ℕ → ℕ)
    (hN : 0 < N) (hL : L = Real.logb 2 (max 2 N : ℝ)) (hU : 1 ≤ U)
    (cap : (k : ℝ) ≤ c*L)
    (staticBuild : ∀ i ≤ k, data.build i ≤ U*F c L i)
    (staticSpace : ∀ i ≤ k, data.storage i ≤ U*F c L i)
    (staticQuery : ∀ i ≤ k, data.query i ≤ U*F c L i)
    (copiesNonneg : ∀ i ≤ k, 0 ≤ data.copies i)
    (rangesNonneg : ∀ i ≤ k, 0 ≤ data.ranges i)
    (copies : ∀ i ≤ k, data.copies i ≤ U*F c L i)
    (ranges : ∀ i ≤ k, data.ranges i ≤ U*F c L i)
    (pointBuild : 0 ≤ data.buildPoint ∧ data.buildPoint ≤ U)
    (pointSpace : 0 ≤ data.storePoint ∧ data.storePoint ≤ U)
    (pointDelete : 0 ≤ data.erasePoint ∧ data.erasePoint ≤ U)
    (rectangle : 0 ≤ data.testRectangle ∧ data.testRectangle ≤ U)
    (count : ∀ j < levels N, (completed j).card ≤ 5)
    (stored : ∀ j < levels N, ∀ b ∈ completed j, used j b ≤ (blockLength j : ℝ)*spaceCharge data k)
    (unfinished : ∀ j < levels N, pending j ≤ (blockLength j : ℝ)*spaceCharge data k)
    (build : ∀ j < levels N, (ticks j : ℝ) ≤ (blockLength j : ℝ)*buildCharge data k)
    (bookkeeping : book ≤ U)
    (emitNonneg : 0 ≤ emit) (nhomes : homes ≤ 5*levels N+1)
    (multiplicity : ∀ b < homes, reported b ≤ (k+1)*duplicates edit k*hits b)
    (query : ∀ b < homes, work b ≤ queryCharge data k + emit*reported b) :
    let G := F (2*c) L k
    buildCharge data k ≤ 3*U^3*G ∧ spaceCharge data k ≤ 3*U^3*G ∧
      deleteCharge data k ≤ U^3*G ∧ queryCharge data k ≤ 3*U^3*G ∧
      (∑ j ∈ Finset.range (levels N), ((∑ b ∈ completed j, used j b) + pending j)) ≤ 36*(N : ℝ)*U^3*G ∧
      (∑ j ∈ Finset.range (levels N), (((ticks j / blockLength j + 1 : ℕ) : ℝ) + deleteCharge data k + book)) ≤
        12*L*U^3*G ∧
      (∑ _j ∈ Finset.range (levels N), (deleteCharge data k+book)) ≤ 4*L*U^3*G ∧
      ingress + (∑ b ∈ Finset.range homes, work b) ≤
        ingress + 33*L*U^3*G + emit*((k+1)*duplicates edit k : ℕ)*(∑ b ∈ Finset.range homes, hits b : ℕ) := by
  dsimp only
  obtain ⟨buildBound, spaceBound, deleteBound, queryBound⟩ := uniform_static_charges data cap hU
    staticBuild staticSpace staticQuery copiesNonneg rangesNonneg copies ranges pointBuild pointSpace pointDelete rectangle
  have f₁ : 1 ≤ F (2*c) L k := unit_le_F _ _ _ (by
    have hk : (0 : ℝ) ≤ k := by positivity
    linarith)
  have u₃ : U ≤ U^3 := le_self_pow₀ hU (by decide)
  have bookBound : book ≤ U^3*F (2*c) L k := bookkeeping.trans <| u₃.trans <|
    le_mul_of_one_le_right (zero_le_one.trans (hU.trans u₃)) f₁
  have queryByHits (b : ℕ) (hb : b < homes) :
      work b ≤ queryCharge data k + emit*((k+1)*duplicates edit k : ℕ)*hits b := by
    have hb' : (reported b : ℝ) ≤ ((k+1)*duplicates edit k : ℕ)*(hits b : ℝ) := by
      exact_mod_cast multiplicity b hb
    exact (query b hb).trans <| add_le_add le_rfl <| by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb' emitNonneg
  subst L
  obtain ⟨insertion, deletion⟩ := normalized_updates hN hU cap buildBound deleteBound bookBound build
  exact ⟨buildBound, spaceBound, deleteBound, queryBound,
    normalized_space hN hU cap spaceBound count stored unfinished, insertion, deletion,
    normalized_query hN hU cap queryBound nhomes queryByHits⟩
