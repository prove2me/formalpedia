-- Prove2me | solution 1 for GRH.fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:21:19.017804+00:00
-- url     : https://prove2.me/submissions/4d395c62-aa07-4323-8649-91d08d2e30eb

import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
import Definitions.hex_74.hex_43.Def_GRH_FactorialMoebius
import Theorems.hex_2c.hex_9e.Thm_GRH_summed_abel_bound_for_all_finite_dyadic_binomial_moments
import Theorems.hex_5d.hex_f7.Thm_GRH_unconditional_short_shift_band_for_the_moebius_correlation_energy
import Theorems.hex_db.hex_ca.Thm_GRH_fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests
import Theorems.hex_04.hex_e8.Thm_GRH_centered_moebius_at_modulus_iff_dirichlet_zero_free
import Theorems.hex_5a.hex_cd.Thm_GRH_one_sided_moebius_square_cutoffs_iff_all_cutoffs
import Theorems.hex_d5.hex_ab.Thm_GRH_reduced_moebius_principal_bounds_of_dirichlet_prefixes
import Theorems.hex_46.hex_54.Thm_moebius_summatory_rpow_bound_of_riemannHypothesis
import Theorems.hex_17.hex_c4.Thm_moebius_dirichlet_partialSum_tendsto_of_moebius_bound
import Theorems.hex_df.hex_e1.Thm_OAI_ShortDraftMellin_dirichlet_exp_zero_free_of_power_bound_only
import Theorems.hex_26.hex_9b.Thm_OAI_ShortDraftMellin_principal_dirichlet_exp_zero_free_of_power_bound_only
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


open Finset Filter Topology GRH.BinomialMoebius GRH.OneSidedMoebius GRH.FactorialMoebius GRH.MoebiusCorrelation

/- The fixed-modulus raw-prefix argument is from the accepted finite-binomial equivalence,
https://prove2.me/submissions/6fe5b0a8-6533-4295-8dab-c7919b558972 . -/
private theorem classNorm {q : ℕ} (a : ZMod q) (n : ℕ) :
    ‖∑ k ∈ range (n+1), classCoeff a k‖ = |residue a n| := by
  have h : (∑ k ∈ range (n+1), classCoeff a k) = ((residue a n:ℝ):ℂ) := by
    unfold residue
    push_cast
    apply sum_congr rfl
    intro k _
    by_cases e : (k:ZMod q)=a <;> simp [classCoeff,e]
  rw [h,Complex.norm_real,Real.norm_eq_abs]

private noncomputable def units (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).filter IsUnit

/- The conversion from upper bounds to two-sided residue bounds uses the principal
mass argument in the accepted proof of
https://prove2.me/theorems/735514d1-0005-5a34-92cf-cf4af71a4b43 . -/
private theorem classPower (q : ℕ) [NeZero q] (h : centered q) (σ : ℝ)
    (hl : 1/2 < σ) (hr : σ < 1) (a : ZMod q) (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖∑ k ∈ range m, classCoeff a k‖ ≤ B*(m:ℝ)^σ := by
  classical
  have loc := GRH.centered_moebius_at_modulus_iff_dirichlet_zero_free q
  have up := loc.1.mp h
  have rh := loc.2.2 (loc.2.1.mp up)
  obtain ⟨L,hL⟩ := moebius_dirichlet_partialSum_tendsto_of_moebius_bound σ hl
    (moebius_summatory_rpow_bound_of_riemannHypothesis rh)
  let f := fun n : ℕ => (ArithmeticFunction.moebius n:ℝ)*(n:ℝ)^(-σ)
  obtain ⟨T,hT⟩ := (Metric.isBounded_range_of_tendsto _ hL.abs).bddAbove
  have hp (n : ℕ) : |∑ k ∈ range n, f k| ≤ max 0 T := by
    cases n with
    | zero => simp
    | succ n =>
      have he : range (n+1)=insert 0 (Icc 1 n) := by ext k;simp;omega
      rw [he,sum_insert (by simp),show f 0=0 by simp [f],zero_add]
      exact (hT ⟨n,rfl⟩).trans (le_max_right ..)
  obtain ⟨K,hK,_,total⟩ := GRH.reduced_moebius_principal_bounds_of_dirichlet_prefixes q σ (max 0 T) hl hr (le_max_left ..) hp
  have hall (b : ZMod q) : ∃ C : ℝ, 0 ≤ C ∧ (IsUnit b → ∀ n : ℕ, residue b n ≤ C*((n:ℝ)+1)^σ) := by
    by_cases hb : IsUnit b
    · obtain ⟨C,hC,H⟩ := (GRH.one_sided_moebius_square_cutoffs_iff_all_cutoffs b σ hl.le).1 (up σ hl hr b hb)
      exact ⟨C,hC,fun _ => H⟩
    · exact ⟨0,le_rfl,fun f => (hb f).elim⟩
  choose C hC H using hall
  let D := ∑ b ∈ units q, C b
  have hD : 0 ≤ D := sum_nonneg fun b _ => hC b
  refine ⟨C a+D+3*K,by linarith only [hC a,hD,hK],?_⟩
  intro m
  cases m with
  | zero => simp [show σ ≠ 0 by linarith]
  | succ n =>
    rw [classNorm,Nat.cast_succ]
    let X := ((n:ℝ)+1)^σ
    have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
    have incl : a ∈ units q := mem_filter.mpr ⟨mem_univ _,ha⟩
    have mass : (∑ b ∈ units q, residue b n) =
        ∑ k ∈ range (n+1), if IsUnit (k:ZMod q) then (ArithmeticFunction.moebius k:ℝ) else 0 := by
      unfold residue
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      by_cases hk : IsUnit (k:ZMod q)
      · rw [if_pos hk,sum_eq_single (k:ZMod q)]
        · simp
        · intro b _ hb;exact if_neg (Ne.symm hb)
        · intro hh;exact (hh (mem_filter.mpr ⟨mem_univ _,hk⟩)).elim
      · rw [if_neg hk]
        apply sum_eq_zero
        intro b hb
        apply if_neg
        intro e
        exact hk (e ▸ (mem_filter.mp hb).2)
    have others : (∑ b ∈ (units q).erase a, residue b n) ≤ D*X := by
      calc
        _ ≤ ∑ b ∈ (units q).erase a, C b*X :=
          sum_le_sum (fun b hb => H b (mem_filter.mp (mem_of_mem_erase hb)).2 n)
        _ = (∑ b ∈ (units q).erase a, C b)*X := (sum_mul ..).symm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hX
          dsimp only [D]
          rw [←sum_erase_add (units q) C incl]
          exact le_add_of_nonneg_right (hC a)
    have parts := sum_erase_add (units q) (fun b => residue b n) incl
    rw [mass] at parts
    have low : -(3*K*X) ≤ _ := (abs_le.mp (total n)).1
    have top : residue a n ≤ C a*X := H a ha n
    change |residue a n| ≤ (C a+D+3*K)*X
    apply abs_le.mpr
    constructor <;> nlinarith only [low,parts,others,top,mul_nonneg (hC a) hX,mul_nonneg hD hX,mul_nonneg hK hX]

private theorem allMomentsOfPower {q : ℕ} (a : ZMod q) (σ : ℝ) (hl : 0 ≤ σ) (hr : σ ≤ 1)
    (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖∑ k ∈ range m, classCoeff a k‖ ≤ B*(m:ℝ)^σ) :
    ∃ C : ℝ, 0≤C ∧ ∀ j L : ℕ, (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) ≤ C*(scale j:ℝ)^σ := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨40*B,by positivity,?_⟩
  intro j L
  let D : ℝ := scale j
  have hD : 0 < D := by dsimp [D,scale];positivity
  let A := B*D^σ
  have hA : 0 ≤ A := mul_nonneg hB (Real.rpow_nonneg hD.le _)
  have envelope (m : ℕ) : ‖∑ n ∈ range m, classCoeff a n‖ ≤ A+(A/D)*m := by
    let t := (m:ℝ)/D
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hD.le
    have hsmall : t^σ ≤ 1+t := by
      by_cases h1 : t ≤ 1
      · linarith only [Real.rpow_le_one ht h1 hl,ht]
      · have e := (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hr).trans_eq (Real.rpow_one t)
        linarith
    have he : (m:ℝ)=D*t := by dsimp only [t];field_simp
    calc
      _ ≤ B*(m:ℝ)^σ := h m
      _ = A*t^σ := by rw [he,Real.mul_rpow hD.le ht];dsimp only [A];ring
      _ ≤ A*(1+t) := mul_le_mul_of_nonneg_left hsmall hA
      _ = _ := by dsimp only [t];ring
  have ht := GRH.summed_abel_bound_for_all_finite_dyadic_binomial_moments (classCoeff a) j (length j) L A (A/D)
    hA (div_nonneg hA hD.le) (fun m _ => envelope m)
  change (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) ≤ 8*A+32*D*(A/D) at ht
  refine ht.trans_eq ?_
  change 8*A+32*D*(A/D) = (40*B)*D^σ
  dsimp only [A]
  field_simp
  ring

private theorem scalePositive (j : ℕ) : 0<(scale j:ℝ) := by unfold scale;positivity

private theorem squaredScale (j : ℕ) (σ : ℝ) : ((scale j:ℝ)^σ)^2=(scale j:ℝ)^(2*σ) := by
  rw [←Real.rpow_mul_natCast (scalePositive j).le]
  norm_num
  rw [mul_comm]

private theorem gapCost (j : ℕ) (σ : ℝ) (hσ : 1/2≤σ) :
    4*(scale j:ℝ)*(2*(bandWidth j σ:ℝ)+1) ≤ 12*(scale j:ℝ)^(2*σ) := by
  let D : ℝ := scale j
  have hd : 0<D := scalePositive j
  have hd1 : 1≤D := by change (1:ℝ)≤((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have h : (bandWidth j σ:ℝ) ≤ D^(2*σ-1) := Nat.floor_le (Real.rpow_nonneg hd.le _)
  have mul : D*D^(2*σ-1)=D^(2*σ) := by rw [Real.rpow_sub hd,Real.rpow_one];field_simp
  have base : D≤D^(2*σ) := (Real.rpow_one D).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
  change 4*D*(2*(bandWidth j σ:ℝ)+1) ≤ 12*D^(2*σ)
  nlinarith only [base,mul,mul_le_mul_of_nonneg_left h hd.le]

private theorem forward (q : ℕ) [NeZero q] (h : centered q) (σ : ℝ) (hl : 1/2<σ) (hr : σ<1) :
    correlationBound q σ := by
  classical
  have each (a : ZMod q) : ∃ B : ℝ, 0≤B ∧ (IsUnit a → ∀ j L : ℕ,
      (∑ k ∈ range L, ‖moment (classCoeff a) j k‖) ≤ B*(scale j:ℝ)^σ) := by
    by_cases ha : IsUnit a
    · obtain ⟨B,hB,H⟩ := allMomentsOfPower a σ (by linarith) hr.le (classPower q h σ hl hr a ha)
      exact ⟨B,hB,fun _ => H⟩
    · exact ⟨0,le_rfl,fun h => (ha h).elim⟩
  choose B hB HB using each
  let C := ∑ a ∈ unitClasses q, (B a)^2
  have hC : 0≤C := sum_nonneg (fun a _ => sq_nonneg _)
  refine ⟨C+12,by linarith,?_⟩
  intro j
  let D : ℝ := scale j
  have band := GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy q j (bandWidth j σ)
  have e := band.1 (fun a => B a*D^σ) (fun a ha => HB a (mem_filter.mp ha).2 j _)
  have id : (∑ a ∈ unitClasses q, (B a*D^σ)^2)=C*D^(2*σ) := by
    dsimp only [D,C];simp_rw [mul_pow,squaredScale];rw [sum_mul]
  rw [id] at e
  have cost := gapCost j σ hl.le
  have low := (abs_le.mp band.2.2.1).1
  change 4*D*(2*(bandWidth j σ:ℝ)+1) ≤ 12*D^(2*σ) at cost
  change -(4*D*(2*(bandWidth j σ:ℝ)+1)) ≤ _ at low
  change far q j (bandWidth j σ) ≤ (C+12)*D^(2*σ)
  linarith only [e,cost,low]

private theorem tests (q : ℕ) [NeZero q] (σ : ℝ) (hl : 1/2<σ) (h : correlationBound q σ)
    (a : ZMod q) (ha : IsUnit a) : classTests a σ := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨Real.sqrt (C+12),Real.sqrt_nonneg _,?_⟩
  intro j k hk
  have hM : lowOrders j σ ≤ j := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg (show 0≤σ by linarith) (Nat.cast_nonneg j : (0:ℝ)≤j)])
  have size : j+1≤length j := Nat.le_mul_of_pos_left _ (show 0<2*scale j by unfold scale;positivity)
  have band := GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy q j (bandWidth j σ)
  have e := band.2.1 a ha k (by omega)
  have cost := gapCost j σ hl.le
  have upper := (abs_le.mp band.2.2.1).2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (scalePositive j).le _))).mp
  rw [mul_pow,Real.sq_sqrt (show 0≤C+12 by linarith),squaredScale]
  linarith only [e,cost,upper,H j]

private theorem localResults :
    (∀ (q : ℕ) [NeZero q],
      (centered q ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → correlationBound q σ) ∧
      (∀ σ : ℝ, 1/2<σ → correlationBound q σ → ∀ a : ZMod q, IsUnit a → classTests a σ)) ∧
    (RiemannHypothesis ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → correlationBound 1 σ) := by
  have old := GRH.fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests
  have iffQ (q : ℕ) [NeZero q] : centered q ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → correlationBound q σ := by
    refine ⟨forward q,?_⟩
    intro h
    exact (old.1 q).1.mpr (fun σ hl hr => tests q σ hl (h σ hl hr))
  refine ⟨fun q _ => ⟨iffQ q,tests q⟩,?_⟩
  constructor
  · intro rh
    apply (iffQ 1).mp
    apply (old.1 1).1.mpr
    intro σ hl hr a _
    rw [Subsingleton.elim a 0]
    exact old.2.mp rh σ hl hr
  · intro h
    apply old.2.mpr
    intro σ hl hr
    have hu : IsUnit (0:ZMod 1) := by rw [Subsingleton.elim (0:ZMod 1) 1];exact isUnit_one
    exact tests 1 σ hl (h σ hl hr) 0 hu

private theorem fixedCost (σ : ℝ) (hl : 1/2<σ) : ∃ T : ℝ, 0≤T ∧ ∀ j : ℕ,
    4*(scale j:ℝ)*(2*(fixedWidth j:ℝ)+1) ≤ T*(scale j:ℝ)^(2*σ) := by
  let δ := 2*σ-1
  have hp : 0<δ := by dsimp only [δ];linarith
  let F := (2:ℝ)^(1/(4*δ))
  have hf : 0<F := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨8*F+4,by positivity,?_⟩
  intro j
  let D : ℝ := scale j
  have hd : 0<D := scalePositive j
  have hd1 : 1≤D := by change (1:ℝ)≤((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have sj : (j.sqrt:ℝ)^2 ≤ j := by exact_mod_cast Nat.sqrt_le' j
  have id : (1/(4*δ))*δ=1/4 := by field_simp
  have ex : (j.sqrt:ℝ) ≤ 1/(4*δ)+(j:ℝ)*δ := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [sq_nonneg ((j.sqrt:ℝ)*δ-1/2),mul_le_mul_of_nonneg_right sj (sq_nonneg δ),id]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ex
  have dEq : D=(2:ℝ)^j := by dsimp only [D,scale];norm_cast
  rw [Real.rpow_add (by norm_num),Real.rpow_mul (by norm_num),Real.rpow_natCast,Real.rpow_natCast,←dEq] at h
  have fEq : (fixedWidth j:ℝ)=(2:ℝ)^j.sqrt := by unfold fixedWidth;norm_cast
  rw [←fEq] at h
  change (fixedWidth j:ℝ) ≤ F*D^δ at h
  have mul : D*D^δ=D^(2*σ) := by dsimp only [δ];rw [Real.rpow_sub hd,Real.rpow_one];field_simp
  have base : D ≤ D^(2*σ) := (Real.rpow_one D).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
  change 4*D*(2*(fixedWidth j:ℝ)+1) ≤ (8*F+4)*D^(2*σ)
  nlinarith only [base,mul_le_mul_of_nonneg_left h hd.le,congrArg (F*·) mul]

private theorem exchange (q : ℕ) [NeZero q] (σ : ℝ) (hl : 1/2<σ) :
    correlationBound q σ ↔ fixedBound q σ := by
  obtain ⟨T,hT,t⟩ := fixedCost σ hl
  constructor <;> rintro ⟨C,hC,H⟩ <;> refine ⟨C+T+12,by linarith,?_⟩ <;> intro j
  all_goals
    have a := abs_le.mp (GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy q j (bandWidth j σ)).2.2.1
    have b := abs_le.mp (GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy q j (fixedWidth j)).2.2.1
    linarith only [a.1,a.2,b.1,b.2,H j,t j,gapCost j σ hl.le]

private theorem cutoffEquiv (q : ℕ) [NeZero q] (σ : ℝ) :
    restrictedBound q σ ↔ fixedBound q σ := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨max C 32,le_trans hC (le_max_left ..),?_⟩
    intro j
    let D : ℝ := scale j
    let z := center j+radius j
    let H := fixedWidth j
    have hd : 0<D := scalePositive j
    have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
    have rate : 0≤D^(2*σ) := Real.rpow_nonneg hd.le _
    by_cases test : needsBound q j σ
    · exact (h j test).trans (mul_le_mul_of_nonneg_right (le_max_left ..) rate)
    · have conductor : D^(2-2*σ)*z^(q*H) ≤ q := le_of_not_gt test
      have point := (GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy q j H).2.2.2.2.1 σ conductor
      exact ((le_abs_self _).trans point).trans (mul_le_mul_of_nonneg_right (le_max_right ..) rate)
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun j _ => h j⟩

/- Divisibility and exponent selection follow the accepted factorial-modulus argument,
https://prove2.me/submissions/77ce0a64-b1ea-4ff4-a50a-9ed80d76f25c . -/
private theorem exponent_range (k : ℕ) : 1/2 < exponent k ∧ exponent k < 1 := by
  have lower : (0:ℝ) < 1/((k:ℝ)+3) := by positivity
  have upper : 1/((k:ℝ)+3) < (1/2:ℝ) := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+3)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  dsimp [exponent]
  constructor <;> linarith

private theorem choose_level (h : cofinalCorrelation) (q : ℕ) [NeZero q] (x : ℝ) (hx : 1/2 < x) :
    ∃ k : ℕ, q ∣ level k ∧ exponent k < x ∧ fixedBound (level k) (exponent k) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (1/(x-1/2))
  obtain ⟨k,hk,good⟩ := h (max q B)
  have hq : q ≤ k := (le_max_left ..).trans hk
  have hn : B ≤ k := (le_max_right ..).trans hk
  have hn' : (B:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn
  have h1 : 1/(x-1/2) < (k:ℝ)+3 := by linarith
  have h2 := (div_lt_iff₀ (sub_pos.mpr hx)).mp h1
  have h3 : 1/((k:ℝ)+3) < x-1/2 := (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h2)
  refine ⟨k,Nat.dvd_factorial (NeZero.pos q) (by omega),?_,(cutoffEquiv _ _).mp good⟩
  dsimp [exponent]; linarith

private theorem recoverAll (h : cofinalCorrelation) : GRH.OneSidedMoebius.centeredBound := by
  intro q inst
  have target := GRH.centered_moebius_at_modulus_iff_dirichlet_zero_free q
  apply target.1.mpr
  apply target.2.1.mpr
  intro χ s hs pole
  by_cases high : 1≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (not_and_or.mp pole) high
  have notOne : s≠1 := by intro e;simp [e] at high
  obtain ⟨k,divides,hθ,good⟩ := choose_level h q s.re hs
  obtain ⟨lo,hi⟩ := exponent_range k
  let η := DirichletCharacter.changeLevel divides χ
  have classes := tests (level k) (exponent k) lo ((exchange _ _ lo).mpr good)
  have smooth := (GRH.fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests.1 (level k)).2
    (exponent k) (by linarith) classes η
  have lifted : η.LFunction s≠0 := by
    by_cases p : η=1
    · rw [p] at smooth ⊢
      exact OAI.ShortDraftMellin.principal_dirichlet_exp_zero_free_of_power_bound_only (level k) (exponent k)
        (by linarith) hi smooth s hθ notOne
    · exact OAI.ShortDraftMellin.dirichlet_exp_zero_free_of_power_bound_only η p (exponent k)
        (by linarith) hi smooth s hθ
  change (DirichletCharacter.changeLevel divides χ).LFunction s≠0 at lifted
  rw [DirichletCharacter.LFunction_changeLevel divides χ (Or.inr notOne)] at lifted
  exact (mul_ne_zero_iff.mp lifted).1

theorem solution :
    (∀ (q : ℕ) [NeZero q],
      (centered q ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → correlationBound q σ) ∧
      (∀ σ : ℝ, 1/2<σ → (correlationBound q σ ↔ fixedBound q σ) ∧
        (correlationBound q σ → ∀ a : ZMod q, IsUnit a → classTests a σ) ∧ (restrictedBound q σ ↔ fixedBound q σ))) ∧
    (RiemannHypothesis ↔ ∀ σ : ℝ, 1/2<σ → σ<1 → fixedBound 1 σ) ∧
    (GRH.OneSidedMoebius.centeredBound ↔ cofinalCorrelation) := by
  refine ⟨fun q _ => ⟨(localResults.1 q).1,fun σ hl => ⟨exchange q σ hl,tests q σ hl,cutoffEquiv q σ⟩⟩,?_,?_,recoverAll⟩
  · exact localResults.2.trans ⟨fun h σ hl hr => (exchange 1 σ hl).mp (h σ hl hr),
      fun h σ hl hr => (exchange 1 σ hl).mpr (h σ hl hr)⟩
  · intro all b
    obtain ⟨lo,hi⟩ := exponent_range b
    exact ⟨b,le_rfl,(cutoffEquiv _ _).mpr ((exchange _ _ lo).mp (forward (level b) (all (level b)) _ lo hi))⟩
