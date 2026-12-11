-- Prove2me | solution 1 for MFHeisGibbs.zero_temperature_relaxation_estimates
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:20:05.14598+00:00
-- url     : https://prove2.me/submissions/14aee144-b300-4f56-8e83-9500005b03bf

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_0a.hex_73.Thm_LindbladTolerant_Testing_Aux_lindblad_evolution_channel
import Theorems.hex_7f.hex_df.Thm_PrettyGoodCriterion_lemma_31
import Theorems.hex_d3.hex_76.Thm_MFHeisGibbs_zero_temperature_ground_heat
noncomputable section
set_option maxHeartbeats 2400000
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])
private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]
theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num
end DaviesMissionPort
end
section
namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
local notation "BitObs[" n "]" => Op n
noncomputable abbrev siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) := spinAt i a
noncomputable def collectiveSpin (n : ℕ) (a : Fin 3) := ∑ i : Fin n, siteSpin a i
noncomputable def totalSpinSquared (n : ℕ) := ∑ a : Fin 3, collectiveSpin n a ^ 2
theorem collectiveSpin_eq (n : ℕ) (a : Fin 3) : collectiveSpin n a = Stot n a := by
  simp only [collectiveSpin, siteSpin, spinAt_eq_half, ← Finset.smul_sum, Stot]
theorem totalSpinSquared_eq (n : ℕ) : totalSpinSquared n = S2tot n := by
  simp only [totalSpinSquared, collectiveSpin_eq, S2tot, pow_two]
theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := DaviesPort.siteOp_commute hij _ _
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := localSpin_sq i a
theorem site_casimir {n : ℕ} (i : Fin n) : ∑ a, siteSpin a i ^ 2 = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian :=
  localSpin_hermitian i a
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have h : pauli a * pauli (a + 1) = Complex.I • pauli (a + 2) := by
    fin_cases a
    · change pauli 0 * pauli 1 = Complex.I • pauli 2
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool]
    · change pauli 1 * pauli 2 = Complex.I • pauli 0
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool]
    · change pauli 2 * pauli 0 = Complex.I • pauli 1
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I]
  have hp : pauliAt i a * pauliAt i (a + 1) = Complex.I • pauliAt i (a + 2) := by
    change siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, h]
    ext x y
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [siteSpin, spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
noncomputable def siteTwirl {n : ℕ} (i : Fin n) : BitObs[n] →ₗ[ℂ] BitObs[n] where
  toFun x := ∑ a, siteSpin a i * x * siteSpin a i
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
noncomputable def spinTwirl (n : ℕ) : BitObs[n] →ₗ[ℂ] BitObs[n] := ∑ i, siteTwirl i
theorem spinTwirl_apply (n : ℕ) (x : BitObs[n]) :
    spinTwirl n x = ∑ i, ∑ a, (siteSpin a i)ᴴ * x * siteSpin a i := by
  simp [spinTwirl, siteTwirl, (siteSpin_isHermitian _ _).eq]
private theorem chain_CasimirTwirl_siteTwirl_one {n : ℕ} (i : Fin n) : siteTwirl i 1 = (3 / 4 : ℂ) • 1 := by
  simpa [siteTwirl, pow_two] using site_casimir i
theorem spinTwirl_one (n : ℕ) : spinTwirl n 1 = (3 * n / 4 : ℂ) • 1 := by
  simp only [spinTwirl, LinearMap.sum_apply, chain_CasimirTwirl_siteTwirl_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem chain_CasimirTwirl_siteSpin_anticomm {n : ℕ} (i : Fin n) {a b : Fin 3} (hab : a ≠ b) :
    siteSpin a i * siteSpin b i = -(siteSpin b i * siteSpin a i) := by
  have h : b = a + 1 ∨ a = b + 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
  rcases h with rfl | rfl
  · rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  · rw [siteSpin_mul_anticyclic, siteSpin_mul_cyclic]
    module
private theorem chain_CasimirTwirl_siteTwirl_local {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteTwirl i (siteSpin a i) = (-1 / 4 : ℂ) • siteSpin a i := by
  have h (b : Fin 3) : siteSpin b i * siteSpin a i * siteSpin b i =
      (if b = a then (1 / 4 : ℂ) else -1 / 4) • siteSpin a i := by
    have hb : siteSpin b i * siteSpin b i = (1 / 4 : ℂ) • 1 := by
      simpa only [sq] using siteSpin_sq b i
    by_cases hba : b = a
    · subst a
      rw [hb, Matrix.smul_mul, one_mul, if_pos rfl]
    · rw [chain_CasimirTwirl_siteSpin_anticomm i hba, neg_mul, mul_assoc, hb, Matrix.mul_smul, mul_one,
        if_neg hba]
      module
  change ∑ b : Fin 3, siteSpin b i * siteSpin a i * siteSpin b i = _
  simp_rw [h]
  rw [← Finset.sum_smul]
  congr 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
private theorem chain_CasimirTwirl_siteTwirl_pull_left {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i (x * y) = x * siteTwirl i y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    x * ∑ a : Fin 3, siteSpin a i * y * siteSpin a i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc (siteSpin a i) x y, (h a).eq, mul_assoc x, mul_assoc x]
private theorem chain_CasimirTwirl_siteTwirl_pull_right {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) y) : siteTwirl i (x * y) = siteTwirl i x * y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    (∑ a : Fin 3, siteSpin a i * x * siteSpin a i) * y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, (h a).eq]
private noncomputable def chain_CasimirTwirl_otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def chain_CasimirTwirl_otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, chain_CasimirTwirl_otherSpin i a ^ 2
private noncomputable def chain_CasimirTwirl_siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, chain_CasimirTwirl_otherSpin i a * siteSpin a i
private theorem chain_CasimirTwirl_site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (chain_CasimirTwirl_otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem chain_CasimirTwirl_site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (chain_CasimirTwirl_otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (chain_CasimirTwirl_site_other_commute i a b).pow_right 2
private theorem chain_CasimirTwirl_other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    chain_CasimirTwirl_otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem chain_CasimirTwirl_casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = chain_CasimirTwirl_otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      chain_CasimirTwirl_otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (chain_CasimirTwirl_otherSpin i a * siteSpin a i) := by
    rw [← chain_CasimirTwirl_other_add_site i a, pow_two, add_mul, mul_add, mul_add, (chain_CasimirTwirl_site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem chain_CasimirTwirl_sum_siteCoupling (n : ℕ) :
    ∑ i : Fin n, chain_CasimirTwirl_siteCoupling i = totalSpinSquared n - (3 * n / 4 : ℂ) • 1 := by
  have h (i : Fin n) (a : Fin 3) : chain_CasimirTwirl_otherSpin i a * siteSpin a i =
      collectiveSpin n a * siteSpin a i - (1 / 4 : ℂ) • 1 := by
    rw [← chain_CasimirTwirl_other_add_site i a, add_mul, ← sq, siteSpin_sq, add_sub_cancel_right]
  unfold chain_CasimirTwirl_siteCoupling
  rw [Finset.sum_comm]
  have hcoll (a : Fin 3) : ∑ j, siteSpin (n := n) a j = collectiveSpin n a := rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoll, ← sq]
  change totalSpinSquared n - _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem chain_CasimirTwirl_siteTwirl_coupling {n : ℕ} (i : Fin n) :
    siteTwirl i (chain_CasimirTwirl_siteCoupling i) = (-1 / 4 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  unfold chain_CasimirTwirl_siteCoupling
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [chain_CasimirTwirl_siteTwirl_pull_left i _ _ (fun b ↦ chain_CasimirTwirl_site_other_commute i b a), chain_CasimirTwirl_siteTwirl_local,
      Matrix.mul_smul]
private theorem chain_CasimirTwirl_siteTwirl_other {n : ℕ} (i : Fin n) (x : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i x = (3 / 4 : ℂ) • x := by
  calc
    _ = siteTwirl i (x * 1) := by rw [mul_one]
    _ = x * siteTwirl i 1 := chain_CasimirTwirl_siteTwirl_pull_left i _ _ h
    _ = _ := by rw [chain_CasimirTwirl_siteTwirl_one, Matrix.mul_smul, mul_one]
private theorem chain_CasimirTwirl_siteTwirl_casimir {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n) =
      (3 / 4 : ℂ) • totalSpinSquared n - (2 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  rw [chain_CasimirTwirl_casimir_split i]
  simp only [map_add, map_smul, chain_CasimirTwirl_siteTwirl_other i (chain_CasimirTwirl_otherCasimir i) (chain_CasimirTwirl_site_otherCasimir_commute i),
    chain_CasimirTwirl_siteTwirl_one, chain_CasimirTwirl_siteTwirl_coupling]
  module
theorem spinTwirl_casimir (n : ℕ) :
    spinTwirl n (totalSpinSquared n) =
      (3 * n / 2 : ℂ) • 1 + (3 * n / 4 - 2 : ℂ) • totalSpinSquared n := by
  simp only [spinTwirl, LinearMap.sum_apply, chain_CasimirTwirl_siteTwirl_casimir, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, chain_CasimirTwirl_sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem chain_CasimirTwirl_otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    chain_CasimirTwirl_otherSpin i a * chain_CasimirTwirl_otherSpin i (a + 1) - chain_CasimirTwirl_otherSpin i (a + 1) * chain_CasimirTwirl_otherSpin i a =
      Complex.I • chain_CasimirTwirl_otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [chain_CasimirTwirl_otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem chain_CasimirTwirl_coupling_square {n : ℕ} (i : Fin n) :
    chain_CasimirTwirl_siteCoupling i ^ 2 = (1 / 4 : ℂ) • chain_CasimirTwirl_otherCasimir i - (1 / 2 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  let r := chain_CasimirTwirl_otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (chain_CasimirTwirl_site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((chain_CasimirTwirl_otherSpin i a * chain_CasimirTwirl_otherSpin i (a + 1) -
          chain_CasimirTwirl_otherSpin i (a + 1) * chain_CasimirTwirl_otherSpin i a) * _) = _
        rw [chain_CasimirTwirl_otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = chain_CasimirTwirl_siteCoupling i := by
    simp only [chain_CasimirTwirl_siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [chain_CasimirTwirl_siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • chain_CasimirTwirl_otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := chain_CasimirTwirl_siteCoupling i
  let Q := chain_CasimirTwirl_otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using chain_CasimirTwirl_coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, chain_CasimirTwirl_site_otherCasimir_commute i, ?_, ?_⟩
  · rw [chain_CasimirTwirl_casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [chain_CasimirTwirl_casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
private theorem chain_CasimirTwirl_siteTwirl_casimir_sq {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n ^ 2) = (3 / 4 : ℂ) • totalSpinSquared n ^ 2 -
      (2 : ℂ) • (totalSpinSquared n * chain_CasimirTwirl_siteCoupling i + chain_CasimirTwirl_siteCoupling i * totalSpinSquared n) +
      (2 : ℂ) • totalSpinSquared n - (3 / 2 : ℂ) • 1 - (6 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  let A := chain_CasimirTwirl_otherCasimir i + (3 / 4 : ℂ) • (1 : BitObs[n])
  let K := chain_CasimirTwirl_siteCoupling i
  have hc : totalSpinSquared n = A + (2 : ℂ) • K := chain_CasimirTwirl_casimir_split i
  have ha (a : Fin 3) : Commute (siteSpin a i) A :=
    (chain_CasimirTwirl_site_otherCasimir_commute i a).add_right ((Commute.one_right _).smul_right _)
  have hs : totalSpinSquared n ^ 2 = A ^ 2 + (2 : ℂ) • (A * K + K * A) + (4 : ℂ) • K ^ 2 := by
    rw [hc]
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hk : K ^ 2 = (1 / 4 : ℂ) • chain_CasimirTwirl_otherCasimir i - (1 / 2 : ℂ) • K := chain_CasimirTwirl_coupling_square i
  have hkk : K * K = (1 / 4 : ℂ) • chain_CasimirTwirl_otherCasimir i - (1 / 2 : ℂ) • K := by simpa only [sq] using hk
  rw [hs, hc]
  simp only [map_add, map_smul, chain_CasimirTwirl_siteTwirl_other i (A ^ 2) (fun a ↦ (ha a).pow_right 2),
    chain_CasimirTwirl_siteTwirl_pull_left i A K ha, chain_CasimirTwirl_siteTwirl_pull_right i K A ha, hk, map_sub,
    chain_CasimirTwirl_siteTwirl_other i (chain_CasimirTwirl_otherCasimir i) (chain_CasimirTwirl_site_otherCasimir_commute i)]
  simp only [K, chain_CasimirTwirl_siteTwirl_coupling] at *
  simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hkk]
  module
theorem spinTwirl_casimir_sq (n : ℕ) : spinTwirl n (totalSpinSquared n ^ 2) =
    (3 * n : ℂ) • 1 + (5 * n - 6 : ℂ) • totalSpinSquared n +
      (3 * n / 4 - 4 : ℂ) • totalSpinSquared n ^ 2 := by
  simp only [spinTwirl, LinearMap.sum_apply, chain_CasimirTwirl_siteTwirl_casimir_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, chain_CasimirTwirl_sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, ← sq]
  module
end DaviesPort.Twirl
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator
theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *
theorem casimir_mul_Pi (n : ℕ) (s : ℝ) :
    S2tot n * Pi n s = (s * (s + 1)) • Pi n s := by
  rw [spinProj_eq_cfc]
  conv_lhs => lhs; rw [← cfc_id' ℝ (S2tot n) (S2tot_isHermitian n).isSelfAdjoint]
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = s * (s + 1) <;> simp [h]
end DaviesPort
end
section
namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis
local notation "BitObs[" n "]" => Op n
noncomputable abbrev spinProjector (n j : ℕ) := Pi n ((j : ℝ) / 2)
theorem spinProjector_commutes (n j : ℕ) : Commute (spinProjector n j) (S2tot n) := by
  rw [spinProjector, spinProj_eq_cfc]
  exact (Commute.refl _).cfc_real _
private theorem chain_LocalSelection_quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
    (hY : Y * Q ^ 2 = (2 * t + 1 / 2) • (Y * Q) - (t ^ 2 - t / 2 - 3 / 16) • Y)
    (hR : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R) :
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) • (Y * R) = 0 := by
  have l₀ := congrArg (fun B ↦ B * R) hY
  have r₀ := congrArg (fun B ↦ Y * B) hR
  have l₁ := congrArg (fun B ↦ B * Q * R) hY
  have r₁ := congrArg (fun B ↦ Y * Q * B) hR
  simp only [sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    at l₀ r₀ l₁ r₁
  linear_combination (norm := module)
    (4 * (t - s)) • l₀ + (2 : ℂ) • (l₁ - r₁) +
      (t + s - 1 / 2 - 2 * (2 * t + 1 / 2)) • (l₀ - r₀)
private theorem chain_LocalSelection_local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
    let t : ℂ := (j : ℂ) / 2 * (j / 2 + 1)
    let s : ℂ := (k : ℂ) / 2 * (k / 2 + 1)
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) •
      (spinProjector n j * siteSpin a i * spinProjector n k) = 0 := by
  intro t s
  let C := totalSpinSquared n
  let P := spinProjector n j
  let R := spinProjector n k
  let S := siteSpin a i
  have hp : P * C = t • P := by
    change spinProjector n j * totalSpinSquared n = _
    rw [totalSpinSquared_eq, (spinProjector_commutes n j).eq]
    have h := casimir_mul_Pi n ((j : ℝ) / 2)
    rw [← Complex.coe_smul (((j : ℝ) / 2) * (j / 2 + 1))] at h
    push_cast at h
    exact h
  have hr : C * R = s • R := by
    change totalSpinSquared n * spinProjector n k = _
    rw [totalSpinSquared_eq]
    have h := casimir_mul_Pi n ((k : ℝ) / 2)
    rw [← Complex.coe_smul (((k : ℝ) / 2) * (k / 2 + 1))] at h
    push_cast at h
    exact h
  obtain ⟨Q, hSQ, hCQ, hQ⟩ := exists_siteComplementCasimir i
  change Q ^ 2 = (2 : ℂ) • (C * Q) + (1 / 2 : ℂ) • Q - C ^ 2 +
    (1 / 2 : ℂ) • C + (3 / 16 : ℂ) • 1 at hQ
  change Commute C Q at hCQ
  have hS : Commute S Q := hSQ a
  have hl : P * Q ^ 2 = (2 * t + 1 / 2) • (P * Q) - (t ^ 2 - t / 2 - 3 / 16) • P := by
    rw [hQ]
    simp only [mul_add, mul_sub, Matrix.mul_smul, sq, ← mul_assoc, hp, Matrix.smul_mul, mul_one]
    module
  have hrl : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R := by
    rw [hQ, hCQ.eq]
    simp only [add_mul, sub_mul, Matrix.smul_mul, sq, mul_assoc, hr, Matrix.mul_smul, one_mul]
    module
  apply chain_LocalSelection_quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := chain_LocalSelection_local_selection_polynomial i a j k
  dsimp only at h
  have hd : (j : ℂ) - k ≠ 0 := by exact_mod_cast (show (j : ℤ) - k ≠ 0 by omega)
  have hm : (j : ℂ) - k - 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k - 2 ≠ 0 by omega)
  have hp : (j : ℂ) - k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k + 2 ≠ 0 by omega)
  have hs : (j : ℂ) + k ≠ 0 := by exact_mod_cast (show (j : ℤ) + k ≠ 0 by omega)
  have h₂ : (j : ℂ) + k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 2 ≠ 0 by omega)
  have h₄ : (j : ℂ) + k + 4 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 4 ≠ 0 by omega)
  apply (smul_eq_zero.mp h).resolve_left
  have hf : ((j : ℂ) - k) * (j + k + 2) * (j - k - 2) * (j - k + 2) *
      (j + k) * (j + k + 4) / 64 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd h₂) hm) hp) hs) h₄) (by norm_num)
  convert hf using 1
  ring_nf
theorem spinProjector_mul_twirl_eq_zero_of_nonadjacent (n j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * spinTwirl n (spinProjector n k) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc,
    siteSpin_block_eq_zero_of_nonadjacent _ _ j k h₀ hup hdown, zero_mul, Finset.sum_const_zero]
end DaviesPort.Twirl
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
abbrev BitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)
private theorem update_eq_iff {n : ℕ} (i : Fin n) (x y : Fin n → Bool) (b : Bool) :
    Function.update x i b = y ↔ (∀ j ≠ i, x j = y j) ∧ b = y i := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => by simp [hj], by simp⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i <;> simp_all
private theorem siteOp_entry {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    siteOp i A x y = ∑ b : Bool, if Function.update x i b = y then A (x i) b else 0 := by
  classical
  simp only [siteOp, Matrix.of_apply, update_eq_iff]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.sum_eq_single (y i)]
    · rw [if_pos ⟨h, rfl⟩]
    · intro b _ hb
      exact if_neg fun hc => hb hc.2
    · simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun b _ => if_neg fun hc => h hc.1
theorem pauliAt_apply {n : ℕ} (a : Fin 3) (i : Fin n) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (pauliAt i a) v).ofLp x =
      ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  classical
  change (∑ y : Fin n → Bool, siteOp i (pauli a) x y * v.ofLp y) = _
  simp_rw [siteOp_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul]
theorem Stot_apply {n : ℕ} (a : Fin 3) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (Stot n a) v).ofLp x =
      ∑ i : Fin n, (1 / 2 : ℂ) * ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  calc
    _ = (1 / 2 : ℂ) * ∑ i : Fin n, (toEuclideanLin (pauliAt i a) v).ofLp x := by
      simp [Stot, map_smul, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    _ = _ := by simp only [Finset.mul_sum, pauliAt_apply]
end DaviesPort.Spin
end
section
namespace Papers.arxiv_2607_21798
section
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega
end
end Papers.arxiv_2607_21798
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity
namespace IsSl2StarRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl
private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
end InvariantOperator
section FiniteDimensionalSpectrum
private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩
variable [FiniteDimensional ℂ V]
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
section
namespace TauCeti.SU2
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)
end TauCeti.SU2
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section SpinHalfTensor
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl
private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card
private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl
private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega
end SpinHalfTensor
open TauCeti.SU2
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega
end Sl2StarRep
end
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl
noncomputable def spinBasis (n : ℕ) :
    BitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : BitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_bit {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2) :
    spinBits (Function.update σ i c) = Function.update (spinBits σ) i (finTwoEquiv c) := by
  funext j
  by_cases h : j = i <;> simp [spinBits, h]
theorem cartesian_z {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, Stot_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hu : Function.update (spinBits σ) i false = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
  · have hu : Function.update (spinBits σ) i true = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
private theorem spinModel_TensorSpectrum_cartesian_raise {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v +
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring
private theorem spinModel_TensorSpectrum_cartesian_lower {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v -
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : BitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem spinModel_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem spinModel_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    S2tot n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  simp only [S2tot, ← pow_two]
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (Stot n 0 + Complex.I • Stot n 1) = spinHalfTensorSp n := by
  apply spinModel_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (spinModel_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_S2tot (n : ℕ) :
    inSpinBasis n (S2tot n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (Stot n 2) = spinHalfTensorSz n := spinModel_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (Stot n 0 - Complex.I • Stot n 1) =
      spinHalfTensorSm n := by
    apply spinModel_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (spinModel_TensorSpectrum_cartesian_lower (n := n))
  rw [spinModel_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (BitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (S2tot n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_S2tot, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_S2tot]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
theorem trace_specProj {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (h : H.IsHermitian) (r : ℝ) :
    (specProj h r).trace = (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) : ℂ) := by
  classical
  have hcard : (Finset.univ.filter (fun i : d => h.eigenvalues i = r)).card =
      Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) := by
    rw [← (isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq finrank_euclideanSpace]
    apply Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (h.eigenvalues i = r) ↔ ((h.eigenvalues i : ℂ) = (r : ℂ))
    exact Complex.ofReal_inj.symm
  rw [← hcard, specProj, Matrix.trace_mul_cycle]
  change ((star h.eigenvectorUnitary : Matrix d d ℂ) * (h.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal _).trace = _
  rw [Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Finset.sum_boole]
end DaviesPort.Spin
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2
end
end Papers.arxiv_2607_21798
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
private noncomputable def grid (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
private theorem grid_cast (n : ℕ+) (u : SpinLevel n) :
    ((grid n u * (grid n u + 1) : ℝ) : ℂ) = casimirEigenvalue (twiceSectorSpin n u) := by
  simp [grid, casimirEigenvalue_def]
theorem trace_Pi_grid (n : ℕ+) (u : SpinLevel n) :
    (Pi n ((twiceSectorSpin n u : ℝ) / 2)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [Pi, trace_specProj]
  change (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (S2tot n))
    ((grid n u * (grid n u + 1) : ℝ) : ℂ)) : ℂ) = _
  rw [grid_cast]
  change (Module.finrank ℂ (physicalSpinSector n (twiceSectorSpin n u)) : ℂ) = _
  exact_mod_cast ((congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _))
private theorem grid_inj (n : ℕ+) :
    Function.Injective (fun u : SpinLevel n => grid n u * (grid n u + 1)) := by
  intro u v h
  have he := congrArg Complex.ofReal h
  rw [grid_cast, grid_cast] at he
  have hj := casimirEigenvalue_inj he
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  exact Fin.ext (by omega)
private theorem eigenvalues_in_grid (n : ℕ+) (i : Fin (n : ℕ) → Bool) :
    ∃ u : SpinLevel n, (S2tot_isHermitian n).eigenvalues i = grid n u * (grid n u + 1) := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let r := h.eigenvalues i
  let T := toEuclideanLin (S2tot n)
  let v := h.eigenvectorBasis i
  have heig : v ∈ Module.End.eigenspace T (r : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    simpa [T, v, r, Matrix.toLpLin_apply, Complex.coe_smul] using congrFun (h.mulVec_eigenvectorBasis i) x
  by_contra hno
  have hperp : v ∈ (⨆ j, physicalSpinSector n j)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro j w hw
    by_cases hvalid : j ≤ (n : ℕ) ∧ Even ((n : ℕ) - j)
    · have hdiff : casimirEigenvalue j ≠ (r : ℂ) := by
        intro hsame
        obtain ⟨hle, k, hk⟩ := hvalid
        let u : SpinLevel n := ⟨k, by omega⟩
        have hj : twiceSectorSpin n u = j := by
          have hu := twiceSectorSpin_add n u
          change 2 * k + _ = _ at hu
          omega
        apply hno
        refine ⟨u, Complex.ofReal_injective ?_⟩
        rw [grid_cast, hj]
        exact hsame.symm
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).orthogonalFamily_eigenspaces hdiff ⟨w, hw⟩ ⟨v, heig⟩
    · have hz : Module.finrank ℂ (physicalSpinSector n j) = 0 := by
        rw [finrank_physicalSpinSector, if_neg hvalid, mul_zero]
      have : w = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hw
      simp [this]
  rw [iSup_physicalSpinSector, Submodule.top_orthogonal_eq_bot] at hperp
  exact (h.eigenvectorBasis.toBasis.ne_zero i) (by simpa [v] using hperp)
theorem sum_Pi_grid (n : ℕ+) :
    (∑ u : SpinLevel n, Pi n ((twiceSectorSpin n u : ℝ) / 2)) = 1 := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let U : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ := h.eigenvectorUnitary
  change ∑ u : SpinLevel n, (U * Matrix.diagonal (fun i =>
    if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0) * Uᴴ) = 1
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag (i : Fin (n : ℕ) → Bool) :
      (∑ u : SpinLevel n, (if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0)) = 1 := by
    obtain ⟨v,hv⟩ := eigenvalues_in_grid n i
    change h.eigenvalues i = _ at hv
    simp [hv, (grid_inj n).eq_iff]
  have hfun : (∑ u : SpinLevel n, (fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
      then (1 : ℂ) else 0)) = (fun _ => (1 : ℂ)) := by funext i; simpa using hdiag i
  have hsum := map_sum (Matrix.diagonalAddMonoidHom (Fin (n : ℕ) → Bool) ℂ)
    (fun u : SpinLevel n => fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
        then (1 : ℂ) else 0) Finset.univ
  change Matrix.diagonal _ = ∑ u : SpinLevel n, Matrix.diagonal _ at hsum
  rw [← hsum, hfun, Matrix.diagonal_one, mul_one]
  exact h.eigenvectorUnitary.property.2
end DaviesPort.Spin
end
section
namespace DaviesPort.Radial
open DaviesPort.Twirl DaviesMFHeis MFHeisGibbs Sl2StarRep Papers.arxiv_2607_21798
local notation "BitObs[" n "]" => Op n
def doubledSpins (n : ℕ+) := Finset.univ.image (twiceSectorSpin n)
theorem doubled_mem (n : ℕ+) (u : SpinLevel n) : twiceSectorSpin n u ∈ doubledSpins n :=
  Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
theorem sum_spinProjectors (n : ℕ+) : ∑ j ∈ doubledSpins n, DaviesPort.Twirl.spinProjector n j = 1 := by
  rw [doubledSpins, Finset.sum_image]
  · exact Spin.sum_Pi_grid n
  · intro u _ v _ h
    have hu := twiceSectorSpin_add n u
    have hv := twiceSectorSpin_add n v
    exact Fin.ext (by omega)
private theorem chain_RadialTwirl_spinProjector_casimir' (n j : ℕ) :
    DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.totalSpinSquared n = casimirEigenvalue j • DaviesPort.Twirl.spinProjector n j := by
  rw [DaviesPort.Twirl.totalSpinSquared_eq, (spinProjector_commutes n j).eq]
  have h := casimir_mul_Pi n ((j : ℝ) / 2)
  rw [← Complex.coe_smul] at h
  simpa [DaviesPort.Twirl.spinProjector, casimirEigenvalue_def] using h
private theorem chain_RadialTwirl_spinProjector_casimir_sq (n j : ℕ) :
    DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.totalSpinSquared n ^ 2 = casimirEigenvalue j ^ 2 • DaviesPort.Twirl.spinProjector n j := by
  rw [sq, ← mul_assoc, chain_RadialTwirl_spinProjector_casimir', Matrix.smul_mul, chain_RadialTwirl_spinProjector_casimir',
    smul_smul, sq]
private theorem chain_RadialTwirl_radial_interpolation (n : ℕ+) (j k : ℕ) (hk : k ∈ doubledSpins n) (x y : ℂ)
    (hz : ∀ m, m ∈ doubledSpins n → m ≠ k → (j = m ∨ j + 2 = m ∨ m + 2 = j) →
      casimirEigenvalue m = x ∨ casimirEigenvalue m = y) :
    ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
      (DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.spinTwirl n (DaviesPort.Twirl.spinProjector n k)) =
    (3 * n + (5 * n - 6) * casimirEigenvalue j +
      (3 * n / 4 - 4) * casimirEigenvalue j ^ 2 -
      (x + y) * (3 * n / 2 + (3 * n / 4 - 2) * casimirEigenvalue j) +
      x * y * (3 * n / 4)) • DaviesPort.Twirl.spinProjector n j := by
  let F : BitObs[n] := DaviesPort.Twirl.totalSpinSquared n ^ 2 - (x + y) • DaviesPort.Twirl.totalSpinSquared n + (x * y) • 1
  have hf : F = ∑ m ∈ doubledSpins n,
      ((casimirEigenvalue m - x) * (casimirEigenvalue m - y)) • DaviesPort.Twirl.spinProjector n m := by
    calc
      F = (∑ m ∈ doubledSpins n, DaviesPort.Twirl.spinProjector n m) * F := by rw [sum_spinProjectors, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        simp only [F, mul_add, mul_sub, Matrix.mul_smul, mul_one,
          chain_RadialTwirl_spinProjector_casimir', chain_RadialTwirl_spinProjector_casimir_sq]
        module
  have hrow : DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.spinTwirl n F =
      ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
        (DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.spinTwirl n (DaviesPort.Twirl.spinProjector n k)) := by
    rw [hf, map_sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k hk, map_smul, Matrix.mul_smul]
    intro m hm hmk
    rw [map_smul, Matrix.mul_smul]
    by_cases h : j = m ∨ j + 2 = m ∨ m + 2 = j
    · rcases hz m hm hmk h with h | h <;> simp [h]
    · push Not at h
      rw [DaviesPort.Twirl.spinProjector_mul_twirl_eq_zero_of_nonadjacent n j m h.1 h.2.1 h.2.2, smul_zero]
  rw [← hrow]
  simp only [F, map_add, map_sub, map_smul, DaviesPort.Twirl.spinTwirl_one, DaviesPort.Twirl.spinTwirl_casimir,
    DaviesPort.Twirl.spinTwirl_casimir_sq, mul_add, mul_sub, Matrix.mul_smul, mul_one,
    chain_RadialTwirl_spinProjector_casimir', chain_RadialTwirl_spinProjector_casimir_sq]
  module
theorem spinProjector_mul_twirl_from_succ (n : ℕ+) (j : ℕ) (hk : j + 2 ∈ doubledSpins n) :
    DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.spinTwirl n (DaviesPort.Twirl.spinProjector n (j + 2)) =
      (((j : ℂ) + 3) * (n - j) / (4 * (j + 1))) • DaviesPort.Twirl.spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue j
  have h := chain_RadialTwirl_radial_interpolation n j (j + 2) hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hm rfl).elim
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue (j + 2) - x) * (casimirEigenvalue (j + 2) - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_from_pred (n : ℕ+) (j : ℕ) (hk : j ∈ doubledSpins n) :
    DaviesPort.Twirl.spinProjector n (j + 2) * DaviesPort.Twirl.spinTwirl n (DaviesPort.Twirl.spinProjector n j) =
      (((j : ℂ) + 1) * (n + j + 4) / (4 * (j + 3))) • DaviesPort.Twirl.spinProjector n (j + 2) := by
  let x := casimirEigenvalue (j + 2)
  let y := casimirEigenvalue (j + 2 + 2)
  have h := chain_RadialTwirl_radial_interpolation n (j + 2) j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega)
  have hd : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 3 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
end DaviesPort.Radial
end
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
end DaviesMissionPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
private theorem variance_PhysicalMoment_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hzx hyz
theorem rhoPow_commutes_Stot (n : ℕ) (β u : ℝ) (a : Fin 3) :
    Commute (rhoPow β u n) (Stot n a) := by
  have h : Commute (Hn n) (Stot n a) := (casimir_commutes n a).smul_left _
  exact ((h.smul_left _).exp_left).smul_left _
end DaviesPort
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
open Papers.arxiv_2607_21798
namespace DaviesPort
end DaviesPort
end
section
namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith
end DaviesPort
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
end HeisenbergPort
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
end DaviesMissionPort
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
variable {ι d a : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype a]
omit [DecidableEq d] in
theorem projector_component (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    P v * sectorComponent E P J ω =
      ∑ u, if E v - E u = ω then P v * J * P u else 0 := by
  classical
  simp only [sectorComponent, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero,
    ← mul_assoc, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
omit [DecidableEq d] in
private theorem component_gain (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * P v * B =
      ∑ u, if E v - E u = ω then P u * (Jᴴ * P v * J) * P u else 0 := by
  classical
  intro B
  have hpp (A : Matrix d d ℂ) : P v * (P v * A) = P v * A := by
    rw [← mul_assoc, hP, if_pos rfl]
  have heq : Bᴴ * P v * B = (P v * B)ᴴ * (P v * B) := by
    simp only [Matrix.conjTranspose_mul, hstar, mul_assoc, hpp]
  rw [heq]
  change (P v * sectorComponent E P J ω)ᴴ * (P v * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E v - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (k : ι) : E v - E k = ω ↔ k = u := by
      constructor
      · intro hk
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, hpp]
  · push Not at hex
    simp [hex]
omit [DecidableEq ι] [Fintype d] [DecidableEq d] in
private theorem frequency_sum (E : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ u, f u ∈ sectorFrequencies E) (w : ℝ → ℝ) (X : a → ι → Matrix d d ℂ) :
    ∑ ω ∈ sectorFrequencies E, w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, w (f u) • ∑ q, X q u := by
  classical
  have hex (ω : ℝ) : w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, if f u = ω then w ω • (∑ q, X q u) else 0 := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = ω <;> simp [hu]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [hf]
omit [DecidableEq d] in
private theorem component_gain_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (J : Matrix d d ℂ) (ω : ℝ) :
    let B := sectorComponent E P J ω
    Bᴴ * X * B = ∑ u, if E k - E u = ω then P u * (Jᴴ * X * J) * P u else 0 := by
  intro B
  have heq : Bᴴ * X * B = (P k * B)ᴴ * X * (P k * B) := by
    rw [Matrix.conjTranspose_mul, hstar, mul_assoc Bᴴ (P k) X, hL,
      ← mul_assoc (Bᴴ * X) (P k) B, mul_assoc Bᴴ X (P k), hR]
  rw [heq]
  change (P k * sectorComponent E P J ω)ᴴ * X * (P k * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E k - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (v : ι) : E k - E v = ω ↔ v = u := by
      constructor
      · intro hv
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, ← mul_assoc X (P k), hR, hL]
  · push Not at hex
    simp [hex]
end
end Papers.arxiv_2607_21798
end
section
namespace DaviesPort.Radial
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable abbrev spinLevelEnergy (n : ℕ+) (u : SpinLevel n) := energy n (gridSpin n u)
noncomputable abbrev spinLevelProjector (n : ℕ+) (u : SpinLevel n) := Pi n (gridSpin n u)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  change -(gridSpin n u * (gridSpin n u + 1)) / (n : ℕ) =
    -(gridSpin n v * (gridSpin n v + 1)) / (n : ℕ) at h
  have he := (div_left_inj' hn).mp h
  have hnnu : 0 ≤ gridSpin n u := by unfold gridSpin; positivity
  have hnnv : 0 ≤ gridSpin n v := by unfold gridSpin; positivity
  have hz : (gridSpin n u - gridSpin n v) * (gridSpin n u + gridSpin n v + 1) = 0 := by
    nlinarith only [he]
  have hspin := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))
  rw [gridSpin_eq, gridSpin_eq] at hspin
  apply Fin.ext
  exact_mod_cast (show (u : ℝ) = v by linarith)
theorem Hn_eigenspaceProj (n : ℕ+) (s : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) (energy n s) = Pi n s := by
  let r : ℝ := -((n : ℕ) : ℝ)⁻¹
  have hr : r ≠ 0 := by dsimp [r]; exact neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast n.ne_zero))
  have hH : Hn n = r • S2tot n := by
    change (-((n : ℕ) : ℂ)⁻¹) • S2tot n = r • S2tot n
    rw [← Complex.coe_smul]
    simp [r]
  have hE : energy n s = r * (s * (s + 1)) := by unfold energy r; ring
  rw [PaperLib.Matrix.eigenspaceProj_def, hH, hE, spinProj_eq_cfc,
    ← cfc_comp_const_mul r _ _ (((S2tot n).finite_real_spectrum.image _).continuousOn _)
      (S2tot_isHermitian n).isSelfAdjoint]
  apply cfc_congr
  intro t _
  simp [Set.indicator, mul_right_inj' hr]
private theorem energyProjector_mul (n : ℕ+) (x y : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) x * PaperLib.Matrix.eigenspaceProj (Hn n) y =
      if x = y then PaperLib.Matrix.eigenspaceProj (Hn n) x else 0 := by
  classical
  simp only [PaperLib.Matrix.eigenspaceProj_def]
  rw [← cfc_mul _ _ _ ((Hn n).finite_real_spectrum.continuousOn _)
    ((Hn n).finite_real_spectrum.continuousOn _)]
  split_ifs with he
  · subst y
    apply cfc_congr
    intro t _
    by_cases ht : t = x <;> simp [ht]
  · rw [← cfc_zero ℝ (Hn n)]
    apply cfc_congr
    intro t _
    by_cases ht : t = x <;> simp [ht, he]
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  change Pi n _ * Pi n _ = if u = v then Pi n _ else 0
  simp only [← Hn_eigenspaceProj, energyProjector_mul]
  exact if_congr (spinLevelEnergy_injective n).eq_iff rfl rfl
theorem energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (Hn n) (Hn_isHermitian n) ↔ ∃ u, spinLevelEnergy n u = μ := by
  classical
  let H := Hn (n : ℕ)
  have hH : H.IsHermitian := Hn_isHermitian n
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz : PaperLib.Matrix.eigenspaceProj H μ = 0 := by
      calc
        _ = PaperLib.Matrix.eigenspaceProj H μ * (∑ u : SpinLevel n, Pi n (gridSpin n u)) := by
          have hs : (∑ u : SpinLevel n, Pi n (gridSpin n u)) = 1 := Spin.sum_Pi_grid n
          rw [hs, mul_one]
        _ = 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_eq_zero
          intro u _
          change PaperLib.Matrix.eigenspaceProj (Hn n) μ * Pi n (gridSpin n u) = 0
          rw [← Hn_eigenspaceProj, energyProjector_mul, if_neg (Ne.symm (hnone u))]
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hno
    have hz : PaperLib.Matrix.eigenspaceProj H (spinLevelEnergy n u) = 0 := by
      rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H]
      apply cfc_congr
      intro x hx
      have hne : x ≠ spinLevelEnergy n u := by rintro rfl; exact hno hx
      simp [hne]
    change PaperLib.Matrix.eigenspaceProj (Hn n) (energy n (gridSpin n u)) = 0 at hz
    rw [Hn_eigenspaceProj] at hz
    have ht := Spin.trace_Pi_grid n u
    change (Pi n (gridSpin n u)).trace = _ at ht
    rw [hz, Matrix.trace_zero] at ht
    exact (Nat.cast_ne_zero.mpr (spinSectorDimension_pos u _).ne' : (spinSectorDimension u
      (twiceSectorSpin n u) : ℂ) ≠ 0) ht.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) : SpinLevel n ≃ energyLevels (Hn n) (Hn_isHermitian n) :=
  Equiv.ofBijective (fun u ↦ ⟨spinLevelEnergy n u, (energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
end DaviesPort.Radial
end
section
namespace DaviesPort.Radial
open DaviesPort.Twirl DaviesMFHeis MFHeisGibbs Papers.arxiv_2607_21798 Matrix
theorem spinLevel_twirl_offdiag (n : ℕ+) {u v : SpinLevel n} (hne : v ≠ u) :
    spinLevelProjector n u * DaviesPort.Twirl.spinTwirl n (spinLevelProjector n v) =
      (if u.val = v.val + 1 then spinUpProposal u (twiceSectorSpin n u)
       else if v.val = u.val + 1 then spinDownProposal u (twiceSectorSpin n u) else 0) •
        spinLevelProjector n u := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have hmem := doubled_mem n v
  have hsum : (n : ℕ) = 2 * u.val + twiceSectorSpin n u := hu.symm
  have hsum' : ((n : ℕ) : ℂ) = 2 * (u.val : ℂ) + (twiceSectorSpin n u : ℂ) := by
    exact_mod_cast hsum
  change DaviesPort.Twirl.spinProjector n (twiceSectorSpin n u) * DaviesPort.Twirl.spinTwirl n (DaviesPort.Twirl.spinProjector n (twiceSectorSpin n v)) =
    _ • DaviesPort.Twirl.spinProjector n (twiceSectorSpin n u)
  by_cases hup : u.val = v.val + 1
  · have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
    rw [if_pos hup, hj, spinProjector_mul_twirl_from_succ _ _ (hj ▸ hmem),
      ← Complex.coe_smul]
    congr 1
    simp only [spinUpProposal, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, hsum']
    field_simp
    ring
  rw [if_neg hup]
  by_cases hdown : v.val = u.val + 1
  · have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
    rw [if_pos hdown, hj, spinProjector_mul_twirl_from_pred _ _ hmem, ← Complex.coe_smul]
    congr 1
    simp only [spinDownProposal, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast, hsum', hj]
    field_simp
    ring
  have hvu : v.val ≠ u.val := fun h ↦ hne (Fin.ext h)
  rw [if_neg hdown, zero_smul]
  apply DaviesPort.Twirl.spinProjector_mul_twirl_eq_zero_of_nonadjacent <;> omega
end DaviesPort.Radial
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.Radial
open Papers.arxiv_2607_21798 (SpinLevel twiceSectorSpin spinUpProposal)
namespace PhaseDiagram
noncomputable def excitationRate (n : ℕ+) (u : SpinLevel n) : ℝ :=
  4 * spinUpProposal u (twiceSectorSpin n u)
theorem excitationRate_eq (n : ℕ+) (u : SpinLevel n) :
    excitationRate n u =
      2 * ((twiceSectorSpin n u : ℝ) + 3) / (twiceSectorSpin n u + 1) * (u : ℝ) := by
  unfold excitationRate spinUpProposal
  ring
theorem excitationRate_lower (n : ℕ+) (u : SpinLevel n) : 2 * (u : ℝ) ≤ excitationRate n u := by
  rw [excitationRate_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith
@[simp] theorem excitationRate_ground (n : ℕ+) : excitationRate n 0 = 0 := by
  simp [excitationRate_eq]
theorem excitation_gain (n : ℕ+) (u v : SpinLevel n) (step : u.val = v.val + 1) :
    ∑ i : Fin (n : ℕ), ∑ a : Fin 3,
      spinLevelProjector n u * (pauliAt i a * spinLevelProjector n v * pauliAt i a) * spinLevelProjector n u =
      (excitationRate n u : ℂ) • spinLevelProjector n u := by
  have ne : v ≠ u := by intro e; subst v; omega
  have gain := congrArg (· * spinLevelProjector n u) (spinLevel_twirl_offdiag n ne)
  rw [if_pos step, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl] at gain
  rw [← Complex.coe_smul] at gain
  have hrat := congrArg ((4 : ℂ) • ·) gain
  simp only [excitationRate,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul] at hrat ⊢
  rw [DaviesPort.Twirl.spinTwirl_apply] at hrat
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum] at hrat
  convert hrat using 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  simp only [pauli_eq_twice, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (DaviesPort.Twirl.siteSpin_isHermitian _ _).eq]
  norm_num
end PhaseDiagram
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]
private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i
private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num
private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh
end Papers.arxiv_2607_21798
end
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
theorem spinAt_eq_siteSpin {n : ℕ} (i : Fin n) (a : Fin 3) :
    DaviesMFHeis.spinAt i a = siteSpin a i := by
  rw [siteSpin, ← pauliAt_eq_sitePauli]
  ext x y
  simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, MFHeisGibbs.pauliAt, Matrix.of_apply,
    Matrix.smul_apply]
  split_ifs <;> simp
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
theorem Hn_eq_workingHamiltonian (n : ℕ+) :
    MFHeisGibbs.Hn n = workingHamiltonian n := by
  simp [MFHeisGibbs.Hn, workingHamiltonian_def, totalSpinSquared, Stot_eq_collectiveSpin, pow_two]
end HeisenbergPort
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
noncomputable def spinBasis (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : QubitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_flip {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2)
    (h : finTwoEquiv c = !(finTwoEquiv (σ i))) :
    spinBits (Function.update σ i c) = bitFlip i (spinBits σ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [spinBits, bitFlip] using h
  · simp [spinBits, bitFlip, hj]
private theorem cartesian_apply {n : ℕ} (a : Fin 3) (v : QubitSpace n) (b : Fin n → Bool) :
    (toEuclideanLin (collectiveSpin n a) v).ofLp b =
      ∑ i : Fin n, (1 / 2 : ℂ) * (toEuclideanLin (sitePauli a i) v).ofLp b := by
  simp [collectiveSpin, siteSpin, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
private theorem cartesian_z {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, cartesian_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [sitePauli_z, toEuclideanLin_pauliSiteZ, pauliZOp_apply, spinBasis_apply, spinBits, h,
      bitSpin, finTwoEquiv]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v +
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hf := update_flip σ i 1 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v -
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
  · have hf := update_flip σ i 0 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : QubitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    totalSpinSquared n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  change (∑ a : Fin 3, collectiveSpin n a ^ 2) = _
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (collectiveSpin n 0 + Complex.I • collectiveSpin n 1) = spinHalfTensorSp n := by
  apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_totalSpinSquared (n : ℕ) :
    inSpinBasis n (totalSpinSquared n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (collectiveSpin n 2) = spinHalfTensorSz n := Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (collectiveSpin n 0 - Complex.I • collectiveSpin n 1) =
      spinHalfTensorSm n := by
    apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower (n := n))
  rw [Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (QubitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (totalSpinSquared n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_totalSpinSquared, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_totalSpinSquared]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end Papers.arxiv_2607_21798
end
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
theorem eigenspaceProj_eq_zero_of_notMem_spectrum {A : Matrix d d 𝕜} {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : eigenspaceProj A μ = 0 := by
  rw [eigenspaceProj_def, ← cfc_zero ℝ A]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (by simp [ne_of_mem_of_not_mem hx hμ]) 1
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ := by
  rw [eigenspaceProj_def, ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def doubledSpins (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ Even (n - j)
theorem mem_doubledSpins {n j : ℕ} : j ∈ doubledSpins n ↔ j ≤ n ∧ Even (n - j) := by
  simp [doubledSpins]
noncomputable def spinProjector (n j : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  PaperLib.Matrix.eigenspaceProj (totalSpinSquared n) ((j / 2 : ℝ) * (j / 2 + 1))
theorem spinProjector_toEuclideanLin (n j : ℕ) :
    toEuclideanLin (spinProjector n j) = (physicalSpinSector n j).starProjection := by
  rw [spinProjector, PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj
    (totalSpinSquared_isHermitian n)]
  simp [physicalSpinSector, casimirEigenvalue_def]
theorem spinProjector_on_spinSector {n j k : ℕ} {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n k) :
    toEuclideanLin (spinProjector n j) v = if j = k then v else 0 := by
  rw [spinProjector_toEuclideanLin]
  by_cases hj : j = k
  · subst k
    simpa using (Submodule.starProjection_eq_self_iff.mpr hv)
  · rw [if_neg hj]
    apply (physicalSpinSector n j).starProjection_apply_eq_zero_iff.mpr
    intro w hw
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (totalSpinSquared_isHermitian n)
    exact h.orthogonalFamily_eigenspaces (casimirEigenvalue_inj.ne hj) ⟨w, hw⟩ ⟨v, hv⟩
private theorem ext_spinSectors {n : ℕ} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : ∀ j (v : QubitSpace n), v ∈ physicalSpinSector n j →
      toEuclideanLin A v = toEuclideanLin B v) : A = B := by
  apply Matrix.toEuclideanLin.injective
  have hker : ⊤ ≤ LinearMap.ker (toEuclideanLin A - toEuclideanLin B) := by
    rw [← iSup_physicalSpinSector n]
    exact iSup_le fun j v hv ↦ sub_eq_zero.mpr (h j v hv)
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (hker (Submodule.mem_top (x := v)))
private theorem zero_in_missing_sector {n k : ℕ} (hk : k ∉ doubledSpins n)
    {v : QubitSpace n} (hv : v ∈ physicalSpinSector n k) : v = 0 := by
  have hdim : Module.finrank ℂ (physicalSpinSector n k) = 0 := by
    rw [finrank_physicalSpinSector, if_neg (fun h ↦ hk (mem_doubledSpins.mpr h)), mul_zero]
  simpa [Submodule.finrank_eq_zero.mp hdim] using hv
theorem workingHamiltonian_on_spinSector (n : ℕ+) (j : ℕ) {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n j) :
    toEuclideanLin (workingHamiltonian n) v = (workingEnergy n (j / 2) : ℂ) • v := by
  have he := Module.End.mem_eigenspace_iff.mp hv
  rw [workingHamiltonian_def, map_smul, LinearMap.smul_apply, he, smul_smul, workingEnergy_def,
    casimirEigenvalue_def]
  push_cast
  congr 1
  ring
theorem workingHamiltonian_cfc_resolution (n : ℕ+) (f : ℝ → ℝ) :
    cfc f (workingHamiltonian n) =
      ∑ j ∈ doubledSpins n, (f (workingEnergy n (j / 2)) : ℂ) • spinProjector n j := by
  apply ext_spinSectors
  intro k v hv
  rw [Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (hamiltonians_isHermitian n).2 f (μ := workingEnergy n (k / 2))
    (workingHamiltonian_on_spinSector n k hv), map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [smul_ite, hk]
  · simp [zero_in_missing_sector hk hv]
theorem trace_spinProjector (n j : ℕ) :
    (spinProjector n j).trace = (Module.finrank ℂ (physicalSpinSector n j) : ℂ) := by
  have h : LinearMap.IsProj (physicalSpinSector n j)
      (toEuclideanLin (spinProjector n j)) := by
    rw [spinProjector_toEuclideanLin]
    exact ⟨(physicalSpinSector n j).starProjection_apply_mem,
      fun _ hv ↦ Submodule.starProjection_eq_self_iff.mpr hv⟩
  rw [← h.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
theorem spinProjector_mul_casimir (n j : ℕ) :
    spinProjector n j * totalSpinSquared n =
      (((j / 2 : ℝ) * (j / 2 + 1) : ℝ) : ℂ) • spinProjector n j :=
  PaperLib.Matrix.IsHermitian.eigenspaceProj_mul (totalSpinSquared_isHermitian n) _
theorem spinProjector_mul (n j k : ℕ) :
    spinProjector n j * spinProjector n k = if j = k then spinProjector n j else 0 := by
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  · rw [if_neg h]
    apply PaperLib.Matrix.spectral_projectors_orthogonal
    intro he
    apply h
    apply Sl2StarRep.casimirEigenvalue_inj
    simpa [Sl2StarRep.casimirEigenvalue_def] using congrArg Complex.ofReal he
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem sum_doubledSpins_eq_sum_levels {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℕ → M) :
    ∑ j ∈ doubledSpins n, f j = ∑ u : SpinLevel n, f (twiceSectorSpin n u) := by
  symm
  apply Finset.sum_bij (fun u _ ↦ twiceSectorSpin n u)
  · intro u _
    have hu := twiceSectorSpin_add n u
    exact mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
  · intro a _ b _ hab
    have ha := twiceSectorSpin_add n a
    have hb := twiceSectorSpin_add n b
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_doubledSpins.mp hj
    let u : SpinLevel n := ⟨k, by omega⟩
    refine ⟨u, Finset.mem_univ _, ?_⟩
    have hu := twiceSectorSpin_add n u
    change 2 * k + twiceSectorSpin n u = _ at hu
    omega
  · intro _ _
    rfl
theorem trace_spinProjector_level (n : ℕ+) (u : SpinLevel n) :
    (spinProjector n (twiceSectorSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [trace_spinProjector]
  congr 1
  exact (congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _)
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def spinLevelEnergy (n : ℕ+) (u : SpinLevel n) : ℝ :=
  workingEnergy n (twiceSectorSpin n u / 2)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  let s : ℝ := twiceSectorSpin n u / 2
  let t : ℝ := twiceSectorSpin n v / 2
  change -(s * (s + 1)) / (n : ℕ) = -(t * (t + 1)) / (n : ℕ) at h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he := (div_left_inj' hn).mp h
  have hst : 0 < s + t + 1 := by dsimp [s, t]; positivity
  have hz : (s - t) * (s + t + 1) = 0 := by nlinarith only [he]
  have hsame := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hst.ne')
  have hj : twiceSectorSpin n u = twiceSectorSpin n v := by
    exact_mod_cast (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hsame
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  apply Fin.ext
  omega
private theorem projector_resolution_at (n : ℕ+) (μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) μ =
      ∑ u : SpinLevel n, if spinLevelEnergy n u = μ then spinProjector n (twiceSectorSpin n u)
        else 0 := by
  classical
  rw [PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_cfc_resolution,
    sum_doubledSpins_eq_sum_levels]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : spinLevelEnergy n u = μ
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
theorem workingHamiltonian_eigenspaceProj_level (n : ℕ+) (u : SpinLevel n) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) (spinLevelEnergy n u) =
      spinProjector n (twiceSectorSpin n u) := by
  rw [projector_resolution_at]
  simp [(spinLevelEnergy_injective n).eq_iff]
theorem working_energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 ↔
      ∃ u, spinLevelEnergy n u = μ := by
  let H := workingHamiltonian n
  have hH : H.IsHermitian := (hamiltonians_isHermitian n).2
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz := projector_resolution_at n μ
    simp only [hnone, ite_false, Finset.sum_const_zero] at hz
    change PaperLib.Matrix.eigenspaceProj H μ = 0 at hz
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hμ
    have hz := PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum hμ
    change PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) _ = 0 at hz
    rw [workingHamiltonian_eigenspaceProj_level] at hz
    have htrace := trace_spinProjector_level n u
    rw [hz, Matrix.trace_zero] at htrace
    have hpos := spinSectorDimension_pos u (twiceSectorSpin n u)
    exact (Nat.cast_ne_zero.mpr hpos.ne' : (spinSectorDimension u (twiceSectorSpin n u) : ℂ) ≠ 0)
      htrace.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) :
    SpinLevel n ≃ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 :=
  Equiv.ofBijective
    (fun u ↦ ⟨spinLevelEnergy n u, (working_energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (working_energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
private theorem energies (n : ℕ+) :
    Set.range (Hn_isHermitian n).eigenvalues = Set.range (spinLevelEnergy n) := by
  rw [← (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues,
    HeisenbergPort.Hn_eq_workingHamiltonian, ← energyLevels_eq_spectrum _ (hamiltonians_isHermitian n).2]
  ext μ
  exact working_energy_mem_iff n μ
theorem ground_energy (n : ℕ+) : groundEnergy n = spinLevelEnergy n 0 := by
  change sInf (Set.range _) = _
  rw [energies]
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_range_self 0, ?_⟩
  rintro _ ⟨u,rfl⟩
  unfold spinLevelEnergy workingEnergy
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  have h : twiceSectorSpin n u ≤ twiceSectorSpin n 0 := by simp [twiceSectorSpin]
  have hh : (twiceSectorSpin n u : ℝ) / 2 ≤ (twiceSectorSpin n 0 : ℝ) / 2 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  exact mul_le_mul hh (by linarith only [hh]) (by positivity) (by positivity)
theorem ground_projection_trace {n : ℕ} (hn : 0 < n) :
    Matrix.trace (groundProj n) = (n : ℂ) + 1 := by
  let p : ℕ+ := ⟨n, hn⟩
  change Matrix.trace (specProj (Hn_isHermitian p) (groundEnergy p)) = _
  rw [ground_energy, HeisenbergPort.specProj_cfc, HeisenbergPort.Hn_eq_workingHamiltonian]
  change Matrix.trace (PaperLib.Matrix.eigenspaceProj (workingHamiltonian p) (spinLevelEnergy p 0)) = _
  rw [workingHamiltonian_eigenspaceProj_level, trace_spinProjector_level]
  simp [spinSectorDimension, twiceSectorSpin, spinMultiplicity, p]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent ..
private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]
private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]
theorem pair_rate_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (u v : ℝ) :
    let R := (sig i a u)ᴴ * sig i a v
    Hn n * R - R * Hn n = (-u+v) • R :=
  AtFrequency.mul (AtFrequency.adj (show AtFrequency u (sig i a u) from pauli_frequency i a u))
    (show AtFrequency v (sig i a v) from pauli_frequency i a v)
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem hsAdjoint_trace {n : ℕ} (L : Module.End ℂ (Op n)) (A B : Op n) :
    (Aᴴ * hsAdjoint L B).trace = ((L A)ᴴ * B).trace := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have entry (i j : Fin n → Bool) (z : ℂ) :
      ((Matrix.single i j z)ᴴ * hsAdjoint L B).trace = ((L (Matrix.single i j z))ᴴ * B).trace := by
    simp only [single i j z, map_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp [Matrix.trace_single_mul, hsAdjoint]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, entry]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
private theorem physical_projection (e : ℝ) : specProj (Hn_isHermitian n) e = PaperLib.Matrix.eigenspaceProj (Hn n) e := by
  rw [HeisenbergPort.specProj_cfc]
  rfl
theorem ground_projection_hermitian (n : ℕ) : (groundProj n).IsHermitian := by
  rw [groundProj, physical_projection]
  exact PaperLib.Matrix.isHermitian_eigenspaceProj _ _
theorem rhoInf_state (hn : 0 < n) : IsState (rhoInf n) := by
  have hP : (groundProj n).PosSemidef := by
    rw [groundProj, physical_projection]
    have h := Matrix.posSemidef_conjTranspose_mul_self (PaperLib.Matrix.eigenspaceProj (Hn n) (groundEnergy n))
    simpa only [PaperLib.Matrix.eigenspaceProj_conjTranspose, PaperLib.Matrix.eigenspaceProj_mul_self] using h
  rw [IsState,rhoInf,ground_projection_trace hn]
  refine ⟨hP.smul ?_,?_⟩
  · have e : (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  · rw [trace_smul, ground_projection_trace hn, smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast (by omega : n+1 ≠ 0)
private theorem bottom_le (E : ℝ) (hE : E ∈ specFinset (Hn_isHermitian n)) : groundEnergy n ≤ E := by
  apply csInf_le ((Set.finite_range _).bddBelow)
  simpa [specFinset] using hE
theorem negative_frequency_ground {w : ℝ} (hw : w < 0) (A : Op n) :
    bohrComp (Hn_isHermitian n) A w * groundProj n = 0 := by
  classical
  simp only [bohrComp, Finset.sum_mul, groundProj]
  apply Finset.sum_eq_zero
  intro e' he'
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with h
  · have hne : e ≠ groundEnergy n := by
      intro eq
      have ge := bottom_le e' he'
      linarith
    rw [mul_assoc, physical_projection, physical_projection, physical_projection,
      PaperLib.Matrix.spectral_projectors_orthogonal _ hne, mul_zero]
  · exact zero_mul _
theorem zero_frequency_ground (i : Fin n) (a : Fin 3) : Commute (sig i a 0) (groundProj n) := by
  have eq := pauli_frequency i a 0
  simp only [zero_smul, sub_eq_zero] at eq
  have h : Commute (sig i a 0) (Hn n) := eq.symm
  rw [groundProj,physical_projection]
  exact (PaperLib.Matrix.commute_eigenspaceProj_of_commute h.symm _).symm
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesPort.Radial
open Papers.arxiv_2607_21798 (SpinLevel)
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
noncomputable def excitationNumber (n : ℕ+) : Op n :=
  ∑ u : SpinLevel n, (u.val : ℝ) • spinLevelProjector n u
noncomputable def excitationLoss (n : ℕ+) : Op n :=
  ∑ u : SpinLevel n, excitationRate n u • spinLevelProjector n u
theorem excitationNumber_projector (n : ℕ+) (v : SpinLevel n) :
    excitationNumber n * spinLevelProjector n v = (v.val : ℂ) • spinLevelProjector n v ∧
      spinLevelProjector n v * excitationNumber n = (v.val : ℂ) • spinLevelProjector n v := by
  classical
  constructor <;> simp only [excitationNumber, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, spinLevelProjector_mul, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Complex.coe_smul, Complex.ofReal_natCast]
private theorem excitation_projector_nonneg (n : ℕ+) (u : SpinLevel n) :
    0 ≤ spinLevelProjector n u := by
  have herm : (spinLevelProjector n u)ᴴ = spinLevelProjector n u := by
    change (DaviesMFHeis.Pi n (DaviesPort.gridSpin n u))ᴴ = DaviesMFHeis.Pi n _
    rw [← Hn_eigenspaceProj, PaperLib.Matrix.eigenspaceProj_conjTranspose]
  have h := (Matrix.posSemidef_conjTranspose_mul_self (spinLevelProjector n u)).nonneg
  simpa only [herm,spinLevelProjector_mul,if_pos rfl,if_true] using h
theorem two_excitation_le_loss (n : ℕ+) : (2:ℝ) • excitationNumber n ≤ excitationLoss n := by
  unfold excitationNumber excitationLoss
  rw [Finset.smul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right (excitationRate_lower n u) (excitation_projector_nonneg n u)
theorem excitationNumber_le (n : ℕ+) :
    excitationNumber n ≤ (((n : ℕ) / 2 : ℕ) : ℝ) • (1 : Op n) := by
  have hs : ∑ u : SpinLevel n, spinLevelProjector n u = 1 := DaviesPort.Spin.sum_Pi_grid n
  rw [← hs,Finset.smul_sum,excitationNumber]
  apply Finset.sum_le_sum
  intro u _
  apply smul_le_smul_of_nonneg_right _ (excitation_projector_nonneg n u)
  exact_mod_cast (Nat.le_of_lt_succ u.isLt)
theorem excited_projection_le (n : ℕ+) : 1 - groundProj n ≤ excitationNumber n := by
  classical
  have hg : groundProj n = spinLevelProjector n 0 := by
    rw [groundProj,ground_energy,HeisenbergPort.specProj_cfc]
    exact Hn_eigenspaceProj n (DaviesPort.gridSpin n 0)
  have hs : ∑ u : SpinLevel n, spinLevelProjector n u = 1 := DaviesPort.Spin.sum_Pi_grid n
  have decomposition : (1 : Op n) - groundProj n =
      ∑ u : SpinLevel n, (if u = 0 then (0:ℝ) else 1) • spinLevelProjector n u := by
    rw [← hs,hg]
    simp only [ite_smul,zero_smul,one_smul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : SpinLevel n)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : SpinLevel n))]
    simp only [if_true,add_zero,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro u hu
    rw [if_neg (Finset.mem_erase.mp hu).1]
  rw [decomposition,excitationNumber]
  apply Finset.sum_le_sum
  intro u _
  apply smul_le_smul_of_nonneg_right _ (excitation_projector_nonneg n u)
  split_ifs with h
  · positivity
  · have pos : 0 < u.val := Nat.pos_of_ne_zero (fun z => h (Fin.ext (z.trans (Fin.val_zero _).symm)))
    exact_mod_cast (Nat.succ_le_of_lt pos)
end PhaseDiagram
end
section
namespace DaviesPort.Bandwidth
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
end DaviesPort.Bandwidth
end
section
open Papers.arxiv_2607_21798 (SpinLevel twiceSectorSpin)
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.Radial
namespace PhaseDiagram
def spinNeighbors (n : ℕ+) (u : SpinLevel n) : Finset (SpinLevel n) :=
  Finset.univ.filter fun v => u.val = v.val ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val
theorem pauli_spin_block_zero (n : ℕ+) (i : Fin (n : ℕ)) (a : Fin 3) (u v : SpinLevel n)
    (hv : v ∉ spinNeighbors n u) :
    spinLevelProjector n u * pauliAt i a * spinLevelProjector n v = 0 := by
  have hu := u.isLt
  have hv' := v.isLt
  change u.val < (n : ℕ)/2+1 at hu
  change v.val < (n : ℕ)/2+1 at hv'
  simp only [spinNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
  have hz := Twirl.siteSpin_block_eq_zero_of_nonadjacent i a (twiceSectorSpin n u) (twiceSectorSpin n v)
    (by unfold twiceSectorSpin; omega) (by unfold twiceSectorSpin; omega) (by unfold twiceSectorSpin; omega)
  have hA : pauliAt i a = (2 : ℂ) • spinAt i a := pauli_eq_twice i a
  rw [hA, Matrix.mul_smul, Matrix.smul_mul]
  exact (congrArg ((2 : ℂ) • ·) hz).trans (smul_zero _)
end PhaseDiagram
end
section
open Papers.arxiv_2607_21798 (SpinLevel twiceSectorSpin)
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.Radial
namespace PhaseDiagram
theorem spin_filter_blocks (n : ℕ+) (A : Op n) (c : ℝ → ℂ) :
    bohrFilter (Hn_isHermitian n) c A =
      ∑ u : SpinLevel n, ∑ v : SpinLevel n,
        c (spinLevelEnergy n u - spinLevelEnergy n v) •
          (spinLevelProjector n u * A * spinLevelProjector n v) := by
  classical
  let hH := Hn_isHermitian n
  let S := specFinset hH
  have levels : Papers.arxiv_2607_21798.energyLevels (Hn n) hH = S := by
    apply Finset.coe_injective
    rw [Papers.arxiv_2607_21798.energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [S, specFinset]
  let e : SpinLevel n ≃ S := (spinLevelEnergyEquiv n).trans (Equiv.setCongr (congrArg (↑· : Finset ℝ → Set ℝ) levels))
  have projector (u : SpinLevel n) : specProj hH (e u) = spinLevelProjector n u := by
    change specProj hH (spinLevelEnergy n u) = _
    rw [HeisenbergPort.specProj_cfc]
    exact Hn_eigenspaceProj n _
  have eval (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) :
      ∑ w ∈ bohrFreqs hH, c w • (if u-v = w then specProj hH u * A * specProj hH v else 0) =
        c (u-v) • (specProj hH u * A * specProj hH v) := by
    have hw : u-v ∈ bohrFreqs hH := Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, rfl⟩
    simp [Finset.sum_ite_eq', smul_ite, hw]
  change ∑ w ∈ bohrFreqs hH, c w • (∑ u ∈ S, ∑ v ∈ S, _) = _
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ S, ∑ v ∈ S, c (u-v) • (specProj hH u * A * specProj hH v) := by
      apply Finset.sum_congr rfl; intro u hu
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v hv => eval u v hu hv)
    _ = _ := by
      rw [← Finset.sum_coe_sort]
      apply (e.sum_comp _).symm.trans
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_coe_sort]
      apply (e.sum_comp _).symm.trans
      apply Finset.sum_congr rfl; intro v _
      rw [projector, projector]
      rfl
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
namespace PhaseDiagram
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
noncomputable def pairedGain (A B : J → Matrix d d ℂ) (X : Matrix d d ℂ) := ∑ j, (A j)ᴴ * X * B j
private theorem spectral_pair_gain {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : J → Matrix d d ℂ)
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let D := fun w => ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = w)
    let P := specProj hH
    pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X =
      ∑ q ∈ D μ, ∑ p ∈ D ν, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) (w : ℝ) : bohrComp hH (A j) w = ∑ p ∈ D w, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [pairedGain, jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem frequency_pair_covariant (U : Matrix.unitaryGroup d ℂ) {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (A : J → Matrix d d ℂ) (hHU : Commute H U.val)
    (hT : ∀ Y, (Unitary.conjStarAlgAut ℂ _ U) (jumpTwirl A Y) = jumpTwirl A ((Unitary.conjStarAlgAut ℂ _ U) Y))
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ U
    φ (pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X) =
      pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) (φ X) := by
  intro φ
  change ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y) at hT
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by rw [specProj_cfc]; exact hHU.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [spectral_pair_gain, spectral_pair_gain, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]
end PhaseDiagram
end
section
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensor (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensor_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem tensor_adjoint (A : Fin n → Matrix Bool Bool ℂ) :
    (tensor A)ᴴ = tensor (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply]
private theorem siteOp_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensor (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensor, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
private theorem tensor_update_apply (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (B : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensor (Function.update A i B) x y =
      (∏ j ∈ Finset.univ.erase i, A j (x j) (y j)) * B (x i) (y i) := by
  unfold tensor
  rw [Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private noncomputable def depolarize (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (B.trace / 2) • 1 - (1 / 4 : ℂ) • B
private theorem local_conjugations (B : Matrix Bool Bool ℂ) :
    ∑ a : Fin 3, ((1 / 2 : ℂ) • pauli a) * (B * ((1 / 2 : ℂ) • pauli a)) = depolarize B := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Fin.sum_univ_three, depolarize, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_bool, pauli, Matrix.one_apply, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
private theorem twirl_tensor (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (tensor A) = ∑ i, tensor (Function.update A i (depolarize (A i))) := by
  simp only [pauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  have conjugate (a : Fin 3) : spinAt i a * (tensor A * spinAt i a) =
      tensor (Function.update A i (((1/2 : ℂ) • pauli a) * (A i * ((1/2 : ℂ) • pauli a)))) := by
    rw [spinAt, siteOp_tensor, tensor_mul, tensor_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [conjugate]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensor_update_apply, ← Finset.mul_sum]
  congr 1
  simpa only [Matrix.sum_apply] using congrFun (congrFun (local_conjugations (A i)) (x i)) (y i)
private theorem depolarize_covariant (U : Matrix.specialUnitaryGroup Bool ℂ) (B : Matrix Bool Bool ℂ) :
    depolarize ((U : Matrix Bool Bool ℂ) * B * (U : Matrix Bool Bool ℂ)ᴴ) =
      (U : Matrix Bool Bool ℂ) * depolarize B * (U : Matrix Bool Bool ℂ)ᴴ := by
  let g : Matrix Bool Bool ℂ := U
  have h₁ : gᴴ * g = 1 := U.property.1.1
  have h₂ : g * gᴴ = 1 := U.property.1.2
  change depolarize (g * B * gᴴ) = g * depolarize B * gᴴ
  rw [depolarize, Matrix.trace_mul_cycle, h₁, one_mul, depolarize]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Matrix.smul_mul, h₂]
private theorem perm_conjugate_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X * (permU π)ᴴ) x y = X (x ∘ π) (y ∘ π) := by
  have mul_left (x z : Fin n → Bool) : (permU π * X) x z = X (x ∘ π) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
    · simp [permU, Function.comp_def]
    · intro w _ hw
      have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
      simp [permU, h]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · rw [mul_left]
    simp [Matrix.conjTranspose_apply, permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, y k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [Matrix.conjTranspose_apply, permU, h]
  · simp
private theorem delta_tensor (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    Delta g π (tensor A) = tensor (fun i ↦ g * A (π.symm i) * gᴴ) := by
  have hp : permU π * tensor A * (permU π)ᴴ = tensor (fun i ↦ A (π.symm i)) := by
    ext x y
    rw [perm_conjugate_apply]
    change (∏ i, A i (x (π i)) (y (π i))) = ∏ i, A (π.symm i) (x i) (y i)
    simpa using Equiv.prod_comp π (fun i ↦ A (π.symm i) (x i) (y i))
  change (tensor (fun _ ↦ g) * permU π) * tensor A * (tensor (fun _ ↦ g) * permU π)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = tensor (fun _ : Fin n ↦ g) * (permU π * tensor A * (permU π)ᴴ) *
          (tensor (fun _ : Fin n ↦ g))ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hp, tensor_adjoint, tensor_mul, tensor_mul]
private theorem commute_tensor (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (Delta U.val π (tensor A)) = Delta U.val π (pauliTwirl n (tensor A)) := by
  rw [delta_tensor, twirl_tensor, twirl_tensor, map_sum]
  rw [← Equiv.sum_comp π (fun i ↦ tensor (Function.update (fun k ↦ U.val * A (π.symm k) * U.valᴴ)
    i (depolarize (U.val * A (π.symm i) * U.valᴴ))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_tensor, π.symm_apply_apply, depolarize_covariant]
  congr 1
  funext j
  by_cases h : j = π i
  · simp [h]
  · have hj : π.symm j ≠ i := fun he ↦ h (by rw [← he, π.apply_symm_apply])
    simp [h, hj]
private theorem tensor_single (x y : Fin n → Bool) :
    tensor (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y 1 := by
  ext a b
  classical
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl,rfl⟩
    simp [tensor, Matrix.single]
  · have hi : ∃ i, x i ≠ a i ∨ y i ≠ b i := by
      by_contra! hg
      exact h ⟨funext fun i ↦ (hg i).1, funext fun i ↦ (hg i).2⟩
    obtain ⟨i,hi⟩ := hi
    rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    change (∏ j, Matrix.single (x j) (y j) (1 : ℂ) (a j) (b j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ha | hb <;> simp_all
theorem lemma_B_4 (n : ℕ) (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op n) :
    pauliTwirl n (Delta U.val σ X) = Delta U.val σ (pauliTwirl n X) := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry (i j : Fin n → Bool) (z : ℂ) :
      pauliTwirl n (Delta U.val σ (Matrix.single i j z)) =
        Delta U.val σ (pauliTwirl n (Matrix.single i j z)) := by
    rw [single, ← tensor_single]
    simp only [map_smul, commute_tensor U σ]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, hentry]
end DaviesPort.TwirlCovariance
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem disjoint_product {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    (siteOp i A * siteOp j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  let z := Function.update x i (y i)
  have hx : ∀ k, k ≠ i → x k = z k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
  have hz : (∀ k, k ≠ j → z k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    constructor
    · intro h k hi hj
      rw [hx k hi, h k hj]
    · intro h k hj
      by_cases hi : k = i
      · simp [hi,z]
      · simpa [z,hi] using h k hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [siteOp, Matrix.of_apply, if_pos hx, hz]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k <;> simp [h,z,hij.symm]
  · intro w _ hw
    simp only [siteOp, Matrix.of_apply]
    split_ifs with ha hb hb
    · exfalso
      apply hw
      funext k
      by_cases hi : k = i
      · simpa [hi,z] using hb i hij
      · simpa [z,hi] using (ha k hi).symm
    all_goals simp
  · simp
private theorem halfPauli_contraction (a b c d : Bool) :
    ∑ k : Fin 3, (((1 / 2 : ℂ) • pauli k) a b) * (((1 / 2 : ℂ) • pauli k) c d) =
      (if a = d ∧ c = b then 1/2 else 0 : ℂ) - (if a = b ∧ c = d then 1/4 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three, pauli, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
theorem pair_spin {i j : Fin n} (hij : i ≠ j) :
    ∑ a, spinAt i a * spinAt j a = (1 / 2 : ℂ) • swapOp i j - (1 / 4 : ℂ) • (1 : Op n) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [spinAt, disjoint_product hij]
  have hs : (∀ k, x k = y ((Equiv.swap i j)⁻¹ k)) ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y j ∧ x j = y i := by
    simp only [Equiv.swap_inv]
    constructor
    · intro h
      exact ⟨fun k hi hj ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h k,
        by simpa using h i, by simpa using h j⟩
    · rintro ⟨h,hi,hj⟩ k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using h k h₁ h₂
  have he : x = y ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      exact h k h₁ h₂
  conv_rhs => simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, permU,
    Matrix.of_apply, Matrix.one_apply, hs, he]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, halfPauli_contraction]
    have ho : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ True := iff_true_intro h
    simp only [ho, true_and]
    split_ifs <;> ring
  · simp [h]
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)
theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp
theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]
theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]
theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]
theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]
theorem tensorPow_commutes_permU (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (tensorPow n g) (permU π) := by
  change _ * _ = _ * _
  ext x y
  rw [permU_mul_left, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def, tensorPow]
    simpa using (Equiv.prod_comp π (fun i ↦ g (x i) (y (π.symm i)))).symm
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]
theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))
private theorem sum_local_spins (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
  simp only [Stot, spinAt_eq_half, Finset.smul_sum]
private theorem casimir_pairs (n : ℕ) :
    S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
  simp only [S2tot, ← sum_local_spins, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem tensorPow_commutes_casimir (n : ℕ) (g : Matrix Bool Bool ℂ) :
    Commute (tensorPow n g) (S2tot n) := by
  rw [casimir_pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin h]
    exact ((tensorPow_commutes_permU g (Equiv.swap i j)).smul_right _).sub_right
      ((Commute.one_right _).smul_right _)
theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)
theorem Hn_commutes (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (Hn n) (tensorPow n g * permU π) :=
  ((tensorPow_commutes_casimir n g).symm.mul_right (permU_commutes_casimir π).symm).smul_left _
theorem symmetry_unitary (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow n U.val * permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (permU_unitary π)
noncomputable def symmetryRep (n : ℕ) :
    Matrix.specialUnitaryGroup Bool ℂ × Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun p := ⟨tensorPow n p.1.val * permU p.2, symmetry_unitary p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change tensorPow n 1 * permU 1 = 1
    rw [tensorPow_one, permU_one, one_mul]
  map_mul' p q := by
    apply Subtype.ext
    change tensorPow n (p.1.val * q.1.val) * permU (p.2 * q.2) =
      (tensorPow n p.1.val * permU p.2) * (tensorPow n q.1.val * permU q.2)
    rw [← tensorPow_mul, ← permU_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (tensorPow n q.1.val), (tensorPow_commutes_permU q.1.val p.2).eq,
      mul_assoc]
end DaviesPort.SpinSymmetry
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}
abbrev PhaseCovariant (T : Module.End ℂ (Op n)) : Prop := ∀ (g : Matrix.specialUnitaryGroup Bool ℂ)
    (π : Equiv.Perm (Fin n)) (X : Op n), T (Delta g.val π X) = Delta g.val π (T X)
private abbrev atom (n : ℕ) (j : Fin n × Fin 3) : Op n := pauliAt j.1 j.2
private theorem raw_gain (X : Op n) : jumpTwirl (atom n) X = (4:ℂ) • pauliTwirl n X := by
  simp only [atom, jumpTwirl, Fintype.sum_prod_type, pauliTwirl, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Finset.smul_sum,
    DaviesMissionPort.spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (pauliAt_isHermitian _ _).eq, mul_assoc]
  norm_num
theorem pauli_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) (X : Op n) :
    jumpTwirl (atom n) (Delta g.val π X) = Delta g.val π (jumpTwirl (atom n) X) := by
  rw [raw_gain, raw_gain, map_smul, lemma_B_4]
noncomputable def frequencyTransition (k : ℝ → ℝ → ℂ) (n : ℕ) : Module.End ℂ (Op n) :=
  ∑ j : Fin n × Fin 3, ∑ ν ∈ bohr n, ∑ μ ∈ bohr n,
    k ν μ • conjMap (sig j.1 j.2 ν)ᴴ (sig j.1 j.2 μ)
theorem frequency_apply (k : ℝ → ℝ → ℂ) (X : Op n) : frequencyTransition k n X =
    ∑ ν ∈ bohr n, ∑ μ ∈ bohr n, k ν μ • pairedGain
      (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X := by
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply, pairedGain, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
theorem fixed_pair_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (ν μ : ℝ) (X : Op n) :
    pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) (Delta g.val π X) =
      Delta g.val π (pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X) := by
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have base (Y : Op n) : φ (jumpTwirl (atom n) Y) = jumpTwirl (atom n) (φ Y) :=
    (pauli_gain_covariant g π Y).symm
  exact (frequency_pair_covariant U (Hn_isHermitian n) (atom n) (Hn_commutes _ _) base ν μ X).symm
theorem frequency_transition_covariant (k : ℝ → ℝ → ℂ) (n : ℕ) : PhaseCovariant (frequencyTransition k n) := by
  intro g π X
  simp only [frequency_apply, map_sum, map_smul, fixed_pair_gain_covariant]
theorem coherent_transition (h : ℝ → ℂ) : transC h n = frequencyTransition (fun ν μ => star (h ν) * h μ) n := by
  classical
  ext1 X
  simp only [transC, frequencyTransition, Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  change (sigFilter h i a)ᴴ * X * sigFilter h i a = _
  simp only [sigFilter, bohrFilter, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sig, bohr, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  simp only [mul_comm (h _) (star (h _))]
theorem davies_transition (h : ℝ → ℝ) : transD h n = frequencyTransition (fun ν μ => if μ = ν then (h ν : ℂ) else 0) n := by
  classical
  simp only [transD, frequencyTransition, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro ν hν
  rw [Finset.sum_eq_single ν]
  · simp [sandwich]
  · intro μ _ hμ; simp [hμ]
  · exact fun h => (h hν).elim
theorem lindblad_covariant (T : Module.End ℂ (Op n)) (h : PhaseCovariant T) : PhaseCovariant (lindbladOf T) := by
  intro g π X
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hs (Y : Op n) : T (φ Y) = φ (T Y) := h _ _ _
  have ho := hs 1
  rw [map_one] at ho
  change T (φ X) - (1/2 : ℂ) • (T 1 * φ X + φ X * T 1) = φ (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  rw [map_sub, map_smul, map_add, map_mul, map_mul, ← ho, hs]
end PhaseDiagram
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
theorem permutation_sector_commutes {n : ℕ} : Pn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • S2tot n)
  apply Commute.smul_right
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot, spinAt_eq_half, Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot, ← spinsum, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pair_spin hij.ne]
    exact ((show Commute X (swapOp i j) from hX i j hij).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin hji.ne', show swapOp i j = swapOp j i by rw [swapOp, swapOp, Equiv.swap_comm]]
    exact ((show Commute X (swapOp j i) from hX j i hji).smul_right _).sub_right ((Commute.one_right _).smul_right _)
end MFHeisGibbs
end
section
open Matrix MFHeisGibbs DaviesPort.SpinSymmetry
namespace PhaseDiagram
variable {n : ℕ}
theorem covariant_rate_commutes (T : Op n → Op n)
    (h : ∀ (π : Equiv.Perm (Fin n)) X, T (Delta 1 π X) = Delta 1 π (T X)) : Commute (Hn n) (T 1) := by
  apply Commute.symm
  apply permutation_sector_commutes
  intro i j _
  let P := permU (Equiv.swap i j)
  have hu := permU_unitary (Equiv.swap i j)
  have h1 : P * Pᴴ = 1 := hu.2
  have h2 : Pᴴ * P = 1 := hu.1
  have e := h (Equiv.swap i j) 1
  change T ((tensorPow n 1 * P) * 1 * (tensorPow n 1 * P)ᴴ) = (tensorPow n 1 * P) * T 1 * (tensorPow n 1 * P)ᴴ at e
  rw [tensorPow_one, one_mul, mul_one, h1] at e
  change T 1 * P = P * T 1
  simpa [mul_assoc, h2] using congrArg (· * P) e
theorem fixed_pair_rate_commutes (n : ℕ) (u v : ℝ) :
    Commute (Hn n) (∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v) := by
  let T := pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 u) (fun j : Fin n × Fin 3 => sig j.1 j.2 v)
  have h := covariant_rate_commutes T fun π X => fixed_pair_gain_covariant (1 : Matrix.specialUnitaryGroup Bool ℂ) π u v X
  simpa [T, pairedGain, Fintype.sum_prod_type] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem offdiagonal_rate_zero {n : ℕ} {u v : ℝ} (huv : u ≠ v) :
    ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v = 0 := by
  let R := ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v
  have freq : Hn n * R - R * Hn n = (-u+v) • R := by
    simp only [R, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp_rw [pair_rate_frequency]
  have e := (fixed_pair_rate_commutes n u v).eq
  change Hn n * R = R * Hn n at e
  rw [e, sub_self] at freq
  exact (smul_eq_zero.mp freq.symm).resolve_left (by intro h; apply huv; linarith)
theorem sig_reflect {n : ℕ} (i : Fin n) (a : Fin 3) (u : ℝ) :
    sig i a (-u) = (sig i a u)ᴴ := by
  simp only [sig, mission_bohr_component, bohrComponent]
  have h := sectorComponent_adjoint (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ))
    (fun μ => PaperLib.Matrix.eigenspaceProj (Hn n) μ.val)
    (fun μ => PaperLib.Matrix.isHermitian_eigenspaceProj (Hn n) μ.val) (pauliAt i a) u
  rw [(pauliAt_isHermitian i a).eq] at h
  exact h.symm
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesPort.Radial
open Papers.arxiv_2607_21798 (SpinLevel)
namespace PhaseDiagram
theorem filtered_block (n : ℕ+) (h : ℝ → ℂ) (A : Op n) (u v : SpinLevel n) :
    spinLevelProjector n v * bohrFilter (Hn_isHermitian n) h A * spinLevelProjector n u =
    h (spinLevelEnergy n v - spinLevelEnergy n u) •
      (spinLevelProjector n v * A * spinLevelProjector n u) := by
  classical
  rw [spin_filter_blocks]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have term (r s : SpinLevel n) :
      spinLevelProjector n v * (spinLevelProjector n r * A * spinLevelProjector n s) *
          spinLevelProjector n u =
        (if r = v then (if s = u then spinLevelProjector n v * A * spinLevelProjector n u else 0) else 0) := by
    rw [← mul_assoc (spinLevelProjector n v) (spinLevelProjector n r * A),
      ← mul_assoc (spinLevelProjector n v) (spinLevelProjector n r),
      mul_assoc _ (spinLevelProjector n s),spinLevelProjector_mul,spinLevelProjector_mul]
    by_cases hr : r = v <;> by_cases hs : s = u <;> simp [hr,hs,Ne.symm]
  simp only [term,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.mem_univ, if_true]
theorem excitation_bohr_block (n : ℕ+) {w : ℝ} (hw : w ∈ bohr n) (i : Fin (n:ℕ)) (a : Fin 3)
    (u v : SpinLevel n) :
    spinLevelProjector n v * sig i a w * spinLevelProjector n u =
      if spinLevelEnergy n v - spinLevelEnergy n u = w
      then spinLevelProjector n v * pauliAt i a * spinLevelProjector n u else 0 := by
  classical
  let h := fun t : ℝ => if t=w then (1:ℂ) else 0
  have select : bohrFilter (Hn_isHermitian n) h (pauliAt i a) = sig i a w := by
    change (∑ t ∈ bohr n, h t • sig i a t) = sig i a w
    rw [Finset.sum_eq_single_of_mem w hw]
    · simp [h]
    · intro t _ ht; simp [h,ht]
  have e := filtered_block n h (pauliAt i a) u v
  simpa only [select,h,ite_smul,one_smul,zero_smul] using e
noncomputable def sectorPauliGain (n : ℕ+) (u v : SpinLevel n) : Op n :=
  ∑ i : Fin (n:ℕ), ∑ a : Fin 3,
    spinLevelProjector n u * (pauliAt i a * spinLevelProjector n v * pauliAt i a) * spinLevelProjector n u
theorem transition_projector_block (n : ℕ+) (k : ℝ → ℝ → ℂ) (u v : SpinLevel n) :
    spinLevelProjector n u * frequencyTransition k n (spinLevelProjector n v) * spinLevelProjector n u =
      k (spinLevelEnergy n v-spinLevelEnergy n u) (spinLevelEnergy n v-spinLevelEnergy n u) •
        sectorPauliGain n u v := by
  classical
  unfold sectorPauliGain
  let P := spinLevelProjector n
  let w := spinLevelEnergy n v - spinLevelEnergy n u
  have hP (r : SpinLevel n) : (P r)ᴴ = P r := by
    change (DaviesMFHeis.Pi n (DaviesPort.gridSpin n r))ᴴ = DaviesMFHeis.Pi n _
    rw [← Hn_eigenspaceProj,PaperLib.Matrix.eigenspaceProj_conjTranspose]
  have square : P v * P v = P v := by rw [spinLevelProjector_mul,if_pos rfl]
  have gram (A B : Op n) :
      (P v * A * P u)ᴴ * (P v * B * P u) = P u * (Aᴴ * P v * B) * P u := by
    simp only [conjTranspose_mul, hP, mul_assoc]
    rw [← mul_assoc (P v) (P v), square]
  have hw : w ∈ bohr n := by
    unfold bohr bohrFreqs
    apply Finset.mem_image.mpr
    refine ⟨(spinLevelEnergy n v,spinLevelEnergy n u), Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
    all_goals
      change _ ∈ Papers.arxiv_2607_21798.energyLevels (Hn n) (Hn_isHermitian n)
      rw [energy_mem_iff]; exact ⟨_,rfl⟩
  have pair (r s : ℝ) (hr : r ∈ bohr n) (hs : s ∈ bohr n) (i : Fin (n:ℕ)) (a : Fin 3) :
      P u * ((sig i a r)ᴴ * P v * sig i a s) * P u =
        if w = r then (if w = s then P u * (pauliAt i a * P v * pauliAt i a) * P u else 0) else 0 := by
    rw [← gram]
    change (spinLevelProjector n v * sig i a r * spinLevelProjector n u)ᴴ *
      (spinLevelProjector n v * sig i a s * spinLevelProjector n u) = _
    rw [excitation_bohr_block n hr i a u v,excitation_bohr_block n hs i a u v]
    change (if w = r then P v * pauliAt i a * P u else 0)ᴴ *
      (if w = s then P v * pauliAt i a * P u else 0) = _
    by_cases h₁ : w = r
    · simp only [if_pos h₁]
      by_cases h₂ : w = s
      · simp only [if_pos h₂]
        simpa only [(pauliAt_isHermitian i a).eq] using gram (pauliAt i a) (pauliAt i a)
      · simp only [if_neg h₂,mul_zero]
    · simp only [if_neg h₁,conjTranspose_zero,zero_mul]
  dsimp only [P] at pair
  rw [frequency_apply]
  simp only [pairedGain, Fintype.sum_prod_type, Finset.mul_sum,Finset.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul]
  rw [Finset.sum_eq_single_of_mem w hw]
  · rw [Finset.sum_eq_single_of_mem w hw]
    · simp only [pair w w hw hw, if_true]
      rfl
    · intro s hs hsw
      simp only [pair w s hw hs, if_true,if_neg hsw.symm,Finset.sum_const_zero,smul_zero]
  · intro r hr hrw
    apply Finset.sum_eq_zero
    intro s hs
    simp only [pair r s hr hs, if_neg hrw.symm, Finset.sum_const_zero,smul_zero]
theorem excitation_drift_block (n : ℕ+) (k : ℝ → ℝ → ℂ) (u : SpinLevel n) :
    spinLevelProjector n u * lindbladOf (frequencyTransition k n) (excitationNumber n) * spinLevelProjector n u =
      ∑ v : SpinLevel n, (((v.val : ℂ) - u.val) *
        k (spinLevelEnergy n v-spinLevelEnergy n u) (spinLevelEnergy n v-spinLevelEnergy n u)) •
          sectorPauliGain n u v := by
  classical
  let P := spinLevelProjector n
  let T := frequencyTransition k n
  let K := excitationNumber n
  have hP : ∑ v, P v = 1 := DaviesPort.Spin.sum_Pi_grid n
  have hK : K = ∑ v, (v.val : ℂ) • P v := by rfl
  have hR := (excitationNumber_projector n u).1
  have hL := (excitationNumber_projector n u).2
  have norm (A : Op n) : P u * (A*K + K*A) * P u = (2*(u.val:ℂ)) • (P u * A * P u) := by
    have right : P u * (A*K) * P u = (u.val:ℂ) • (P u*A*P u) := by
      change P u * (A * excitationNumber n) * P u = _
      simp only [P, mul_assoc, hR, Matrix.mul_smul]
    have left : P u * (K*A) * P u = (u.val:ℂ) • (P u*A*P u) := by
      change P u * (excitationNumber n * A) * P u = _
      rw [← mul_assoc, hL, Matrix.smul_mul, Matrix.smul_mul]
    rw [mul_add,add_mul,right,left,← add_smul,two_mul]
  change P u * (T K - (1/2:ℂ) • (T 1 * K + K * T 1)) * P u = _
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,norm,smul_smul,
    show (1/2:ℂ)*(2*(u.val:ℂ)) = u.val by ring]
  have sum (v : SpinLevel n) := transition_projector_block n k u v
  change P u * T K * P u - (u.val:ℂ) • (P u * T 1 * P u) = _
  rw [hK,← hP]
  simp only [map_sum,map_smul,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro v _
  change (v.val:ℂ) • (P u * T (P v) * P u) - (u.val:ℂ) • (P u * T (P v) * P u) = _
  rw [← sub_smul,sum v,smul_smul]
private theorem excitation_energy_strictMono (n : ℕ+) : StrictMono (spinLevelEnergy n) := by
  intro v u hvu
  have hv : 0 ≤ DaviesPort.gridSpin n u := by unfold DaviesPort.gridSpin; positivity
  have hs : DaviesPort.gridSpin n u < DaviesPort.gridSpin n v := by
    rw [DaviesPort.gridSpin_eq,DaviesPort.gridSpin_eq]
    have h : (v.val : ℝ) < u.val := by exact_mod_cast hvu
    linarith
  change -(DaviesPort.gridSpin n v * (DaviesPort.gridSpin n v + 1)) / (n : ℕ) <
    -(DaviesPort.gridSpin n u * (DaviesPort.gridSpin n u + 1)) / (n : ℕ)
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  nlinarith only [hs,mul_self_lt_mul_self hv hs]
private theorem sectorPauliGain_zero (n : ℕ+) (u v : SpinLevel n) (h : v ∉ spinNeighbors n u) :
    sectorPauliGain n u v = 0 := by
  unfold sectorPauliGain
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro a _
  rw [← mul_assoc _ (pauliAt i a * spinLevelProjector n v),
    ← mul_assoc _ (pauliAt i a),pauli_spin_block_zero n i a u v h,zero_mul,zero_mul]
theorem cold_excitation_drift_block (n : ℕ+) (k : ℝ → ℝ → ℂ) (c : ℂ)
    (down : ∀ w < 0, k w w = c) (up : ∀ w > 0, k w w = 0) (u : SpinLevel n) :
    spinLevelProjector n u * lindbladOf (frequencyTransition k n) (excitationNumber n) * spinLevelProjector n u =
      (-c * (excitationRate n u : ℂ)) • spinLevelProjector n u := by
  classical
  rw [excitation_drift_block]
  let F := fun v : SpinLevel n => ((v.val : ℂ)-u.val) *
      k (spinLevelEnergy n v-spinLevelEnergy n u) (spinLevelEnergy n v-spinLevelEnergy n u)
  change ∑ v, F v • sectorPauliGain n u v = _
  have away (v : SpinLevel n) (h : u.val ≠ v.val+1) : F v • sectorPauliGain n u v = 0 := by
    rcases lt_trichotomy v u with huv|rfl|huv
    · have hne : v ∉ spinNeighbors n u := by
        simp only [spinNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv : v.val < u.val := huv
        omega
      rw [sectorPauliGain_zero n u v hne,smul_zero]
    · simp [F]
    · simp [F,up _ (sub_pos.mpr (excitation_energy_strictMono n huv))]
  by_cases hu : u = 0
  · subst u
    rw [Finset.sum_eq_zero (fun v _ => away v (by simp)),excitationRate_ground]
    simp
  have hpos : 0 < u.val := Nat.pos_of_ne_zero (fun z => hu (Fin.ext (z.trans (Fin.val_zero _).symm)))
  let v : SpinLevel n := ⟨u.val-1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩
  have step : u.val = v.val+1 := by dsimp [v]; omega
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · have hlt : v < u := by change v.val < u.val; omega
    have hcomplex : (u.val : ℂ) = v.val + 1 := by exact_mod_cast step
    have hgain : sectorPauliGain n u v = (excitationRate n u : ℂ) • spinLevelProjector n u :=
      excitation_gain n u v step
    rw [hgain,smul_smul]
    dsimp only [F]
    rw [down _ (sub_neg.mpr (excitation_energy_strictMono n hlt)),hcomplex]
    congr 1; ring
  · intro r _ hrv
    exact away r (by intro hr; apply hrv; exact Fin.ext (by omega))
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesPort.Radial DaviesPort.SpinSymmetry
open Papers.arxiv_2607_21798 (SpinLevel)
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
private theorem commute_spinLevel {n : ℕ+} {X : Op n} (h : Commute (Hn n) X) (u : SpinLevel n) :
    Commute (spinLevelProjector n u) X := by
  change Commute (DaviesMFHeis.Pi n (DaviesPort.gridSpin n u)) X
  rw [← Hn_eigenspaceProj,PaperLib.Matrix.eigenspaceProj_def]
  exact h.cfc_real _
private theorem excitation_image_commutes (n : ℕ+) (L : Module.End ℂ (Op n)) (h : PhaseCovariant L) :
    Commute (Hn n) (L (excitationNumber n)) := by
  let K := excitationNumber n
  apply Commute.symm
  apply permutation_sector_commutes
  intro i j _
  let π := Equiv.swap i j
  let U := permU π
  have hu := permU_unitary π
  have h1 : U * Uᴴ = 1 := hu.2
  have h2 : Uᴴ * U = 1 := hu.1
  have hk : Commute U K := by
    apply Commute.sum_right
    intro u _
    exact ((commute_spinLevel ((permU_commutes_casimir π).symm.smul_left _) u).symm).smul_right _
  have e := h 1 π K
  change L ((tensorPow n 1 * U) * K * (tensorPow n 1 * U)ᴴ) =
    (tensorPow n 1 * U) * L K * (tensorPow n 1 * U)ᴴ at e
  rw [tensorPow_one,one_mul,hk.eq,mul_assoc,h1,mul_one] at e
  change L K * U = U * L K
  simpa only [mul_assoc,h2,mul_one] using congrArg (· * U) e
theorem excitation_drift_of_cold_kernel (n : ℕ+) (k : ℝ → ℝ → ℂ) (c : ℂ)
    (down : ∀ w < 0, k w w = c) (up : ∀ w > 0, k w w = 0) :
    lindbladOf (frequencyTransition k n) (excitationNumber n) = -c • excitationLoss n := by
  let L := lindbladOf (frequencyTransition k n)
  let Y := L (excitationNumber n)
  let P := spinLevelProjector n
  have comm : Commute (Hn n) Y := excitation_image_commutes n L
    (lindblad_covariant _ (frequency_transition_covariant k n))
  have hs : ∑ u, P u = 1 := DaviesPort.Spin.sum_Pi_grid n
  have diag (u : SpinLevel n) : P u * Y = P u * Y * P u := by
    have sum := commute_spinLevel comm u
    change P u * Y = P u * Y * P u
    rw [mul_assoc,sum.symm.eq,← mul_assoc]
    rw [spinLevelProjector_mul,if_pos rfl]
  change Y = _
  calc
    Y = (∑ u, P u) * Y := by rw [hs,one_mul]
    _ = ∑ u, P u * Y * P u := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun u _ => diag u)
    _ = _ := by
      simp only [excitationLoss,Finset.smul_sum,← Complex.coe_smul,smul_smul]
      apply Finset.sum_congr rfl
      intro u _
      exact cold_excitation_drift_block n k c down up u
theorem cold_excitation_drift (n : ℕ+) (c₀ cm b : ℝ) :
    LCinf c₀ cm n (excitationNumber n) = -((cm:ℂ)^2) • excitationLoss n ∧
    LDinf c₀ cm n (excitationNumber n) = -((cm:ℂ)^2) • excitationLoss n ∧
    LFinf cm b n (excitationNumber n) = -((cm:ℂ)^2) • excitationLoss n := by
  unfold LCinf LDinf LFinf
  rw [coherent_transition,davies_transition,davies_transition]
  refine ⟨?_,?_,?_⟩ <;> apply excitation_drift_of_cold_kernel <;> intro w hw
  all_goals simp [fInf,hw,hw.not_gt,hw.ne',pow_two]
theorem cold_excitation_drift_le (n : ℕ+) (c₀ cm b : ℝ) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n) :
    L (excitationNumber n) ≤ (-(2 * cm^2) : ℝ) • excitationNumber n := by
  obtain ⟨hC,hD,hF⟩ := cold_excitation_drift n c₀ cm b
  have h : L (excitationNumber n) = -(cm^2 : ℝ) • excitationLoss n := by
    rw [← Complex.coe_smul]
    push_cast
    rcases hL with rfl|rfl|rfl
    · exact hC
    · exact hD
    · exact hF
  rw [h]
  have order := neg_le_neg (smul_le_smul_of_nonneg_left (two_excitation_le_loss n) (sq_nonneg cm))
  simpa only [neg_smul,smul_smul,mul_comm (cm^2) 2] using order
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem kms_comm_adjoint {n : ℕ} (β : ℝ) (A X Y : Op n) (hA : Aᴴ = A)
    (h : Commute (rhoPow β (1/2) n) A) :
    kmsInner β (MFHeisGibbs.comm A X) Y = kmsInner β X (MFHeisGibbs.comm A Y) := by
  let R := rhoPow β (1/2) n
  change (R * (A*X-X*A)ᴴ * R * Y).trace = (R * Xᴴ * R * (A*Y-Y*A)).trace
  simp only [conjTranspose_sub, conjTranspose_mul, hA, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
  apply congrArg₂ (· - ·)
  · simp only [mul_assoc]
    rw [h.symm.left_comm]
  · simp only [mul_assoc]
    rw [h.left_comm, Matrix.trace_mul_comm A]
    simp only [R, mul_assoc]
end PhaseDiagram
end
section
namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder
@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem variational_RankSpectrum_adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := adL (Stot n a)
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesMissionPort
open scoped InnerProductSpace MatrixOrder ComplexOrder
namespace PhaseDiagram.Casimir
variable {n : ℕ}
theorem cad_eq (n : ℕ) : Cad n = (-2 : ℂ) • Lsu2 n := by
  simp only [Cad, Lsu2, Finset.smul_sum, smul_smul, show (-2 : ℂ) * (-(1/2)) = 1 by norm_num,
    one_smul, pow_two, Module.End.mul_eq_comp, adL]
private theorem adjoint_spin (β : ℝ) (a : Fin 3) (X Y : Op n) :
    kmsInner β (adL (Stot n a) X) Y = kmsInner β X (adL (Stot n a) Y) :=
  kms_comm_adjoint β _ X Y (Stot_isHermitian n a).eq (rhoPow_commutes_Stot n β _ a)
private theorem cad_apply (X : Op n) :
    Cad n X = ∑ a, adL (Stot n a) (adL (Stot n a) X) := by
  simp [Cad, adL, pow_two, Module.End.mul_eq_comp, LinearMap.sum_apply]
private theorem polarized (β : ℝ) (X Y : Op n) : kmsInner β X (Cad n Y) =
    ∑ a, kmsInner β (adL (Stot n a) X) (adL (Stot n a) Y) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change inner ℂ X (Cad n Y) = _
  rw [cad_apply, inner_sum]
  exact Finset.sum_congr rfl fun a _ => (adjoint_spin β a X _).symm
theorem form (β : ℝ) (X : Op n) : kmsInner β X (Cad n X) =
    ((∑ a : Fin 3, kmsNormSq β (comm (Stot n a) X) : ℝ) : ℂ) := by
  rw [polarized, Complex.ofReal_sum]
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  apply Finset.sum_congr rfl
  intro a _
  let Z := adL (Stot n a) X
  change inner ℂ Z Z = ((inner ℂ Z Z).re : ℂ)
  exact (inner_self_ofReal_re (𝕜 := ℂ) Z).symm
private theorem normSq_nonneg (β : ℝ) (X : Op n) : 0 ≤ kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change 0 ≤ (inner ℂ X X).re
  exact inner_self_nonneg (𝕜 := ℂ)
theorem positive (β : ℝ) (X : Op n) :
    0 ≤ (kmsInner β X (Cad n X)).re ∧ (kmsInner β X (Cad n X)).im = 0 := by
  rw [form]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact Finset.sum_nonneg fun _ _ => normSq_nonneg _ _
end PhaseDiagram.Casimir
open PhaseDiagram.Casimir
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdHeat
theorem superMatrix_apply {n : ℕ} (A : Module.End ℂ (Op n)) (X : Op n)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    ∑ q, superMatrix A p q * X q.1 q.2 = A X p.1 p.2 := by
  classical
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.sum_apply,Fintype.sum_prod_type,superMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
open scoped Matrix.Norms.Operator in
theorem schrodFlow_eigenmode {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ)
    (X : Op n) (c : ℂ) (hX : hsAdjoint L X = c • X) :
    schrodFlow L t X = Complex.exp ((t:ℂ)*c) • X := by
  classical
  let A := (t:ℂ) • superMatrix (hsAdjoint L)
  let P : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun p _ => X p.1 p.2
  have h : A * P = ((t:ℂ)*c) • P := by
    dsimp only [A]
    rw [Matrix.smul_mul]
    ext i j
    change (t:ℂ) * (∑ q, superMatrix (hsAdjoint L) i q * X q.1 q.2) =
      ((t:ℂ)*c) * X i.1 i.2
    rw [superMatrix_apply,hX,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have hc : SemiconjBy P (algebraMap ℂ _ ((t:ℂ)*c)) A := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,h]
  have he := hc.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,
    Matrix.mul_one,← Complex.exp_eq_exp_ℂ] at he
  ext i j
  exact congrFun₂ he (i,j) (i,j)
noncomputable def schrodFlowMap {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ) :
    Module.End ℂ (Op n) where
  toFun := schrodFlow L t
  map_add' X Y := by
    ext i j
    simp [schrodFlow,mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp only [schrodFlow,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdHeat
open scoped Matrix.Norms.Operator
theorem schrodFlow_hasDerivAt {n : ℕ} (L : Module.End ℂ (Op n)) (X : Op n) (t : ℝ) :
    HasDerivAt (fun s => schrodFlow L s X) (hsAdjoint L (schrodFlow L t X)) t := by
  let I := (Fin n → Bool) × (Fin n → Bool)
  let A := superMatrix (hsAdjoint L)
  let F : Matrix I I ℂ →L[ℝ] Op n :=
    { toLinearMap := {
        toFun := fun M => Matrix.of fun i j => ∑ q : I, M (i,j) q * X q.1 q.2
        map_add' := by intro M N; ext i j; simp [add_mul,Finset.sum_add_distrib]
        map_smul' := by
          intro c M
          ext i j
          simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply,Complex.real_smul,
            Finset.mul_sum,mul_assoc] }
      cont := by
        change Continuous (fun M : Matrix I I ℂ => Matrix.of fun i j => ∑ q : I, M (i,j) q * X q.1 q.2)
        fun_prop }
  have hd := F.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  have val : F (A * NormedSpace.exp (t • A)) = hsAdjoint L (schrodFlow L t X) := by
    ext i j
    let v : I → ℂ := fun q => X q.1 q.2
    change ((A * NormedSpace.exp (t • A)) *ᵥ v) (i,j) = _
    rw [← Matrix.mulVec_mulVec]
    exact superMatrix_apply (hsAdjoint L) (schrodFlow L t X) (i,j)
  rw [← val]
  exact hd
theorem expectation_hasDerivAt {n : ℕ} (L : Module.End ℂ (Op n)) (A X : Op n)
    (hA : A.IsHermitian) (hLA : (L A).IsHermitian) (t : ℝ) :
    HasDerivAt (fun s => (A * schrodFlow L s X).trace.re)
      ((L A) * schrodFlow L t X).trace.re t := by
  let F : Op n →L[ℝ] ℝ :=
    { toLinearMap := {
        toFun := fun Y => (A*Y).trace.re
        map_add' := by intro Y Z; simp [mul_add]
        map_smul' := by intro c Y; simp [Matrix.trace_smul] }
      cont := by
        change Continuous (fun Y : Op n => (A*Y).trace.re)
        fun_prop }
  have dual := hsAdjoint_trace L A (schrodFlow L t X)
  rw [hA.eq,hLA.eq] at dual
  exact (show HasDerivAt (fun s => (A * schrodFlow L s X).trace.re)
      (A * hsAdjoint L (schrodFlow L t X)).trace.re t from
    F.hasFDerivAt.comp_hasDerivAt t (schrodFlow_hasDerivAt L X t)) |>.congr_deriv
      (congrArg Complex.re dual)
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
private theorem trace_mono_on_positive {n : ℕ} {A B ρ : Op n} (h : A ≤ B) (hρ : ρ.PosSemidef) :
    (A * ρ).trace.re ≤ (B * ρ).trace.re := by
  obtain ⟨Q,e⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  change ρ = Q * Qᴴ at e
  have pos : 0 ≤ ((B-A)*ρ).trace.re := by
    rw [e,← mul_assoc,Matrix.trace_mul_cycle]
    exact (Complex.nonneg_iff.mp ((sub_nonneg.mpr h).posSemidef.conjTranspose_mul_mul_same Q).trace_nonneg).1
  simpa only [sub_mul,Matrix.trace_sub,Complex.sub_re,sub_nonneg] using pos
theorem real_exponential_decay {f d : ℝ → ℝ} {a : ℝ}
    (der : ∀ t, HasDerivAt f (d t) t) (bound : ∀ t, 0 ≤ t → d t ≤ -a * f t)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ Real.exp (-(a*t)) * f 0 := by
  let g := fun x : ℝ => Real.exp (a*x) * f x
  have dg (x : ℝ) : HasDerivAt g
      (Real.exp (a*x) * (a*f x + d x)) x := by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (a*y)) (Real.exp (a*x)*a) x := by
      simpa using ((hasDerivAt_id x).const_mul a).exp
    apply (hexp.mul (der x)).congr_deriv
    ring
  have cont : Differentiable ℝ g := fun x => (dg x).differentiableAt
  have mono : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) cont.continuous.continuousOn cont.differentiableOn
      (fun x hx => by
        rw [(dg x).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        have h := bound x (interior_subset hx)
        linarith)
  have order := mono (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht
  change Real.exp (a*t)*f t ≤ Real.exp (a*0)*f 0 at order
  simp only [mul_zero,Real.exp_zero,one_mul] at order
  rw [Real.exp_neg,← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  simpa only [mul_comm (Real.exp (a*t))] using order
theorem cold_excitation_decay (n : ℕ+) (c₀ cm b : ℝ) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    (η : Op n) (hη : IsState η) (pos : ∀ s : ℝ, 0 ≤ s → (schrodFlow L s η).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    (excitationNumber n * schrodFlow L t η).trace.re ≤
        Real.exp (-(2*cm^2*t)) * (excitationNumber n * η).trace.re ∧
    (excitationNumber n * schrodFlow L t η).trace.re ≤
        Real.exp (-(2*cm^2*t)) * (((n : ℕ) / 2 : ℕ) : ℝ) := by
  let K := excitationNumber n
  have radial (f : Papers.arxiv_2607_21798.SpinLevel n → ℝ) :
      (∑ u, f u • DaviesPort.Radial.spinLevelProjector n u).IsHermitian := by
    have hP (u : Papers.arxiv_2607_21798.SpinLevel n) :
        (DaviesPort.Radial.spinLevelProjector n u)ᴴ = DaviesPort.Radial.spinLevelProjector n u := by
      change (DaviesMFHeis.Pi n (DaviesPort.gridSpin n u))ᴴ = DaviesMFHeis.Pi n _
      rw [← DaviesPort.Radial.Hn_eigenspaceProj,PaperLib.Matrix.eigenspaceProj_conjTranspose]
    change (∑ u, f u • DaviesPort.Radial.spinLevelProjector n u)ᴴ = _
    simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,hP,star_trivial]
  have herm : (L K).IsHermitian := by
    obtain ⟨hC,hD,hF⟩ := cold_excitation_drift n c₀ cm b
    have eq : L K = -((cm : ℂ)^2) • excitationLoss n := by
      rcases hL with rfl|rfl|rfl
      · exact hC
      · exact hD
      · exact hF
    rw [eq]
    exact (radial (excitationRate n)).smul (by simp [IsSelfAdjoint])
  let f := fun s : ℝ => (K * schrodFlow L s η).trace.re
  let d := fun s : ℝ => (L K * schrodFlow L s η).trace.re
  have df (s : ℝ) : HasDerivAt f (d s) s :=
    ColdHeat.expectation_hasDerivAt L K η (radial (fun u => (u.val:ℝ))) herm s
  have diff (s : ℝ) (hs : 0 ≤ s) : d s ≤ -(2*cm^2) * f s := by
    have h := trace_mono_on_positive (cold_excitation_drift_le n c₀ cm b L hL) (pos s hs)
    simpa only [d,f,K,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul] using h
  have start : schrodFlow L 0 η = η := by
    ext i j
    simp [schrodFlow, Matrix.one_apply]
  have h := real_exponential_decay df diff ht
  change (K*schrodFlow L t η).trace.re ≤ _ * (K*schrodFlow L 0 η).trace.re at h
  rw [start] at h
  refine ⟨h,h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)⟩
  have bound := trace_mono_on_positive (excitationNumber_le n) hη.1
  simpa only [K,Matrix.smul_mul,one_mul,Matrix.trace_smul,hη.2,Complex.smul_re,smul_eq_mul,
    Complex.one_re,mul_one] using bound
theorem cold_excited_population_decay (n : ℕ+) (c₀ cm b : ℝ) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    (η : Op n) (hη : IsState η) (pos : ∀ s : ℝ, 0 ≤ s → (schrodFlow L s η).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    ((1-groundProj n) * schrodFlow L t η).trace.re ≤
      Real.exp (-(2*cm^2*t)) * (((n : ℕ) / 2 : ℕ) : ℝ) :=
  (trace_mono_on_positive (excited_projection_le n) (pos t ht)).trans
    (cold_excitation_decay n c₀ cm b L hL η hη pos ht).2
end PhaseDiagram
end
section
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
namespace ColdChannel
open LindbladTolerant.Testing (applySuper evolution IsLindblad IsCP tensorId)
private theorem positive_of_isCP {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : LindbladTolerant.Testing.Super ι ι) (hg : IsCP g) (X : Matrix ι ι ℂ) (hx : X.PosSemidef) :
    (applySuper g X).PosSemidef := by
  let Y : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := X.submatrix Prod.fst Prod.fst
  have extended := hg 1 Y (hx.submatrix Prod.fst)
  have restricted := extended.submatrix (fun i : ι => (i,(0:Fin 1)))
  exact restricted
private theorem apply_evolution_eq {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ) (X : Op n) :
    applySuper (evolution (superMatrix (hsAdjoint L)) t) X = schrodFlow L t X := by
  ext i j
  simp only [applySuper,evolution,schrodFlow,Matrix.of_apply,Fintype.sum_prod_type]
theorem schrodFlow_positive_trace_of_lindblad {n : ℕ} (L : Module.End ℂ (Op n))
    (hg : IsLindblad (superMatrix (hsAdjoint L))) (t : ℝ) (ht : 0 ≤ t) :
    (∀ X : Op n, X.PosSemidef → (schrodFlow L t X).PosSemidef) ∧
    ∀ X : Op n, (schrodFlow L t X).trace = X.trace := by
  have ch := LindbladTolerant.Testing.Aux.lindblad_evolution_channel _ hg t ht
  refine ⟨fun X hx => ?_, fun X => ?_⟩
  · rw [← apply_evolution_eq]
    exact positive_of_isCP _ ch.1 X hx
  · rw [← apply_evolution_eq]
    exact ch.2 X
theorem schrodFlow_state_of_lindblad {n : ℕ} (L : Module.End ℂ (Op n))
    (hg : IsLindblad (superMatrix (hsAdjoint L))) (t : ℝ) (ht : 0 ≤ t)
    (X : Op n) (hx : IsState X) : IsState (schrodFlow L t X) := by
  obtain ⟨pos,tr⟩ := schrodFlow_positive_trace_of_lindblad L hg t ht
  exact ⟨pos X hx.1,(tr X).trans hx.2⟩
end ColdChannel
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
noncomputable def totalRate (n : ℕ) (u v : ℝ) : Op n :=
  ∑ j : Fin n × Fin 3, (sig j.1 j.2 u)ᴴ * sig j.1 j.2 v
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
variable {n : ℕ}
end PhaseDiagram
end
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem eigenspaceProj_mul_eigenspaceProj_of_ne (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
end PaperLib.Matrix
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped InnerProductSpace
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram
variable {n : ℕ}
noncomputable def bohrFilterMap (n : ℕ) (h : ℝ → ℂ) : Module.End ℂ (Op n) :=
  ∑ w ∈ bohr n, h w • ∑ b ∈ specFinset (Hn_isHermitian n), ∑ a ∈ specFinset (Hn_isHermitian n),
    if b - a = w then conjMap (specProj (Hn_isHermitian n) b) (specProj (Hn_isHermitian n) a) else 0
theorem bohrFilterMap_apply (h : ℝ → ℂ) (X : Op n) :
    bohrFilterMap n h X = bohrFilter (Hn_isHermitian n) h X := by
  classical
  simp only [bohrFilterMap, bohrFilter, bohrComp, LinearMap.sum_apply, LinearMap.smul_apply, bohr]
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg (h w • ·)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
private theorem zero_mem (n : ℕ) : 0 ∈ bohr n := by
  let H := Hn_isHermitian n
  let e := H.eigenvalues (fun _ => false)
  have he : e ∈ specFinset H := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  exact Finset.mem_image.mpr ⟨(e,e),Finset.mem_product.mpr ⟨he,he⟩,sub_self _⟩
theorem sum_pauli (n : ℕ) (a : Fin 3) : ∑ i : Fin n, pauliAt i a = (2 : ℂ) • Stot n a := by
  simp [Stot, smul_smul]
theorem sum_filtered (n : ℕ) (a : Fin 3) (h : ℝ → ℂ) :
    ∑ i : Fin n, sigFilter h i a = (2 * h 0) • Stot n a := by
  classical
  change ∑ i : Fin n, bohrFilter (Hn_isHermitian n) h (pauliAt i a) = _
  simp_rw [← bohrFilterMap_apply]
  rw [← map_sum, sum_pauli, map_smul, bohrFilterMap_apply]
  have hc : Commute (Hn n) (Stot n a) := (DaviesPort.casimir_commutes n a).smul_left _
  simp only [bohrFilter, mission_bohr_component, commuting_bohr_eq _ _ _ hc]
  rw [Finset.sum_eq_single 0]
  · simp [smul_smul]
  · intro b _ hb; simp [hb]
  · exact fun h => (h (zero_mem n)).elim
private theorem heis_sum (t : ℝ) (F : Fin n → Op n) :
    ∑ i, heisEvol t (F i) = heisEvol t (∑ i, F i) := by
  simp [heisEvol, Finset.mul_sum, Finset.sum_mul]
open scoped Matrix.Norms.L2Operator in
theorem sum_evolved_Bjump (β t : ℝ) (f : ℝ → ℂ) (a : Fin 3) :
    ∑ i : Fin n, heisEvol t (Bjump β f i a) = (2 * f 0) • Stot n a := by
  rw [heis_sum]
  simp only [Bjump, sum_filtered, mul_zero, fTilde, zero_div, Real.exp_zero,
    Complex.ofReal_one, one_mul, heisEvol, Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  have hc : Commute (Stot n a) (Hn n) := ((DaviesPort.casimir_commutes n a).smul_left _).symm
  have h : Commute (Stot n a) ((-(Complex.I * (t : ℂ))) • Hn n) := hc.smul_right _
  let : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℂ _
  simpa only [neg_smul, neg_neg] using h.exp_neg_mul_mul_exp_eq_self
end PhaseDiagram
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation
end
end
section
section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl
private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]
end SpinLadderAndDot
section Symmetries
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i
lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i
lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl
noncomputable def totalSpinZ (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i
lemma totalSpinZ_def (N : ℕ) : totalSpinZ N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i := by rfl
private lemma commutatorOp_sum_pauli {N : ℕ} (A B C : Fin N → Module.End ℂ (QubitSpace N))
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ i j, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp ((1 / 2 : ℂ) • ∑ i : Fin N, A i) ((1 / 2 : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • ((1 / 2 : ℂ) • ∑ i : Fin N, C i) := by
  apply LinearMap.ext; intro ψ
  have hsum : (∑ i : Fin N, ((∑ j : Fin N, A i (B j ψ)) - ∑ j : Fin N, B j (A i ψ))) =
      ∑ i : Fin N, ((2 : ℂ) * Complex.I) • C i ψ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simpa [commutatorOp_apply] using DFunLike.congr_fun (hsame i) ψ
    · intro j _ hji; simpa [commutatorOp_apply] using DFunLike.congr_fun (hne i j hji.symm) ψ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [commutatorOp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [← smul_sub, ← smul_sub, smul_smul, Finset.sum_comm (f := fun x d ↦ A d (B x ψ)),
    ← Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij
end Symmetries
end XXXSpinChain
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation XXXSpinChain
private theorem totalSpin_components (n : ℕ) :
    toEuclideanLin (collectiveSpin n 0) = totalSpinX n ∧
    toEuclideanLin (collectiveSpin n 1) = totalSpinY n ∧
    toEuclideanLin (collectiveSpin n 2) = totalSpinZ n := by
  simp [collectiveSpin, siteSpin, totalSpinX_def, totalSpinY_def, totalSpinZ_def,
    Finset.smul_sum, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
    toEuclideanLin_pauliSiteZ]
theorem collectiveSpin_commutators (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    X * Y - Y * X = Complex.I • Z ∧
    Y * Z - Z * Y = Complex.I • X ∧
    Z * X - X * Z = Complex.I • Y := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := totalSpin_components n
  refine ⟨toEuclideanLin.injective ?_, toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩
  all_goals simp only [map_sub, map_smul, Matrix.toLpLin_mul_same, hx, hy, hz]
  · exact commutatorOp_totalSpinX_totalSpinY n
  · exact commutatorOp_totalSpinY_totalSpinZ n
  · exact commutatorOp_totalSpinZ_totalSpinX n
private theorem Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem totalSpinSquared_commute_collectiveSpin (n : ℕ) (a : Fin 3) :
    Commute (totalSpinSquared n) (collectiveSpin n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  rw [totalSpinSquared, Fin.sum_univ_three]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((collectiveSpin n 0) ^ 2)]
    exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((collectiveSpin n 2) ^ 2), ← add_assoc]
    exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hzx hyz
theorem workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) :
    Commute (workingHamiltonian n) (collectiveSpin n a) := by
  rw [workingHamiltonian_def]
  exact (totalSpinSquared_commute_collectiveSpin _ a).smul_left _
theorem cfc_workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) (f : ℝ → ℝ) :
    Commute (cfc f (workingHamiltonian n)) (collectiveSpin n a) :=
  (workingHamiltonian_commute_collectiveSpin n a).cfc_real f
private theorem Papers_arxiv_2607_21798_SpinIsotropy_trace_commutator {d : Type*} [Fintype d] (W X Y : Matrix d d ℂ)
    (h : Commute W X) : (W * (X * Y - Y * X)).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W Y X, ← h.eq, sub_self]
private theorem Papers_arxiv_2607_21798_SpinIsotropy_trace_sq_eq {d : Type*} [Fintype d] [DecidableEq d] (W X Y Z : Matrix d d ℂ)
    (hw : Commute W X) (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    (W * Y ^ 2).trace = (W * Z ^ 2).trace := by
  have h := Papers_arxiv_2607_21798_SpinIsotropy_trace_commutator W X (Y * Z) hw
  have hbr : X * (Y * Z) - (Y * Z) * X = Complex.I • (Z ^ 2 - Y ^ 2) := by
    calc
      _ = (X * Y - Y * X) * Z - Y * (Z * X - X * Z) := by noncomm_ring
      _ = _ := by rw [hxy, hzx, smul_mul_assoc, mul_smul_comm, smul_sub, pow_two, pow_two]
  rw [hbr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [mul_sub, trace_sub, sub_eq_zero] at hz
  exact hz.symm
theorem trace_cfc_collectiveSpin_z_sq (n : ℕ+) (f : ℝ → ℝ) :
    (cfc f (workingHamiltonian n) * totalSpinSquared n).trace =
      3 * (cfc f (workingHamiltonian n) * (collectiveSpin n 2) ^ 2).trace := by
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  have hy := Papers_arxiv_2607_21798_SpinIsotropy_trace_sq_eq _ _ _ _ (cfc_workingHamiltonian_commute_collectiveSpin n 0 f) hxy hzx
  have hx := Papers_arxiv_2607_21798_SpinIsotropy_trace_sq_eq _ _ _ _ (cfc_workingHamiltonian_commute_collectiveSpin n 1 f) hyz hxy
  rw [totalSpinSquared, Fin.sum_univ_three, mul_add, mul_add, trace_add, trace_add, ← hx, hy]
  ring
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped InnerProductSpace
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def spinAdjoint {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
@[simp] theorem spinAdjoint_apply {d : Type*} [Fintype d] (A X : Matrix d d ℂ) :
    spinAdjoint A X = A * X - X * A := rfl
noncomputable def observableCasimir (n : ℕ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ∑ a, (spinAdjoint (collectiveSpin n a)) ^ 2
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩
theorem observableCasimir_collectiveSpin_z (n : ℕ) :
    observableCasimir n (collectiveSpin n 2) = (2 : ℂ) • collectiveSpin n 2 := by
  let X := collectiveSpin n 0
  let Y := collectiveSpin n 1
  let Z := collectiveSpin n 2
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  have hyx : spinAdjoint Y X = -Complex.I • Z := by
    rw [spinAdjoint_apply, neg_smul, ← hxy, neg_sub]
  have hxz : spinAdjoint X Z = -Complex.I • Y := by
    rw [spinAdjoint_apply, neg_smul, ← hzx, neg_sub]
  rw [observableCasimir, Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply]
  change spinAdjoint X (spinAdjoint X Z) + spinAdjoint Y (spinAdjoint Y Z) +
    spinAdjoint Z (spinAdjoint Z Z) = (2 : ℂ) • Z
  have hz : spinAdjoint Z Z = 0 := sub_self _
  have hy : spinAdjoint Y Z = Complex.I • X := hyz
  have hx : spinAdjoint X Y = Complex.I • Z := hxy
  rw [hxz, hy, hz, map_smul, map_smul, map_zero, hx, hyx, smul_smul, smul_smul]
  simp [Complex.I_mul_I, two_smul]
end Papers.arxiv_2607_21798
end
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
theorem adjoint_lindblad (T : Module.End ℂ (Op n)) (η : Op n) :
    hsAdjoint (lindbladOf T) η = hsAdjoint T η - (1/2:ℂ) • ((T 1)ᴴ * η + η * (T 1)ᴴ) := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have h := hsAdjoint_trace (lindbladOf T) Xᴴ η
  have t := hsAdjoint_trace T Xᴴ η
  simp only [conjTranspose_conjTranspose] at h t
  rw [h,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,t,smul_eq_mul]
  simp only [lindbladOf,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,conjTranspose_sub,conjTranspose_add,
    conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,sub_mul,trace_sub,
    Matrix.smul_mul,trace_smul,smul_eq_mul,star_div₀,star_one,star_ofNat,add_mul,mul_add,trace_add]
  rw [trace_mul_cycle _ X η]
  simp only [mul_assoc]
  rw [← trace_mul_cycle' η (T 1)ᴴ X]
private theorem adjoint_frequency (n : ℕ) (k : ℝ → ℝ → ℂ) (η : Op n) :
    hsAdjoint (frequencyTransition k n) η =
      ∑ u ∈ bohr n, ∑ v ∈ bohr n, star (k u v) •
        ∑ j : Fin n × Fin 3, sig j.1 j.2 u * η * (sig j.1 j.2 v)ᴴ := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have z := hsAdjoint_trace (frequencyTransition k n) Xᴴ η
  simp only [conjTranspose_conjTranspose] at z
  rw [z,frequency_apply]
  simp only [pairedGain,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro j _
  apply congrArg (star (k u v) * ·)
  rw [mul_assoc (sig j.1 j.2 v)ᴴ,trace_mul_comm (sig j.1 j.2 v)ᴴ]
  simp only [mul_assoc]
private theorem cold_zero_mem (n : ℕ) : 0 ∈ bohr n := by
  let H := Hn_isHermitian n
  let e := H.eigenvalues (fun _ => false)
  have he : e ∈ specFinset H := Finset.mem_image.mpr ⟨_, Finset.mem_univ _,rfl⟩
  exact Finset.mem_image.mpr ⟨(e,e),Finset.mem_product.mpr ⟨he,he⟩,sub_self _⟩
private theorem supported_sum {V : Type*} [AddCommMonoid V] (n : ℕ) (F : ℝ → ℝ → V)
    (h : ∀ u ∈ bohr n, ∀ v ∈ bohr n, (u ≠ 0 ∨ v ≠ 0) → F u v = 0) :
    ∑ u ∈ bohr n, ∑ v ∈ bohr n, F u v = F 0 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
  · exact Finset.sum_eq_single_of_mem 0 (cold_zero_mem n) fun v hv hne => h _ (cold_zero_mem n) _ hv (Or.inr hne)
  · intro u hu hne
    exact Finset.sum_eq_zero fun v hv => h _ hu _ hv (Or.inl hne)
private theorem ssig (j : Fin n × Fin 3) : (sig j.1 j.2 0)ᴴ = sig j.1 j.2 0 := by
  simpa using (sig_reflect j.1 j.2 0).symm
theorem cold_adjoint_on_dark (n : ℕ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0)
    (η : Op n) (herm : η.IsHermitian)
    (hlow : ∀ u ∈ bohr n, u < 0 → ∀ i a, sig i a u * η = 0) :
    hsAdjoint (lindbladOf (frequencyTransition k n)) η = star (k 0 0) •
      (∑ j : Fin n × Fin 3, (DaviesMFHeis.dissipator (sig j.1 j.2 0)) η) := by
  classical
  let T := frequencyTransition k n
  have left (u : ℝ) (hu : u ∈ bohr n) (hneg : u < 0) (i : Fin n) (a : Fin 3) :
      η * (sig i a u)ᴴ = 0 := by
    simpa only [conjTranspose_mul,herm.eq,conjTranspose_zero] using congrArg Matrix.conjTranspose (hlow u hu hneg i a)
  have gain : hsAdjoint T η = star (k 0 0) •
      ∑ j : Fin n × Fin 3, sig j.1 j.2 0 * η * (sig j.1 j.2 0)ᴴ := by
    dsimp only [T]
    rw [adjoint_frequency]
    apply supported_sum
    intro u hu v hv hne
    by_cases high : 0 < u ∨ 0 < v
    · rw [hk _ _ high,star_zero,zero_smul]
    · rw [Finset.sum_eq_zero,smul_zero]
      intro j _
      rcases hne with hn | hn
      · rw [hlow u hu (lt_of_le_of_ne (le_of_not_gt (fun x => high (Or.inl x))) hn) j.1 j.2,zero_mul]
      · rw [mul_assoc,left v hv (lt_of_le_of_ne (le_of_not_gt (fun x => high (Or.inr x))) hn) j.1 j.2,mul_zero]
  have diag1 : T 1 = ∑ u ∈ bohr n, k u u • totalRate n u u := by
    simp only [T,frequency_apply,pairedGain,totalRate,mul_one]
    apply Finset.sum_congr rfl; intro u hu
    rw [Finset.sum_eq_single_of_mem u hu]
    intro v _ hv
    rw [Fintype.sum_prod_type,offdiagonal_rate_zero (Ne.symm hv),smul_zero]
  have right : (T 1)ᴴ * η = star (k 0 0) • (totalRate n 0 0 * η) := by
    rw [diag1]
    simp only [conjTranspose_sum,conjTranspose_smul,totalRate,conjTranspose_mul,conjTranspose_conjTranspose,
      Finset.sum_mul,Matrix.smul_mul]
    rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
    intro u hu hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · rw [Finset.sum_eq_zero,smul_zero]
      intro j _
      rw [mul_assoc,hlow u hu hn j.1 j.2,mul_zero]
    · rw [hk _ _ (Or.inl hn),star_zero,zero_smul]
  have adjright : η * (T 1)ᴴ = star (k 0 0) • (η * totalRate n 0 0) := by
    rw [diag1]
    simp only [conjTranspose_sum,conjTranspose_smul,totalRate,conjTranspose_mul,conjTranspose_conjTranspose,
      Finset.mul_sum,Matrix.mul_smul]
    rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
    intro u hu hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · rw [Finset.sum_eq_zero,smul_zero]
      intro j _
      rw [← mul_assoc,left u hu hn j.1 j.2,zero_mul]
    · rw [hk _ _ (Or.inl hn),star_zero,zero_smul]
  change hsAdjoint (lindbladOf T) η = _
  rw [adjoint_lindblad,gain,right,adjright,← smul_add,smul_comm (1/2:ℂ),← smul_sub]
  apply congrArg (star (k 0 0) • ·)
  simp only [totalRate,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.smul_sum,← Finset.sum_sub_distrib,DaviesMFHeis.dissipator,
    LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ssig j,mul_assoc]
theorem sum_zero_mode (n : ℕ) (a : Fin 3) :
    ∑ i : Fin n, sig i a 0 = (2:ℂ) • Stot n a := by
  classical
  let h := fun w : ℝ => if w=0 then (1:ℂ) else 0
  have e := sum_filtered n a h
  have filtered (i : Fin n) : sigFilter h i a = sig i a 0 := by
    change (∑ w ∈ bohr n, h w • sig i a w) = sig i a 0
    rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
    · simp [h,sig]
    · intro w _ hw; simp [h,hw]
  simpa only [filtered,h,if_pos rfl,mul_one] using e
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
private theorem sandwich_eval {n : ℕ} (A X : Op n) :
    sandwich A X = Aᴴ * X * A := rfl
theorem adjoint_jump_family {n : ℕ} {ι : Type*} [Fintype ι]
    (J : ι → Op n) (X : Op n) :
    hsAdjoint (∑ j, sandwich (J j)) X = ∑ j, J j * X * (J j)ᴴ := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro B
  have dual := hsAdjoint_trace (∑ j, sandwich (J j)) Bᴴ X
  rw [conjTranspose_conjTranspose] at dual
  rw [dual]
  simp only [LinearMap.sum_apply,sandwich_eval,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
    Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm (J j)ᴴ]
  simp only [mul_assoc]
theorem cold_kraus_generator {n : ℕ} {ι : Type*} [Fintype ι]
    (J : ι → Op n) (X : Op n) :
    hsAdjoint (lindbladOf (∑ j, sandwich (J j))) X =
      (∑ j, J j * X * (J j)ᴴ) -
      (1/2:ℂ) • ((∑ j, (J j)ᴴ * J j)*X + X*(∑ j, (J j)ᴴ * J j)) := by
  rw [adjoint_lindblad,adjoint_jump_family]
  simp only [LinearMap.sum_apply,sandwich_eval,one_mul,mul_one,conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose]
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
theorem mission_bohr_frequencies (n : ℕ) :
    bohrFrequencies (Hn n) (Hn_isHermitian n) = bohr n := by
  have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  change Finset.univ.image (fun p : energyLevels (Hn n) (Hn_isHermitian n) × energyLevels (Hn n) (Hn_isHermitian n) => (p.1 : ℝ) - (p.2 : ℝ)) = _
  rw [lev]
  exact (HeisenbergPort.bohrFrequencies_subtype _).symm
theorem sum_pauli_components {n : ℕ} (i : Fin n) (a : Fin 3) : ∑ ν ∈ bohr n, sig i a ν = pauliAt i a := by
  have h := sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)
  rw [mission_bohr_frequencies] at h
  simpa only [sig, mission_bohr_component] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
open scoped ComplexConjugate InnerProductSpace
namespace PhaseDiagram
theorem tracial_dissipator {n : ℕ} (A X : Op n) (hA : Aᴴ = A) :
    -(dissipator A X) = (1 / 2 : ℂ) • MFHeisGibbs.comm A (MFHeisGibbs.comm A X) := by
  simp [dissipator, MFHeisGibbs.comm, hA, mul_assoc, sub_mul, mul_sub]
  module
theorem sandwich_scalar {n : ℕ} (c : ℂ) (A : Op n) :
    sandwich (c • A) = ((‖c‖^2 : ℝ) : ℂ) • sandwich A := by
  ext1 Y
  change (c • A)ᴴ * Y * (c • A) = ((‖c‖^2 : ℝ) : ℂ) • (Aᴴ * Y * A)
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [← Complex.star_def, mul_comm c]
end PhaseDiagram
end
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have hp : sitePauli a i * sitePauli (a + 1) i = Complex.I • sitePauli (a + 2) i := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, map_smul]
    fin_cases a
    · exact (toEuclideanLin_pauliSiteX i) ▸ (toEuclideanLin_pauliSiteY i) ▸
        (toEuclideanLin_pauliSiteZ i) ▸ pauliXOp_comp_pauliYOp_same i
    · exact (toEuclideanLin_pauliSiteY i) ▸ (toEuclideanLin_pauliSiteZ i) ▸
        (toEuclideanLin_pauliSiteX i) ▸ pauliYOp_comp_pauliZOp_same i
    · exact (toEuclideanLin_pauliSiteZ i) ▸ (toEuclideanLin_pauliSiteX i) ▸
        (toEuclideanLin_pauliSiteY i) ▸ pauliZOp_comp_pauliXOp_same i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
end
end Papers.arxiv_2607_21798
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem sig_trace_zero {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) : (sig i a w).trace = 0 := by
  have off (u : ℝ) (hu : u ≠ 0) : (sig i a u).trace = 0 := by
    have h := congrArg Matrix.trace (pauli_frequency i a u)
    simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm (Hn n),sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hu)
  by_cases hw : w = 0
  · subst w
    have h0 : 0 ∈ bohr n := by rw [← mission_bohr_frequencies]; exact zero_mem_bohr _ _
    have eq := congrArg Matrix.trace (sum_pauli_components i a)
    rw [Matrix.trace_sum,Finset.sum_eq_single_of_mem 0 h0 (fun u _ hu => off u hu)] at eq
    rw [eq,pauli_eq_twice,HeisenbergPort.spinAt_eq_siteSpin,Matrix.trace_smul]
    have cyclic (b : Fin 3) : (siteSpin (b + 2) i).trace = 0 := by
      have z := Matrix.trace_mul_comm (siteSpin b i) (siteSpin (b+1) i)
      rw [siteSpin_mul_cyclic,siteSpin_mul_anticyclic,Matrix.trace_smul,Matrix.trace_smul,
        smul_eq_mul,smul_eq_mul] at z
      apply (mul_eq_zero.mp (show Complex.I * (siteSpin (b+2) i).trace = 0 by
        linear_combination z)).resolve_left Complex.I_ne_zero
    have back : (a+1)+2=a := by fin_cases a <;> decide
    rw [← back,cyclic,smul_zero]
  · exact off w hw
theorem sigFilter_trace_zero {n : ℕ} (h : ℝ → ℂ) (i : Fin n) (a : Fin 3) :
    (sigFilter h i a).trace = 0 := by
  change (∑ w ∈ bohr n, h w • sig i a w).trace = 0
  simp [Matrix.trace_sum,Matrix.trace_smul,sig_trace_zero]
theorem davies_jump_family {n : ℕ} (w : ℝ → ℝ) (hw : ∀ u ∈ bohr n, 0 ≤ w u) :
    ∃ J : (Fin n × Fin 3 × ↥(bohr n)) → Op n,
      (∀ j, (J j).trace = 0) ∧ transD w n = ∑ j, sandwich (J j) := by
  let J := fun j : Fin n × Fin 3 × ↥(bohr n) =>
    ((Real.sqrt (w j.2.2) : ℝ) : ℂ) • sig j.1 j.2.1 j.2.2
  refine ⟨J,?_,?_⟩
  · intro j
    simp [J,Matrix.trace_smul,sig_trace_zero]
  · simp only [J,Fintype.sum_prod_type,sandwich_scalar,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    unfold transD
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro u _
    rw [Real.sq_sqrt (hw _ u.property)]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdChannel
open LindbladTolerant.Testing hiding Op
section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Mat" => LindbladTolerant.Testing.Op
private lemma applySuper_leftRight (a b y : Mat I) : applySuper (leftRight a b) y = a * y * b := by
  funext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)); ring
private lemma applySuper_add' (g h : Super I I) (y : Mat I) :
    applySuper (g + h) y = applySuper g y + applySuper h y := by
  funext i j; simp [applySuper, add_mul, Finset.sum_add_distrib]
private lemma applySuper_sub' (g h : Super I I) (y : Mat I) :
    applySuper (g - h) y = applySuper g y - applySuper h y := by
  funext i j; simp [applySuper, sub_mul, Finset.sum_sub_distrib]
private lemma applySuper_smul' (c : ℂ) (g : Super I I) (y : Mat I) :
    applySuper (c • g) y = c • applySuper g y := by
  funext i j; simp [applySuper, Finset.mul_sum, mul_assoc]
private lemma applySuper_sum' {ι : Type} (s : Finset ι) (f : ι → Super I I) (y : Mat I) :
    applySuper (∑ i ∈ s, f i) y = ∑ i ∈ s, applySuper (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => funext i j; simp [applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applySuper_add', ih]
private lemma conjugation_eq (l : Mat I) : conjugation l = leftRight l lᴴ := by
  funext ij rs; simp [conjugation, leftRight, conjTranspose_apply]
end
private theorem applySuper_single {I : Type} [Fintype I] [DecidableEq I]
    (g : Super I I) (p q : I × I) :
    applySuper g (Matrix.single q.1 q.2 1) p.1 p.2 = g p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨i,j⟩
  simp [applySuper,Matrix.single,Matrix.of_apply,ite_and,mul_ite]
theorem isLindblad_jump_family {n : ℕ} {ι : Type} [Fintype ι] (J : ι → Op n)
    (tr : ∀ j, (J j).trace = 0) :
    IsLindblad (superMatrix (hsAdjoint (lindbladOf (∑ j, sandwich (J j))))) := by
  classical
  let e := Fintype.equivFin ι
  let r : LindbladRepresentation n :=
    { hamiltonian := 0
      hermitian := Matrix.isHermitian_zero
      count := Fintype.card ι
      jump := fun a => J (e.symm a)
      traceless := fun a => tr _ }
  refine ⟨r,?_⟩
  ext p q
  rw [← applySuper_single (generator r) p q]
  let X : Op n := Matrix.single q.1 q.2 1
  change applySuper (generator r) X p.1 p.2 = hsAdjoint _ X p.1 p.2
  rw [cold_kraus_generator]
  apply congrArg (fun M : Op n => M p.1 p.2)
  simp only [generator,hamiltonianGenerator,representationD,applySuper_add',
    applySuper_smul',applySuper_sub',applySuper_sum',conjugation_eq,applySuper_leftRight,
    representationA,r,zero_mul,mul_zero,mul_one,one_mul,sub_zero,smul_zero,zero_add]
  rw [e.symm.sum_comp (fun a => J a * X * (J a)ᴴ),e.symm.sum_comp (fun a => (J a)ᴴ * J a)]
end PhaseDiagram.ColdChannel
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdChannel
theorem coherent_isLindblad {n : ℕ} (h : ℝ → ℂ) :
    LindbladTolerant.Testing.IsLindblad (superMatrix (hsAdjoint (lindbladOf (transC h n)))) := by
  let J := fun j : Fin n × Fin 3 => sigFilter h j.1 j.2
  have hs : transC h n = ∑ j, sandwich (J j) := by
    simp only [J, transC, Fintype.sum_prod_type]
  rw [hs]
  exact isLindblad_jump_family J (fun j => sigFilter_trace_zero h j.1 j.2)
theorem davies_isLindblad {n : ℕ} (w : ℝ → ℝ) (hw : ∀ u ∈ bohr n, 0 ≤ w u) :
    LindbladTolerant.Testing.IsLindblad (superMatrix (hsAdjoint (lindbladOf (transD w n)))) := by
  obtain ⟨J,tr,hJ⟩ := davies_jump_family w hw
  rw [hJ]
  exact isLindblad_jump_family J tr
theorem cold_sampler_isLindblad (n : ℕ) (c₀ cm b : ℝ) (hb : 0 ≤ b) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n) :
    LindbladTolerant.Testing.IsLindblad (superMatrix (hsAdjoint L)) := by
  rcases hL with rfl | rfl | rfl
  · exact coherent_isLindblad _
  · exact davies_isLindblad _ (fun _ _ => sq_nonneg _)
  · apply davies_isLindblad
    intro u _
    split_ifs <;> first | exact sq_nonneg _ | exact hb | exact le_rfl
theorem cold_sampler_flow_states {n : ℕ} (c₀ cm b : ℝ) (hb : 0 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) {X : Op n} (hx : IsState X) :
    IsState (schrodFlow (LCinf c₀ cm n) t X) ∧
    IsState (schrodFlow (LDinf c₀ cm n) t X) ∧
    IsState (schrodFlow (LFinf cm b n) t X) := by
  have state (L : Module.End ℂ (Op n)) (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n) :=
    schrodFlow_state_of_lindblad L (cold_sampler_isLindblad n c₀ cm b hb L hL) t ht X hx
  exact ⟨state _ (Or.inl rfl), state _ (Or.inr (Or.inl rfl)), state _ (Or.inr (Or.inr rfl))⟩
end PhaseDiagram.ColdChannel
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem cold_excitation_flow_state {n : ℕ} (c₀ cm b : ℝ) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ (0 ≤ b ∧ L = LFinf cm b n))
    {η : Op n} (hη : IsState η) {t : ℝ} (ht : 0 ≤ t) : IsState (schrodFlow L t η) := by
  rcases hL with rfl | rfl | ⟨hb,rfl⟩
  · exact (ColdChannel.cold_sampler_flow_states c₀ cm 0 le_rfl ht hη).1
  · exact (ColdChannel.cold_sampler_flow_states c₀ cm 0 le_rfl ht hη).2.1
  · exact (ColdChannel.cold_sampler_flow_states c₀ cm b hb ht hη).2.2
theorem cold_excitation_decay_physical (n : ℕ+) (c₀ cm b : ℝ) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ (0 ≤ b ∧ L = LFinf cm b n))
    (η : Op n) (hη : IsState η) {t : ℝ} (ht : 0 ≤ t) :
    (excitationNumber n * schrodFlow L t η).trace.re ≤
        Real.exp (-(2*cm^2*t)) * (excitationNumber n * η).trace.re ∧
    (excitationNumber n * schrodFlow L t η).trace.re ≤
        Real.exp (-(2*cm^2*t)) * (((n : ℕ) / 2 : ℕ) : ℝ) ∧
    ((1-groundProj n) * schrodFlow L t η).trace.re ≤
        Real.exp (-(2*cm^2*t)) * (((n : ℕ) / 2 : ℕ) : ℝ) := by
  have gen : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n :=
    hL.imp_right (Or.imp_right And.right)
  have pos (s : ℝ) (hs : 0 ≤ s) := (cold_excitation_flow_state c₀ cm b L hL hη hs).1
  obtain ⟨decay,bound⟩ := cold_excitation_decay n c₀ cm b L gen η hη pos ht
  exact ⟨decay,bound,cold_excited_population_decay n c₀ cm b L gen η hη pos ht⟩
end PhaseDiagram
end
section
end
section
open Matrix WildeQIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PhaseDiagram.ColdHeat
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem traceNorm_add_le (A B : Matrix ι ι ℂ) :
    traceNorm (A+B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A+B)).1.1
  rw [hw,Matrix.add_mul,Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((BenyOreshkov.AQEC.traceNorm_dual A).1.2 ⟨W,hW,rfl⟩)
    ((BenyOreshkov.AQEC.traceNorm_dual B).1.2 ⟨W,hW,rfl⟩))
theorem traceNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  change (CFC.abs (c • A)).trace.re = ‖c‖ * (CFC.abs A).trace.re
  rw [CFC.abs_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]
  simp
theorem traceNorm_neg (A : Matrix ι ι ℂ) : traceNorm (-A) = traceNorm A := by
  simpa using traceNorm_smul (-1) A
end PhaseDiagram.ColdHeat
end
section
end
section
open Matrix MFHeisGibbs WildeQIT
namespace PhaseDiagram
theorem gentle_ground_state {n : ℕ} (ρ : Op n) (hρ : IsState ρ) :
    traceNorm (ρ - groundProj n * ρ * groundProj n) ≤
        2 * Real.sqrt (((1-groundProj n) * ρ).trace.re) := by
  have square : groundProj n * groundProj n = groundProj n := by
    change specProj _ _ * specProj _ _ = specProj _ _
    rw [HeisenbergPort.specProj_cfc]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  have h := PrettyGoodCriterion.lemma_31 ρ (groundProj n) hρ.1
    (by rw [hρ.2,Complex.one_re]) (ground_projection_hermitian n) square
  rwa [Matrix.trace_mul_comm ρ (1-groundProj n)] at h
theorem cold_ground_compression_error (n : ℕ+) (c₀ cm b : ℝ) (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ (0 ≤ b ∧ L = LFinf cm b n))
    (η : Op n) (hη : IsState η) {t : ℝ} (ht : 0 ≤ t) :
    traceNorm (schrodFlow L t η - groundProj n * schrodFlow L t η * groundProj n) ≤
        2 * Real.exp (-(cm^2*t)) * Real.sqrt (((n : ℕ) / 2 : ℕ) : ℝ) := by
  have mass := (cold_excitation_decay_physical n c₀ cm b L hL η hη ht).2.2
  have h := (gentle_ground_state _ (cold_excitation_flow_state c₀ cm b L hL hη ht)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mass) (by norm_num))
  rw [Real.sqrt_mul (Real.exp_pos _).le] at h
  have scale : Real.sqrt (Real.exp (-(2*cm^2*t))) = Real.exp (-(cm^2*t)) := by
    rw [show -(2*cm^2*t) = -(cm^2*t) + -(cm^2*t) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [scale] at h
  simpa only [mul_assoc] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs WildeQIT
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram.ColdHeat
theorem two_stage_trace_bound {n : ℕ} (T : Module.End ℂ (Op n)) (X G ρ : Op n)
    (p : ℝ) (hp : p ≤ 1) (hρ : IsState ρ)
    (contract : traceNorm (T (X-G)) ≤ traceNorm (X-G)) :
    traceNorm (T X - ρ) ≤ traceNorm (X-G) + traceNorm (T G - (p:ℂ) • ρ) + (1-p) := by
  have split : T X - ρ = (T (X-G) + (T G - (p:ℂ) • ρ)) + (((p-1:ℝ):ℂ) • ρ) := by
    rw [map_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have unit : traceNorm ρ = 1 := by
    change (CFC.abs ρ).trace.re = 1
    rw [CFC.abs_of_nonneg _ hρ.1.nonneg,hρ.2,Complex.one_re]
  have m : traceNorm (((p-1:ℝ):ℂ) • ρ) = 1-p := by
    rw [traceNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hp),unit,mul_one]
    ring
  rw [split]
  exact (traceNorm_add_le _ _).trans (add_le_add
    ((traceNorm_add_le _ _).trans (add_le_add contract le_rfl)) m.le)
theorem compression_mass {n : ℕ} (P X : Op n) (hP : IsStarProjection P) (hX : IsState X) :
    0 ≤ (P * X * P).trace.re ∧ (P * X * P).trace.re ≤ 1 ∧
    1 - (P * X * P).trace.re = ((1-P) * X).trace.re := by
  have comp (Q : Op n) (hQ : IsStarProjection Q) :
      0 ≤ (Q * X * Q).trace.re ∧ (Q * X * Q).trace = (Q * X).trace := by
    have hh : Qᴴ = Q := hQ.isSelfAdjoint.star_eq
    have ps := hX.1.mul_mul_conjTranspose_same Q
    rw [hh] at ps
    exact ⟨(Complex.nonneg_iff.mp ps.trace_nonneg).1, by
      rw [Matrix.trace_mul_cycle, hQ.isIdempotentElem.eq]⟩
  obtain ⟨hp,eq⟩ := comp P hP
  obtain ⟨hq,eq'⟩ := comp (1-P) hP.one_sub
  rw [eq', sub_mul, one_mul, Matrix.trace_sub, hX.2, Complex.sub_re, Complex.one_re] at hq
  exact ⟨hp, by rw [eq]; linarith, by rw [eq, sub_mul, one_mul, Matrix.trace_sub, hX.2, Complex.sub_re, Complex.one_re]⟩
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdHeat
open scoped Matrix.Norms.Operator
theorem schrodFlow_add {n : ℕ} (L : Module.End ℂ (Op n)) (s t : ℝ) (X : Op n) :
    schrodFlow L (s+t) X = schrodFlow L s (schrodFlow L t X) := by
  let A := superMatrix (hsAdjoint L)
  let v := fun q : (Fin n → Bool) × (Fin n → Bool) => X q.1 q.2
  have h : NormedSpace.exp (((s+t : ℝ) : ℂ) • A) =
      NormedSpace.exp ((s:ℂ) • A) * NormedSpace.exp ((t:ℂ) • A) := by
    rw [Complex.ofReal_add, add_smul]
    apply NormedSpace.exp_add_of_commute
    exact ((Commute.refl A).smul_left (s:ℂ)).smul_right (t:ℂ)
  ext i j
  change (NormedSpace.exp (((s+t : ℝ) : ℂ) • A) *ᵥ v) (i,j) =
    (NormedSpace.exp ((s:ℂ) • A) *ᵥ (NormedSpace.exp ((t:ℂ) • A) *ᵥ v)) (i,j)
  rw [h, Matrix.mulVec_mulVec]
end PhaseDiagram.ColdHeat
end
section
open Matrix WildeQIT
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram.ColdHeat
theorem traceNorm_map_hermitian_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Module.End ℂ (Matrix ι ι ℂ))
    (positive : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (preserves : ∀ A, (T A).trace = A.trace)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) : traceNorm (T X) ≤ traceNorm X := by
  have part (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : traceNorm (T A) = A.trace.re := by
    change (CFC.abs (T A)).trace.re = _
    rw [CFC.abs_of_nonneg _ (positive _ hA).nonneg, preserves]
  have bound := traceNorm_add_le (T X⁺) (-(T X⁻))
  rw [← sub_eq_add_neg, ← map_sub, CFC.posPart_sub_negPart X hX.isSelfAdjoint,
    traceNorm_neg, part _ (CFC.posPart_nonneg X).posSemidef,
    part _ (CFC.negPart_nonneg X).posSemidef] at bound
  change traceNorm (T X) ≤ (CFC.abs X).trace.re
  rwa [← CFC.posPart_add_negPart X hX.isSelfAdjoint, Matrix.trace_add, Complex.add_re]
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram.ColdChannel
theorem cold_sampler_trace_contraction {n : ℕ} (c₀ cm b : ℝ) (hb : 0 ≤ b)
    (L : Module.End ℂ (Op n)) (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    {t : ℝ} (ht : 0 ≤ t) (X : Op n) (hX : X.IsHermitian) :
    WildeQIT.traceNorm (schrodFlow L t X) ≤ WildeQIT.traceNorm X := by
  obtain ⟨pos,tr⟩ := schrodFlow_positive_trace_of_lindblad L
    (cold_sampler_isLindblad n c₀ cm b hb L hL) t ht
  exact ColdHeat.traceNorm_map_hermitian_le (ColdHeat.schrodFlowMap L t) pos tr X hX
theorem cold_sampler_distance_le_one {n : ℕ} (hn : 0 < n) (c₀ cm b : ℝ) (hb : 0 ≤ b)
    (L : Module.End ℂ (Op n)) (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    {t : ℝ} (ht : 0 ≤ t) : dL L t ≤ 1 := by
  have hρ := rhoInf_state hn
  have unit (A : Op n) (hA : IsState A) : WildeQIT.traceNorm A = 1 := by
    change (CFC.abs A).trace.re = 1
    rw [CFC.abs_of_nonneg _ hA.1.nonneg, hA.2, Complex.one_re]
  apply csSup_le
  · exact ⟨_,rhoInf n,hρ,rfl⟩
  · rintro _ ⟨X,hX,rfl⟩
    have pos := schrodFlow_state_of_lindblad L (cold_sampler_isLindblad n c₀ cm b hb L hL) t ht X hX
    have bound := ColdHeat.traceNorm_add_le (schrodFlow L t X) (-(rhoInf n))
    rw [← sub_eq_add_neg, ColdHeat.traceNorm_neg, unit _ pos, unit _ hρ] at bound
    linarith
end PhaseDiagram.ColdChannel
end
section
open MeasureTheory
namespace PhaseDiagram.ColdHeat
theorem excitation_remainder_decay (n M a κ t : ℝ) (hn : 2 ≤ n) (hM : M ≤ n/2)
    (hκ : 0 < κ) (ha : κ/2 ≤ a) (ht : n/κ ≤ t) :
    M * Real.exp (-a*t) ≤ Real.exp (-κ*t/n) := by
  have hn' : 0 < n := by linarith
  have ht' : 0 ≤ t := (div_pos hn' hκ).le.trans ht
  have htime : 1 ≤ κ*t/n := (le_div_iff₀ hn').mpr (by
    have := (div_le_iff₀ hκ).mp ht
    linarith)
  have hmass := Real.add_one_le_exp (n/2-1)
  have hs : (n/2-1)*1 ≤ (n/2-1)*(κ*t/n) :=
    mul_le_mul_of_nonneg_left htime (by linarith)
  have hrate := mul_le_mul_of_nonneg_right ha ht'
  have cancel : n * (κ*t/n) = κ*t := by field_simp
  calc M * Real.exp (-a*t) ≤ Real.exp (n/2-1) * Real.exp (-a*t) :=
         mul_le_mul_of_nonneg_right (hM.trans (by linarith)) (Real.exp_pos _).le
       _ = Real.exp (n/2-1 + -a*t) := (Real.exp_add _ _).symm
       _ ≤ Real.exp (-κ*t/n) := by
         apply Real.exp_le_exp.mpr
         simp only [neg_mul,neg_div]
         nlinarith only [hs,hrate,cancel]
end PhaseDiagram.ColdHeat
end
section
open Matrix MFHeisGibbs WildeQIT
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
def ColdGroundEstimate (n : ℕ+) (L : Module.End ℂ (Op n)) (a : ℝ) : Prop :=
  ∀ (t : ℝ) (X : Op n), IsState X → (n:ℝ) ≤ 4*a*t →
    (1/2:ℝ) * traceNorm (schrodFlow L t (groundProj n * X * groundProj n) -
      (groundProj n * X * groundProj n).trace • rhoInf n) ≤ 4 * Real.exp (-(4*a*t/(n:ℝ)))
private theorem ground_star (n : ℕ) : IsStarProjection (groundProj n) := by
  refine ⟨?_,(ground_projection_hermitian n).isSelfAdjoint⟩
  change specProj _ _ * specProj _ _ = specProj _ _
  rw [HeisenbergPort.specProj_cfc]
  exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
theorem cold_uniform_envelope (n : ℕ+) (hn : 2 ≤ (n:ℕ)) (c₀ cm b a κ : ℝ)
    (L : Module.End ℂ (Op n)) (hb : 0 ≤ b)
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    (hκ : 0 < κ) (hkcm : κ ≤ cm^2) (hka : κ ≤ a) (ground : ColdGroundEstimate n L a)
    {t : ℝ} (ht : 0 ≤ t) : dL L t ≤ 6 * Real.exp (-(κ/(n:ℝ)*t)) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  by_cases hlong : (n:ℝ)/κ ≤ t
  · let s := t/2
    let M : ℝ := (((n:ℕ)/2 : ℕ) : ℝ)
    let e := Real.exp (-(κ/(n:ℝ)*t))
    have he : 0 ≤ e := (Real.exp_pos _).le
    have hs : 0 ≤ s := div_nonneg ht (by norm_num)
    have hmass : 1 ≤ M := by
      dsimp only [M]
      exact_mod_cast (show 1 ≤ (n:ℕ)/2 by omega)
    have hM : M ≤ (n:ℝ)/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      dsimp only [M]
      exact_mod_cast Nat.div_mul_le_self (n:ℕ) 2
    have kt : (n:ℝ) ≤ κ*t := by simpa only [mul_comm] using (div_le_iff₀ hκ).mp hlong
    have hat : κ*t ≤ 4*a*s := by
      have := mul_le_mul_of_nonneg_right hka ht
      dsimp [s]
      nlinarith [mul_nonneg hκ.le ht]
    have heat : Real.exp (-(4*a*s/(n:ℝ))) ≤ e := by
      apply Real.exp_le_exp.mpr
      rw [div_mul_eq_mul_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hat hn0.le)
    have cool (A : ℝ) (hA : κ ≤ A) : M * Real.exp (-(A*s)) ≤ e := by
      have hs' : (n:ℝ)/(2*κ) ≤ s := (div_le_iff₀ (by positivity)).mpr (by dsimp [s]; nlinarith)
      have h := ColdHeat.excitation_remainder_decay n M A (2*κ) s hnR hM
        (by positivity) (by linarith) hs'
      change M * Real.exp (-(A*s)) ≤ Real.exp (-(κ/(n:ℝ)*t))
      rw [show -(κ/(n:ℝ)*t) = -(2*κ)*s/(n:ℝ) by dsimp only [s]; ring,← neg_mul]
      exact h
    have gentle : 2 * Real.exp (-(cm^2*s)) * Real.sqrt M ≤ 2 * e := by
      have q := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hmass))
        (Real.exp_pos (-(cm^2*s))).le
      linarith only [q, (mul_comm M (Real.exp (-(cm^2*s)))) ▸ cool (cm^2) hkcm]
    have mass : Real.exp (-(2*cm^2*s))*M ≤ e := by
      rw [mul_comm]
      exact cool (2*cm^2) (by linarith [sq_nonneg cm])
    have phys := hL.imp_right (Or.imp_right (fun h => And.intro hb h))
    apply csSup_le
    · exact ⟨_,rhoInf n,rhoInf_state n.pos,rfl⟩
    · rintro _ ⟨η,hη,rfl⟩
      let X := schrodFlow L s η
      let P := groundProj n
      let G := P*X*P
      have hX : IsState X := cold_excitation_flow_state c₀ cm b L phys hη hs
      have hP : IsStarProjection P := ground_star n
      have hG : G.PosSemidef := by
        simpa only [G,hP.isSelfAdjoint.star_eq,← Matrix.star_eq_conjTranspose] using
          hX.1.mul_mul_conjTranspose_same P
      have ptr : ((G.trace.re:ℝ):ℂ) = G.trace :=
        Complex.ext rfl (Complex.nonneg_iff.mp hG.trace_nonneg).2
      have cut := ColdHeat.compression_mass P X hP hX
      have hdiscard := (cold_ground_compression_error n c₀ cm b L phys η hη hs).trans gentle
      have hmissing := ((cold_excitation_decay_physical n c₀ cm b L phys η hη hs).2.2).trans mass
      have hground := (ground s X hX (kt.trans hat)).trans (mul_le_mul_of_nonneg_left heat (by norm_num))
      have hsplit := ColdHeat.two_stage_trace_bound (ColdHeat.schrodFlowMap L s) X G (rhoInf n)
        G.trace.re cut.2.1 (rhoInf_state n.pos)
        (ColdChannel.cold_sampler_trace_contraction c₀ cm b hb L hL hs (X-G)
          (hX.1.isHermitian.sub hG.isHermitian))
      rw [ptr] at hsplit
      change traceNorm (schrodFlow L s X - rhoInf n) ≤
        traceNorm (X-G) + traceNorm (schrodFlow L s G - G.trace • rhoInf n) + (1-G.trace.re) at hsplit
      change traceNorm (X-G) ≤ 2*e at hdiscard
      change (1/2:ℝ)*traceNorm (schrodFlow L s G - G.trace • rhoInf n) ≤ 4*e at hground
      rw [← cut.2.2] at hmissing
      change 1-G.trace.re ≤ e at hmissing
      have compose : schrodFlow L t η = schrodFlow L s X := by
        convert ColdHeat.schrodFlow_add L s s η using 2
        dsimp [s]; ring
      rw [compose]
      change (1/2:ℝ)*traceNorm (schrodFlow L s X-rhoInf n) ≤ 6*e
      linarith only [hsplit,hdiscard,hmissing,hground,he]
  · have q : κ/(n:ℝ)*t ≤ 1 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hn0).mpr
      have := (le_div_iff₀ hκ).mp (le_of_not_ge hlong)
      linarith
    have h := (Real.exp_le_exp.mpr q).trans (le_of_lt Real.exp_one_lt_three)
    refine (ColdChannel.cold_sampler_distance_le_one n.pos c₀ cm b hb L hL ht).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith
end PhaseDiagram
end
section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace PaperLib.Matrix
end PaperLib.Matrix
end
section
noncomputable section
open scoped ComplexConjugate Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl
open scoped Matrix.Norms.Frobenius in
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  change RCLike.re (∑ j, ∑ i, conj (A i j) * A i j) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]
@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]
private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
open scoped Matrix.Norms.L2Operator in
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..
open scoped Matrix.Norms.L2Operator in
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]
end Matrix
end
end
section
open Matrix MFHeisGibbs
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
open scoped Matrix.Norms.L2Operator in
private theorem trace_norm_continuous {n : ℕ} : Continuous (WildeQIT.traceNorm (m := Fin n → Bool) (n := Fin n → Bool)) := by
  change Continuous (fun Y : Op n => (CFC.abs Y).trace.re)
  exact Complex.continuous_re.comp CFC.continuous_abs.matrix_trace
open scoped Matrix.Norms.Frobenius in
theorem cold_distance_bddAbove {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ) :
    BddAbove {r : ℝ | ∃ η : Op n, IsState η ∧
      r = (1/2)*WildeQIT.traceNorm (schrodFlow L t η - rhoInf n)} := by
  let F := fun B : Op n => (1/2 : ℝ)*WildeQIT.traceNorm (schrodFlow L t (Bᴴ*B) - rhoInf n)
  have flow : Continuous (schrodFlow L t) := by
    unfold schrodFlow
    fun_prop
  have cont : Continuous F := by
    apply continuous_const.mul
    apply trace_norm_continuous.comp
    exact (flow.comp (continuous_id.matrix_conjTranspose.mul continuous_id)).sub continuous_const
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Op n) 1).bddAbove_image cont.continuousOn
  refine ⟨M,?_⟩
  rintro r ⟨η,hη,rfl⟩
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hη.1.nonneg
  change η = Bᴴ*B at hB
  have normB : ‖B‖ = 1 := by
    rw [← Matrix.frobNormOf_eq_frobenius_norm, Matrix.frobNormOf_def,
      ← Matrix.re_trace_conjTranspose_mul_self, ← hB, hη.2]
    norm_num
  exact hM ⟨B, by simp [Metric.mem_closedBall, normB], by simp only [F,← hB]⟩
end PhaseDiagram
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Set Filter Asymptotics Bornology
open scoped Matrix.Norms.L2Operator Topology
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
open scoped Kronecker
namespace Matrix
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B
section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl
end KroneckerSum
section KroneckerCommutation
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B
end KroneckerCommutation
end Matrix
namespace Matrix
section KroneckerSumCalculus
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
end KroneckerSumCalculus
end Matrix
end
end
section
section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder
namespace Matrix
protected theorem linftyOpCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.linftyOpNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))
namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpCompleteSpace
end Norms.Operator
section EntrySeries
variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
theorem exp_series_hasSum_exp_apply {l : Type*} [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (i j : l) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M^k) i j) (exp M i j) := by
  let e := Matrix.entryLinearMap ℚ R i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M).map e.toAddMonoidHom he
  refine h.congr (fun k ↦ ?_)
  simp [e]
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)
end EntrySeries
variable {n : Type*} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]
end Matrix
end
end
section
section
noncomputable section
open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder
namespace Matrix
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)
theorem piSplitRight_def (i : ι) (α : ι → Type*) :
    piSplitRight i α = (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _) := by rfl
@[simp, grind =] theorem piSplitRight_apply_fst (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).1 = fun j : {j : ι // j ≠ i} ↦ σ j.1 := by rfl
@[simp, grind =] theorem piSplitRight_apply_snd (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).2 = σ i := by rfl
@[simp, grind =] theorem piSplitRight_symm_apply_self (i : ι)
    (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i) :
    (piSplitRight i α).symm (τ, a) i = a := by simp [piSplitRight_def]
@[simp, grind =] theorem piSplitRight_symm_apply_ne {i j : ι} (hj : j ≠ i)
    (τ : ∀ k : {k : ι // k ≠ i}, α k) (a : α i) :
    (piSplitRight i α).symm (τ, a) j = τ ⟨j, hj⟩ := by simp [piSplitRight_def, hj]
def sitePerm {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) R :=
  X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm
@[simp, grind =] theorem sitePerm_apply {R : Type*} (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePerm i X p q = X ((piSplitRight i α).symm p) ((piSplitRight i α).symm q) := by rfl
private lemma sitePerm_injective {R : Type*} (i : ι) :
    Function.Injective (sitePerm (R := R) (α := α) i) := by
  intro X Y h
  ext x y
  simpa only [sitePerm_apply, Equiv.symm_apply_apply] using
    congrFun (congrFun h (piSplitRight i α x)) (piSplitRight i α y)
theorem sitePerm_mul {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X * Y) = sitePerm i X * sitePerm i Y := by
  ext p q; simp only [sitePerm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (piSplitRight i α).symm _).symm
end SiteSplit
section SiteSplitAnalysis
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [RCLike 𝕜]
private lemma exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    exp (X.submatrix e e) = (exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b; simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]
private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) :
    exp (A ⊗ₖ (1 : Matrix n n 𝕜)) = exp A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hpow (k : ℕ) :
      (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := exp_series_hasSum_exp_apply
    (A ⊗ₖ (1 : Matrix n n 𝕜)) (i₁, i₂) (j₁, j₂)
  simp_rw [hpow, kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases hij : i₂ = j₂ <;>
    simp only [hij, ↓reduceIte, mul_one, mul_zero, smul_zero] at hsum ⊢
  · exact hsum.unique (exp_series_hasSum_exp_apply A i₁ j₁)
  · exact hsum.unique hasSum_zero
private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ exp B := by
  rw [← submatrix_prodComm_kronecker B (1 : Matrix m m 𝕜), exp_submatrix_equiv,
    exp_kronecker_one, submatrix_prodComm_kronecker]
@[simp] theorem exp_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    exp (sitePerm i X) = sitePerm i (exp X) := exp_submatrix_equiv (piSplitRight i α).symm X
end SiteSplitAnalysis
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)
theorem subsystemLift_def [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
        A).submatrix (piSplitRight i α) (piSplitRight i α) := by rfl
@[simp, grind =] theorem subsystemLift_apply [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) (σ τ : ∀ j, α j) :
    subsystemLift i A σ τ = if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0 := by
  have hfun : ((fun j : {j : ι // j ≠ i} ↦ σ j.1) = (fun j : {j : ι // j ≠ i} ↦ τ j.1)) ↔
      ∀ j, j ≠ i → σ j = τ j := by
    simp [funext_iff]
  simp [subsystemLift_def, Matrix.one_apply, hfun]
@[simp] theorem sitePerm_subsystemLift_self [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    sitePerm i (subsystemLift i A) =
      (1 : Matrix (∀ j : {j : ι // j ≠ i}, α j)
        (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ A := by
  ext p q; simp [sitePerm_apply, subsystemLift_def]
@[simp] theorem subsystemLift_zero [MulZeroOneClass R] (i : ι) :
    subsystemLift i (0 : Matrix (α i) (α i) R) = 0 := by ext; simp
@[simp] theorem subsystemLift_one [MulZeroOneClass R] (i : ι) :
    subsystemLift i (1 : Matrix (α i) (α i) R) = 1 := by
  ext σ τ; simp only [subsystemLift_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · by_cases hi : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj.symm ▸ hi else h j hj
      subst hst; simp
    · simp [hi, show σ ≠ τ from fun heq ↦ hi (congrFun heq i)]
  · simp [h, show σ ≠ τ from fun heq ↦ h fun j _ ↦ congrFun heq j]
@[simp] theorem subsystemLift_add [NonAssocSemiring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A + B) = subsystemLift i A + subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_smul {S : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    (i : ι) (c : S) (A : Matrix (α i) (α i) R) :
    subsystemLift i (c • A) = c • subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_mul [Semiring R] [∀ j, Fintype (α j)] (i : ι)
    (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A * B) = subsystemLift i A * subsystemLift i B := by
  apply sitePerm_injective i; simp only [sitePerm_mul, sitePerm_subsystemLift_self]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  by_cases h : τ₁ = τ₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h]
end SubsystemLift
section MultiKronecker
variable {ι R : Type*} {α : ι → Type*}
section PiKronecker
variable [Fintype ι]
def piKronecker [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := of fun σ τ ↦ ∏ i, M i (σ i) (τ i)
@[simp, grind =] theorem piKronecker_apply [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R)
    (σ τ : ∀ i, α i) : piKronecker M σ τ = ∏ i, M i (σ i) (τ i) := by rfl
@[simp] theorem piKronecker_one [CommMonoidWithZero R] [∀ i, DecidableEq (α i)] :
    piKronecker (fun i ↦ (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simpa [piKronecker_apply, Matrix.one_apply, h] using
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
theorem piKronecker_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M N : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M * piKronecker N = piKronecker (fun i ↦ M i * N i) := by
  ext σ τ; simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (σ i) k * N i k (τ i)).symm
@[simp] theorem piKronecker_conjTranspose [CommMonoid R] [StarMul R]
    (M : ∀ i, Matrix (α i) (α i) R) :
    (piKronecker M)ᴴ = piKronecker (fun i ↦ (M i)ᴴ) := by ext σ τ; simp [star_prod]
theorem sitePerm_piKronecker [DecidableEq ι] [CommMonoid R] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (piKronecker M) =
      piKronecker (fun j : {j : ι // j ≠ i} ↦ M j.1) ⊗ₖ M i := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, piKronecker_apply, kronecker_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.2, piSplitRight_symm_apply_ne j.2]
private lemma piKronecker_eq_one_of_isEmpty [CommMonoidWithZero R] [∀ i, DecidableEq (α i)]
    [IsEmpty ι] (M : ∀ i, Matrix (α i) (α i) R) : piKronecker M = 1 := by
  ext σ τ; simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]
end PiKronecker
section MultiKroneckerSum
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
def multiKroneckerSum [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := ∑ i, subsystemLift i (U i)
theorem multiKroneckerSum_def [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum U = ∑ i, subsystemLift i (U i) := by rfl
private lemma sitePerm_subsystemLift_of_ne [MulZeroOneClass R] {i k : ι} (hk : k ≠ i)
    (A : Matrix (α k) (α k) R) :
    sitePerm i (subsystemLift k A) =
      subsystemLift (ι := {j : ι // j ≠ i}) ⟨k, hk⟩ A ⊗ₖ
        (1 : Matrix (α i) (α i) R) := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, subsystemLift_apply, kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hiff : (∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
          (piSplitRight i α).symm (τ₂, a₁) j) ↔
        ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j :=
      ⟨fun h j hjk ↦ by simpa [j.2] using h j.1 (fun heq ↦ hjk (Subtype.ext heq)),
       fun h j hjk ↦ if hji : j = i then by subst hji; simp else by
         simpa [hji] using h ⟨j, hji⟩ (fun heq ↦ hjk (congrArg Subtype.val heq))⟩
    by_cases hcond : ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j
    · simp only [eq_true hcond, eq_true (hiff.mpr hcond), ↓reduceIte,
        piSplitRight_symm_apply_ne hk, mul_one]
    · simp only [eq_false hcond, eq_false (mt hiff.mp hcond), ↓reduceIte, zero_mul]
  · simp [ha, eq_false fun h : ∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
      (piSplitRight i α).symm (τ₂, a₂) j ↦ ha (by simpa using h i hk.symm)]
theorem sitePerm_multiKroneckerSum [Semiring R] (i : ι) (U : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (multiKroneckerSum U) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.1)) (U i) := by
  rw [multiKroneckerSum_def, kroneckerSum_def, multiKroneckerSum_def,
    show sitePerm i (∑ k, subsystemLift k (U k)) =
      ∑ k, sitePerm i (subsystemLift k (U k)) by ext p q; simp [Matrix.sum_apply],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sitePerm_subsystemLift_self, add_comm,
    show (∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1)) ⊗ₖ
        (1 : Matrix (α i) (α i) R) =
      ∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1) ⊗ₖ (1 : Matrix (α i) (α i) R) by
      ext p q; simp [Matrix.sum_apply, Finset.sum_mul]]
  congr 1; exact (Finset.sum_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.ne_of_mem_erase hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (sitePerm_subsystemLift_of_ne j.2 (U j.1)).symm).symm
end MultiKroneckerSum
section ExpLog
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exp_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    exp (kroneckerSum A B) = exp A ⊗ₖ exp B := by
  rw [kroneckerSum_def, Matrix.exp_add_of_commute _ _ (commute_kronecker_one_one_kronecker A B),
    exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
theorem exp_multiKroneckerSum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] (U : ∀ i, Matrix (α i) (α i) 𝕜) :
    exp (multiKroneckerSum U) = piKronecker (fun i ↦ exp (U i)) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show multiKroneckerSum U = 0 by simp [multiKroneckerSum_def],
      NormedSpace.exp_zero, piKronecker_eq_one_of_isEmpty]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    apply sitePerm_injective i₀
    rw [← exp_sitePerm, sitePerm_multiKroneckerSum, exp_kroneckerSum,
      ih _ (by rw [Fintype.card_subtype_compl, hn]; simp), sitePerm_piKronecker]
end ExpLog
end MultiKronecker
end Matrix
end
end
end
section
section
namespace QuantumInformation
open scoped Matrix
section SubsystemLiftAndBond
theorem subsystemLift_eq_piKronecker_update {ι R : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)] [CommMonoidWithZero R]
    (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun j ↦ (1 : Matrix (α j) (α j) R)) i A) := by
  ext x y
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  split_ifs with hxy
  · rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hji
      rw [Function.update_of_ne hji, hxy j hji, Matrix.one_apply_eq]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · push Not at hxy
    obtain ⟨j, hji, hne⟩ := hxy
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hne]
def subsystemLiftAlgHom {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι) :
    Matrix (α i) (α i) R →ₐ[R] Matrix (∀ j, α j) (∀ j, α j) R where
  toFun := Matrix.subsystemLift i
  map_one' := Matrix.subsystemLift_one i
  map_mul' := Matrix.subsystemLift_mul i
  map_zero' := Matrix.subsystemLift_zero i
  map_add' := Matrix.subsystemLift_add i
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.subsystemLift_smul, Matrix.subsystemLift_one]
@[simp]
theorem subsystemLiftAlgHom_apply {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    subsystemLiftAlgHom i A = Matrix.subsystemLift i A := by rfl
end SubsystemLiftAndBond
end QuantumInformation
end
end
section
section
namespace Matrix
end Matrix
end
end
section
section
open Matrix Complex
open scoped ComplexConjugate
namespace TauCeti
def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
theorem pauli_apply (x : Fin 3 → ℝ) :
    pauli x = !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)] :=
  (rfl)
@[simp]
theorem trace_pauli (x : Fin 3 → ℝ) : (pauli x).trace = 0 := by
  simp [pauli_apply, trace_fin_two]
end TauCeti
end
end
section
open scoped ComplexConjugate
section
open Matrix Complex
namespace TauCeti
variable (U V : Matrix.unitaryGroup (Fin 2) ℂ)
end TauCeti
end
end
section
section
namespace Matrix
def reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R] [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    Matrix m m A ≃⋆ₐ[R] Matrix n n A where
  __ := reindexRingEquiv A e
  __ := reindexLinearEquiv R A e e
  map_star' _ := rfl
@[simp] theorem coe_reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R]
    [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    ⇑(reindexStarAlgEquiv R A e) = reindex e e := rfl
end Matrix
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
abbrev qubitBitMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv A
noncomputable def qubitSiteEmbedding {n : ℕ} (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (subsystemLiftAlgHom (α := fun _ : Fin n ↦ Bool) i).comp
    (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toAlgHom
private theorem siteEmbedding_bitPauli {n : ℕ} (i : Fin n) (x z : Bool) :
    qubitSiteEmbedding i (pauliBitMat x z) =
      pauliNMat 0 (Function.update (fun _ ↦ false) i x)
        (Function.update (fun _ ↦ false) i z) := by
  simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
    AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i
    (qubitBitMatrix (pauliBitMat x z)) = _
  rw [subsystemLift_eq_piKronecker_update]
  ext u v
  rw [Matrix.piKronecker_apply, pauliNMat_def, pauliPhase_zero, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne h, pauliBitMat_false_false, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
theorem sitePauli_eq_embedding {n : ℕ} (i : Fin n) (a : Fin 3) :
    sitePauli a i = qubitSiteEmbedding i (TauCeti.pauli (Pi.single a 1)) := by
  have hz : Function.update (fun _ : Fin n ↦ false) i false = (fun _ ↦ false) := by
    exact Function.update_eq_self i _
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · have e : TauCeti.pauli (Pi.single (0 : Fin 3) 1) = pauliBitMat true false := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliXMat] <;> decide
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
  · have e : TauCeti.pauli (Pi.single (1 : Fin 3) 1) = pauliBitMat true true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliYMat] <;> decide
    rw [e, siteEmbedding_bitPauli]
    rfl
  · have e : TauCeti.pauli (Pi.single (2 : Fin 3) 1) = pauliBitMat false true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliZMat, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide]
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
noncomputable def collectiveUnitary (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have e : qubitBitMatrix U.val * (qubitBitMatrix U.val)ᴴ = 1 := by
      change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
      rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
    simpa only [e] using
      (Matrix.piKronecker_one (α := fun _ : Fin n ↦ Bool) (R := ℂ))⟩
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
open scoped Matrix.Norms.L2Operator
theorem norm_siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) : ‖siteSpin a i‖ = 1 / 2 := by
  have hu : ‖sitePauli a i‖ = 1 := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · exact CStarRing.norm_coe_unitary (pauliSiteX i)
    · exact CStarRing.norm_coe_unitary (pauliSiteY i)
    · exact CStarRing.norm_coe_unitary (pauliSiteZ i)
  rw [siteSpin, norm_smul, hu]
  norm_num
end Papers.arxiv_2607_21798
end
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 HeisenbergPort
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram
noncomputable def coldMagnetization (n : ℕ+) : Op n :=
  ((2/(n : ℝ) : ℝ) : ℂ) • (groundProj n * Stot n 2 * groundProj n)
private theorem ground_star_projection (n : ℕ+) : IsStarProjection (groundProj n) := by
  refine ⟨?_,(ground_projection_hermitian n).isSelfAdjoint⟩
  change groundProj n * groundProj n = groundProj n
  change specProj _ _ * specProj _ _ = specProj _ _
  rw [HeisenbergPort.specProj_cfc]
  exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
theorem coldMagnetization_norm_le (n : ℕ+) : ‖coldMagnetization n‖ ≤ 1 := by
  have hS : ‖Stot n 2‖ ≤ (n:ℝ)/2 := by
    rw [Stot_eq_collectiveSpin]
    unfold collectiveSpin
    exact (norm_sum_le _ _).trans (by simp [norm_siteSpin]; ring_nf; rfl)
  have hP := (ground_star_projection n).norm_le
  have hns : ‖groundProj n * Stot n 2 * groundProj n‖ ≤ (n:ℝ)/2 := calc
    _ ≤ (‖groundProj n‖ * ‖Stot n 2‖) * ‖groundProj n‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1*((n:ℝ)/2))*1 := mul_le_mul (mul_le_mul hP hS (norm_nonneg _) zero_le_one)
      hP (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hn : 0 < (n:ℝ) := by positivity
  rw [coldMagnetization, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hns (by positivity)).trans (le_of_eq (by field_simp))
open scoped MatrixOrder ComplexOrder in
theorem coldMagnetization_order_bounds (n : ℕ+) :
    -(1 : Op n) ≤ coldMagnetization n ∧ coldMagnetization n ≤ 1 := by
  have herm : IsSelfAdjoint (coldMagnetization n) := by
    change (coldMagnetization n)ᴴ = _
    simp only [coldMagnetization, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Complex.star_def, Complex.conj_ofReal, (ground_projection_hermitian n).eq,
      (Stot_isHermitian n 2).eq, mul_assoc]
  have mono : algebraMap ℝ (Op n) ‖coldMagnetization n‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (coldMagnetization_norm_le n) (zero_le_one : (0 : Op n) ≤ 1)
  exact ⟨(neg_le_neg mono).trans herm.neg_algebraMap_norm_le_self, herm.le_algebraMap_norm_self.trans mono⟩
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
theorem jordan_state_pair {n : ℕ} (Y : Op n) (hY : Y.IsHermitian)
    (ht : Y.trace = 0) (hn : Y ≠ 0) :
    ∃ (p : ℝ) (η ξ : Op n), 0 < p ∧ IsState η ∧ IsState ξ ∧
      Y = (p : ℂ) • (η - ξ) ∧ WildeQIT.traceNorm Y = 2*p := by
  let P : Op n := Y⁺
  let N : Op n := Y⁻
  have hP : P.PosSemidef := (CFC.posPart_nonneg Y).posSemidef
  have hN : N.PosSemidef := (CFC.negPart_nonneg Y).posSemidef
  have sub : P - N = Y := CFC.posPart_sub_negPart Y hY.isSelfAdjoint
  have eq : P.trace = N.trace := sub_eq_zero.mp (by rw [← Matrix.trace_sub, sub,ht])
  have nz : P.trace ≠ 0 := by
    intro hz
    rw [hP.trace_eq_zero_iff.mp hz,hN.trace_eq_zero_iff.mp (eq ▸ hz),sub_zero] at sub
    exact hn sub.symm
  let p := P.trace.re
  have cp : (p : ℂ) = P.trace := Complex.ext rfl (Complex.nonneg_iff.mp hP.trace_nonneg).2
  have hp : 0 < p := lt_of_le_of_ne (Complex.nonneg_iff.mp hP.trace_nonneg).1 (by
    intro z
    apply nz
    rw [← cp, ← z, Complex.ofReal_zero])
  let η := ((p : ℂ)⁻¹) • P
  let ξ := ((p : ℂ)⁻¹) • N
  have hc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have ic : (0 : ℂ) ≤ (p : ℂ)⁻¹ := by rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.mpr hp).le
  have density (D : Op n) (hD : D.PosSemidef) (tr : D.trace = (p : ℂ)) :
      IsState ((p : ℂ)⁻¹ • D) := ⟨hD.smul ic,by rw [Matrix.trace_smul,smul_eq_mul,tr,inv_mul_cancel₀ hc]⟩
  refine ⟨p,η,ξ,hp,density _ hP cp.symm,density _ hN (eq.symm.trans cp.symm),?_,?_⟩
  · simp only [η,ξ,← smul_sub,smul_smul,mul_inv_cancel₀ hc,one_smul,sub]
  · change (CFC.abs Y).trace.re = 2*p
    rw [← CFC.posPart_add_negPart Y hY.isSelfAdjoint,Matrix.trace_add,Complex.add_re]
    change P.trace.re + N.trace.re = 2*P.trace.re
    rw [← eq]
    ring
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
theorem eigenvalue_of_hsAdjoint_eigenvector (L : Module.End ℂ (Op n))
    {z : ℂ} {Y : Op n} (hY : Y ≠ 0) (he : hsAdjoint L Y = z • Y) :
    L.HasEigenvalue (star z) := by
  by_contra h
  have hz : LinearMap.ker (L - star z • 1) = ⊥ := by
    rw [← Module.End.eigenspace_def]
    exact not_not.mp h
  have onto : Function.Surjective ⇑(L - star z • (1 : Module.End ℂ (Op n))) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
      (LinearMap.ker_eq_bot.mp hz)
  obtain ⟨X, hX⟩ := onto Y
  change L X - star z • X = Y at hX
  have hx := eq_add_of_sub_eq hX
  have dual := hsAdjoint_trace L X Y
  rw [he,hx] at dual
  simp only [Matrix.mul_smul,conjTranspose_add,conjTranspose_smul,star_star,add_mul,
    Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul] at dual
  have zero : (Yᴴ*Y).trace = 0 := by linear_combination -dual
  exact hY (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zero)
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
private theorem comm_on_support {n : ℕ} {P A B X : Op n}
    (left : A * P = B * P) (right : P * A = P * B)
    (px : P * X = X) (xp : X * P = X) :
    MFHeisGibbs.comm A X = MFHeisGibbs.comm B X := by
  have l := congrArg (· * X) left
  have r := congrArg (X * ·) right
  simp only [mul_assoc, px] at l
  simp only [← mul_assoc, xp] at r
  exact congrArg₂ (· - ·) l r
private theorem comm_supported {n : ℕ} {P B X : Op n} (bp : Commute B P)
    (px : P * X = X) (xp : X * P = X) :
    P * MFHeisGibbs.comm B X = MFHeisGibbs.comm B X ∧
    MFHeisGibbs.comm B X * P = MFHeisGibbs.comm B X := by
  unfold MFHeisGibbs.comm
  constructor
  · rw [mul_sub, ← mul_assoc P B, ← bp.eq, mul_assoc, px, ← mul_assoc, px]
  · rw [sub_mul, mul_assoc, xp, mul_assoc, bp.eq, ← mul_assoc, xp]
private theorem elastic_term (n : ℕ+) (r : ℝ) (i : Fin n) (a : Fin 3)
    (hel : sig i a 0 * groundProj n = ((r : ℂ) • Stot n a) * groundProj n)
    (X : Op n) (px : groundProj n * X = X) (xp : X * groundProj n = X) :
    dissipator (sig i a 0) X =
      (-(1/2) * (r : ℂ)^2) • MFHeisGibbs.comm (Stot n a) (MFHeisGibbs.comm (Stot n a) X) := by
  let B := (r : ℂ) • Stot n a
  change sig i a 0 * groundProj n = B * groundProj n at hel
  have sa : (sig i a 0)ᴴ = sig i a 0 := by simpa using (sig_reflect i a 0).symm
  have sb : Bᴴ = B := by simp [B,(Stot_isHermitian n a).eq]
  have right : groundProj n * sig i a 0 = groundProj n * B := by
    simpa only [conjTranspose_mul,sa,sb,(ground_projection_hermitian _).eq]
      using congrArg Matrix.conjTranspose hel
  have bp : Commute B (groundProj n) :=
    hel.symm.trans ((zero_frequency_ground i a).eq.trans right)
  have he := comm_on_support hel right px xp
  have hs := comm_supported bp px xp
  have hd := tracial_dissipator (sig i a 0) X sa
  rw [he,comm_on_support hel right hs.1 hs.2] at hd
  simp only [B, MFHeisGibbs.comm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    smul_smul] at hd ⊢
  rw [neg_eq_iff_eq_neg.mp hd, ← neg_smul]
  congr 1
  ring
theorem cold_ground_generator_of_elastic (n : ℕ+) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0) (r : ℝ)
    (hel : ∀ (i : Fin n) (a : Fin 3), sig i a 0 * groundProj n =
      ((r : ℂ) • Stot n a) * groundProj n)
    (X : Op n) (hX : X.IsHermitian) (px : groundProj n * X = X) :
    hsAdjoint (lindbladOf (frequencyTransition k n)) X =
      (star (k 0 0) * (n : ℂ) * (-(1/2) * (r : ℂ)^2)) • Cad n X := by
  classical
  have xp : X * groundProj n = X := by
    simpa only [conjTranspose_mul,hX.eq,(ground_projection_hermitian _).eq]
      using congrArg Matrix.conjTranspose px
  have lower (w : ℝ) (_ : w ∈ bohr n) (hw : w < 0) (i : Fin n) (a : Fin 3) :
      sig i a w * X = 0 := by
    rw [← px, ← mul_assoc]
    change bohrComp _ (pauliAt i a) w * groundProj n * X = 0
    rw [negative_frequency_ground hw,zero_mul]
  rw [cold_adjoint_on_dark n k hk X hX lower]
  simp only [Fintype.sum_prod_type,fun i a => elastic_term n r i a (hel i a) X px xp,← Finset.smul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
  simp only [Cad, pow_two, Module.End.mul_eq_comp, LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,MFHeisGibbs.comm]
  module
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
def swapDefect (i j : Fin n) : Op n := if i=j then 0 else 1 - swapOp i j
private theorem swap_defect_identity (i j : Fin n) :
    swapDefect i j = (1/2:ℂ) • (1:Op n) + (if i=j then 1 else 0) -
      (2:ℂ) • ∑ a, spinAt i a * spinAt j a := by
  by_cases eq : i=j
  · subst j
    simp only [swapDefect,Fin.sum_univ_three,← sq,DaviesMissionPort.localSpin_sq]
    change (0:Op n) = (1/2:ℂ) • 1 + 1 - (2:ℂ) • ((1/4:ℂ) • 1 + (1/4:ℂ) • 1 + (1/4:ℂ) • 1)
    module
  · rw [swapDefect,if_neg eq,if_neg eq,add_zero,pair_spin eq]
    module
theorem sum_swap_defect (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, swapDefect i j =
      (((n:ℂ)^2/2+n) • (1:Op n)) - (2:ℂ) • S2tot n := by
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot,DaviesMissionPort.spinAt_eq_half,Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot,← spinsum,Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [swap_defect_identity,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_fin,
    ← Finset.smul_sum,← pairs]
  module
private theorem ground_casimir (n : ℕ+) :
    S2tot n * groundProj n = (((n:ℂ)/2)*((n:ℂ)/2+1)) • groundProj n := by
  have e : groundProj n = Radial.spinLevelProjector n 0 := by
    rw [groundProj,ground_energy,HeisenbergPort.specProj_cfc]
    exact Radial.Hn_eigenspaceProj n (gridSpin n 0)
  rw [e]
  change S2tot n * Pi n (gridSpin n 0) = _ • Pi n (gridSpin n 0)
  rw [casimir_mul_Pi,← Complex.coe_smul,gridSpin_eq]
  simp
theorem swap_fixes_ground (n : ℕ+) (i j : Fin (n:ℕ)) (hne : i ≠ j) :
    swapOp i j * groundProj n = groundProj n := by
  let P := groundProj n
  let D := fun i j : Fin (n:ℕ) => swapDefect i j
  have prod (i j : Fin (n:ℕ)) : (D i j)ᴴ * D i j = (2:ℂ) • D i j := by
    by_cases eq : i=j
    · simp [D,swapDefect,eq]
    · have hs : (swapOp i j)ᴴ = swapOp i j := by rw [swapOp,permU_adjoint,Equiv.swap_inv]
      have hu := Matrix.mem_unitaryGroup_iff.mp (permU_unitary (Equiv.swap i j))
      change swapOp i j * (swapOp i j)ᴴ = 1 at hu
      rw [hs] at hu
      simp only [D,swapDefect,if_neg eq,conjTranspose_sub,conjTranspose_one,hs]
      rw [sub_mul,one_mul,mul_sub,mul_one,hu,two_smul]; abel
  have z : (∑ i : Fin (n:ℕ), ∑ j : Fin (n:ℕ), D i j) * P = 0 := by
    rw [show (∑ i : Fin (n:ℕ), ∑ j : Fin (n:ℕ), D i j) = _ from sum_swap_defect (n:ℕ),
      sub_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,ground_casimir,smul_smul]
    module
  let g := fun i j : Fin (n:ℕ) => ((D i j * P)ᴴ * (D i j * P)).trace
  have nonneg (i j) : 0 ≤ g i j := (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have zero : ∑ i, ∑ j, g i j = 0 := by
    have each (i j) : (D i j * P)ᴴ * (D i j * P) = (2:ℂ) • (Pᴴ * (D i j * P)) := by
      rw [conjTranspose_mul,mul_assoc,← mul_assoc (D i j)ᴴ,prod,Matrix.smul_mul,Matrix.mul_smul]
    simp only [g,each,← trace_sum,← Finset.smul_sum,← Finset.mul_sum,← Finset.sum_mul,z,mul_zero,smul_zero,trace_zero]
  have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => nonneg i j))).mp zero i (Finset.mem_univ i)
  have zj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg i j)).mp zi j (Finset.mem_univ j)
  have zn := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zj
  change (if i=j then 0 else 1-swapOp i j) * groundProj n = 0 at zn
  rw [if_neg hne,sub_mul,one_mul,sub_eq_zero] at zn
  exact zn.symm
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry
namespace PhaseDiagram
theorem permU_pauli_frequency {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) (w : ℝ) :
    permU π * sig i a w = sig (π i) a w * permU π := by
  have hH : Commute (Hn n) (permU π) := (permU_commutes_casimir π).symm.smul_left _
  have proj (e : ℝ) : Commute (permU π) (specProj (Hn_isHermitian n) e) := by
    rw [HeisenbergPort.specProj_cfc]
    exact (hH.cfc_real _).symm
  classical
  simp only [sig, bohrComp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · calc
      _ = specProj (Hn_isHermitian n) b * ((permU π * pauliAt i a) * specProj (Hn_isHermitian n) c) := by
        simp only [mul_assoc, (proj b).left_comm]
      _ = _ := by simp only [permU_local, mul_assoc, (proj c).eq]
  · simp
theorem elastic_ground {n : ℕ+} (i : Fin (n : ℕ)) (a : Fin 3) :
    sig i a 0 * groundProj n = (2 / (n : ℂ)) • (Stot n a * groundProj n) := by
  have same (j : Fin (n : ℕ)) : sig j a 0 * groundProj n = sig i a 0 * groundProj n := by
    by_cases h : i = j
    · rw [h]
    have fixes := swap_fixes_ground n i j h
    have move : swapOp i j * sig i a 0 = sig j a 0 * swapOp i j := by
      simpa only [swapOp, Equiv.swap_apply_left] using permU_pauli_frequency (Equiv.swap i j) i a 0
    calc
      sig j a 0 * groundProj n = sig j a 0 * (swapOp i j * groundProj n) := by rw [fixes]
      _ = swapOp i j * (sig i a 0 * groundProj n) := by rw [← mul_assoc, ← move, mul_assoc]
      _ = (swapOp i j * groundProj n) * sig i a 0 := by rw [(zero_frequency_ground i a).eq, mul_assoc]
      _ = sig i a 0 * groundProj n := by rw [fixes,(zero_frequency_ground i a).eq]
  have total := congrArg (· * groundProj n) (sum_zero_mode (n : ℕ) a)
  simp only [Finset.sum_mul, same, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Matrix.smul_mul] at total
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.property.ne'
  calc
    _ = (n : ℂ)⁻¹ • ((n : ℂ) • (sig i a 0 * groundProj n)) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [total, smul_smul, div_eq_mul_inv, mul_comm]
end PhaseDiagram
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
end DaviesPort.ScalarSector
end
section
section
namespace TauCeti
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
namespace SU2
noncomputable def torusMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), ((z : ℂ))⁻¹]
@[simp]
theorem torusMatrix_one : torusMatrix 1 = 1 := by
  rw [torusMatrix, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp
@[simp]
theorem torusMatrix_mul (z w : Circle) :
    torusMatrix (z * w) = torusMatrix z * torusMatrix w := by
  rw [torusMatrix, torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]
@[simp]
theorem star_torusMatrix (z : Circle) : star (torusMatrix z) = torusMatrix z⁻¹ := by
  have hz : star (z : ℂ) = ((z : ℂ))⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  rw [Matrix.star_eq_conjTranspose, torusMatrix, torusMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp [hz]
@[simp]
theorem det_torusMatrix (z : Circle) : (torusMatrix z).det = 1 := by
  rw [torusMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]
theorem torusMatrix_mem (z : Circle) :
    torusMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_torusMatrix z⟩
  rw [Matrix.mem_unitaryGroup_iff, star_torusMatrix, ← torusMatrix_mul, mul_inv_cancel,
    torusMatrix_one]
noncomputable def torusHom : Circle →* SU2 where
  toFun z := ⟨torusMatrix z, torusMatrix_mem z⟩
  map_one' := Subtype.ext torusMatrix_one
  map_mul' z w := Subtype.ext (torusMatrix_mul z w)
@[simp]
theorem coe_torusHom (z : Circle) : (torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = torusMatrix z := (rfl)
noncomputable def torusExp (θ : ℝ) : SU2 := torusHom (Circle.exp θ)
@[simp]
theorem coe_torusExp (θ : ℝ) :
    (torusExp θ : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
  rw [torusExp, coe_torusHom, torusMatrix]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_neg]
@[simp]
theorem torusExp_add (θ φ : ℝ) : torusExp (θ + φ) = torusExp θ * torusExp φ := by
  rw [torusExp, torusExp, torusExp, Circle.exp_add, map_mul]
@[simp]
theorem torusExp_zero : torusExp 0 = 1 := by rw [torusExp, Circle.exp_zero, map_one]
@[simp]
theorem torusExp_neg (θ : ℝ) : torusExp (-θ) = (torusExp θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torusExp_add, neg_add_cancel, torusExp_zero])
end SU2
end TauCeti
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]
private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep QuantumInformation
open scoped InnerProductSpace ComplexConjugate ComplexOrder
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := spinAdjoint (collectiveSpin n a)
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
open Set
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
open scoped Topology ContDiff
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
end
end Papers.arxiv_2607_21798
end
section
section
namespace PaperLib
open Finset Real
end PaperLib
end
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Sl2StarRep
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinLevelProjector (n : ℕ+) (u : SpinLevel n) :
    Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ :=
  spinProjector n (twiceSectorSpin n u)
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have he : twiceSectorSpin n u = twiceSectorSpin n v ↔ u = v := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp [spinLevelProjector, spinProjector_mul, he]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Matrix Finset
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
section
namespace Matrix
variable {R : Type*} [CommRing R]
end Matrix
end
end
section
section
namespace Matrix.specialUnitaryGroup
variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α] [StarRing α]
end Matrix.specialUnitaryGroup
end
end
section
section
namespace SU2
open Matrix Complex TauCeti TauCeti.SU2
open scoped Matrix.Norms.Operator
private lemma pauli_zero_eq : pauli (Pi.single 0 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_one_eq : pauli (Pi.single 1 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_two_eq : pauli (Pi.single 2 1) =
    Matrix.of fun | 0, 0 => (1 : ℂ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma exp_mul_I_ofReal (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  have h := Complex.exp_mul_I (x : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  linear_combination h
private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)
noncomputable def rotZ (θ : ℝ) : SU2 := torusExp (-(θ / 2))
theorem rotZ_def (θ : ℝ) : rotZ θ = torusExp (-(θ / 2)) := (rfl)
@[simp, grind =]
theorem coe_rotZ (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-((θ : ℂ) * Complex.I / 2)),
        Complex.exp ((θ : ℂ) * Complex.I / 2)] := by
  rw [rotZ_def, coe_torusExp]; congr 1; ext i; fin_cases i <;> simp <;> ring_nf
theorem coe_rotZ_eq_pauli (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 2 1) := by
  have h0 : Complex.exp (-((θ : ℂ) * Complex.I / 2)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I / 2) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show (θ : ℂ) * Complex.I / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal]
  rw [coe_rotZ, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
private lemma coe_rotZ_eq_of (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [coe_rotZ_eq_pauli, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ := by
  rw [rotZ_def, rotZ_def, neg_div, neg_neg, ← torusExp_neg, neg_neg]
private noncomputable def rotXMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
  | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotXMat_mem (θ : ℝ) : rotXMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] <;>
      first | linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq | ring
  · rw [Matrix.det_fin_two]; simp only [rotXMat, Matrix.of_apply]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
noncomputable def rotX (θ : ℝ) : SU2 := ⟨rotXMat θ, rotXMat_mem θ⟩
@[simp, grind =]
theorem coe_rotX (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
      | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
private noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
  | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotYMat_mem (θ : ℝ) : rotYMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotYMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      first | linear_combination hcs | ring
  · rw [Matrix.det_fin_two]; simp only [rotYMat, Matrix.of_apply]; linear_combination hcs
noncomputable def rotY (θ : ℝ) : SU2 := ⟨rotYMat θ, rotYMat_mem θ⟩
@[simp, grind =]
theorem coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
      | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ := by
  apply Subtype.ext
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) = (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.cos_add] : Real.cos ((θ₁ + θ₂) / 2) = _)
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) = (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.sin_add] : Real.sin ((θ₁ + θ₂) / 2) = _)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, coe_rotY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;> ring
@[simp]
theorem rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotY_add, neg_add_cancel, rotY_zero])
private lemma coe_rotY_pi_div_two :
    (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 1) := by
  rw [coe_rotY, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotY_neg_pi_div_two :
    (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1) := by
  rw [coe_rotY, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotZ_pi_div_two :
    (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 - Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 + Complex.I) := by
  rw [coe_rotZ_eq_of, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma coe_rotZ_neg_pi_div_two :
    (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 - Complex.I) := by
  rw [coe_rotZ_eq_of, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma su2_isUnit_coe (g : SU2) : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ), ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ),
    by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]⟩, rfl⟩
private lemma su2_coe_inv_eq (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one])
theorem rotY_pi_div_two_conj_rotZ (θ : ℝ) :
    rotY (Real.pi / 2) * rotZ θ * (rotY (Real.pi / 2))⁻¹ = rotX θ := by
  rw [← rotY_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two,
    coe_rotZ_eq_of, coe_rotX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c] <;> ring
theorem rotZ_pi_div_two_conj_rotX (θ : ℝ) :
    rotZ (Real.pi / 2) * rotX θ * (rotZ (Real.pi / 2))⁻¹ = rotY θ := by
  rw [← rotZ_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two,
    coe_rotX, coe_rotY]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hI3] <;> ring
theorem coe_rotZ_eq_exp (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1)) := by
  have hsmul : (-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1) =
      Matrix.diagonal ![-((θ : ℂ) * Complex.I / 2), (θ : ℂ) * Complex.I / 2] := by
    rw [pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal, coe_rotZ]
  congr 1; ext i; fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
theorem coe_rotX_eq_exp (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 0 1)) := by
  let y := (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 0 1) = y * pauli (Pi.single 2 1) * y⁻¹ := by
    rw [show y⁻¹ = (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotY _), ← rotY_neg], show y = (rotY (Real.pi / 2) : _) from rfl,
      coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two, pauli_zero_eq, pauli_two_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] <;>
      first | linear_combination sqrt_two_sq_c / 2 | linear_combination -(sqrt_two_sq_c / 2) | ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotZ_eq_exp, su2_coe_inv_eq]
  simpa [y] using (congrArg Subtype.val (rotY_pi_div_two_conj_rotZ θ)).symm
theorem coe_rotY_eq_exp (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 1 1)) := by
  let z := (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 1 1) = z * pauli (Pi.single 0 1) * z⁻¹ := by
    rw [show z⁻¹ = (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotZ _), ← rotZ_neg], show z = (rotZ (Real.pi / 2) : _) from rfl,
      coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two, pauli_one_eq, pauli_zero_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;>
      ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotX_eq_exp, su2_coe_inv_eq]
  simpa [z] using (congrArg Subtype.val (rotZ_pi_div_two_conj_rotX θ)).symm
end SU2
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace QuantumInformation
noncomputable def collectiveSU2 (n : ℕ) (U : TauCeti.SU2) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  collectiveUnitary n ⟨U.val, Matrix.specialUnitaryGroup_le_unitaryGroup U.property⟩
open scoped Matrix.Norms.Operator in
private theorem collective_exp (n : ℕ) (U : TauCeti.SU2) (t : ℝ) (a : Fin 3)
    (h : U.val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1))) :
    (collectiveSU2 n U).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  let P := TauCeti.pauli (Pi.single a 1)
  let c : ℂ := -((t : ℂ) * Complex.I / 2)
  have hmap : qubitBitMatrix (exp (c • P)) = exp (qubitBitMatrix (c • P)) := by
    apply NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv)
    exact (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) = _
  rw [h]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix (exp (c • P))) = _
  simp_rw [hmap]
  rw [← Matrix.exp_multiKroneckerSum]
  congr 1
  rw [Matrix.multiKroneckerSum_def, collectiveSpin, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsite : qubitSiteEmbedding i (c • P) =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (c • P)) := by
    simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
      AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
    rfl
  rw [← hsite]
  rw [map_smul, siteSpin, sitePauli_eq_embedding, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  dsimp [c]
  ring
noncomputable def axisRotation (a : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  match a with
  | 0 => SU2.rotX t
  | 1 => SU2.rotY t
  | 2 => SU2.rotZ t
open scoped Matrix.Norms.Operator in
theorem axisRotation_exp (a : Fin 3) (t : ℝ) :
    (axisRotation a t).val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1)) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact SU2.coe_rotX_eq_exp t
  · exact SU2.coe_rotY_eq_exp t
  · exact SU2.coe_rotZ_eq_exp t
open scoped Matrix.Norms.Operator in
private theorem commute_of_commute_exp {d : Type*} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (h : ∀ t : ℝ, Commute (exp (t • A)) X) : Commute A X := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    have hd := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at hd
    exact hd
  have hfun : (fun t : ℝ ↦ exp (t • A) * X) = fun t : ℝ ↦ X * exp (t • A) :=
    funext fun t ↦ (h t).eq
  have hl := he.mul_const X
  rw [hfun] at hl
  exact hl.unique (he.const_mul X)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem spinLevelProjector_cfc (n : ℕ+) (u : SpinLevel n) :
    spinLevelProjector n u =
      cfc (Set.indicator {spinLevelEnergy n u} 1) (workingHamiltonian n) := by
  rw [← PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_eigenspaceProj_level]
  rfl
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
theorem spinLevelProjector_commute_axis (n : ℕ+) (u : SpinLevel n) (a : Fin 3) :
    Commute (spinLevelProjector n u) (collectiveSpin n a) := by
  rw [spinLevelProjector_cfc]
  exact cfc_workingHamiltonian_commute_collectiveSpin n a _
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesPort.TensorCoordinates
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
theorem casimir_eq (n : ℕ) : (-2 : ℂ) • Lsu2 n = observableCasimir n := by
  simp only [Lsu2, observableCasimir, Finset.smul_sum, smul_smul,
    Stot_eq_collectiveSpin, adL, spinAdjoint, pow_two]
  norm_num
  rfl
end DaviesPort.TensorCoordinates
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
theorem adjoint_mul_projector (n : ℕ+) (u : SpinLevel n) (a : Fin 3)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    adjointAxis n a (spinLevelProjector n u * X) = spinLevelProjector n u * adjointAxis n a X := by
  rw [adjointAxis, spinAdjoint_apply, spinAdjoint_apply, ← mul_assoc,
    (spinLevelProjector_commute_axis n u a).symm.eq]
  simp only [Matrix.mul_sub, mul_assoc]
theorem observableCasimir_mul_projector (n : ℕ+) (u : SpinLevel n)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    observableCasimir n (spinLevelProjector n u * X) =
      spinLevelProjector n u * observableCasimir n X := by
  simp only [observableCasimir, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change adjointAxis n a (adjointAxis n a (spinLevelProjector n u * X)) =
    spinLevelProjector n u * adjointAxis n a (adjointAxis n a X)
  rw [adjoint_mul_projector, adjoint_mul_projector]
end Papers.arxiv_2607_21798
end
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
private theorem magnetization_ground_projector (n : ℕ+) :
    groundProj n = spinLevelProjector n 0 := by
  change specProj (Hn_isHermitian (n : ℕ)) (groundEnergy n) = _
  rw [ground_energy,HeisenbergPort.specProj_cfc,HeisenbergPort.Hn_eq_workingHamiltonian]
  exact workingHamiltonian_eigenspaceProj_level n 0
private theorem coldMagnetization_eq (n : ℕ+) :
    coldMagnetization n = ((2/(n:ℝ):ℝ):ℂ) •
      (spinLevelProjector n 0 * collectiveSpin n 2) := by
  rw [coldMagnetization,magnetization_ground_projector,HeisenbergPort.Stot_eq_collectiveSpin]
  rw [(spinLevelProjector_commute_axis n 0 2).eq,mul_assoc,
    spinLevelProjector_mul,if_pos rfl,(spinLevelProjector_commute_axis n 0 2).symm.eq]
theorem coldMagnetization_casimir (n : ℕ+) :
    Cad n (coldMagnetization n) = (2 : ℂ) • coldMagnetization n := by
  rw [coldMagnetization_eq,Casimir.cad_eq,DaviesPort.TensorCoordinates.casimir_eq,map_smul,
    observableCasimir_mul_projector,observableCasimir_collectiveSpin_z,Matrix.mul_smul,smul_comm]
theorem coldMagnetization_ne_zero (n : ℕ+) : coldMagnetization n ≠ 0 := by
  intro h
  rw [coldMagnetization_eq] at h
  have hcoef : ((2/(n:ℝ):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hz := (smul_eq_zero.mp h).resolve_left hcoef
  have iso := trace_cfc_collectiveSpin_z_sq n (Set.indicator {spinLevelEnergy n 0} 1)
  rw [← spinLevelProjector_cfc,pow_two,← mul_assoc,hz,zero_mul,trace_zero,mul_zero] at iso
  have hc : spinLevelProjector n 0 * totalSpinSquared n =
      ((((n:ℝ)/2)*((n:ℝ)/2+1):ℝ):ℂ) • spinLevelProjector n 0 := by
    simpa only [spinLevelProjector,twiceSectorSpin,Fin.val_zero,mul_zero,Nat.sub_zero] using
      spinProjector_mul_casimir (n:ℕ) (twiceSectorSpin n 0)
  have ht : (spinLevelProjector n 0).trace ≠ 0 := by
    rw [spinLevelProjector,trace_spinProjector_level]
    exact_mod_cast (spinSectorDimension_pos _ _).ne'
  rw [hc,Matrix.trace_smul,smul_eq_mul] at iso
  have h₁ : (((((n:ℝ)/2)*((n:ℝ)/2+1):ℝ):ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_ne_zero h₁ ht) iso
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem cold_ground_casimir (n : ℕ+) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0)
    (X : Op n) (hX : X.IsHermitian) (px : groundProj n * X = X) :
    hsAdjoint (lindbladOf (frequencyTransition k n)) X =
      (-(2 * star (k 0 0)) / (n : ℂ)) • Cad n X := by
  rw [cold_ground_generator_of_elastic n k hk (2 / n) (fun i a => by
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast,Matrix.smul_mul]
      using elastic_ground i a) X hX px]
  congr 1
  push_cast
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  field_simp
theorem cold_magnetization_mode (n : ℕ+) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0) :
    hsAdjoint (lindbladOf (frequencyTransition k n)) (coldMagnetization n) =
      (-(4 * star (k 0 0)) / (n : ℂ)) • coldMagnetization n := by
  have herm : (coldMagnetization n).IsHermitian := by
    change (coldMagnetization n)ᴴ = _
    simp [coldMagnetization, (Stot_isHermitian n 2).eq,
      (ground_projection_hermitian _).eq, mul_assoc]
  have pp : groundProj n * groundProj n = groundProj n := by
    simpa only [groundProj, HeisenbergPort.specProj_cfc, PaperLib.Matrix.eigenspaceProj_def] using
      PaperLib.Matrix.eigenspaceProj_mul_self (Hn n) (groundEnergy n)
  have px : groundProj n * coldMagnetization n = coldMagnetization n := by
    rw [coldMagnetization,Matrix.mul_smul,← mul_assoc,← mul_assoc,pp]
  rw [cold_ground_casimir n k hk _ herm px,coldMagnetization_casimir,smul_smul]
  congr 1
  ring
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram
end PhaseDiagram
end
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
end MFHeisGibbs
end
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem cold_magnetization_modes (n : ℕ+) (c₀ cm b : ℝ) :
    hsAdjoint (LCinf c₀ cm n) (coldMagnetization n) = (-(4 * (c₀:ℂ)^2)/(n:ℂ)) • coldMagnetization n ∧
    hsAdjoint (LDinf c₀ cm n) (coldMagnetization n) = (-(4 * (c₀:ℂ)^2)/(n:ℂ)) • coldMagnetization n ∧
    hsAdjoint (LFinf cm b n) (coldMagnetization n) = (-(4 * (b:ℂ))/(n:ℂ)) • coldMagnetization n := by
  unfold LCinf LDinf LFinf
  rw [coherent_transition,davies_transition,davies_transition]
  refine ⟨?_,?_,?_⟩
  · rw [cold_magnetization_mode n _ ?_]
    · simp [fInf,pow_two]
    · rintro u v (hu|hv)
      · simp [fInf,hu.not_gt,hu.ne']
      · simp [fInf,hv.not_gt,hv.ne']
  · rw [cold_magnetization_mode n _ ?_]
    · simp [fInf]
    · intro u v h
      by_cases same : v=u
      · subst v; have hu := h.elim id id; simp [fInf,hu.not_gt,hu.ne']
      · simp [same]
  · rw [cold_magnetization_mode n _ ?_]
    · simp
    · intro u v h
      by_cases same : v=u
      · subst v; have hu := h.elim id id; simp [hu.not_gt,hu.ne']
      · simp [same]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem hermitian_fluctuation_bound {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ)
    (Y : Op n) (hY : Y.IsHermitian) (ht : Y.trace = 0) (hn : Y ≠ 0)
    (triangle : ∀ A B : Op n, WildeQIT.traceNorm (A-B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B)
    (scale : ∀ (z : ℂ) (A : Op n), WildeQIT.traceNorm (z • A) = ‖z‖ * WildeQIT.traceNorm A) :
    WildeQIT.traceNorm (schrodFlow L t Y) ≤ 2 * WildeQIT.traceNorm Y * dL L t := by
  obtain ⟨p,η,ξ,hp,hη,hξ,he,hm⟩ := jordan_state_pair Y hY ht hn
  let T := ColdHeat.schrodFlowMap L t
  have out : T Y = (p:ℂ) • (T η - T ξ) := by rw [he,map_smul,map_sub]
  have bound (X : Op n) (hx : IsState X) :
      (1/2)*WildeQIT.traceNorm (T X - rhoInf n) ≤ dL L t :=
    le_csSup (cold_distance_bddAbove L t) ⟨X,hx,rfl⟩
  have sum := triangle (T η - rhoInf n) (T ξ - rhoInf n)
  rw [sub_sub_sub_cancel_right] at sum
  have h : WildeQIT.traceNorm (T η - T ξ) ≤ 4 * dL L t := by
    linarith only [sum,bound η hη,bound ξ hξ]
  change WildeQIT.traceNorm (T Y) ≤ _
  rw [out,scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hm]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
private theorem hs_pair_star {n : ℕ} (A B : Op n) :
    star ((Aᴴ * B).trace) = (Bᴴ * A).trace := by
  rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
theorem hsAdjoint_involutive {n : ℕ} (L : Module.End ℂ (Op n)) :
    hsAdjoint (hsAdjoint L) = L := by
  ext X : 1
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  calc
    (A * hsAdjoint (hsAdjoint L) X).trace = ((hsAdjoint L Aᴴ)ᴴ * X).trace := by
      simpa only [conjTranspose_conjTranspose] using hsAdjoint_trace (hsAdjoint L) Aᴴ X
    _ = star ((Xᴴ * hsAdjoint L Aᴴ).trace) := (hs_pair_star X _).symm
    _ = star (((L X)ᴴ * Aᴴ).trace) := by rw [hsAdjoint_trace]
    _ = (A * L X).trace := by rw [hs_pair_star,conjTranspose_conjTranspose]
theorem exists_traceless_dual_mode {n : ℕ} (L : Module.End ℂ (Op n)) (hone : L 1 = 0)
    {z : ℂ} (hz : z ≠ 0) (eig : L.HasEigenvalue z) :
    ∃ X : Op n, X ≠ 0 ∧ X.trace = 0 ∧ hsAdjoint L X = star z • X := by
  obtain ⟨Y,hY⟩ := eig.exists_hasEigenvector
  have dual := eigenvalue_of_hsAdjoint_eigenvector (hsAdjoint L) hY.2
    (by rw [hsAdjoint_involutive]; exact hY.apply_eq_smul)
  obtain ⟨X,hX⟩ := dual.exists_hasEigenvector
  refine ⟨X,hX.2,?_,hX.apply_eq_smul⟩
  have h := hsAdjoint_trace L 1 X
  rw [hone,hX.apply_eq_smul] at h
  simpa [Matrix.trace_smul,hz] using h
private theorem fluctuation_norm_nonneg {n : ℕ} (X : Op n) : 0 ≤ WildeQIT.traceNorm X :=
  (Complex.nonneg_iff.mp (CFC.abs_nonneg X).posSemidef.trace_nonneg).1
open scoped Matrix.Norms.L2Operator in
private theorem fluctuation_norm_pos {n : ℕ} {X : Op n} (hne : X ≠ 0) :
    0 < WildeQIT.traceNorm X := by
  apply lt_of_le_of_ne (fluctuation_norm_nonneg X)
  intro hz
  have habs := (CFC.abs_nonneg X).posSemidef
  have tr : (CFC.abs X).trace = 0 := Complex.ext hz.symm (Complex.nonneg_iff.mp habs.trace_nonneg).2.symm
  exact hne (CFC.abs_eq_zero_iff.mp (habs.trace_eq_zero_iff.mp tr))
theorem complex_fluctuation_bound {n : ℕ} (L : Module.End ℂ (Op n)) (X : Op n)
    (ht : X.trace = 0)
    (triangle : ∀ A B : Op n, WildeQIT.traceNorm (A-B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B)
    (scale : ∀ (z : ℂ) (A : Op n), WildeQIT.traceNorm (z • A) = ‖z‖ * WildeQIT.traceNorm A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, WildeQIT.traceNorm (schrodFlow L t X) ≤ C * dL L t := by
  let R : Op n := realPart X
  let S : Op n := imaginaryPart X
  have hR : R.trace = 0 := by
    simp [R,realPart_apply_coe,Matrix.trace_smul,Matrix.star_eq_conjTranspose,ht]
  have hS : S.trace = 0 := by
    simp [S,imaginaryPart_apply_coe,Matrix.trace_smul,Matrix.star_eq_conjTranspose,ht]
  let C := 2 * (WildeQIT.traceNorm R + WildeQIT.traceNorm S)
  refine ⟨C,mul_nonneg (by norm_num) (add_nonneg (fluctuation_norm_nonneg _) (fluctuation_norm_nonneg _)),?_⟩
  intro t
  let T := ColdHeat.schrodFlowMap L t
  have hermBound (Y : Op n) (herm : Y.IsHermitian) (tr : Y.trace = 0) :
      WildeQIT.traceNorm (T Y) ≤ 2 * WildeQIT.traceNorm Y * dL L t := by
    by_cases hn : Y = 0
    · subst Y
      simp [WildeQIT.traceNorm]
    · exact hermitian_fluctuation_bound L t Y herm tr hn triangle scale
  have sum (A B : Op n) : WildeQIT.traceNorm (A+B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
    have neg : WildeQIT.traceNorm (-B) = WildeQIT.traceNorm B := by simpa using scale (-1) B
    simpa only [sub_neg_eq_add,neg] using triangle A (-B)
  have split : T X = T R + Complex.I • T S := by
    rw [← map_smul,← map_add]
    exact congrArg T (realPart_add_I_smul_imaginaryPart X).symm
  change WildeQIT.traceNorm (T X) ≤ C * dL L t
  rw [split]
  refine (sum _ _).trans ?_
  rw [scale,Complex.norm_I,one_mul]
  have r := hermBound R (realPart X).property.isHermitian hR
  have s := hermBound S (imaginaryPart X).property.isHermitian hS
  dsimp only [C]
  linarith only [r,s]
private theorem exponential_rate_le {r a p C t₀ : ℝ} (hp : 0 < p)
    (h : ∀ t, t₀ ≤ t → Real.exp (t * r) * p ≤ C * Real.exp (-a * t)) :
    a ≤ -r := by
  by_contra! violation
  have slope : 0 < a+r := by linarith
  let t := max t₀ ((C/p)/(a+r))
  have bound := mul_le_mul_of_nonneg_right (h t (le_max_left ..)) (Real.exp_pos (a*t)).le
  have upper : Real.exp ((a+r)*t) * p ≤ C := calc
    _ = (Real.exp (t*r) * p) * Real.exp (a*t) := by
      rw [show (a+r)*t = t*r+a*t by ring,Real.exp_add]; ring
    _ ≤ _ := bound
    _ = C := by rw [mul_assoc,← Real.exp_add,show -a*t+a*t = 0 by ring,Real.exp_zero,mul_one]
  have big : C/p ≤ t*(a+r) := (div_le_iff₀ slope).mp (le_max_right ..)
  have low := Real.add_one_le_exp ((a+r)*t)
  rw [mul_comm t] at big
  linarith only [big,low,(le_div_iff₀ hp).mpr upper]
private theorem gap_bound_with_trace_norm {n : ℕ} (L : Module.End ℂ (Op n)) (hone : L 1 = 0)
    (mode : ∃ z : ℂ, z ≠ 0 ∧ L.HasEigenvalue z) {a K t₀ : ℝ}
    (envelope : ∀ t, t₀ ≤ t → dL L t ≤ K * Real.exp (-a*t))
    (triangle : ∀ A B : Op n, WildeQIT.traceNorm (A-B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B)
    (scale : ∀ (z : ℂ) (A : Op n), WildeQIT.traceNorm (z • A) = ‖z‖ * WildeQIT.traceNorm A) :
    a ≤ specGap L := by
  obtain ⟨z,hz,eig⟩ := mode
  have nonempty : {r : ℝ | ∃ w : ℂ, w ≠ 0 ∧ L.HasEigenvalue w ∧ r = -w.re}.Nonempty :=
    ⟨-z.re,z,hz,eig,rfl⟩
  apply le_csInf nonempty
  rintro _ ⟨w,hw,ew,rfl⟩
  obtain ⟨X,hX,ht,hmode⟩ := exists_traceless_dual_mode L hone hw ew
  obtain ⟨C,hC,bound⟩ := complex_fluctuation_bound L X ht triangle scale
  apply exponential_rate_le (C:=C*K) (t₀:=t₀) (fluctuation_norm_pos hX)
  intro t h₀
  have h := (bound t).trans (mul_le_mul_of_nonneg_left (envelope t h₀) hC)
  rw [ColdHeat.schrodFlow_eigenmode _ _ _ _ hmode,scale,Complex.norm_exp] at h
  simpa [Complex.mul_re,mul_assoc] using h
theorem specGap_lower_of_mixing_envelope {n : ℕ} (L : Module.End ℂ (Op n)) (hone : L 1 = 0)
    (mode : ∃ z : ℂ, z ≠ 0 ∧ L.HasEigenvalue z) {a K t₀ : ℝ}
    (envelope : ∀ t, t₀ ≤ t → dL L t ≤ K * Real.exp (-a*t)) : a ≤ specGap L := by
  apply gap_bound_with_trace_norm L hone mode envelope _ ColdHeat.traceNorm_smul
  intro A B
  simpa only [sub_eq_add_neg,ColdHeat.traceNorm_neg] using ColdHeat.traceNorm_add_le A (-B)
theorem cold_sampler_gap_lower_of_mixing_envelope (n : ℕ+) {c₀ cm b a K t₀ : ℝ}
    (hc : 0 < c₀) (hb : 0 < b)
    (envelope : ∀ L ∈ ({LCinf c₀ cm n, LDinf c₀ cm n, LFinf cm b n} : Set (Module.End ℂ (Op n))),
      ∀ t, t₀ ≤ t → dL L t ≤ K * Real.exp (-a*t)) :
    a ≤ specGap (LCinf c₀ cm n) ∧ a ≤ specGap (LDinf c₀ cm n) ∧ a ≤ specGap (LFinf cm b n) := by
  have lower (T : Module.End ℂ (Op n)) (r : ℝ) (hr : 0 < r)
      (em : hsAdjoint (lindbladOf T) (coldMagnetization n) =
        (-(4*(r:ℂ))/(n:ℂ)) • coldMagnetization n)
      (mem : lindbladOf T ∈ ({LCinf c₀ cm n,LDinf c₀ cm n,LFinf cm b n} :
        Set (Module.End ℂ (Op n)))) : a ≤ specGap (lindbladOf T) := by
    apply specGap_lower_of_mixing_envelope _ (by simp [lindbladOf,← two_smul ℂ,smul_smul]) _ (envelope _ mem)
    have nz : -(4*(r:ℂ))/(n:ℂ) ≠ 0 := by
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr.ne'))) (by exact_mod_cast n.ne_zero)
    exact ⟨_,star_ne_zero.mpr nz,eigenvalue_of_hsAdjoint_eigenvector _ (coldMagnetization_ne_zero n) em⟩
  obtain ⟨eC,eD,eF⟩ := cold_magnetization_modes n c₀ cm b
  exact ⟨lower _ (c₀^2) (sq_pos_of_pos hc) (by simpa [LCinf] using eC) (by simp [LCinf]),
    lower _ (c₀^2) (sq_pos_of_pos hc) (by simpa [LDinf] using eD) (by simp [LDinf]),
    lower _ b hb eF (by simp [LFinf])⟩
end PhaseDiagram
end
open Matrix MFHeisGibbs
theorem solution (n : ℕ+) (hn : 2 ≤ (n:ℕ)) (c₀ cm b κ : ℝ)
    (hc : 0 < c₀) (hm : c₀ ≤ cm) (hb : 0 < b) (hk : 0 < κ)
    (hkC : κ ≤ c₀^2) (hkm : κ ≤ cm^2) (hkb : κ ≤ b) :
    ∀ L ∈ ({LCinf c₀ cm n, LDinf c₀ cm n, LFinf cm b n} : Set (Module.End ℂ (Op n))),
      κ/(n:ℝ) ≤ specGap L ∧ ∀ t : ℝ, 0 ≤ t → dL L t ≤ 6 * Real.exp (-(κ/(n:ℝ)*t)) := by
  obtain ⟨hC,hD,hF⟩ := zero_temperature_ground_heat n hn c₀ cm b hc hm hb
  have upper : ∀ L ∈ ({LCinf c₀ cm n, LDinf c₀ cm n, LFinf cm b n} : Set (Module.End ℂ (Op n))),
      ∀ t : ℝ, 0 ≤ t → dL L t ≤ 6 * Real.exp (-(κ/(n:ℝ)*t)) := by
    intro L hL t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact PhaseDiagram.cold_uniform_envelope n hn c₀ cm b _ _ _ hb.le (Or.inl rfl) hk hkm hkC hC ht
    · exact PhaseDiagram.cold_uniform_envelope n hn c₀ cm b _ _ _ hb.le (Or.inr (Or.inl rfl)) hk hkm hkC hD ht
    · exact PhaseDiagram.cold_uniform_envelope n hn c₀ cm b _ _ _ hb.le (Or.inr (Or.inr rfl)) hk hkm hkb hF ht
  obtain ⟨loC,loD,loF⟩ := PhaseDiagram.cold_sampler_gap_lower_of_mixing_envelope n hc hb
    (fun L hL t (ht : 0 ≤ t) => by simpa only [neg_mul] using upper L hL t ht)
  intro L hL
  refine ⟨?_,upper L hL⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl
  · exact loC
  · exact loD
  · exact loF
