-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:33:29.164133+00:00
-- url     : https://prove2.me/submissions/1e3fca02-1617-49d9-b227-c79863f0d1f1

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
import Theorems.hex_07.hex_6d.Thm_MetricSelfDualCompletion_Completion_Host_AG_lam_frobenius_mul
import Theorems.hex_43.hex_16.Thm_MetricSelfDualCompletion_Completion_Host_AG_lam_shift_pow
import Theorems.hex_1b.hex_65.Thm_MetricSelfDualCompletion_Completion_Host_AG_f256_pow_root
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Theorems.hex_2e.hex_e0.Thm_MetricSelfDualCompletion_Completion_Host_AG_ser_spec
import Theorems.hex_b9.hex_47.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceField_finrank
import Theorems.hex_49.hex_c5.Thm_MetricSelfDualCompletion_Completion_Host_AG_card_pt
import Definitions.hex_eb.hex_1e.Def_QEC_Coding_AlgebraicGeometry_Codes_Evaluation
import Definitions.hex_2d.hex_b1.Def_QEC_Coding_AlgebraicGeometry_Places_TwoChartGlobalPlace
import Theorems.hex_e4.hex_0d.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_trace_integral
import Theorems.hex_e2.hex_b1.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_taylor
import Theorems.hex_09.hex_99.Thm_MetricSelfDualCompletion_Completion_Host_AG_lagrange_residue_sum
open QEC.Coding MetricSelfDualCompletion.Completion.Host.AG
namespace OrthProof
instance charP2 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
theorem Qst_eq (h : ℕ) : Qst h = 2 ^ (4 * kap h) := by
  rw [Qst, pow_mul]; norm_num
noncomputable def lam (Q : ℕ) (β : F256) (y : PowerSeries F256) : F256 :=
  ∑ l ∈ Finset.range Q, β ^ l * PowerSeries.coeff l y
theorem lam_add (Q : ℕ) (β : F256) (y z : PowerSeries F256) :
    lam Q β (y + z) = lam Q β y + lam Q β z := by
  unfold lam; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_add, mul_add]
theorem lam_sum {ι : Type} (s : Finset ι) (Q : ℕ) (β : F256) (y : ι → PowerSeries F256) :
    lam Q β (∑ i ∈ s, y i) = ∑ i ∈ s, lam Q β (y i) := by
  unfold lam; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.mul_sum]
theorem lam_smul (Q : ℕ) (β c : F256) (y : PowerSeries F256) :
    lam Q β (PowerSeries.C c * y) = c * lam Q β y := by
  unfold lam; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [PowerSeries.coeff_C_mul]; ring
theorem lam_shift_pow_gen (t : ℕ) (β : F256) (m : ℕ) :
    lam (2 ^ t) β ((PowerSeries.C β + PowerSeries.X) ^ m) =
      if 2 ^ t ∣ m then β ^ m else 0 := by
  have hQ : 0 < 2 ^ t := by positivity
  have hm : m = 2 ^ t * (m / 2 ^ t) + m % 2 ^ t := (Nat.div_add_mod m (2 ^ t)).symm
  have e : (PowerSeries.C β + PowerSeries.X) ^ m =
      ((PowerSeries.C β + PowerSeries.X) ^ (m / 2 ^ t)) ^ (2 ^ t) *
        (PowerSeries.C β + PowerSeries.X) ^ (m % 2 ^ t) := by
    conv_lhs => rw [hm]
    rw [pow_add, pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 ^ t)]
  unfold lam
  rw [e, lam_frobenius_mul, lam_shift_pow t (m % 2 ^ t) (Nat.mod_lt _ hQ)]
  simp only [map_pow, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
  by_cases hd : 2 ^ t ∣ m
  · rw [if_pos (Nat.mod_eq_zero_of_dvd hd), if_pos hd, mul_one, ← pow_mul]
    congr 1
    exact Nat.div_mul_cancel hd
  · rw [if_neg (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)), if_neg hd, mul_zero]
noncomputable def rt (h : ℕ) (y : F256) : F256 := y ^ (16 ^ (kap h % 2))
theorem rt_pow (h : ℕ) (y : F256) : rt h y ^ Qst h = y := (f256_pow_root (kap h) y).1
theorem pow_rt (h : ℕ) (y : F256) : rt h (y ^ Qst h) = y := (f256_pow_root (kap h) y).2
theorem eq_zero_of_pow_Qst (h : ℕ) (y : F256) (hy : y ^ Qst h = 0) : y = 0 := by
  rw [← pow_rt h y, hy, rt, zero_pow (by positivity)]
theorem sum_pow_Qst (h : ℕ) {ι : Type} (s : Finset ι) (f : ι → F256) :
    (∑ i ∈ s, f i) ^ Qst h = ∑ i ∈ s, f i ^ Qst h := by
  rw [Qst_eq]; exact sum_pow_char_pow (p := 2) (n := 4 * kap h) s f
theorem sum_range_mul (a b : ℕ) (f : ℕ → F256) :
    ∑ m ∈ Finset.range (a * b), f m = ∑ t ∈ Finset.range a, ∑ u ∈ Finset.range b, f (t * b + u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
noncomputable def qpol (h : ℕ) (p : Polynomial F256) : Polynomial F256 :=
  ∑ t ∈ Finset.range 120, Polynomial.C (rt h (p.coeff (t * Qst h))) * Polynomial.X ^ t
theorem qpol_natDegree (h : ℕ) (p : Polynomial F256) : (qpol h p).natDegree ≤ 119 := by
  unfold qpol
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro t ht
  rw [Finset.mem_range] at ht
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
theorem lam_aeval (h : ℕ) (β : F256) (p : Polynomial F256) (hp : p.natDegree < 120 * Qst h) :
    lam (Qst h) β (Polynomial.aeval (PowerSeries.C β + PowerSeries.X) p) =
      (Polynomial.eval β (qpol h p)) ^ Qst h := by
  conv_lhs => rw [p.as_sum_range' _ hp]
  simp only [map_sum, Polynomial.aeval_monomial, lam_sum]
  have hterm : ∀ m, lam (Qst h) β (algebraMap F256 (PowerSeries F256) (p.coeff m) *
      (PowerSeries.C β + PowerSeries.X) ^ m) = p.coeff m * (if Qst h ∣ m then β ^ m else 0) := by
    intro m
    rw [PowerSeries.algebraMap_eq, lam_smul, Qst_eq, lam_shift_pow_gen]
  simp_rw [hterm]
  rw [sum_range_mul]
  unfold qpol
  rw [Polynomial.eval_finsetSum, sum_pow_Qst]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp only [add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_pow, rt_pow, dvd_mul_left, if_true]
    rw [← pow_mul, mul_comm t]
  · intro u hu hu0
    rw [Finset.mem_range] at hu
    have : ¬ Qst h ∣ t * Qst h + u := by
      intro hd
      have := (Nat.dvd_add_right (dvd_mul_left (Qst h) t)).mp hd
      exact hu0 (Nat.eq_zero_of_dvd_of_lt this hu)
    rw [if_neg this, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (by unfold Qst; positivity)) h0
end OrthProof
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG
namespace OrthProof
theorem sum_embeddings_of_injOn {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [IsAlgClosed E] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Finset ι) (σ : ι → (L →ₐ[K] E)) (hinj : Set.InjOn σ s)
    (hcard : Module.finrank K L ≤ s.card) (z : L) :
    ∑ i ∈ s, σ i z = algebraMap K E (Algebra.trace K L z) := by
  classical
  rw [trace_eq_sum_embeddings E (x := z)]
  have hle : (s.image σ).card ≤ (Finset.univ : Finset (L →ₐ[K] E)).card := Finset.card_le_univ _
  rw [Finset.card_univ, AlgHom.card, Finset.card_image_of_injOn hinj] at hle
  have himg : s.image σ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, AlgHom.card]; omega
  rw [← himg, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
theorem card_le_of_injOn {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [IsAlgClosed E] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Finset ι) (σ : ι → (L →ₐ[K] E)) (hinj : Set.InjOn σ s) :
    s.card ≤ Module.finrank K L := by
  classical
  have hle : (s.image σ).card ≤ (Finset.univ : Finset (L →ₐ[K] E)).card := Finset.card_le_univ _
  rwa [Finset.card_univ, AlgHom.card, Finset.card_image_of_injOn hinj] at hle
theorem ratfunc_algHom_ext {M : Type} [Field M] [Algebra F256 M] (φ ψ : RatFunc F256 →ₐ[F256] M)
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  have hp : φ.comp (IsScalarTower.toAlgHom F256 (Polynomial F256) (RatFunc F256)) =
      ψ.comp (IsScalarTower.toAlgHom F256 (Polynomial F256) (RatFunc F256)) := by
    apply Polynomial.algHom_ext
    simpa [RatFunc.algebraMap_X] using hX
  ext r
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  have h1 := congrArg (fun F => F r.num) hp
  have h2 := congrArg (fun F => F r.denom) hp
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h1 h2
  rw [h1, h2]
abbrev LS : Type := LaurentSeries F256
abbrev EE : Type := AlgebraicClosure (LaurentSeries F256)
noncomputable def cL : PowerSeries F256 →+* LS := HahnSeries.ofPowerSeries ℤ F256
noncomputable def cE : PowerSeries F256 →+* EE := (algebraMap LS EE).comp cL
theorem cE_inj : Function.Injective cE :=
  (algebraMap LS EE).injective.comp (HahnSeries.ofPowerSeries_injective)
theorem cL_algebraMap : cL.comp (algebraMap F256 (PowerSeries F256)) = algebraMap F256 LS :=
  RingHom.ext fun _ => rfl
theorem cL_aeval (β : F256) (p : Polynomial F256) :
    Polynomial.aeval (cL (PowerSeries.C β + PowerSeries.X)) p =
      cL (Polynomial.aeval (PowerSeries.C β + PowerSeries.X) p) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, cL_algebraMap]
noncomputable def res {h : ℕ} (ι : SourceField h →ₐ[F256] LS) : RatFunc F256 →ₐ[F256] LS :=
  ι.comp (IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h))
theorem res_X {h : ℕ} (P : Pt h) (ι : SourceField h →ₐ[F256] LS)
    (hι : ∀ i : Fin (h + 1), ι (sourceCoordinates h i) = cL (ser P.1 i)) :
    res ι RatFunc.X = cL (PowerSeries.C (P.1 0) + PowerSeries.X) := by
  have := hι 0
  simp only [Fin.val_zero, sourceCoordinates_zero] at this
  rw [res, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', this]
  congr 1
theorem res_poly {h : ℕ} (P : Pt h) (ι : SourceField h →ₐ[F256] LS)
    (hι : ∀ i : Fin (h + 1), ι (sourceCoordinates h i) = cL (ser P.1 i)) (p : Polynomial F256) :
    res ι (algebraMap (Polynomial F256) (RatFunc F256) p) =
      cL (Polynomial.aeval (PowerSeries.C (P.1 0) + PowerSeries.X) p) := by
  rw [← cL_aeval, ← res_X P ι hι]
  have := Polynomial.aeval_algHom_apply ((res ι).comp
    (IsScalarTower.toAlgHom F256 (Polynomial F256) (RatFunc F256))) Polynomial.X p
  simp only [Polynomial.aeval_X_left_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    RatFunc.algebraMap_X] at this
  exact this.symm
end OrthProof
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG
namespace OrthProof
noncomputable def fib (h : ℕ) (β : F256) : Finset (Pt h) :=
  Finset.univ.filter (fun P : Pt h => P.1 0 = β)
theorem res_eq {h : ℕ} (ι : Pt h → (SourceField h →ₐ[F256] LS))
    (hι : ∀ P (i : Fin (h + 1)), ι P (sourceCoordinates h i) = cL (ser P.1 i))
    {P P' : Pt h} (hPP : P.1 0 = P'.1 0) : res (ι P) = res (ι P') :=
  ratfunc_algHom_ext _ _ (by rw [res_X P (ι P) (hι P), res_X P' (ι P') (hι P'), hPP])
noncomputable def baseHom {h : ℕ} (ι0 : SourceField h →ₐ[F256] LS) : RatFunc F256 →+* EE :=
  (algebraMap LS EE).comp (res ι0).toRingHom
theorem fib_main {h : ℕ} (ι : Pt h → (SourceField h →ₐ[F256] LS))
    (hι : ∀ P (i : Fin (h + 1)), ι P (sourceCoordinates h i) = cL (ser P.1 i))
    (β : F256) (Ps : Pt h) (hPs : Ps.1 0 = β) :
    (fib h β).card ≤ 16 ^ h ∧ ((fib h β).card = 16 ^ h → ∀ (z : SourceField h) (p : Polynomial F256),
      Algebra.trace (RatFunc F256) (SourceField h) z = algebraMap (Polynomial F256) (RatFunc F256) p →
      ∑ P ∈ fib h β, algebraMap LS EE (ι P z) =
        cE (Polynomial.aeval (PowerSeries.C β + PowerSeries.X) p)) := by
  classical
  letI : Algebra (RatFunc F256) EE := (baseHom (ι Ps)).toAlgebra
  have hcomm : ∀ P : Pt h, P.1 0 = β → ∀ r : RatFunc F256,
      (algebraMap LS EE) (ι P (algebraMap (RatFunc F256) (SourceField h) r)) =
        algebraMap (RatFunc F256) EE r := by
    intro P hP r
    show _ = (algebraMap LS EE) (res (ι Ps) r)
    rw [← res_eq ι hι (hP.trans hPs.symm)]; rfl
  let σ : Pt h → (SourceField h →ₐ[RatFunc F256] EE) := fun P =>
    if hP : P.1 0 = β then
      { toRingHom := (algebraMap LS EE).comp (ι P).toRingHom
        commutes' := hcomm P hP }
    else
      { toRingHom := (algebraMap LS EE).comp (ι Ps).toRingHom
        commutes' := hcomm Ps hPs }
  have hσ : ∀ P ∈ fib h β, ∀ z, σ P z = algebraMap LS EE (ι P z) := by
    intro P hP z
    have hP' : P.1 0 = β := (Finset.mem_filter.mp hP).2
    simp only [σ, dif_pos hP']; rfl
  have hinj : Set.InjOn σ (fib h β) := by
    intro P hP P' hP' heq
    apply Subtype.ext; funext i
    have h1 : σ P (sourceCoordinates h i) = σ P' (sourceCoordinates h i) := by rw [heq]
    rw [hσ P hP, hσ P' hP', hι, hι] at h1
    have h2 : ser P.1 i = ser P'.1 i := cE_inj h1
    have h3 := congrArg PowerSeries.constantCoeff h2
    rwa [(ser_spec h P).1 i, (ser_spec h P').1 i] at h3
  have hfr : Module.finrank (RatFunc F256) (SourceField h) = 16 ^ h := sourceField_finrank h
  refine ⟨hfr ▸ card_le_of_injOn (E := EE) _ σ hinj, fun hc z p hz => ?_⟩
  have := sum_embeddings_of_injOn (E := EE) (fib h β) σ hinj (by rw [hfr, hc]) z
  rw [Finset.sum_congr rfl (fun P hP => (hσ P hP z).symm), this, hz]
  show (algebraMap LS EE) (res (ι Ps) _) = _
  rw [res_poly Ps (ι Ps) (hι Ps), hPs]; rfl
theorem card_S : (Finset.univ.filter (fun b : F256 => b ^ 16 + b ≠ 0)).card = 240 := by
  classical
  have e : Pt 0 ≃ {x : F256 // x ^ 16 + x ≠ 0} :=
    { toFun := fun p => ⟨p.1 0, p.2.1⟩
      invFun := fun x => ⟨fun _ => x.1, ⟨x.2, fun i => i.elim0⟩⟩
      left_inv := by
        rintro ⟨p, hp⟩; apply Subtype.ext; funext i; fin_cases i; rfl
      right_inv := by rintro ⟨x, hx⟩; rfl }
  have := card_pt 0
  rw [Fintype.card_congr e, Fintype.card_subtype] at this
  simpa using this
theorem fib_card {h : ℕ} (ι : Pt h → (SourceField h →ₐ[F256] LS))
    (hι : ∀ P (i : Fin (h + 1)), ι P (sourceCoordinates h i) = cL (ser P.1 i))
    (β : F256) (hβ : β ^ 16 + β ≠ 0) : (fib h β).card = 16 ^ h := by
  classical
  set S := Finset.univ.filter (fun b : F256 => b ^ 16 + b ≠ 0)
  have hle : ∀ b, (fib h b).card ≤ 16 ^ h := by
    intro b
    by_cases hne : (fib h b).Nonempty
    · obtain ⟨Ps, hPs⟩ := hne
      exact (fib_main ι hι b Ps (Finset.mem_filter.mp hPs).2).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum : ∑ b ∈ S, (fib h b).card = 240 * 16 ^ h := by
    rw [← card_pt h, ← Finset.card_univ]
    refine (Finset.card_eq_sum_card_fiberwise (f := fun P : Pt h => P.1 0) ?_).symm
    intro P _
    simpa [S] using P.2.1
  by_contra hne
  have hlt : (fib h β).card < 16 ^ h := lt_of_le_of_ne (hle β) hne
  have : ∑ b ∈ S, (fib h b).card < ∑ b ∈ S, 16 ^ h :=
    Finset.sum_lt_sum (fun b _ => hle b) ⟨β, by simp [S, hβ], hlt⟩
  rw [Finset.sum_const, card_S, smul_eq_mul] at this
  omega
end OrthProof
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG
namespace OrthProof
theorem per_point (h : ℕ) (i : ℕ) (β c wv : F256) (Ls : PowerSeries F256) (g : PowerSeries F256)
    (hc : PowerSeries.coeff 0 g = c) :
    (wv * (β ^ i * lam (Qst h) β Ls ^ (16 ^ (kap h % 2))) * c) ^ Qst h =
      (wv * β ^ i) ^ Qst h * lam (Qst h) β (Ls * g ^ Qst h) := by
  have e1 : lam (Qst h) β (Ls * g ^ Qst h) = c ^ Qst h * lam (Qst h) β Ls := by
    unfold lam
    rw [mul_comm Ls, Qst_eq, lam_frobenius_mul, ← hc, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [e1]
  have e2 : (lam (Qst h) β Ls ^ (16 ^ (kap h % 2))) ^ Qst h = lam (Qst h) β Ls := rt_pow h _
  rw [mul_pow, mul_pow, mul_pow, e2, mul_pow]; ring
end OrthProof
open OrthProof in
theorem solution (h : ℕ) (Q : Pt h → RationalPlace F256 (SourceField h))
    (hQ : ∀ P, IsAgPlace h P (Q P)) :
    ∃ (G : Divisor (GlobalPlace F256 (SourceField h))) (hG : ∀ P, G (Q P).place = 0),
      (80 * 16 ^ h : ℤ) ≤ Divisor.degree GlobalPlace.residueDegree G ∧
      Divisor.degree GlobalPlace.residueDegree G ≤ 119 * 16 ^ h ∧
      ∃ v : Pt h → F256, (∀ P, v P ≠ 0) ∧
        ∀ (f : GlobalPlace.riemannRochSubmodule G) (ρ : RowIdx h),
          ∑ P, v P * agRow h ρ P * agEvaluationLinearMap G Q hG f P = 0 := by
  classical
  obtain ⟨G, hG, hlo, hhi, htr⟩ := ag_trace_integral h Q hQ
  choose ι hι hreg using fun P => ag_taylor h P (Q P) (hQ P)
  have hι' : ∀ P (i : Fin (h + 1)), ι P (sourceCoordinates h i) = cL (ser P.1 i) := hι
  set S : Finset F256 := Finset.univ.filter (fun b : F256 => b ^ 16 + b ≠ 0) with hS
  let w : F256 → F256 := fun β => ∏ γ ∈ S.erase β, (β - γ)⁻¹
  refine ⟨G, hG, hlo, hhi, fun P => w (P.1 0), ?_, ?_⟩
  · intro P
    refine Finset.prod_ne_zero_iff.mpr fun γ hγ => inv_ne_zero (sub_ne_zero.mpr ?_)
    exact fun heq => (Finset.mem_erase.mp hγ).1 heq.symm
  intro f ρ
  obtain ⟨i, a, j⟩ := ρ
  obtain ⟨p, hpdeg, hp⟩ := htr f f.2 a j j.2
  choose g hg hg0 using fun P => hreg P (f : SourceField h) (evaluationRegularity G Q hG f P)
  set z : SourceField h := sourceCoordinates h 0 ^ (j : ℕ) * agMono h a * (f : SourceField h) ^ Qst h
  let Ls : Pt h → PowerSeries F256 := fun P => ser P.1 0 ^ (j : ℕ) * monoS P.1 a
  let Y : Pt h → PowerSeries F256 := fun P => Ls P * g P ^ Qst h
  have hY : ∀ P, ι P z = cL (Y P) := by
    intro P
    have hx0 := hι' P 0
    have hmono : ι P (agMono h a) = cL (monoS P.1 a) := by
      unfold agMono monoS
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [map_pow, map_pow]
      have := hι' P ⟨(r : ℕ) + 1, by omega⟩
      simp only at this
      rw [this]
    simp only [z, Y, Ls, map_mul, map_pow, hmono, hg P]
    simp only [Fin.val_zero] at hx0
    rw [hx0]; rfl
  have hpt : ∀ P : Pt h, (w (P.1 0) * agRow h (i, a, j) P * agEvaluationLinearMap G Q hG f P) ^ Qst h =
      (w (P.1 0) * P.1 0 ^ (i : ℕ)) ^ Qst h * lam (Qst h) (P.1 0) (Y P) := by
    intro P
    exact per_point h i (P.1 0) _ (w (P.1 0)) (Ls P) (g P) (hg0 P)
  have hfib : ∀ β ∈ S, ∑ P ∈ fib h β, Y P = Polynomial.aeval (PowerSeries.C β + PowerSeries.X) p := by
    intro β hβ
    have hβ' : β ^ 16 + β ≠ 0 := (Finset.mem_filter.mp hβ).2
    have hc := fib_card ι hι' β hβ'
    have hne : (fib h β).Nonempty := by
      rw [← Finset.card_pos, hc]; positivity
    obtain ⟨Ps, hPs⟩ := hne
    have := (fib_main ι hι' β Ps (Finset.mem_filter.mp hPs).2).2 hc z p hp
    apply cE_inj
    rw [map_sum, ← this]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hY P]; rfl
  set T := ∑ P, w (P.1 0) * agRow h (i, a, j) P * agEvaluationLinearMap G Q hG f P
  apply eq_zero_of_pow_Qst h
  rw [sum_pow_Qst]
  simp_rw [hpt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : Pt h => P.1 0) (t := S)
    (fun P _ => by simpa [S] using P.2.1)]
  have hinner : ∀ β ∈ S, ∑ P ∈ Finset.univ.filter (fun P : Pt h => P.1 0 = β),
      (w (P.1 0) * P.1 0 ^ (i : ℕ)) ^ Qst h * lam (Qst h) (P.1 0) (Y P) =
      ((w β * β ^ (i : ℕ)) * Polynomial.eval β (qpol h p)) ^ Qst h := by
    intro β hβ
    rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2])]
    rw [← Finset.mul_sum, ← lam_sum]
    have := hfib β hβ
    unfold fib at this
    rw [this, lam_aeval h β p hpdeg]; ring
  rw [Finset.sum_congr rfl hinner, ← sum_pow_Qst]
  have hlag := lagrange_residue_sum S (Polynomial.X ^ (i : ℕ) * qpol h p) (by
    have h1 : (Polynomial.X ^ (i : ℕ) * qpol h p).natDegree ≤ (i : ℕ) + 119 :=
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_left (qpol_natDegree h p) _)
    have h2 : S.card = 240 := card_S
    have : (i : ℕ) < 120 := i.2
    omega)
  have : ∑ β ∈ S, w β * β ^ (i : ℕ) * Polynomial.eval β (qpol h p) = 0 := by
    rw [← hlag]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [w, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]; ring
  rw [this, zero_pow (by unfold Qst; positivity)]
