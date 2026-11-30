-- Prove2me | solution 1 for Kyprianou.Ch06.geometricWalkAtomlessLadderConsequences
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:26:16.808158+00:00
-- url     : https://prove2.me/submissions/3475e4f2-fcba-4b1b-ad28-cfef4c2296c8

import Theorems.hex_fc.hex_26.Thm_Kyprianou_Ch06_atomlessGeometricLadderLawAndRatio
import Theorems.hex_95.hex_b8.Thm_Kyprianou_Ch06_signedZeroEpochLogNormalisation
import Theorems.hex_1a.hex_63.Thm_Kyprianou_Ch06_independentGeometricClockExtension
import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
open MeasureTheory Set Filter Function Classical Kyprianou.Ch06
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Cancel the common geometric-renewal normalisation. -/
private theorem localCancel (rho a b c : Complex) (hrho : rho ≠ 0)
    (hrenewal : rho / (1 - a) = Complex.exp (b - c))
    (hnormalise : rho = Complex.exp (-c)) :
    1 / (1 - a) = Complex.exp b := by
  apply mul_left_cancel₀ hrho
  calc
    rho * (1 / (1 - a)) = rho / (1 - a) := by ring
    _ = Complex.exp (b - c) := hrenewal
    _ = Complex.exp (-c) * Complex.exp b := by
      rw [← Complex.exp_add]
      congr 1
      ring
    _ = rho * Complex.exp b := by rw [← hnormalise]

/-- Eliminate the common zero-epoch normalisation in the two geometric ladder transforms. -/
private theorem localBaxter {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (G : Omega → Nat) (hG : Measurable G) (N : Omega → WithTop Nat)
    (rho : ENNReal) (hr0 : 0<rho) (hr1 : rho<1) (hRho : rho=P {w | G w=0})
    (q : Real) (hq : 0≤q) (hq1 : q<1)
    (hRatio : ∀ (s theta : Real), 0<s → s<1 →
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      (↑rho.toReal:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P))
    (hLog : ∀ (s theta : Real), 0<s → s≤1 →
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      Complex.exp (-(∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(↑(P {w | 0<S (n+1) w}).toReal:Complex) -
        (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*(∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P))))) :
    ∀ (s theta : Real), 0<s → s<1 →
      (1:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P) =
      Complex.exp (∑' n : Nat, (↑((q*s)^(n+1)/(n+1:Real)):Complex)*(∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P)) := by

  classical
  let a (n : Nat) := (P {w | 0<S (n+1) w}).toReal
  let b (n : Nat) (theta : Real) := ∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P
  have ha (n : Nat) : 0≤a n ∧ a n≤1 := ⟨ENNReal.toReal_nonneg,by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hb0 (n : Nat) : b n 0 = (a n:Complex) := by
    let A := {w | 0<S (n+1) w}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (hS (n+1))
    change (∫ w, if w∈A then Complex.exp (Complex.I*↑((0:Real)*S (n+1) w)) else 0 ∂P) = _
    simp only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    rw [show (fun w => if w∈A then (1:Complex) else 0) = A.indicator (fun _ => (1:Complex)) from rfl,integral_indicator hA,integral_const]
    simp [measureReal_def,Measure.restrict_apply,Complex.real_smul,a,A]
  have hNormLog (s : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ w, (↑(s^G w):Complex) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n*(1-s^(n+1))):Complex))) := by
    have h := hLog s 0 hs hs1
    simp only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at h ⊢
    rw [h]
    congr 2
    apply tsum_congr
    intro n
    have he : (∫ w, if 0<S (n+1) w then (1:Complex) else 0 ∂P) = (a n:Complex) := by
      simpa [b] using hb0 n
    rw [he]
    change (↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex) - _ = _
    push_cast
    ring
  have hn := signedZeroEpochLogNormalisation P G hG q hq hq1 a ha hNormLog
  have hnorm : (↑rho.toReal:Complex) =
      Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex))) := by
    rw [hRho,hn]
    congr 2
    apply tsum_congr
    intro n
    push_cast
    rfl
  intro s theta hs hs1
  let c (n : Nat) : Complex := (↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex)
  let d (n : Nat) : Complex := (↑((q*s)^(n+1)/(n+1:Real)):Complex)*b n theta
  have hbound (u : Real) (hu : 0≤u) (hu1 : u<1) (v : Nat → Complex)
      (hv : ∀ n, ‖v n‖≤1) : Summable (fun n : Nat => (↑(u^(n+1)/(n+1:Real)):Complex)*v n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one hu hu1)
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg hu _) (by positivity))]
    calc
      _ ≤ u^(n+1)/(n+1:Real)*1 := mul_le_mul_of_nonneg_left (hv n) (div_nonneg (pow_nonneg hu _) (by positivity))
      _ ≤ u^(n+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hu _) (by linarith [Nat.cast_nonneg (α := Real) n])
      _ ≤ u^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hu _) hu1.le
  have hc : Summable c := hbound q hq hq1 (fun n => (a n:Complex)) fun n => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha n).1]
    exact (ha n).2
  have hb (n : Nat) : ‖b n theta‖≤1 := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := (1:Real))
      (f := fun w => if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0)
      (Eventually.of_forall fun w => by split_ifs <;> simp [Complex.norm_exp,Complex.mul_re])
    simpa [b,measureReal_def] using h
  have hd : Summable d := hbound (q*s) (mul_nonneg hq hs.le) (by nlinarith [mul_le_of_le_one_right hq hs1.le]) (fun n => b n theta) hb
  have h := (hRatio s theta hs hs1).symm.trans (hLog s theta hs hs1.le)
  have he : (∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex) -
      (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*b n theta)) = (∑' n,c n)-(∑' n,d n) := by
    rw [← hc.tsum_sub hd]
    apply tsum_congr
    intro n
    simp only [c,d,mul_pow]
  change (↑rho.toReal:Complex)/(1-∫ w, if N w=⊤ then 0 else
     (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P) =
     Complex.exp (-(∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex) -
      (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*b n theta))) at h
  rw [he,neg_sub] at h
  exact localCancel _ _ _ _ (by exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨ne_of_gt hr0,ne_top_of_lt (hr1.trans ENNReal.one_lt_top)⟩) h hnorm
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    ((∀ x : Real, P {omega | S 1 omega = x} = 0) →
     (0 < P {omega | S 1 omega < 0} ∧
      0 < P {omega | 0 < S 1 omega}) →
    ((0 < rho ∧ rho < 1 ∧
      ∃ Q : Measure (Nat × (Nat → Nat × Real)),
        IsProbabilityMeasure Q ∧
        (∀ k : Nat,
          Q {z | z.1 = k} = rho * (1 - rho) ^ k) ∧
        (∀ (i : Nat) (A : Set (Nat × Real)),
          MeasurableSet A →
          Q {z | z.2 i ∈ A} =
            P {omega |
              N omega ≠ ⊤ ∧
              (N omega).untopD 0 ≤ Gamma omega ∧
              ((N omega).untopD 0,
                S ((N omega).untopD 0) omega) ∈ A} /
              (1 - rho)) ∧
        (∀ (k : Nat) (A : Fin k → Set (Nat × Real)),
          (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
            ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
        (∀ (k m : Nat) (A : Fin m → Set (Nat × Real)),
          (∀ i, MeasurableSet (A i)) →
          Q {z | z.1 = k ∧
            (∀ i : Fin m, z.2 i ∈ A i)} =
            Q {z | z.1 = k} *
            Q {z | ∀ i : Fin m, z.2 i ∈ A i}) ∧
        Measure.map (fun omega => (G omega, S (G omega) omega)) P =
          Measure.map
            (fun z : Nat × (Nat → Nat × Real) =>
              ∑ i ∈ Finset.range z.1, z.2 i) Q) ∧
    -- (iii) independence of the premaximum and postmaximum pieces,
    -- and duality to the random-walk last minimum
    (∀ A B : Set (Nat × Real),
      MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B} =
        P {omega | (G omega, S (G omega) omega) ∈ A} *
        P {omega | (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (∀ A : Set (Nat × Real), MeasurableSet A →
      P {omega | (Gamma omega - G omega,
        S (Gamma omega) omega - S (G omega) omega) ∈ A} =
      P {omega | (D omega, S (D omega) omega) ∈ A}) ∧
    -- (iv) Spitzer's positive-side factor, including s=1
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega,
        (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (↑(P {omega | 0 < S (n + 1) omega}).toReal : Complex) -
          (↑(q ^ (n + 1) * s ^ (n + 1) /
            (n + 1 : Real)) : Complex) *
            (∫ omega,
              if 0 < S (n + 1) omega then
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P)))) ∧
    -- (v) first-ladder transform ratio and Baxter's identity
    (∀ (s theta : Real), 0 < s → s < 1 →
      (∫ omega,
        (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      (↑rho.toReal : Complex) /
        (1 - ∫ omega,
          if N omega = ⊤ then (0 : Complex)
          else (↑((q * s) ^ (N omega).untopD 0) : Complex) *
            Complex.exp (Complex.I *
              (↑(theta * S ((N omega).untopD 0) omega) : Complex))
          ∂P)) ∧
    (∀ (s theta : Real), 0 < s → s < 1 →
      (1 : Complex) /
        (1 - ∫ omega,
          if N omega = ⊤ then (0 : Complex)
          else (↑(s ^ (N omega).untopD 0) : Complex) *
            Complex.exp (Complex.I *
              (↑(theta * S ((N omega).untopD 0) omega) : Complex))
          ∂P) =
      Complex.exp (
        ∑' n : Nat,
          (↑(s ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (∫ omega,
              if 0 < S (n + 1) omega then
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P))))) := by
  dsimp only
  intro hAtom hBoth
  obtain ⟨hLaw,hSplit,hDual,hLog,hRatio,_,_⟩ := atomlessGeometricLadderLawAndRatio P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent hAtom hBoth
  refine ⟨hLaw,hSplit,hDual,hLog,hRatio,?_⟩
  intro s theta hs hs1
  let q : Real := (1+s)/2
  have hq0 : 0<q := by dsimp [q]; linarith
  have hq1 : q<1 := by dsimp [q]; linarith
  let u : Real := s/q
  have hu0 : 0<u := div_pos hs hq0
  have hu1 : u<1 := (div_lt_one hq0).mpr (by dsimp [q]; linarith)
  have hqu : q*u=s := by dsimp [u]; field_simp
  obtain ⟨Q,hQ,hmap,hS',hZero',hIncrements',hGeo',hInd'⟩ :=
    independentGeometricClockExtension P S hSMeas hZero hIncrements (1-q) ⟨sub_pos.mpr hq1,by linarith⟩
  letI : IsProbabilityMeasure Q := hQ
  let S' (n : Nat) (z : Omega × Nat) := S n z.1
  have hLift (A : Set Real) (hA : MeasurableSet A) :
      Q {z | S' 1 z∈A} = P {w | S 1 w∈A} := by
    rw [← hmap]
    change Q (Prod.fst ⁻¹' (S 1 ⁻¹' A)) = (Q.map Prod.fst) (S 1 ⁻¹' A)
    rw [Measure.map_apply measurable_fst (hSMeas 1 hA)]
  have hAtom' (x : Real) : Q {z | S' 1 z=x}=0 :=
    (hLift {x} (measurableSet_singleton _)).trans (hAtom x)
  have hBoth' : 0<Q {z | S' 1 z<0} ∧ 0<Q {z | 0<S' 1 z} := by
    exact ⟨by rw [show {z | S' 1 z<0}={z | S' 1 z∈Iio 0} from rfl,hLift _ measurableSet_Iio]; exact hBoth.1,
      by rw [show {z | 0<S' 1 z}={z | S' 1 z∈Ioi 0} from rfl,hLift _ measurableSet_Ioi]; exact hBoth.2⟩
  obtain ⟨hLaw',_,_,hLog',hRatio',hRho',hG'⟩ := atomlessGeometricLadderLawAndRatio Q S' Prod.snd (1-q) ⟨sub_pos.mpr hq1,by linarith⟩ hS' measurable_snd hZero' hIncrements' hGeo' hInd' hAtom' hBoth'
  let N (w : Omega) : WithTop Nat := sInf ((fun n : Nat => (n:WithTop Nat)) '' {n : Nat | 0<n ∧ 0<S n w})
  let N' (z : Omega × Nat) := N z.1
  let G' (z : Omega × Nat) := sSup {n : Nat | n≤z.2 ∧ S' n z=sSup ((fun j : Nat => S' j z) '' {j : Nat | j≤z.2})}
  let rho' := Q {z | (z.2:WithTop Nat)<N' z}
  have hR : rho'=Q {z | G' z=0} := hRho'
  have hRatio'' := hRatio'
  have hLog'' := hLog'
  simp only [sub_sub_cancel] at hRatio'' hLog''
  have hb := localBaxter Q S' hS' G' hG' N' rho' hLaw'.1 hLaw'.2.1 hR q hq0.le hq1 hRatio'' hLog'' u theta hu0 hu1
  rw [hqu] at hb
  obtain ⟨_,_,_,_,_,_,hN⟩ := geometricWalkSelectorsMeasurable P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  let f (w : Omega) : Complex := if N w=⊤ then 0 else
    (↑(s^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w))
  have hT : Measurable (fun w => (N w).untopD 0) :=
    (measurable_of_countable (fun n : WithTop Nat => n.untopD 0)).comp hN
  have hEval : Measurable (fun w => S ((N w).untopD 0) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hSMeas).comp (hT.prodMk measurable_id)
  have hExp : Measurable (fun w => Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hEval)))
  have hf : Measurable f := measurable_const.ite (hN (measurableSet_singleton _))
    (((measurable_of_countable (fun n : Nat => (↑(s^n):Complex))).comp hT).mul hExp)
  have hfMap : (∫ z, f z.1 ∂Q) = ∫ w, f w ∂P := by
    rw [← hmap,integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hBMap (n : Nat) :
      (∫ z, if 0<S' (n+1) z then Complex.exp (Complex.I*↑(theta*S' (n+1) z)) else 0 ∂Q) =
      ∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P := by
    let g (w : Omega) : Complex := if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0
    have hg : Measurable g := (by fun_prop : Measurable (fun w => Complex.exp (Complex.I*↑(theta*S (n+1) w)))).ite (measurableSet_lt measurable_const (hSMeas (n+1))) measurable_const
    change (∫ z, g z.1 ∂Q) = ∫ w, g w ∂P
    rw [← hmap,integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  change (1:Complex)/(1-∫ z, f z.1 ∂Q) = Complex.exp (∑' n : Nat, (↑(s^(n+1)/(n+1:Real)):Complex)*(∫ z, if 0<S' (n+1) z then Complex.exp (Complex.I*↑(theta*S' (n+1) z)) else 0 ∂Q)) at hb
  rw [hfMap] at hb
  simp_rw [hBMap] at hb
  exact hb
