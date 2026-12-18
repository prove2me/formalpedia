-- Prove2me | solution 1 for SelfTestG5.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:09:40.903578+00:00
-- url     : https://prove2.me/submissions/5fda65fc-2ad3-4a79-8d7a-c24e2a86f634

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker
open SelfTestG5

namespace B2aux

def aI : Fin 4 → Fin 5 → Fin 5 → ℤ := ![![![1, -1, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 0, 1]], ![![0, 0, 0, 0, 1], ![1, 0, -1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 1, 0]], ![![0, 1, -1, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, -1], ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 0]], ![![1, 0, 0, -1, 0], ![1, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]]
def bI : Fin 3 → Fin 5 → Fin 5 → ℤ := ![![![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2]], ![![-1, -1, -1, 1, 0], ![1, 1, -1, 1, 0], ![-1, 1, -1, -1, 2], ![-1, 1, -1, -1, -2], ![1, -1, -1, -1, 0]], ![![-1, 1, -1, 1, 0], ![1, 1, 1, 1, 0], ![1, 1, -1, -1, 2], ![1, 1, -1, -1, -2], ![-1, 1, 1, -1, 0]]]
def dI : Fin 5 → ℤ := ![2, 2, 2, 2, 1]

def loseTab (x : Fin 4) (y : Fin 3) (a b : Fin 5) : Bool :=
  decide (∑ i, aI x a i * (dI i * bI y b i) = 0)

set_option maxHeartbeats 2000000 in
theorem aliceRaw_eq (x : Fin 4) (a : Fin 5) : aliceRaw x a = fun i => ((aI x a i : ℤ) : ℝ) := by
  fin_cases x <;> fin_cases a <;> (funext i; fin_cases i <;> simp [aliceRaw, aI, e5])

set_option maxHeartbeats 2000000 in
theorem bobRaw_eq (y : Fin 3) (b : Fin 5) : bobRaw y b = fun i => ((bI y b i : ℤ) : ℝ) / 2 := by
  fin_cases y <;> fin_cases b <;> (funext i; fin_cases i <;>
    simp [bobRaw, bI, e5, emb5, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv])

theorem Dmat_eq : Dmat = Matrix.diagonal (fun i => ((dI i : ℤ) : ℝ)) := by
  unfold Dmat; congr 1; funext i; fin_cases i <;> simp [dI]

theorem wip_eq (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = (Real.sqrt (aliceRaw x a ⬝ᵥ aliceRaw x a))⁻¹ *
      ((Real.sqrt (bobRaw y b ⬝ᵥ bobRaw y b))⁻¹ * (aliceRaw x a ⬝ᵥ (Dmat *ᵥ bobRaw y b))) := by
  simp [wip, u, v, SelfTestG5.normalize, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem raw_zero (x : Fin 4) (y : Fin 3) (a b : Fin 5) (h : loseTab x y a b = true) :
    aliceRaw x a ⬝ᵥ (Dmat *ᵥ bobRaw y b) = 0 := by
  have h' : ∑ i, aI x a i * (dI i * bI y b i) = 0 := by simpa [loseTab] using h
  have h2 : aliceRaw x a ⬝ᵥ (Dmat *ᵥ bobRaw y b) =
      ((∑ i, aI x a i * (dI i * bI y b i) : ℤ) : ℝ) / 2 := by
    rw [aliceRaw_eq, bobRaw_eq, Dmat_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2, h']; simp

theorem not_win (x : Fin 4) (y : Fin 3) (a b : Fin 5) (h : loseTab x y a b = true) :
    ¬ win x y a b := by
  simp [win, wip_eq, raw_zero x y a b h]

end B2aux

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace B2abs
open SelfTestG5 B2aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsProj (p : H →L[ℂ] H) : Prop := IsSelfAdjoint p ∧ p * p = p
def IsRefl (r : H →L[ℂ] H) : Prop := IsSelfAdjoint r ∧ r * r = 1
def Ctr (X : H →L[ℂ] H) : Prop := ∀ v, ‖X v‖ ≤ ‖v‖

lemma sa_inner {p : H →L[ℂ] H} (hp : IsSelfAdjoint p) (v w : H) :
    inner ℂ (p v) w = inner ℂ v (p w) := hp.isSymmetric v w

lemma IsProj.norm_sq {p : H →L[ℂ] H} (hp : IsProj p) (v : H) :
    ‖p v‖ ^ 2 = RCLike.re (inner ℂ v (p v)) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sa_inner hp.1, ← ContinuousLinearMap.mul_apply, hp.2]

lemma IsProj.ctr {p : H →L[ℂ] H} (hp : IsProj p) : Ctr p := by
  intro v
  have h2 : ‖p v‖ ^ 2 ≤ ‖v‖ * ‖p v‖ := by
    rw [hp.norm_sq]
    exact re_inner_le_norm v (p v)
  by_cases h0 : ‖p v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have hpos : 0 < ‖p v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma IsRefl.norm_eq {r : H →L[ℂ] H} (hr : IsRefl r) (v : H) : ‖r v‖ = ‖v‖ := by
  have h : ‖r v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sa_inner hr.1, ← ContinuousLinearMap.mul_apply, hr.2,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma IsRefl.ctr {r : H →L[ℂ] H} (hr : IsRefl r) : Ctr r := fun v => (hr.norm_eq v).le

lemma Ctr.mul {X Y : H →L[ℂ] H} (hX : Ctr X) (hY : Ctr Y) : Ctr (X * Y) :=
  fun v => (hX _).trans (hY v)

lemma bd2_sub {X Y : H →L[ℂ] H} (hX : Ctr X) (hY : Ctr Y) (v : H) : ‖(X - Y) v‖ ≤ 2 * ‖v‖ := by
  rw [ContinuousLinearMap.sub_apply]
  have := norm_sub_le (X v) (Y v)
  linarith [hX v, hY v]

lemma bd2_add {X Y : H →L[ℂ] H} (hX : Ctr X) (hY : Ctr Y) (v : H) : ‖(X + Y) v‖ ≤ 2 * ‖v‖ := by
  rw [ContinuousLinearMap.add_apply]
  have := norm_add_le (X v) (Y v)
  linarith [hX v, hY v]

lemma IsProj.add {p q : H →L[ℂ] H} (hp : IsProj p) (hq : IsProj q) (h : p * q = 0)
    (h' : q * p = 0) : IsProj (p + q) := by
  refine ⟨hp.1.add hq.1, ?_⟩
  rw [add_mul, mul_add, mul_add, hp.2, hq.2, h, h']; abel

lemma IsProj.compl {p : H →L[ℂ] H} (hp : IsProj p) : IsProj (1 - p) := by
  refine ⟨(IsSelfAdjoint.one _).sub hp.1, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, hp.2]; simp

lemma IsProj.refl {p : H →L[ℂ] H} (hp : IsProj p) : IsRefl (2 * p - 1) := by
  have e : (2 : H →L[ℂ] H) * p - 1 = p + p - 1 := by rw [two_mul]
  rw [e]
  refine ⟨(hp.1.add hp.1).sub (IsSelfAdjoint.one _), ?_⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, hp.2, mul_one, one_mul]; abel

lemma IsProj.refl' {p : H →L[ℂ] H} (hp : IsProj p) : IsRefl (1 - 2 * p) := by
  have e : (1 : H →L[ℂ] H) - 2 * p = 1 - (p + p) := by rw [two_mul]
  rw [e]
  refine ⟨(IsSelfAdjoint.one _).sub (hp.1.add hp.1), ?_⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, hp.2, mul_one, one_mul]; abel

lemma norm_sq_sum_orth {ι : Type*} (s : Finset ι) (v : ι → H)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j hj hji => h i hi j hj (Ne.symm hji))
    (fun hni => absurd hi hni)]
  exact inner_self_eq_norm_sq _

/-- PVM orthogonality. -/
lemma pvm_orth (p : Fin 5 → H →L[ℂ] H) (hp : ∀ a, IsProj (p a)) (hs : ∑ a, p a = 1) :
    ∀ a b, a ≠ b → p a * p b = 0 := by
  intro a b hab
  ext v
  set w := p b v with hw
  have hpw : p b w = w := by rw [hw, ← ContinuousLinearMap.mul_apply, (hp b).2]
  have hsum : ∑ c, ‖p c w‖ ^ 2 = ‖w‖ ^ 2 := by
    simp_rw [(hp _).norm_sq]
    rw [← map_sum, ← inner_sum, ← ContinuousLinearMap.sum_apply, hs]
    exact inner_self_eq_norm_sq _
  have h1 : ‖p b w‖ ^ 2 + ∑ c ∈ Finset.univ.erase b, ‖p c w‖ ^ 2 = ‖w‖ ^ 2 := by
    exact (Finset.add_sum_erase Finset.univ (fun c => ‖p c w‖ ^ 2) (Finset.mem_univ b)).trans hsum
  rw [hpw] at h1
  have h2 : ‖p a w‖ ^ 2 ≤ ∑ c ∈ Finset.univ.erase b, ‖p c w‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ‖p c w‖ ^ 2) (fun c _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
  have h3 : ‖p a w‖ ^ 2 ≤ 0 := by linarith
  have h4 : ‖p a w‖ = 0 := by nlinarith [norm_nonneg (p a w)]
  simpa using h4

lemma transfer {E C c : H →L[ℂ] H} {M : ℝ} (hE : ∀ v, ‖E v‖ ≤ M * ‖v‖) (hc : Ctr c)
    (hcomm : E * c = c * E) (ω : H) : ‖E (C ω)‖ ≤ M * ‖(C - c) ω‖ + ‖E ω‖ := by
  have h := congrArg (fun X : H →L[ℂ] H => X ω) hcomm
  simp only [ContinuousLinearMap.mul_apply] at h
  have : E (C ω) = E ((C - c) ω) + c (E ω) := by
    simp [ContinuousLinearMap.sub_apply, map_sub, h]
  rw [this]; exact (norm_add_le _ _).trans (add_le_add (hE _) (hc _))

/-- `X Y ω ≈ y x ω`. -/
lemma prod_est {X Y x y : H →L[ℂ] H} (hX : Ctr X) (hy : Ctr y) (hcomm : X * y = y * X) (ω : H) :
    ‖(X * Y - y * x) ω‖ ≤ ‖(Y - y) ω‖ + ‖(X - x) ω‖ := by
  have h := congrArg (fun Z : H →L[ℂ] H => Z ω) hcomm
  simp only [ContinuousLinearMap.mul_apply] at h
  have : (X * Y - y * x) ω = X ((Y - y) ω) + y ((X - x) ω) := by
    simp [ContinuousLinearMap.sub_apply, map_sub, h]
  rw [this]; exact (norm_add_le _ _).trans (add_le_add (hX _) (hy _))

/-- commutator estimate. -/
lemma comm_est {X Y x y : H →L[ℂ] H} (hX : Ctr X) (hY : Ctr Y) (hx : Ctr x) (hy : Ctr y)
    (hXy : X * y = y * X) (hYx : Y * x = x * Y) (hxy : x * y = y * x) (ω : H) :
    ‖(X * Y - Y * X) ω‖ ≤ 2 * ‖(X - x) ω‖ + 2 * ‖(Y - y) ω‖ := by
  have h1 := prod_est (x := x) (Y := Y) hX hy hXy ω
  have h2 := prod_est (x := y) (Y := X) hY hx hYx ω
  have : (X * Y - Y * X) ω = (X * Y - y * x) ω - (Y * X - x * y) ω := by
    rw [hxy]; simp [ContinuousLinearMap.sub_apply]
  rw [this]
  have := norm_sub_le ((X * Y - y * x) ω) ((Y * X - x * y) ω)
  linarith

lemma transfer' {E C c : H →L[ℂ] H} {M : ℝ} (hE : ∀ v, ‖E v‖ ≤ M * ‖v‖)
    (hcomm : E * c = c * E) (ω : H) : ‖E (C ω)‖ ≤ M * ‖(C - c) ω‖ + ‖c (E ω)‖ := by
  have h := congrArg (fun X : H →L[ℂ] H => X ω) hcomm
  simp only [ContinuousLinearMap.mul_apply] at h
  have : E (C ω) = E ((C - c) ω) + c (E ω) := by
    simp [ContinuousLinearMap.sub_apply, map_sub, h]
  rw [this]; exact (norm_add_le _ _).trans (add_le_add (hE _) le_rfl)

lemma nsm (c : ℂ) (hc : ‖c‖ = 1) (v : H) : ‖c • v‖ = ‖v‖ := by rw [norm_smul, hc, one_mul]

lemma core (ω : H) (δ : ℝ) (F G Fh Gh J K Q g kA q : H →L[ℂ] H) (j k : ℂ)
    (SA SB : Subalgebra ℂ (H →L[ℂ] H)) (hS : ∀ X ∈ SB, ∀ y ∈ SA, X * y = y * X)
    (mF : F ∈ SB) (mG : G ∈ SB) (mFh : Fh ∈ SB) (mGh : Gh ∈ SB) (mJ : J ∈ SB) (mK : K ∈ SB)
    (mQ : Q ∈ SB) (mg : g ∈ SA) (mkA : kA ∈ SA) (mq : q ∈ SA)
    (hF : IsRefl F) (hG : IsRefl G) (hFh : IsRefl Fh) (hGh : IsRefl Gh) (hJ : IsRefl J)
    (hK : IsRefl K) (hQ : IsProj Q)
    (cg : Ctr g) (ckA : Ctr kA) (cq : Ctr q)
    (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1)
    (hQJ : Q * J = j • Q) (hKQ : K * Q = k • Q)
    (h1 : ‖(F * G + (j * k) • (Fh * Gh)) (Q ω)‖ ≤ 14 * δ)
    (h2 : ‖(Gh - K * G) ω‖ ≤ 6 * δ) (h3 : ‖(Fh - J * F) ω‖ ≤ 6 * δ)
    (h4 : ‖(J * F - F * J) ω‖ ≤ 8 * δ) (h5 : ‖(K * G - G * K) ω‖ ≤ 8 * δ)
    (hQq : ‖(Q - q) ω‖ ≤ 2 * δ) (hGg : ‖(G - g) ω‖ ≤ 2 * δ) (hKk : ‖(K - kA) ω‖ ≤ 2 * δ) :
    ‖(Q * G * Q) ω‖ ≤ 41 * δ := by
  have cF := hF.ctr; have cG := hG.ctr; have cFh := hFh.ctr; have cGh := hGh.ctr
  have cJ := hJ.ctr; have cK := hK.ctr; have cQ := hQ.ctr
  have e2 : ‖(Gh - K * G) (Q ω)‖ ≤ 10 * δ := by
    have := transfer (E := Gh - K * G) (C := Q) (c := q) (M := 2) (bd2_sub cGh (cK.mul cG)) cq
      (hS _ (SB.sub_mem mGh (SB.mul_mem mK mG)) _ mq) ω
    linarith
  have ep : ‖(K * (G * Q) - (q * g) * kA) ω‖ ≤ 6 * δ := by
    have a := prod_est (X := G) (Y := Q) (x := g) (y := q) cG cq (hS _ mG _ mq) ω
    have b := prod_est (X := K) (Y := G * Q) (x := kA) (y := q * g) cK (cq.mul cg)
      (hS _ mK _ (SA.mul_mem mq mg)) ω
    linarith
  have mx : (q * g) * kA ∈ SA := SA.mul_mem (SA.mul_mem mq mg) mkA
  have cx : Ctr ((q * g) * kA) := (cq.mul cg).mul ckA
  have e3 : ‖(Fh - J * F) ((K * (G * Q)) ω)‖ ≤ 18 * δ := by
    have := transfer (E := Fh - J * F) (C := K * (G * Q)) (c := (q * g) * kA) (M := 2)
      (bd2_sub cFh (cJ.mul cF)) cx (hS _ (SB.sub_mem mFh (SB.mul_mem mJ mF)) _ mx) ω
    linarith
  have e4 : ‖(J * F - F * J) ((K * (G * Q)) ω)‖ ≤ 20 * δ := by
    have := transfer (E := J * F - F * J) (C := K * (G * Q)) (c := (q * g) * kA) (M := 2)
      (bd2_sub (cJ.mul cF) (cF.mul cJ)) cx
      (hS _ (SB.sub_mem (SB.mul_mem mJ mF) (SB.mul_mem mF mJ)) _ mx) ω
    linarith
  have e5 : ‖(K * G - G * K) (Q ω)‖ ≤ 12 * δ := by
    have := transfer (E := K * G - G * K) (C := Q) (c := q) (M := 2)
      (bd2_sub (cK.mul cG) (cG.mul cK)) cq
      (hS _ (SB.sub_mem (SB.mul_mem mK mG) (SB.mul_mem mG mK)) _ mq) ω
    linarith
  have hFF : ∀ v, F (F v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, hF.2]; rfl
  have hQJ' : ∀ v, Q (J v) = j • Q v := fun v => by
    rw [← ContinuousLinearMap.mul_apply, hQJ]; rfl
  have hKQ' : ∀ v, K (Q v) = k • Q v := fun v => by
    rw [← ContinuousLinearMap.mul_apply, hKQ]; rfl
  have key : (2 : ℂ) • (Q * G * Q) ω =
      Q (F ((F * G + (j * k) • (Fh * Gh)) (Q ω) - (j * k) • Fh ((Gh - K * G) (Q ω))
        - (j * k) • (Fh - J * F) ((K * (G * Q)) ω) - (j * k) • (J * F - F * J) ((K * (G * Q)) ω)))
      - (j * k * j) • Q ((K * G - G * K) (Q ω)) := by
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_sub, map_add,
        map_smul, hFF, hQJ', hKQ'] <;> module
  have nσ : ‖j * k‖ = 1 := by
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp
  have nσ' : ‖j * k * j‖ = 1 := by
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp
  have h2n : ‖(2 : ℂ) • (Q * G * Q) ω‖ = 2 * ‖(Q * G * Q) ω‖ := by rw [norm_smul]; simp
  rw [key] at h2n
  set E1 := (F * G + (j * k) • (Fh * Gh)) (Q ω)
  set E2 := (Gh - K * G) (Q ω)
  set E3 := (Fh - J * F) ((K * (G * Q)) ω)
  set E4 := (J * F - F * J) ((K * (G * Q)) ω)
  set E5 := (K * G - G * K) (Q ω)
  have b1 := norm_sub_le (Q (F (E1 - (j * k) • Fh E2 - (j * k) • E3 - (j * k) • E4)))
    ((j * k * j) • Q E5)
  have b2 := cQ (F (E1 - (j * k) • Fh E2 - (j * k) • E3 - (j * k) • E4))
  have b3 := cF (E1 - (j * k) • Fh E2 - (j * k) • E3 - (j * k) • E4)
  have b4 := norm_sub_le (E1 - (j * k) • Fh E2 - (j * k) • E3) ((j * k) • E4)
  have b5 := norm_sub_le (E1 - (j * k) • Fh E2) ((j * k) • E3)
  have b6 := norm_sub_le E1 ((j * k) • Fh E2)
  rw [nsm _ nσ] at b4 b5 b6
  rw [nsm _ nσ'] at b1
  have b7 := cFh E2
  have b8 := cQ E5
  have b9 := norm_nonneg ((Q - q) ω)
  linarith

lemma swap (ω : H) (δ : ℝ) (G Q Q' g : H →L[ℂ] H)
    (SA SB : Subalgebra ℂ (H →L[ℂ] H)) (hS : ∀ X ∈ SB, ∀ y ∈ SA, X * y = y * X)
    (mG : G ∈ SB) (mQ : Q ∈ SB) (mQ' : Q' ∈ SB) (mg : g ∈ SA)
    (hG : IsRefl G) (hQ : IsProj Q) (hQ' : IsProj Q') (hQQ' : Q * Q' = 0) (hQ'Q : Q' * Q = 0)
    (cg : Ctr g)
    (hc : ‖((Q + Q') * G - G * (Q + Q')) ω‖ ≤ 6 * δ)
    (hcQ : ‖((Q + Q') * G - G * (Q + Q')) (Q ω)‖ ≤ 10 * δ)
    (hcQ' : ‖((Q + Q') * G - G * (Q + Q')) (Q' ω)‖ ≤ 10 * δ)
    (hQGQ : ‖(Q * G * Q) ω‖ ≤ 41 * δ) (hQ'GQ' : ‖(Q' * G * Q') ω‖ ≤ 41 * δ)
    (hGg : ‖(G - g) ω‖ ≤ 2 * δ) :
    ‖(G * Q' * G - Q) ω‖ ≤ 153 * δ := by
  have cG := hG.ctr; have cQ := hQ.ctr; have cQ' := hQ'.ctr
  have hGG : ∀ v, G (G v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, hG.2]; rfl
  have hQQ : ∀ v, Q (Q v) = Q v := fun v => by rw [← ContinuousLinearMap.mul_apply, hQ.2]
  have hQQ2 : ∀ v, Q' (Q' v) = Q' v := fun v => by rw [← ContinuousLinearMap.mul_apply, hQ'.2]
  have hz1 : ∀ v, Q (Q' v) = 0 := fun v => by rw [← ContinuousLinearMap.mul_apply, hQQ']; rfl
  have hz2 : ∀ v, Q' (Q v) = 0 := fun v => by rw [← ContinuousLinearMap.mul_apply, hQ'Q]; rfl
  have iT3 : (Q * G * Q' * G * Q - Q) ω =
      Q (G (((Q + Q') * G - G * (Q + Q')) (Q ω))) - Q (G ((Q * G * Q) ω)) := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub, map_add, hGG, hQQ, hQQ2, hz1, hz2, map_zero,
      add_zero, sub_zero, zero_add]
    abel
  have iL : (G * Q' - Q * G * Q') ω =
      (Q' * G * Q') ω - ((Q + Q') * G - G * (Q + Q')) (Q' ω) := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub, map_add, hGG, hQQ, hQQ2, hz1, hz2, map_zero,
      add_zero, sub_zero, zero_add]
    abel
  have iLd : (Q' * G - Q' * G * Q) ω =
      Q' (((Q + Q') * G - G * (Q + Q')) ω) + (Q' * G * Q') ω := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub, map_add, hGG, hQQ, hQQ2, hz1, hz2, map_zero,
      add_zero, sub_zero, zero_add]
    abel
  have ifin : (G * Q' * G - Q) ω = (G * Q' - Q * G * Q') (G ω)
      + (Q * G * Q') ((Q' * G - Q' * G * Q) ω) + (Q * G * Q' * G * Q - Q) ω := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub, map_add, hGG, hQQ, hQQ2, hz1, hz2, map_zero,
      add_zero, sub_zero, zero_add]
    abel
  have bT3 : ‖(Q * G * Q' * G * Q - Q) ω‖ ≤ 51 * δ := by
    rw [iT3]
    have a := norm_sub_le (Q (G (((Q + Q') * G - G * (Q + Q')) (Q ω)))) (Q (G ((Q * G * Q) ω)))
    have b := cQ (G (((Q + Q') * G - G * (Q + Q')) (Q ω)))
    have b' := cG (((Q + Q') * G - G * (Q + Q')) (Q ω))
    have c := cQ (G ((Q * G * Q) ω))
    have c' := cG ((Q * G * Q) ω)
    linarith
  have bL : ‖(G * Q' - Q * G * Q') ω‖ ≤ 51 * δ := by
    rw [iL]
    have a := norm_sub_le ((Q' * G * Q') ω) (((Q + Q') * G - G * (Q + Q')) (Q' ω))
    linarith
  have bLG : ‖(G * Q' - Q * G * Q') (G ω)‖ ≤ 55 * δ := by
    have := transfer (E := G * Q' - Q * G * Q') (C := G) (c := g) (M := 2)
      (bd2_sub (cG.mul cQ') ((cQ.mul cG).mul cQ')) cg
      (hS _ (SB.sub_mem (SB.mul_mem mG mQ') (SB.mul_mem (SB.mul_mem mQ mG) mQ')) _ mg) ω
    linarith
  have bLd : ‖(Q' * G - Q' * G * Q) ω‖ ≤ 47 * δ := by
    rw [iLd]
    have a := norm_add_le (Q' (((Q + Q') * G - G * (Q + Q')) ω)) ((Q' * G * Q') ω)
    have b := cQ' (((Q + Q') * G - G * (Q + Q')) ω)
    linarith
  rw [ifin]
  have a := norm_add_le ((G * Q' - Q * G * Q') (G ω) + (Q * G * Q') ((Q' * G - Q' * G * Q) ω))
    ((Q * G * Q' * G * Q - Q) ω)
  have b := norm_add_le ((G * Q' - Q * G * Q') (G ω)) ((Q * G * Q') ((Q' * G - Q' * G * Q) ω))
  have c := ((cQ.mul cG).mul cQ') ((Q' * G - Q' * G * Q) ω)
  linarith

section ctx
variable (A : Fin 4 → Fin 5 → H →L[ℂ] H) (B : Fin 3 → Fin 5 → H →L[ℂ] H)
  (hA : ∀ x a, IsProj (A x a)) (hB : ∀ y b, IsProj (B y b))
  (hAs : ∀ x, ∑ a, A x a = 1) (hBs : ∀ y, ∑ b, B y b = 1)
  (hc : ∀ x a y b, A x a * B y b = B y b * A x a)
  (Ω : H) (δ : ℝ) (hδ : 0 ≤ δ)
  (hloss : ∀ x y, (∑ a, ∑ b, if loseTab x y a b = true then ‖A x a (B y b Ω)‖ ^ 2 else 0) ≤ δ ^ 2)

include hA hAs in
lemma hAA (x : Fin 4) (a a' : Fin 5) : A x a * A x a' = if a = a' then A x a else 0 := by
  split_ifs with h
  · rw [h]; exact (hA x a').2
  · exact pvm_orth (A x) (hA x) (hAs x) a a' h

include hB hBs in
lemma hBB (y : Fin 3) (b b' : Fin 5) : B y b * B y b' = if b = b' then B y b else 0 :=
  hAA (fun _ => B y) (fun _ => hB y) (fun _ => hBs y) 0 b b'

include hA hB hAs hBs hc hδ hloss in
/-- General coarse lemma. -/
lemma coarseG (x : Fin 4) (y : Fin 3) (c : Fin 5 → Fin 5 → ℂ) (hc1 : ∀ a b, ‖c a b‖ ≤ 1)
    (hc0 : ∀ a b, c a b ≠ 0 → loseTab x y a b = true) :
    ‖∑ a, ∑ b, c a b • A x a (B y b Ω)‖ ≤ δ := by
  classical
  have horth : ∀ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)), ∀ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)),
      p ≠ q → inner ℂ (c p.1 p.2 • A x p.1 (B y p.2 Ω)) (c q.1 q.2 • A x q.1 (B y q.2 Ω)) = 0 := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - hne
    rw [inner_smul_left, inner_smul_right]
    have : inner ℂ (A x a (B y b Ω)) (A x a' (B y b' Ω)) = 0 := by
      rw [sa_inner (hA x a).1, ← ContinuousLinearMap.mul_apply, hAA A hA hAs]
      split_ifs with h
      · subst h
        have hbb : b ≠ b' := fun h => hne (by rw [h])
        have e : A x a (B y b' Ω) = B y b' (A x a Ω) := by
          rw [← ContinuousLinearMap.mul_apply, hc, ContinuousLinearMap.mul_apply]
        rw [e, sa_inner (hB y b).1, ← ContinuousLinearMap.mul_apply, hBB B hB hBs, if_neg hbb]
        simp
      · simp
    simp [this]
  have hsq : ‖∑ a, ∑ b, c a b • A x a (B y b Ω)‖ ^ 2 ≤ δ ^ 2 := by
    rw [← Finset.sum_product' (f := fun a b => c a b • A x a (B y b Ω)), Finset.univ_product_univ,
      norm_sq_sum_orth _ _ horth, ← Finset.univ_product_univ,
      Finset.sum_product' (f := fun a b => ‖c a b • A x a (B y b Ω)‖ ^ 2)]
    refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) (hloss x y)
    rw [norm_smul, mul_pow]
    split_ifs with h
    · have h1 := hc1 a b
      have : ‖c a b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (c a b)]
      nlinarith [sq_nonneg ‖A x a (B y b Ω)‖]
    · have : c a b = 0 := by
        by_contra h0; exact h (hc0 a b h0)
      simp [this]
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg (∑ a, ∑ b, c a b • A x a (B y b Ω))]

lemma rect_eq (x : Fin 4) (y : Fin 3) (S T : Finset (Fin 5)) :
    ((∑ a ∈ S, A x a) * (∑ b ∈ T, B y b)) Ω =
      ∑ a, ∑ b, ((if a ∈ S then (1 : ℂ) else 0) * (if b ∈ T then (1 : ℂ) else 0)) •
        A x a (B y b Ω) := by
  classical
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply, map_sum]
  symm
  calc _ = ∑ a, if a ∈ S then ∑ b, (if b ∈ T then A x a (B y b Ω) else 0) else 0 :=
        Finset.sum_congr rfl fun a _ => by split_ifs with ha <;> simp [ha, ite_smul]
    _ = _ := by simp only [Finset.sum_ite_mem, Finset.univ_inter]; exact Finset.sum_comm

include hA hB hAs hBs hc hδ hloss in
/-- Rectangle lemma. -/
lemma rect (x : Fin 4) (y : Fin 3) (S T : Finset (Fin 5))
    (h : ∀ a ∈ S, ∀ b ∈ T, loseTab x y a b = true) :
    ‖((∑ a ∈ S, A x a) * (∑ b ∈ T, B y b)) Ω‖ ≤ δ := by
  classical
  rw [rect_eq]
  refine coarseG A B hA hB hAs hBs hc Ω δ hδ hloss x y _ ?_ ?_
  · intro a b; split_ifs <;> simp
  · intro a b h0
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;> simp [ha, hb] at h0
    exact h a ha b hb

include hA hB hAs hBs hc hδ hloss in
/-- Coarse agreement of an Alice and a Bob projection. -/
lemma coarse (x : Fin 4) (y : Fin 3) (S T : Finset (Fin 5))
    (h : ∀ a b, (a ∈ S ↔ b ∉ T) → loseTab x y a b = true) :
    ‖((∑ a ∈ S, A x a) - (∑ b ∈ T, B y b)) Ω‖ ≤ δ := by
  classical
  have e : ((∑ a ∈ S, A x a) - (∑ b ∈ T, B y b)) Ω =
      ∑ a, ∑ b, ((if a ∈ S then (1 : ℂ) else 0) - (if b ∈ T then (1 : ℂ) else 0)) •
        A x a (B y b Ω) := by
    have e1 := rect_eq A B Ω x y S Finset.univ
    have e2 := rect_eq A B Ω x y Finset.univ T
    rw [hBs, mul_one] at e1
    rw [hAs, one_mul] at e2
    rw [ContinuousLinearMap.sub_apply, e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [sub_smul]
  rw [e]
  refine coarseG A B hA hB hAs hBs hc Ω δ hδ hloss x y _ ?_ ?_
  · intro a b; split_ifs <;> simp
  · intro a b h0
    apply h
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;> simp [ha, hb] at h0 ⊢

end ctx

structure Ctx (A : Fin 4 → Fin 5 → H →L[ℂ] H) (B : Fin 3 → Fin 5 → H →L[ℂ] H) (Ω : H) (δ : ℝ) :
    Prop where
  hA : ∀ x a, IsProj (A x a)
  hB : ∀ y b, IsProj (B y b)
  hAs : ∀ x, ∑ a, A x a = 1
  hBs : ∀ y, ∑ b, B y b = 1
  hc : ∀ x a y b, A x a * B y b = B y b * A x a
  hδ : 0 ≤ δ
  hloss : ∀ x y, (∑ a, ∑ b, if loseTab x y a b = true then ‖A x a (B y b Ω)‖ ^ 2 else 0) ≤ δ ^ 2

def SB (A : Fin 4 → Fin 5 → H →L[ℂ] H) : Subalgebra ℂ (H →L[ℂ] H) :=
  Subalgebra.centralizer ℂ (Set.range fun p : Fin 4 × Fin 5 => A p.1 p.2)
def SA (A : Fin 4 → Fin 5 → H →L[ℂ] H) : Subalgebra ℂ (H →L[ℂ] H) :=
  Subalgebra.centralizer ℂ ((SB A : Subalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))

lemma hSAB (A : Fin 4 → Fin 5 → H →L[ℂ] H) : ∀ X ∈ SB A, ∀ y ∈ SA A, X * y = y * X :=
  fun X hX y hy => ((Subalgebra.mem_centralizer_iff ℂ).mp hy) X hX

lemma A_mem (A : Fin 4 → Fin 5 → H →L[ℂ] H) (x : Fin 4) (a : Fin 5) : A x a ∈ SA A := by
  refine (Subalgebra.mem_centralizer_iff ℂ).mpr fun g hg => ?_
  exact (((Subalgebra.mem_centralizer_iff ℂ).mp hg) _ ⟨(x, a), rfl⟩).symm

lemma nsr (X Y : H →L[ℂ] H) (ω : H) : ‖(X - Y) ω‖ = ‖(Y - X) ω‖ := by
  rw [← neg_sub, ContinuousLinearMap.neg_apply, norm_neg]

lemma proj2 (p : Fin 5 → H →L[ℂ] H) (hp : ∀ a, IsProj (p a)) (hs : ∑ a, p a = 1) {a b : Fin 5}
    (hab : a ≠ b) : IsProj (p a + p b) :=
  (hp a).add (hp b) (pvm_orth p hp hs a b hab) (pvm_orth p hp hs b a hab.symm)

lemma proj3 (p : Fin 5 → H →L[ℂ] H) (hp : ∀ a, IsProj (p a)) (hs : ∑ a, p a = 1) {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : IsProj (p a + p b + p c) :=
  (proj2 p hp hs hab).add (hp c)
    (by rw [add_mul, pvm_orth p hp hs a c hac, pvm_orth p hp hs b c hbc, add_zero])
    (by rw [mul_add, pvm_orth p hp hs c a hac.symm, pvm_orth p hp hs c b hbc.symm, add_zero])

lemma refl_est {p q : H →L[ℂ] H} {ω : H} {δ : ℝ} (hpq : ‖(p - q) ω‖ ≤ δ) :
    ‖((2 * p - 1) - (2 * q - 1)) ω‖ ≤ 2 * δ := by
  have e : (2 * p - 1) - (2 * q - 1) = (p - q) + (p - q) := by rw [two_mul, two_mul]; abel
  rw [e, ContinuousLinearMap.add_apply]
  have := norm_add_le ((p - q) ω) ((p - q) ω)
  linarith

lemma refl_est' {p q : H →L[ℂ] H} {ω : H} {δ : ℝ} (hpq : ‖(p - q) ω‖ ≤ δ) :
    ‖((1 - 2 * p) - (1 - 2 * q)) ω‖ ≤ 2 * δ := by
  have e : (1 - 2 * p) - (1 - 2 * q) = (q - p) + (q - p) := by rw [two_mul, two_mul]; abel
  rw [e, ContinuousLinearMap.add_apply]
  have := norm_add_le ((q - p) ω) ((q - p) ω)
  rw [nsr] at hpq
  linarith

lemma algD2 (e e' N1 N2 M1 M2 : H →L[ℂ] H) (h1 : N1 = 1 - M1) (h2 : N2 = 1 - M2) :
    (e + e') * ((1 - 2 * N1) - (1 - 2 * N2)) =
      (e * M1 + e * M1) - (e * M2 + e * M2) + (e' * N2 + e' * N2) - (e' * N1 + e' * N1) := by
  have a1 : e * N1 = e - e * M1 := by rw [h1, mul_sub, mul_one]
  have a2 : e * N2 = e - e * M2 := by rw [h2, mul_sub, mul_one]
  simp only [two_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, a1, a2]
  abel

lemma algD3 (e e' N1 N2 M1 M2 : H →L[ℂ] H) (h1 : N1 = 1 - M1) (h2 : N2 = 1 - M2) :
    (e + e') * ((1 - 2 * N1) + (1 - 2 * N2)) =
      (e * M2 + e * M2) - (e * N1 + e * N1) + (e' * M1 + e' * M1) - (e' * N2 + e' * N2) := by
  have a1 : e * N2 = e - e * M2 := by rw [h2, mul_sub, mul_one]
  have a2 : e' * N1 = e' - e' * M1 := by rw [h1, mul_sub, mul_one]
  simp only [two_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, a1, a2]
  abel

lemma n4v (a b c d : H) :
    ‖(a + a) - (b + b) + (c + c) - (d + d)‖ ≤ 2 * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) := by
  have h1 := norm_sub_le ((a + a) - (b + b) + (c + c)) (d + d)
  have h2 := norm_add_le ((a + a) - (b + b)) (c + c)
  have h3 := norm_sub_le (a + a) (b + b)
  have := norm_add_le a a
  have := norm_add_le b b
  have := norm_add_le c c
  have := norm_add_le d d
  linarith

lemma dq_est (ω : H) (δ : ℝ) (D QQ Q q : H →L[ℂ] H) (hQQ : QQ * Q = Q)
    (hD : ∀ v, ‖D v‖ ≤ 2 * ‖v‖) (cQQ : Ctr QQ) (cq : Ctr q) (hcomm : (D * QQ) * q = q * (D * QQ))
    (hDQQ : ‖D (QQ ω)‖ ≤ 10 * δ) (hQq : ‖(Q - q) ω‖ ≤ 2 * δ) : ‖D (Q ω)‖ ≤ 14 * δ := by
  have e : D (Q ω) = (D * QQ) (Q ω) := by
    rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (f := QQ), hQQ]
  rw [e]
  have := transfer (E := D * QQ) (C := Q) (c := q) (M := 2)
    (fun v => by
      have a := hD (QQ v); have b := cQQ v
      simp only [ContinuousLinearMap.mul_apply]; linarith) cq hcomm ω
  have h2 : ‖(D * QQ) ω‖ ≤ 10 * δ := hDQQ
  linarith

lemma swap2 (ω : H) (δ : ℝ) (G Q Q' g : H →L[ℂ] H)
    (SA SB : Subalgebra ℂ (H →L[ℂ] H)) (hS : ∀ X ∈ SB, ∀ y ∈ SA, X * y = y * X)
    (mG : G ∈ SB) (mQ : Q ∈ SB) (mQ' : Q' ∈ SB) (mg : g ∈ SA)
    (hG : IsRefl G) (hQ : IsProj Q) (hQ' : IsProj Q') (hQQ' : Q * Q' = 0) (hQ'Q : Q' * Q = 0)
    (cg : Ctr g)
    (hc : ‖((Q + Q') * G - G * (Q + Q')) ω‖ ≤ 6 * δ)
    (hcQ : ‖((Q + Q') * G - G * (Q + Q')) (Q ω)‖ ≤ 10 * δ)
    (hcQ' : ‖((Q + Q') * G - G * (Q + Q')) (Q' ω)‖ ≤ 10 * δ)
    (hQGQ : ‖(Q * G * Q) ω‖ ≤ 41 * δ) (hQ'GQ' : ‖(Q' * G * Q') ω‖ ≤ 41 * δ)
    (hGg : ‖(G - g) ω‖ ≤ 2 * δ) :
    ‖(G * Q' * G - Q) ω‖ ≤ 153 * δ ∧ ‖(G * Q * G - Q') ω‖ ≤ 153 * δ := by
  refine ⟨swap ω δ G Q Q' g SA SB hS mG mQ mQ' mg hG hQ hQ' hQQ' hQ'Q cg hc hcQ hcQ' hQGQ hQ'GQ'
    hGg, swap ω δ G Q' Q g SA SB hS mG mQ' mQ mg hG hQ' hQ hQ'Q hQQ' cg ?_ ?_ ?_ hQ'GQ' hQGQ hGg⟩
  · rwa [add_comm]
  · rwa [add_comm]
  · rwa [add_comm]

lemma compose (ω : H) (δ : ℝ) (F G X Y Z f : H →L[ℂ] H) (hF : IsRefl F) (cW : ∀ v, ‖(G * X * G - Y) v‖ ≤ 2 * ‖v‖)
    (cf : Ctr f) (hcomm : (G * X * G - Y) * f = f * (G * X * G - Y))
    (hFf : ‖(F - f) ω‖ ≤ 2 * δ)
    (hY : ‖(G * X * G - Y) ω‖ ≤ 153 * δ) (hZ : ‖(F * Y * F - Z) ω‖ ≤ 153 * δ) :
    ‖(F * G * X * G * F - Z) ω‖ ≤ 800 * δ := by
  have e : (F * G * X * G * F - Z) ω = F ((G * X * G - Y) (F ω)) + (F * Y * F - Z) ω := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, map_sub]
    abel
  rw [e]
  have a := norm_add_le (F ((G * X * G - Y) (F ω))) ((F * Y * F - Z) ω)
  have b := hF.ctr ((G * X * G - Y) (F ω))
  have c := transfer (E := G * X * G - Y) (C := F) (c := f) (M := 2) cW cf hcomm ω
  have d := norm_nonneg ((F - f) ω)
  linarith

section est
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

lemma B_mem (h : Ctx A B Ω δ) (y : Fin 3) (b : Fin 5) : B y b ∈ SB A := by
  refine (Subalgebra.mem_centralizer_iff ℂ).mpr ?_
  rintro _ ⟨p, rfl⟩; exact h.hc _ _ _ _


lemma coarse2 (h : Ctx A B Ω δ) (x : Fin 4) (y : Fin 3) (a a' b b' : Fin 5) (ha : a ≠ a')
    (hb : b ≠ b')
    (hl : ∀ s t : Fin 5, (s ∈ ({a, a'} : Finset (Fin 5)) ↔ t ∉ ({b, b'} : Finset (Fin 5))) →
      loseTab x y s t = true) :
    ‖((B y b + B y b') - (A x a + A x a')) Ω‖ ≤ δ := by
  have := coarse A B h.hA h.hB h.hAs h.hBs h.hc Ω δ h.hδ h.hloss x y {a, a'} {b, b'} hl
  rw [Finset.sum_pair ha, Finset.sum_pair hb] at this
  rwa [nsr]

lemma coarse3 (h : Ctx A B Ω δ) (x : Fin 4) (y : Fin 3) (a a' a'' b b' b'' : Fin 5)
    (ha1 : a ≠ a') (ha2 : a ≠ a'') (ha3 : a' ≠ a'') (hb1 : b ≠ b') (hb2 : b ≠ b'') (hb3 : b' ≠ b'')
    (hl : ∀ s t : Fin 5, (s ∈ ({a, a', a''} : Finset (Fin 5)) ↔
      t ∉ ({b, b', b''} : Finset (Fin 5))) → loseTab x y s t = true) :
    ‖((B y b + B y b' + B y b'') - (A x a + A x a' + A x a'')) Ω‖ ≤ δ := by
  have := coarse A B h.hA h.hB h.hAs h.hBs h.hc Ω δ h.hδ h.hloss x y {a, a', a''} {b, b', b''} hl
  rw [Finset.sum_insert (by simp [ha1, ha2]), Finset.sum_pair ha3,
    Finset.sum_insert (by simp [hb1, hb2]), Finset.sum_pair hb3, ← add_assoc, ← add_assoc] at this
  rwa [nsr]

lemma rect12 (h : Ctx A B Ω δ) (x : Fin 4) (y : Fin 3) (a b b' : Fin 5) (hb : b ≠ b')
    (hl : loseTab x y a b = true ∧ loseTab x y a b' = true) :
    ‖(A x a * (B y b + B y b')) Ω‖ ≤ δ := by
  have := rect A B h.hA h.hB h.hAs h.hBs h.hc Ω δ h.hδ h.hloss x y {a} {b, b'}
    (by
      intro s hs t ht
      simp only [Finset.mem_singleton, Finset.mem_insert] at hs ht
      subst hs
      rcases ht with rfl | rfl
      exacts [hl.1, hl.2])
  rwa [Finset.sum_singleton, Finset.sum_pair hb] at this

lemma rect13 (h : Ctx A B Ω δ) (x : Fin 4) (y : Fin 3) (a b b' b'' : Fin 5) (hb1 : b ≠ b')
    (hb2 : b ≠ b'') (hb3 : b' ≠ b'')
    (hl : loseTab x y a b = true ∧ loseTab x y a b' = true ∧ loseTab x y a b'' = true) :
    ‖(A x a * (B y b + B y b' + B y b'')) Ω‖ ≤ δ := by
  have := rect A B h.hA h.hB h.hAs h.hBs h.hc Ω δ h.hδ h.hloss x y {a} {b, b', b''}
    (by
      intro s hs t ht
      simp only [Finset.mem_singleton, Finset.mem_insert] at hs ht
      subst hs
      rcases ht with rfl | rfl | rfl
      exacts [hl.1, hl.2.1, hl.2.2])
  rwa [Finset.sum_singleton, Finset.sum_insert (by simp [hb1, hb2]), Finset.sum_pair hb3,
    ← add_assoc] at this

end est

lemma comQ (ω : H) (δ : ℝ) (E Q q : H →L[ℂ] H) (hE : ∀ v, ‖E v‖ ≤ 2 * ‖v‖) (cq : Ctr q)
    (hcomm : E * q = q * E) (hEω : ‖E ω‖ ≤ 6 * δ) (hQq : ‖(Q - q) ω‖ ≤ 2 * δ) :
    ‖E (Q ω)‖ ≤ 10 * δ := by
  have := transfer (E := E) (C := Q) (c := q) (M := 2) hE cq hcomm ω
  linarith

lemma sgn_pp (X Y : H →L[ℂ] H) : X + ((1 : ℂ) * 1) • Y = X + Y := by simp
lemma sgn_pm (X Y : H →L[ℂ] H) : X + ((1 : ℂ) * -1) • Y = X - Y := by simp [sub_eq_add_neg]
lemma sgn_mp (X Y : H →L[ℂ] H) : X + ((-1 : ℂ) * 1) • Y = X - Y := by simp [sub_eq_add_neg]
lemma sgn_mm (X Y : H →L[ℂ] H) : X + ((-1 : ℂ) * -1) • Y = X + Y := by simp

section est2
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}



lemma pAx2 (h : Ctx A B Ω δ) (x : Fin 4) {a b : Fin 5} (hab : a ≠ b) : IsProj (A x a + A x b) :=
  proj2 (A x) (h.hA x) (h.hAs x) hab
lemma pAx3 (h : Ctx A B Ω δ) (x : Fin 4) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsProj (A x a + A x b + A x c) := proj3 (A x) (h.hA x) (h.hAs x) hab hac hbc
lemma pBy2 (h : Ctx A B Ω δ) (y : Fin 3) {a b : Fin 5} (hab : a ≠ b) : IsProj (B y a + B y b) :=
  proj2 (B y) (h.hB y) (h.hBs y) hab
lemma pBy3 (h : Ctx A B Ω δ) (y : Fin 3) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsProj (B y a + B y b + B y c) := proj3 (B y) (h.hB y) (h.hBs y) hab hac hbc

lemma rf (h : Ctx A B Ω δ) : IsRefl (2 * (A 0 1 + A 0 2) - 1) := (pAx2 h 0 (by decide)).refl
lemma rg (h : Ctx A B Ω δ) : IsRefl (2 * (A 1 0 + A 1 2 + A 1 3) - 1) := (pAx3 h 1 (by decide) (by decide) (by decide)).refl
lemma rjA (h : Ctx A B Ω δ) : IsRefl (2 * (A 0 0 + A 0 1) - 1) := (pAx2 h 0 (by decide)).refl
lemma rkA (h : Ctx A B Ω δ) : IsRefl (2 * (A 1 1 + A 1 2) - 1) := (pAx2 h 1 (by decide)).refl
lemma rF (h : Ctx A B Ω δ) : IsRefl (2 * (B 1 0 + B 1 1) - 1) := (pBy2 h 1 (by decide)).refl
lemma rG (h : Ctx A B Ω δ) : IsRefl (2 * (B 1 0 + B 1 2 + B 1 3) - 1) := (pBy3 h 1 (by decide) (by decide) (by decide)).refl
lemma rFh (h : Ctx A B Ω δ) : IsRefl (1 - 2 * (B 2 0 + B 2 4)) := (pBy2 h 2 (by decide)).refl'
lemma rGh (h : Ctx A B Ω δ) : IsRefl (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) := (pBy3 h 2 (by decide) (by decide) (by decide)).refl'
lemma rJ (h : Ctx A B Ω δ) : IsRefl (2 * (B 0 0 + B 0 1) - 1) := (pBy2 h 0 (by decide)).refl
lemma rK (h : Ctx A B Ω δ) : IsRefl (2 * (B 0 0 + B 0 2) - 1) := (pBy2 h 0 (by decide)).refl

lemma fh_eq (h : Ctx A B Ω δ) : (2 * (A 0 1 + A 0 2) - 1) * (2 * (A 0 0 + A 0 1) - 1) = 1 - 2 * (A 0 0 + A 0 2) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma fh_eq' (h : Ctx A B Ω δ) : (2 * (A 0 0 + A 0 1) - 1) * (2 * (A 0 1 + A 0 2) - 1) = 1 - 2 * (A 0 0 + A 0 2) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma gh_eq (h : Ctx A B Ω δ) : (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 1 1 + A 1 2) - 1) = 1 - 2 * (A 1 0 + A 1 1 + A 1 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma gh_eq' (h : Ctx A B Ω δ) : (2 * (A 1 1 + A 1 2) - 1) * (2 * (A 1 0 + A 1 2 + A 1 3) - 1) = 1 - 2 * (A 1 0 + A 1 1 + A 1 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma FG_eq (h : Ctx A B Ω δ) : (2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) = 1 - 2 * (B 1 1 + B 1 2 + B 1 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma GF_eq (h : Ctx A B Ω δ) : (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) = 1 - 2 * (B 1 1 + B 1 2 + B 1 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma FhGh_eq (h : Ctx A B Ω δ) : (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) = 1 - 2 * (B 2 0 + B 2 2 + B 2 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma GhFh_eq (h : Ctx A B Ω δ) : (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) * (1 - 2 * (B 2 0 + B 2 4)) = 1 - 2 * (B 2 0 + B 2 2 + B 2 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma Uf (h : Ctx A B Ω δ) : (A 0 0 + A 0 1) * (2 * (A 0 1 + A 0 2) - 1) = (2 * (A 0 1 + A 0 2) - 1) * (A 0 0 + A 0 1) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma Wf (h : Ctx A B Ω δ) : (A 0 2 + A 0 3) * (2 * (A 0 1 + A 0 2) - 1) = (2 * (A 0 1 + A 0 2) - 1) * (A 0 2 + A 0 3) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma Vg (h : Ctx A B Ω δ) : (A 1 1 + A 1 2) * (2 * (A 1 0 + A 1 2 + A 1 3) - 1) = (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (A 1 1 + A 1 2) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
lemma Tg (h : Ctx A B Ω δ) : (A 1 3 + A 1 4) * (2 * (A 1 0 + A 1 2 + A 1 3) - 1) = (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (A 1 3 + A 1 4) := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)

lemma eU (h : Ctx A B Ω δ) : ‖((B 0 0 + B 0 1) - (A 0 0 + A 0 1)) Ω‖ ≤ δ :=
  coarse2 h 0 0 0 1 0 1 (by decide) (by decide) (by decide)
lemma eW (h : Ctx A B Ω δ) : ‖((B 0 2 + B 0 3) - (A 0 2 + A 0 3)) Ω‖ ≤ δ :=
  coarse2 h 0 0 2 3 2 3 (by decide) (by decide) (by decide)
lemma eV (h : Ctx A B Ω δ) : ‖((B 0 0 + B 0 2) - (A 1 1 + A 1 2)) Ω‖ ≤ δ :=
  coarse2 h 1 0 1 2 0 2 (by decide) (by decide) (by decide)
lemma eT (h : Ctx A B Ω δ) : ‖((B 0 1 + B 0 3) - (A 1 3 + A 1 4)) Ω‖ ≤ δ :=
  coarse2 h 1 0 3 4 1 3 (by decide) (by decide) (by decide)
lemma eF (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) - (2 * (A 0 1 + A 0 2) - 1)) Ω‖ ≤ 2 * δ :=
  refl_est (coarse2 h 0 1 1 2 0 1 (by decide) (by decide) (by decide))
lemma eG (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω‖ ≤ 2 * δ :=
  refl_est (coarse3 h 1 1 0 2 3 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide))
lemma eFh (h : Ctx A B Ω δ) : ‖((1 - 2 * (B 2 0 + B 2 4)) - (2 * (A 0 1 + A 0 2) - 1) * (2 * (A 0 0 + A 0 1) - 1)) Ω‖ ≤ 2 * δ := by
  rw [fh_eq h]
  exact refl_est' (coarse2 h 0 2 0 2 0 4 (by decide) (by decide) (by decide))
lemma eGh (h : Ctx A B Ω δ) : ‖((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 1 1 + A 1 2) - 1)) Ω‖ ≤ 2 * δ := by
  rw [gh_eq h]
  exact refl_est' (coarse3 h 1 2 0 1 3 2 3 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
lemma eJ (h : Ctx A B Ω δ) : ‖((2 * (B 0 0 + B 0 1) - 1) - (2 * (A 0 0 + A 0 1) - 1)) Ω‖ ≤ 2 * δ := refl_est (eU h)
lemma eK (h : Ctx A B Ω δ) : ‖((2 * (B 0 0 + B 0 2) - 1) - (2 * (A 1 1 + A 1 2) - 1)) Ω‖ ≤ 2 * δ := refl_est (eV h)
lemma eE2 (h : Ctx A B Ω δ) : ‖((B 0 1 + B 0 2) - (A 2 0 + A 2 1)) Ω‖ ≤ δ :=
  coarse2 h 2 0 0 1 1 2 (by decide) (by decide) (by decide)
lemma eE3 (h : Ctx A B Ω δ) : ‖((B 0 0 + B 0 3) - (A 3 0 + A 3 1)) Ω‖ ≤ δ :=
  coarse2 h 3 0 0 1 0 3 (by decide) (by decide) (by decide)

lemma cU (h : Ctx A B Ω δ) : Ctr (A 0 0 + A 0 1) := (pAx2 h 0 (by decide)).ctr
lemma cW (h : Ctx A B Ω δ) : Ctr (A 0 2 + A 0 3) := (pAx2 h 0 (by decide)).ctr
lemma cV (h : Ctx A B Ω δ) : Ctr (A 1 1 + A 1 2) := (pAx2 h 1 (by decide)).ctr
lemma cT (h : Ctx A B Ω δ) : Ctr (A 1 3 + A 1 4) := (pAx2 h 1 (by decide)).ctr
lemma cbP (h : Ctx A B Ω δ) : Ctr (B 0 0 + B 0 1) := (pBy2 h 0 (by decide)).ctr
lemma cbW (h : Ctx A B Ω δ) : Ctr (B 0 2 + B 0 3) := (pBy2 h 0 (by decide)).ctr
lemma cbV (h : Ctx A B Ω δ) : Ctr (B 0 0 + B 0 2) := (pBy2 h 0 (by decide)).ctr
lemma cbT (h : Ctx A B Ω δ) : Ctr (B 0 1 + B 0 3) := (pBy2 h 0 (by decide)).ctr

lemma dFh (h : Ctx A B Ω δ) : ‖((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) Ω‖ ≤ 6 * δ := by
  have a := prod_est (X := (2 * (B 0 0 + B 0 1) - 1)) (Y := (2 * (B 1 0 + B 1 1) - 1)) (x := (2 * (A 0 0 + A 0 1) - 1)) (y := (2 * (A 0 1 + A 0 2) - 1)) (rJ h).ctr (rf h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  have e : ((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) Ω = ((1 - 2 * (B 2 0 + B 2 4)) - (2 * (A 0 1 + A 0 2) - 1) * (2 * (A 0 0 + A 0 1) - 1)) Ω - ((2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (A 0 1 + A 0 2) - 1) * (2 * (A 0 0 + A 0 1) - 1)) Ω := by
    simp only [ContinuousLinearMap.sub_apply]; abel
  rw [e]
  have := norm_sub_le (((1 - 2 * (B 2 0 + B 2 4)) - (2 * (A 0 1 + A 0 2) - 1) * (2 * (A 0 0 + A 0 1) - 1)) Ω) (((2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (A 0 1 + A 0 2) - 1) * (2 * (A 0 0 + A 0 1) - 1)) Ω)
  linarith [eFh h, eF h, eJ h]

lemma dGh (h : Ctx A B Ω δ) : ‖((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) Ω‖ ≤ 6 * δ := by
  have a := prod_est (X := (2 * (B 0 0 + B 0 2) - 1)) (Y := (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (x := (2 * (A 1 1 + A 1 2) - 1)) (y := (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) (rK h).ctr (rg h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  have e : ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) Ω = ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 1 1 + A 1 2) - 1)) Ω - ((2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 1 1 + A 1 2) - 1)) Ω := by
    simp only [ContinuousLinearMap.sub_apply]; abel
  rw [e]
  have := norm_sub_le (((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 1 1 + A 1 2) - 1)) Ω) (((2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 1 1 + A 1 2) - 1)) Ω)
  linarith [eGh h, eG h, eK h]

lemma dJF (h : Ctx A B Ω δ) : ‖((2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (B 1 0 + B 1 1) - 1) * (2 * (B 0 0 + B 0 1) - 1)) Ω‖ ≤ 8 * δ := by
  have := comm_est (X := (2 * (B 0 0 + B 0 1) - 1)) (Y := (2 * (B 1 0 + B 1 1) - 1)) (x := (2 * (A 0 0 + A 0 1) - 1)) (y := (2 * (A 0 1 + A 0 2) - 1)) (rJ h).ctr (rF h).ctr (rjA h).ctr
    (rf h).ctr (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)))
    (by rw [fh_eq' h, fh_eq h]) Ω
  linarith [eJ h, eF h]

lemma dKG (h : Ctx A B Ω δ) : ‖((2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 0 0 + B 0 2) - 1)) Ω‖ ≤ 8 * δ := by
  have := comm_est (X := (2 * (B 0 0 + B 0 2) - 1)) (Y := (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (x := (2 * (A 1 1 + A 1 2) - 1)) (y := (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) (rK h).ctr (rG h).ctr (rkA h).ctr
    (rg h).ctr (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)))
    (by rw [gh_eq' h, gh_eq h]) Ω
  linarith [eK h, eG h]

lemma hN1 (h : Ctx A B Ω δ) : B 1 1 + B 1 2 + B 1 3 = 1 - (B 1 0 + B 1 4) := by
  rw [← h.hBs 1, Fin.sum_univ_five]; abel
lemma hN2 (h : Ctx A B Ω δ) : B 2 0 + B 2 2 + B 2 3 = 1 - (B 2 1 + B 2 4) := by
  rw [← h.hBs 2, Fin.sum_univ_five]; abel

lemma ED2 (h : Ctx A B Ω δ) : ‖((A 2 0 + A 2 1) * ((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4)))) Ω‖ ≤ 8 * δ := by
  rw [FG_eq h, FhGh_eq h, algD2 _ _ _ _ _ _ (hN1 h) (hN2 h)]
  have := n4v ((A 2 0 * (B 1 0 + B 1 4)) Ω) ((A 2 0 * (B 2 1 + B 2 4)) Ω)
    ((A 2 1 * (B 2 0 + B 2 2 + B 2 3)) Ω) ((A 2 1 * (B 1 1 + B 1 2 + B 1 3)) Ω)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
  linarith [rect12 h 2 1 0 0 4 (by decide) (by decide), rect12 h 2 2 0 1 4 (by decide) (by decide),
    rect13 h 2 2 1 0 2 3 (by decide) (by decide) (by decide) (by decide),
    rect13 h 2 1 1 1 2 3 (by decide) (by decide) (by decide) (by decide)]

lemma ED3 (h : Ctx A B Ω δ) : ‖((A 3 0 + A 3 1) * ((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4)))) Ω‖ ≤ 8 * δ := by
  rw [FG_eq h, FhGh_eq h, algD3 _ _ _ _ _ _ (hN1 h) (hN2 h)]
  have := n4v ((A 3 0 * (B 2 1 + B 2 4)) Ω) ((A 3 0 * (B 1 1 + B 1 2 + B 1 3)) Ω)
    ((A 3 1 * (B 1 0 + B 1 4)) Ω) ((A 3 1 * (B 2 0 + B 2 2 + B 2 3)) Ω)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
  linarith [rect12 h 3 2 0 1 4 (by decide) (by decide), rect12 h 3 1 1 0 4 (by decide) (by decide),
    rect13 h 3 1 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
    rect13 h 3 2 1 0 2 3 (by decide) (by decide) (by decide) (by decide)]

lemma bdDm (h : Ctx A B Ω δ) : ∀ v, ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) v‖ ≤ 2 * ‖v‖ :=
  bd2_sub ((rF h).ctr.mul (rG h).ctr) ((rFh h).ctr.mul (rGh h).ctr)
lemma bdDp (h : Ctx A B Ω δ) : ∀ v, ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) v‖ ≤ 2 * ‖v‖ :=
  bd2_add ((rF h).ctr.mul (rG h).ctr) ((rFh h).ctr.mul (rGh h).ctr)

lemma D2Q (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) ((B 0 1 + B 0 2) Ω)‖ ≤ 10 * δ := by
  have := transfer' (E := (2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) (C := B 0 1 + B 0 2) (c := A 2 0 + A 2 1) (M := 2)
    (bdDm h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  have h2 : ‖(A 2 0 + A 2 1) (((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) Ω)‖ ≤ 8 * δ := ED2 h
  linarith [eE2 h]

lemma D3Q (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) ((B 0 0 + B 0 3) Ω)‖ ≤ 10 * δ := by
  have := transfer' (E := (2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) (C := B 0 0 + B 0 3) (c := A 3 0 + A 3 1) (M := 2)
    (bdDp h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  have h2 : ‖(A 3 0 + A 3 1) (((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) Ω)‖ ≤ 8 * δ := ED3 h
  linarith [eE3 h]

lemma eQ0 (h : Ctx A B Ω δ) : ‖(B 0 0 - (A 0 0 + A 0 1) * (A 1 1 + A 1 2)) Ω‖ ≤ 2 * δ := by
  have e : (B 0 0 + B 0 2) * (B 0 0 + B 0 1) = B 0 0 := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
  have := prod_est (X := (B 0 0 + B 0 2)) (Y := (B 0 0 + B 0 1)) (x := (A 1 1 + A 1 2)) (y := (A 0 0 + A 0 1)) (cbV h) (cU h)
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  rw [e] at this
  linarith [eU h, eV h]
lemma eQ1 (h : Ctx A B Ω δ) : ‖(B 0 1 - (A 0 0 + A 0 1) * (A 1 3 + A 1 4)) Ω‖ ≤ 2 * δ := by
  have e : (B 0 1 + B 0 3) * (B 0 0 + B 0 1) = B 0 1 := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
  have := prod_est (X := (B 0 1 + B 0 3)) (Y := (B 0 0 + B 0 1)) (x := (A 1 3 + A 1 4)) (y := (A 0 0 + A 0 1)) (cbT h) (cU h)
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  rw [e] at this
  linarith [eU h, eT h]
lemma eQ2 (h : Ctx A B Ω δ) : ‖(B 0 2 - (A 0 2 + A 0 3) * (A 1 1 + A 1 2)) Ω‖ ≤ 2 * δ := by
  have e : (B 0 0 + B 0 2) * (B 0 2 + B 0 3) = B 0 2 := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
  have := prod_est (X := (B 0 0 + B 0 2)) (Y := (B 0 2 + B 0 3)) (x := (A 1 1 + A 1 2)) (y := (A 0 2 + A 0 3)) (cbV h) (cW h)
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  rw [e] at this
  linarith [eW h, eV h]
lemma eQ3 (h : Ctx A B Ω δ) : ‖(B 0 3 - (A 0 2 + A 0 3) * (A 1 3 + A 1 4)) Ω‖ ≤ 2 * δ := by
  have e : (B 0 1 + B 0 3) * (B 0 2 + B 0 3) = B 0 3 := by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)
  have := prod_est (X := (B 0 1 + B 0 3)) (Y := (B 0 2 + B 0 3)) (x := (A 1 3 + A 1 4)) (y := (A 0 2 + A 0 3)) (cbT h) (cW h)
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) Ω
  rw [e] at this
  linarith [eW h, eT h]

lemma cq0 (h : Ctx A B Ω δ) : Ctr ((A 0 0 + A 0 1) * (A 1 1 + A 1 2)) := (cU h).mul (cV h)
lemma cq1 (h : Ctx A B Ω δ) : Ctr ((A 0 0 + A 0 1) * (A 1 3 + A 1 4)) := (cU h).mul (cT h)
lemma cq2 (h : Ctx A B Ω δ) : Ctr ((A 0 2 + A 0 3) * (A 1 1 + A 1 2)) := (cW h).mul (cV h)
lemma cq3 (h : Ctx A B Ω δ) : Ctr ((A 0 2 + A 0 3) * (A 1 3 + A 1 4)) := (cW h).mul (cT h)

lemma DQ0 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) (B 0 0 Ω)‖ ≤ 14 * δ :=
  dq_est Ω δ _ (B 0 0 + B 0 3) (B 0 0) ((A 0 0 + A 0 1) * (A 1 1 + A 1 2)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (bdDp h) (pBy2 h 0 (by decide)).ctr
    (cq0 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (D3Q h) (eQ0 h)
lemma DQ3 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) (B 0 3 Ω)‖ ≤ 14 * δ :=
  dq_est Ω δ _ (B 0 0 + B 0 3) (B 0 3) ((A 0 2 + A 0 3) * (A 1 3 + A 1 4)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (bdDp h) (pBy2 h 0 (by decide)).ctr
    (cq3 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (D3Q h) (eQ3 h)
lemma DQ1 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) (B 0 1 Ω)‖ ≤ 14 * δ :=
  dq_est Ω δ _ (B 0 1 + B 0 2) (B 0 1) ((A 0 0 + A 0 1) * (A 1 3 + A 1 4)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (bdDm h) (pBy2 h 0 (by decide)).ctr
    (cq1 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (D2Q h) (eQ1 h)
lemma DQ2 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) (B 0 2 Ω)‖ ≤ 14 * δ :=
  dq_est Ω δ _ (B 0 1 + B 0 2) (B 0 2) ((A 0 2 + A 0 3) * (A 1 1 + A 1 2)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (bdDm h) (pBy2 h 0 (by decide)).ctr
    (cq2 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (D2Q h) (eQ2 h)

lemma anti_G (h : Ctx A B Ω δ) (Q q : H →L[ℂ] H) (j k : ℂ) (mQ : Q ∈ SB A) (mq : q ∈ SA A)
    (hQ : IsProj Q) (cq : Ctr q) (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1)
    (hQJ : Q * (2 * (B 0 0 + B 0 1) - 1) = j • Q) (hKQ : (2 * (B 0 0 + B 0 2) - 1) * Q = k • Q)
    (h1 : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (j * k) • ((1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4)))) (Q Ω)‖ ≤ 14 * δ) (hQq : ‖(Q - q) Ω‖ ≤ 2 * δ) :
    ‖(Q * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * Q) Ω‖ ≤ 41 * δ :=
  core Ω δ (2 * (B 1 0 + B 1 1) - 1) (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (1 - 2 * (B 2 0 + B 2 4)) (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) (2 * (B 0 0 + B 0 1) - 1) (2 * (B 0 0 + B 0 2) - 1) Q (2 * (A 1 0 + A 1 2 + A 1 3) - 1) (2 * (A 1 1 + A 1 2) - 1) q j k (SA A) (SB A) (hSAB A) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))
    (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) mQ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) mq (rF h) (rG h) (rFh h) (rGh h) (rJ h)
    (rK h) hQ (rg h).ctr (rkA h).ctr cq hj hk hQJ hKQ h1 (dGh h) (dFh h) (dJF h) (dKG h) hQq (eG h)
    (eK h)

lemma anti_F (h : Ctx A B Ω δ) (Q q : H →L[ℂ] H) (j k : ℂ) (mQ : Q ∈ SB A) (mq : q ∈ SA A)
    (hQ : IsProj Q) (cq : Ctr q) (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1)
    (hQK : Q * (2 * (B 0 0 + B 0 2) - 1) = k • Q) (hJQ : (2 * (B 0 0 + B 0 1) - 1) * Q = j • Q)
    (h1 : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) + (j * k) • ((1 - 2 * (B 2 0 + B 2 4)) * (1 - 2 * (B 2 2 + B 2 3 + B 2 4)))) (Q Ω)‖ ≤ 14 * δ) (hQq : ‖(Q - q) Ω‖ ≤ 2 * δ) :
    ‖(Q * (2 * (B 1 0 + B 1 1) - 1) * Q) Ω‖ ≤ 41 * δ :=
  core Ω δ (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (2 * (B 1 0 + B 1 1) - 1) (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) (1 - 2 * (B 2 0 + B 2 4)) (2 * (B 0 0 + B 0 2) - 1) (2 * (B 0 0 + B 0 1) - 1) Q (2 * (A 0 1 + A 0 2) - 1) (2 * (A 0 0 + A 0 1) - 1) q k j (SA A) (SB A) (hSAB A) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))
    (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) mQ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) mq (rG h) (rF h) (rGh h) (rFh h) (rK h)
    (rJ h) hQ (rf h).ctr (rjA h).ctr cq hk hj hQK hJQ
    (by rw [GF_eq h, ← FG_eq h, GhFh_eq h, ← FhGh_eq h, mul_comm k j]; exact h1)
    (dFh h) (dGh h) (dKG h) (dJF h) hQq (eF h) (eJ h)

lemma aG0 (h : Ctx A B Ω δ) : ‖(B 0 0 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0) Ω‖ ≤ 41 * δ :=
  anti_G h (B 0 0) ((A 0 0 + A 0 1) * (A 1 1 + A 1 2)) 1 1 (B_mem h 0 0) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 0) (cq0 h) (Or.inl rfl) (Or.inl rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_pp]; exact DQ0 h) (eQ0 h)
lemma aF0 (h : Ctx A B Ω δ) : ‖(B 0 0 * (2 * (B 1 0 + B 1 1) - 1) * B 0 0) Ω‖ ≤ 41 * δ :=
  anti_F h (B 0 0) ((A 0 0 + A 0 1) * (A 1 1 + A 1 2)) 1 1 (B_mem h 0 0) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 0) (cq0 h) (Or.inl rfl) (Or.inl rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_pp]; exact DQ0 h) (eQ0 h)
lemma aG1 (h : Ctx A B Ω δ) : ‖(B 0 1 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 1) Ω‖ ≤ 41 * δ :=
  anti_G h (B 0 1) ((A 0 0 + A 0 1) * (A 1 3 + A 1 4)) 1 (-1) (B_mem h 0 1) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 1) (cq1 h) (Or.inl rfl) (Or.inr rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_pm]; exact DQ1 h) (eQ1 h)
lemma aF1 (h : Ctx A B Ω δ) : ‖(B 0 1 * (2 * (B 1 0 + B 1 1) - 1) * B 0 1) Ω‖ ≤ 41 * δ :=
  anti_F h (B 0 1) ((A 0 0 + A 0 1) * (A 1 3 + A 1 4)) 1 (-1) (B_mem h 0 1) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 1) (cq1 h) (Or.inl rfl) (Or.inr rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_pm]; exact DQ1 h) (eQ1 h)
lemma aG2 (h : Ctx A B Ω δ) : ‖(B 0 2 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2) Ω‖ ≤ 41 * δ :=
  anti_G h (B 0 2) ((A 0 2 + A 0 3) * (A 1 1 + A 1 2)) (-1) 1 (B_mem h 0 2) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 2) (cq2 h) (Or.inr rfl) (Or.inl rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_mp]; exact DQ2 h) (eQ2 h)
lemma aF2 (h : Ctx A B Ω δ) : ‖(B 0 2 * (2 * (B 1 0 + B 1 1) - 1) * B 0 2) Ω‖ ≤ 41 * δ :=
  anti_F h (B 0 2) ((A 0 2 + A 0 3) * (A 1 1 + A 1 2)) (-1) 1 (B_mem h 0 2) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 2) (cq2 h) (Or.inr rfl) (Or.inl rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_mp]; exact DQ2 h) (eQ2 h)
lemma aG3 (h : Ctx A B Ω δ) : ‖(B 0 3 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 3) Ω‖ ≤ 41 * δ :=
  anti_G h (B 0 3) ((A 0 2 + A 0 3) * (A 1 3 + A 1 4)) (-1) (-1) (B_mem h 0 3) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 3) (cq3 h) (Or.inr rfl) (Or.inr rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_mm]; exact DQ3 h) (eQ3 h)
lemma aF3 (h : Ctx A B Ω δ) : ‖(B 0 3 * (2 * (B 1 0 + B 1 1) - 1) * B 0 3) Ω‖ ≤ 41 * δ :=
  anti_F h (B 0 3) ((A 0 2 + A 0 3) * (A 1 3 + A 1 4)) (-1) (-1) (B_mem h 0 3) (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (h.hB 0 3) (cq3 h) (Or.inr rfl) (Or.inr rfl)
    (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by rw [sgn_mm]; exact DQ3 h) (eQ3 h)
lemma cPF (h : Ctx A B Ω δ) : ‖((B 0 0 + B 0 1) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (B 1 0 + B 1 1) - 1) * (B 0 0 + B 0 1)) Ω‖ ≤ 6 * δ := by
  have := comm_est (X := (B 0 0 + B 0 1)) (Y := (2 * (B 1 0 + B 1 1) - 1)) (x := (A 0 0 + A 0 1)) (y := (2 * (A 0 1 + A 0 2) - 1)) (cbP h) (rF h).ctr (cU h)
    (rf h).ctr (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (Uf h) Ω
  linarith [eU h, eF h]
lemma bdPF (h : Ctx A B Ω δ) : ∀ v, ‖((B 0 0 + B 0 1) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (B 1 0 + B 1 1) - 1) * (B 0 0 + B 0 1)) v‖ ≤ 2 * ‖v‖ :=
  bd2_sub ((cbP h).mul (rF h).ctr) ((rF h).ctr.mul (cbP h))
lemma cWF (h : Ctx A B Ω δ) : ‖((B 0 2 + B 0 3) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (B 1 0 + B 1 1) - 1) * (B 0 2 + B 0 3)) Ω‖ ≤ 6 * δ := by
  have := comm_est (X := (B 0 2 + B 0 3)) (Y := (2 * (B 1 0 + B 1 1) - 1)) (x := (A 0 2 + A 0 3)) (y := (2 * (A 0 1 + A 0 2) - 1)) (cbW h) (rF h).ctr (cW h)
    (rf h).ctr (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (Wf h) Ω
  linarith [eW h, eF h]
lemma bdWF (h : Ctx A B Ω δ) : ∀ v, ‖((B 0 2 + B 0 3) * (2 * (B 1 0 + B 1 1) - 1) - (2 * (B 1 0 + B 1 1) - 1) * (B 0 2 + B 0 3)) v‖ ≤ 2 * ‖v‖ :=
  bd2_sub ((cbW h).mul (rF h).ctr) ((rF h).ctr.mul (cbW h))
lemma cVG (h : Ctx A B Ω δ) : ‖((B 0 0 + B 0 2) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (B 0 0 + B 0 2)) Ω‖ ≤ 6 * δ := by
  have := comm_est (X := (B 0 0 + B 0 2)) (Y := (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (x := (A 1 1 + A 1 2)) (y := (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) (cbV h) (rG h).ctr (cV h)
    (rg h).ctr (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (Vg h) Ω
  linarith [eV h, eG h]
lemma bdVG (h : Ctx A B Ω δ) : ∀ v, ‖((B 0 0 + B 0 2) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (B 0 0 + B 0 2)) v‖ ≤ 2 * ‖v‖ :=
  bd2_sub ((cbV h).mul (rG h).ctr) ((rG h).ctr.mul (cbV h))
lemma cTG (h : Ctx A B Ω δ) : ‖((B 0 1 + B 0 3) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (B 0 1 + B 0 3)) Ω‖ ≤ 6 * δ := by
  have := comm_est (X := (B 0 1 + B 0 3)) (Y := (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (x := (A 1 3 + A 1 4)) (y := (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) (cbT h) (rG h).ctr (cT h)
    (rg h).ctr (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (Tg h) Ω
  linarith [eT h, eG h]
lemma bdTG (h : Ctx A B Ω δ) : ∀ v, ‖((B 0 1 + B 0 3) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (B 0 1 + B 0 3)) v‖ ≤ 2 * ‖v‖ :=
  bd2_sub ((cbT h).mul (rG h).ctr) ((rG h).ctr.mul (cbT h))
lemma swPF (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * B 0 1 * (2 * (B 1 0 + B 1 1) - 1) - B 0 0) Ω‖ ≤ 153 * δ ∧
    ‖((2 * (B 1 0 + B 1 1) - 1) * B 0 0 * (2 * (B 1 0 + B 1 1) - 1) - B 0 1) Ω‖ ≤ 153 * δ :=
  swap2 Ω δ (2 * (B 1 0 + B 1 1) - 1) (B 0 0) (B 0 1) (2 * (A 0 1 + A 0 2) - 1) (SA A) (SB A) (hSAB A) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (B_mem h 0 0) (B_mem h 0 1)
    (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (rF h) (h.hB 0 0) (h.hB 0 1) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (rf h).ctr (cPF h)
    (comQ Ω δ _ (B 0 0) ((A 0 0 + A 0 1) * (A 1 1 + A 1 2)) (bdPF h) (cq0 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cPF h) (eQ0 h))
    (comQ Ω δ _ (B 0 1) ((A 0 0 + A 0 1) * (A 1 3 + A 1 4)) (bdPF h) (cq1 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cPF h) (eQ1 h))
    (aF0 h) (aF1 h) (eF h)
lemma swWF (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * B 0 3 * (2 * (B 1 0 + B 1 1) - 1) - B 0 2) Ω‖ ≤ 153 * δ ∧
    ‖((2 * (B 1 0 + B 1 1) - 1) * B 0 2 * (2 * (B 1 0 + B 1 1) - 1) - B 0 3) Ω‖ ≤ 153 * δ :=
  swap2 Ω δ (2 * (B 1 0 + B 1 1) - 1) (B 0 2) (B 0 3) (2 * (A 0 1 + A 0 2) - 1) (SA A) (SB A) (hSAB A) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (B_mem h 0 2) (B_mem h 0 3)
    (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (rF h) (h.hB 0 2) (h.hB 0 3) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (rf h).ctr (cWF h)
    (comQ Ω δ _ (B 0 2) ((A 0 2 + A 0 3) * (A 1 1 + A 1 2)) (bdWF h) (cq2 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cWF h) (eQ2 h))
    (comQ Ω δ _ (B 0 3) ((A 0 2 + A 0 3) * (A 1 3 + A 1 4)) (bdWF h) (cq3 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cWF h) (eQ3 h))
    (aF2 h) (aF3 h) (eF h)
lemma swVG (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω‖ ≤ 153 * δ ∧
    ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 2) Ω‖ ≤ 153 * δ :=
  swap2 Ω δ (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 0) (B 0 2) (2 * (A 1 0 + A 1 2 + A 1 3) - 1) (SA A) (SB A) (hSAB A) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (B_mem h 0 0) (B_mem h 0 2)
    (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (rG h) (h.hB 0 0) (h.hB 0 2) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (rg h).ctr (cVG h)
    (comQ Ω δ _ (B 0 0) ((A 0 0 + A 0 1) * (A 1 1 + A 1 2)) (bdVG h) (cq0 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cVG h) (eQ0 h))
    (comQ Ω δ _ (B 0 2) ((A 0 2 + A 0 3) * (A 1 1 + A 1 2)) (bdVG h) (cq2 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cVG h) (eQ2 h))
    (aG0 h) (aG2 h) (eG h)
lemma swTG (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 3 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 1) Ω‖ ≤ 153 * δ ∧
    ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 1 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 3) Ω‖ ≤ 153 * δ :=
  swap2 Ω δ (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 1) (B 0 3) (2 * (A 1 0 + A 1 2 + A 1 3) - 1) (SA A) (SB A) (hSAB A) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (B_mem h 0 1) (B_mem h 0 3)
    (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) (rG h) (h.hB 0 1) (h.hB 0 3) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (by (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs, hBB B h.hB h.hBs] <;> abel)) (rg h).ctr (cTG h)
    (comQ Ω δ _ (B 0 1) ((A 0 0 + A 0 1) * (A 1 3 + A 1 4)) (bdTG h) (cq1 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cTG h) (eQ1 h))
    (comQ Ω δ _ (B 0 3) ((A 0 2 + A 0 3) * (A 1 3 + A 1 4)) (bdTG h) (cq3 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (cTG h) (eQ3 h))
    (aG1 h) (aG3 h) (eG h)
lemma fin0 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) - B 0 3) Ω‖ ≤ 800 * δ :=
  compose Ω δ (2 * (B 1 0 + B 1 1) - 1) (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 0) (B 0 2) (B 0 3) (2 * (A 0 1 + A 0 2) - 1) (rF h)
    (bd2_sub (((rG h).ctr.mul (h.hB 0 0).ctr).mul (rG h).ctr) (h.hB 0 2).ctr) (rf h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (eF h) (swVG h).2 (swWF h).2
lemma fin1 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 1 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) - B 0 2) Ω‖ ≤ 800 * δ :=
  compose Ω δ (2 * (B 1 0 + B 1 1) - 1) (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 1) (B 0 3) (B 0 2) (2 * (A 0 1 + A 0 2) - 1) (rF h)
    (bd2_sub (((rG h).ctr.mul (h.hB 0 1).ctr).mul (rG h).ctr) (h.hB 0 3).ctr) (rf h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (eF h) (swTG h).2 (swWF h).1
lemma fin2 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) - B 0 1) Ω‖ ≤ 800 * δ :=
  compose Ω δ (2 * (B 1 0 + B 1 1) - 1) (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 2) (B 0 0) (B 0 1) (2 * (A 0 1 + A 0 2) - 1) (rF h)
    (bd2_sub (((rG h).ctr.mul (h.hB 0 2).ctr).mul (rG h).ctr) (h.hB 0 0).ctr) (rf h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (eF h) (swVG h).1 (swPF h).2
lemma fin3 (h : Ctx A B Ω δ) : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 3 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) - B 0 0) Ω‖ ≤ 800 * δ :=
  compose Ω δ (2 * (B 1 0 + B 1 1) - 1) (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 3) (B 0 1) (B 0 0) (2 * (A 0 1 + A 0 2) - 1) (rF h)
    (bd2_sub (((rG h).ctr.mul (h.hB 0 3).ctr).mul (rG h).ctr) (h.hB 0 1).ctr) (rf h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem)) _ (by repeat' (first | exact A_mem A _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem))) (eF h) (swTG h).1 (swPF h).1

theorem absB2 (h : Ctx A B Ω δ) : ∀ i : Fin 4,
    ‖(reflF B * labelQ B i.castSucc * reflF B - labelQ B (xor1 i).castSucc) Ω‖ ≤ 400 * δ ∧
    ‖(reflG B * labelQ B i.castSucc * reflG B - labelQ B (xor2 i).castSucc) Ω‖ ≤ 400 * δ ∧
    ‖(reflF B * reflG B * labelQ B i.castSucc * reflG B * reflF B -
      labelQ B (xor3 i).castSucc) Ω‖ ≤ 800 * δ := by
  have up : ∀ {t : ℝ}, t ≤ 153 * δ → t ≤ 400 * δ := fun ht => by linarith [h.hδ]
  intro i
  fin_cases i
  · exact ⟨up (swPF h).2, up (swVG h).2, fin0 h⟩
  · exact ⟨up (swPF h).1, up (swTG h).2, fin1 h⟩
  · exact ⟨up (swWF h).2, up (swVG h).1, fin2 h⟩
  · exact ⟨up (swWF h).1, up (swTG h).1, fin3 h⟩

end est2
end B2abs

namespace B2mat
open SelfTestG5 B2aux B2abs Matrix
open scoped Kronecker

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

def aHom : Matrix ιA ιA ℂ →+* Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ where
  toFun X := aliceOp X
  map_one' := by simp [aliceOp]
  map_mul' X Y := by
    simp only [aliceOp]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  map_zero' := by simp [aliceOp]
  map_add' X Y := by simp [aliceOp, Matrix.add_kronecker]

def bHom : Matrix ιB ιB ℂ →+* Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ where
  toFun X := bobOp X
  map_one' := by simp [bobOp]
  map_mul' X Y := by
    simp only [bobOp]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  map_zero' := by simp [bobOp]
  map_add' X Y := by simp [bobOp, Matrix.kronecker_add, Matrix.add_kronecker]

noncomputable def PA : Matrix ιA ιA ℂ →+* (EuclideanSpace ℂ ((ιA × ιB) × ιE) →L[ℂ] EuclideanSpace ℂ ((ιA × ιB) × ιE)) :=
  (RingHomClass.toRingHom (Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ))).comp aHom

noncomputable def PB : Matrix ιB ιB ℂ →+* (EuclideanSpace ℂ ((ιA × ιB) × ιE) →L[ℂ] EuclideanSpace ℂ ((ιA × ιB) × ιE)) :=
  (RingHomClass.toRingHom (Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ))).comp bHom

lemma PA_apply (X : Matrix ιA ιA ℂ) :
    PA (ιB := ιB) (ιE := ιE) X = Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) (aliceOp X) := rfl
lemma PB_apply (X : Matrix ιB ιB ℂ) :
    PB (ιA := ιA) (ιE := ιE) X = Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) (bobOp X) := rfl

lemma isProj_PA {P : Matrix ιA ιA ℂ} (h1 : P.IsHermitian) (h2 : P * P = P) :
    IsProj (PA (ιB := ιB) (ιE := ιE) P) := by
  refine ⟨?_, by rw [← map_mul, h2]⟩
  rw [PA_apply]
  show star _ = _
  rw [← map_star]; congr 1
  simp [aliceOp, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, h1.eq]

lemma isProj_PB {P : Matrix ιB ιB ℂ} (h1 : P.IsHermitian) (h2 : P * P = P) :
    IsProj (PB (ιA := ιA) (ιE := ιE) P) := by
  refine ⟨?_, by rw [← map_mul, h2]⟩
  rw [PB_apply]
  show star _ = _
  rw [← map_star]; congr 1
  simp [bobOp, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, h1.eq]

lemma ab_joint (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * bobOp Y = jointOp X Y := by
  simp only [aliceOp, bobOp, jointOp]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp

lemma ba_joint (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * aliceOp X = jointOp X Y := by
  simp only [aliceOp, bobOp, jointOp]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp

lemma vnorm_eq {n : Type} [Fintype n] (w : n → ℂ) :
    vnorm w = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ n)‖ := by
  simp [vnorm, EuclideanSpace.norm_eq]

end B2mat


namespace B3abs
open SelfTestG5 B2aux B2abs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section est3
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

/-- `Σᵢ ‖Qᵢ u‖² = ‖u‖²` for the label PVM. -/
lemma sum_sq (h : Ctx A B Ω δ) (u : H) : ∑ i, ‖B 0 i u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp_rw [(h.hB 0 _).norm_sq]
  rw [← map_sum, ← inner_sum, ← ContinuousLinearMap.sum_apply, h.hBs 0]
  exact inner_self_eq_norm_sq _

/-- A diagonal combination of the label projections with coefficients of modulus `≤ M`. -/
lemma diag_bd (h : Ctx A B Ω δ) (c : Fin 5 → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ i, ‖c i‖ ≤ M)
    (u : H) : ‖∑ i, c i • B 0 i u‖ ≤ M * ‖u‖ := by
  have horth : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ k ∈ (Finset.univ : Finset (Fin 5)), i ≠ k →
      inner ℂ (c i • B 0 i u) (c k • B 0 k u) = 0 := by
    intro i _ k _ hik
    rw [inner_smul_left, inner_smul_right]
    have : inner ℂ (B 0 i u) (B 0 k u) = 0 := by
      rw [sa_inner (h.hB 0 i).1, ← ContinuousLinearMap.mul_apply,
        pvm_orth (B 0) (h.hB 0) (h.hBs 0) i k hik]
      simp
    rw [this]; simp
  have h1 := norm_sq_sum_orth Finset.univ (fun i => c i • B 0 i u) horth
  have h2 : ∑ i, ‖c i • B 0 i u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    rw [← sum_sq h u, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (by positivity)
  have h3 : ‖∑ i, c i • B 0 i u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by rw [mul_pow]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h3

/-- `(Δ − c_j) w = (Δ − c_j)(I − Q_j) w`: a diagonal operator acts on an almost-`Q_j` vector
almost as the scalar `c_j`. -/
lemma diag_approx (h : Ctx A B Ω δ) (c : Fin 5 → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (j : Fin 5) (w : H) :
    ‖∑ i, c i • B 0 i w - c j • w‖ ≤ 2 * ‖w - B 0 j w‖ := by
  set u := w - B 0 j w with hu
  have hw : w = ∑ i, B 0 i w := by
    rw [← ContinuousLinearMap.sum_apply, h.hBs 0]; rfl
  have hQu : ∀ i, B 0 i u = if i = j then 0 else B 0 i w := by
    intro i
    rw [hu, map_sub]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, ← ContinuousLinearMap.mul_apply, (h.hB 0 i).2, sub_self]
    · rw [if_neg hij, ← ContinuousLinearMap.mul_apply, pvm_orth (B 0) (h.hB 0) (h.hBs 0) i j hij]
      simp
  have key : ∑ i, c i • B 0 i w - c j • w = ∑ i, (c i - c j) • B 0 i u := by
    conv_lhs => rw [show c j • w = ∑ i, c j • B 0 i w by rw [← Finset.smul_sum, ← hw]]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hQu i]
    split_ifs with hij
    · subst hij; simp
    · rw [sub_smul]
  rw [key]
  exact diag_bd h (fun i => c i - c j) 2 (by norm_num)
    (fun i => (norm_sub_le _ _).trans (by linarith [hc i, hc j])) u

end est3


section est3b
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

lemma refl_app {T : H →L[ℂ] H} (hT : IsRefl T) (w : H) : T (T w) = w := by
  rw [← ContinuousLinearMap.mul_apply, hT.2]; rfl

lemma proj_app {P : H →L[ℂ] H} (hP : IsProj P) (w : H) : P (P w) = P w := by
  rw [← ContinuousLinearMap.mul_apply, hP.2]

lemma FG_comm (h : Ctx A B Ω δ) :
    (2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) =
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) := by
  rw [FG_eq h, GF_eq h]

lemma FG_app (h : Ctx A B Ω δ) (w : H) :
    (2 * (B 1 0 + B 1 1) - 1) ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) w) =
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1) ((2 * (B 1 0 + B 1 1) - 1) w) := by
  rw [← ContinuousLinearMap.mul_apply, FG_comm h, ContinuousLinearMap.mul_apply]

lemma rFG (h : Ctx A B Ω δ) :
    IsRefl ((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) := by
  rw [FG_eq h]
  exact (pBy3 h 1 (by decide) (by decide) (by decide)).refl'

/-- The leakage estimate (B.24): `‖(I − Q_t) T Q_s Ω‖ ≤ ε₁ + ε₂` from an Alice approximation of
the reflection `T` and the conjugation estimate of Lemma B.2. -/
lemma leak (T Qs Qt t : H →L[ℂ] H) (hT : IsRefl T) (hQs : IsProj Qs) (hQt : IsProj Qt)
    (ct : Ctr t)
    (hcomm : ((1 - Qt) * (T * Qs * T)) * t = t * ((1 - Qt) * (T * Qs * T)))
    (ε₁ ε₂ : ℝ) (h1 : ‖(T - t) Ω‖ ≤ ε₁) (h2 : ‖(T * Qs * T - Qt) Ω‖ ≤ ε₂) :
    ‖T (Qs Ω) - Qt (T (Qs Ω))‖ ≤ ε₁ + ε₂ := by
  have hc := congrArg (fun X : H →L[ℂ] H => X Ω) hcomm
  simp only [ContinuousLinearMap.mul_apply] at hc
  have e : T (Qs Ω) - Qt (T (Qs Ω)) =
      ((1 - Qt) * (T * Qs * T)) ((T - t) Ω) + t ((1 - Qt) ((T * Qs * T - Qt) Ω)) := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_sub, refl_app hT, proj_app hQt] at hc ⊢
    rw [← hc]
    abel
  rw [e]
  have cX : Ctr ((1 - Qt) * (T * Qs * T)) :=
    (hQt.compl.ctr).mul ((hT.ctr.mul hQs.ctr).mul hT.ctr)
  calc ‖((1 - Qt) * (T * Qs * T)) ((T - t) Ω) + t ((1 - Qt) ((T * Qs * T - Qt) Ω))‖
      ≤ ‖((1 - Qt) * (T * Qs * T)) ((T - t) Ω)‖ + ‖t ((1 - Qt) ((T * Qs * T - Qt) Ω))‖ :=
        norm_add_le _ _
    _ ≤ ‖(T - t) Ω‖ + ‖(T * Qs * T - Qt) Ω‖ :=
        add_le_add (cX _) ((ct _).trans (hQt.compl.ctr _))
    _ ≤ ε₁ + ε₂ := add_le_add h1 h2

end est3b

section est3c
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

/-- Lemma B.2 at the labels used below. -/
lemma B2_0 (h : Ctx A B Ω δ) :
    ‖((2 * (B 1 0 + B 1 1) - 1) * B 0 0 * (2 * (B 1 0 + B 1 1) - 1) - B 0 1) Ω‖ ≤ 400 * δ ∧
    ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 2) Ω‖
      ≤ 400 * δ ∧
    ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0 *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * (2 * (B 1 0 + B 1 1) - 1) - B 0 3) Ω‖ ≤ 800 * δ :=
  absB2 h 0

lemma B2_2 (h : Ctx A B Ω δ) :
    ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω‖
      ≤ 400 * δ :=
  (absB2 h 2).2.1

lemma lk1 (h : Ctx A B Ω δ) :
    ‖(2 * (B 1 0 + B 1 1) - 1) (B 0 0 Ω) - B 0 1 ((2 * (B 1 0 + B 1 1) - 1) (B 0 0 Ω))‖
      ≤ 402 * δ := by
  have := leak (Ω := Ω) (2 * (B 1 0 + B 1 1) - 1) (B 0 0) (B 0 1) (2 * (A 0 1 + A 0 2) - 1)
    (rF h) (h.hB 0 0) (h.hB 0 1) (rf h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) (2 * δ) (400 * δ) (eF h) (B2_0 h).1
  linarith

lemma lk2 (h : Ctx A B Ω δ) :
    ‖(2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 0 Ω) -
      B 0 2 ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 0 Ω))‖ ≤ 402 * δ := by
  have := leak (Ω := Ω) (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (B 0 0) (B 0 2)
    (2 * (A 1 0 + A 1 2 + A 1 3) - 1)
    (rG h) (h.hB 0 0) (h.hB 0 2) (rg h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) (2 * δ) (400 * δ) (eG h) (B2_0 h).2.1
  linarith

lemma lk3 (h : Ctx A B Ω δ) :
    ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (B 0 0 Ω) -
      B 0 3 (((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (B 0 0 Ω))‖
      ≤ 804 * δ := by
  have hpe := prod_est (X := 2 * (B 1 0 + B 1 1) - 1) (Y := 2 * (B 1 0 + B 1 2 + B 1 3) - 1)
    (x := 2 * (A 0 1 + A 0 2) - 1) (y := 2 * (A 1 0 + A 1 2 + A 1 3) - 1) (rF h).ctr (rg h).ctr
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) Ω
  have hB2 : ‖((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0 *
      ((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) - B 0 3) Ω‖ ≤ 800 * δ := by
    nth_rewrite 2 [FG_comm h]
    have := (B2_0 h).2.2
    simpa only [mul_assoc] using this
  have := leak (Ω := Ω) ((2 * (B 1 0 + B 1 1) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (B 0 0)
    (B 0 3) ((2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (2 * (A 0 1 + A 0 2) - 1))
    (rFG h) (h.hB 0 0) (h.hB 0 3) ((rg h).ctr.mul (rf h).ctr)
    (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) (4 * δ) (800 * δ) (by linarith [eF h, eG h]) hB2
  linarith

/-- The sign pattern of `J = Q₀ + Q₁ − Q₂ − Q₃ − Q₄`. -/
def cJ (i : Fin 5) : ℂ := if i.val < 2 then 1 else -1
/-- The sign pattern of `K = Q₀ − Q₁ + Q₂ − Q₃ − Q₄`. -/
def cK (i : Fin 5) : ℂ := if i.val = 0 ∨ i.val = 2 then 1 else -1

lemma five_eq (h : Ctx A B Ω δ) (w : H) :
    w = B 0 0 w + B 0 1 w + B 0 2 w + B 0 3 w + B 0 4 w := by
  have h1 : (1 : H →L[ℂ] H) = B 0 0 + B 0 1 + B 0 2 + B 0 3 + B 0 4 := by
    rw [← h.hBs 0, Fin.sum_univ_five]
  conv_lhs => rw [show w = (1 : H →L[ℂ] H) w from rfl, h1]
  simp only [ContinuousLinearMap.add_apply]

lemma J_diag (h : Ctx A B Ω δ) (w : H) :
    (2 * (B 0 0 + B 0 1) - 1) w = ∑ i, cJ i • B 0 i w := by
  rw [Fin.sum_univ_five]
  simp only [cJ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
  norm_num
  have e := five_eq h w
  linear_combination (norm := module) -e

lemma K_diag (h : Ctx A B Ω δ) (w : H) :
    (2 * (B 0 0 + B 0 2) - 1) w = ∑ i, cK i • B 0 i w := by
  rw [Fin.sum_univ_five]
  simp only [cK, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
  norm_num
  have e := five_eq h w
  linear_combination (norm := module) -e

end est3c

section calc3
/-- `(1/√2)²= 1/2` in `ℂ`. -/
lemma isq2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The two half turns undo the diagonal phases on the four branch vectors:
`E(G)† E(F)† (v₀ + i v₁ + i v₂ + v₃)/2 = v₀`. -/
lemma zcalc (F G : H →L[ℂ] H) (v0 v1 v2 v3 : H) (hF0 : F v0 = v1) (hF1 : F v1 = v0)
    (hF2 : F v2 = -v3) (hF3 : F v3 = -v2) (hG0 : G v0 = v2) (hG2 : G v2 = v0) :
    (((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • G)) ((((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • F))
      ((1 / 2 : ℂ) • v0 + (Complex.I / 2) • v1 + (Complex.I / 2) • v2 + (1 / 2 : ℂ) • v3)) = v0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have step1 : (1 - Complex.I • F)
      ((1 / 2 : ℂ) • v0 + (Complex.I / 2) • v1 + (Complex.I / 2) • v2 + (1 / 2 : ℂ) • v3) =
      v0 + Complex.I • v2 := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hF0, hF1, hF2, hF3]
    linear_combination (norm := module) hI • ((-1 / 2 : ℂ) • v0 + (1 / 2 : ℂ) • v3)
  have step2 : (1 - Complex.I • G) (v0 + Complex.I • v2) = (2 : ℂ) • v0 := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hG0, hG2]
    linear_combination (norm := module) hI • (-v0)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, step1, map_smul, step2,
    smul_smul, smul_smul, isq2]
  norm_num
end calc3

/-- `(I − iL)/√2` is a contraction for a reflection `L`. -/
lemma ht_ctr {L : H →L[ℂ] H} (hL : IsRefl L) :
    Ctr (((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • L)) := by
  intro x
  have hre : (inner ℂ x (L x)).im = 0 := by
    have h1 : inner ℂ (L x) x = inner ℂ x (L x) := sa_inner hL.1 x x
    have h2 : (starRingEnd ℂ) (inner ℂ x (L x)) = inner ℂ (L x) x := inner_conj_symm _ _
    rw [h1] at h2
    exact Complex.conj_eq_iff_im.mp h2
  have h1 : ‖x - Complex.I • L x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul, hL.norm_eq]
    have : RCLike.re (Complex.I * inner ℂ x (L x)) = 0 := by
      show (Complex.I * inner ℂ x (L x)).re = 0
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, hre]; ring
    rw [this]; ring
  have hs : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : ‖(((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • L)) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.smul_apply, norm_smul, mul_pow, hs, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, h1]
    ring
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2)

/-- `E(L)† = (I − iL)/√2` for self-adjoint `L`. -/
lemma star_halfTurn {L : H →L[ℂ] H} (hL : IsSelfAdjoint L) :
    star (halfTurn L) = ((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • L) := by
  unfold halfTurn
  rw [star_smul, star_add, star_one, star_smul, hL.star_eq]
  have h1 : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h2 : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [h1, h2, neg_smul, ← sub_eq_add_neg]

section est3d
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

/-- The diagonal of `D_h†`. -/
def cDh (i : Fin 5) : ℂ :=
  if i.val = 0 then -1 else if i.val = 1 then Complex.I else if i.val = 2 then -Complex.I
  else if i.val = 3 then -1 else 1
/-- The diagonal of `D_k†`. -/
def cDk (i : Fin 5) : ℂ :=
  if i.val = 0 then 1 else if i.val = 1 then Complex.I else if i.val = 2 then -Complex.I
  else if i.val = 3 then -1 else 1

lemma starD_hv (h : Ctx A B Ω δ) (x : H) :
    (star (phaseD B hv)) x = ∑ i, cDh i • B 0 i x := by
  have hs : ∀ i, star (B 0 i) = B 0 i := fun i => (h.hB 0 i).1.star_eq
  unfold phaseD
  simp only [star_add, star_sub, star_smul, hs]
  rw [Fin.sum_univ_five]
  simp [cDh, hv, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  module

lemma starD_kv (h : Ctx A B Ω δ) (x : H) :
    (star (phaseD B kv)) x = ∑ i, cDk i • B 0 i x := by
  have hs : ∀ i, star (B 0 i) = B 0 i := fun i => (h.hB 0 i).1.star_eq
  unfold phaseD
  simp only [star_add, star_sub, star_smul, hs]
  rw [Fin.sum_univ_five]
  simp [cDk, kv, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  module

lemma cDh_le (i : Fin 5) : ‖cDh i‖ ≤ 1 := by
  unfold cDh; split_ifs <;> simp
lemma cDk_le (i : Fin 5) : ‖cDk i‖ ≤ 1 := by
  unfold cDk; split_ifs <;> simp
lemma cJ_le (i : Fin 5) : ‖cJ i‖ ≤ 1 := by
  unfold cJ; split_ifs <;> simp
lemma cK_le (i : Fin 5) : ‖cK i‖ ≤ 1 := by
  unfold cK; split_ifs <;> simp

end est3d

section est3e
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

lemma C1_eq (h : Ctx A B Ω δ) :
    (1 - (2 * (B 1 0 + B 1 1) - 1)) * (1 + (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) =
      (B 1 2 + B 1 3) + (B 1 2 + B 1 3) + (B 1 2 + B 1 3) + (B 1 2 + B 1 3) := by
  (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs,
    hBB B h.hB h.hBs]) <;> (try abel_nf) <;> (try simp [nsmul_eq_mul])

lemma C2_eq (h : Ctx A B Ω δ) :
    (1 + (1 - 2 * (B 2 0 + B 2 4))) * (1 - (1 - 2 * (B 2 2 + B 2 3 + B 2 4))) =
      (B 2 2 + B 2 3) + (B 2 2 + B 2 3) + (B 2 2 + B 2 3) + (B 2 2 + B 2 3) := by
  (simp +decide [two_mul, mul_add, add_mul, mul_sub, sub_mul, hAA A h.hA h.hAs,
    hBB B h.hB h.hBs]) <;> (try abel_nf) <;> (try simp [nsmul_eq_mul])

end est3e

section core3

/-- The coordinate change sends an approximate `D`-image of `u` close to `v₀`. -/
lemma chart_bd (F G D : H →L[ℂ] H) (hF : IsRefl F) (hG : IsRefl G) (v0 v1 v2 v3 u : H)
    (hF0 : F v0 = v1) (hF1 : F v1 = v0) (hF2 : F v2 = -v3) (hF3 : F v3 = -v2) (hG0 : G v0 = v2)
    (hG2 : G v2 = v0) (ε : ℝ)
    (hD : ‖D u - ((1 / 2 : ℂ) • v0 + (Complex.I / 2) • v1 + (Complex.I / 2) • v2 +
      (1 / 2 : ℂ) • v3)‖ ≤ ε) :
    ‖((((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • G)) * (((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • F))
      * D) u - v0‖ ≤ ε := by
  have hz := zcalc F G v0 v1 v2 v3 hF0 hF1 hF2 hF3 hG0 hG2
  set z := (1 / 2 : ℂ) • v0 + (Complex.I / 2) • v1 + (Complex.I / 2) • v2 + (1 / 2 : ℂ) • v3
  have e : ((((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • G)) * (((Real.sqrt 2 : ℂ))⁻¹ •
      (1 - Complex.I • F)) * D) u - v0 =
      (((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • G)) ((((Real.sqrt 2 : ℂ))⁻¹ •
        (1 - Complex.I • F)) (D u - z)) := by
    conv_lhs => rw [← hz]
    simp only [ContinuousLinearMap.mul_apply, map_sub]
  rw [e]
  exact ((ht_ctr hG) _).trans (((ht_ctr hF) _).trans hD)

end core3

section est3f
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

/-- `D_h† = −Q₀ + iQ₁ − iQ₂ − Q₃ + Q₄` as an operator. -/
lemma starD_hv_op (h : Ctx A B Ω δ) :
    star (phaseD B hv) = (-1 : ℂ) • B 0 0 + Complex.I • B 0 1 + (-Complex.I) • B 0 2 +
      (-1 : ℂ) • B 0 3 + B 0 4 := by
  ext1 x
  rw [starD_hv h x, Fin.sum_univ_five]
  simp [cDh]

/-- `D_k† = Q₀ + iQ₁ − iQ₂ − Q₃ + Q₄` as an operator. -/
lemma starD_kv_op (h : Ctx A B Ω δ) :
    star (phaseD B kv) = (1 : ℂ) • B 0 0 + Complex.I • B 0 1 + (-Complex.I) • B 0 2 +
      (-1 : ℂ) • B 0 3 + B 0 4 := by
  ext1 x
  rw [starD_kv h x, Fin.sum_univ_five]
  simp [cDk]

lemma chart_eq (h : Ctx A B Ω δ) (w : Fin 4 → ℝ) :
    chart B w = (((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • (2 * (B 1 0 + B 1 2 + B 1 3) - 1))) *
      (((Real.sqrt 2 : ℂ))⁻¹ • (1 - Complex.I • (2 * (B 1 0 + B 1 1) - 1))) * star (phaseD B w) := by
  unfold chart reflF reflG
  rw [star_mul, star_mul, star_halfTurn (rF h).1, star_halfTurn (rG h).1, mul_assoc]

lemma ctr_of_diag (h : Ctx A B Ω δ) (D : H →L[ℂ] H) (c : Fin 5 → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hD : ∀ x, D x = ∑ i, c i • B 0 i x) : Ctr D := by
  intro x
  rw [hD x]
  have := diag_bd h c 1 (by norm_num) hc x
  linarith

/-- The approximate action of a diagonal operator on the sign-weighted sum of branch vectors. -/
lemma diag_sum (h : Ctx A B Ω δ) (D : H →L[ℂ] H) (c : Fin 5 → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hD : ∀ x, D x = ∑ i, c i • B 0 i x) (a0 a1 a2 a3 : ℂ) (h0 : ‖a0‖ ≤ 1 / 2)
    (h1 : ‖a1‖ ≤ 1 / 2) (h2 : ‖a2‖ ≤ 1 / 2) (h3 : ‖a3‖ ≤ 1 / 2) (v0 v1 v2 v3 : H) :
    ‖D (a0 • v0 + a1 • v1 + a2 • v2 + a3 • v3) -
      ((a0 * c 0) • v0 + (a1 * c 1) • v1 + (a2 * c 2) • v2 + (a3 * c 3) • v3)‖ ≤
      (‖v0 - B 0 0 v0‖ + ‖v1 - B 0 1 v1‖ + ‖v2 - B 0 2 v2‖ + ‖v3 - B 0 3 v3‖) := by
  have e : D (a0 • v0 + a1 • v1 + a2 • v2 + a3 • v3) -
      ((a0 * c 0) • v0 + (a1 * c 1) • v1 + (a2 * c 2) • v2 + (a3 * c 3) • v3) =
      a0 • (D v0 - c 0 • v0) + a1 • (D v1 - c 1 • v1) + a2 • (D v2 - c 2 • v2) +
        a3 • (D v3 - c 3 • v3) := by
    simp only [map_add, map_smul, smul_sub, smul_smul]
    abel
  rw [e]
  have b : ∀ (j : Fin 5) (w : H), ‖D w - c j • w‖ ≤ 2 * ‖w - B 0 j w‖ := by
    intro j w; rw [hD w]; exact diag_approx h c hc j w
  have t : ∀ (a : ℂ), ‖a‖ ≤ 1 / 2 → ∀ (k : Fin 5) (w : H), ‖a • (D w - c k • w)‖ ≤ ‖w - B 0 k w‖ := by
    intro a ha k w
    rw [norm_smul]
    have := b k w
    have := norm_nonneg (D w - c k • w)
    nlinarith
  calc ‖a0 • (D v0 - c 0 • v0) + a1 • (D v1 - c 1 • v1) + a2 • (D v2 - c 2 • v2) +
        a3 • (D v3 - c 3 • v3)‖
      ≤ ‖a0 • (D v0 - c 0 • v0)‖ + ‖a1 • (D v1 - c 1 • v1)‖ + ‖a2 • (D v2 - c 2 • v2)‖ +
          ‖a3 • (D v3 - c 3 • v3)‖ := norm_add₄_le
    _ ≤ _ := by linarith [t a0 h0 0 v0, t a1 h1 1 v1, t a2 h2 2 v2, t a3 h3 3 v3]

end est3f

section est3g
variable {A : Fin 4 → Fin 5 → H →L[ℂ] H} {B : Fin 3 → Fin 5 → H →L[ℂ] H} {Ω : H} {δ : ℝ}

set_option maxHeartbeats 1000000 in
theorem absB3 (h : Ctx A B Ω δ) (x : Fin 4) (hx : x = 2 ∨ x = 3) (y : Fin 3) (hy : y = 1 ∨ y = 2) :
    ‖(Ux A x * (Vy B y * Cy B y * labelQ B (rx x))) Ω -
      (((sxy x y / 2 : ℝ)) : ℂ) • (labelQ B 0) Ω‖ ≤ 100000 * δ := by
  have hδ := h.hδ
  have rF' := rF h
  have rG' := rG h
  -- the four branch vectors `vᵢ = Tᵢ Q₀ Ω`
  obtain ⟨v0, hv0⟩ : ∃ v, v = B 0 0 Ω := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = (2 * (B 1 0 + B 1 1) - 1) v0 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = (2 * (B 1 0 + B 1 2 + B 1 3) - 1) v0 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v,
      v = -((2 * (B 1 0 + B 1 1) - 1) ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) v0)) := ⟨_, rfl⟩
  -- exact actions (B.23)
  have hF0 : (2 * (B 1 0 + B 1 1) - 1) v0 = v1 := hv1.symm
  have hF1 : (2 * (B 1 0 + B 1 1) - 1) v1 = v0 := by rw [hv1, refl_app rF']
  have hF2 : (2 * (B 1 0 + B 1 1) - 1) v2 = -v3 := by rw [hv3, hv2, neg_neg]
  have hF3 : (2 * (B 1 0 + B 1 1) - 1) v3 = -v2 := by rw [hv3, map_neg, refl_app rF', hv2]
  have hG0 : (2 * (B 1 0 + B 1 2 + B 1 3) - 1) v0 = v2 := hv2.symm
  have hG2 : (2 * (B 1 0 + B 1 2 + B 1 3) - 1) v2 = v0 := by rw [hv2, refl_app rG']
  -- leakage (B.24)
  have lv0 : ‖v0 - B 0 0 v0‖ = 0 := by rw [hv0, proj_app (h.hB 0 0), sub_self, norm_zero]
  have lv1 : ‖v1 - B 0 1 v1‖ ≤ 402 * δ := by rw [hv1, hv0]; exact lk1 h
  have lv2 : ‖v2 - B 0 2 v2‖ ≤ 402 * δ := by rw [hv2, hv0]; exact lk2 h
  have lv3 : ‖v3 - B 0 3 v3‖ ≤ 804 * δ := by
    have := lk3 (Ω := Ω) h
    rw [ContinuousLinearMap.mul_apply] at this
    have e : v3 - B 0 3 v3 = -((2 * (B 1 0 + B 1 1) - 1) ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) v0) -
        B 0 3 ((2 * (B 1 0 + B 1 1) - 1) ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) v0))) := by
      rw [hv3, map_neg]; abel
    rw [e, norm_neg, hv0]; exact this
  -- diagonal reflections on the branch vectors (B.25)
  have dJ : ∀ (j : Fin 5) (w : H), ‖(2 * (B 0 0 + B 0 1) - 1) w - cJ j • w‖ ≤ 2 * ‖w - B 0 j w‖ :=
    fun j w => by rw [J_diag h w]; exact diag_approx h cJ cJ_le j w
  have dK : ∀ (j : Fin 5) (w : H), ‖(2 * (B 0 0 + B 0 2) - 1) w - cK j • w‖ ≤ 2 * ‖w - B 0 j w‖ :=
    fun j w => by rw [K_diag h w]; exact diag_approx h cK cK_le j w
  have c1 : cJ 1 = 1 := by simp [cJ]
  have c3 : cJ 3 = -1 := by simp [cJ]
  have k2 : cK 2 = 1 := by simp [cK]
  have k0 : cK 0 = 1 := by simp [cK]
  have hJ1 : ‖(2 * (B 0 0 + B 0 1) - 1) v1 - v1‖ ≤ 804 * δ := by
    have := dJ 1 v1; rw [c1, one_smul] at this; linarith
  have hJ3 : ‖(2 * (B 0 0 + B 0 1) - 1) v3 + v3‖ ≤ 1608 * δ := by
    have := dJ 3 v3; rw [c3, neg_one_smul, sub_neg_eq_add] at this; linarith
  have hK2 : ‖(2 * (B 0 0 + B 0 2) - 1) v2 - v2‖ ≤ 804 * δ := by
    have := dK 2 v2; rw [k2, one_smul] at this; linarith
  have hK0 : ‖(2 * (B 0 0 + B 0 2) - 1) v0 - v0‖ ≤ 0 := by
    have := dK 0 v0; rw [k0, one_smul] at this; linarith
  -- the question-two reflections (B.26)
  have cE1 : ∀ v, ‖((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) v‖
      ≤ 2 * ‖v‖ := bd2_sub (rFh h).ctr ((rJ h).ctr.mul rF'.ctr)
  have cE2 : ∀ v, ‖((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v‖ ≤ 2 * ‖v‖ := bd2_sub (rGh h).ctr ((rK h).ctr.mul rG'.ctr)
  have hGQ : ‖((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0 -
      (A 0 0 + A 0 1) * (A 1 1 + A 1 2) * (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω‖ ≤ 4 * δ := by
    have := prod_est (X := 2 * (B 1 0 + B 1 2 + B 1 3) - 1) (Y := B 0 0)
      (x := 2 * (A 1 0 + A 1 2 + A 1 3) - 1) (y := (A 0 0 + A 0 1) * (A 1 1 + A 1 2)) rG'.ctr
      (cq0 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) Ω
    linarith [eQ0 h, eG h]
  have tF0 : ‖((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) v0‖
      ≤ 10 * δ := by
    have := transfer (E := (1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) *
      (2 * (B 1 0 + B 1 1) - 1)) (C := B 0 0) (c := (A 0 0 + A 0 1) * (A 1 1 + A 1 2)) cE1 (cq0 h)
      (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) Ω
    rw [hv0]; linarith [eQ0 h, dFh h]
  have tF2 : ‖((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) v2‖
      ≤ 14 * δ := by
    have := transfer (E := (1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) *
      (2 * (B 1 0 + B 1 1) - 1)) (C := (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0)
      (c := (A 0 0 + A 0 1) * (A 1 1 + A 1 2) * (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) cE1
      ((cq0 h).mul (rg h).ctr) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) Ω
    rw [hv2, hv0, ← ContinuousLinearMap.mul_apply (2 * (B 1 0 + B 1 2 + B 1 3) - 1)]
    linarith [dFh h]
  have tG0 : ‖((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v0‖ ≤ 10 * δ := by
    have := transfer (E := (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (C := B 0 0) (c := (A 0 0 + A 0 1) * (A 1 1 + A 1 2))
      cE2 (cq0 h) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) Ω
    rw [hv0]; linarith [eQ0 h, dGh h]
  have tG2 : ‖((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v2‖ ≤ 14 * δ := by
    have := transfer (E := (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) (C := (2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 0)
      (c := (A 0 0 + A 0 1) * (A 1 1 + A 1 2) * (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) cE2
      ((cq0 h).mul (rg h).ctr) (hSAB A _ (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)) _ (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))) Ω
    rw [hv2, hv0, ← ContinuousLinearMap.mul_apply (2 * (B 1 0 + B 1 2 + B 1 3) - 1)]
    linarith [dGh h]
  -- approximate actions of `F̂ = 1 − 2(B20 + B24)` and `Ĝ = 1 − 2(B22 + B23 + B24)`
  have aF0 : ‖(1 - 2 * (B 2 0 + B 2 4)) v0 - v1‖ ≤ 814 * δ := by
    have e : (1 - 2 * (B 2 0 + B 2 4)) v0 - v1 = ((1 - 2 * (B 2 0 + B 2 4)) -
        (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) v0 +
        ((2 * (B 0 0 + B 0 1) - 1) v1 - v1) := by
      have hh : ((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) *
          (2 * (B 1 0 + B 1 1) - 1)) v0 =
          (1 - 2 * (B 2 0 + B 2 4)) v0 - (2 * (B 0 0 + B 0 1) - 1) v1 := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hF0]
      rw [hh]; abel
    rw [e]
    linarith [norm_add_le (((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) *
      (2 * (B 1 0 + B 1 1) - 1)) v0) ((2 * (B 0 0 + B 0 1) - 1) v1 - v1)]
  have aF2 : ‖(1 - 2 * (B 2 0 + B 2 4)) v2 - v3‖ ≤ 1622 * δ := by
    have e : (1 - 2 * (B 2 0 + B 2 4)) v2 - v3 = ((1 - 2 * (B 2 0 + B 2 4)) -
        (2 * (B 0 0 + B 0 1) - 1) * (2 * (B 1 0 + B 1 1) - 1)) v2 -
        ((2 * (B 0 0 + B 0 1) - 1) v3 + v3) := by
      have hh : ((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) *
          (2 * (B 1 0 + B 1 1) - 1)) v2 =
          (1 - 2 * (B 2 0 + B 2 4)) v2 - (2 * (B 0 0 + B 0 1) - 1) (-v3) := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hF2]
      rw [hh, map_neg]; abel
    rw [e]
    linarith [norm_sub_le (((1 - 2 * (B 2 0 + B 2 4)) - (2 * (B 0 0 + B 0 1) - 1) *
      (2 * (B 1 0 + B 1 1) - 1)) v2) ((2 * (B 0 0 + B 0 1) - 1) v3 + v3)]
  have aG0 : ‖(1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2‖ ≤ 814 * δ := by
    have e : (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2 = ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) -
        (2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v0 +
        ((2 * (B 0 0 + B 0 2) - 1) v2 - v2) := by
      have hh : ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
          (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v0 =
          (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - (2 * (B 0 0 + B 0 2) - 1) v2 := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hG0]
      rw [hh]; abel
    rw [e]
    linarith [norm_add_le (((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v0) ((2 * (B 0 0 + B 0 2) - 1) v2 - v2)]
  have aG2 : ‖(1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0‖ ≤ 14 * δ := by
    have e : (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0 = ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) -
        (2 * (B 0 0 + B 0 2) - 1) * (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v2 +
        ((2 * (B 0 0 + B 0 2) - 1) v0 - v0) := by
      have hh : ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
          (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v2 =
          (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - (2 * (B 0 0 + B 0 2) - 1) v0 := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hG2]
      rw [hh]; abel
    rw [e]
    linarith [norm_add_le (((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) - (2 * (B 0 0 + B 0 2) - 1) *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1)) v2) ((2 * (B 0 0 + B 0 2) - 1) v0 - v0)]
  -- the pair projections (B.27)
  have hC1 : ∀ w, (B 1 2 + B 1 3) w = (1 / 4 : ℂ) • (w - (2 * (B 1 0 + B 1 1) - 1) w +
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1) w -
      (2 * (B 1 0 + B 1 1) - 1) ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) w)) := by
    intro w
    have e := congrArg (fun X : H →L[ℂ] H => X w) (C1_eq h)
    beta_reduce at e
    generalize (2 * (B 1 0 + B 1 1) - 1 : H →L[ℂ] H) = F at e ⊢
    generalize (2 * (B 1 0 + B 1 2 + B 1 3) - 1 : H →L[ℂ] H) = G at e ⊢
    generalize (B 1 2 + B 1 3 : H →L[ℂ] H) = C at e ⊢
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, map_add, map_sub] at e
    linear_combination (norm := module) (-(1 / 4 : ℂ)) • e
  have hC2 : ∀ w, (B 2 2 + B 2 3) w = (1 / 4 : ℂ) • (w + (1 - 2 * (B 2 0 + B 2 4)) w -
      (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) w -
      (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) w)) := by
    intro w
    have e := congrArg (fun X : H →L[ℂ] H => X w) (C2_eq h)
    beta_reduce at e
    generalize (1 - 2 * (B 2 0 + B 2 4) : H →L[ℂ] H) = F at e ⊢
    generalize (1 - 2 * (B 2 2 + B 2 3 + B 2 4) : H →L[ℂ] H) = G at e ⊢
    generalize (B 2 2 + B 2 3 : H →L[ℂ] H) = C at e ⊢
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, map_add, map_sub] at e
    linear_combination (norm := module) (-(1 / 4 : ℂ)) • e
  -- the coordinate changes (B.28)
  have hVh := chart_eq h hv
  have hVk := chart_eq h kv
  have cDhv : Ctr (star (phaseD B hv)) := ctr_of_diag h _ cDh cDh_le (starD_hv h)
  have cDkv : Ctr (star (phaseD B kv)) := ctr_of_diag h _ cDk cDk_le (starD_kv h)
  have cVh : Ctr (chart B hv) := by
    rw [hVh]; exact ((ht_ctr rG').mul (ht_ctr rF')).mul cDhv
  have cVk : Ctr (chart B kv) := by
    rw [hVk]; exact ((ht_ctr rG').mul (ht_ctr rF')).mul cDkv
  set uh : H := (-1 / 2 : ℂ) • v0 + (1 / 2 : ℂ) • v1 + (-1 / 2 : ℂ) • v2 + (-1 / 2 : ℂ) • v3
    with huh
  set uk : H := (1 / 2 : ℂ) • v0 + (1 / 2 : ℂ) • v1 + (-1 / 2 : ℂ) • v2 + (-1 / 2 : ℂ) • v3
    with huk
  have hleak : ‖v0 - B 0 0 v0‖ + ‖v1 - B 0 1 v1‖ + ‖v2 - B 0 2 v2‖ + ‖v3 - B 0 3 v3‖ ≤ 1608 * δ := by
    linarith
  have Dh_bd : ‖star (phaseD B hv) uh - ((1 / 2 : ℂ) • v0 + (Complex.I / 2) • v1 +
      (Complex.I / 2) • v2 + (1 / 2 : ℂ) • v3)‖ ≤ 1608 * δ := by
    have := diag_sum h (star (phaseD B hv)) cDh cDh_le (starD_hv h)
      (-1 / 2) (1 / 2) (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      v0 v1 v2 v3
    have e1 : ((-1 / 2 : ℂ) * cDh 0) = 1 / 2 := by simp [cDh]; norm_num
    have e2 : ((1 / 2 : ℂ) * cDh 1) = Complex.I / 2 := by simp [cDh]; ring
    have e3 : ((-1 / 2 : ℂ) * cDh 2) = Complex.I / 2 := by simp [cDh]; ring
    have e4 : ((-1 / 2 : ℂ) * cDh 3) = 1 / 2 := by simp [cDh]; norm_num
    rw [e1, e2, e3, e4] at this
    rw [huh]
    linarith
  have Dk_bd : ‖star (phaseD B kv) uk - ((1 / 2 : ℂ) • v0 + (Complex.I / 2) • v1 +
      (Complex.I / 2) • v2 + (1 / 2 : ℂ) • v3)‖ ≤ 1608 * δ := by
    have := diag_sum h (star (phaseD B kv)) cDk cDk_le (starD_kv h)
      (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      v0 v1 v2 v3
    have e1 : ((1 / 2 : ℂ) * cDk 0) = 1 / 2 := by simp [cDk]
    have e2 : ((1 / 2 : ℂ) * cDk 1) = Complex.I / 2 := by simp [cDk]; ring
    have e3 : ((-1 / 2 : ℂ) * cDk 2) = Complex.I / 2 := by simp [cDk]; ring
    have e4 : ((-1 / 2 : ℂ) * cDk 3) = 1 / 2 := by simp [cDk]; norm_num
    rw [e1, e2, e3, e4] at this
    rw [huk]
    linarith
  have Vh_bd : ‖chart B hv uh - v0‖ ≤ 1608 * δ := by
    rw [hVh]
    exact chart_bd _ _ _ rF' rG' v0 v1 v2 v3 uh hF0 hF1 hF2 hF3 hG0 hG2 _ Dh_bd
  have Vk_bd : ‖chart B kv uk - v0‖ ≤ 1608 * δ := by
    rw [hVk]
    exact chart_bd _ _ _ rF' rG' v0 v1 v2 v3 uk hF0 hF1 hF2 hF3 hG0 hG2 _ Dk_bd
  -- the four conditional vectors
  have C1v0 : (B 1 2 + B 1 3) v0 = (-1 / 2 : ℂ) • uh := by
    rw [hC1, hF0, hG0, hF2, huh]; module
  have C1v2 : (B 1 2 + B 1 3) v2 = (-1 / 2 : ℂ) • uh := by
    rw [hC1, hF2, hG2, hF0, huh]; module
  have C2v0 : ‖(B 2 2 + B 2 3) v0 - (1 / 2 : ℂ) • uk‖ ≤ 1016 * δ := by
    rw [hC2]
    have e : (1 / 4 : ℂ) • (v0 + (1 - 2 * (B 2 0 + B 2 4)) v0 - (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 -
        (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0)) - (1 / 2 : ℂ) • uk =
        (1 / 4 : ℂ) • (((1 - 2 * (B 2 0 + B 2 4)) v0 - v1) - ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2)
          - (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2)
          - ((1 - 2 * (B 2 0 + B 2 4)) v2 - v3)) := by
      rw [huk, map_sub]; module
    rw [e, norm_smul]
    have n4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [n4]
    have t1 := norm_sub_le (((1 - 2 * (B 2 0 + B 2 4)) v0 - v1) -
      ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2) -
      (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2))
      ((1 - 2 * (B 2 0 + B 2 4)) v2 - v3)
    have t2 := norm_sub_le (((1 - 2 * (B 2 0 + B 2 4)) v0 - v1) -
      ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2))
      ((1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2))
    have t3 := norm_sub_le ((1 - 2 * (B 2 0 + B 2 4)) v0 - v1)
      ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2)
    have t4 := (rFh h).ctr ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v0 - v2)
    nlinarith
  have C2v2 : ‖(B 2 2 + B 2 3) v2 - (-1 / 2 : ℂ) • uk‖ ≤ 616 * δ := by
    rw [hC2]
    have e : (1 / 4 : ℂ) • (v2 + (1 - 2 * (B 2 0 + B 2 4)) v2 - (1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 -
        (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2)) - (-1 / 2 : ℂ) • uk =
        (1 / 4 : ℂ) • (((1 - 2 * (B 2 0 + B 2 4)) v2 - v3) - ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0)
          - (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0)
          - ((1 - 2 * (B 2 0 + B 2 4)) v0 - v1)) := by
      rw [huk, map_sub]; module
    rw [e, norm_smul]
    have n4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [n4]
    have t1 := norm_sub_le (((1 - 2 * (B 2 0 + B 2 4)) v2 - v3) -
      ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0) -
      (1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0))
      ((1 - 2 * (B 2 0 + B 2 4)) v0 - v1)
    have t2 := norm_sub_le (((1 - 2 * (B 2 0 + B 2 4)) v2 - v3) -
      ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0))
      ((1 - 2 * (B 2 0 + B 2 4)) ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0))
    have t3 := norm_sub_le ((1 - 2 * (B 2 0 + B 2 4)) v2 - v3)
      ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0)
    have t4 := (rFh h).ctr ((1 - 2 * (B 2 2 + B 2 3 + B 2 4)) v2 - v0)
    nlinarith
  -- the four conditional estimates (B.28)
  have R11 : ‖chart B hv ((B 1 2 + B 1 3) v0) - (-1 / 2 : ℂ) • v0‖ ≤ 804 * δ := by
    rw [C1v0, map_smul, ← smul_sub, norm_smul]
    have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith
  have R12 : ‖chart B hv ((B 1 2 + B 1 3) v2) - (-1 / 2 : ℂ) • v0‖ ≤ 804 * δ := by
    rw [C1v2, map_smul, ← smul_sub, norm_smul]
    have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith
  have R21 : ‖chart B kv ((B 2 2 + B 2 3) v0) - (1 / 2 : ℂ) • v0‖ ≤ 1820 * δ := by
    have e : chart B kv ((B 2 2 + B 2 3) v0) - (1 / 2 : ℂ) • v0 =
        chart B kv ((B 2 2 + B 2 3) v0 - (1 / 2 : ℂ) • uk) + (1 / 2 : ℂ) • (chart B kv uk - v0) := by
      rw [map_sub, map_smul]; module
    rw [e]
    have t1 := cVk ((B 2 2 + B 2 3) v0 - (1 / 2 : ℂ) • uk)
    have t2 : ‖(1 / 2 : ℂ) • (chart B kv uk - v0)‖ ≤ 804 * δ := by
      rw [norm_smul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]; linarith
    linarith [norm_add_le (chart B kv ((B 2 2 + B 2 3) v0 - (1 / 2 : ℂ) • uk))
      ((1 / 2 : ℂ) • (chart B kv uk - v0))]
  have R22 : ‖chart B kv ((B 2 2 + B 2 3) v2) - (-1 / 2 : ℂ) • v0‖ ≤ 1420 * δ := by
    have e : chart B kv ((B 2 2 + B 2 3) v2) - (-1 / 2 : ℂ) • v0 =
        chart B kv ((B 2 2 + B 2 3) v2 - (-1 / 2 : ℂ) • uk) +
          (-1 / 2 : ℂ) • (chart B kv uk - v0) := by
      rw [map_sub, map_smul]; module
    rw [e]
    have t1 := cVk ((B 2 2 + B 2 3) v2 - (-1 / 2 : ℂ) • uk)
    have t2 : ‖(-1 / 2 : ℂ) • (chart B kv uk - v0)‖ ≤ 804 * δ := by
      rw [norm_smul]
      have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]; linarith
    linarith [norm_add_le (chart B kv ((B 2 2 + B 2 3) v2 - (-1 / 2 : ℂ) • uk))
      ((-1 / 2 : ℂ) • (chart B kv uk - v0))]
  -- Alice's `U₃ = g` is replaced by Bob's `G`, then Lemma B.2 moves `Q₂` through `G`
  have X3 : ∀ V C : H →L[ℂ] H, Ctr V → Ctr C → V * C * B 0 2 ∈ SB A →
      ‖((2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (V * C * B 0 2)) Ω - V (C v2)‖ ≤ 402 * δ := by
    intro V C cV cC hmem
    have hc := hSAB A _ hmem (2 * (A 1 0 + A 1 2 + A 1 3) - 1) (by repeat' (first | exact A_mem _ _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem))
    rw [← hc]
    have e : (V * C * B 0 2 * (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω - V (C v2) =
        V (C (B 0 2 (-(((2 * (B 1 0 + B 1 2 + B 1 3) - 1) - (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω))
          + (2 * (B 1 0 + B 1 2 + B 1 3) - 1) (((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 *
            (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω))) := by
      rw [hv2, hv0]
      have hGG : ∀ w, (2 * (B 1 0 + B 1 2 + B 1 3) - 1 : H →L[ℂ] H)
          ((2 * (B 1 0 + B 1 2 + B 1 3) - 1 : H →L[ℂ] H) w) = w := refl_app rG'
      generalize (2 * (B 1 0 + B 1 2 + B 1 3) - 1 : H →L[ℂ] H) = G at hGG ⊢
      generalize (2 * (A 1 0 + A 1 2 + A 1 3) - 1 : H →L[ℂ] H) = g
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, map_neg, map_sub,
        map_add, hGG]
      abel
    rw [e]
    have t1 := (h.hB 0 2).ctr (-(((2 * (B 1 0 + B 1 2 + B 1 3) - 1) -
      (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω))
    rw [norm_neg] at t1
    have t2 := rG'.norm_eq (((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 *
      (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω)
    have t3 := norm_add_le (B 0 2 (-(((2 * (B 1 0 + B 1 2 + B 1 3) - 1) -
      (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω)))
      ((2 * (B 1 0 + B 1 2 + B 1 3) - 1) (((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 *
        (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω))
    have t4 := cV (C (B 0 2 (-(((2 * (B 1 0 + B 1 2 + B 1 3) - 1) -
      (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω)) + (2 * (B 1 0 + B 1 2 + B 1 3) - 1)
        (((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω)))
    have t5 := cC (B 0 2 (-(((2 * (B 1 0 + B 1 2 + B 1 3) - 1) -
      (2 * (A 1 0 + A 1 2 + A 1 3) - 1)) Ω)) + (2 * (B 1 0 + B 1 2 + B 1 3) - 1)
        (((2 * (B 1 0 + B 1 2 + B 1 3) - 1) * B 0 2 * (2 * (B 1 0 + B 1 2 + B 1 3) - 1) - B 0 0) Ω))
    linarith [eG h, B2_2 h]
  have mVh : chart B hv ∈ SB A := by
    rw [hVh, starD_hv_op h]; repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)
  have mVk : chart B kv ∈ SB A := by
    rw [hVk, starD_kv_op h]; repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)
  have cC1 : Ctr (B 1 2 + B 1 3) := (pBy2 h 1 (by decide)).ctr
  have cC2 : Ctr (B 2 2 + B 2 3) := (pBy2 h 2 (by decide)).ctr
  -- the four cases
  have hU2 : Ux A 2 = 1 := by simp [Ux]
  have hU3 : Ux A 3 = 2 * (A 1 0 + A 1 2 + A 1 3) - 1 := by simp [Ux, reflg]
  have hV1 : Vy B 1 = chart B hv := by simp [Vy]
  have hV2 : Vy B 2 = chart B kv := by simp [Vy]
  have hr2 : rx 2 = 0 := by simp [rx]
  have hr3 : rx 3 = 2 := by simp [rx]
  have hs21 : (((sxy 2 1 / 2 : ℝ)) : ℂ) = -1 / 2 := by
    unfold sxy; rw [if_neg (by decide)]; push_cast; ring
  have hs22 : (((sxy 2 2 / 2 : ℝ)) : ℂ) = 1 / 2 := by
    unfold sxy; rw [if_pos (by decide)]; push_cast; ring
  have hs31 : (((sxy 3 1 / 2 : ℝ)) : ℂ) = -1 / 2 := by
    unfold sxy; rw [if_neg (by decide)]; push_cast; ring
  have hs32 : (((sxy 3 2 / 2 : ℝ)) : ℂ) = -1 / 2 := by
    unfold sxy; rw [if_neg (by decide)]; push_cast; ring
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [hU2, hV1, hr2, hs21]
    simp only [Cy, labelQ, one_mul, ContinuousLinearMap.mul_apply, ← hv0]
    linarith
  · rw [hU2, hV2, hr2, hs22]
    simp only [Cy, labelQ, one_mul, ContinuousLinearMap.mul_apply, ← hv0]
    linarith
  · rw [hU3, hV1, hr3, hs31]
    simp only [Cy, labelQ]
    rw [← hv0]
    have := X3 (chart B hv) (B 1 2 + B 1 3) cVh cC1 (by
      exact (SB A).mul_mem ((SB A).mul_mem mVh (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem))) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)))
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (((2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (chart B hv * (B 1 2 + B 1 3) * B 0 2)) Ω)
      (chart B hv ((B 1 2 + B 1 3) v2)) ((-1 / 2 : ℂ) • v0)]
  · rw [hU3, hV2, hr3, hs32]
    simp only [Cy, labelQ]
    rw [← hv0]
    have := X3 (chart B kv) (B 2 2 + B 2 3) cVk cC2 (by
      exact (SB A).mul_mem ((SB A).mul_mem mVk (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem))) (by repeat' (first | exact B_mem h _ _ | exact ofNat_mem _ _ | apply Subalgebra.one_mem | apply Subalgebra.mul_mem | apply Subalgebra.add_mem | apply Subalgebra.sub_mem | apply Subalgebra.neg_mem | apply Subalgebra.smul_mem)))
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (((2 * (A 1 0 + A 1 2 + A 1 3) - 1) * (chart B kv * (B 2 2 + B 2 3) * B 0 2)) Ω)
      (chart B kv ((B 2 2 + B 2 3) v2)) ((-1 / 2 : ℂ) • v0)]

end est3g

end B3abs


namespace B3mat
open SelfTestG5 B2aux B2abs B2mat Matrix
open scoped Kronecker

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

lemma bobOp_star (Y : Matrix ιB ιB ℂ) :
    (bobOp (star Y) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = star (bobOp Y) := by
  simp [bobOp, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

lemma bobOp_smul (c : ℂ) (Y : Matrix ιB ιB ℂ) :
    (bobOp (c • Y) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = c • bobOp Y := by
  simp [bobOp, Matrix.kronecker_smul, Matrix.smul_kronecker]

lemma PB_star (Y : Matrix ιB ιB ℂ) :
    PB (ιA := ιA) (ιE := ιE) (star Y) = star (PB (ιA := ιA) (ιE := ιE) Y) := by
  rw [PB_apply, PB_apply, bobOp_star, map_star]

lemma PB_smul (c : ℂ) (Y : Matrix ιB ιB ℂ) :
    PB (ιA := ιA) (ιE := ιE) (c • Y) = c • PB (ιA := ιA) (ιE := ιE) Y := by
  rw [PB_apply, PB_apply, bobOp_smul, map_smul]

lemma PB_two : PB (ιA := ιA) (ιE := ιE) (2 : Matrix ιB ιB ℂ) = 2 := map_ofNat _ 2
lemma PA_two : PA (ιB := ιB) (ιE := ιE) (2 : Matrix ιA ιA ℂ) = 2 := map_ofNat _ 2

lemma PB_reflF (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ) :
    PB (ιA := ιA) (ιE := ιE) (reflF B) = reflF (fun y b => PB (ιA := ιA) (ιE := ιE) (B y b)) := by
  simp [reflF, PB_two]

lemma PB_reflG (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ) :
    PB (ιA := ιA) (ιE := ιE) (reflG B) = reflG (fun y b => PB (ιA := ιA) (ιE := ιE) (B y b)) := by
  simp [reflG, PB_two]

lemma PB_halfTurn (L : Matrix ιB ιB ℂ) :
    PB (ιA := ιA) (ιE := ιE) (halfTurn L) = halfTurn (PB (ιA := ιA) (ιE := ιE) L) := by
  simp [halfTurn, PB_smul]

lemma PB_phaseD (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ) (w : Fin 4 → ℝ) :
    PB (ιA := ιA) (ιE := ιE) (phaseD B w) =
      phaseD (fun y b => PB (ιA := ιA) (ιE := ιE) (B y b)) w := by
  simp [phaseD, PB_smul]

lemma PB_chart (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ) (w : Fin 4 → ℝ) :
    PB (ιA := ιA) (ιE := ιE) (chart B w) =
      chart (fun y b => PB (ιA := ιA) (ιE := ιE) (B y b)) w := by
  unfold chart
  rw [PB_star, map_mul, map_mul, PB_phaseD, PB_halfTurn, PB_halfTurn, PB_reflF, PB_reflG]

end B3mat

set_option maxHeartbeats 1000000 in
open B2aux B2abs B2mat B3abs B3mat in
/-- **Lemma B.3 (High parts of the conditional vectors)** (arXiv:2609.24349v1, p. 21). In the
setting of Lemma B.1 (projective strategy, normalized `Ω`, `δ ≥ 0` with (B.1)), for `x = 2, 3` and
`y = 1, 2`: `‖U_x V_y C_y Q_{r_x} Ω − (s_xy/2) Q_0 Ω‖ ≤ τ`, `τ = 100 000 δ` (B.32), with `U_x`,
`r_x`, `V_y` of (B.29), `C_y = B_{y2} + B_{y3}` (B.30) and the signs `s_xy` of (B.31). -/
theorem solution {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hloss : lossSum A B Ω ≤ δ ^ 2) :
    ∀ x : Fin 4, (x = 2 ∨ x = 3) → ∀ y : Fin 3, (y = 1 ∨ y = 2) →
      vnorm ((aliceOp (Ux A x) * bobOp (Vy B y * Cy B y * labelQ B (rx x))) *ᵥ Ω -
          (((sxy x y / 2 : ℝ)) : ℂ) • (bobOp (labelQ B 0) *ᵥ Ω)) ≤ 100000 * δ := by
  classical
  set Ω' : EuclideanSpace ℂ ((ιA × ιB) × ιE) := WithLp.toLp 2 Ω with hΩ'
  set A' : Fin 4 → Fin 5 → _ := fun x a => PA (ιB := ιB) (ιE := ιE) (A x a) with hA'
  set B' : Fin 3 → Fin 5 → _ := fun y b => PB (ιA := ιA) (ιE := ιE) (B y b) with hB'
  have hterm : ∀ x y a b, ‖A' x a (B' y b Ω')‖ = vnorm (jointOp (A x a) (B y b) *ᵥ Ω) := by
    intro x y a b
    rw [vnorm_eq, hA', hB', hΩ']
    show ‖Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) (aliceOp (A x a))
      (Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) (bobOp (B y b)) (WithLp.toLp 2 Ω))‖ = _
    rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec, ab_joint]
  have hctx : Ctx A' B' Ω' δ :=
    { hA := fun x a => isProj_PA (hA.1 x a).1 (hA.1 x a).2
      hB := fun y b => isProj_PB (hB.1 y b).1 (hB.1 y b).2
      hAs := fun x => by rw [hA']; simp only; rw [← map_sum, hA.2 x, map_one]
      hBs := fun y => by rw [hB']; simp only; rw [← map_sum, hB.2 y, map_one]
      hc := fun x a y b => by
        rw [hA', hB']; simp only [PA_apply, PB_apply]
        rw [← map_mul, ← map_mul, ab_joint, ba_joint]
      hδ := hδ
      hloss := fun x y => by
        unfold lossSum at hloss
        refine le_trans ?_ hloss
        refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ y, ∑ a, ∑ b,
          if win x y a b then 0 else vnorm (jointOp (A x a) (B y b) *ᵥ Ω) ^ 2)
          (fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => by split_ifs <;> positivity) (Finset.mem_univ x))
        refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ a, ∑ b,
          if win x y a b then 0 else vnorm (jointOp (A x a) (B y b) *ᵥ Ω) ^ 2)
          (fun y _ => Finset.sum_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => by split_ifs <;> positivity) (Finset.mem_univ y))
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [hterm]
        by_cases hl : loseTab x y a b = true
        · rw [if_pos hl, if_neg (not_win x y a b hl)]
        · rw [if_neg hl]; split_ifs <;> positivity }
  intro x hx y hy
  have key := absB3 hctx x hx y hy
  have hconv : ∀ (M N : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) (c : ℂ),
      vnorm (M *ᵥ Ω - c • (N *ᵥ Ω)) =
        ‖Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) M Ω' -
          c • Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) N Ω'‖ := by
    intro M N c
    rw [vnorm_eq, hΩ', Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
    rfl
  rw [hconv, map_mul]
  have hU : Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) (aliceOp (Ux A x)) = Ux A' x := by
    rw [← PA_apply]
    unfold Ux
    split_ifs
    · simp [reflg, hA', PA_two]
    · exact map_one _
  have hVC : Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ)
      (bobOp (Vy B y * Cy B y * labelQ B (rx x))) = Vy B' y * Cy B' y * labelQ B' (rx x) := by
    rw [← PB_apply, map_mul, map_mul]
    congr 1
    · congr 1
      · unfold Vy
        split_ifs
        · rw [PB_chart]
        · rw [PB_chart]
      · simp [Cy, hB']
  have hQ : Matrix.toEuclideanCLM (n := (ιA × ιB) × ιE) (𝕜 := ℂ) (bobOp (labelQ B 0)) =
      labelQ B' 0 := rfl
  rw [hU, hVC, hQ]
  exact key
