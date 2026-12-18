-- Prove2me | solution 1 for QAdvOpNorm.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:56:36.371325+00:00
-- url     : https://prove2.me/submissions/7440b1ab-8df3-4ec2-bb5f-ee7e6750cca8

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Theorems.hex_34.hex_d2.Thm_QAdvOpNorm_fact_2_2
import Theorems.hex_6b.hex_9c.Thm_QAdvOpNorm_fact_2_4

set_option autoImplicit false

open Matrix WithLp
open scoped ComplexOrder

open QAdvOpNorm

namespace CY

lemma projMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = ofLp (K.starProjection (toLp 2 w)) := by
  have h := ofLp_toEuclideanCLM (𝕜 := ℂ) (projMat K) (toLp 2 w)
  rw [ofLp_toLp] at h
  rw [← h]
  simp [projMat]

lemma tensorId_mulVec_apply {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z]
    (X : Matrix ι ι ℂ) (v : ι × Z → ℂ) (p : ι × Z) :
    (tensorId Z X *ᵥ v) p = (X *ᵥ fun i => v (i, p.2)) p.1 := by
  simp only [tensorId, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- an abstract database hierarchy: monotone, and a phase query raises it by one -/
structure Hier (Ωs : OracleSpace) where
  L : ℕ → Submodule ℂ (EuclideanSpace ℂ Ωs.F)
  mono : ∀ {P Q : ℕ}, P ≤ Q → L P ≤ L Q
  phase : ∀ (q : Ωs.X × Fin Ωs.m) (P : ℕ) (f : EuclideanSpace ℂ Ωs.F), f ∈ L P →
    (toLp 2 (fun H => Ωs.phase H q * ofLp f H) : EuclideanSpace ℂ Ωs.F) ∈ L (P + 1)

variable {Ωs : OracleSpace} (hh : Hier Ωs)

def InH (P : ℕ) {Z : Type} (v : Ωs.F × Z → ℂ) : Prop :=
  ∀ z, (toLp 2 fun H => v (H, z)) ∈ hh.L P

lemma inH_iff (P : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (v : Ωs.F × Z → ℂ) :
    tensorId Z (projMat (hh.L P)) *ᵥ v = v ↔ InH hh P v := by
  constructor
  · intro h z
    have hz : projMat (hh.L P) *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, projMat_mulVec, Submodule.starProjection_eq_self_iff.mpr (h p.2)]

variable {hh}

lemma InH.mono {P Q : ℕ} {Z : Type} {v : Ωs.F × Z → ℂ} (hv : InH hh P v) (h : P ≤ Q) :
    InH hh Q v := fun z => hh.mono h (hv z)

variable (hh)

def act {F Z1 Z2 : Type} [Fintype Z2] (X : F → Matrix Z1 Z2 ℂ) (v : F × Z2 → ℂ) :
    F × Z1 → ℂ :=
  fun p => ∑ z, X p.1 p.2 z * v (p.1, z)

def RaiseH (k : ℕ) {Z1 Z2 : Type} [Fintype Z2] (X : Ωs.F → Matrix Z1 Z2 ℂ) : Prop :=
  ∀ P (v : Ωs.F × Z2 → ℂ), InH hh P v → InH hh (P + k) (act X v)

variable {hh}

lemma RaiseH.mono {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z2] {X : Ωs.F → Matrix Z1 Z2 ℂ}
    (hX : RaiseH hh k X) (h : k ≤ k') : RaiseH hh k' X :=
  fun P v hv => (hX P v hv).mono (by omega)

lemma act_mul {F Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    (X : F → Matrix Z1 Z2 ℂ) (Y : F → Matrix Z2 Z3 ℂ) (v : F × Z3 → ℂ) :
    act (fun H => X H * Y H) v = act X (act Y v) := by
  funext p
  simp only [act, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring

lemma RaiseH.mul {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} {Y : Ωs.F → Matrix Z2 Z3 ℂ}
    (hX : RaiseH hh a X) (hY : RaiseH hh b Y) : RaiseH hh (a + b) (fun H => X H * Y H) := by
  intro P v hv
  rw [act_mul]
  have := hX _ _ (hY P v hv)
  rwa [show P + b + a = P + (a + b) by omega] at this

lemma toLp_sum_smul {F Z : Type} [Fintype F] [Fintype Z] (c : Z → ℂ) (f : Z → F → ℂ) :
    (toLp 2 (fun H => ∑ z, c z * f z H) : EuclideanSpace ℂ F) =
      ∑ z, c z • (toLp 2 (f z) : EuclideanSpace ℂ F) := by
  ext H
  simp [Finset.sum_apply]

lemma inH_sum_smul {P : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    (c : Z1 → Z2 → ℂ) (v : Ωs.F × Z2 → ℂ) (hv : InH hh P v) :
    InH hh P (fun p : Ωs.F × Z1 => ∑ z, c p.2 z * v (p.1, z)) := by
  intro z1
  rw [toLp_sum_smul (fun z => c z1 z) (fun z H => v (H, z))]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv z)

lemma inH_lin {P : ℕ} {Z : Type} (c d : ℂ) (v w : Ωs.F × Z → ℂ)
    (hv : InH hh P v) (hw : InH hh P w) : InH hh P (fun p => c * v p + d * w p) := by
  intro z
  have : (toLp 2 fun H => c * v (H, z) + d * w (H, z) : EuclideanSpace ℂ Ωs.F) =
      c • (toLp 2 fun H => v (H, z)) + d • (toLp 2 fun H => w (H, z)) := by
    ext H; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hv z)) (Submodule.smul_mem _ _ (hw z))

lemma RaiseH.const {Z1 Z2 : Type} [Fintype Z2] (U : Matrix Z1 Z2 ℂ) :
    RaiseH hh 0 (fun _ => U) := by
  intro P v hv
  exact inH_sum_smul (fun z1 z2 => U z1 z2) v hv

lemma act_phaseOp {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ωs.X × Fin Ωs.m) (v : Ωs.F × Z → ℂ) (p : Ωs.F × Z) :
    act (fun H => Ωs.phaseOp q H) v p = Ωs.phase p.1 (q p.2) * v p := by
  simp [act, OracleSpace.phaseOp, diagonal_apply]

lemma RaiseH.phase {Z : Type} [Fintype Z] [DecidableEq Z] (q : Z → Ωs.X × Fin Ωs.m) :
    RaiseH hh 1 (fun H => Ωs.phaseOp q H) := by
  intro P v hv z
  have := hh.phase (q z) P _ (hv z)
  simp only [act_phaseOp]
  simpa using this

lemma omega_star (m k k' : ℕ) (h : m ∣ k + k') : star (omega m k) = omega m k' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [omega]
  obtain ⟨c, hc⟩ := h
  have hk' : (k' : ℂ) = m * c - k := by
    have : ((k + k' : ℕ) : ℂ) = ((m * c : ℕ) : ℂ) := by rw [hc]
    push_cast at this; linear_combination this
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold omega
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj, hk']
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (↑m * ↑c - ↑k) / ↑m =
      (c : ℂ) * (2 * Real.pi * Complex.I) + (-(2 * Real.pi * Complex.I * k / m)) by
    field_simp; ring]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

lemma phase_star (Ω : OracleSpace) (H : Ω.F) (x : Ω.X) (u : Fin Ω.m) :
    star (Ω.phase H (x, u)) = Ω.phase H (x, -u) := by
  unfold OracleSpace.phase
  apply omega_star
  have h2 : Ω.m ∣ (-u : Fin Ω.m).val + u.val := by
    rw [Fin.val_neg' u]
    have hu := u.2
    rcases Nat.eq_zero_or_pos u.val with h0 | hpos
    · rw [h0, Nat.sub_zero, Nat.mod_self]; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨1, by omega⟩
  simp only
  rw [← add_mul, add_comm]
  exact Dvd.dvd.mul_right h2 _

lemma phaseOp_conjTranspose {Ω : OracleSpace} {Z : Type} [DecidableEq Z]
    (q : Z → Ω.X × Fin Ω.m) (H : Ω.F) :
    (Ω.phaseOp q H)ᴴ = Ω.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
  unfold OracleSpace.phaseOp
  rw [diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  rw [show q z = ((q z).1, (q z).2) from rfl, phase_star]

lemma RaiseH.phase_adj {Z : Type} [Fintype Z] [DecidableEq Z] (q : Z → Ωs.X × Fin Ωs.m) :
    RaiseH hh 1 (fun H => (Ωs.phaseOp q H)ᴴ) := by
  have : (fun H => (Ωs.phaseOp q H)ᴴ) =
      fun H => Ωs.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
    funext H; exact phaseOp_conjTranspose q H
  rw [this]
  exact RaiseH.phase _

variable (hh)

def GoodH (k : ℕ) {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (X : Ωs.F → Matrix Z1 Z2 ℂ) : Prop :=
  RaiseH hh k X ∧ RaiseH hh k (fun H => (X H)ᴴ)

variable {hh}

lemma GoodH.mono {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} (hX : GoodH hh k X) (h : k ≤ k') : GoodH hh k' X :=
  ⟨hX.1.mono h, hX.2.mono h⟩

lemma GoodH.mul {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z1] [Fintype Z2]
    [Fintype Z3] {X : Ωs.F → Matrix Z1 Z2 ℂ} {Y : Ωs.F → Matrix Z2 Z3 ℂ}
    (hX : GoodH hh a X) (hY : GoodH hh b Y) : GoodH hh (a + b) (fun H => X H * Y H) := by
  refine ⟨hX.1.mul hY.1, ?_⟩
  have := hY.2.mul hX.2
  simp only [conjTranspose_mul]
  exact this.mono (by omega)

lemma GoodH.adj {k : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} (hX : GoodH hh k X) : GoodH hh k (fun H => (X H)ᴴ) := by
  refine ⟨hX.2, ?_⟩
  simp only [conjTranspose_conjTranspose]
  exact hX.1

lemma GoodH.const {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (U : Matrix Z1 Z2 ℂ) : GoodH hh 0 (fun _ => U) := ⟨RaiseH.const U, RaiseH.const Uᴴ⟩

lemma GoodH.phase {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ωs.X × Fin Ωs.m) : GoodH hh 1 (fun H => Ωs.phaseOp q H) :=
  ⟨RaiseH.phase q, RaiseH.phase_adj q⟩

lemma good_runTo {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ωs Z t) (k : ℕ) : GoodH hh k (fun H => c.runTo H k) := by
  induction k with
  | zero => exact GoodH.const (c.U 0)
  | succ k ih =>
    have := ((GoodH.const (hh := hh) (c.U (k+1))).mul (GoodH.phase (hh := hh) (c.q k))).mul ih
    exact this.mono (by omega)

end CY

namespace CY

section Lifts

variable {Ωs : OracleSpace} {hh : Hier Ωs} (G : Game Ωs) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

/-- block-diagonal operator in the `A ⊗ W` registers -/
def blk (B : A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    Matrix (Full G alg) (Full G alg) ℂ :=
  fun r c => if r.1 = c.1 ∧ r.2.1 = c.2.1 then B (r.1, r.2.1) r.2.2 c.2.2 else 0

omit [Fintype A] in
lemma blk_conjTranspose (B : A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    (blk G alg B)ᴴ = blk G alg (fun aw => (B aw)ᴴ) := by
  ext ⟨a, w, x⟩ ⟨a', w', x'⟩
  simp only [conjTranspose_apply, blk]
  by_cases h : a = a' ∧ w = w'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

lemma act_blk (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (v : Ωs.F × Full G alg → ℂ) (H : Ωs.F) (a : A) (w : alg.W) (cp : G.C × G.Pub) :
    act (fun H => blk G alg (B H)) v (H, (a, w, cp)) =
      act (fun H => B H (a, w)) (fun q : Ωs.F × (G.C × G.Pub) => v (q.1, (a, w, q.2)))
        (H, cp) := by
  show ∑ z : A × (alg.W × (G.C × G.Pub)), blk G alg (B H) (a, w, cp) z * v (H, z) =
    ∑ z, B H (a, w) cp z * v (H, (a, w, z))
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp [blk]
    · intro w' _ hw
      apply Finset.sum_eq_zero
      intro y _
      simp [blk, Ne.symm hw]
    · simp
  · intro a' _ ha
    apply Finset.sum_eq_zero
    intro y _
    simp [blk, Ne.symm ha]
  · simp

lemma raise_blk {k : ℕ} (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, RaiseH hh k (fun H => B H aw)) : RaiseH hh k (fun H => blk G alg (B H)) := by
  intro P v hv z
  obtain ⟨a, w, cp⟩ := z
  have hsub : InH hh P (fun q : Ωs.F × (G.C × G.Pub) => v (q.1, (a, w, q.2))) :=
    fun cp => hv (a, w, cp)
  have := hB (a, w) P _ hsub cp
  simpa only [act_blk] using this

lemma good_blk {k : ℕ} (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, GoodH hh k (fun H => B H aw)) : GoodH hh k (fun H => blk G alg (B H)) := by
  refine ⟨raise_blk G alg B (fun aw => (hB aw).1), ?_⟩
  simp only [blk_conjTranspose]
  exact raise_blk G alg (fun H aw => (B H aw)ᴴ) (fun aw => (hB aw).2)

omit [Fintype A] in
lemma liftG_eq_blk (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    liftG G alg X = blk G alg (fun _ => X) := rfl

omit [Fintype A] in
lemma liftCtrl_eq_blk (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) (b : A × alg.W → Bool) :
    liftCtrl G alg X b = blk G alg (fun aw => if b aw then X else 1) := by
  ext r c
  simp only [liftCtrl, blk]
  by_cases h : r.1 = c.1 ∧ r.2.1 = c.2.1
  · rw [if_pos h, if_pos h]
    by_cases hb : b (r.1, r.2.1) = true
    · simp [hb]
    · simp [hb, one_apply]
  · rw [if_neg h, if_neg h]

lemma good_liftG {k : ℕ} {X : Ωs.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : GoodH hh k X) : GoodH hh k (fun H => QAdvOpNorm.liftG G alg (X H)) :=
  good_blk G alg (fun H _ => X H) (fun _ => hX)

lemma good_liftCtrl {k : ℕ} {X : Ωs.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : GoodH hh k X) (b : A × alg.W → Bool) :
    GoodH hh k (fun H => QAdvOpNorm.liftCtrl G alg (X H) b) := by
  simp only [liftCtrl_eq_blk]
  refine good_blk G alg (fun H aw => if b aw then X H else 1) (fun aw => ?_)
  by_cases hb : b aw = true
  · simp only [hb, if_true]; exact hX
  · simp only [hb]; exact (GoodH.const (hh := hh) (1 : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)).mono
      (Nat.zero_le _)

lemma good_advRunTo (k : ℕ) : GoodH hh k (fun H => QAdvOpNorm.advRunTo G alg H k) := by
  induction k with
  | zero => exact GoodH.const _
  | succ k ih =>
    have h1 : GoodH hh 1 (fun H => QAdvOpNorm.liftCtrl G alg (G.iface.run H) (alg.ctrl k)) :=
      good_liftCtrl G alg (good_runTo (hh := hh) G.iface 1) (alg.ctrl k)
    have := ((GoodH.const (hh := hh) (liftA G alg (alg.U (k+1)))).mul h1).mul ih
    exact this.mono (by omega)

lemma good_jointU : GoodH hh (G.TV + alg.t + G.TS) (fun H => QAdvOpNorm.jointU G alg H) := by
  have h1 : GoodH hh G.TV (fun H => QAdvOpNorm.liftG G alg (G.verify.run H)) :=
    good_liftG G alg (good_runTo (hh := hh) G.verify G.TV)
  have h2 := good_advRunTo (hh := hh) G alg alg.t
  have h3 : GoodH hh G.TS (fun H => QAdvOpNorm.liftG G alg (G.sample.run H)) :=
    good_liftG G alg (good_runTo (hh := hh) G.sample G.TS)
  exact (h1.mul h2).mul h3

/-- the isometry `I_A ⊗ |0⟩_rest` -/
def Jmat : Matrix (Full G alg) A ℂ := fun r a => if r.1 = a then restInit G alg r.2 else 0

lemma pulled_general (Y : Matrix (Full G alg) (Full G alg) ℂ) (a a' : A) :
    ((Jmat G alg)ᴴ * Y * Jmat G alg) a a' =
      ∑ r, ∑ r', star (restInit G alg r) * Y (a, r) (a', r') * restInit G alg r' := by
  have hJ : ∀ (y : Full G alg) (b : A),
      (Jmat G alg)ᴴ b y = if y.1 = b then star (restInit G alg y.2) else 0 := by
    intro y b
    simp only [conjTranspose_apply, Jmat]
    split_ifs <;> simp
  have hrow : ∀ x : Full G alg,
      ((Jmat G alg)ᴴ * Y) a x = ∑ r, star (restInit G alg r) * Y (a, r) x := by
    intro x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro r _; rw [hJ]; simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro r _; rw [hJ]; simp [hb]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · simp only [hrow, Jmat, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro b _ hb; apply Finset.sum_eq_zero; intro r _; simp [Jmat, hb]
  · simp

lemma pulledOp_eq (H : Ωs.F) (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    pulledOp G alg H Pr =
      (Jmat G alg)ᴴ * ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) *
        Jmat G alg := by
  ext a a'
  rw [pulled_general]
  rfl

lemma raise_pulledOp (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    RaiseH hh (2 * (G.TS + alg.t + G.TV)) (fun H => pulledOp G alg H Pr) := by
  have hJ := good_jointU (hh := hh) G alg
  have h := (((GoodH.const (hh := hh) (Jmat G alg)ᴴ).mul ((hJ.adj.mul (GoodH.const Pr)).mul hJ)).mul
    (GoodH.const (Jmat G alg))).1
  have heq : (fun H => pulledOp G alg H Pr) = fun H => (Jmat G alg)ᴴ *
      ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) * Jmat G alg := by
    funext H; exact pulledOp_eq G alg H Pr
  rw [heq]
  exact h.mono (by omega)

lemma raise_gameOp : RaiseH hh (2 * (G.TS + alg.t + G.TV)) (fun H => gameOp G alg H) := by
  have h1 := raise_pulledOp (hh := hh) G alg (accProj G alg)
  have h2 := raise_pulledOp (hh := hh) G alg (rejProj G alg)
  intro P v hv
  have e1 := h1 P v hv
  have e2 := h2 P v hv
  unfold gameOp
  rcases hk : G.kind with _ | _
  · simpa only [hk] using e1
  · have heq : act (fun H => match GameKind.decision with
        | .search => pulledOp G alg H (accProj G alg)
        | .decision => (1 / 2 : ℂ) • (pulledOp G alg H (accProj G alg) -
            pulledOp G alg H (rejProj G alg))) v =
        fun p => (1 / 2 : ℂ) * act (fun H => pulledOp G alg H (accProj G alg)) v p +
          (-(1 / 2) : ℂ) * act (fun H => pulledOp G alg H (rejProj G alg)) v p := by
      funext p
      simp only [act, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [heq]
    exact inH_lin _ _ _ _ e1 e2

lemma purOp_mulVec (v : Ωs.F × A → ℂ) :
    purOp G alg *ᵥ v = act (fun H => gameOp G alg H) v := by
  funext p
  simp only [mulVec, dotProduct, purOp, act, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
  · simp

lemma purOp_InL (P : ℕ) (v : Ωs.F × A → ℂ) (hv : InH hh P v) :
    InH hh (P + G.r T) (purOp G alg *ᵥ v) := by
  rw [purOp_mulVec]
  refine (raise_gameOp (hh := hh) G alg P v hv).mono ?_
  have := alg.ht
  simp only [Game.r]; omega

end Lifts

end CY

namespace CY

lemma fix_iff {F : Type} [Fintype F] [DecidableEq F] (K : Submodule ℂ (EuclideanSpace ℂ F))
    {Z : Type} [Fintype Z] [DecidableEq Z] (v : F × Z → ℂ) :
    tensorId Z (projMat K) *ᵥ v = v ↔ ∀ z, (toLp 2 fun H => v (H, z)) ∈ K := by
  constructor
  · intro h z
    have hz : projMat K *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, projMat_mulVec, Submodule.starProjection_eq_self_iff.mpr (h p.2)]

lemma baseL_mono (Ω : BaseModel) {P Q : ℕ} (h : P ≤ Q) : Ω.L P ≤ Ω.L Q := by
  cases Ω with
  | qrom N M hN hM =>
    show funL N M P ≤ funL N M Q
    apply Submodule.span_mono
    rintro _ ⟨D, rfl⟩
    exact ⟨⟨D.1, le_trans D.2 h⟩, rfl⟩
  | qrpm N hN =>
    show permL N P ≤ permL N Q
    apply Submodule.span_mono
    rintro _ ⟨α, rfl⟩
    exact ⟨⟨α.1, α.2.1, le_trans α.2.2 h⟩, rfl⟩

lemma baseL_phase (Ω : BaseModel) (q : Ω.space.X × Fin Ω.space.m) (P : ℕ)
    (f : EuclideanSpace ℂ Ω.space.F) (hf : f ∈ Ω.L P) :
    (toLp 2 (fun H => Ω.space.phase H q * ofLp f H) : EuclideanSpace ℂ Ω.space.F) ∈
      Ω.L (P + 1) := by
  set v : Ω.space.F × Unit → ℂ := fun p => ofLp f p.1
  have hv : tensorId Unit (projMat (Ω.L P)) *ᵥ v = v := (fix_iff _ v).mpr (fun _ => by simpa using hf)
  have key : tensorId Unit (projMat (Ω.L (P + 1))) *ᵥ (Ω.space.purPhaseOp (fun _ => q) *ᵥ v) =
      Ω.space.purPhaseOp (fun _ => q) *ᵥ v := by
    cases Ω with
    | qrom N M hN hM => exact fact_2_2 N M hN hM Unit (fun _ => q) P v hv
    | qrpm N hN => exact fact_2_4 N hN Unit (fun _ => q) P v hv
  have := (fix_iff _ _).mp key ()
  simpa [OracleSpace.purPhaseOp, mulVec_diagonal, v] using this

/-- the base database hierarchy -/
noncomputable def baseHier (Ω : BaseModel) : Hier Ω.space where
  L := Ω.L
  mono := baseL_mono Ω
  phase := baseL_phase Ω

/-! ### the salted hierarchy -/

lemma Dexact_le (Ω : BaseModel) (j : ℕ) : Ω.Dexact j ≤ Ω.L j := by
  unfold BaseModel.Dexact
  split_ifs with h
  · subst h; exact le_rfl
  · exact inf_le_left

lemma L_succ_eq (Ω : BaseModel) (m : ℕ) : Ω.L (m + 1) = Ω.L m ⊔ Ω.Dexact (m + 1) := by
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (baseL_mono Ω (Nat.le_succ m))
  unfold BaseModel.Dexact
  rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, inf_comm]
  exact h.symm

lemma prodVec_update_apply {F : Type} [Fintype F] {K : ℕ} [DecidableEq (Fin K)]
    (v : Fin K → EuclideanSpace ℂ F) (s : Fin K) (w : EuclideanSpace ℂ F) (H : Fin K → F) :
    ofLp (prodVec (Function.update v s w)) H =
      ofLp w (H s) * ∏ t ∈ Finset.univ \ {s}, ofLp (v t) (H t) := by
  unfold prodVec
  rw [PiLp.toLp_apply]
  have : (fun t => ofLp (Function.update v s w t) (H t)) =
      Function.update (fun t => ofLp (v t) (H t)) s (ofLp w (H s)) := by
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ s)]

lemma prodVec_update_add {F : Type} [Fintype F] {K : ℕ} (v : Fin K → EuclideanSpace ℂ F)
    (s : Fin K) (a b : EuclideanSpace ℂ F) :
    prodVec (Function.update v s (a + b)) =
      prodVec (Function.update v s a) + prodVec (Function.update v s b) := by
  ext H
  simp only [PiLp.add_apply]
  rw [prodVec_update_apply, prodVec_update_apply, prodVec_update_apply]
  simp [add_mul]

lemma saltedL_mono (Ω : BaseModel) (K : ℕ) {P Q : ℕ} (h : P ≤ Q) :
    saltedL Ω K P ≤ saltedL Ω K Q := by
  apply Submodule.span_mono
  rintro w ⟨j, v, hj, hv, rfl⟩
  exact ⟨j, v, le_trans hj h, hv, rfl⟩

lemma update_mem_saltedL (Ω : BaseModel) (K : ℕ) (j : Fin K → ℕ)
    (v : Fin K → EuclideanSpace ℂ Ω.space.F) (hv : ∀ t, v t ∈ Ω.Dexact (j t)) (s : Fin K) :
    ∀ m (w : EuclideanSpace ℂ Ω.space.F), w ∈ Ω.L m →
      prodVec (Function.update v s w) ∈ saltedL Ω K (∑ t, Function.update j s m t) := by
  intro m
  induction m with
  | zero =>
    intro w hw
    apply Submodule.subset_span
    refine ⟨Function.update j s 0, Function.update v s w, le_rfl, ?_, rfl⟩
    intro t
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self]
      unfold BaseModel.Dexact; simpa using hw
    · simp only [Function.update_of_ne ht]; exact hv t
  | succ m ih =>
    intro w hw
    rw [L_succ_eq] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [prodVec_update_add]
    refine Submodule.add_mem _ ?_ ?_
    · refine saltedL_mono Ω K ?_ (ih a ha)
      apply Finset.sum_le_sum; intro t _
      by_cases ht : t = s
      · subst ht; simp
      · simp [Function.update_of_ne ht]
    · apply Submodule.subset_span
      refine ⟨Function.update j s (m + 1), Function.update v s b, le_rfl, ?_, rfl⟩
      intro t
      by_cases ht : t = s
      · subst ht; simpa using hb
      · simp only [Function.update_of_ne ht]; exact hv t

lemma sum_update_succ {K : ℕ} (j : Fin K → ℕ) (s : Fin K) :
    ∑ t, Function.update j s (j s + 1) t = ∑ t, j t + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

lemma saltedL_phase (Ω : BaseModel) (K : ℕ)
    (q : (Fin K × Ω.space.X) × Fin Ω.space.m) (P : ℕ)
    (f : EuclideanSpace ℂ (Fin K → Ω.space.F)) (hf : f ∈ saltedL Ω K P) :
    (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H q.1.1) (q.1.2, q.2) * ofLp f H) :
      EuclideanSpace ℂ (Fin K → Ω.space.F)) ∈ saltedL Ω K (P + 1) := by
  obtain ⟨⟨s, x⟩, u⟩ := q
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, v, hj, hv, rfl⟩ := hw
    set g : EuclideanSpace ℂ Ω.space.F :=
      toLp 2 (fun h => Ω.space.phase h (x, u) * ofLp (v s) h) with hg
    have hgL : g ∈ Ω.L (j s + 1) := baseL_phase Ω (x, u) (j s) (v s) (Dexact_le Ω _ (hv s))
    have h1 := update_mem_saltedL Ω K j v hv s (j s + 1) g hgL
    rw [sum_update_succ] at h1
    have h2 : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) *
        ofLp (prodVec v) H) : EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        prodVec (Function.update v s g) := by
      ext H
      rw [prodVec_update_apply]
      simp only [PiLp.toLp_apply, hg]
      unfold prodVec
      rw [PiLp.toLp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
        Finset.sdiff_singleton_eq_erase]
      ring
    rw [h2]
    exact saltedL_mono Ω K (by omega) h1
  | zero =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) *
        ofLp (0 : EuclideanSpace ℂ (Fin K → Ω.space.F)) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) = 0 := by ext H; simp
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) * ofLp (a + b) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp a H) +
        toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp b H) := by
      ext H; simp [mul_add, Pi.add_apply]
    rw [this]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) * ofLp (c • a) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        c • toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp a H) := by
      ext H; simp; ring
    rw [this]; exact Submodule.smul_mem _ _ ha

/-- the salted database hierarchy -/
noncomputable def saltHier (Ω : BaseModel) (K : ℕ) (hK : 0 < K) :
    Hier (saltSpace Ω.space K hK) where
  L := saltedL Ω K
  mono := saltedL_mono Ω K
  phase := fun q P f hf => saltedL_phase Ω K q P f hf

end CY

namespace CY

lemma inH_smul_sum {Ωs : OracleSpace} {hh : Hier Ωs} {P : ℕ} {Z ι : Type} [Fintype ι]
    (c : ℂ) (w : ι → Ωs.F × Z → ℂ) (hw : ∀ s, InH hh P (w s)) :
    InH hh P (c • ∑ s, w s) := by
  intro z
  have : (toLp 2 (fun H => (c • ∑ s, w s) (H, z)) : EuclideanSpace ℂ Ωs.F) =
      c • ∑ s, (toLp 2 (fun H => w s (H, z)) : EuclideanSpace ℂ Ωs.F) := by
    ext H; simp [Finset.sum_apply]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => hw s z)

lemma inH_smul_sum_mulVec {Ωs : OracleSpace} {hh : Hier Ωs} {Q : ℕ} {A ι : Type} [Fintype A]
    [Fintype ι] (c : ℂ) (Ms : ι → Matrix (Ωs.F × A) (Ωs.F × A) ℂ) (v : Ωs.F × A → ℂ)
    (h : ∀ s, InH hh Q (Ms s *ᵥ v)) : InH hh Q ((c • ∑ s, Ms s) *ᵥ v) := by
  have heq : (c • ∑ s, Ms s) *ᵥ v = c • ∑ s, (Ms s *ᵥ v) := by
    funext p
    simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro q _; ring
  rw [heq]
  exact inH_smul_sum c _ h

end CY

/-- Lemma B.1 (arXiv:2609.37467v1, p. 42). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (T : ℕ) :
    (∀ (K : ℕ) (hK : 0 < K) (A : Type) [Fintype A] [DecidableEq A]
      (alg : OnlineAlg (SaltPub G K) T A), alg.WF → ∀ (P : ℕ)
      (v : (Fin K → Ω.space.F) × A → ℂ), tensorId A (saltedProjLe Ω K P) *ᵥ v = v →
        tensorId A (saltedProjLe Ω K (P + G.r T)) *ᵥ (avgSaltOp G K hK alg *ᵥ v) =
          avgSaltOp G K hK alg *ᵥ v) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
      ∀ (P : ℕ) (v : Ω.space.F × A → ℂ), tensorId A (Ω.projLe P) *ᵥ v = v →
        tensorId A (Ω.projLe (P + G.r T)) *ᵥ (purOp G alg *ᵥ v) = purOp G alg *ᵥ v) := by
  constructor
  · intro K hK A _ _ alg _ P v hv
    have hv' : CY.InH (CY.saltHier Ω K hK) P v := (CY.inH_iff (CY.saltHier Ω K hK) P v).mp hv
    have hs : ∀ s : Fin K, CY.InH (CY.saltHier Ω K hK) (P + G.r T)
        (purOp (saltedFixed G K hK s) alg *ᵥ v) := fun s =>
      CY.purOp_InL (hh := CY.saltHier Ω K hK) (saltedFixed G K hK s) alg P v hv'
    exact (CY.inH_iff (CY.saltHier Ω K hK) (P + G.r T) _).mpr
      (CY.inH_smul_sum_mulVec (1 / (K : ℂ)) (fun s => purOp (saltedFixed G K hK s) alg) v hs)
  · intro A _ _ alg _ P v hv
    exact (CY.inH_iff (CY.baseHier Ω) (P + G.r T) _).mpr
      (CY.purOp_InL (hh := CY.baseHier Ω) G alg P v ((CY.inH_iff (CY.baseHier Ω) P v).mp hv))
