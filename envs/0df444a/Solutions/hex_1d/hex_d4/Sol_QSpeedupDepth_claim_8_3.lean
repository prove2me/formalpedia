-- Prove2me | solution 1 for QSpeedupDepth.claim_8_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:26:04.950729+00:00
-- url     : https://prove2.me/submissions/8a8b5a57-7679-4973-b1b1-5706f9e94d7d

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_e3.hex_a6.Def_QSpeedupDepth_Conjectures
import Theorems.hex_cd.hex_7e.Thm_QSpeedupDepth_claim_8_1

set_option autoImplicit false

open QSpeedupDepth

namespace C83

open Matrix ParallelQueryAlg
open scoped Kronecker

/-! ## Generic: matrices and isometries on `EuclideanSpace` -/

section LIE
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma norm_sq_eq {κ : Type} [Fintype κ] (w : EuclideanSpace ℂ κ) : ‖w‖ ^ 2 = ∑ b, ‖w b‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)]

lemma norm_sq_eq_dot {κ : Type} [Fintype κ] (f : κ → ℂ) :
    ((∑ b, ‖f b‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ f := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.conj_mul']

lemma unitary_dot (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (f : ι → ℂ) :
    star (M *ᵥ f) ⬝ᵥ (M *ᵥ f) = star f ⬝ᵥ f := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, hM, Matrix.vecMul_one]

/-- The linear isometry equivalence `w ↦ M w` of a unitary matrix. -/
noncomputable def lieOf (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun w := WithLp.toLp 2 (M *ᵥ WithLp.ofLp w)
  invFun w := WithLp.toLp 2 (Mᴴ *ᵥ WithLp.ofLp w)
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]
  left_inv w := by
    simp only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, WithLp.toLp_ofLp]
  right_inv w := by
    have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
    simp only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hM', Matrix.one_mulVec, WithLp.toLp_ofLp]
  norm_map' w := by
    have h1 := norm_sq_eq_dot (M *ᵥ WithLp.ofLp w)
    have h2 := norm_sq_eq_dot (WithLp.ofLp w)
    rw [unitary_dot M hM] at h1
    have h3 : (∑ b, ‖(M *ᵥ WithLp.ofLp w) b‖ ^ 2 : ℝ) = ∑ b, ‖(WithLp.ofLp w) b‖ ^ 2 := by
      exact_mod_cast h1.trans h2.symm
    have e1 : ‖(WithLp.toLp 2 (M *ᵥ WithLp.ofLp w) : EuclideanSpace ℂ ι)‖ ^ 2 =
        ∑ b, ‖(M *ᵥ WithLp.ofLp w) b‖ ^ 2 := norm_sq_eq _
    have e2 : ‖w‖ ^ 2 = ∑ b, ‖(WithLp.ofLp w) b‖ ^ 2 := norm_sq_eq w
    have e3 := e1.trans (h3.trans e2.symm)
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp e3

lemma lieOf_apply (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (w : EuclideanSpace ℂ ι) (b : ι) :
    (lieOf M hM w) b = (M *ᵥ WithLp.ofLp w) b := rfl

/-- The matrix of a linear map on `EuclideanSpace`. -/
noncomputable def matOf (V : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun b b' => (V (EuclideanSpace.single b' 1)) b

lemma matOf_mulVec (V : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ ι) :
    matOf V *ᵥ WithLp.ofLp w = WithLp.ofLp (V w) := by
  have hw : w = ∑ b', (WithLp.ofLp w b') • EuclideanSpace.single b' (1 : ℂ) := by
    ext b
    simp [PiLp.single_apply, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  ext b
  simp only [map_sum, map_smul, Matrix.mulVec, dotProduct, matOf, Matrix.of_apply]
  simp [Finset.sum_apply, mul_comm]

lemma matOf_unitary (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (matOf V.toLinearEquiv.toLinearMap)ᴴ * matOf V.toLinearEquiv.toLinearMap = 1 := by
  ext b1 b2
  have h := V.inner_map_map (EuclideanSpace.single b1 (1 : ℂ)) (EuclideanSpace.single b2 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, matOf, Matrix.of_apply, Matrix.one_apply]
  have h2 : ∑ b, star ((V (EuclideanSpace.single b1 (1 : ℂ))) b) *
      (V (EuclideanSpace.single b2 (1 : ℂ))) b =
      (starRingEnd ℂ) 1 * (EuclideanSpace.single b2 (1 : ℂ)).ofLp b1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [RCLike.star_def, mul_comm]
  calc (∑ j, star ((V.toLinearEquiv.toLinearMap (EuclideanSpace.single b1 (1 : ℂ))).ofLp j) *
        (V.toLinearEquiv.toLinearMap (EuclideanSpace.single b2 (1 : ℂ))).ofLp j)
      = ∑ b, star ((V (EuclideanSpace.single b1 (1 : ℂ))) b) *
          (V (EuclideanSpace.single b2 (1 : ℂ))) b := rfl
    _ = (starRingEnd ℂ) 1 * (EuclideanSpace.single b2 (1 : ℂ)).ofLp b1 := h2
    _ = if b1 = b2 then 1 else 0 := by simp [PiLp.single_apply, eq_comm]

end LIE

section Norms
variable {N t d : ℕ}

lemma norm_oracle {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  have hph : ∀ b : QBasis N t anc, ‖phase x b‖ = 1 := by
    intro b
    unfold phase
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs <;> simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [oracle, PiLp.toLp_apply, norm_mul, hph, one_mul]

lemma norm_preAux (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (j : ℕ) (h : j < d), ‖A.preAux x j h‖ = 1
  | 0, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map]
      exact A.init_norm
  | j + 1, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map, norm_oracle]
      exact norm_preAux A x j (Nat.lt_of_succ_lt h)

end Norms

/-! ## Sequentialization: a `T`-parallel `d`-round algorithm as a `1`-parallel `dT`-round one -/

section Seq
variable {N T d : ℕ}

/-- The phase of one register. -/
def ph (x : Cube N) (r : RegBasis N) : ℂ := if (x r.1 && r.2) then -1 else 1

lemma norm_ph (x : Cube N) (r : RegBasis N) : ‖ph x r‖ = 1 := by
  unfold ph; split_ifs <;> simp

/-- Work register × the registers and ancilla of the simulated algorithm. -/
abbrev Big (N T anc : ℕ) := RegBasis N × QBasis N T anc

/-- Swap the work register with register `p`. -/
def swp {anc : ℕ} (p : Fin T) : Big N T anc ≃ Big N T anc where
  toFun z := (z.2.1 p, (Function.update z.2.1 p z.1, z.2.2))
  invFun z := (z.2.1 p, (Function.update z.2.1 p z.1, z.2.2))
  left_inv z := by
    obtain ⟨w, regs, a⟩ := z
    simp
  right_inv z := by
    obtain ⟨w, regs, a⟩ := z
    simp

lemma swp_apply {anc : ℕ} (p : Fin T) (z : Big N T anc) :
    swp p z = (z.2.1 p, (Function.update z.2.1 p z.1, z.2.2)) := rfl

lemma swp_symm_apply {anc : ℕ} (p : Fin T) (z : Big N T anc) : (swp p).symm z = swp p z := rfl

/-- Size of the ancilla of the sequential algorithm. -/
noncomputable def ancS (N T anc : ℕ) : ℕ := Fintype.card (QBasis N T anc)

noncomputable def tau (N T anc : ℕ) : QBasis N 1 (ancS N T anc) ≃ Big N T anc :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) (RegBasis N)) (Fintype.equivFin (QBasis N T anc)).symm

lemma tau_fst (N T anc : ℕ) (b : QBasis N 1 (ancS N T anc)) : (tau N T anc b).1 = b.1 0 := rfl

noncomputable def T0 (N T anc : ℕ) :
    QState N 1 (ancS N T anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Big N T anc) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (tau N T anc)

lemma T0_apply (N T anc : ℕ) (v : QState N 1 (ancS N T anc)) (z : Big N T anc) :
    (T0 N T anc v) z = v ((tau N T anc).symm z) := rfl

lemma T0_apply' (N T anc : ℕ) (v : QState N 1 (ancS N T anc)) (b : QBasis N 1 (ancS N T anc)) :
    v b = (T0 N T anc v) (tau N T anc b) := by
  rw [T0_apply, Equiv.symm_apply_apply]

noncomputable def permE {κ : Type} [Fintype κ] (π : κ ≃ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π

lemma permE_apply {κ : Type} [Fintype κ] (π : κ ≃ κ) (h : EuclideanSpace ℂ κ) (z : κ) :
    (permE π h) z = h (π.symm z) := rfl

/-- The base value of the work register. -/
def r0 (hN : 1 ≤ N) : RegBasis N := (⟨0, hN⟩, false)

noncomputable def emb {anc : ℕ} (hN : 1 ≤ N) (v : QState N T anc) : EuclideanSpace ℂ (Big N T anc) :=
  WithLp.toLp 2 (fun z => if z.1 = r0 hN then v z.2 else 0)

lemma emb_apply {anc : ℕ} (hN : 1 ≤ N) (v : QState N T anc) (z : Big N T anc) :
    emb hN v z = if z.1 = r0 hN then v z.2 else 0 := rfl

noncomputable def sl {anc : ℕ} (hN : 1 ≤ N) (h : EuclideanSpace ℂ (Big N T anc)) : QState N T anc :=
  WithLp.toLp 2 (fun b => h (r0 hN, b))

lemma sl_emb {anc : ℕ} (hN : 1 ≤ N) (v : QState N T anc) : sl hN (emb hN v) = v := by
  ext b
  simp [sl, emb]

lemma norm_emb {anc : ℕ} (hN : 1 ≤ N) (v : QState N T anc) : ‖emb hN v‖ = ‖v‖ := by
  have h : ‖emb hN v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, Fintype.sum_prod_type]
    simp only [emb_apply]
    rw [Finset.sum_eq_single (r0 hN)]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp h

lemma norm_sl_le {anc : ℕ} (hN : 1 ≤ N) (h : EuclideanSpace ℂ (Big N T anc)) : ‖sl hN h‖ ≤ ‖h‖ := by
  have h2 : ‖sl hN h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    have e : ∑ z : Big N T anc, ‖h z‖ ^ 2 = ∑ w : RegBasis N, ∑ b : QBasis N T anc, ‖h (w, b)‖ ^ 2 :=
      Fintype.sum_prod_type _
    rw [e]
    have := Finset.single_le_sum (f := fun w : RegBasis N => ∑ b : QBasis N T anc, ‖h (w, b)‖ ^ 2)
      (fun w _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ (r0 hN))
    exact this
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num) |>.mp h2

/-- `1 ⊗ V` on the big space. -/
noncomputable def liftU {anc : ℕ} (V : QState N T anc ≃ₗᵢ[ℂ] QState N T anc) :
    EuclideanSpace ℂ (Big N T anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Big N T anc) :=
  lieOf ((1 : Matrix (RegBasis N) (RegBasis N) ℂ) ⊗ₖ matOf V.toLinearEquiv.toLinearMap) (by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_one, one_mul,
      matOf_unitary, Matrix.one_kronecker_one])

lemma liftU_emb {anc : ℕ} (hN : 1 ≤ N) (V : QState N T anc ≃ₗᵢ[ℂ] QState N T anc)
    (v : QState N T anc) : liftU V (emb hN v) = emb hN (V v) := by
  ext z
  rw [liftU, lieOf_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (r0 hN)]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, emb_apply, if_true]
    by_cases hz : z.1 = r0 hN
    · simp only [hz, if_true, one_mul]
      have hV := congrFun (matOf_mulVec V.toLinearEquiv.toLinearMap v) z.2
      simp only [Matrix.mulVec, dotProduct] at hV
      rw [hV]
      rfl
    · simp [hz]
  · intro w _ hw
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [emb_apply, hw]
  · simp

/-- Partial oracle: phases of the registers `q < p` only. -/
noncomputable def pOr {anc : ℕ} (x : Cube N) (p : ℕ) (v : QState N T anc) : QState N T anc :=
  WithLp.toLp 2 (fun b => (∏ q ∈ Finset.univ.filter (fun q : Fin T => q.val < p), ph x (b.1 q)) * v b)

lemma pOr_zero {anc : ℕ} (x : Cube N) (v : QState N T anc) : pOr x 0 v = v := by
  ext b
  simp [pOr]

lemma pOr_T {anc : ℕ} (x : Cube N) (v : QState N T anc) : pOr x T v = oracle x v := by
  ext b
  simp only [pOr, oracle, PiLp.toLp_apply, phase]
  congr 1
  rw [Finset.filter_true_of_mem (fun q _ => q.isLt)]
  rfl

lemma norm_pOr_apply {anc : ℕ} (x : Cube N) (p : ℕ) (v : QState N T anc) (b : QBasis N T anc) :
    ‖(pOr x p v) b‖ = ‖v b‖ := by
  simp only [pOr, PiLp.toLp_apply, norm_mul, norm_prod, norm_ph, Finset.prod_const_one, one_mul]

lemma oracle_step {anc : ℕ} (hN : 1 ≤ N) (x : Cube N) (p : Fin T) (v : QState N T anc)
    (z : Big N T anc) :
    ph x z.1 * (emb hN (pOr x p.val v)) (swp p z) = (emb hN (pOr x (p.val + 1) v)) (swp p z) := by
  obtain ⟨w, regs, a⟩ := z
  simp only [swp_apply, emb_apply, pOr, PiLp.toLp_apply]
  split_ifs with h
  · rw [← mul_assoc]
    congr 1
    have hset : Finset.univ.filter (fun q : Fin T => q.val < p.val + 1) =
        insert p (Finset.univ.filter (fun q : Fin T => q.val < p.val)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.prod_insert (by simp)]
    simp [Function.update_self]
  · simp

lemma T0_oracle {anc : ℕ} (x : Cube N) (v : QState N 1 (ancS N T anc)) (z : Big N T anc) :
    (T0 N T anc (oracle x v)) z = ph x z.1 * (T0 N T anc v) z := by
  rw [T0_apply, T0_apply]
  simp only [oracle, PiLp.toLp_apply, phase]
  congr 1
  rw [Fin.prod_univ_one]
  rfl

noncomputable def embL {anc : ℕ} (hN : 1 ≤ N) : QState N T anc →ₗ[ℂ] EuclideanSpace ℂ (Big N T anc) where
  toFun := emb hN
  map_add' u v := by
    ext z
    simp only [emb_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    ext z
    simp only [emb_apply, PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

noncomputable def slL {anc : ℕ} (hN : 1 ≤ N) : EuclideanSpace ℂ (Big N T anc) →ₗ[ℂ] QState N T anc where
  toFun := sl hN
  map_add' u v := by
    ext b
    simp [sl]
  map_smul' c u := by
    ext b
    simp [sl]

/-- The isometry applied before sub-query `j` (round `j / T`, register `j % T`). -/
noncomputable def Uj (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (j : ℕ) (hj : j / T < d) :
    EuclideanSpace ℂ (Big N T B.anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Big N T B.anc) :=
  if j % T = 0 then
    if j = 0 then (liftU (B.U ⟨j / T, hj⟩)).trans (permE (swp ⟨0, hT⟩).symm)
    else ((permE (swp ⟨T - 1, by omega⟩)).trans (liftU (B.U ⟨j / T, hj⟩))).trans
      (permE (swp ⟨0, hT⟩).symm)
  else (permE (swp ⟨j % T - 1, by have := Nat.mod_lt j (show T > 0 by omega); omega⟩)).trans
      (permE (swp ⟨j % T, Nat.mod_lt j (by omega)⟩).symm)

/-- The final measurement of the sequential algorithm. -/
noncomputable def M0seq (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    QState N 1 (ancS N T B.anc) →ₗ[ℂ] QState N 1 (ancS N T B.anc) :=
  (T0 N T B.anc).symm.toLinearEquiv.toLinearMap ∘ₗ embL hN ∘ₗ B.M0 ∘ₗ slL hN ∘ₗ
    (permE (swp (anc := B.anc) ⟨T - 1, by omega⟩)).toLinearEquiv.toLinearMap ∘ₗ
    (T0 N T B.anc).toLinearEquiv.toLinearMap

lemma M0seq_apply (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (v : QState N 1 (ancS N T B.anc)) :
    M0seq B hT hN v = (T0 N T B.anc).symm (emb hN (B.M0 (sl hN
      (permE (swp (anc := B.anc) ⟨T - 1, by omega⟩) (T0 N T B.anc v))))) := rfl

/-- The sequential simulation of `B`. -/
noncomputable def seqAlg (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    ParallelQueryAlg N 1 (d * T) where
  anc := ancS N T B.anc
  init := (T0 N T B.anc).symm (emb hN B.init)
  init_norm := by rw [LinearIsometryEquiv.norm_map, norm_emb, B.init_norm]
  U := fun j => ((T0 N T B.anc).trans
    (Uj B hT j.val ((Nat.div_lt_iff_lt_mul (by omega)).mpr j.isLt))).trans (T0 N T B.anc).symm
  M0 := M0seq B hT hN
  M0_contr := fun v => by
    rw [M0seq_apply, LinearIsometryEquiv.norm_map, norm_emb]
    calc _ ≤ ‖sl hN (permE (swp (anc := B.anc) ⟨T - 1, by omega⟩) (T0 N T B.anc v))‖ :=
          B.M0_contr _
      _ ≤ ‖permE (swp (anc := B.anc) ⟨T - 1, by omega⟩) (T0 N T B.anc v)‖ := norm_sl_le hN _
      _ = ‖v‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

lemma seq_U_apply (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (j : Fin (d * T))
    (v : QState N 1 (ancS N T B.anc)) :
    T0 N T B.anc ((seqAlg B hT hN).U j v) =
      Uj B hT j.val ((Nat.div_lt_iff_lt_mul (by omega)).mpr j.isLt) (T0 N T B.anc v) := by
  show T0 N T B.anc ((T0 N T B.anc).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma oracle_perm {anc : ℕ} (hN : 1 ≤ N) (x : Cube N) (p : Fin T) (w : QState N 1 (ancS N T anc))
    (v : QState N T anc) (hw : T0 N T anc w = permE (swp p).symm (emb hN (pOr x p.val v))) :
    T0 N T anc (oracle x w) = permE (swp p).symm (emb hN (pOr x (p.val + 1) v)) := by
  ext z
  rw [T0_oracle, hw, permE_apply, permE_apply]
  simp only [Equiv.symm_symm]
  exact oracle_step hN x p v z

lemma Uj_zero (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hj : 0 / T < d) :
    Uj B hT 0 hj = (liftU (B.U ⟨0 / T, hj⟩)).trans (permE (swp ⟨0, hT⟩).symm) := by
  unfold Uj
  rw [if_pos (Nat.zero_mod T), if_pos rfl]

lemma Uj_inner (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (j : ℕ) (hj : j / T < d) (p : ℕ)
    (hp : p < T) (hm : j % T = p) (hp0 : p ≠ 0) :
    Uj B hT j hj = (permE (swp ⟨p - 1, by omega⟩)).trans (permE (swp ⟨p, hp⟩).symm) := by
  subst hm
  unfold Uj
  rw [if_neg hp0]

lemma Uj_bd (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (j : ℕ) (hj : j / T < d) (r : ℕ)
    (hr : r < d) (hm : j % T = 0) (hj0 : j ≠ 0) (hq : j / T = r) :
    Uj B hT j hj = ((permE (swp ⟨T - 1, by omega⟩)).trans (liftU (B.U ⟨r, hr⟩))).trans
      (permE (swp ⟨0, hT⟩).symm) := by
  subst hq
  unfold Uj
  rw [if_pos hm, if_neg hj0]

lemma permE_permE_symm {κ : Type} [Fintype κ] (π : κ ≃ κ) (h : EuclideanSpace ℂ κ) :
    permE π (permE π.symm h) = h := by
  ext z
  rw [permE_apply, permE_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

lemma mod_div_of_eq (T r p : ℕ) (hp : p < T) : (T * r + p) % T = p ∧ (T * r + p) / T = r := by
  have hT : 0 < T := by omega
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.add_mul_div_left _ _ hT,
    Nat.div_eq_of_lt hp, zero_add]
  exact ⟨rfl, rfl⟩

lemma seq_preAux (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (x : Cube N) :
    ∀ (j : ℕ) (h : j < d * T) (r p : ℕ) (hr : r < d) (hp : p < T), j = T * r + p →
      T0 N T B.anc ((seqAlg B hT hN).preAux x j h) =
        permE (swp ⟨p, hp⟩).symm (emb hN (pOr x p (B.preAux x r hr)))
  | 0, h, r, p, hr, hp, hj => by
      have hr0 : r = 0 := by
        by_contra hr0
        have : 1 ≤ T * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hr0)
        omega
      have hp0 : p = 0 := by omega
      subst hr0 hp0
      simp only [preAux]
      refine (seq_U_apply B hT hN ⟨0, h⟩ _).trans ?_
      show Uj B hT 0 _ (T0 N T B.anc ((T0 N T B.anc).symm (emb hN B.init))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, Uj_zero]
      have e : (⟨0 / T, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩ : Fin d) = ⟨0, hr⟩ :=
        Fin.ext (Nat.zero_div T)
      rw [LinearIsometryEquiv.trans_apply, liftU_emb, pOr_zero, e]
  | j + 1, h, r', p', hr', hp', hj' => by
      have hT0 : 0 < T := by omega
      have hmd := mod_div_of_eq T r' p' hp'
      rw [← hj'] at hmd
      by_cases hp0 : p' = 0
      · subst hp0
        have hr1 : 1 ≤ r' := by
          by_contra hc
          have : r' = 0 := by omega
          subst this
          omega
        obtain ⟨r, rfl⟩ : ∃ r, r' = r + 1 := ⟨r' - 1, by omega⟩
        have hjr : j = T * r + (T - 1) := by
          have : T * (r + 1) = T * r + T := by ring
          omega
        have IH := seq_preAux B hT hN x j (by omega) r (T - 1) (by omega) (by omega) hjr
        have hO := oracle_perm hN x ⟨T - 1, by omega⟩ _ _ IH
        simp only [preAux]
        refine (seq_U_apply B hT hN ⟨j + 1, h⟩ _).trans ?_
        refine (congrArg (Uj B hT (j + 1) ((Nat.div_lt_iff_lt_mul (by omega)).mpr h)) hO).trans ?_
        rw [Uj_bd B hT (j + 1) _ (r + 1) hr' hmd.1 (by omega) hmd.2]
        simp only [LinearIsometryEquiv.trans_apply, permE_permE_symm]
        have hT1 : T - 1 + 1 = T := by omega
        simp only [hT1, pOr_T, liftU_emb, pOr_zero]
      · have hjr : j = T * r' + (p' - 1) := by omega
        have IH := seq_preAux B hT hN x j (by omega) r' (p' - 1) hr' (by omega) hjr
        have hO := oracle_perm hN x ⟨p' - 1, by omega⟩ _ _ IH
        simp only [preAux]
        refine (seq_U_apply B hT hN ⟨j + 1, h⟩ _).trans ?_
        refine (congrArg (Uj B hT (j + 1) ((Nat.div_lt_iff_lt_mul (by omega)).mpr h)) hO).trans ?_
        rw [Uj_inner B hT (j + 1) _ p' hp' hmd.1 hp0]
        simp only [LinearIsometryEquiv.trans_apply, permE_permE_symm]
        have hp1 : p' - 1 + 1 = p' := by omega
        simp only [hp1]

lemma seq_final (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (hd : 1 ≤ d) (x : Cube N) :
    T0 N T B.anc ((seqAlg B hT hN).finalState x) =
      permE (swp ⟨T - 1, by omega⟩).symm (emb hN (B.finalState x)) := by
  have hdT : 1 ≤ d * T := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hj : d * T - 1 = T * (d - 1) + (T - 1) := by
    have : d * T = T * (d - 1) + T := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    omega
  have IH := seq_preAux B hT hN x (d * T - 1) (by omega) (d - 1) (T - 1) (by omega) (by omega) hj
  have hO := oracle_perm hN x ⟨T - 1, by omega⟩ _ _ IH
  have hfin : (seqAlg B hT hN).finalState x =
      oracle x ((seqAlg B hT hN).preAux x (d * T - 1) (by omega)) := by
    unfold finalState
    rw [if_pos hdT]
    unfold psi
    rw [dif_pos ⟨hdT, le_refl _⟩]
  have hBfin : B.finalState x = oracle x (B.preAux x (d - 1) (by omega)) := by
    unfold finalState
    rw [if_pos hd]
    unfold psi
    rw [dif_pos ⟨hd, le_refl _⟩]
  rw [hfin]
  refine hO.trans ?_
  have hT1 : T - 1 + 1 = T := by omega
  simp only [hT1, pOr_T, hBfin]

lemma seq_acc (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (hd : 1 ≤ d) (x : Cube N) :
    (seqAlg B hT hN).acc x = B.acc x := by
  unfold acc
  show ‖(T0 N T B.anc).symm (emb hN (B.M0 (sl hN (permE (swp (anc := B.anc) ⟨T - 1, by omega⟩)
    (T0 N T B.anc ((seqAlg B hT hN).finalState x))))))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, norm_emb]
  have h2 : sl hN (permE (swp (anc := B.anc) ⟨T - 1, by omega⟩)
      (T0 N T B.anc ((seqAlg B hT hN).finalState x))) = B.finalState x := by
    rw [seq_final B hT hN hd x, permE_permE_symm, sl_emb]
  rw [h2]

lemma seq_deltaAR (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    (seqAlg B hT hN).deltaAR = B.deltaAR := by
  simp only [deltaAR, prSet, AccSet, RejSet, seq_acc B hT hN hd]

lemma mem_qset_one {anc : ℕ} (b : QBasis N 1 anc) (i : Fin N) : i ∈ qset b ↔ (b.1 0).1 = i := by
  simp only [qset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rwa [Subsingleton.elim j 0] at hj
  · intro h
    exact ⟨0, h⟩

lemma seq_w_le (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (i : Fin N) (j : ℕ)
    (hj1 : 1 ≤ j) (hjd : j ≤ d * T) (x : Cube N) :
    (seqAlg B hT hN).w i j x ≤ B.w i ((j - 1) / T + 1) x := by
  have hT0 : 0 < T := by omega
  set r := (j - 1) / T with hrdef
  set p := (j - 1) % T with hpdef
  have hjr : j - 1 = T * r + p := (Nat.div_add_mod (j - 1) T).symm
  have hr : r < d := (Nat.div_lt_iff_lt_mul hT0).mpr (by omega)
  have hp : p < T := Nat.mod_lt _ hT0
  have IH := seq_preAux B hT hN x (j - 1) (by omega) r p hr hp hjr
  have hpsi : (seqAlg B hT hN).psi j x = (seqAlg B hT hN).preAux x (j - 1) (by omega) := by
    unfold psi
    rw [dif_pos ⟨hj1, hjd⟩]
  have hBpsi : B.psi (r + 1) x = B.preAux x r hr := by
    unfold psi
    rw [dif_pos ⟨Nat.succ_le_succ (Nat.zero_le r), Nat.succ_le_of_lt hr⟩]
    rfl
  unfold w
  rw [hpsi, hBpsi]
  set v := (seqAlg B hT hN).preAux x (j - 1) (by omega) with hv
  set Y := pOr x p (B.preAux x r hr) with hY
  -- the work register carries register `p`
  have key : ∑ b ∈ Finset.univ.filter (fun b : QBasis N 1 (ancS N T B.anc) => i ∈ qset b),
      ‖v b‖ ^ 2 = ∑ b ∈ Finset.univ.filter (fun b : QBasis N T B.anc => (b.1 ⟨p, hp⟩).1 = i),
      ‖Y b‖ ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have h1 : ∀ b : QBasis N 1 (ancS N T B.anc), (if i ∈ qset b then ‖v b‖ ^ 2 else 0) =
        (fun z : Big N T B.anc => if z.1.1 = i then ‖emb hN Y (swp ⟨p, hp⟩ z)‖ ^ 2 else 0)
          (tau N T B.anc b) := by
      intro b
      simp only [mem_qset_one, tau_fst]
      rw [T0_apply' N T B.anc v b, IH, permE_apply, Equiv.symm_symm]
      rfl
    rw [Fintype.sum_congr _ _ h1]
    rw [Fintype.sum_equiv (tau N T B.anc) _
      (fun z : Big N T B.anc => if z.1.1 = i then ‖emb hN Y (swp ⟨p, hp⟩ z)‖ ^ 2 else 0)
      (fun _ => rfl)]
    rw [← Fintype.sum_equiv (swp (anc := B.anc) ⟨p, hp⟩)
      (fun z => (fun z : Big N T B.anc => if z.1.1 = i then ‖emb hN Y (swp ⟨p, hp⟩ z)‖ ^ 2 else 0)
        (swp ⟨p, hp⟩ z)) _ (fun _ => rfl)]
    have hinv : ∀ z : Big N T B.anc, swp (anc := B.anc) ⟨p, hp⟩ (swp ⟨p, hp⟩ z) = z :=
      fun z => (swp ⟨p, hp⟩).left_inv z
    simp only [hinv]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (r0 hN)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp [swp_apply, emb_apply]
    · intro w _ hw
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [swp_apply, emb_apply, hw]
    · simp
  show ∑ b ∈ Finset.univ.filter (fun b : QBasis N 1 (ancS N T B.anc) => i ∈ qset b),
      ‖v b‖ ^ 2 ≤ _
  rw [key]
  calc ∑ b ∈ Finset.univ.filter (fun b : QBasis N T B.anc => (b.1 ⟨p, hp⟩).1 = i), ‖Y b‖ ^ 2
      = ∑ b ∈ Finset.univ.filter (fun b : QBasis N T B.anc => (b.1 ⟨p, hp⟩).1 = i),
          ‖(B.preAux x r hr) b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hY, norm_pOr_apply]
    _ ≤ ∑ b ∈ Finset.univ.filter (fun b : QBasis N T B.anc => i ∈ qset b),
          ‖(B.preAux x r hr) b‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          simp only [qset, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨p, hp⟩, hb⟩
        · intro b _ _
          exact sq_nonneg _

lemma sum_blocks (g : ℕ → ℝ) (T : ℕ) (hT : 0 < T) (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 (d * T), g ((j - 1) / T + 1) = T * ∑ r ∈ Finset.Icc 1 d, g r := by
  have hIcc : ∀ n, Finset.Icc 1 n = Finset.Ioc 0 n := by
    intro n
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simp only [hIcc]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show (d + 1) * T = d * T + T by ring]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (d * T)) (Nat.le_add_right (d * T) T)]
    rw [ih, Finset.sum_Ioc_succ_top (Nat.zero_le d)]
    have hblock : ∑ j ∈ Finset.Ioc (d * T) (d * T + T), g ((j - 1) / T + 1) =
        ∑ _j ∈ Finset.Ioc (d * T) (d * T + T), g (d + 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Ioc.mp hj
      have h1 : (d + 1) * T = d * T + T := by ring
      have : (j - 1) / T = d := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]
    rw [hblock, Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
    ring

lemma seq_W_le (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (i : Fin N) (x : Cube N) :
    (seqAlg B hT hN).W i x ≤ T * B.W i x := by
  unfold W
  calc ∑ j ∈ Finset.Icc 1 (d * T), (seqAlg B hT hN).w i j x
      ≤ ∑ j ∈ Finset.Icc 1 (d * T), B.w i ((j - 1) / T + 1) x :=
        Finset.sum_le_sum fun j hj => by
          have := Finset.mem_Icc.mp hj
          exact seq_w_le B hT hN i j this.1 this.2 x
    _ = T * ∑ r ∈ Finset.Icc 1 d, B.w i r x := sum_blocks (fun r => B.w i r x) T (by omega) d

lemma seq_EW_le (B : ParallelQueryAlg N T d) (hT : 1 ≤ T) (hN : 1 ≤ N) (i : Fin N) :
    (seqAlg B hT hN).EW i ≤ T * B.EW i := by
  unfold EW EX
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => seq_W_le B hT hN i x

end Seq

/-! ## Elementary facts -/

section Facts
variable {N t d : ℕ}

lemma norm_finalState (A : ParallelQueryAlg N t d) (x : Cube N) : ‖A.finalState x‖ = 1 := by
  unfold finalState
  split_ifs with h
  · rw [norm_oracle]
    unfold psi
    rw [dif_pos ⟨h, le_refl d⟩]
    exact norm_preAux A x _ _
  · exact A.init_norm

lemma acc_bounds (A : ParallelQueryAlg N t d) (x : Cube N) : 0 ≤ A.acc x ∧ A.acc x ≤ 1 := by
  unfold acc
  refine ⟨sq_nonneg _, ?_⟩
  have h1 := A.M0_contr (A.finalState x)
  rw [norm_finalState] at h1
  have h0 := norm_nonneg (A.M0 (A.finalState x))
  nlinarith

open Classical in
lemma prX_mono (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx)

lemma prX_nonneg (P : Cube N → Prop) : 0 ≤ prX P := by
  classical
  unfold prX; positivity

lemma prX_le_one (P : Cube N → Prop) : prX P ≤ 1 := by
  classical
  unfold prX
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_le_one h2]
  have h3 : ((Finset.univ.filter P).card : ℝ) ≤ (Fintype.card (Cube N) : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  have h4 : (Fintype.card (Cube N) : ℝ) = 2 ^ N := by simp
  linarith

lemma EX_acc_bounds (A : ParallelQueryAlg N t d) : 0 ≤ EX A.acc ∧ EX A.acc ≤ 1 := by
  unfold EX
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (acc_bounds A x).1) h2.le, ?_⟩
  rw [div_le_one h2]
  calc ∑ x, A.acc x ≤ ∑ _x : Cube N, (1 : ℝ) := Finset.sum_le_sum fun x _ => (acc_bounds A x).2
    _ = 2 ^ N := by simp [Finset.card_univ]

lemma devProb_eq_zero (A : ParallelQueryAlg N t d) (ε : ℝ) (hε : 1 < ε) : A.devProb ε = 0 := by
  classical
  unfold devProb prX
  rw [Finset.filter_false_of_mem]
  · simp
  · intro x _
    have hx := acc_bounds A x
    have hE := EX_acc_bounds A
    rw [not_le, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hE.1, hE.2]

lemma EW_nonneg (A : ParallelQueryAlg N t d) (i : Fin N) : 0 ≤ A.EW i := by
  unfold EW EX W w
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg _

lemma N_pos (A : ParallelQueryAlg N t d) (ht : 1 ≤ t) : 1 ≤ N := by
  by_contra h
  push Not at h
  have hN0 : N = 0 := by omega
  subst hN0
  have hE : IsEmpty (QBasis 0 t A.anc) := ⟨fun b => Fin.elim0 (b.1 ⟨0, ht⟩).1⟩
  have h1 := A.init_norm
  have h2 : ‖A.init‖ ^ 2 = 0 := by
    rw [norm_sq_eq]
    exact Finset.sum_eq_zero (fun b _ => (hE.false b).elim)
  rw [h1] at h2
  norm_num at h2

lemma deltaAR_nonneg (A : ParallelQueryAlg N t d) : 0 ≤ A.deltaAR := by
  unfold deltaAR prSet
  exact le_min (prX_nonneg _) (prX_nonneg _)

end Facts

end C83

open C83 in
/-- **Claim 8.3** (small-deviation version of Conjecture 1; arXiv:2608.19158v1, p. 33). If Conjecture 1
holds, for any `ε > 0` every `t`-query algorithm has a variable with `E_x[W_i(x)] ≥ c (εδ/t)^C`,
`δ = Pr[|f(x) − E f| ≥ ε]` (`c, C` absolute). -/
theorem solution : Conjecture1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N t : ℕ), 1 ≤ t →
    ∀ (A : ParallelQueryAlg N 1 t) (ε : ℝ), 0 < ε →
      ∃ i : Fin N, c * (ε * A.devProb ε / t) ^ C ≤ A.EW i := by
  rintro ⟨c, C, hc, hC, hconj⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, h81⟩ := QSpeedupDepth.claim_8_1
  -- Conjecture 1 + sequentialization: a heavy coordinate for every parallel algorithm
  let η : ℕ → ℕ → ℝ → ℝ := fun d T δ => c / T * (max δ 0 / (d * T)) ^ C
  have hmono : ∀ d T, Monotone (η d T) := by
    intro d T a b hab
    simp only [η]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ hC.le
    exact div_le_div_of_nonneg_right (max_le_max hab le_rfl) (by positivity)
  have hhyp : ∀ (N T d : ℕ), 1 ≤ T → 1 ≤ d → ∀ B : ParallelQueryAlg N T d, ∃ i : Fin N,
      η d T B.deltaAR ≤ B.EW i := by
    intro N T d hT hd B
    have hN := C83.N_pos B hT
    have hdT : 1 ≤ d * T := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    obtain ⟨i, hi⟩ := hconj N (d * T) hdT (C83.seqAlg B hT hN)
    refine ⟨i, ?_⟩
    rw [C83.seq_deltaAR B hT hN hd] at hi
    have h2 := C83.seq_EW_le B hT hN i
    have hδ0 := C83.deltaAR_nonneg B
    simp only [η, max_eq_left hδ0]
    push_cast at hi
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_mul_eq_mul_div, div_le_iff₀ hT']
    linarith
  -- constants
  set M : ℝ := 4 * (4 * C₁ + 1) with hM
  have hMpos : 0 < M := by positivity
  refine ⟨c / (4 * C₂ * (4 * C₁ + 1)) / M ^ C, 4 + 3 * C, by positivity, by positivity, ?_⟩
  intro N t ht A ε hε
  have hN := C83.N_pos A (le_refl 1)
  have hC' : (0 : ℝ) < 4 + 3 * C := by positivity
  by_cases hε1 : 1 < ε
  · refine ⟨⟨0, hN⟩, ?_⟩
    rw [C83.devProb_eq_zero A ε hε1, mul_zero, zero_div, Real.zero_rpow hC'.ne', mul_zero]
    exact C83.EW_nonneg A _
  push Not at hε1
  set D := A.devProb ε with hD
  have hD0 : 0 ≤ D := C83.prX_nonneg _
  have hD1 : D ≤ 1 := C83.prX_le_one _
  by_cases hDz : D = 0
  · refine ⟨⟨0, hN⟩, ?_⟩
    rw [hDz, mul_zero, zero_div, Real.zero_rpow hC'.ne', mul_zero]
    exact C83.EW_nonneg A _
  have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
  obtain ⟨i, hi⟩ := h81 η hmono hhyp (ε / 2) (by positivity) N 1 t (le_refl 1) ht A
  refine ⟨i, ?_⟩
  set K : ℕ := ⌈C₁ / (ε / 2) ^ 2⌉₊ * 1 with hK
  set δ'' := min (A.devProbGt (ε / 2) / 2) (ε / 2 / 2) with hδ''
  have hGt : D ≤ A.devProbGt (ε / 2) := by
    rw [hD]
    unfold ParallelQueryAlg.devProb ParallelQueryAlg.devProbGt
    exact C83.prX_mono _ _ (fun x (hx : ε ≤ |A.acc x - EX A.acc|) =>
      show ε / 2 < |A.acc x - EX A.acc| by linarith)
  have hδlow : ε * D / 4 ≤ δ'' := by
    apply le_min
    · have : ε * D ≤ D := by nlinarith
      linarith
    · have : ε * D ≤ ε := by nlinarith
      linarith
  have hy : C₁ / (ε / 2) ^ 2 = 4 * C₁ / ε ^ 2 := by field_simp; ring
  have hKcast : (K : ℝ) = (⌈C₁ / (ε / 2) ^ 2⌉₊ : ℝ) := by rw [hK]; push_cast; ring
  have hKpos : (1 : ℝ) ≤ K := by
    rw [hKcast]
    have : 0 < ⌈C₁ / (ε / 2) ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hKle : (K : ℝ) * ε ^ 2 ≤ 4 * C₁ + 1 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ C₁ / (ε / 2) ^ 2 by positivity)
    rw [← hKcast, hy] at hlt
    have := mul_le_mul_of_nonneg_right hlt.le hε2.le
    have e : (4 * C₁ / ε ^ 2 + 1) * ε ^ 2 = 4 * C₁ + ε ^ 2 := by field_simp
    linarith
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hηval : η t K δ'' = c / K * (δ'' / (t * K)) ^ C := by
    simp only [η, max_eq_left (le_trans (by positivity) hδlow)]
  have hu0 : 0 ≤ ε ^ 3 * D / (M * t) := by positivity
  have hu : ε ^ 3 * D / (M * t) ≤ δ'' / (t * K) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε ^ 3 * D * (t * K) = ε * D * t * (K * ε ^ 2) := by ring
    have h2 : ε * D * t * (K * ε ^ 2) ≤ ε * D * t * (4 * C₁ + 1) :=
      mul_le_mul_of_nonneg_left hKle (by positivity)
    have h3 : ε * D * t * (4 * C₁ + 1) = ε * D / 4 * (M * t) := by rw [hM]; ring
    have h4 : ε * D / 4 * (M * t) ≤ δ'' * (M * t) :=
      mul_le_mul_of_nonneg_right hδlow (by positivity)
    linarith
  have hcK : c * ε ^ 2 / (4 * C₁ + 1) ≤ c / K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set x := ε * D / t with hx
  have hx0 : 0 < x := by positivity
  have hxε : x ≤ ε := by
    rw [hx, div_le_iff₀ (by positivity)]
    nlinarith
  have hx3 : x ^ 3 ≤ ε ^ 3 * D / t := by
    rw [hx, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hD3 : D ^ 3 ≤ D := by nlinarith [pow_le_one₀ hD0 hD1 (n := 2)]
    have ht3 : (t : ℝ) ≤ t ^ 3 := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht'
      calc (t : ℝ) = t * 1 := (mul_one _).symm
        _ ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = t ^ 3 := by ring
    have : ε ^ 3 * D ^ 3 * t ≤ ε ^ 3 * D * t ^ 3 := by
      have e1 : ε ^ 3 * D ^ 3 * t ≤ ε ^ 3 * D * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD3 (by positivity)) (by positivity)
      have e2 : ε ^ 3 * D * t ≤ ε ^ 3 * D * t ^ 3 :=
        mul_le_mul_of_nonneg_left ht3 (by positivity)
      linarith
    calc (ε * D) ^ 3 * t = ε ^ 3 * D ^ 3 * t := by ring
      _ ≤ ε ^ 3 * D * t ^ 3 := this
  have hsplit : x ^ (4 + 3 * C) = x ^ 4 * (x ^ 3) ^ C := by
    rw [Real.rpow_add hx0, Real.rpow_mul hx0.le]
    norm_cast
  have hdivr : (x ^ 3 / M) ^ C = (x ^ 3) ^ C / M ^ C := Real.div_rpow (by positivity) hMpos.le C
  have hstep : (x ^ 3 / M) ^ C ≤ (ε ^ 3 * D / (M * t)) ^ C := by
    apply Real.rpow_le_rpow (by positivity) _ hC.le
    rw [div_le_iff₀ hMpos]
    calc x ^ 3 ≤ ε ^ 3 * D / t := hx3
      _ = ε ^ 3 * D / (M * t) * M := by field_simp
  have hx4 : x ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ hx0.le hxε 4
  have hc0 : 0 ≤ c / (4 * C₂ * (4 * C₁ + 1)) := by positivity
  calc c / (4 * C₂ * (4 * C₁ + 1)) / M ^ C * x ^ (4 + 3 * C)
      = c / (4 * C₂ * (4 * C₁ + 1)) * x ^ 4 * (x ^ 3 / M) ^ C := by
        rw [hsplit, hdivr]
        field_simp
    _ ≤ c / (4 * C₂ * (4 * C₁ + 1)) * ε ^ 4 * (ε ^ 3 * D / (M * t)) ^ C := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hx4 hc0) hstep (by positivity) (by positivity)
    _ = (ε / 2) ^ 2 / C₂ * (c * ε ^ 2 / (4 * C₁ + 1) * (ε ^ 3 * D / (M * t)) ^ C) := by
        field_simp
        ring
    _ ≤ (ε / 2) ^ 2 / C₂ * (c / K * (δ'' / (t * K)) ^ C) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hcK (Real.rpow_le_rpow hu0 hu hC.le) (by positivity) (by positivity)
    _ = (ε / 2) ^ 2 / C₂ * η t K δ'' := by rw [hηval]
    _ ≤ A.EW i := hi
