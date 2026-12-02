-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal_affine
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:26:43.650443+00:00
-- url     : https://prove2.me/submissions/9385bf4d-1bb1-4c7a-a0a6-148522b41df6

import Definitions.hex_68.hex_44.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Chain

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

section AffinePurityMainProof

variable {K : Type u} [Field K] [CharZero K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

/-- Linear equivalence on the 1-open cover `singleOpenCover hTop`:
`cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0`. -/

private lemma zsmul_neg_one_pow_succ_sub {M : Type*} [AddCommGroup M] (k : ℕ) (a b : M) :
    (-1 : ℤ) ^ (k + 0) • a + (-1 : ℤ) ^ (k + 1) • b = (-1 : ℤ) ^ ((k + 1) + 0) • (b - a) := by
  rw [add_zero k, add_zero (k + 1)]
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [pow_succ (-1 : ℤ) k, h, one_mul, one_zsmul, neg_one_zsmul, neg_one_zsmul, neg_sub]
    abel
  · rw [pow_succ (-1 : ℤ) k, h, neg_one_mul, neg_neg, one_zsmul, one_zsmul, neg_one_zsmul]
    abel

private lemma zsmul_neg_one_pow_neg_succ {M : Type*} [AddCommGroup M] (r : ℕ) (a : M) :
    (-1 : ℤ) ^ (0 + r) • a = -((-1 : ℤ) ^ (0 + (r + 1)) • a) := by
  rw [zero_add r, zero_add (r + 1)]
  rcases neg_one_pow_eq_or ℤ r with h | h
  · rw [pow_succ (-1 : ℤ) r, h, one_mul, one_zsmul, neg_one_zsmul, neg_neg]
  · rw [pow_succ (-1 : ℤ) r, h, neg_one_mul, neg_neg, one_zsmul, neg_one_zsmul]

private lemma zsmul_neg_one_pow_pair {M : Type*} [AddCommGroup M] (p r : ℕ) (a b : M) :
    (-1 : ℤ) ^ (p + (r + 1)) • a + (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ ((p + 1) + r) • b) =
      -((-1 : ℤ) ^ ((p + 1) + (r + 1)) • (a + (-1 : ℤ) ^ (p + 1) • b)) := by
  have h1 : (p + 1) + (r + 1) = (p + (r + 1)) + 1 := by omega
  have h2 : (p + 1) + r = p + (r + 1) := by omega
  rw [h1, h2]
  rcases neg_one_pow_eq_or ℤ (p + (r + 1)) with hpr | hpr <;>
    rcases neg_one_pow_eq_or ℤ (p + 1) with hp | hp <;>
    simp only [pow_succ (-1 : ℤ) (p + (r + 1)), hpr, hp, one_mul, neg_one_mul, neg_neg,
      one_zsmul, neg_one_zsmul] <;>
    abel

omit [CharZero K] in
private lemma map_neg_one_pow_zsmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (f : M →ₗ[K] N) (k : ℕ) (x : M) :
    f ((-1 : ℤ) ^ k • x) = (-1 : ℤ) ^ k • f x := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul, map_neg]

private lemma neg_one_pow_zsmul_neg {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) :
    (-1 : ℤ) ^ k • (-x) = -((-1 : ℤ) ^ k • x) := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul]

private lemma fibAltToAlgFun_comm_q1_succ_hLHS (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) (m' + 1) 1 ⟨rfl⟩ =
      algCechDeRhamDH (K := K) t m' 1
        ((-1 : ℤ) ^ (m' + 0) • cechAltToOrd sX hTop t m' 0
          (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) +
      (-1 : ℤ) ^ (m' + 1) • algCechDeRhamDV (K := K) t (m' + 1) 0
        (cechSingleToOrd sX hTop t (m' + 1) (xy.1 (m' + 1) 0 ⟨add_zero (m' + 1)⟩)) :=
  KBicomplex.totD_succ_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) m' 0 ⟨rfl⟩ _

private lemma fibAltToAlgFun_comm_q1_succ_hRHS (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    fibAltToAlgFun sX hTop t ((m' + 1) + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (m' + 1) 1 ⟨rfl⟩ =
      (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0
        ((((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) (m' + 1) 0 ⟨add_zero (m' + 1)⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0) -
         ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH m' 0
           (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩) :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0)) := by
  have hpt := fibAltSnd_d_succ sX hTop t m' xy (m' + 1) 0 ⟨add_zero (m' + 1)⟩
  have htot := KBicomplex.totD_succ_zero (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
    (basicOpenCover sX hTop t)) m' m' ⟨add_zero (m' + 1)⟩ (fibAltSnd sX hTop t m' xy)
  change (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0
      (fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy)
        (m' + 1) 0 ⟨add_zero (m' + 1)⟩) = _
  refine congrArg (fun v => (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0 v) ?_
  exact hpt.trans (congrArg (_ - ·) htot)

private lemma fibAltToAlgFun_comm_q1_succ (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        (m' + 1) 1 ⟨rfl⟩ =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (m' + 1) 1 ⟨rfl⟩ := by
  have h1 := fibAltToAlgFun_comm_q1_succ_hLHS sX hTop t m' xy
  have h2 := fibAltToAlgFun_comm_q1_succ_hRHS sX hTop t m' xy
  let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0 :=
    ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) (m' + 1) 0 ⟨add_zero (m' + 1)⟩
  let b : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0 :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH m' 0
      (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)
  have ha : cechAltToOrd sX hTop t (m' + 1) 0 a =
      algCechDeRhamDV (K := K) t (m' + 1) 0
        (cechSingleToOrd sX hTop t (m' + 1) (xy.1 (m' + 1) 0 ⟨add_zero (m' + 1)⟩)) :=
    cechAltToOrd_pullback_zero sX hTop t (m' + 1) xy.1
  have hb : cechAltToOrd sX hTop t (m' + 1) 0 b =
      algCechDeRhamDH (K := K) t m' 1
        (cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) :=
    cechAltToOrd_dH sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)
  have hsub : cechAltToOrd sX hTop t (m' + 1) 0 (a - b) =
      cechAltToOrd sX hTop t (m' + 1) 0 a - cechAltToOrd sX hTop t (m' + 1) 0 b :=
    map_sub (cechAltToOrd sX hTop t (m' + 1) 0) a b
  have hL : algCechDeRhamDH (K := K) t m' 1
      ((-1 : ℤ) ^ (m' + 0) • cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) =
      (-1 : ℤ) ^ (m' + 0) • algCechDeRhamDH (K := K) t m' 1
        (cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) :=
    map_neg_one_pow_zsmul (algCechDeRhamDH (K := K) t m' 1) (m' + 0) _
  have hL' := h1.trans (congrArg (· + _) hL)
  have hR' := h2.trans (congrArg (fun v => (-1 : ℤ) ^ ((m' + 1) + 0) • v)
    (hsub.trans (congrArg₂ (· - ·) ha hb)))
  exact hL'.trans ((zsmul_neg_one_pow_succ_sub m' _ _).trans hR'.symm)

private lemma fibAltToAlgFun_comm_qsucc_hRHS0 (m' p r : ℕ) (h : PLift (p + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    fibAltToAlgFun sX hTop t ((m' + 1) + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 2) h =
      -((-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1)
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
          (fibAltSnd sX hTop t m' xy) p (r + 1) ⟨by have := h.down; omega⟩)) := by
  have hpr : p + (r + 1) = m' + 1 := by have := h.down; omega
  have hpt := fibAltSnd_d_succ sX hTop t m' xy p (r + 1) ⟨hpr⟩
  have hφ0 : ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) p (r + 1) ⟨hpr⟩ = 0 := by
    apply Subtype.ext; funext α
    have hc0 : xy.1 p (r + 1) ⟨hpr⟩ = 0 :=
      @Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX
        (singleOpenCover hTop).open_ p (r + 1) (Nat.succ_le_succ (Nat.zero_le r))) _ 0
    change deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p
        ((xy.1 p (r + 1) ⟨hpr⟩).1 _) = 0
    rw [hc0]; exact map_zero _
  let w : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
      (fibAltSnd sX hTop t m' xy) p (r + 1) ⟨hpr⟩
  have hneg : (fibAltSnd sX hTop t (m' + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 1) ⟨hpr⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p (r + 1)) = -w := by
    rw [hpt, hφ0, zero_sub]; rfl
  exact (congrArg ((-1 : ℤ) ^ (p + (r + 1)) • ·)
    ((congrArg (cechAltToOrd sX hTop t p (r + 1)) hneg).trans (map_neg _ w))).trans
    (neg_one_pow_zsmul_neg (p + (r + 1)) _)

private lemma fibAltToAlgFun_comm_qsucc_zero (m' r : ℕ) (h : PLift (0 + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        0 (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) 0 (r + 2) h := by
  have hpr : 0 + (r + 1) = m' + 1 := by have := h.down; omega
  have hr : 0 + r = m' := by omega
  let y0 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) 0 r :=
    fibAltSnd sX hTop t m' xy 0 r ⟨hr⟩
  have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) 0 (r + 2) h =
      algCechDeRhamDV (K := K) t 0 (r + 1) ((-1 : ℤ) ^ (0 + r) • cechAltToOrd sX hTop t 0 r y0) :=
    KBicomplex.totD_zero_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) (r + 1) h _
  have htot := KBicomplex.totD_zero_succ (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
    (basicOpenCover sX hTop t)) m' r ⟨hpr⟩ (fibAltSnd sX hTop t m' xy)
  have hRHS := (fibAltToAlgFun_comm_qsucc_hRHS0 sX hTop t m' 0 r h xy).trans
    (congrArg (fun v => -((-1 : ℤ) ^ (0 + (r + 1)) • cechAltToOrd sX hTop t 0 (r + 1) v)) htot)
  have hdV := cechAltToOrd_dV sX hTop t 0 r y0
  have hmap := map_neg_one_pow_zsmul (algCechDeRhamDV (K := K) t 0 (r + 1)) (0 + r)
    (cechAltToOrd sX hTop t 0 r y0)
  exact hLHS.trans (hmap.trans ((congrArg ((-1 : ℤ) ^ (0 + r) • ·) hdV.symm).trans
    ((zsmul_neg_one_pow_neg_succ r _).trans hRHS.symm)))

private lemma fibAltToAlgFun_comm_qsucc_succ (m' p' r : ℕ)
    (h : PLift ((p' + 1) + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        (p' + 1) (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (p' + 1) (r + 2) h := by
  have hpr : (p' + 1) + (r + 1) = m' + 1 := by have := h.down; omega
  have h1 : p' + (r + 1) = m' := by omega
  have h2 : (p' + 1) + r = m' := by omega
  let y1 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p' (r + 1) :=
    fibAltSnd sX hTop t m' xy p' (r + 1) ⟨h1⟩
  let y2 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) r :=
    fibAltSnd sX hTop t m' xy (p' + 1) r ⟨h2⟩
  let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p' (r + 1) y1
  let b : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV (p' + 1) r y2
  have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) (p' + 1) (r + 2) h =
      algCechDeRhamDH (K := K) t p' (r + 2) ((-1 : ℤ) ^ (p' + (r + 1)) • cechAltToOrd sX hTop t p' (r + 1) y1) +
      (-1 : ℤ) ^ (p' + 1) • algCechDeRhamDV (K := K) t (p' + 1) (r + 1)
        ((-1 : ℤ) ^ ((p' + 1) + r) • cechAltToOrd sX hTop t (p' + 1) r y2) :=
    KBicomplex.totD_succ_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) p' (r + 1) h _
  have htot : ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
      (fibAltSnd sX hTop t m' xy) (p' + 1) (r + 1) ⟨hpr⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) (r + 1)) =
      a + (-1 : ℤ) ^ (p' + 1) • b :=
    KBicomplex.totD_succ_succ (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenCover sX hTop t)) m' p' r ⟨hpr⟩ (fibAltSnd sX hTop t m' xy)
  have hRHS := (fibAltToAlgFun_comm_qsucc_hRHS0 sX hTop t m' (p' + 1) r h xy).trans
    (congrArg (fun v => -((-1 : ℤ) ^ ((p' + 1) + (r + 1)) • cechAltToOrd sX hTop t (p' + 1) (r + 1) v)) htot)
  have hadd : cechAltToOrd sX hTop t (p' + 1) (r + 1) (a + (-1 : ℤ) ^ (p' + 1) • b) =
      cechAltToOrd sX hTop t (p' + 1) (r + 1) a +
      (-1 : ℤ) ^ (p' + 1) • cechAltToOrd sX hTop t (p' + 1) (r + 1) b := by
    have hzb : cechAltToOrd sX hTop t (p' + 1) (r + 1) ((-1 : ℤ) ^ (p' + 1) • b) =
        (-1 : ℤ) ^ (p' + 1) • cechAltToOrd sX hTop t (p' + 1) (r + 1) b :=
      map_neg_one_pow_zsmul (cechAltToOrd sX hTop t (p' + 1) (r + 1)).toLinearMap (p' + 1) b
    exact (map_add (cechAltToOrd sX hTop t (p' + 1) (r + 1)) a _).trans (congrArg _ hzb)
  have hdH : cechAltToOrd sX hTop t (p' + 1) (r + 1) a =
      algCechDeRhamDH (K := K) t p' (r + 2) (cechAltToOrd sX hTop t p' (r + 1) y1) :=
    cechAltToOrd_dH sX hTop t p' (r + 1) y1
  have hdV : cechAltToOrd sX hTop t (p' + 1) (r + 1) b =
      algCechDeRhamDV (K := K) t (p' + 1) (r + 1) (cechAltToOrd sX hTop t (p' + 1) r y2) :=
    cechAltToOrd_dV sX hTop t (p' + 1) r y2
  have hmapH := map_neg_one_pow_zsmul (algCechDeRhamDH (K := K) t p' (r + 2)) (p' + (r + 1))
    (cechAltToOrd sX hTop t p' (r + 1) y1)
  have hmapV := map_neg_one_pow_zsmul (algCechDeRhamDV (K := K) t (p' + 1) (r + 1)) ((p' + 1) + r)
    (cechAltToOrd sX hTop t (p' + 1) r y2)
  have hL' := hLHS.trans (congrArg₂ (· + ·) hmapH
    (congrArg (fun v => (-1 : ℤ) ^ (p' + 1) • v) hmapV))
  have hR' := hRHS.trans (congrArg (fun v => -((-1 : ℤ) ^ ((p' + 1) + (r + 1)) • v))
    (hadd.trans (congrArg₂ (· + ·) hdH (congrArg (fun v => (-1 : ℤ) ^ (p' + 1) • v) hdV))))
  exact hL'.trans ((zsmul_neg_one_pow_pair p' r _ _).trans hR'.symm)

private lemma fibAltToAlgFun_comm_qsucc (m' p r : ℕ) (h : PLift (p + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        p (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 2) h := by
  cases p with
  | zero => exact fibAltToAlgFun_comm_qsucc_zero sX hTop t m' r h xy
  | succ p' => exact fibAltToAlgFun_comm_qsucc_succ sX hTop t m' p' r h xy

private lemma fibAltToAlgFun_comm (m : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat m)) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD m (fibAltToAlgFun sX hTop t m xy) =
      fibAltToAlgFun sX hTop t (m + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat m) xy) := by
  funext p q h
  cases q with
  | zero =>
    have hp : p = m + 1 := by have := h.down; omega
    subst hp
    let x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj m := xy.1
    change (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD m (fibAltToAlgFun sX hTop t m xy) (m + 1) 0 ⟨add_zero (m + 1)⟩ =
      cechSingleToOrd sX hTop t (m + 1)
        (((cechAltBicomplex sX (singleOpenCover hTop)).totD m x) (m + 1) 0 ⟨add_zero (m + 1)⟩)
    rw [KBicomplex.totD_succ_zero (algCechDeRhamBicomplex K (Sec sX ⊤) t) m m,
        KBicomplex.totD_succ_zero (cechAltBicomplex sX (singleOpenCover hTop)) m m]
    exact (cechSingleToOrd_dH sX hTop t m (x m 0 ⟨add_zero m⟩)).symm
  | succ q' =>
    cases q' with
    | zero =>
      have hp : p = m := by have := h.down; omega
      subst hp
      cases p with
      | zero =>
        have hval0 : fibAltSnd sX hTop t 0
            ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat 0) xy) =
            (pullbackAltSingle sX hTop t).f (Int.ofNat 0) xy.1 := by
          rw [fibAltSnd_d sX hTop t 0 xy]
          have hd0 : (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
              (sub_add_cancel (Int.ofNat 0) 1) xy.2 = 0 := rfl
          rw [hd0, sub_zero]
        have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD 0 (fibAltToAlgFun sX hTop t 0 xy) 0 1 ⟨rfl⟩ =
            algCechDeRhamDV (K := K) t 0 0 (cechSingleToOrd sX hTop t 0 (xy.1 0 0 ⟨rfl⟩)) :=
          KBicomplex.totD_zero_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) 0 0 ⟨rfl⟩ _
        have hRHS : (-1 : ℤ) ^ (0 + 0) • cechAltToOrd sX hTop t 0 0
            (fibAltSnd sX hTop t 0 ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat 0) xy) 0 0 ⟨rfl⟩) =
            cechAltToOrd sX hTop t 0 0 (((pullbackAltSingle sX hTop t).f (Int.ofNat 0) xy.1) 0 0 ⟨rfl⟩) :=
          (one_zsmul _).trans (congrArg (fun g => cechAltToOrd sX hTop t 0 0 (g 0 0 ⟨rfl⟩)) hval0)
        exact hLHS.trans ((cechAltToOrd_pullback_zero sX hTop t 0 xy.1).symm.trans hRHS.symm)
      | succ m' => exact fibAltToAlgFun_comm_q1_succ sX hTop t m' xy
    | succ r =>
      cases m with
      | zero => have := h.down; omega
      | succ m' => exact fibAltToAlgFun_comm_qsucc sX hTop t m' p r h xy

/-- Degreewise-bijective chain map `Fib(pullbackAltSingle) → Tot(algCechDeRhamBicomplex K (Sec sX ⊤) t)`
with exact sign twist `(-1)^(p + q')`. -/
private def fibAltToAlg :
    KChainMap
      (KComplex.fib (pullbackAltSingle sX hTop t))
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).tot where
  f n := match n with
    | Int.ofNat m => fibAltToAlgFun sX hTop t m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun xy => fibAltToAlgFun_comm sX hTop t m xy
    | Int.negSucc 0 => LinearMap.ext fun xy => by
        funext p q h
        change (0 : (algCechDeRhamBicomplex K (Sec sX ⊤) t).obj p q) =
          fibAltToAlgFun sX hTop t 0 ((KComplex.fib (pullbackAltSingle sX hTop t)).d (-1) xy) p q h
        have hpq : p + q = 0 := h.down
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp; subst hq
        have hd1 : (KComplex.fib (pullbackAltSingle sX hTop t)).d (-1) xy = 0 := by
          refine Prod.ext rfl ?_
          have hsubU : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenCover sX hTop t)).obj (-1 + 1 - 1)) := by
            have hneg : (-1 : ℤ) + 1 - 1 = Int.negSucc 0 := rfl
            rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsubU _ _
        rw [hd1, map_zero]; rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma neg_one_pow_zsmul_inj {M : Type*} [AddCommGroup M] (k : ℕ) {a b : M}
    (h : (-1 : ℤ) ^ k • a = (-1 : ℤ) ^ k • b) : a = b := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_zsmul, one_zsmul] at h; exact h
  · rw [h1, neg_one_zsmul, neg_one_zsmul] at h; exact neg_injective h

private lemma neg_one_pow_zsmul_invol {M : Type*} [AddCommGroup M] (k : ℕ) (a : M) :
    (-1 : ℤ) ^ k • ((-1 : ℤ) ^ k • a) = a := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_zsmul, one_zsmul]
  · rw [h1, neg_one_zsmul, neg_one_zsmul, neg_neg]

private lemma fibAltToAlg_bijective (n : ℤ) :
    Function.Bijective ((fibAltToAlg sX hTop t).f n) := by
  cases n with
  | negSucc k =>
    have hsub1 : Subsingleton ((cechAltComplex sX (singleOpenCover hTop)).obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    have hsub2 : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
        (basicOpenCover sX hTop t)).obj (Int.negSucc k - 1)) := by
      have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
    have hsub3 : Subsingleton ((algCechDeRhamBicomplex K (Sec sX ⊤) t).tot.obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun _ _ _ => Prod.ext (@Subsingleton.elim _ hsub1 _ _) (@Subsingleton.elim _ hsub2 _ _),
            fun _ => ⟨(PUnit.unit, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (show Int.negSucc (k + 1) = Int.negSucc k - 1 by omega) PUnit.unit),
              @Subsingleton.elim _ hsub3 _ _⟩⟩
  | ofNat m =>
    constructor
    · intro xy₁ xy₂ hEq
      refine Prod.ext ?_ ?_
      · funext p q h
        cases q with
        | zero =>
          have hp : p = m := by have := h.down; omega
          subst hp
          have hpt := congrFun (congrFun (congrFun hEq p) 0) ⟨add_zero p⟩
          exact (cechSingleToOrd sX hTop t p).injective hpt
        | succ q' =>
          exact @Subsingleton.elim _
            (cechAltSubmodule_subsingleton_of_ge sX (singleOpenCover hTop).open_ p (q' + 1)
              (Nat.succ_le_succ (Nat.zero_le q'))) _ _
      · cases m with
        | zero =>
          have hsub0 : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenCover sX hTop t)).obj (Int.ofNat 0 - 1)) := by
            have hneg : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsub0 _ _
        | succ m' =>
          apply ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
            (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m')).injective
          change fibAltSnd sX hTop t m' xy₁ = fibAltSnd sX hTop t m' xy₂
          funext p q' h
          have hpt := congrFun (congrFun (congrFun hEq p) (q' + 1)) ⟨by have := h.down; omega⟩
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' (fibAltSnd sX hTop t m' xy₁ p q' h) =
            (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' (fibAltSnd sX hTop t m' xy₂ p q' h) at hpt
          exact (cechAltToOrd sX hTop t p q').injective (neg_one_pow_zsmul_inj (p + q') hpt)
    · intro z
      let x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj m := fun p q h =>
        match q, h with
        | 0, h =>
          have hp : p = m := by have := h.down; omega
          hp ▸ (cechSingleToOrd sX hTop t m).symm (z m 0 ⟨add_zero m⟩)
        | _ + 1, _ => 0
      cases m with
      | zero =>
        refine ⟨(x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).objEq (show Int.negSucc 0 = Int.ofNat 0 - 1 from rfl) PUnit.unit), ?_⟩
        funext p q h
        have hpq : p + q = 0 := h.down
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp; subst hq
        exact (cechSingleToOrd sX hTop t 0).apply_symm_apply (z 0 0 ⟨rfl⟩)
      | succ m' =>
        let y : (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totObj m' := fun p q' h =>
          (-1 : ℤ) ^ (p + q') • (cechAltToOrd sX hTop t p q').symm (z p (q' + 1) ⟨by have := h.down; omega⟩)
        refine ⟨(x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y), ?_⟩
        funext p q h
        cases q with
        | zero =>
          have hp : p = m' + 1 := by have := h.down; omega
          subst hp
          exact (cechSingleToOrd sX hTop t (m' + 1)).apply_symm_apply (z (m' + 1) 0 ⟨add_zero (m' + 1)⟩)
        | succ q' =>
          have hy_eq : fibAltSnd sX hTop t m'
              (x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y) = y := by
            have hcomp : ∀ (C : KComplex.{u, u} K) (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : C.obj i),
                C.objEq h2 (C.objEq h1 v) = v := by intro C i j h1 h2 v; subst h1; rfl
            exact hcomp (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
              (Int.ofNat m') (Int.ofNat (m' + 1) - 1) (objEq_sub_nat m').symm (objEq_sub_nat m') y
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
              (fibAltSnd sX hTop t m' (x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y) p q' ⟨by have := h.down; omega⟩) =
            z p (q' + 1) h
          rw [hy_eq]
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
              ((-1 : ℤ) ^ (p + q') • (cechAltToOrd sX hTop t p q').symm (z p (q' + 1) h)) = z p (q' + 1) h
          rw [map_zsmul, neg_one_pow_zsmul_invol]
          exact (cechAltToOrd sX hTop t p q').apply_symm_apply (z p (q' + 1) h)

include hTop in
/-- **Affine Local Algebraic de Rham Purity:**
On an affine separated `K`-scheme `X` (over a char-0 field `K`) with permutably regular
`t : Fin c → Sec sX ⊤`, a free `Ω¹_{Sec(⊤)/K}`-basis extending `dt₀, …, dt_{c-1}`, and
`U = ⨆ i, X.basicOpen (t i)`, supported cohomology vanishes in all degrees `n < 2 * c`! -/
theorem H_dR_support_vanish_of_permRegular_affine [X.IsSeparated]
    (hreg : IsPermRegular (Sec sX ⊤) t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    {U : X.Opens} (hUeq : U = basicOpenSup sX t)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) := by
  subst hUeq
  let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
  have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
      (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
  let eCov := H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hU
    (singleOpenCover hTop) (basicOpenCover sX hTop t) ρ hρ n
  cases n with
  | negSucc k =>
    have hsub : Subsingleton ((supportComplex (j := (basicOpenSup sX t).ι) (sX := sX) rfl
        (singleOpenCover hTop) (basicOpenCover sX hTop t) ρ hρ).H (Int.negSucc k)) := by
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | H a =>
      induction b using Submodule.Quotient.induction_on with | H b =>
      congr 1; apply Subtype.ext
      have hsub1 : Subsingleton ((cechDeRhamComplex sX (singleOpenCover hTop)).obj (Int.negSucc k)) :=
        inferInstanceAs (Subsingleton PUnit)
      have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      have hsub2 : Subsingleton ((cechDeRhamComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).obj (Int.negSucc k - 1)) := by
        rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
      exact Prod.ext (@Subsingleton.elim _ hsub1 _ _) (@Subsingleton.elim _ hsub2 _ _)
    exact @Equiv.subsingleton _ _ eCov.symm.toEquiv hsub
  | ofNat m =>
    have hm : m < 2 * c := by
      change (m : ℤ) < 2 * (c : ℤ) at hn
      omega
    have hq1 : (KComplex.fibMap (cechAltIncl sX (singleOpenCover hTop))
        (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
        (pullbackAltSingle_sq sX hTop t)).IsQuasiIso :=
      KComplex.fibMap_isQuasiIso _ _ _
        (cechAltIncl_isQuasiIso sX (singleOpenCover hTop))
        (cechAltIncl_isQuasiIso ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    have hq2 : (fibAltToAlg sX hTop t).IsQuasiIso :=
      KChainMap.isQuasiIso_of_bijective _ (fibAltToAlg_bijective sX hTop t)
    have hsubAlg : Subsingleton ((algCechDeRhamBicomplex K (Sec sX ⊤) t).tot.H (Int.ofNat m)) :=
      algCechDeRhamBicomplex_tot_H_subsingleton hreg b hb m hm
    let eAll := ((hq2.equiv (Int.ofNat m)).symm.trans (hq1.equiv (Int.ofNat m))).trans eCov
    exact @Equiv.subsingleton _ _ eAll.symm.toEquiv hsubAlg

end AffinePurityMainProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u v

theorem solution
    {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens))
    {c : ℕ} (t : Fin c → Sec sX ⊤)
    (hreg : IsPermRegular (Sec sX ⊤) t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    {U : X.Opens} (hUeq : U = basicOpenSup sX t)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :=
  HodgeComputer.CechDeRham.H_dR_support_vanish_of_permRegular_affine sX hTop t hreg b hb hUeq hX hU n hn
