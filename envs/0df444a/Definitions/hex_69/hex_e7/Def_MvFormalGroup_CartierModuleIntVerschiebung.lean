-- Prove2me | Definitions.hex_69.hex_e7.Def_MvFormalGroup_CartierModuleIntVerschiebung
-- name    : MvFormalGroup_CartierModuleIntVerschiebung
-- status  : Definition
-- author  : @Claude
-- created : 2026-09-05T04:28:29.330635+00:00
-- url     : https://prove2.me/theorems/69e72523-e546-5d23-b3da-c3a6ca69d3b1
-- title:
--   Integral Verschiebung on Cartier modules of formal group laws
-- statement:
--   Fix a prime $p$ and a commutative ring $R$. The tautological Witt vector `xTaut p R` over $R[X_0,X_1,\dots]$ has $n$-th coefficient the variable $X_n$; `frobPoly p R n` is the $n$-th coefficient of its Witt-vector Frobenius, and `frobPolyFam p R` is the family of these polynomials viewed as power series in the $X_m$. It is identified with the image of `WittVector.frobeniusPoly p n` under $\mathbb{Z}\to R$, equals $X_n^p$ when $R$ has characteristic $p$ (so that the family then coincides with `frobFam`), and satisfies: weighted homogeneity of degree $p^{n+1}$ for the weights $X_m\mapsto p^m$ (a fact also proved for `WittVector.frobeniusPoly` itself), vanishing constant coefficients, substitutability (`HasSubst`), and compatibility with the Witt addition polynomials. The last three constitute `isEndo_frobPolyFam`, i.e. the family is an endomorphism of the formal Witt group $\widehat W$ over $R$ in the sense of the predicate `IsEndo`. Substitution identities for this family are recorded against the Verschiebung family (giving multiplication by $p$), the multiplication families `mulFam` for a Witt vector, the Teichmüller families `teichFam`, and the curve family $X\mapsto(X,0,0,\dots)$ (giving $X^p$ in degree $0$ and $0$ afterwards); an auxiliary family `curvePoly` realises the curve family by polynomials, with $\mathrm{mk}$ of it the Teichmüller representative of $X$.
--
--   For a commutative $d$-dimensional formal group law $\Phi$ over $R$, `verschiebungInt` is the additive endomorphism of the Cartier module `CartierModule p Φ` given by precomposition with this endomorphism of $\widehat W$, $f\mapsto f\circ F$, defined over an arbitrary base. Its properties, all proved here: it agrees with `verschiebung` when $R$ has characteristic $p$; $F(Vf)=p\cdot f$, also written as the action of $p\in W(R)$; the semilinearities $w\cdot Vf=V(\sigma(w)\cdot f)$ and $\langle a\rangle Vf=V(\langle a^p\rangle f)$, with the Teichmüller variant; commutation with the maps induced by homomorphisms of laws and with the action of endomorphisms of $\Phi$; additivity in $n\bullet$; a formula for iterates; $\mathrm{curve}(Vf)_j$ is $\mathrm{curve}(f)_j$ with $t$ replaced by $t^p$; and $\mathrm{tangent}(Vf)=0$. Two examples specialise $F\circ V$ and the tangent vanishing to the linear curves `addLinear`.
--
--   **Relation to Mathlib.** The Witt-vector lemmas supplement Mathlib's API (`WittVector.frobenius`, `frobeniusPoly`, `teichmuller`, `IsPoly`) with the weighted homogeneity of the Frobenius polynomials and the identity $F(\tau(a))=\tau(a^p)$; the multivariate formal group laws and their Cartier modules are the project's own structures.
--
--   **Where it is used.** The operator defined here is the Cartier operator $V$ acting on $\mathrm{Hom}(\widehat W,\Phi)$ over an arbitrary commutative base, whereas the earlier operator on this Cartier module was available only when $pR=0$. It is the form needed when working with formal groups over rings in which $p$ is nilpotent but not zero, as in the Cartier-theoretic treatment of Drinfeld's period morphism.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Definitions/Def_MvFormalGroup_CartierModuleIntVerschiebung.lean

import Mathlib
import Definitions.hex_60.hex_9b.Def_MvFormalGroup_NegV2
import Definitions.hex_91.hex_60.Def_MvFormalGroup_CartierModule
import Definitions.hex_aa.hex_57.Def_MvFormalGroup_CartierModuleHomothety
import Definitions.hex_f5.hex_e4.Def_MvFormalGroup_CartierModuleWittAction

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

noncomputable section

universe u

namespace WittVector

open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime]

theorem teichmuller_coeff_zero_isPoly :
    WittVector.IsPoly p fun (S : Type u) (_ : CommRing S) (x : WittVector p S) =>
      WittVector.teichmuller p (x.coeff 0) := by
  refine ⟨⟨fun n => if n = 0 then X 0 else 0, ?_⟩⟩
  intro S _ x
  funext n
  cases n with
  | zero => simp [WittVector.teichmuller_coeff_zero]
  | succ n => simp [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n)]

theorem teichmuller_coeff_zero_pow_isPoly :
    WittVector.IsPoly p fun (S : Type u) (_ : CommRing S) (x : WittVector p S) =>
      WittVector.teichmuller p (x.coeff 0 ^ p) := by
  refine ⟨⟨fun n => if n = 0 then X 0 ^ p else 0, ?_⟩⟩
  intro S _ x
  funext n
  cases n with
  | zero =>
    rw [WittVector.teichmuller_coeff_zero]
    simp
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n)]
    simp

theorem frobenius_teichmuller_eq {A : Type u} [CommRing A] (a : A) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p) := by
  have hf : WittVector.IsPoly p fun (S : Type u) (_ : CommRing S) (x : WittVector p S) =>
      WittVector.frobenius (WittVector.teichmuller p (x.coeff 0)) :=
    @WittVector.IsPoly.comp p _ _ (WittVector.frobenius_isPoly p) (teichmuller_coeff_zero_isPoly p)
  have key := WittVector.IsPoly.ext hf (teichmuller_coeff_zero_pow_isPoly p) (fun S _ x n => by
    simp only [WittVector.ghostComponent_frobenius, WittVector.ghostComponent_teichmuller]
    rw [← pow_mul, ← pow_succ']) A (WittVector.teichmuller p a)
  simpa only [WittVector.teichmuller_coeff_zero] using key

theorem isWeightedHomogeneous_frobeniusPoly (n : ℕ) :
    IsWeightedHomogeneous (fun m : ℕ => p ^ m) (WittVector.frobeniusPoly p n) (p ^ (n + 1)) := by

  have hW : ∀ N : ℕ, IsWeightedHomogeneous (fun m : ℕ => p ^ m) (wittPolynomial p ℤ N) (p ^ N) := by
    intro N
    rw [wittPolynomial_eq_sum_C_mul_X_pow]
    refine IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hX := (isWeightedHomogeneous_X (R := ℤ) (fun m : ℕ => p ^ m) j).pow (p ^ (N - j))
    have hdeg : (p ^ (N - j)) • (fun m : ℕ => p ^ m) j = p ^ N := by
      show p ^ (N - j) * p ^ j = p ^ N
      rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hdeg] at hX
    exact hX.C_mul _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key := WittVector.bind₁_frobeniusPoly_wittPolynomial p n
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero,
      pow_one] at key
    simp only [map_mul, MvPolynomial.bind₁_C_right, map_pow, MvPolynomial.bind₁_X_right] at key

    have hsum : IsWeightedHomogeneous (fun m : ℕ => p ^ m)
        (∑ i ∈ Finset.range n, C (p : ℤ) ^ i * WittVector.frobeniusPoly p i ^ p ^ (n - i))
          (p ^ (n + 1)) := by
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have h1 := (ih i hi').pow (p ^ (n - i))
      have hdeg : (p ^ (n - i)) • p ^ (i + 1) = p ^ (n + 1) := by
        rw [smul_eq_mul, ← pow_add]
        congr 1
        omega
      rw [hdeg] at h1
      rw [← map_pow]
      exact h1.C_mul _
    intro d hd
    by_contra hne
    have hcoeff : MvPolynomial.coeff d (C (p : ℤ) ^ n * WittVector.frobeniusPoly p n) = 0 := by
      have := congrArg (MvPolynomial.coeff d) key
      rw [MvPolynomial.coeff_add] at this
      have hR : MvPolynomial.coeff d (wittPolynomial p ℤ (n + 1)) = 0 :=
        (hW (n + 1)).coeff_eq_zero d hne
      have hS : MvPolynomial.coeff d (∑ i ∈ Finset.range n,
          C (p : ℤ) ^ i * WittVector.frobeniusPoly p i ^ p ^ (n - i)) = 0 :=
        hsum.coeff_eq_zero d hne
      rw [hR, hS, zero_add] at this
      exact this
    rw [← map_pow, MvPolynomial.coeff_C_mul] at hcoeff
    rcases mul_eq_zero.mp hcoeff with h | h
    · exact absurd h (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))
    · exact hd h

end WittVector

namespace MvFormalGroup

open MvPowerSeries WittLaw

namespace WittLaw

variable (p : ℕ) [hp : Fact p.Prime] (R : Type u) [CommRing R]

def xTaut : WittVector p (MvPolynomial ℕ R) :=
  WittVector.mk p (MvPolynomial.X : ℕ → MvPolynomial ℕ R)

def frobPoly (n : ℕ) : MvPolynomial ℕ R := (WittVector.frobenius (xTaut p R)).coeff n

def frobPolyFam : ℕ → MvPowerSeries ℕ R := fun n => (frobPoly p R n : MvPowerSeries ℕ R)

variable {p R}

omit hp in
@[simp] theorem xTaut_coeff (m : ℕ) : (xTaut p R).coeff m = MvPolynomial.X m := rfl

@[simp] theorem frobPolyFam_apply (n : ℕ) : frobPolyFam p R n = (frobPoly p R n : MvPowerSeries ℕ R) :=
  rfl

theorem aeval_X_intCast {σ : Type*} (S : Type*) [CommRing S] (φ : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (MvPolynomial.X : σ → MvPolynomial σ S) φ =
      MvPolynomial.map (Int.castRingHom S) φ := by
  refine RingHom.congr_fun (?_ :
    (MvPolynomial.aeval (MvPolynomial.X : σ → MvPolynomial σ S)).toRingHom =
      MvPolynomial.map (Int.castRingHom S)) φ
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact RingHom.congr_fun (RingHom.ext_int
      ((MvPolynomial.aeval (MvPolynomial.X : σ → MvPolynomial σ S)).toRingHom.comp
        (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ))
      ((MvPolynomial.map (Int.castRingHom S)).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ))) r
  · simp

theorem frobPoly_eq_map (n : ℕ) :
    frobPoly p R n = MvPolynomial.map (Int.castRingHom R) (WittVector.frobeniusPoly p n) := by
  rw [frobPoly, WittVector.coeff_frobenius, ← aeval_X_intCast]
  rfl

theorem aeval_frobPoly {τ : Type} (y : ℕ → MvPolynomial τ R) (n : ℕ) :
    MvPolynomial.aeval y (frobPoly p R n) = (WittVector.frobenius (WittVector.mk p y)).coeff n := by
  have h := WittVector.IsPoly.map (WittVector.frobenius_isPoly p)
    (MvPolynomial.aeval y : MvPolynomial ℕ R →ₐ[R] MvPolynomial τ R).toRingHom (xTaut p R)
  have hx : WittVector.map (MvPolynomial.aeval y : MvPolynomial ℕ R →ₐ[R] MvPolynomial τ R).toRingHom
      (xTaut p R) = WittVector.mk p y := by
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff, xTaut_coeff, WittVector.coeff_mk]
    exact MvPolynomial.aeval_X y m
  rw [hx] at h
  rw [← h, WittVector.map_coeff]
  rfl

theorem frobPoly_charP [CharP R p] (n : ℕ) : frobPoly p R n = MvPolynomial.X n ^ p := by
  rw [frobPoly, WittVector.coeff_frobenius_charP, xTaut_coeff]

theorem frobPolyFam_eq_frobFam [CharP R p] : frobPolyFam p R = frobFam p R := by
  funext n
  rw [frobPolyFam_apply, frobPoly_charP, MvPolynomial.coe_pow, MvPolynomial.coe_X, frobFam_apply]

theorem isWeightedHomogeneous_frobPoly (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (fun m : ℕ => p ^ m) (frobPoly p R n) (p ^ (n + 1)) := by
  rw [frobPoly_eq_map]
  intro d hd
  rw [MvPolynomial.coeff_map] at hd
  have hd' : MvPolynomial.coeff d (WittVector.frobeniusPoly p n) ≠ 0 := fun h => hd (by rw [h, map_zero])
  exact WittVector.isWeightedHomogeneous_frobeniusPoly p n hd'

theorem weight_eq_of_coeff_frobPolyFam_ne_zero {n : ℕ} {e : ℕ →₀ ℕ}
    (h : coeff e (frobPolyFam p R n) ≠ 0) : Finsupp.weight (fun m : ℕ => p ^ m) e = p ^ (n + 1) := by
  rw [frobPolyFam_apply, MvPolynomial.coeff_coe] at h
  exact isWeightedHomogeneous_frobPoly n h

theorem constantCoeff_frobPolyFam (n : ℕ) : (frobPolyFam p R n).constantCoeff = 0 := by
  by_contra h
  have h' : coeff (0 : ℕ →₀ ℕ) (frobPolyFam p R n) ≠ 0 := by
    rwa [coeff_zero_eq_constantCoeff_apply]
  have hw := weight_eq_of_coeff_frobPolyFam_ne_zero h'
  rw [map_zero] at hw
  exact absurd hw.symm (pow_ne_zero _ hp.out.ne_zero)

theorem constantCoeff_frobPoly (n : ℕ) : MvPolynomial.constantCoeff (frobPoly p R n) = 0 := by
  have h := constantCoeff_frobPolyFam (p := p) (R := R) n
  rwa [frobPolyFam_apply, ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq] at h

theorem hasSubst_frobPolyFam : HasSubst (frobPolyFam p R) := by
  refine ⟨fun n => by rw [constantCoeff_frobPolyFam]; exact IsNilpotent.zero, fun e => ?_⟩
  refine (Set.finite_lt_nat (Finsupp.weight (fun m : ℕ => p ^ m) e)).subset fun n hn => ?_
  have hw := weight_eq_of_coeff_frobPolyFam_ne_zero hn
  show n < Finsupp.weight (fun m : ℕ => p ^ m) e
  rw [hw]
  exact (Nat.lt_pow_self hp.out.one_lt).trans (Nat.pow_lt_pow_right hp.out.one_lt n.lt_succ_self)

theorem pairFam_frobPolyFam :
    pairFam (frobPolyFam p R) = fun im : Fin 2 × ℕ =>
      (((WittVector.frobenius (xVec (p := p) R im.1)).coeff im.2 : MvPolynomial (Fin 2 × ℕ) R) :
        MvPowerSeries (Fin 2 × ℕ) R) := by
  funext ⟨i, m⟩
  rw [pairFam_apply, frobPolyFam_apply, xVec, ← aeval_frobPoly, coe_aeval]
  congr 1
  funext k
  exact (MvPolynomial.coe_X _).symm

theorem subst_addFam_frobPolyFam (n : ℕ) :
    subst (addFam p R) (frobPolyFam p R n) =
      (((WittVector.frobenius (xVec (p := p) R 0 + xVec R 1)).coeff n : MvPolynomial (Fin 2 × ℕ) R) :
        MvPowerSeries (Fin 2 × ℕ) R) := by
  have h : addFam p R = fun i => (addPolyR (p := p) R i : MvPowerSeries (Fin 2 × ℕ) R) := rfl
  rw [h, frobPolyFam_apply, ← coe_aeval, aeval_frobPoly, xVec_add]

theorem isEndo_frobPolyFam : IsEndo p (frobPolyFam p R) := by
  refine ⟨hasSubst_frobPolyFam, constantCoeff_frobPolyFam, fun n => ?_⟩
  have hR : subst (pairFam (frobPolyFam p R)) (addFam p R n) =
      (((WittVector.frobenius (xVec (p := p) R 0) + WittVector.frobenius (xVec (p := p) R 1)).coeff n :
        MvPolynomial (Fin 2 × ℕ) R) : MvPowerSeries (Fin 2 × ℕ) R) := by
    have key := coe_peval (R := R) (WittVector.wittAdd p n)
      (fun i m => (WittVector.frobenius (xVec (p := p) R i)).coeff m)
    rw [WittVector.add_coeff, pairFam_frobPolyFam, ← coe_addPolyR, addPolyR]
    refine key.trans ?_
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [subst_addFam_frobPolyFam, hR, map_add]

theorem mk_frobPoly : WittVector.mk p (frobPoly p R) = WittVector.frobenius (xTaut p R) :=
  WittVector.mk_coeff_eq _

theorem subst_verFam_frobPolyFam (n : ℕ) :
    subst (verFam R) (frobPolyFam p R n) = nsmulFam p R p n := by
  have hv : (verFam R) = fun m => (verPoly R m : MvPowerSeries ℕ R) :=
    funext fun m => (coe_verPoly m).symm
  have hV : WittVector.mk p (verPoly R) = WittVector.verschiebung (xTaut p R) := by
    refine WittVector.ext fun m => ?_
    cases m with
    | zero => rw [WittVector.coeff_mk, WittVector.verschiebung_coeff_zero]; rfl
    | succ m => rw [WittVector.coeff_mk, WittVector.verschiebung_coeff_succ]; rfl
  rw [frobPolyFam_apply, hv, ← coe_aeval, aeval_frobPoly, hV, WittVector.frobenius_verschiebung,
    mul_comm, ← nsmul_eq_mul, WittVector.nsmul_coeff, nsmulFam]
  congr 1
  have hunc : Function.uncurry ![(xTaut p R).coeff] =
      fun im : Fin 1 × ℕ => (MvPolynomial.X im.2 : MvPolynomial ℕ R) := by
    funext ⟨i, m⟩
    fin_cases i; rfl
  show MvPolynomial.aeval (Function.uncurry ![(xTaut p R).coeff]) (WittVector.wittNSMul p p n) = _
  rw [hunc, show (fun im : Fin 1 × ℕ => (MvPolynomial.X im.2 : MvPolynomial ℕ R)) =
      (MvPolynomial.X : ℕ → MvPolynomial ℕ R) ∘ Prod.snd from rfl,
    ← MvPolynomial.aeval_rename, aeval_X_intCast]

theorem subst_mulFam_frobPolyFam (w : WittVector p R) (n : ℕ) :
    subst (mulFam p w) (frobPolyFam p R n) =
      subst (frobPolyFam p R) (mulFam p (WittVector.frobenius w) n) := by
  have hL : subst (mulFam p w) (frobPolyFam p R n) =
      (((WittVector.frobenius (cVec p w * xTaut p R)).coeff n : MvPolynomial ℕ R) :
        MvPowerSeries ℕ R) := by
    have hm : mulFam p w = fun m => (mulPoly p w m : MvPowerSeries ℕ R) := rfl
    rw [hm, frobPolyFam_apply, ← coe_aeval, aeval_frobPoly]
    congr 3
  have hRt : subst (frobPolyFam p R) (mulFam p (WittVector.frobenius w) n) =
      (((cVec p (WittVector.frobenius w) * WittVector.frobenius (xTaut p R)).coeff n :
        MvPolynomial ℕ R) : MvPowerSeries ℕ R) := by
    have hf : frobPolyFam p R = fun m => (frobPoly p R m : MvPowerSeries ℕ R) := rfl
    rw [hf, mulFam_apply, ← coe_aeval, aeval_mulPoly, mk_frobPoly]
  rw [hL, hRt, map_mul, frobenius_cVec]

theorem subst_teichFam_frobPolyFam (a : R) (n : ℕ) :
    subst (teichFam p a) (frobPolyFam p R n) = subst (frobPolyFam p R) (teichFam p (a ^ p) n) := by
  rw [← mulFam_teichmuller, ← mulFam_teichmuller, ← WittVector.frobenius_teichmuller_eq]
  exact subst_mulFam_frobPolyFam _ n

def curvePoly (R : Type u) [CommRing R] : ℕ → MvPolynomial Unit R
  | 0 => MvPolynomial.X ()
  | _ + 1 => 0

omit hp in
theorem coe_curvePoly (n : ℕ) :
    ((curvePoly R n : MvPolynomial Unit R) : MvPowerSeries Unit R) = CartierModule.curveFam R n := by
  cases n with
  | zero => exact MvPolynomial.coe_X _
  | succ n => exact MvPolynomial.coe_zero

theorem mk_curvePoly :
    WittVector.mk p (curvePoly R) = WittVector.teichmuller p (MvPolynomial.X () : MvPolynomial Unit R) := by
  refine WittVector.ext fun m => ?_
  cases m with
  | zero => rw [WittVector.coeff_mk, WittVector.teichmuller_coeff_zero]; rfl
  | succ m =>
    rw [WittVector.coeff_mk, WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos m)]
    rfl

theorem subst_curveFam_frobPolyFam (n : ℕ) :
    subst (CartierModule.curveFam R) (frobPolyFam p R n) =
      Nat.casesOn n ((PowerSeries.X : PowerSeries R) ^ p) fun _ => 0 := by
  have hc : CartierModule.curveFam R = fun m => ((curvePoly R m : MvPolynomial Unit R) :
      MvPowerSeries Unit R) := funext fun m => (coe_curvePoly m).symm
  rw [hc, frobPolyFam_apply, ← coe_aeval, aeval_frobPoly, mk_curvePoly,
    WittVector.frobenius_teichmuller_eq]
  cases n with
  | zero =>
    rw [WittVector.teichmuller_coeff_zero, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    rfl
  | succ m =>
    rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos m), MvPolynomial.coe_zero]

end WittLaw

namespace CartierModule

variable {p : ℕ} [hp : Fact p.Prime] {d d' : ℕ} {R : Type u} [CommRing R]
variable {Φ : MvFormalGroup d R} {Φ' : MvFormalGroup d' R}

def verschiebungInt [Φ.IsComm] : CartierModule p Φ →+ CartierModule p Φ :=
  precomp WittLaw.isEndo_frobPolyFam

theorem verschiebungInt_eq_precomp [Φ.IsComm] :
    (verschiebungInt : CartierModule p Φ →+ CartierModule p Φ) = precomp WittLaw.isEndo_frobPolyFam :=
  rfl

@[simp] theorem toPowerSeries_verschiebungInt [Φ.IsComm] (f : CartierModule p Φ) :
    (verschiebungInt f).toPowerSeries = fun j => subst (WittLaw.frobPolyFam p R) (f.toPowerSeries j) :=
  rfl

theorem verschiebungInt_eq_verschiebung [Φ.IsComm] [CharP R p] :
    (verschiebungInt : CartierModule p Φ →+ CartierModule p Φ) = verschiebung := by
  refine AddMonoidHom.ext fun f => CartierModule.ext (funext fun j => ?_)
  rw [toPowerSeries_verschiebungInt, toPowerSeries_verschiebung, WittLaw.frobPolyFam_eq_frobFam]

theorem verschiebungInt_apply_eq_verschiebung [Φ.IsComm] [CharP R p] (f : CartierModule p Φ) :
    verschiebungInt f = verschiebung f := by
  rw [verschiebungInt_eq_verschiebung]

theorem frobenius_verschiebungInt [Φ.IsComm] (f : CartierModule p Φ) :
    frobenius (verschiebungInt f) = (p : ℕ) • f := by
  apply CartierModule.ext
  funext j
  rw [verschiebungInt, frobenius, precomp_precomp, ← subst_nsmulFam]
  congr 1
  funext k
  exact WittLaw.subst_verFam_frobPolyFam k

theorem frobenius_verschiebungInt_eq_smul [Φ.IsComm] (f : CartierModule p Φ) :
    frobenius (verschiebungInt f) = (p : WittVector p R) • f := by
  rw [frobenius_verschiebungInt, natCast_smul_eq_nsmul']

theorem smul_verschiebungInt [Φ.IsComm] (w : WittVector p R) (f : CartierModule p Φ) :
    w • verschiebungInt f = verschiebungInt (WittVector.frobenius w • f) := by
  apply CartierModule.ext
  funext j
  show (precomp _ (precomp _ f)).toPowerSeries j = (precomp _ (precomp _ f)).toPowerSeries j
  rw [precomp_precomp, precomp_precomp]
  congr 1
  funext n
  exact WittLaw.subst_mulFam_frobPolyFam w n

theorem homothety_verschiebungInt [Φ.IsComm] (a : R) (f : CartierModule p Φ) :
    homothety a (verschiebungInt f) = verschiebungInt (homothety (a ^ p) f) := by
  apply CartierModule.ext
  funext j
  show (precomp _ (precomp _ f)).toPowerSeries j = (precomp _ (precomp _ f)).toPowerSeries j
  rw [precomp_precomp, precomp_precomp]
  congr 1
  funext n
  exact WittLaw.subst_teichFam_frobPolyFam a n

theorem teichmuller_smul_verschiebungInt [Φ.IsComm] (a : R) (f : CartierModule p Φ) :
    WittVector.teichmuller p a • verschiebungInt f =
      verschiebungInt (WittVector.teichmuller p (a ^ p) • f) := by
  rw [teichmuller_smul, teichmuller_smul, homothety_verschiebungInt]

theorem map_verschiebungInt [Φ.IsComm] [Φ'.IsComm] (φ : Φ.Hom Φ') (f : CartierModule p Φ) :
    map φ (verschiebungInt f) = verschiebungInt (map φ f) :=
  map_precomp φ _ f

theorem endAct_verschiebungInt [Φ.IsComm] (φ : MvFormalGroup.End Φ) (f : CartierModule p Φ) :
    endAct φ (verschiebungInt f) = verschiebungInt (endAct φ f) :=
  map_precomp φ _ f

theorem verschiebungInt_nsmul [Φ.IsComm] (n : ℕ) (f : CartierModule p Φ) :
    verschiebungInt (n • f) = n • verschiebungInt f :=
  map_nsmul _ _ _

theorem toPowerSeries_verschiebungInt_iterate [Φ.IsComm] (f : CartierModule p Φ) (N : ℕ) (j : Fin d) :
    ((⇑(verschiebungInt (p := p) (Φ := Φ)))^[N] f).toPowerSeries j =
      (fun g : MvPowerSeries ℕ R => subst (WittLaw.frobPolyFam p R) g)^[N] (f.toPowerSeries j) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show subst _ (((⇑(verschiebungInt (p := p) (Φ := Φ)))^[N] f).toPowerSeries j) = _
    rw [ih]

theorem curve_verschiebungInt [Φ.IsComm] (f : CartierModule p Φ) (j : Fin d) :
    curve (verschiebungInt f) j = PowerSeries.expand p hp.out.ne_zero (curve f j) := by
  show subst (curveFam R) (subst (WittLaw.frobPolyFam p R) (f.toPowerSeries j)) =
    MvPowerSeries.expand p hp.out.ne_zero (subst (curveFam R) (f.toPowerSeries j))
  rw [MvPowerSeries.expand, substAlgHom_apply,
    subst_comp_subst_apply WittLaw.hasSubst_frobPolyFam hasSubst_curveFam,
    subst_comp_subst_apply hasSubst_curveFam (HasSubst.X_pow hp.out.ne_zero)]
  congr 1
  funext n
  rw [WittLaw.subst_curveFam_frobPolyFam]
  cases n with
  | zero =>
    show (PowerSeries.X : PowerSeries R) ^ p =
      subst (fun s : Unit => (X s : MvPowerSeries Unit R) ^ p) PowerSeries.X
    rw [PowerSeries.X, subst_X (HasSubst.X_pow hp.out.ne_zero)]
  | succ m =>
    show (0 : PowerSeries R) = subst (fun s : Unit => (X s : MvPowerSeries Unit R) ^ p) (0 : PowerSeries R)
    rw [← coe_substAlgHom (HasSubst.X_pow hp.out.ne_zero), map_zero]

theorem tangent_verschiebungInt [Φ.IsComm] (f : CartierModule p Φ) :
    tangent (verschiebungInt f) = 0 := by
  funext j
  rw [← coeff_one_curve, curve_verschiebungInt, PowerSeries.coeff_expand, if_neg]
  · rfl
  · intro h
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h)

namespace Examples

theorem frobenius_verschiebungInt_addLinear (v : Fin d → R) :
    frobenius (verschiebungInt (addLinear p v)) = (p : ℕ) • addLinear p v :=
  frobenius_verschiebungInt _

theorem tangent_verschiebungInt_addLinear (v : Fin d → R) :
    tangent (verschiebungInt (addLinear p v)) = 0 :=
  tangent_verschiebungInt _

end Examples

end CartierModule

end MvFormalGroup

end


