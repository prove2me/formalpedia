-- Prove2me | Definitions.hex_3d.hex_08.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2
-- name    : WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:21:53.871804+00:00
-- url     : https://prove2.me/theorems/3d0846df-c669-59ef-a94c-29fa28b9bd76
-- title:
--   The degree-two cohomology of a curve as a system
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. `eH ν`: $H^2(X,\Lambda_\nu)\cong\mathbb Z/\ell^{\nu+1}$, compatible with reduction and with the transition maps (multiplication by $\ell$); `wIso`: the resulting isomorphism of systems with `Lseq`.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, construction of the trace for curves, pp. 136–137 (PDF pp. 152–153): H²(X, μ_n) ≅ ℤ/n through the Kummer sequence, and for a non-complete curve through its smooth compactification. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_02.hex_f0.Def_WeilConjectures_Etale_CurveSystemsHeavy2
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree-two cohomology of a curve as a system -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveTr

open WeilConjectures.Etale WeilConjectures.TraceFormula.Assembly WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

section Curve

variable {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
  (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  {ℓ} (hℓ : (ℓ : K) ≠ 0)
  {ζ : ℕ → K} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

/-- `H²(X, Λ_ν) ≅ ZMod (ℓ^{ν+1})`. -/
def eH (ν : ℕ) : Hfin ℓ Cb ν 2 ≃+ ZMod (ℓ ^ (ν + 1)) :=
  (hIso (zetaIso c ℓ hζ ν) 2).trans
    (HigherDirectImage.Curve.H2muEquivZMod c (ℓ ^ (ν + 1)) (natCast_pow_ne_zero ℓ hℓ _))

include hζℓ in

theorem eH_redH (ν : ℕ) (x : Hfin ℓ Cb (ν + 1) 2) :
    eH c hℓ hζ ν (redH ℓ Cb ν 2 x) = redZ ν (eH c hℓ hζ (ν + 1) x) := by
  letI := ffAlg c
  have := hasPrincipalDivisors_ff c
  have hb : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := natCast_pow_ne_zero ℓ hℓ _
  have hbℓ : ((ℓ ^ (ν + 1) * ℓ : ℕ) : K) ≠ 0 := natCast_pow_ne_zero ℓ hℓ (ν + 1 + 1)
  have key : ∀ (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
      (w' : AlgebraicCurve.Pic K Cb.functionField),
      HigherDirectImage.Curve.H2muEquivZMod c n hn (picQuotEquivH2mu c n hn (QuotientAddGroup.mk w')) =
        ((WeilConjectures.Curve.picDeg K Cb.functionField w' : ℤ) : ZMod n) := by
    intro n _ hn w'
    rw [HigherDirectImage.Curve.H2muEquivZMod, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rfl
  set z := Sheaf.H.map (zetaIso c ℓ hζ (ν + 1)).hom 2 x
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective
    ((picQuotEquivH2mu c (ℓ ^ (ν + 1) * ℓ) hbℓ).symm z)
  have hz : z = picQuotEquivH2mu c (ℓ ^ (ν + 1) * ℓ) hbℓ (QuotientAddGroup.mk w) := by
    rw [hw, AddEquiv.apply_symm_apply]
  have h1 : Sheaf.H.map (zetaIso c ℓ hζ ν).hom 2 (redH ℓ Cb ν 2 x) =
      picQuotEquivH2mu c (ℓ ^ (ν + 1)) hb (QuotientAddGroup.mk w) := by
    rw [zetaIso_redH c ℓ hζ hζℓ, ← H_map_muMap_picQuot c ℓ (ℓ ^ (ν + 1)) hb hbℓ w]
    exact congrArg _ hz
  have e2 : HigherDirectImage.Curve.H2muEquivZMod c (ℓ ^ (ν + 1 + 1)) (natCast_pow_ne_zero ℓ hℓ _)
      (picQuotEquivH2mu c (ℓ ^ (ν + 1) * ℓ) hbℓ (QuotientAddGroup.mk w)) =
      ((WeilConjectures.Curve.picDeg K Cb.functionField w : ℤ) : ZMod (ℓ ^ (ν + 1 + 1))) :=
    key (ℓ ^ (ν + 1) * ℓ) hbℓ w
  change HigherDirectImage.Curve.H2muEquivZMod c (ℓ ^ (ν + 1)) (natCast_pow_ne_zero ℓ hℓ _)
      (Sheaf.H.map (zetaIso c ℓ hζ ν).hom 2 (redH ℓ Cb ν 2 x)) =
    redZ ν (HigherDirectImage.Curve.H2muEquivZMod c (ℓ ^ (ν + 1 + 1)) (natCast_pow_ne_zero ℓ hℓ _) z)
  rw [h1, hz, key, e2]
  exact (map_intCast (redZ ν) _).symm

include c hℓ hζ hζℓ in
lemma redH_surj (ν : ℕ) : Function.Surjective (redH ℓ Cb ν 2) := by
  intro y
  obtain ⟨b, hb⟩ := ZMod.ringHom_surjective (redZ ν) (eH c hℓ hζ ν y)
  refine ⟨(eH c hℓ hζ (ν + 1)).symm b, (eH c hℓ hζ ν).injective ?_⟩
  rw [eH_redH c hℓ hζ hζℓ, AddEquiv.apply_symm_apply, hb]

include hζℓ in

theorem eH_iota (ν : ℕ) (y : Hfin ℓ Cb ν 2) :
    eH c hℓ hζ (ν + 1) (Sheaf.H.map ((constantSheaf (smallEtaleSiteTopology Cb) Ab.{1}).map
      (iotaLam.{0} ℓ ν)) 2 y) = mulEll ℓ ν (eH c hℓ hζ ν y) := by
  obtain ⟨x, rfl⟩ := redH_surj c hℓ hζ hζℓ ν y
  have hcomp : Sheaf.H.map ((constantSheaf (smallEtaleSiteTopology Cb) Ab.{1}).map
      (iotaLam.{0} ℓ ν)) 2 (redH ℓ Cb ν 2 x) = ℓ • x := by
    exact (iotaH_redH ℓ Cb ν 2 x).trans (redH_iotaH ℓ Cb (ν + 1) 2 x)
  rw [hcomp, map_nsmul, eH_redH c hℓ hζ hζℓ]
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (eH c hℓ hζ (ν + 1) x)
  rw [← hk, map_intCast, mulEll_intCast, nsmul_eq_mul]

/-- `eH`, with values in the lifted group. -/
def eL (ν : ℕ) : Hfin ℓ Cb ν 2 ≃+ ULift.{1} (ZMod (ℓ ^ (ν + 1))) :=
  (eH c hℓ hζ ν).trans AddEquiv.ulift.symm

include hζℓ in

/-- The map of systems from `H²(X, Λ_ν)` to `Lseq ℓ`. -/
def wHom : Dsh ℓ Cb ⋙ Hq Cb 2 ⟶ Lseq ℓ :=
  NatTrans.ofSequence (fun ν ↦ (eL c hℓ hζ ν).toAddCommGrpIso.hom) (fun ν ↦ by
    have hL : (Lseq ℓ).map (homOfLE (ν.le_add_right 1)) = iotaLam.{0} ℓ ν :=
      Functor.ofSequence_map_homOfLE_succ _ ν
    ext y
    change ULift.up (eH c hℓ hζ (ν + 1) (Sheaf.H.map
      ((constantSheaf (smallEtaleSiteTopology Cb) Ab.{1}).map
        ((Lseq ℓ).map (homOfLE (ν.le_add_right 1)))) 2 y)) =
      ((Lseq ℓ).map (homOfLE (ν.le_add_right 1))) (ULift.up (eH c hℓ hζ ν y))
    rw [hL]
    exact ULift.ext _ _ (eH_iota c hℓ hζ hζℓ ν y))

/-- Each component of `wHom` is an isomorphism. Registered as an instance. -/
instance instIsIsoAddCommGrpCatAppNatWHom (ν : ℕ) : IsIso ((wHom c hℓ hζ hζℓ).app ν) := by
  simp only [wHom, NatTrans.ofSequence_app]
  infer_instance

/-- The system `H²(X, Λ_ν)` is isomorphic to `Lseq ℓ`. -/
def wIso : Dsh ℓ Cb ⋙ Hq Cb 2 ≅ Lseq ℓ :=
  haveI : IsIso (wHom c hℓ hζ hζℓ) := NatIso.isIso_of_isIso_app _
  asIso (wHom c hℓ hζ hζℓ)

end Curve

end WeilConjectures.PoincareDuality.CurveTr


