-- Prove2me | solution 1 for NullConeJT.jt_symplectic_potential
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:32:34.397167+00:00
-- url     : https://prove2.me/submissions/2538aec5-ae5f-4eec-b9b5-1e28ac99d98e

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Definitions.hex_36.hex_cc.Def_NullConeJTSymplecticPotential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open NullConeJT

private theorem alongTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → F} {p : Point} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private theorem alongSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → F} {p : Point} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (p.1, x)) (fderiv ℝ f p (0, 1)) p.2 :=
  h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private theorem coordinateDifferential {f : Point → ℝ} {p : Point} (h : DifferentiableAt ℝ f p) :
    jtDifferential f p = (fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1)) := by
  unfold jtDifferential
  rw [(alongTime h).deriv, (alongSpace h).deriv]

private theorem coordinateExterior {a : OneForm} {p : Point} (h : DifferentiableAt ℝ a p) :
    exterior a p = (fderiv ℝ a p (1, 0)).2 - (fderiv ℝ a p (0, 1)).1 := by
  have t : HasDerivAt (fun x => (a (x, p.2)).2) (fderiv ℝ a p (1, 0)).2 p.1 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 (alongTime h)
  have s : HasDerivAt (fun x => (a (p.1, x)).1) (fderiv ℝ a p (0, 1)).1 p.2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 (alongSpace h)
  unfold exterior
  rw [t.deriv, s.deriv]

private theorem exteriorAdd {a b : OneForm} {p : Point}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    exterior (fun q => a q + b q) p = exterior a p + exterior b p := by
  have h : HasFDerivAt (fun q => a q + b q) (fderiv ℝ a p + fderiv ℝ b p) p :=
    ha.hasFDerivAt.add hb.hasFDerivAt
  rw [coordinateExterior h.differentiableAt, h.fderiv, coordinateExterior ha, coordinateExterior hb]
  simp only [add_apply, Prod.snd_add, Prod.fst_add]
  ring

private theorem exteriorSub {a b : OneForm} {p : Point}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    exterior (fun q => a q - b q) p = exterior a p - exterior b p := by
  have h : HasFDerivAt (fun q => a q - b q) (fderiv ℝ a p - fderiv ℝ b p) p :=
    ha.hasFDerivAt.sub hb.hasFDerivAt
  rw [coordinateExterior h.differentiableAt, h.fderiv, coordinateExterior ha, coordinateExterior hb]
  simp only [sub_apply, Prod.snd_sub, Prod.fst_sub]
  ring

private theorem exteriorSMul {f : Point → ℝ} {a : OneForm} {p : Point}
    (hf : DifferentiableAt ℝ f p) (ha : DifferentiableAt ℝ a p) :
    exterior (fun q => f q • a q) p =
      wedge (jtDifferential f p) (a p) + f p * exterior a p := by
  have h : HasFDerivAt (fun q => f q • a q)
      (f p • fderiv ℝ a p + (fderiv ℝ f p).smulRight (a p)) p :=
    hf.hasFDerivAt.smul ha.hasFDerivAt
  rw [coordinateExterior h.differentiableAt, h.fderiv, coordinateExterior ha, coordinateDifferential hf]
  simp [wedge, smul_eq_mul]
  ring

private theorem exteriorShift (a b : OneForm) (t : ℝ) (p : Point)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    exterior (fun q => a q + t • b q) p = exterior a p + t * exterior b p := by
  have ht : DifferentiableAt ℝ (fun _ : Point => t) p := differentiableAt_const t
  have htb : DifferentiableAt ℝ (fun q => t • b q) p := ht.smul hb
  rw [exteriorAdd ha htb, exteriorSMul ht hb, jtDifferential]
  simp [wedge]

private theorem differentialShift (f v : Point → ℝ) (t : ℝ) (p : Point)
    (hf : DifferentiableAt ℝ f p) (hv : DifferentiableAt ℝ v p) :
    jtDifferential (fun q => f q + t * v q) p =
      jtDifferential f p + t • jtDifferential v p := by
  have h : HasFDerivAt (fun q => f q + t * v q) (fderiv ℝ f p + t • fderiv ℝ v p) p :=
    hf.hasFDerivAt.add (hv.hasFDerivAt.const_mul t)
  rw [coordinateDifferential h.differentiableAt, h.fderiv,
    coordinateDifferential hf, coordinateDifferential hv]
  simp [smul_eq_mul]

private theorem affine (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)

private theorem wedgeAffine (a b da db : Point) :
    HasDerivAt (fun t : ℝ => wedge (a + t • da) (b + t • db))
      (wedge da b + wedge a db) 0 := by
  have h := ((affine a.1 da.1).mul (affine b.2 db.2)).sub
      ((affine a.2 da.2).mul (affine b.1 db.1))
  refine h.congr_deriv ?_
  simp [wedge]
  ring

private theorem hodgeContraction (a b P Q : Point) :
    wedge Q (jtHodgeCovector a b P) =
      -(wedge P b / wedge a b) * wedge Q b + (wedge a P / wedge a b) * wedge a Q := by
  simp [jtHodgeCovector, wedge, smul_eq_mul]
  ring

private theorem scalarFirstVariation (a b P da db Q : Point) (nondegenerate : wedge a b ≠ 0) :
    HasDerivAt
      (fun t : ℝ =>
        let a' := a + t • da
        let b' := b + t • db
        let q := P + t • Q
        let J := wedge a' b'
        show ℝ from -(1 / 2 : ℝ) * (-((wedge q b' / J) ^ 2) + (wedge a' q / J) ^ 2) * J)
      (jtMatterCoframeVariation a b P da db - wedge Q (jtHodgeCovector a b P)) 0 := by
  have vol := wedgeAffine a b da db
  have vol0 : wedge (a + (0 : ℝ) • da) (b + (0 : ℝ) • db) ≠ 0 := by
    simpa using nondegenerate
  have time := (wedgeAffine P b Q db).div vol vol0
  have space := (wedgeAffine a P da Q).div vol vol0
  have h := ((((time.pow 2).neg.add (space.pow 2))).const_mul (-(1 / 2 : ℝ))).mul vol
  refine h.congr_deriv ?_
  rw [hodgeContraction]
  simp [jtMatterCoframeVariation]
  field_simp [nondegenerate]
  ring

private theorem exteriorPotential (f v : JTChartFields) (p : Point)
    (hm : ∀ i, DifferentiableAt ℝ (f.multipliers i) p)
    (hv0 : DifferentiableAt ℝ v.e0 p) (hv1 : DifferentiableAt ℝ v.e1 p)
    (hvspin : DifferentiableAt ℝ v.spin p)
    (hvScalar : DifferentiableAt ℝ v.scalar p)
    (hcurrent : DifferentiableAt ℝ (jtScalarCurrent f) p) :
    exterior (jtSymplecticPotential f v) p =
      wedge (jtDifferential (f.multipliers 0) p) (v.e0 p) + f.multipliers 0 p * exterior v.e0 p +
      (wedge (jtDifferential (f.multipliers 1) p) (v.e1 p) + f.multipliers 1 p * exterior v.e1 p) +
      (wedge (jtDifferential (f.multipliers 2) p) (v.spin p) + f.multipliers 2 p * exterior v.spin p) -
      (wedge (jtDifferential v.scalar p) (jtScalarCurrent f p) +
        v.scalar p * exterior (jtScalarCurrent f) p) := by
  have h0 : DifferentiableAt ℝ (fun q => f.multipliers 0 q • v.e0 q) p := (hm 0).smul hv0
  have h1 : DifferentiableAt ℝ (fun q => f.multipliers 1 q • v.e1 q) p := (hm 1).smul hv1
  have hspin : DifferentiableAt ℝ (fun q => f.multipliers 2 q • v.spin q) p := (hm 2).smul hvspin
  have hscalar : DifferentiableAt ℝ (fun q => v.scalar q • jtScalarCurrent f q) p := hvScalar.smul hcurrent
  have h01 : DifferentiableAt ℝ (fun q => f.multipliers 0 q • v.e0 q + f.multipliers 1 q • v.e1 q) p :=
    h0.add h1
  have hgrav : DifferentiableAt ℝ (fun q => f.multipliers 0 q • v.e0 q + f.multipliers 1 q • v.e1 q +
      f.multipliers 2 q • v.spin q) p := h01.add hspin
  unfold jtSymplecticPotential
  rw [exteriorSub hgrav hscalar, exteriorAdd h01 hspin, exteriorAdd h0 h1,
    exteriorSMul (hm 0) hv0, exteriorSMul (hm 1) hv1, exteriorSMul (hm 2) hvspin,
    exteriorSMul hvScalar hcurrent]

theorem solution (L : ℝ) (f v : JTChartFields) (p : Point)
    (nondegenerate : wedge (f.e0 p) (f.e1 p) ≠ 0)
    (he0 : DifferentiableAt ℝ f.e0 p) (he1 : DifferentiableAt ℝ f.e1 p)
    (hspin : DifferentiableAt ℝ f.spin p) (hscalar : DifferentiableAt ℝ f.scalar p)
    (hm : ∀ i, DifferentiableAt ℝ (f.multipliers i) p)
    (hv0 : DifferentiableAt ℝ v.e0 p) (hv1 : DifferentiableAt ℝ v.e1 p)
    (hvspin : DifferentiableAt ℝ v.spin p) (hvScalar : DifferentiableAt ℝ v.scalar p)
    (hcurrent : DifferentiableAt ℝ (jtScalarCurrent f) p) :
    (∀ a b : Point,
      let J := wedge (f.e0 p) (f.e1 p)
      wedge a (jtHodgeCovector (f.e0 p) (f.e1 p) b) =
        J * (-(wedge a (f.e1 p) / J * (wedge b (f.e1 p) / J)) +
             wedge (f.e0 p) a / J * (wedge (f.e0 p) b / J))) ∧
    HasDerivAt (fun t => jtBulkDensity L (shiftJTFields f v t) p)
      (jtEulerVariation L f v p + exterior (jtSymplecticPotential f v) p) 0 := by
  refine ⟨?_, ?_⟩
  · intro a b
    dsimp only
    rw [hodgeContraction]
    field_simp [nondegenerate]
  let shifted := shiftJTFields f v
  let constraint := fun (i : Fin 3) t =>
    constraints (shifted t).e0 (shifted t).e1 (shifted t).spin L p i
  have t0 : HasDerivAt (constraint 0)
      (exterior v.e0 p + (wedge (v.spin p) (f.e1 p) + wedge (f.spin p) (v.e1 p))) 0 := by
    have heq : constraint 0 = fun t => exterior f.e0 p + t * exterior v.e0 p +
        wedge (f.spin p + t • v.spin p) (f.e1 p + t • v.e1 p) := by
      funext t
      change exterior (fun q => f.e0 q + t • v.e0 q) p + _ = _
      rw [exteriorShift f.e0 v.e0 t p he0 hv0]
      rfl
    rw [heq]
    exact (affine _ _).add (wedgeAffine _ _ _ _)
  have t1 : HasDerivAt (constraint 1)
      (exterior v.e1 p + (wedge (v.spin p) (f.e0 p) + wedge (f.spin p) (v.e0 p))) 0 := by
    have heq : constraint 1 = fun t => exterior f.e1 p + t * exterior v.e1 p +
        wedge (f.spin p + t • v.spin p) (f.e0 p + t • v.e0 p) := by
      funext t
      change exterior (fun q => f.e1 q + t • v.e1 q) p + _ = _
      rw [exteriorShift f.e1 v.e1 t p he1 hv1]
      rfl
    rw [heq]
    exact (affine _ _).add (wedgeAffine _ _ _ _)
  have curvature : HasDerivAt (constraint 2)
      (exterior v.spin p + (L ^ 2)⁻¹ * (wedge (v.e0 p) (f.e1 p) + wedge (f.e0 p) (v.e1 p))) 0 := by
    have heq : constraint 2 = fun t => exterior f.spin p + t * exterior v.spin p +
        (L ^ 2)⁻¹ * wedge (f.e0 p + t • v.e0 p) (f.e1 p + t • v.e1 p) := by
      funext t
      change exterior (fun q => f.spin q + t • v.spin q) p + _ = _
      rw [exteriorShift f.spin v.spin t p hspin hvspin]
      rfl
    rw [heq]
    exact (affine _ _).add ((wedgeAffine _ _ _ _).const_mul (L ^ 2)⁻¹)
  have matter : HasDerivAt (fun t =>
      scalarDensity (shifted t).e0 (shifted t).e1 (shifted t).scalar p)
      (jtMatterCoframeVariation (f.e0 p) (f.e1 p) (jtDifferential f.scalar p) (v.e0 p) (v.e1 p) -
        wedge (jtDifferential v.scalar p) (jtScalarCurrent f p)) 0 := by
    have eq :
        (fun t => scalarDensity (shifted t).e0 (shifted t).e1 (shifted t).scalar p) =
          fun t : ℝ =>
            let a := f.e0 p + t • v.e0 p
            let b := f.e1 p + t • v.e1 p
            let q := jtDifferential f.scalar p + t • jtDifferential v.scalar p
            let J := wedge a b
            show ℝ from -(1 / 2 : ℝ) * (-((wedge q b / J) ^ 2) + (wedge a q / J) ^ 2) * J := by
      funext t
      change
        (let a := (shifted t).e0 p
         let b := (shifted t).e1 p
         let q := jtDifferential (fun q => f.scalar q + t * v.scalar q) p
         let J := wedge a b
         show ℝ from -(1 / 2 : ℝ) * (-((wedge q b / J) ^ 2) + (wedge a q / J) ^ 2) * J) = _
      rw [differentialShift f.scalar v.scalar t p hscalar hvScalar]
      rfl
    rw [eq]
    exact scalarFirstVariation _ _ _ _ _ _ nondegenerate
  have bulk :
      (fun t => jtBulkDensity L (shifted t) p) =
        fun t => (f.multipliers 0 p + t * v.multipliers 0 p) * constraint 0 t +
          (f.multipliers 1 p + t * v.multipliers 1 p) * constraint 1 t +
          (f.multipliers 2 p + t * v.multipliers 2 p) * constraint 2 t +
          scalarDensity (shifted t).e0 (shifted t).e1 (shifted t).scalar p := by
    funext t
    simp [jtBulkDensity, density, Fin.sum_univ_three, constraint, shifted, shiftJTFields]
  change HasDerivAt (fun t => jtBulkDensity L (shifted t) p)
    (jtEulerVariation L f v p + exterior (jtSymplecticPotential f v) p) 0
  rw [bulk]
  have h := ((((affine (f.multipliers 0 p) (v.multipliers 0 p)).mul t0).add
    ((affine (f.multipliers 1 p) (v.multipliers 1 p)).mul t1)).add
    ((affine (f.multipliers 2 p) (v.multipliers 2 p)).mul curvature)).add matter
  refine h.congr_deriv ?_
  rw [exteriorPotential f v p hm hv0 hv1 hvspin hvScalar hcurrent]
  simp [jtEulerVariation, jtAlgebraicVariation, Fin.sum_univ_three, constraint, shifted, shiftJTFields]
  ring
