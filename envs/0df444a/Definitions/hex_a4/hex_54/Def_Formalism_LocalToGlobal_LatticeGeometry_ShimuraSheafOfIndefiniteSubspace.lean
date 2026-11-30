-- Prove2me | Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
-- name    : Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:08:30.752656+00:00
-- url     : https://prove2.me/theorems/a454d711-6247-572a-bd45-34283d805cad
-- title:
--   Shimura Sheaf Of Indefinite Subspace
-- statement:
--   Definitions and structural lemmas for Shimura Sheaf Of Indefinite Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}
theorem permExp_degree_eq_dimFl {ι : Type} [Fintype ι] {N : ℕ} (σ : ι → Equiv.Perm (Fin N)) :
    (Formalism.DegreeFormula.permExp σ).degree = Formalism.DegreeFormula.dimFl ι N := by
  rw [Finsupp.degree_eq_sum]
  simp only [Formalism.DegreeFormula.permExp, Finsupp.coe_equivFunOnFinite_symm]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ τ : ι, ∑ i : Fin N, (N - 1 - ((σ τ i : Fin N) : ℕ)) = N * (N - 1) / 2 := by
    intro τ
    rw [Equiv.sum_comp (σ τ) (fun i : Fin N => N - 1 - (i : ℕ))]
    rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N]
    rw [Finset.sum_range_reflect (fun i => i) N]
    exact Finset.sum_range_id N
  simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, Formalism.DegreeFormula.dimFl]
theorem chernOf_homog (Tau : Type) [Fintype Tau] (N : ℕ) (vol : ℝ) (P : MvPolynomial (DV.Rt Tau N) ℝ)
    (d : ℕ) (hd : d ≠ Formalism.DegreeFormula.dimFl Tau N) (hP : P.IsHomogeneous d) : chernOf Tau N vol P = 0 := by
  have hc : ∀ σ : Tau → Equiv.Perm (Fin N), P.coeff (Formalism.DegreeFormula.permExp σ) = 0 := fun σ =>
    hP.coeff_eq_zero (by rw [permExp_degree_eq_dimFl]; exact fun h => hd h.symm)
  simp [chernOf, degFlL, LinearMap.sum_apply, MvPolynomial.lcoeff_apply, hc]
def toShimX {w : Dat D Lev} (U : ShimU D G jC ng w) (h : w.Indef) (lev : Finset ℕ)
    (hlev : ∀ p ∈ lev, p.Prime) : DV.ShimX D.what₂.Tau where
  N := w.N
  j := w.j
  j_pos := h.1
  j_lt := h.2
  lev := lev
  lev_prime := hlev
  Comp := U.Comp
  vol := U.cx.vol
  chern := U.cx.chern
  chern_homog := fun P d hd hP => chernOf_homog D.what₂.Tau w.N U.cx.vol P d hd hP
  arDeg := U.pad.arDeg
  arDeg_homog := U.pad.arDeg_homog
  arMix := U.pad.arMix
  arMix_HT := U.pad.arMix_HT
  arMix_DR := U.pad.arMix_DR
  CurveHT := U.pad.CurveHT
  degHT := U.pad.degHT
  CurveDR := U.pad.CurveDR
  degDR := U.pad.degDR
  FibComp := U.pad.FibComp
  fibInBd := U.pad.fibInBd
  Pt := U.pad.Pt
  phiDR := U.pad.phiDR
  phiMod := U.pad.phiMod
  phiFr := U.pad.phiFr
  XC := U.cx.XC
  rfn := U.cx.rfn
  rfn_ge := U.cx.rfn_ge
  hLo := U.cx.hLo
  hUp := U.cx.hUp
  hLo_le := U.cx.hLo_le
  connN := U.cx.connN
  curvN := U.cx.curvN
  compOf := U.cx.compOf
  normDetInf := U.cx.normDetInf
  compPt := U.pad.compPt
  normDetT := U.pad.normDetT
  normDetH := U.pad.normDetH
  htDetT := U.pad.htDetT
  ALB := U.alg.ALB
  arSelf := fun L => ∑ c, U.alg.arSelfC L c
  arSelfC := U.alg.arSelfC
  arSelf_sum := fun _ => rfl
  geo := fun L => ∑ c, U.alg.geoC L c
  geoC := U.alg.geoC
  geo_sum := fun _ => rfl
  arVol := U.alg.arVol
  semipos := U.alg.semipos
  nefFib := U.alg.nefFib
  arNef := U.alg.arNef
  Mbar := U.alg.Mbar
structure CompatibleLevelPrimes (X : DivX D) (levPr : X.Lev → Finset ℕ) (hlev : ∀ κ, ∀ p ∈ levPr κ, p.Prime)
    (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w) : Prop where
  lev : X.levPr = levPr
  shv : ∀ (w : Dat D X.Lev) (h : w.Indef), X.shv w.S w.κ = toShimX (U w) h (levPr w.κ) (hlev w.κ)
structure CompatiblePlaces' (X : DivX D) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w) : Prop where
  wt : ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p), X.wtP p la = wtL D p (ePl p la)
  jc : ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p), X.jC p la = jC p (ePl p la)
  mp : ∀ (w : Dat D X.Lev), w.Indef → ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p),
    X.Mp w.S w.κ p la = (U w).pad.Mp p (ePl p la)
  md : ∀ (w : Dat D X.Lev), w.Indef → ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p),
    HEq (X.md w.S w.κ p la) ((U w).pad.md p (ePl p la))
  curveM : ∀ (w : Dat D X.Lev), w.Indef → ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p),
    HEq (X.CurveM w.S w.κ p la) ((U w).pad.CurveM p (ePl p la))
  degM : ∀ (w : Dat D X.Lev), w.Indef → ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p),
    HEq (X.degM w.S w.κ p la) ((U w).pad.degM p (ePl p la))
  htMdl : ∀ (w : Dat D X.Lev), w.Indef → ∀ (p : ℕ) [Fact p.Prime] (la : X.PlP p),
    HEq (X.htMdl w.S w.κ p la) ((U w).pad.htMdl p (ePl p la))

  htCurve : ∀ (w : Dat D X.Lev), w.Indef → ∀ (p : ℕ) [Fact p.Prime] (c : (X.shv w.S w.κ).CurveHT p)
    (c' : (U w).pad.CurveHT p), HEq c c' →
      ePl p (X.htCurve w.S w.κ p c).1 = c'.1 ∧ HEq (X.htCurve w.S w.κ p c).2 c'.2
structure CompatibleGeometry (X : DivX D) (κg : X.Lev) (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (U (datW D κg j)).Comp) : Prop where
  yv : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) c, X.Yv j c = (U (datW D κg j)).alg.Yv (eC j h1 h2 c)
  ybd : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) c, HEq (X.Ybd j c) ((U (datW D κg j)).alg.Ybd (eC j h1 h2 c))
  lw : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) c (la : D.what₂.Tau → Fin D.R.r → ℤ),
    HEq (X.Lw j c la) ((U (datW D κg j)).alg.Lw (eC j h1 h2 c)
      (fun τ i => la τ (Fin.cast (datW_N D κg j) i)))
structure TiedX (X : DivX D) (levPr : X.Lev → Finset ℕ) (hlev : ∀ κ, ∀ p ∈ levPr κ, p.Prime) (κg : X.Lev)
    (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p) (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (U (datW D κg j)).Comp) : Prop where
  shv : CompatibleLevelPrimes X levPr hlev U
  pl : CompatiblePlaces' X ePl U
  geo : CompatibleGeometry X κg U eC

  lev_κg : levPr κg = Finset.univ.image D.host.g
def MumfordU {w : Dat D Lev} (U : ShimU D G jC ng w) : Prop :=
  ∀ (c : U.Comp) (la : D.what₂.Tau → Fin w.N → ℤ),
    ((G.inter (U.alg.Yv c) (fun _ => U.alg.Lw c la) : ℤ) : ℝ) =
      U.cx.volC c * (by classical exact Formalism.DegreeFormula.flagDeg D.what₂.Tau w.N (fun τ i => (la τ i : ℝ)))
def CurveHTDom {w : Dat D Lev} (U : ShimU D G jC ng w) : Prop :=
  ∀ (p : ℕ) (n : ℕ) (Z' : (U.pad.loc p).Mdl), p.Prime → 3 ≤ n →
    (U.pad.loc p).IsHTBlowup Z' ((U.pad.loc p).Xn n) → ∀ c : U.pad.CurveHT p,
      ∃ (C : (U.pad.ex p).CrvS Z') (m : ℕ), 0 < m ∧ ∀ (τ : D.what₂.Tau) (i : Fin w.N),
        (m : ℝ) * U.pad.degHT p c (τ, i) = ((U.pad.ex p).degGr C (D.eTau τ) ((i : ℕ) + 1) : ℝ)
end Formalism.L2.Geo


