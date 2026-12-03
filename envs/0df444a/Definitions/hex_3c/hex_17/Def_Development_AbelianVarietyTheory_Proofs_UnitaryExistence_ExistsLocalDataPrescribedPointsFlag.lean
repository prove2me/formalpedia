-- Prove2me | Definitions.hex_3c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalDataPrescribedPointsFlag
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalDataPrescribedPointsFlag
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:04.323999+00:00
-- url     : https://prove2.me/theorems/3c17b08d-32d3-5083-a8ab-52e5101781b9
-- title:
--   Exists Local Data Prescribed Points Flag
-- statement:
--   Definitions and structural lemmas for Exists Local Data Prescribed Points Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLocalDataPrescribedPointsFlag.lean

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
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
namespace GlobalTheory.PrescribedPoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel Formalism.L2.Pj NumberField
def formOf {E : Type} [Field E] [NumberField E] (L : LatB E) (hs : ∀ a b, L.beta a b = L.beta b a)
    (ha : ∀ a a' b, L.beta (a + a') b = L.beta a b + L.beta a' b) : L.Y →ₗ[ℤ] L.Y →ₗ[ℤ] ℝ :=
  (AddMonoidHom.mk' (fun a => (AddMonoidHom.mk' (fun b => L.beta a b)
      (fun b b' => by rw [hs a, ha, hs b, hs b'])).toIntLinearMap)
    (fun a a' => by
      ext b
      simp [ha a a' b])).toIntLinearMap
def LatticeLaws (D : D7) (r j : ℕ) (L : LatB D.host.E) : Prop :=
  (∀ a b, L.beta a b = L.beta b a) ∧ (∀ a a' b, L.beta (a + a') b = L.beta a b + L.beta a' b) ∧
  (∀ (x x' : 𝓞 D.host.E), (x' : D.host.E) = D.host.conj (x : D.host.E) →
    ∀ a b, L.beta (x • a) b = L.beta a (x' • b)) ∧
  (∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ L.Y),
    ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * L.beta (b i) (b k)) ∧
  ∃ ρ : ℕ, Module.finrank ℤ L.Y = 2 * D.R.f * ρ ∧ ρ ≤ j ∧ ρ + j ≤ r
def zeroLattice (D : D7) : LatB D.host.E := ⟨Fin 0 → 𝓞 D.host.E, fun a b => beK D 0 a b⟩
section
variable (D : D7) (r j p : ℕ) (M : MP D p) (Q : Type) (fl : Q → CF p) (Lt : Q → LatB D.host.E)
  (hL : ∀ y, LatticeLaws D r j (Lt y))
@[reducible] def locWithPoints : Loc D r j p where
  Mdl := Unit
  Xm := ()
  YY := ()
  Xn := fun _ => ()
  Pt := fun _ => Q
  fld := fun y => fl y
  Ylat := fun y => (Lt y).Y
  ylAdd := fun _ => inferInstance
  ylMod := fun _ => inferInstance
  ylFree := fun _ => inferInstance
  ylFin := fun _ => inferInstance
  be := fun y => formOf (Lt y) (hL y).1 (hL y).2.1
  be_symm := fun y => (hL y).1
  be_bal := fun y => (hL y).2.2.1
  be_posDef := fun y => (hL y).2.2.2.1
  yl_rank := fun y => by
    obtain ⟨ρ, h1, h2⟩ := (hL y).2.2.2.2
    exact ⟨ρ, h1, fun _ _ => h2⟩
  Gen := fun _ => M.Gn
  abAt := fun _ => True
  Sh := fun _ => Unit
  IsInv := fun _ => True
  IsLocFree := fun _ => True
  Sec := fun _ => PUnit
  secAdd := fun _ => inferInstance
  H0 := fun _ => ⊤
  nrm := fun _ _ _ => 0
  nrm_nonneg := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  norm_le_one_of_mem_sections := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  GIso := fun _ _ => Empty
  vrat := fun _ _ => 0
  Lb := fun _ => ()
  Lb_inv := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  nrmRef := fun _ _ _ => 0
  DVP := M.Gn
  dvRho := fun _ => 0
  Ext := fun _ => Unit
  Chart := fun _ _ _ => Empty
  chAt := fun _ => True
  chOpen := fun _ => True
  chAbExact := fun _ => True
  chModU := fun _ => True
  chConst := fun _ => True

  PL := Unit
  phiAt := fun _ _ _ => 0
  phiAt_zero := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  divGe := fun _ _ _ _ => True
  FJd := Unit
  Chr := fun _ => Unit
  fjN := fun _ _ _ _ => 0
  Unim := ℕ
  LBG := fun _ => Unit
  LBGq := fun _ => Unit
  resQ := fun _ => ()
  PPq := fun _ => ()
  symmG := fun _ => True
  rigG := fun _ => True
  LBGt := fun _ _ => Unit
  LBB := fun _ _ => Unit
  resGt := fun _ _ => ()
  prPull := fun _ => ()
  principal := fun _ => True
  psiV := fun _ _ => 0
  piPP := ()
  keySh := fun _ => ()
  latStd := fun n => n
  At := fun _ La n => AtM (2 * (D.R.f * r * La)) n
  atAdd := fun _ _ _ => inferInstance
  atFin := fun _ _ _ => inferInstance
  at_tors := fun _ _ _ x => atM_tors _ _ x
  at_card := fun _ _ _ h => atM_card _ _ h
  Th := fun y La n => ((fl y).C)ˣ × Multiplicative (AtM (2 * (D.R.f * r * La)) n)
  thGrp := fun _ _ _ => inferInstance
  ovr := fun _ _ _ => MonoidHom.snd _ _
  ovr_surj := fun _ _ _ x => ⟨(1, x), rfl⟩
  scal := fun _ _ _ => MonoidHom.inl _ _
  scal_inj := fun _ _ _ a b h => congrArg Prod.fst h
  scal_central := fun _ _ _ a g => by
    ext <;> simp [mul_comm]
  ker_ovr := fun _ _ _ g => ⟨fun h => ⟨g.1, Prod.ext rfl h.symm⟩, fun ⟨a, h⟩ => by rw [← h]; rfl⟩
  dl := fun _ _ _ => MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.inv _)
  dl_ovr := fun _ _ _ _ => rfl
  dl_scal := fun _ La n a => Prod.ext rfl (inv_one : (1 : Multiplicative (AtM (2 * (D.R.f * r * La)) n))⁻¹ = 1)
  dl_dl := fun _ _ _ g => by
    show (g.1, (g.2⁻¹)⁻¹) = g
    rw [inv_inv]
  Sn := fun _ _ _ => PUnit
  snAdd := fun _ _ _ => inferInstance
  snMod := fun _ _ _ => inferInstance
  act := fun _ _ _ => 1
  act_scal := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  vth := fun _ _ _ => 0
  Jet := fun _ _ _ _ => PUnit
  jAdd := fun _ _ _ _ => inferInstance
  jMod := fun _ _ _ _ => inferInstance
  intJet := fun _ _ _ _ => ⊤
  jet := fun _ _ _ _ => 0
  LieGt := fun _ _ => PUnit
  LieB := fun _ _ => PUnit
  LieT := fun _ _ => PUnit
  lgAdd := fun _ _ => inferInstance
  lbAdd := fun _ _ => inferInstance
  ltAdd := fun _ _ => inferInstance
  resB := fun _ _ => 0
  incT := fun _ _ => 0
  kapGt := fun _ _ _ _ => 0
  kapB := fun _ _ _ _ => 0
  Harm := fun _ => Unit
  SecP := fun _ => Unit
  evA := fun _ _ _ => 0
  evGt := fun _ _ _ => 0
  Tp := fun _ => PUnit
  tpAdd := fun _ => inferInstance
  OmV := fun _ => PUnit
  omAdd := fun _ => inferInstance
  omMod := fun _ => inferInstance
  om := fun _ => ⊤
  ht := fun _ => 0
  IsHTBlowup := fun _ _ => False
  eOmP := fun _ _ _ => ()
  SES := fun _ => Unit
  ExactMod := fun _ _ => True
  htSES := fun _ _ => ()
  nefHT := fun _ _ => True
  nefQ := fun _ => True
  descK := fun _ _ => True
  bdryLoci := fun _ => True
  BT := fun _ => Unit
  extA := fun _ => True
  compat := fun _ _ => True
  Crv := M.Cv
  eDeg := fun c => -∑ᶠ τ, ((∑ i ∈ Finset.Icc 1 j, M.dg c τ i) + -∑ i ∈ Finset.Icc (j + 1) r, M.dg c τ i)
  Pm := fun c => pmM D (M.dg c) (r + j)
  Pm_nonneg := fun c => pmM_nonneg D _ _
  degLie := fun c τ b => if b then -∑ i ∈ Finset.Icc (j + 1) r, M.dg c τ i else ∑ i ∈ Finset.Icc 1 j, M.dg c τ i
  degLdR := fun c μ => -∑ᶠ τ, ∑ i ∈ Finset.Icc 1 r, μ τ i * (M.dg c τ i : ℝ)
@[reducible] def extWithPoints (q₀ : Q) (h₀ : Subsingleton (Lt q₀).Y) :
    ExtA D (locWithPoints D r j p M Q fl Lt hL) where
  FlagData := fun _ => Unit
  flagCl := fun _ _ => ()
  allFlags := ()
  YY_eq := rfl
  Idl := fun _ => Unit
  blowUp := fun _ _ => ()
  powP := fun _ => True
  pbPrinc := fun _ _ => True
  Corr := fun _ _ => Unit
  diagCl := fun _ _ _ => ()
  IvD := fun _ => Unit
  jIdl := fun _ _ => ()
  ZP := fun _ => M.Gn
  spz := fun _ _ => True
  abP := fun _ => True
  inQ := fun _ => False
  isGenP := fun _ => False
  isGenP_ab := fun _ h => h.elim
  gpt := fun η => η
  abAt_iff := fun _ => Iff.rfl
  gpt_notQ := fun _ h => h
  genFin := fun _ => M.fin
  genNe := fun _ => M.ne
  redK := fun _ y => y
  dvRho_pos_iff := fun _ _ => by simp
  genK := fun η => η
  redK_genK := fun _ => rfl
  imgM := fun χ => Empty.elim χ
  imgU := fun χ => Empty.elim χ
  img_spz := fun χ => Empty.elim χ
  imgU_inQ := fun χ => Empty.elim χ
  chAt_imgM := fun χ => Empty.elim χ
  chAbExact_imgU := fun χ => Empty.elim χ
  RFam := fun _ _ => Unit
  chFam := fun _ => ()
  ptK := fun _ _ => q₀
  ptK_good := fun _ _ => ⟨fun _ => rfl, fun _ => h₀⟩
  vpi := fun _ => 1
  vpi_pos := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  ordGe := fun _ _ _ _ => True
  yEta := fun _ => q₀
  yEta_good := fun _ => ⟨fun _ => trivial, fun _ => h₀⟩
  homSh := fun _ _ => ()
  homSh_inv := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  isoSec := fun _ => 0
  nrm_isoSec := fun φ => Empty.elim φ
  isoSymm := fun φ => Empty.elim φ
  vrat_symm := fun φ => Empty.elim φ
  LieV := fun _ => PUnit
  lvAdd := fun _ => inferInstance
  lvMod := fun _ => inferInstance
  lieL := fun _ => ⊤
  eig := fun _ _ => ⊤
  Wst := fun _ _ _ => ⊤
  Wst_le := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  taut := fun _ _ _ => ⊤
  taut_eq := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  nrmIn := fun _ _ _ _ => 0
  nrmRef_def := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  nrm_Lb_def := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  om_smul := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  TC := fun _ => PUnit
  tcAdd := fun _ => inferInstance
  tcMod := fun _ => inferInstance
  iT := fun _ => 0
  iT_span := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  htC := fun _ => 0
  htC_iT := by (intros; first | trivial | rfl | exact Subsingleton.elim _ _ | simp)
  psiC := fun _ => 0
  lieGt1 := fun _ => ⊤
  eT := fun _ _ => 0
  HTn := fun _ => Empty
  htEval := fun h => Empty.elim h
  htIdl := fun _ => ()
  IsHTBlowup_def := fun n Z' _ => ⟨fun h => h.elim, fun ⟨h, _⟩ => Empty.elim h⟩
  wFib := fun _ _ _ => ⊤
  htFlags := fun _ => ()
  omSh := fun _ => ()
  omPat := fun _ => ⊤
  omPat_def := fun _ _ _ h => h.elim
  BPt := fun _ => Empty
  bfld := fun _ => M.K
  OmB := fun _ => PUnit
  obAdd := fun _ => inferInstance
  obMod := fun _ => inferInstance
  omB := fun _ => ⊤
  omPB := fun _ => ⊤
  eOmB := fun _ _ => ⊤
  eB := fun _ _ => 0
  YsP := fun _ => Empty
  ysBd := fun _ => True
  FlP := Unit
  hFl := fun _ => ()
  FlCl := Unit
  flMem := fun _ _ => True
  flDim := fun _ => 0
  Sum1 := Unit
  locus := fun _ => ()
  bdryLoci_def := fun _ => ⟨fun _ => ⟨∅, Set.finite_empty, fun x => Empty.elim x, by simp⟩, fun _ => trivial⟩
  CrvS := fun _ => Empty
  degGr := fun _ _ _ => 0
  nefHT_def := fun _ _ => ⟨fun _ C => Empty.elim C, fun _ => trivial⟩
  CrvQ := Empty
  degGrQ := fun _ _ _ => 0
  nefQ_def := fun _ => ⟨fun _ C => Empty.elim C, fun _ => trivial⟩
  degGrD := fun c => M.dg c
  degLdR_def := fun _ _ => rfl
  degLie_f := fun _ _ => rfl
  degLie_alt := fun _ _ => rfl
  eDeg_def := fun _ _ => rfl
  Pm_head := fun c τ i _ h2 => le_trans (le_abs_self _)
    (abs_le_pmM D (M.dg c) (r + j) τ _ (Finset.Icc_subset_Icc le_rfl (by omega)))
  Pm_tail := fun c τ i _ _ => le_trans (neg_le_abs _)
    (abs_le_pmM D (M.dg c) (r + j) τ _ (Finset.Icc_subset_Icc (by omega) (by omega)))
end
@[reducible] def provWithPoints (D : D7) (Dat : Type) (rk jj : Dat → ℕ) (h : ∀ w, 1 ≤ jj w ∧ jj w + 1 ≤ rk w)
    (M : ∀ (_ : Dat) (p : ℕ), MP D p) (Q : Dat → ℕ → Type) (fl : ∀ w p, Q w p → CF p)
    (Lt : ∀ w p, Q w p → LatB D.host.E) (hL : ∀ w p y, LatticeLaws D (rk w) (jj w) (Lt w p y))
    (q₀ : ∀ w p, Q w p) (h₀ : ∀ w p, Subsingleton (Lt w p (q₀ w p)).Y) : ModuliIntegralCharts.Prov D where
  Dat := Dat
  rk := rk
  jj := jj
  jj_range := h
  loc := fun w p => locWithPoints D (rk w) (jj w) p (M w p) (Q w p) (fl w p) (Lt w p) (hL w p)
  ex := fun w p => extWithPoints D (rk w) (jj w) p (M w p) (Q w p) (fl w p) (Lt w p) (hL w p) (q₀ w p) (h₀ w p)
  NgC := fun _ => Unit
  NgC_ne := fun _ => ⟨()⟩
  KF := fun _ _ => Unit
  kfNorm := fun _ _ => 1
  pbKF := fun _ _ _ _ => 0
  levIn := fun _ _ => True
  Xg := fun _ => Unit
  bc := fun _ _ => ()
  DivX := fun _ => Unit
  effD := fun _ => True
  noVertD := fun _ => True
  posBdD := fun _ => True
  ampleOnAbelianBase := fun _ _ _ => True
  Met := fun _ => Unit
  nefFib := fun _ => True
  ampleGen := fun _ => True
  limRA := fun _ => True
end GlobalTheory.PrescribedPoints
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.DIV.Cons
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory
end


