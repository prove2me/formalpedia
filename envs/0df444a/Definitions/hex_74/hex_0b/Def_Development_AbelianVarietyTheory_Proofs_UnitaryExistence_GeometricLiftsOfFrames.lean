-- Prove2me | Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:40:15.071529+00:00
-- url     : https://prove2.me/theorems/740bd741-b9b2-5c18-926c-2dca0fe4de71
-- title:
--   Geometric Lifts Of Frames
-- statement:
--   Definitions and structural lemmas for Geometric Lifts Of Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/GeometricLiftsOfFrames.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_93.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeltaDatumCombinedCoefficient
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_bd.hex_8a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DeltaDatumCombinedCoefficient_exists_bundleIso
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_00.hex_84.Thm_GlobalTheory_iso_eq_of_maps_along_section
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevelCoverCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient
attribute [local instance] Over.cartesianMonoidalCategory
section Calc
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {q : Y ⟶ X} {q' : Y' ⟶ X'} {pm : Y' ⟶ Y}
def PtOver (w : LB.Iso L' (L.pull F)) (pm : Y' ⟶ Y) (k : ℤ)
    (s' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => k)))
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => k))) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (i : L.ι) (j : L'.ι), F (q' (r z)) ∈ L.U i → q' (r z) ∈ L'.U j →
    gs (r ≫ pm) z _ (s.f fun _ => i) = (gw w (r ≫ q') z i j ^ k).val * gs r z _ (s'.f fun _ => j)
theorem PtOver.comp {Y'' : Scheme.{0}} {q'' : Y'' ⟶ X'} {pn : Y'' ⟶ Y'} (hq : pn ≫ q' = q'') {w : LB.Iso L' (L.pull F)}
    {k : ℤ} {s' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => k))}
    {s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => k))} (H : PtOver w pm k s' s)
    {s'' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q'') (fun _ => k))}
    (hs : ∀ (j : Fin 1 → L'.ι) (e : (LB.LinComb L' (K := Fin 1) (fun _ => q'') (fun _ => k)).U j ≤
      pn ⁻¹ᵁ (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => k)).U j), (pn.appLE _ _ e).hom (s'.f j) = s''.f j) :
    PtOver w (pn ≫ pm) k s'' s := by
  subst hq
  intro Z r z i j hi hj
  have e : (LB.LinComb L' (K := Fin 1) (fun _ => pn ≫ q') (fun _ => k)).U (fun _ => j) ≤
      pn ⁻¹ᵁ (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => k)).U fun _ => j :=
    fun y hy => Set.mem_iInter.2 fun a => Set.mem_iInter.1 hy a
  rw [← hs _ e, gs_appLE pn _ _ e r z (Set.mem_iInter.2 fun _ => hj), ← Category.assoc, ← Category.assoc]
  exact H Z (r ≫ pn) z i j hi hj
end Calc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
section Half
theorem mul_conj_eq {l₂ : Level H} {p : ℕ} {J : Ideal (𝓞 E)} (hM : l₂.M = l.M * p) (hJ : l₂.Mb = l.Mb * J) :
    J * J.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(p : 𝓞 E)} := by
  have h0 : l.M ≠ 0 := by have := l.three_le; omega
  have h2 := l₂.prod
  rw [hJ, hM, Ideal.map_mul, _root_.mul_mul_mul_comm, l.prod, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton] at h2
  refine mul_left_cancel₀ ?_ h2
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  exact_mod_cast h0
theorem half_eq {l₂ : Level H} {p : ℕ} {J : Ideal (𝓞 E)} (hM : l₂.M = l.M * p) (hp : p.Coprime l.M)
    (hJ : l₂.Mb = l.Mb * J) : l₂.Mb ⊔ Ideal.span {(p : 𝓞 E)} = J := by
  have h1 : Ideal.span {(p : 𝓞 E)} ≤ J := mul_conj_eq hM hJ ▸ Ideal.mul_le_left
  refine le_antisymm (sup_le (hJ ▸ Ideal.mul_le_right) h1) fun x hx => ?_
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hp
  have hMm : (l.M : 𝓞 E) ∈ l.Mb := (Ideal.mul_le_inf (level_mem_mul l)).1
  have e : x = (l.M : 𝓞 E) * ((v : 𝓞 E) * x) + ((u : 𝓞 E) * x) * p := by
    have : (u : 𝓞 E) * p + v * l.M = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E) huv
    linear_combination (-x) * this
  rw [e]
  exact Submodule.add_mem_sup (hJ ▸ Ideal.mul_mem_mul hMm (J.mul_mem_left _ hx))
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
theorem coprime_M (a : IsAuxiliarySplitSquarefreeLevel l) : a.p.Coprime l.M := a.coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _)
theorem Mb_eq (a : IsAuxiliarySplitSquarefreeLevel l) : a.l₂.Mb = l.Mb * a.named := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 a.dvd.2.1
  rw [show a.named = J from half_eq a.M_eq (coprime_M a) hJ, hJ]
theorem named_sup (a : IsAuxiliarySplitSquarefreeLevel l) : a.named ⊔ a.named.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ :=
  eq_top_iff.2 (a.l₂.coprime.ge.trans (sup_le_sup le_sup_left (Ideal.map_mono le_sup_left)))
end Half
variable {Xo : Moduli D l} {c : Coeff l}
abbrev coverDat {a : IsAuxiliarySplitSquarefreeLevel l} (C : Cover Xo c a) (n : ℕ) (nab₂ : NabV C.Xo₂ C.c₂) (f : Rul C.Xo₂ C.c₂)
    (φ : (Fin n → LevQ D a.l₂) → c.F) : DeltaDat Xo c n where
  pd := a.p
  I := a.named
  l₂ := a.l₂
  Xo₂ := C.Xo₂
  c₂ := C.c₂
  hF := C.field_eq.symm
  r := C.r
  m := C.m
  nab₂ := nab₂
  cδ := f
  φδ := φ
def LevelClauses {n : ℕ} (d : DeltaDat Xo c n) : Prop :=
  l.Dvd d.l₂ ∧ d.l₂.M = l.M * d.pd ∧ Nat.Coprime d.pd l.M ∧ d.l₂.Mb = l.Mb * d.I ∧
    d.I ⊔ d.I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ ∧ d.EtaOK
def ExtraClauses {n : ℕ} (d : DeltaDat Xo c n) : Prop :=
  (d.pd.Prime ∨ d.pd = 1) ∧ Nat.Coprime d.pd l.A ∧ d.l₂.A = l.A ∧
    ∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ spMap (IntermediateField.inclusion h).toRingHom
theorem rigid_unique {l₂ : Level H} {Xo₂ : Moduli D l₂} {r : Xo₂.X ⟶ Xo.X} (m : SABMap Xo₂.univ.t Xo.univ.t r)
    {w w' : LB.Iso Xo₂.univ.t.PP.L (Xo.univ.t.PP.L.pull m.φ)} (g : w.IsGen) (g' : w'.IsGen)
    (h : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec Xo₂.univ.t.G) (fun _ => 1)) Xo₂.univ.t.PP.rig
      (m.cm.rigPull Xo.univ.t.PP.L Xo.univ.t.PP.rig))
    (h' : LB.Gen.Maps (LB.linCombIso w' (K := PUnit) (fun _ => eSec Xo₂.univ.t.G) (fun _ => 1)) Xo₂.univ.t.PP.rig
      (m.cm.rigPull Xo.univ.t.PP.L Xo.univ.t.PP.rig)) : w = w' :=
  GlobalTheory.iso_eq_of_maps_along_section (S := Xo₂.X) (exists_chart Xo₂.univ.t.PP.isLB)
    (fun y => (exists_chart Xo.univ.t.PP.isLB (m.φ y)).elim fun _ hj => ⟨fun _ => _, mem_pull.2 hj⟩)
    Xo₂.univ.t.G.hom (eSec Xo₂.univ.t.G) (Over.w η[Xo₂.univ.t.G])
    (GlobalTheory.globalFns_holds _ _ ⟨Xo₂.univ.t.semi.comm, Xo₂.univ.t.semi.smooth, Xo₂.univ.proper,
      Xo₂.univ.t.semi.geomConnected⟩).2 g g' h h'
section Cover
variable {a : IsAuxiliarySplitSquarefreeLevel l} (C : Cover Xo c a) (n : ℕ) (nab₂ : NabV C.Xo₂ C.c₂) (f : Rul C.Xo₂ C.c₂)
  (φ : (Fin n → LevQ D a.l₂) → c.F)
theorem div_A (a : IsAuxiliarySplitSquarefreeLevel l) : a.l₂.A / l.A = 1 := by rw [a.A_eq, Nat.div_self l.A_pos]
theorem levelClauses_coverDat : LevelClauses (coverDat C n nab₂ f φ) :=
  ⟨a.dvd, a.M_eq, coprime_M a, Mb_eq a, named_sup a, C.level.2.1, fun x => by
    change (C.Xo₂.univ.etaA x ^ (a.l₂.A / l.A)).left ≫ C.m.φ = _
    rw [div_A, pow_one]
    exact C.level.2.2 x⟩
theorem extraClauses_coverDat : ExtraClauses (coverDat C n nab₂ f φ) :=
  ⟨a.prime_or_one, a.coprime.coprime_dvd_right (Nat.dvd_lcm_right _ _), a.A_eq, fun _ => C.level.1⟩
end Cover
theorem exists_cover_iff {n : ℕ} (d : DeltaDat Xo c n) :
    LevelClauses d ∧ ExtraClauses d ↔ ∃ (a : IsAuxiliarySplitSquarefreeLevel l) (C : Cover Xo c a) (nab₂ : NabV C.Xo₂ C.c₂)
      (f : Rul C.Xo₂ C.c₂) (φ : (Fin n → LevQ D a.l₂) → c.F), d = coverDat C n nab₂ f φ := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, -, h6, h7⟩, h8, h9, h10, h11⟩
    obtain ⟨pd, I, l₂, Xo₂, c₂, hF, r, m, nab₂, f, φ⟩ := d
    dsimp only at h1 h2 h3 h4 h6 h7 h8 h9 h10 h11
    let a : IsAuxiliarySplitSquarefreeLevel l := ⟨pd, h8, (Nat.Coprime.mul_right h3 h9).coprime_dvd_right (Nat.lcm_dvd_mul _ _), l₂, h1, h2, h10⟩
    obtain ⟨w, hw⟩ := exists_bundleIso m
    obtain rfl : l₂.Mb ⊔ Ideal.span {(pd : 𝓞 E)} = I := half_eq h2 h3 h4
    refine ⟨a, ⟨Xo₂, c₂, hF.symm, r, m, w, ⟨h11 _, h6, fun x => ?_⟩, hw⟩, nab₂, f, φ, rfl⟩
    have := h7 x
    rwa [h10, Nat.div_self l.A_pos, pow_one] at this
  · rintro ⟨a, C, nab₂, f, φ, rfl⟩
    exact ⟨levelClauses_coverDat C n nab₂ f φ, extraClauses_coverDat C n nab₂ f φ⟩
theorem coverDat_injective (n : ℕ) : Function.Injective
    fun t : Σ (a : IsAuxiliarySplitSquarefreeLevel l) (C : Cover Xo c a), NabV C.Xo₂ C.c₂ × Rul C.Xo₂ C.c₂ × ((Fin n → LevQ D a.l₂) → c.F) =>
      coverDat t.2.1 n t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  rintro ⟨⟨p, a1, a2, l₂, a3, a4, a5⟩, ⟨Xo₂, c₂, hF, r, m, w, hl, hb⟩, nab₂, f, φ⟩
    ⟨⟨p', a1', a2', l₂', a3', a4', a5'⟩, ⟨Xo₂', c₂', hF', r', m', w', hl', hb'⟩, nab₂', f', φ'⟩ h
  simp only [coverDat, DeltaDat.mk.injEq] at h
  obtain ⟨rfl, -, rfl, h⟩ := h
  simp only [heq_eq_eq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  simp only [heq_eq_eq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq] at h
  obtain ⟨rfl, h, rfl, rfl⟩ := h
  obtain rfl : @nab₂ = @nab₂' := h
  obtain rfl : w = w' := rigid_unique m hb.1 hb'.1 hb.2.1 hb'.2.1
  rfl
section Rule
def fnRule (g : Γ(Xo.XF c, ⊤)) : Rul Xo c := fun _ y => fnAt (basePt y) g
end Rule
section Law
variable {a : IsAuxiliarySplitSquarefreeLevel l} (C : Cover Xo c a)
def GeometricLifts : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra C.c₂.F k],
    algebraMap c.F k = (algebraMap C.c₂.F k).comp C.incl →
    ∀ y : FrPt Xo c k, ∃ y₂ : FrPt C.Xo₂ C.c₂ k, C.LiesOver (RingHom.id k) y₂ y
end Law
section Coefficients
open GlobalTheory.ShortDatumEq
variable {a : IsAuxiliarySplitSquarefreeLevel l}
variable {nab : NabV Xo c} (Δ : DeltaDatum Xo c nab) {n : ℕ}
end Coefficients
section Datum
open GlobalTheory.ShortDatumEq
variable {nab : NabV Xo c} (Δ : DeltaDatum Xo c nab) (n : ℕ)
abbrev toDat : DeltaDat Xo c n :=
  coverDat Δ.cov n Δ.nab₂ (fnRule Δ.fn) fun q => (IntermediateField.equivOfEq Δ.cov.field_eq).symm
    ((Nat.card (Fin n → NamedCl D Δ.a.l₂) : Δ.cov.c₂.F) * Δ.combinedCoeff 0 q)
variable {n}
end Datum
def coverEquiv (Xo : Moduli D l) (c : Coeff l) (n : ℕ) :
    (Σ (a : IsAuxiliarySplitSquarefreeLevel l) (C : Cover Xo c a), NabV C.Xo₂ C.c₂ × Rul C.Xo₂ C.c₂ × ((Fin n → LevQ D a.l₂) → c.F)) ≃
      {d : DeltaDat Xo c n // LevelClauses d ∧ ExtraClauses d} :=
  Equiv.ofBijective
    (fun t => ⟨coverDat t.2.1 n t.2.2.1 t.2.2.2.1 t.2.2.2.2,
      levelClauses_coverDat _ _ _ _ _, extraClauses_coverDat _ _ _ _ _⟩)
    ⟨fun _ _ h => coverDat_injective n (congrArg Subtype.val h), fun d => by
      obtain ⟨a, C, nab₂, f, φ, h⟩ := (exists_cover_iff d.1).1 d.2
      exact ⟨⟨a, C, nab₂, f, φ⟩, Subtype.ext h.symm⟩⟩
end GlobalTheory.LevelCoverCompare


