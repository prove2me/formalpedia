-- Prove2me | solution 2 for GlobalTheory.TraceOrth.exists_not_weilIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:50:33.921142+00:00
-- url     : https://prove2.me/submissions/68ff0ff2-6069-4146-a9d8-dac5299e8f0e

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_76.hex_3f.Thm_GlobalTheory_TraceOrth_pt_inj
import Theorems.hex_92.hex_b4.Thm_GlobalTheory_TraceOrth_pt_mulT
import Theorems.hex_8f.hex_ed.Thm_GlobalTheory_TraceOrth_pt_nat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_TorsionRat_comp_injective
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_b5.hex_41.Thm_GlobalTheory_VVRank_natCast_ne_zero
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d0.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_H1_mem_nsmul_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [Field K] {x x' : Sp K ⟶ Xo.X}
namespace GlobalTheory.TraceOrth
theorem _root_.solution {Ψ : Gx x ⟶ Gx x'} {Ψ' : Gx x' ⟶ Gx x} (h : IsHomT Ψ) (h' : IsHomT Ψ') {p : ℕ}
    (hp : p.Prime) (hc : Ψ ≫ Ψ' = (mulT Xo.univ.t.G (Over.mk x) (p ^ 2)).left) (hR : AllRat Xo x' (p ^ 3))
    {c : Over.mk x ⟶ Xo.univ.t.G} (h₂ : c ^ p ^ 2 = 1) (h₁ : c ^ p ≠ 1) :
    ∃ (d : Over.mk x' ⟶ Xo.univ.t.G) (e : Over.mk x ⟶ Xo.univ.t.G),
      pt (𝟙 _) (Category.id_comp x') d ≫ Ψ' = pt (𝟙 _) (Category.id_comp x) e ∧ e ^ p = 1 ∧
        ¬ WeilIs Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) e c 1 := by
  let Ω := AlgebraicClosure K
  let ψ : K →+* Ω := algebraMap _ _
  let g : Over.mk (spMap ψ ≫ x) ⟶ Over.mk x := Over.homMk (spMap ψ) rfl
  let g' : Over.mk (spMap ψ ≫ x') ⟶ Over.mk x' := Over.homMk (spMap ψ) rfl
  have inj : ∀ {a b : Over.mk x ⟶ Xo.univ.t.G}, g ≫ a = g ≫ b → a = b := fun h =>
    TorsionRat.comp_injective ψ g rfl h
  obtain ⟨β, hβ⟩ := Spec.map_surjective ((spMap ψ ≫ x) ≫ Xo.s)
  obtain ⟨-, I, -⟩ := Xo.univ.geom Ω (spMap ψ ≫ x) β.hom hβ.symm
  have p0 := hp.pos
  have p2 : 0 < p ^ 2 := by positivity
  have evp : ∀ n (k : ℕ) a, I.ev n (k • a) = I.ev n a ^ k := fun n k a => by
    induction k with
    | zero =>
      have := I.add n 0 0
      rw [add_zero] at this
      rw [zero_smul, pow_zero]
      exact left_eq_mul.1 this
    | succ k ih => rw [succ_nsmul, I.add, ih, pow_succ]
  obtain ⟨a, ha⟩ := (I.onto _ p2 (g ≫ c)).1 (by rw [← MonObj.comp_pow, h₂, MonObj.comp_one])
  obtain ⟨b, hb⟩ : ∃ b, ¬ (p : ℤ) ∣ Dw.EF b a := by
    by_contra hcon
    obtain ⟨f, rfl⟩ := H1.mem_nsmul_of_dvd Dw p a fun b => by_contra fun hb => hcon ⟨b, hb⟩
    refine h₁ (inj ?_)
    rw [MonObj.comp_pow, MonObj.comp_one, ← ha, ← evp, smul_smul, ← pow_two]
    exact (I.ker _ p2 _).2 ⟨f, rfl⟩
  have t₁ : I.ev (p ^ 2 * p) b ^ p ^ 2 = I.ev (p ^ 2) (p • b) := by
    rw [evp, ← I.tower _ p p2 p0, ← pow_mul, ← pow_two]
  have t₂ : I.ev (p ^ 2 * p) b ^ p ^ 3 = 1 := by
    rw [pow_succ p 2]
    exact (I.onto _ (by positivity) _).2 ⟨b, rfl⟩
  obtain ⟨φ, hφ⟩ := h _ _ _ (spMap ψ) rfl rfl
  obtain ⟨φ', hφ'⟩ := h' _ x' x (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  obtain ⟨d, hd⟩ := hR Ω ψ (φ (I.ev (p ^ 2 * p) b)) (by rw [← map_pow, t₂, map_one])
  have hd' : φ (I.ev (p ^ 2 * p) b) = g' ≫ d := Over.OverMorphism.ext hd
  have he : g ≫ φ' d = I.ev (p ^ 2) (p • b) := by
    refine pt_inj (spMap ψ) rfl ((pt_nat (hφ' d) (spMap ψ) rfl rfl).symm.trans ?_)
    refine (congrArg (fun q => pt (spMap ψ) rfl q ≫ Ψ') hd').symm.trans ?_
    rw [← hφ, Category.assoc, hc, pt_mulT, t₁]
  refine ⟨d, φ' d, hφ' d, inj ?_, fun hw => hb ?_⟩
  · rw [MonObj.comp_pow, MonObj.comp_one, he, ← t₁, ← pow_mul]
    exact pow_succ p 2 ▸ t₂
  · have hA : IsAbelianScheme Xo.univ.t.G := (UnivPol.pol Xo).isAb
    have w₁ := CommPairing.weilIs_pull globalFns_holds hA Xo.univ.t.PP.isLB g hw
    have w₂ := I.isom _ p2 (p • b) a
    rw [map_one, he, ← ha, ← Nat.cast_pow] at w₁
    have w₃ := CommutatorPairing.weilIs_unique globalFns_holds hA Xo.univ.t.PP.isLB w₂ w₁
    have w₄ : I.ζ (p ^ 2) ^ Dw.EF (p • b) a = 1 := by
      apply Units.map_injective (f := (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom.toMonoidHom)
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv).1
      exact w₃.trans (map_one _).symm
    have w₅ := ((I.ζ_prim _ p2).zpow_eq_one_iff_dvd _).1 w₄
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow, pow_two] at w₅
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hp.ne_zero)).1 w₅
end GlobalTheory.TraceOrth
