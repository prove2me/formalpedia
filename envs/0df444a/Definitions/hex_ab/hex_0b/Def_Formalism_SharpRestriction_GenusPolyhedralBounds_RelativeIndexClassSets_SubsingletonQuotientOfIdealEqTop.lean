-- Prove2me | Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:27.518882+00:00
-- url     : https://prove2.me/theorems/ab0b8c11-940b-5b6d-b902-cc244d0df2a8
-- title:
--   Subsingleton Quotient Of Ideal Eq Top
-- statement:
--   Definitions and structural lemmas for Subsingleton Quotient Of Ideal Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
section Lem
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
end Lem
section Loc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
section One
variable (X) (la : HeightOneSpectrum (𝓞 B.KO))
end One
section Sub
variable {la : HeightOneSpectrum (𝓞 B.KO)} {N : ℕ} {w : Fin N → B.Cusp j wL}
end Sub
section Named
variable {la : HeightOneSpectrum (𝓞 B.KO)} (G : GlobalFamilyData X ka wL wF)
variable {G}
end Named
end Loc
section Mod
section Wt
variable {D : D7} {j : ℕ}
theorem wt_ext {w w' : WeightFamilies.Wt D j} (hP : w.aP = w'.aP) (hM : w.aM = w'.aM) (hn : w.n = w'.n) : w = w' := by
  cases w; cases w'; simp only at hP hM hn; subst hP hM hn; rfl
instance wtAdd (D : D7) (j : ℕ) : Add (WeightFamilies.Wt D j) := ⟨wadd⟩
instance wtZero (D : D7) (j : ℕ) : Zero (WeightFamilies.Wt D j) := ⟨wt0 D j⟩
instance wtACM (D : D7) (j : ℕ) : AddCommMonoid (WeightFamilies.Wt D j) where
  add_assoc a b c := wt_ext (by funext τ i; exact Nat.add_assoc _ _ _) (by funext τ i; exact Nat.add_assoc _ _ _)
    (Nat.add_assoc _ _ _)
  zero_add a := wt_ext (by funext τ i; exact Nat.zero_add _) (by funext τ i; exact Nat.zero_add _) (Nat.zero_add _)
  add_zero a := wt_ext (by funext τ i; exact Nat.add_zero _) (by funext τ i; exact Nat.add_zero _) (Nat.add_zero _)
  add_comm a b := wt_ext (by funext τ i; exact Nat.add_comm _ _) (by funext τ i; exact Nat.add_comm _ _) (Nat.add_comm _ _)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
end Wt
section Val
variable {K : Type} [Field K] [NumberField K]
theorem vAdd_mulS (la : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd la (x * y) = vAdd la x + vAdd la y := by
  unfold vAdd
  rw [map_mul, WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring
theorem vAdd_nonneg_iffS (la : HeightOneSpectrum (𝓞 K)) (x : K) :
    0 ≤ vAdd la x ↔ la.valuation K x ≤ 1 := by
  unfold vAdd
  by_cases h0 : la.valuation K x = 0
  · rw [h0]; simp
  · rw [neg_nonneg, ← WithZero.log_le_log h0 one_ne_zero]; simp
theorem vAdd_addS (la : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vAdd la x) (vAdd la y) ≤ vAdd la (x + y) := by
  unfold vAdd
  have h := Valuation.map_add (la.valuation K) x y
  have hx' : la.valuation K x ≠ 0 := (map_ne_zero _).2 hx
  have hy' : la.valuation K y ≠ 0 := (map_ne_zero _).2 hy
  have hxy' : la.valuation K (x + y) ≠ 0 := (map_ne_zero _).2 hxy
  rcases le_total (la.valuation K x) (la.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact min_le_of_right_le (by linarith)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact min_le_of_left_le (by linarith)
def vE (la : HeightOneSpectrum (𝓞 K)) (x : K) : EReal :=
  open Classical in if x = 0 then ⊤ else (((vAdd la x : ℤ) : ℝ) : EReal)
theorem vE_zero (la : HeightOneSpectrum (𝓞 K)) : vE la (0 : K) = ⊤ := by simp [vE]
theorem vE_of_ne (la : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    vE la x = (((vAdd la x : ℤ) : ℝ) : EReal) := by simp [vE, hx]
theorem vE_ne_bot (la : HeightOneSpectrum (𝓞 K)) (x : K) : vE la x ≠ ⊥ := by
  unfold vE; split_ifs
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _
theorem vE_mul (la : HeightOneSpectrum (𝓞 K)) (x y : K) : vE la (x * y) = vE la x + vE la y := by
  by_cases hx : x = 0
  · subst hx; rw [zero_mul, vE_zero, EReal.top_add_of_ne_bot (vE_ne_bot la y)]
  by_cases hy : y = 0
  · subst hy; rw [mul_zero, vE_zero, EReal.add_top_of_ne_bot (vE_ne_bot la x)]
  rw [vE_of_ne la (mul_ne_zero hx hy), vE_of_ne la hx, vE_of_ne la hy, vAdd_mulS la hx hy]
  push_cast; rfl
theorem vE_add (la : HeightOneSpectrum (𝓞 K)) (x y : K) : min (vE la x) (vE la y) ≤ vE la (x + y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, vE_zero]; exact le_top
  by_cases hx : x = 0
  · subst hx; rw [zero_add]; exact min_le_right _ _
  by_cases hy : y = 0
  · subst hy; rw [add_zero]; exact min_le_left _ _
  rw [vE_of_ne la hx, vE_of_ne la hy, vE_of_ne la hxy]
  rcases min_le_iff.1 (vAdd_addS la hx hy hxy) with h | h
  · exact min_le_of_left_le (by exact_mod_cast h)
  · exact min_le_of_right_le (by exact_mod_cast h)
theorem vE_nonneg_iff (la : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    0 ≤ vE la x ↔ la.valuation K x ≤ 1 := by
  rw [vE_of_ne la hx, ← vAdd_nonneg_iffS]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h
end Val
section Model
variable (D : D7) (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O)
  (Sg : ∀ j, WeightFamilies.Wt D j → Prop)
def cuspS (p : Prop) : Submodule K K := open Classical in if p then ⊤ else ⊥
def mlatS (p : Prop) : Submodule (𝓞 K) ↥(cuspS K p) :=
  (LinearMap.range (Algebra.linearMap (𝓞 K) K)).comap ((cuspS K p).subtype.restrictScalars (𝓞 K))
theorem mem_mlatS {p : Prop} (F : ↥(cuspS K p)) : F ∈ mlatS K p ↔ ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = (F : K) := by
  simp [mlatS]
abbrev provS : WeightFamilies.Prov D where
  KO := K
  eO := e
  Cusp := fun j w => ↥(cuspS K (Sg j w))
  Mlat := fun j w => mlatS K (Sg j w)
  supN := fun _ _ σ F => ‖σ (F : K)‖
  supN_nonneg := fun _ _ _ _ => norm_nonneg _
  supN_eq_zero := fun _ _ σ F => by
    rw [norm_eq_zero, map_eq_zero]; exact Submodule.coe_eq_zero
  supN_smul := fun _ _ σ a F => by
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, norm_mul]
  supN_add := fun _ _ σ F G => by
    rw [Submodule.coe_add, map_add]; exact norm_add_le _ _
  l2NormAlt := fun _ _ σ F => ‖σ (F : K)‖
  l2Norm_nonneg_bis := fun _ _ _ _ => norm_nonneg _
  l2Norm_eq_zero_iff := fun _ _ σ F => by
    rw [norm_eq_zero, map_eq_zero]; exact Submodule.coe_eq_zero
  l2Norm_smul_alt := fun _ _ σ a F => by
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, norm_mul]
  l2Norm_add_le' := fun _ _ σ F G => by
    rw [Submodule.coe_add, map_add]; exact norm_add_le _ _
  l2Norm_le_supNorm_alt := fun _ _ _ _ => le_rfl
  Cu := fun _ => Empty
  Xc := fun _ c => c.elim
  Xc_lat := fun _ c => c.elim
  FJt := fun _ _ _ _ => PUnit
  sg := fun _ _ _ _ => 0
variable {D K Sg}
def oneS {j : ℕ} {w : WeightFamilies.Wt D j} (h : Sg j w) : (provS D K e Sg).Cusp j w :=
  ⟨1, by simp [cuspS, h]⟩
variable (K) in

def sWS {j : ℕ} (w : WeightFamilies.Wt D j) : 𝓞 K := ((qq D ^ DF w : ℕ) : 𝓞 K)
def evS (j : ℕ) : AddMonoidAlgebra K (WeightFamilies.Wt D j) →ₐ[K] K := AddMonoidAlgebra.lift K K (WeightFamilies.Wt D j) 1
theorem evS_single (j : ℕ) (w : WeightFamilies.Wt D j) (a : K) : evS (D := D) (K := K) j (AddMonoidAlgebra.single w a) = a := by
  rw [evS, AddMonoidAlgebra.lift_single]; simp
def incS (j : ℕ) (w : WeightFamilies.Wt D j) : (provS D K e Sg).Cusp j w →ₗ[K] AddMonoidAlgebra K (WeightFamilies.Wt D j) where
  toFun F := AddMonoidAlgebra.single w (F : K)
  map_add' F G := by rw [Submodule.coe_add, AddMonoidAlgebra.single_add]
  map_smul' c F := by rw [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, AddMonoidAlgebra.smul_single']
theorem incS_apply (j : ℕ) (w : WeightFamilies.Wt D j) (F : (provS D K e Sg).Cusp j w) :
    incS e j w F = AddMonoidAlgebra.single w (F : K) := rfl
theorem evS_incS (j : ℕ) (w : WeightFamilies.Wt D j) (F : (provS D K e Sg).Cusp j w) :
    evS (D := D) (K := K) j (incS e j w F) = (F : K) := evS_single j w _
def coefS (j : ℕ) (w : WeightFamilies.Wt D j) : AddMonoidAlgebra K (WeightFamilies.Wt D j) →ₗ[K] K where
  toFun F := F.coeff w
  map_add' F G := by rw [AddMonoidAlgebra.coeff_add]; rfl
  map_smul' c F := by rw [AddMonoidAlgebra.coeff_smul]; rfl
open Classical in
theorem coefS_single (j : ℕ) (w w' : WeightFamilies.Wt D j) (a : K) :
    coefS (D := D) (K := K) j w (AddMonoidAlgebra.single w' a) = if w' = w then a else 0 := by
  classical
  show (AddMonoidAlgebra.single w' a).coeff w = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
variable (Sg)
def pjS (hadd : ∀ j w w', Sg j w → Sg j w' → Sg j (wadd w w')) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (dat : P.Dat)
    (h1 : j < D.R.m → P.rk dat = D.R.r) (h2 : j < D.R.m → P.jj dat = (D.R.sigW j).1)
    (hPt : ∀ p, Nonempty ((P.loc dat p).Pt (P.loc dat p).YY)) : PJ D (provS D K e Sg) P j where
  Forms := AddMonoidAlgebra K (WeightFamilies.Wt D j)
  rF := inferInstance
  aF := (inferInstance : Algebra K (AddMonoidAlgebra K (WeightFamilies.Wt D j)))
  aFO := (inferInstance : Algebra (𝓞 K) (AddMonoidAlgebra K (WeightFamilies.Wt D j)))
  stF := IsScalarTower.of_algebraMap_eq fun x => rfl
  inc := fun w => incS e j w
  inc_inj := fun w F G h => Subtype.ext (by
    have := congrArg (evS (D := D) (K := K) j) h
    rwa [evS_incS, evS_incS] at this)
  inc_indep := by
    classical
    rw [iSupIndep_def]
    intro w
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨F, rfl⟩ := LinearMap.mem_range.1 hx
    have hle : (⨆ w' ≠ w, LinearMap.range (incS (Sg := Sg) e j w')) ≤ LinearMap.ker (coefS (D := D) (K := K) j w) := by
      refine iSup₂_le fun w' hw' => ?_
      rintro _ ⟨G, rfl⟩
      rw [LinearMap.mem_ker, incS_apply, coefS_single, if_neg hw']
    have h0 := hle hx'
    rw [LinearMap.mem_ker, incS_apply, coefS_single, if_pos rfl] at h0
    rw [incS_apply, h0, AddMonoidAlgebra.single_zero]
  inc_mul := fun w w' F G => by
    refine ⟨⟨(F : K) * (G : K), ?_⟩, ?_⟩
    · by_cases hF : Sg j w
      · by_cases hG : Sg j w'
        · simp [cuspS, hadd j w w' hF hG]
        · have := G.2; simp only [cuspS, hG, if_false, Submodule.mem_bot] at this
          rw [this, mul_zero]; exact Submodule.zero_mem _
      · have := F.2; simp only [cuspS, hF, if_false, Submodule.mem_bot] at this
        rw [this, zero_mul]; exact Submodule.zero_mem _
    · show AddMonoidAlgebra.single w (F : K) * AddMonoidAlgebra.single w' (G : K) =
        AddMonoidAlgebra.single (wadd w w') ((F : K) * (G : K))
      rw [AddMonoidAlgebra.single_mul_single]; rfl
  dat := dat
  dat_rk := h1
  dat_jj := h2
  Pt := fun la => (P.loc dat (resCh la)).Pt (P.loc dat (resCh la)).YY
  pt66 := fun _ y => y
  vAt := fun la _ F => vE la (evS (D := D) (K := K) j F)
  vAt_zero := fun la _ => by rw [map_zero, vE_zero]
  vAt_ne_bot := fun la _ F => vE_ne_bot la _
  vAt_add := fun la _ F G => by rw [map_add]; exact vE_add la _ _
  vAt_smul := fun la _ a F ha => by
    rw [map_smul, smul_eq_mul, vE_mul, vE_of_ne la ha]
  vAt_mul := fun la _ w w' F G => by rw [map_mul, vE_mul]
  Mlat_eq := fun w F => by
    rw [show F ∈ (provS D K e Sg).Mlat j w ↔ _ from mem_mlatS K F]
    constructor
    · rintro ⟨r, hr⟩ la y
      show 0 ≤ vE la (evS (D := D) (K := K) j (incS e j w F))
      rw [evS_incS]
      by_cases h0 : (F : K) = 0
      · rw [h0, vE_zero]; exact le_top
      · rw [vE_nonneg_iff la h0, ← hr]; exact la.valuation_le_one r
    · intro h
      by_cases h0 : (F : K) = 0
      · exact ⟨0, by rw [map_zero, h0]⟩
      · have hv : ∀ la : HeightOneSpectrum (𝓞 K), la.valuation K (F : K) ≤ 1 := fun la => by
          obtain ⟨y⟩ := hPt (resCh la)
          have := h la y
          change 0 ≤ vE la (evS (D := D) (K := K) j (incS e j w F)) at this
          rw [evS_incS] at this
          exact (vE_nonneg_iff la h0).1 this
        obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (F : K) hv
        exact ⟨r, hr⟩
  thAll := fun w => ((provS D K e Sg).Mlat j w).comap (sWS K w • LinearMap.id)
  shortTh := fun w => (provS D K e Sg).Mlat j w
end Model
section Lemmas
variable {D : D7} {K : Type} [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O) {Sg : ∀ j, WeightFamilies.Wt D j → Prop}
  (hadd : ∀ j w w', Sg j w → Sg j w' → Sg j (wadd w w')) (P : ModuliIntegralCharts.Prov D) {j : ℕ} (dat : P.Dat)
  (h1 : j < D.R.m → P.rk dat = D.R.r) (h2 : j < D.R.m → P.jj dat = (D.R.sigW j).1)
  (hPt : ∀ p, Nonempty ((P.loc dat p).Pt (P.loc dat p).YY))
end Lemmas
end Mod
section Asm
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
def CombHyps (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT : ℝ)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (G : GlobalFamilyData (X j h1 h2) ka wL wF) (Gc PH Prw Pet Pd : ℝ)
    (Qf : ∀ la, LocalPointData G la) : Prop :=
  HypC large₂ (X j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus ∧
  LatAt B j ka ∧ SupBoundByL2AtWeight large₂ B j ka K.CG K.AG ∧ LAMwAt large₂ B j ka K.CL K.AL ∧
  (j < D.R.m → QAt large₂ B j ka K.CRm H.CK Ch Ah Cq Aq T (cc D large₂ C2 A2 CR wL)) ∧
  G.TiedW S Gc Prw ∧ G.TiedTh S Gc ∧ G.TiedZ S T Gc ∧
  G.TiedQ large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Ch Ah ∧ G.TiedEt large₂ K.Cf K.Af ∧
  DeepHerm (X j h1 h2) ka ∧ DeepSubMul (X j h1 h2) ∧ DeepLogD (X j h1 h2) ka Pd ∧
  PageGd (X j h1 h2) ka large₂ K.CG K.AG Pd ∧
  ShareRd (D := D) (j := j) T G.del ((X j h1 h2).rk ka (B.Mlat j ka)) ∧
  ShareRho (D := D) (j := j) T G.rz ((X j h1 h2).rk ka (B.Mlat j ka)) ∧
  ShareRhoP (D := D) (j := j) T G.rq ((X j h1 h2).rk ka (B.Mlat j ka)) ∧
  PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka ∧
  (∀ la, InBasis G la) ∧ (∀ la, (Qf la).InCurve) ∧ (∀ la, (Qf la).InTie S) ∧ (∀ la, (Qf la).InLiftC S Gc Prw T) ∧
  (∀ la, InContainZ G la S T) ∧ (∀ la, InContainM G la K.CRm T (cc D large₂ C2 A2 CR wL)) ∧
  CombBound G S (cc D large₂ C2 A2 CR wL) nus ∧
  Heights Qf Gc PH Prw Pet
def lastP (D : D7) (j : ℕ) : Fin (D.R.sigW j).1 :=
  ⟨D.R.k + j - 1 - 1, by have := D.R.m_add_three_le_k; simp only [Ranks.sigW]; omega⟩
def SetCn (large₂ : SizeData₂ D) (B : WeightFamilies.Prov D) {j : ℕ} (CK C1 : ℝ) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ)
    (h0 : ℝ) : Prop :=
  ka.n = D.R.nV ∧
  (∀ τ i, i.1 + 1 < (D.R.sigW j).1 →
    ((Tp D j T * (Tp D j T + 2 * D.R.r) : ℕ) : ℤ) ≤ gapZ (ka.aP τ) i + 2) ∧
  (∀ τ i, i.1 + 1 < (D.R.sigW j).2 →
    ((Tp D j T * (Tp D j T + 2 * D.R.r) : ℕ) : ℤ) ≤ gapZ (ka.aM τ) i + 2) ∧
  4 * (T : ℝ) ^ 2 + D.R.t + 1 ≤ h0 ∧
  (∀ τ, h0 / 4 - D.R.t ≤ (ncAt ka τ : ℝ)) ∧
  (∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 →
    h0 / 2 - ((D.R.t : ℝ) + 1) / 2 ≤ (ka.aP τ i : ℝ)) ∧
  (∀ τ (i : Fin (D.R.sigW j).2), i.1 + 1 = (D.R.sigW j).2 →
    h0 / 2 - ((D.R.t : ℝ) + 1) / 2 ≤ (ka.aM τ i : ℝ)) ∧
  ka.size ≤ CK * D.R.k * D.R.f * large₂.sc.b ∧
  Even nP ∧ 8 * D.R.f * D.R.r + 4 ≤ nP ∧ nP ≤ nW ∧ (nW : ℝ) ≤ sizeConstantAtParamsWeight D nW ∧
  D.R.f * D.R.r * (D.R.r + 1) ≤ nW ∧ D.R.nV = nP + T * nW ∧
  IsL D ka wL T nW ∧ IsF' ka wL wF T nP ∧
  wL.size ≤ CK * D.R.k * D.R.f * large₂.sc.b / T ∧
  0 < T ∧ WeightFamilies.dimY D j ≤ T ∧ 40 * (WeightFamilies.dimY D j + 2) ≤ T ∧
  (WeightFamilies.dimY D j + 2) * nW + 2 * D.R.r ≤ T ∧
  40 ≤ nW ∧ n0 D j ≤ T ∧ 11 * WeightFamilies.dimY D j ^ 2 ≤ T ∧
  OPO large₂ B ∧
  DomAt D large₂ j nW C1
structure NumRun (large₂ : SizeData₂ D) (B : WeightFamilies.Prov D) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT G0 PH Prw Pet Pd : ℝ)
    {j : ℕ} (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ) (τ0 : D.what₂.Tau) : Prop where
  parA : ParA large₂ H.CA
  setC : SetCn large₂ B H.CK H.C1 ka wL wF T nP nW h0
  h3 : H3 large₂ H C2 A2 CR 0 wL T
  h4 : large₂.sc.b ≤ ka.size ∧ (T : ℝ) * wL.size ≤ 2 * ka.size ∧
    wF.size ≤ ((WeightFamilies.dimY D j : ℝ) + 2) * wL.size + 5 * D.R.f * (D.R.r : ℝ) ^ 2 * T ∧
    WeightFamilies.PPv D large₂ C2 A2 ^ 3 * (T : ℝ) ^ 2 ≤ large₂.sc.b ∧ WeightFamilies.RRv D CR * WeightFamilies.PPv D large₂ C2 A2 ≤ large₂.sc.b ∧
    (∀ i, 2 * DF ka + 2 < D.host.g i)
  g2 : ∃ w2 : WeightFamilies.Wt D j, IsG2 wL wF w2
  Tx : (T : ℝ) ≤ large₂.sc.x ^ CT
  poly : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq G0 PH Prw Pet Pd ka
  page : WeightFamilies.PPv D large₂ K.CG K.AG * (1 + Real.log ka.size) ≤ Pd
  pd : 0 ≤ Pd
def SgOf (τ0 : D.what₂.Tau) (c1 c2 : ℕ) : ∀ j, WeightFamilies.Wt D j → Prop :=
  fun j w => (c2 : ℤ) * w.aP τ0 (lastP D j) ≤ (c1 : ℤ) * w.n
section Sep
variable {j : ℕ} (τ0 : D.what₂.Tau) {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ}
end Sep
theorem h1m (D : D7) : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
end Asm
section P66Model
end P66Model
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
end


