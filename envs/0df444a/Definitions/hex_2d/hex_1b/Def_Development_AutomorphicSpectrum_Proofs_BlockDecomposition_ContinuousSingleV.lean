-- Prove2me | Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:41:10.886472+00:00
-- url     : https://prove2.me/theorems/2d1bebe3-8b00-5325-bcaa-034a60c73064
-- title:
--   Continuous Single V
-- statement:
--   Definitions and structural lemmas for Continuous Single V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSingleV.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_bc.hex_20.Thm_GlobalTheory_Published_StrongApprox_continuous_evalV
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.SaGen
structure PlaceMap (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [TopologicalSpace K] where

  proj : AF F →ₐ[F] K

  inj : K →ₙₐ[F] AF F
  proj_inj : ∀ x, proj (inj x) = x
  inj_proj : ∀ a, inj (proj a) = inj 1 * a
  cont_proj : Continuous proj
  cont_inj : Continuous inj
section Inhabitants
variable {F : Type} [Field F] [NumberField F]
theorem adele_ext {a b : AF F} (h1 : fstA F a = fstA F b) (h2 : sndA F a = sndA F b) : a = b :=
  Prod.ext h1 h2
theorem finAdele_ext {x y : Af F} (h : ∀ w, evalV F w x = evalV F w y) : x = y :=
  RestrictedProduct.ext _ _ h
theorem fstA_pairA (x : Ainf F) (y : Af F) : fstA F (pairA F x y) = x := rfl
theorem sndA_pairA (x : Ainf F) (y : Af F) : sndA F (pairA F x y) = y := rfl
theorem continuous_singleV' (v : HeightOneSpectrum (𝓞 F)) : Continuous (singleV F v) := by
  classical
  have hS : Filter.cofinite ≤ Filter.principal ({v}ᶜ : Set (HeightOneSpectrum (𝓞 F))) :=
    Filter.le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite
  let f : v.adicCompletion F → RestrictedProduct (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (fun w : HeightOneSpectrum (𝓞 F) => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      (Filter.principal ({v}ᶜ : Set _)) :=
    fun x => ⟨Pi.single (M := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F) v x, by
      intro w hw
      have hw' : w ≠ v := hw
      simp only [Set.mem_ofPred_eq, Pi.single_eq_of_ne hw', SetLike.mem_coe]
      exact zero_mem _⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single v)
  exact (RestrictedProduct.continuous_inclusion hS).comp hf
theorem evalV_singleV_eq (v w : HeightOneSpectrum (𝓞 F)) (y : Fv F v) (f : ∀ u, Fv F u → Fv F u)
    (h0 : ∀ u, f u 0 = 0) :
    f w (evalV F w (singleV F v y)) = evalV F w (singleV F v (f v y)) := by
  by_cases h : w = v
  · subst h
    rw [StrongApprox.evalV_single_same, StrongApprox.evalV_single_same]
  · rw [StrongApprox.evalV_single_ne h, StrongApprox.evalV_single_ne h, h0]
def placeMapFin (v : HeightOneSpectrum (𝓞 F)) : PlaceMap F (Fv F v) where
  proj := (evalV F v).comp (sndA F)
  inj :=
    { toFun := fun y => pairA F 0 (singleV F v y)
      map_smul' := by
        intro c y
        refine adele_ext ?_ (finAdele_ext fun w => ?_)
        · rw [map_smul, fstA_pairA, fstA_pairA, smul_zero]
        · rw [map_smul, sndA_pairA, sndA_pairA, map_smul]
          exact (evalV_singleV_eq v w y (fun u t => c • t) (fun u => smul_zero c)).symm ▸ rfl
      map_zero' := by
        refine adele_ext rfl (finAdele_ext fun w => ?_)
        rw [sndA_pairA, map_zero, map_zero]
        by_cases h : w = v
        · subst h
          rw [StrongApprox.evalV_single_same]
        · rw [StrongApprox.evalV_single_ne h]
      map_add' := by
        intro x y
        refine adele_ext ?_ (finAdele_ext fun w => ?_)
        · rw [map_add, fstA_pairA, fstA_pairA, fstA_pairA, add_zero]
        · rw [map_add, sndA_pairA, sndA_pairA, sndA_pairA, map_add]
          by_cases h : w = v
          · subst h
            simp only [StrongApprox.evalV_single_same]
          · simp only [StrongApprox.evalV_single_ne h, add_zero]
      map_mul' := by
        intro x y
        refine adele_ext ?_ (finAdele_ext fun w => ?_)
        · rw [map_mul, fstA_pairA, fstA_pairA, fstA_pairA, mul_zero]
        · rw [map_mul, sndA_pairA, sndA_pairA, sndA_pairA, map_mul]
          by_cases h : w = v
          · subst h
            simp only [StrongApprox.evalV_single_same]
          · simp only [StrongApprox.evalV_single_ne h, mul_zero] }
  proj_inj := fun x => StrongApprox.evalV_single_same v x
  inj_proj := by
    intro a
    refine adele_ext ?_ (finAdele_ext fun w => ?_)
    · change (0 : Ainf F) = fstA F (pairA F 0 (singleV F v 1) * a)
      rw [map_mul, fstA_pairA, zero_mul]
    · change evalV F w (singleV F v (evalV F v (sndA F a))) = evalV F w (sndA F (pairA F 0 (singleV F v 1) * a))
      rw [map_mul, map_mul, sndA_pairA]
      by_cases h : w = v
      · subst h
        simp only [StrongApprox.evalV_single_same, one_mul]
      · simp only [StrongApprox.evalV_single_ne h, zero_mul]
  cont_proj := StrongApprox.continuous_evalV v
  cont_inj := continuous_const.prodMk (continuous_singleV' v)
open Classical in

def singleI (w : InfinitePlace F) (y : w.Completion) : Ainf F :=
  (Pi.single (M := fun u : InfinitePlace F => u.Completion) w y : ∀ u : InfinitePlace F, u.Completion)
open Classical in
theorem singleI_self (w : InfinitePlace F) (y : w.Completion) : (singleI w y : ∀ u : InfinitePlace F, u.Completion) w = y :=
  Pi.single_eq_same (M := fun u : InfinitePlace F => u.Completion) w y
open Classical in
theorem singleI_ne {w u : InfinitePlace F} (h : u ≠ w) (y : w.Completion) :
    (singleI w y : ∀ u : InfinitePlace F, u.Completion) u = 0 :=
  Pi.single_eq_of_ne (M := fun u : InfinitePlace F => u.Completion) h y
theorem ainf_ext {x y : Ainf F} (h : ∀ u, (x : ∀ u : InfinitePlace F, u.Completion) u = (y : ∀ u : InfinitePlace F, u.Completion) u) : x = y :=
  funext h
open Classical in

def placeMapInf (w : InfinitePlace F) : PlaceMap F w.Completion where
  proj := (Pi.evalAlgHom F (fun u : InfinitePlace F => u.Completion) w).comp (fstA F)
  inj :=
    { toFun := fun y => pairA F (singleI w y) 0
      map_smul' := by
        intro c y
        refine adele_ext ?_ ?_
        · rw [map_smul, fstA_pairA, fstA_pairA]
          exact Pi.single_smul (f := fun u : InfinitePlace F => u.Completion) w c y
        · rw [map_smul, sndA_pairA, sndA_pairA, smul_zero]
      map_zero' := by
        refine adele_ext ?_ rfl
        rw [fstA_pairA, map_zero]
        exact Pi.single_zero (M := fun u : InfinitePlace F => u.Completion) w
      map_add' := by
        intro x y
        refine adele_ext ?_ ?_
        · rw [map_add, fstA_pairA, fstA_pairA, fstA_pairA]
          exact Pi.single_add (f := fun u : InfinitePlace F => u.Completion) w x y
        · rw [map_add, sndA_pairA, sndA_pairA, sndA_pairA, add_zero]
      map_mul' := by
        intro x y
        refine adele_ext ?_ ?_
        · rw [map_mul, fstA_pairA, fstA_pairA, fstA_pairA]
          exact Pi.single_mul (α := fun u : InfinitePlace F => u.Completion) w x y
        · rw [map_mul, sndA_pairA, sndA_pairA, sndA_pairA, mul_zero] }
  proj_inj := fun x => singleI_self w x
  inj_proj := by
    intro a
    refine adele_ext ?_ ?_
    · change singleI w (fstA F a w) = fstA F (pairA F (singleI w 1) 0 * a)
      rw [map_mul, fstA_pairA]
      refine ainf_ext fun u => ?_
      change (singleI w (fstA F a w) : ∀ u : InfinitePlace F, u.Completion) u =
        (singleI w 1 : ∀ u : InfinitePlace F, u.Completion) u * fstA F a u
      by_cases h : u = w
      · subst h
        rw [singleI_self, singleI_self, one_mul]
      · rw [singleI_ne h, singleI_ne h, zero_mul]
    · change (0 : Af F) = sndA F (pairA F (singleI w 1) 0 * a)
      rw [map_mul, sndA_pairA, zero_mul]
  cont_proj := (continuous_apply w).comp continuous_fst
  cont_inj := (continuous_single w).prodMk continuous_const
end Inhabitants
section Ring
variable {R : Type} [CommRing R] {M : ℕ}
def qr (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (a : Fin M → R) (k : R) : Matrix (Fin M) (Fin M) R :=
  1 + k • Matrix.vecMulVec a (fun j => ∑ i, c (a i) * Jm i j)
def IsQR (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (X : Matrix (Fin M) (Fin M) R) : Prop :=
  ∃ (a : Fin M → R) (l k : R), IsUnit (Formalism.UG.hform c Jm a a) ∧ l * c l = 1 ∧ k * Formalism.UG.hform c Jm a a = l - 1 ∧
    X = qr c Jm a k
def IsQPairOf (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (a b : Fin M → R) (X : Matrix (Fin M) (Fin M) R) : Prop :=
  ∃ l ka kb : R, IsUnit (Formalism.UG.hform c Jm a a) ∧ IsUnit (Formalism.UG.hform c Jm b b) ∧ l * c l = 1 ∧
    ka * Formalism.UG.hform c Jm a a = l - 1 ∧ kb * Formalism.UG.hform c Jm b b = c l - 1 ∧ X = qr c Jm a ka * qr c Jm b kb
def IsQPair (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (X : Matrix (Fin M) (Fin M) R) : Prop :=
  ∃ a b, IsQPairOf c Jm a b X
def NormOneGen (c : R →+* R) : Prop :=
  ∀ α p : R, IsUnit α → c α = α →
    ∃ μ : R, μ * c μ = 1 ∧ IsUnit (α - μ * p) ∧ IsUnit (2 * α - μ * p - c (μ * p))
end Ring
section Lift
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]
def iB (P : PlaceMap F K) : K ⊗[F] E →ₗ[F] AF F ⊗[F] E :=
  TensorProduct.map { toFun := P.inj, map_add' := map_add _, map_smul' := map_smul _ } LinearMap.id
def IsLift (P : PlaceMap F K) (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (L : HA K σ J →* HA (AF F) σ J) : Prop :=
  ∀ (x : HA K σ J) (i j : Fin M),
    (((HA.mat (AF F) σ J (L x)).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) - 1) i j =
      iB P ((((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)) - 1) i j)
end Lift
section Iso
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def incV (K : Type) [CommRing K] [Algebra F K] {M : ℕ} (x : Fin M → E) : Fin M → K ⊗[F] E :=
  fun i => inclR K (x i)
def IsoAt (K : Type) [CommRing K] [Algebra F K] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) : Prop :=
  ∃ u v : Fin M → K ⊗[F] E, hR K σ J u u = 0 ∧ hR K σ J u v = 1
def IsoPlane (K : Type) [CommRing K] [Algebra F K] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (a b : Fin M → K ⊗[F] E) : Prop :=
  hR K σ J a a * hR K σ J b b - hR K σ J a b * hR K σ J b a ≠ 0 ∧
    ∃ (x y : K ⊗[F] E) (z : Fin M → K ⊗[F] E),
      hR K σ J (x • a + y • b) (x • a + y • b) = 0 ∧ hR K σ J (x • a + y • b) z = 1
end Iso
end GlobalTheory.CompanionTheory.SaGen


