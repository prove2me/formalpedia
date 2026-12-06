-- Prove2me | Definitions.hex_ae.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:59:40.116294+00:00
-- url     : https://prove2.me/theorems/ae919cdb-af24-5d22-966f-eee78b3a4e23
-- title:
--   Dvd Of Phi Eq Zero
-- statement:
--   Definitions and structural lemmas for Dvd Of Phi Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DvdOfPhiEqZero.lean

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_e7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjSelfReciprocalOfDvdEllipticPolynomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_AutFunCompare_map_tensNU_self
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_AutFunCompare_map_tensNU_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_ed.Thm_GlobalTheory_LFun_Model_toCompl_surjective
import Theorems.hex_2c.hex_65.Thm_GlobalTheory_LFun_finAdEquiv_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField
noncomputable section
namespace GlobalTheory.CompanionTheory.LocAssembly
def tensorLift {R A B T : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing T] [Algebra R A] [Algebra R B]
    (a : A →+* T) (b : B →+* T) (h : ∀ x : R, a (algebraMap R A x) = b (algebraMap R B x)) : A ⊗[R] B →+* T :=
  letI : Algebra R T := (a.comp (algebraMap R A)).toAlgebra
  (Algebra.TensorProduct.lift (⟨a, fun _ => rfl⟩ : A →ₐ[R] T) (⟨b, fun x => (h x).symm⟩ : B →ₐ[R] T)
    (fun _ _ => Commute.all _ _)).toRingHom
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {k : Type} [CommRing k] [Algebra (maximalRealSubfield E) k]
  {K : Type} [Field K] [Algebra E K]
def phi (j : K ≃+* k ⊗[maximalRealSubfield E] E) {r : ℕ} (Q : SelfRecip E r) :
    K[X] →+* k ⊗[maximalRealSubfield E] Fld Q :=
  eval₂RingHom ((inclBase Q k).toRingHom.comp j.toRingHom) ((1 : k) ⊗ₜ alpha Q)
section
variable (j : K ≃+* k ⊗[maximalRealSubfield E] E) {r : ℕ} (Q : SelfRecip E r)
variable (hj1 : ∀ e : E, j (algebraMap E K e) = (1 : k) ⊗ₜ e)
include hj1
omit hj1 in
theorem eval₂_root_map : eval₂ ((AdjoinRoot.of (Q.1.map (algebraMap E K))).comp (algebraMap E K))
    (AdjoinRoot.root (Q.1.map (algebraMap E K))) Q.1 = 0 := by
  have h := AdjoinRoot.eval₂_root (Q.1.map (algebraMap E K))
  rwa [eval₂_map] at h
omit hj1 in

def psiB : Fld Q →+* AdjoinRoot (Q.1.map (algebraMap E K)) :=
  AdjoinRoot.lift ((AdjoinRoot.of (Q.1.map (algebraMap E K))).comp (algebraMap E K))
    (AdjoinRoot.root (Q.1.map (algebraMap E K))) (eval₂_root_map Q)
omit hj1 in
theorem psiB_algebraMap (e : E) : psiB (K := K) Q (algebraMap E (Fld Q) e) = AdjoinRoot.of _ (algebraMap E K e) :=
  AdjoinRoot.lift_of (eval₂_root_map Q)
def psi : k ⊗[maximalRealSubfield E] Fld Q →+* AdjoinRoot (Q.1.map (algebraMap E K)) :=
  tensorLift
    ((AdjoinRoot.of (Q.1.map (algebraMap E K))).comp
      (j.symm.toRingHom.comp (Algebra.TensorProduct.includeLeftRingHom : k →+* k ⊗[maximalRealSubfield E] E)))
    (psiB Q)
    (fun x => by
      have h1 : (algebraMap (maximalRealSubfield E) k x) ⊗ₜ[maximalRealSubfield E] (1 : E) =
          (1 : k) ⊗ₜ algebraMap (maximalRealSubfield E) E x := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have h2 : j.symm ((1 : k) ⊗ₜ algebraMap (maximalRealSubfield E) E x) =
          algebraMap E K (algebraMap (maximalRealSubfield E) E x) := by
        rw [RingEquiv.symm_apply_eq, hj1]
      have h3 : algebraMap (maximalRealSubfield E) (Fld Q) x =
          algebraMap E (Fld Q) (algebraMap (maximalRealSubfield E) E x) := rfl
      change AdjoinRoot.of _ (j.symm ((algebraMap (maximalRealSubfield E) k x) ⊗ₜ 1)) = psiB Q _
      rw [h1, h2, h3, psiB_algebraMap])
end
section Concrete
theorem unique_over (w : Pl E) (hw : ¬ IsSplitAt w) {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    (hv : w.under (𝓞 (maximalRealSubfield E)) = v) (u : Pl E) (hu : u.under (𝓞 (maximalRealSubfield E)) = v) : u = w := by
  by_contra h
  exact hw ⟨u, h, hu.trans hv.symm⟩
theorem toCompl_bijective (w : Pl E) (hw : ¬ IsSplitAt w) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : w.under (𝓞 (maximalRealSubfield E)) = v) : Function.Bijective (GlobalTheory.LFun.toCompl hv) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, GlobalTheory.LFun.InertChart.toCompl_surjective hv⟩
  have h1 := GlobalTheory.AutFunCompare.map_tensNU_self _ _ (GlobalTheory.AdelicU.singleFin_mul v)
    (GlobalTheory.AdelicU.evalV_singleFin_self v) y
  have h2 : GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E
      (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.tensNU _ (GlobalTheory.AdelicU.singleFin_mul v) y) = 0 :=
    FiniteAdeleRing.ext _ fun u => by
      by_cases e : u.under (𝓞 (maximalRealSubfield E)) = v
      · rw [GlobalTheory.LFun.finAdEquiv_apply e, h1]
        obtain rfl := unique_over w hw hv u e
        exact hy
      · rw [GlobalTheory.LFun.finAdEquiv_apply rfl, GlobalTheory.AutFunCompare.map_tensNU_zero _ _ _
          (GlobalTheory.AdelicU.evalV_singleFin_ne e), map_zero]
        rfl
  rw [← h1, (map_eq_zero_iff _ (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).injective).1 h2, map_zero]
def locJ (_hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : w.under (𝓞 (maximalRealSubfield E)) = v) :
    w.adicCompletion E ≃+* v.adicCompletion (maximalRealSubfield E) ⊗[maximalRealSubfield E] E :=
  (RingEquiv.ofBijective (GlobalTheory.LFun.toCompl hv) (toCompl_bijective w hw v hv)).symm
def locPhi (hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : w.under (𝓞 (maximalRealSubfield E)) = v) {r : ℕ} (Q : SelfRecip E r) :
    (w.adicCompletion E)[X] →+* v.adicCompletion (maximalRealSubfield E) ⊗[maximalRealSubfield E] Fld Q :=
  phi (locJ hU w hw v hv) Q
end Concrete
end GlobalTheory.CompanionTheory.LocAssembly


