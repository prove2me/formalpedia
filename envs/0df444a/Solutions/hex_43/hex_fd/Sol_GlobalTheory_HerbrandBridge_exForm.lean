-- Prove2me | solution 1 for GlobalTheory.HerbrandBridge.exForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:16.08975+00:00
-- url     : https://prove2.me/submissions/c403fe10-538b-4273-887c-1b5c092af7d9

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDetStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationPreimageIffEvalMemStatement
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEvalStatement
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalQuotientRingVectorAtPointsInjectiveStatement
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenSublatticeFreeLatticeIffEvalStatement
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenSublatticeIffEvalFlatStatement
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspace
import Theorems.hex_4e.hex_ef.Thm_GlobalTheory_HerbrandBridge_filPre_mem
import Theorems.hex_e8.hex_1c.Thm_GlobalTheory_HerbrandBridge_evalVec_range
import Theorems.hex_48.hex_b9.Thm_GlobalTheory_HerbrandBridge_evalVec_injective
import Theorems.hex_c3.hex_50.Thm_GlobalTheory_HerbrandBridge_eigenSub_iff
import Theorems.hex_bd.hex_87.Thm_GlobalTheory_HerbrandBridge_mem_of_components
import Theorems.hex_16.hex_65.Thm_GlobalTheory_HerbrandBridge_lie_iff
import Theorems.hex_61.hex_24.Thm_GlobalTheory_HerbrandBridge_span_eq_of_basis
import Theorems.hex_3e.hex_82.Thm_GlobalTheory_HerbrandBridge_linearIndependent_mkQ
import Theorems.hex_c7.hex_51.Thm_GlobalTheory_HerbrandBridge_eigenQuot_iff
import Theorems.hex_5d.hex_1d.Thm_GlobalTheory_HerbrandBridge_eigRank_eq
import Theorems.hex_d6.hex_17.Thm_GlobalTheory_HerbrandBridge_yExp_eq
import Theorems.hex_37.hex_03.Thm_GlobalTheory_Div_KerFil_mem_of_components
import Theorems.hex_07.hex_1c.Thm_GlobalTheory_EvalVecRange_evalVec_range
import Theorems.hex_c1.hex_70.Thm_GlobalTheory_HerbrandBridge_evalVec_smul
import Theorems.hex_44.hex_c5.Thm_GlobalTheory_HerbrandBridge_evalVec_sub
import Theorems.hex_db.hex_29.Thm_GlobalTheory_HerbrandBridge_mem_addValuationIntegerRing_normalized_iff
import Theorems.hex_ee.hex_23.Thm_GlobalTheory_HerbrandBridge_toAddVal_of_ne
import Theorems.hex_30.hex_17.Thm_GlobalTheory_T_herbrandQuotient_eigen_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
open GlobalTheory GlobalTheory.HerbrandBridge
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal
  DetRel IsLatticeBasis HasVal)
namespace GlobalTheory.HerbrandBridge
theorem _root_.solution : ∀ (C : Type) [Field C] (w : Valuation C ℝ≥0) (ℓ : C), 0 < w ℓ → w ℓ < 1 →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (a : S → w.valuationSubring) (p q : ℕ)
    (Fil : Submodule w.valuationSubring (S → Fin (p + q) → C)) (τ : S), Function.Injective a →
    GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsFiltration a Fil →
    Module.finrank C (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace Fil τ) = q →
    GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.DetRel w ℓ (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace Fil τ)
      (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenSub (W := fun _ => Fin (p + q) → C)
        (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice a (p + q)) τ)
      (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenSub
        (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.lie (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice a (p + q)) Fil) τ)
      (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenQuot (W := fun _ => Fin (p + q) → C) Fil τ)
      (∑ s ∈ Finset.univ.erase τ, (Module.finrank C (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace Fil s) : ℝ) *
        GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.addVal w ℓ ((a τ : C) - (a s : C))) := by
  intro C _ w ℓ h0 h1 S _ _ a p q Fil τ ha hF hq
  have hv := mem_addValuationIntegerRing_normalized_iff w ℓ h0 h1
  have ha' : Function.Injective (liftA hv a) := fun s t h =>
    ha (Subtype.ext (congrArg (fun z : Int0 (toAddVal w ℓ h0 h1) => (z : C)) h))
  have hmem := filPre_mem C w _ hv S a (p + q) Fil hF.stable
  have hrange := evalVec_range C w _ hv S a (p + q)
  have hinj := evalVec_injective C w _ hv S a (p + q) ha
  have hcomp := mem_of_components C w S a (p + q) Fil ha hF
  have hsat : ∀ (c : Int0 (toAddVal w ℓ h0 h1)) (x : Fin (p + q) → RS (liftA hv a)), c ≠ 0 →
      c • x ∈ filPre (liftA hv a) Fil → x ∈ filPre (liftA hv a) Fil := by
    intro c x hc hcx
    rw [hmem] at hcx ⊢
    have hc' : (c : C) ∈ w.valuationSubring := (hv _).1 c.2
    refine hF.saturated _ ((hrange _).2 ⟨x, rfl⟩) ⟨(c : C), hc'⟩ ?_ ?_
    · intro h
      apply hc
      exact Subtype.ext (congrArg (fun z : w.valuationSubring => (z : C)) h)
    · convert hcx using 1
      rw [evalVec_smul]
      rfl
  have hrk := eigRank_eq hv a (p + q) Fil hF.le hrange hmem
  obtain ⟨⟨p', hp', ⟨h⟩, ⟨l⟩, ⟨f⟩, hDet⟩, -, -⟩ :=
    GlobalTheory.T.herbrandQuotient_eigen_det C (toAddVal w ℓ h0 h1) S (liftA hv a) ha' (p + q) (filPre (liftA hv a) Fil) hsat τ
  have hq' : eigRank (toAddVal w ℓ h0 h1) (liftA hv a) (filPre (liftA hv a) Fil) τ = q :=
    (hrk τ).trans hq
  have hpp : p = p' := by omega
  subst hpp

  choose x hx using fun i => Submodule.Quotient.mk_surjective (filPre (liftA hv a) Fil)
    (l i : (Fin (p + q) → RS (liftA hv a)) ⧸ (filPre (liftA hv a) Fil))
  let e : Fin (p + q) ≃ Fin p ⊕ Fin (eigRank (toAddVal w ℓ h0 h1) (liftA hv a) (filPre (liftA hv a) Fil) τ) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finCongr hq'.symm))
  obtain ⟨c, hc, hne, hdet⟩ := hDet h l x hx f e
  let X : Fin (p + q) → Fin (p + q) → C := fun k i =>
    ((comp (liftA hv a) (p + q) τ (h k : Fin (p + q) → RS (liftA hv a)) i : Int0 (toAddVal w ℓ h0 h1)) : C)
  let U : Fin p → Fin (p + q) → C := fun k i => ((comp (liftA hv a) (p + q) τ (x k) i : Int0 (toAddVal w ℓ h0 h1)) : C)
  let fb := f.reindex (finCongr hq')
  let M : Fin q → Fin (p + q) → C := fun k i => ((fb k : Fin (p + q) → Int0 (toAddVal w ℓ h0 h1)) i : C)
  have hXmat : Matrix.of X = (Matrix.of fun k => comp (liftA hv a) (p + q) τ
      (h k : Fin (p + q) → RS (liftA hv a))).map (Int0 (toAddVal w ℓ h0 h1)).subtype := rfl
  have hAmat : Matrix.of (Fin.append U M) = (Matrix.of fun k => Sum.elim
      (fun i => comp (liftA hv a) (p + q) τ (x i)) (fun i => (f i : Fin (p + q) → Int0 (toAddVal w ℓ h0 h1))) (e k)).map
      (Int0 (toAddVal w ℓ h0 h1)).subtype := by
    ext k j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [e, U]
    · simp [e, M, fb, Module.Basis.reindex_apply]
  have hdet' : (Matrix.of X).det = c * (Matrix.of (Fin.append U M)).det := by
    rw [hXmat, hAmat, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.map_det]
    exact hdet
  have hy := yExp_eq w ℓ h0 h1 hv a ha (filPre (liftA hv a) Fil) (filSpace Fil) hrk τ
  have hc0 : c ≠ 0 := by
    intro h0'
    rw [h0', AddValuation.map_zero, hy] at hc
    exact WithTop.top_ne_coe hc
  have hAne : (Matrix.of (Fin.append U M)).det ≠ 0 := by
    rw [hAmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h'
    exact hne (Subtype.ext h')
  have hXne : (Matrix.of X).det ≠ 0 := by
    rw [hdet']
    exact mul_ne_zero hc0 hAne
  have hli : LinearIndependent C (Fin.append U M) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hAne
  have hMli : LinearIndependent C M := by
    have := hli.comp (Fin.natAdd p) (Fin.natAdd_injective q p)
    convert this using 1
    funext i; simp
  have hMq : ∀ k, M k ∈ eigenQuot (W := fun _ => Fin (p + q) → C) Fil τ := fun k =>
    (eigenQuot_iff hv a (p + q) Fil hF.le hrange hmem τ (M k)).2 ⟨_, (fb k).2, rfl⟩
  have hMF : ∀ k, M k ∈ filSpace Fil τ := fun k => Submodule.subset_span (hMq k)

  refine ⟨X, U, M, c, ⟨Matrix.linearIndependent_rows_of_det_ne_zero hXne, ?_⟩,
    ⟨linearIndependent_mkQ (filSpace Fil τ) hq U M hMF hAne, ?_⟩, ⟨hMli, ?_⟩, hMF,
    ⟨hc0, ?_⟩, hdet'⟩
  ·
    refine span_eq_of_basis hv (eigSub (liftA hv a) τ (Fin (p + q) → RS (liftA hv a))) h
      LinearMap.id (fun z i => ((comp (liftA hv a) (p + q) τ z i : Int0 (toAddVal w ℓ h0 h1)) : C))
      (fun z z' => by funext i; simp only [map_add, Pi.add_apply]; rfl)
      (fun c z => by funext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; rfl)
      (fun z z' hz => by rw [show z = z' from hz])
      (fun k => (h k : Fin (p + q) → RS (liftA hv a))) (fun k => rfl) _ (fun y => ?_)
    rw [eigenSub_iff C w _ hv S a (p + q) τ ha hinj hrange y]
    simp only [LinearMap.id_apply]
  ·
    refine span_eq_of_basis hv (eigSub (liftA hv a) τ ((Fin (p + q) → RS (liftA hv a)) ⧸
        filPre (liftA hv a) Fil)) l (proj (liftA hv a) (filPre (liftA hv a) Fil))
      (fun z => quotMap (w := w) (filSpace Fil τ)
        (fun i => ((comp (liftA hv a) (p + q) τ z i : Int0 (toAddVal w ℓ h0 h1)) : C)))
      (fun z z' => by
        rw [← map_add]; congr 1; funext i; simp only [map_add, Pi.add_apply]; rfl)
      (fun c z => by
        show (filSpace Fil τ).mkQ _ = (c : C) • (filSpace Fil τ).mkQ _
        rw [← map_smul]; congr 1; funext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; rfl)
      (fun z z' hz => ?_) x hx _ (fun y => ?_)
    · show (filSpace Fil τ).mkQ _ = (filSpace Fil τ).mkQ _
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have h2 : z - z' ∈ filPre (liftA hv a) Fil :=
        (Submodule.Quotient.eq (filPre (liftA hv a) Fil)).1 hz
      rw [hmem, evalVec_sub] at h2
      refine Submodule.subset_span ⟨_, h2, ?_⟩
      funext i
      rfl
    · exact lie_iff C w _ hv S a (p + q) Fil τ ha hF hinj hrange hmem hcomp y
  ·
    refine span_eq_of_basis hv (eigQuot (liftA hv a) (filPre (liftA hv a) Fil) τ) fb
      LinearMap.id (fun z i => ((z i : Int0 (toAddVal w ℓ h0 h1)) : C))
      (fun z z' => by funext i; rfl) (fun c z => by funext i; rfl)
      (fun z z' hz => by rw [show z = z' from hz])
      (fun k => (fb k : Fin (p + q) → Int0 (toAddVal w ℓ h0 h1))) (fun k => rfl) _ (fun y => ?_)
    rw [eigenQuot_iff hv a (p + q) Fil hF.le hrange hmem τ y]
    simp only [LinearMap.id_apply]
  · rw [hy, toAddVal_of_ne _ _ _ _ hc0] at hc
    exact WithTop.coe_injective hc
end GlobalTheory.HerbrandBridge
