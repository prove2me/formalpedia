-- Prove2me | solution 1 for GlobalTheory.HL.LocGenMass.relift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:29.747805+00:00
-- url     : https://prove2.me/submissions/9129c900-e2c1-4cab-bba3-99a38cdf7e91

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMass
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassOrbitClass
import Definitions.hex_a5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverRelationUniqueness
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_f9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCard
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameClassesTotalWeightLe
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_fb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCount
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_HL_LocGenMass_span_act_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_85.hex_04.Thm_GlobalTheory_HL_ComplAct_isSD_smul
import Theorems.hex_ac.hex_aa.Thm_GlobalTheory_HL_CoordTerm_trace_smul
import Theorems.hex_f6.hex_0c.Thm_GlobalTheory_HL_FrameClass_smul_mem
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_HL_FrameLift_lift
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_HL_StdLat_stdLat_spec
import Theorems.hex_4f.hex_4d.Thm_GlobalTheory_HL_TermBasic_inner_smul
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_HL_TermBasic_isSD_smul
import Theorems.hex_86.hex_eb.Thm_GlobalTheory_HL_TermBasic_trace_smul
import Theorems.hex_04.hex_9f.Thm_GlobalTheory_HL_TracePart_isSD_smul
import Theorems.hex_84.hex_d2.Thm_GlobalTheory_ThickOrbit_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.LocGenMass
open GlobalTheory.HL.PairingClass
namespace GlobalTheory.HL.LocGenMass
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E) (r k : ℕ)
    (S : Frames L r k) (δ : S.Datum) (Λ : Submodule L.O S.V) (m₀ m₀' m m' : S.GLV)
    (hW : S.IsTermW δ Λ m₀ m₀') (hm : m ∈ S.N) (hm' : m' ∈ S.N')
    (hc : ((fun b => m (S.f b)), (fun b => m' (S.f' b))) ∈
      S.frameCls (fun b => m₀ (S.f b)) (fun b => m₀' (S.f' b))) :
    ∃ m₂ ∈ S.N, ∃ m₂' ∈ S.N', (∀ b, m₂ (S.f b) = m (S.f b)) ∧ (∀ b, m₂' (S.f' b) = m' (S.f' b)) ∧
      S.IsTermW δ Λ m₂ m₂' := by
  obtain ⟨hA, hA', hn₀, hn₀', e, e', hth, hgr⟩ := hW
  obtain ⟨C, C', a3, a4, a12, adiag, aθ, p1, p2⟩ := hc
  have p1 : ∀ j, m (S.f j) = ∑ i, C i j • m₀ (S.f i) := p1
  have p2 : ∀ j, m' (S.f' j) = ∑ i, C' i j • m₀' (S.f' i) := p2
  have pf : (fun b => m (S.f b)) = act (fun b => m₀ (S.f b)) C := funext p1
  have pf' : (fun b => m' (S.f' b)) = act (fun b => m₀' (S.f' b)) C' := funext p2
  have hU : UT C := ⟨fun i j h => (a12 i j h).1, fun i => (adiag i).1⟩
  have hU' : UT C' := ⟨fun i j h => (a12 i j h).2, fun i => (adiag i).2⟩
  have hg : ∀ a (j : Fin r), hf L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
    simp [S.gram, Fin.castSucc_ne_last]
  have hg' : ∀ a (j : Fin r), hf L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
    simp [S.gram', Fin.castSucc_ne_last]
  have hs : {i : Fin (r + 1) | (i : ℕ) < r + 1} = Set.univ := by
    ext i; simpa using i.2
  obtain ⟨s1, s2, s3⟩ := StdLat.stdLat_spec L r k S _ _ (Or.inl ⟨rfl, rfl⟩) _ hA
  obtain ⟨s1', s2', s3'⟩ := StdLat.stdLat_spec L r k S _ _ (Or.inr ⟨rfl, rfl⟩) _ hA'
  have hSD : IsSD L S.Hm Λ := by
    have := TermBasic.isSD_smul S hn₀.1.1 s1
    rwa [← e] at this
  have tr : ∀ x, (x ∈ Λ ∧ x ∈ S.spanTo S.f (r + 1)) ↔
      x ∈ Submodule.span L.O (Set.range fun b => m₀ (S.f b)) := by
    intro x
    have := TermBasic.trace_smul hg hn₀ (s2 (r + 1) le_rfl) x
    rwa [← e, hs, Set.image_univ] at this
  have tr' : ∀ x, (x ∈ Λ ∧ x ∈ S.spanTo S.f' (r + 1)) ↔
      x ∈ Submodule.span L.O (Set.range fun b => m₀' (S.f' b)) := by
    intro x
    have := TermBasic.trace_smul hg' hn₀' (s2' (r + 1) le_rfl) x
    rwa [← e', hs, Set.image_univ] at this
  have prim : ∀ x, (x ∈ Λ ∧ x ∈ S.spanTo S.f (r + 1)) ↔
      x ∈ Submodule.span L.O (Set.range fun b => m (S.f b)) := by
    intro x
    rw [tr, pf, span_act_eq L.O _ C hU a3]
  have prim' : ∀ x, (x ∈ Λ ∧ x ∈ S.spanTo S.f' (r + 1)) ↔
      x ∈ Submodule.span L.O (Set.range fun b => m' (S.f' b)) := by
    intro x
    rw [tr', pf', span_act_eq L.O _ C' hU' a4]
  obtain ⟨A₁, hA₁, n₁, hn₁, hfix, hΛ₁⟩ :=
    GlobalTheory.HL.FrameLift.lift L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) Λ hSD m hm prim
  obtain ⟨A₁', hA₁', n₁', hn₁', hfix', hΛ₁'⟩ :=
    GlobalTheory.HL.FrameLift.lift L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) Λ hSD m' hm' prim'
  have eA : A₁ = δ.1 := by
    ext x
    rw [(StdLat.stdLat_spec L r k S _ _ (Or.inl ⟨rfl, rfl⟩) _ hA₁).2.2 x, s3 x,
      TermBasic.inner_smul S hn₁ (Λ := S.stdLat S.f S.es A₁),
      TermBasic.inner_smul S hn₀ (Λ := S.stdLat S.f S.es δ.1), ← hΛ₁, ← e]
  have eA' : A₁' = δ.2.1 := by
    ext x
    rw [(StdLat.stdLat_spec L r k S _ _ (Or.inr ⟨rfl, rfl⟩) _ hA₁').2.2 x, s3' x,
      TermBasic.inner_smul S hn₁' (Λ := S.stdLat S.f' S.es' A₁'),
      TermBasic.inner_smul S hn₀' (Λ := S.stdLat S.f' S.es' δ.2.1), ← hΛ₁', ← e']
  subst eA eA'
  refine ⟨n₁, hn₁, n₁', hn₁', hfix, hfix', hA, hA', hn₁, hn₁', hΛ₁, hΛ₁', fun j => ?_, hgr⟩
  rw [hfix, hfix', p1, p2]
  choose y hy hyeq using hth
  choose cc hcc hcceq using aθ
  have hmem : ∀ i, m₀ (S.f i) ∈ Λ := fun i => ((tr _).2 (Submodule.subset_span ⟨i, rfl⟩)).1
  refine ⟨∑ i, ((⟨C' i j, a4 i j⟩ : L.O) • y i + (⟨cc i j, hcc i j⟩ : L.O) • m₀ (S.f i)),
    Submodule.sum_mem _ fun i _ => Submodule.add_mem _ (Submodule.smul_mem _ _ (hy i))
      (Submodule.smul_mem _ _ (hmem i)), ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : m₀' (S.f' i) = m₀ (S.f i) + algebraMap F E S.th • y i := by
    rw [← hyeq i, add_sub_cancel]
  have h2 : C' i j = C i j + algebraMap F E S.th * cc i j := by
    rw [← hcceq i j, add_sub_cancel]
  rw [h1, Subring.smul_def, Subring.smul_def]
  simp only [h2]
  module
end GlobalTheory.HL.LocGenMass
