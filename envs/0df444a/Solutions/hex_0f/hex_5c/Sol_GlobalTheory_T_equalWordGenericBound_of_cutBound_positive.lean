-- Prove2me | solution 1 for GlobalTheory.T.equalWordGenericBound_of_cutBound_positive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:12:45.846264+00:00
-- url     : https://prove2.me/submissions/56d381df-334e-493b-8814-0496328380fd

import Mathlib
import Definitions.hex_8f.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfCutBoundPositive
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfCutBoundPositiveStatement
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.A
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
section
open Finset
open Formalism.FourierDecayAlt
theorem book_constants_pos_of_pos {P : Type} [Fintype P] (B : S3.MassData P) (h : B.Pos) :
    0 < B.Gam1 ∧ 0 < B.μK ∧ 0 < B.μKpp ∧ 0 < B.μSpp ∧ 0 < B.μSpp' ∧ 0 < B.MM ∧ 0 < B.unitLevelVolume ∧
    0 < B.c0 ∧ 0 < B.c0' ∧ 0 < B.tt ∧ 0 < B.AA ∧ 0 < B.Dstar := by
  obtain ⟨hp, hKo, hSo, hSo', hMo, hU00o, hμH, hμH', hHpp, hHpp', hμN, hμN', hZZ, hPP, hal, hG, hHa, hHa',
    hNa, hNa', hB, hVH, hVH', hVN, hVN', hCoo, hdeg, hdimπ, hdimπ', hρ0, hρ0', hd, hd', hn0c, hsup, hδ⟩ := h
  have hg : ∀ p, 0 < B.g p := fun p => (hp p).1
  have hglk : ∀ p, 0 < B.glk p := fun p => (hp p).2.1
  have huk : ∀ p, 0 < B.uk p := fun p => (hp p).2.2.1
  have hKp : ∀ p, 0 < B.μKp p := fun p => (hp p).2.2.2.2.2.1
  have hKppp : ∀ p, 0 < B.μKppp p := fun p => (hp p).2.2.2.2.2.2.2.1
  have hSppp : ∀ p, 0 < B.μSppp p := fun p => (hp p).2.2.2.2.2.2.2.2.2.2.1
  have hSppp' : ∀ p, 0 < B.μSppp' p := fun p => (hp p).2.2.2.2.2.2.2.2.2.2.2.1
  have hMp : ∀ p, 0 < B.Mp p := fun p => (hp p).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU00p : ∀ p, 0 < B.localVolumeAtPlace p := fun p => (hp p).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hμK : 0 < B.μK := show 0 < B.μKo * ∏ p, B.μKp p from mul_pos hKo (Finset.prod_pos fun p _ => hKp p)
  have hμKpp : 0 < B.μKpp := show 0 < B.μKo * ∏ p, B.μKppp p from
    mul_pos hKo (Finset.prod_pos fun p _ => hKppp p)
  have hMM : 0 < B.MM := show 0 < B.Mo * ∏ p, B.Mp p from mul_pos hMo (Finset.prod_pos fun p _ => hMp p)
  refine ⟨?_, hμK, hμKpp, ?_, ?_, hMM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < ∏ p, B.glk p / B.uk p
    exact Finset.prod_pos fun p _ => div_pos (hglk p) (huk p)
  · show 0 < B.μSo * ∏ p, B.μSppp p
    exact mul_pos hSo (Finset.prod_pos fun p _ => hSppp p)
  · show 0 < B.μSo' * ∏ p, B.μSppp' p
    exact mul_pos hSo' (Finset.prod_pos fun p _ => hSppp' p)
  · show 0 < B.localVolumeArchimedean * ∏ p, B.localVolumeAtPlace p
    exact mul_pos hU00o (Finset.prod_pos fun p _ => hU00p p)
  · show 0 < B.volN * B.volH / B.dimπ
    exact div_pos (mul_pos hVN hVH) hdimπ
  · show 0 < B.volN' * B.volH' / B.dimπ'
    exact div_pos (mul_pos hVN' hVH') hdimπ'
  · show 0 < ∏ p, (1 + 3 / B.g p)
    exact Finset.prod_pos fun p _ => by have := hg p; positivity
  · show 0 < B.volB * B.Coo * (B.MM / B.volZZ) / B.μK
    exact div_pos (mul_pos (mul_pos hB hCoo) (div_pos hMM hZZ)) hμK
  · show 0 < B.deg * (B.volG / B.μKpp)
    exact mul_pos hdeg (div_pos hG hμKpp)
end
end Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.A
end
section
namespace Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
section
open Finset NumberField
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
lemma pos_facts {P : Type} [Fintype P] (B : S3.MassData P) (h : B.Pos) :
    0 < B.AA ∧ 0 < B.d * B.d' / B.Dstar := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAA, hD⟩ := Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.A.book_constants_pos_of_pos B h
  have hd : 0 < B.d := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd' : 0 < B.d' := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hAA, div_pos (mul_pos hd hd') hD⟩
end
end Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.F
end
section
namespace Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
section
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
open scoped ComplexOrder ComplexConjugate
open Classical
theorem blockMinorWeight_pos {E : Type} [Field E] [NumberField E] {r : ℕ} (γ : Pts E r) :
    0 < Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ := by
  unfold Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight
  exact Finset.prod_pos fun a _ => Finset.prod_pos fun w _ => by positivity
end
end Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E
end
section
namespace Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
section
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
open scoped ComplexOrder ComplexConjugate
open Classical
theorem occ_of_ne {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
    {E : Type} [Field E] {r : ℕ} {Cl Nu : Type} (N : NGData τ E r Cl Nu) (c : Cl) (γ : Pts E r) (ν : Nu)
    (h : grp X N c γ ν ≠ 0) : Occ X N c γ ν := by
  by_contra hno
  apply h
  have hz : ∀ t, (X.ngSet ∩ {t | N.cls t = c ∧ N.pt t = γ ∧ N.nml t = ν}).indicator X.vec t = 0 := by
    intro t
    by_cases ht : t ∈ X.ngSet ∩ {t | N.cls t = c ∧ N.pt t = γ ∧ N.nml t = ν}
    · rw [Set.indicator_of_mem ht]
      by_contra hv
      exact hno ⟨t, ht.1, hv, ht.2.1, ht.2.2.1, ht.2.2.2⟩
    · simp [Set.indicator_apply, ht]
  unfold Formalism.FourierDecayAlt.PN.grp
  simp only [hz, tsum_zero]
end
end Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace Formalism.L2.SG.Pf.MainEqCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abs
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
theorem genT_ngSet (X : PB.Terms τ Rw I H H₁) : (genT X).ngSet = X.genSet := by
  ext t
  simp [genT, PB.Terms.ngSet, PB.Terms.genSet]
end Abs
end Formalism.L2.SG.Pf.MainEqCut
end
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace Formalism.L2.SG.Pf.MainEqCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abs
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
theorem genT_one (X : PB.Terms τ Rw I H H₁) : (genT X).one (genT X).ngSet = X.sc X.genSet := by
  rw [genT_ngSet]
  ext p
  simp only [PB.Terms.one, PB.Terms.sc, PB.Terms.allPairs, Set.mem_setOf_eq]
  by_cases h : X.s0 p.1 p.2 = 1 ∧ X.scal p.1 p.2
  · have e : (genT X).s0 p.1 p.2 = 1 := by simp only [genT]; rw [if_pos h]
    rw [e]
    exact ⟨fun ⟨a, _⟩ => ⟨a, h.1, h.2⟩, fun ⟨a, _, _⟩ => ⟨a, rfl⟩⟩
  · have e : (genT X).s0 p.1 p.2 = 2 := by simp only [genT]; rw [if_neg h]
    rw [e]
    exact ⟨fun ⟨_, b⟩ => absurd b (by norm_num), fun ⟨_, b, c⟩ => absurd ⟨b, c⟩ h⟩
end Abs
end Formalism.L2.SG.Pf.MainEqCut
end
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace Formalism.L2.SG.Pf.MainEqCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abs
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
theorem genT_pairSum (X : PB.Terms τ Rw I H H₁) :
    (genT X).pairSum ((genT X).one (genT X).ngSet) = X.pairSum (X.sc X.genSet) := by
  rw [genT_one]; rfl
end Abs
end Formalism.L2.SG.Pf.MainEqCut
end
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace Formalism.L2.SG.Pf.MainEqCut
open Finset
theorem rowGenAbstract_of (hC : PN.ExactCores) (hCSS : PN.ClassSquaresSum) (hRFC : PN.RowFromClasses)
    (hCCS : PN.ClassCS) (hFB : PN.FirstBracket) (hSB : PN.SecondBracket) (hMG : MeanAmpGen) : RowGenAbstract := by
  intro E _ _ _ τ Rw I H H₁ _ _ _ _ _ _ X r Cl Nu N C1 C0 Aexp Pc gf cSt AAre e1 TB hexp hPc hgf hcSt hAA he1
    hAbs hClass hAmp hNorm hPts hLoc hMeas hGen hHt hTB
  obtain ⟨hStep4, hOm, hWCS, hE5⟩ := hC
  rw [← genT_pairSum]
  have hAbs' : (genT X).AbsConv := hAbs
  obtain ⟨hsum, heq⟩ := hRFC hCSS τ Rw I H H₁ (genT X) E r Cl Nu N hAbs' hClass
  rw [heq]
  have hG : 0 < (genT X).Gam1 := hAbs'.2.2
  show (genT X).Gam1 * _ ≤ (genT X).Gam1 * _
  apply mul_le_mul_of_nonneg_left _ hG.le
  apply hsum.tsum_le_of_sum_le
  intro Cs
  have hW : ∀ γ, PN.IsPt (genT X) N γ → 0 < Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ * (Pc * N.NG γ ^ 6) := by
    intro γ hγ
    have h1 := (hHt γ hγ).1
    have := Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos γ
    positivity
  have s1 : ∀ γ, PN.IsPt (genT X) N γ → 0 < Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ ∧ 0 ≤ N.J2loc γ ∧ 0 ≤ N.jacobianSquareBound γ ∧ 0 ≤ N.n γ ∧
      1 ≤ N.NG γ ∧ 1 ≤ N.ND γ ∧ 1 ≤ N.Hh γ := by
    intro γ hγ
    obtain ⟨L, hB, _, _, _, _, hH, _⟩ := hLoc γ hγ ∅
    refine ⟨Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos γ, hAmp.2.1 γ, (hMeas γ hγ).1, (hGen γ hγ).1, (hHt γ hγ).1, (hHt γ hγ).2.1, ?_⟩
    rw [hH]
    unfold PN.LocalNG.Htot
    exact Finset.prod_induction _ (fun x => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun p _ => hB.2.1 p)
  have s2 : ∀ γ, PN.IsPt (genT X) N γ → ∀ S : Finset (Cl × Nu),
      ∑ x ∈ S, N.a2 x.1 γ x.2 ≤ 1 * N.Hh γ ^ PN.e7 C1 C0 r * N.ngen γ := by
    intro γ hγ S
    obtain ⟨L, hB, hZ, hMR, hU, ha, hH, hn⟩ := hLoc γ hγ S
    have := hMG Cl Nu L C1 C0 r hB hZ hMR hU S
    rw [Finset.sum_congr rfl ha, hH, hn, one_mul]
    exact this
  refine hCCS hWCS Cl (PN.Pts E r × Nu) H₁ (fun c x => PN.grp (genT X) N c x.1 x.2)
    (fun x => Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight x.1 * (Pc * N.NG x.1 ^ 6))
    (fun c x => N.a2 c x.1 x.2 * N.J2loc x.1) _ _ (by positivity) ?_ ?_ ?_ ?_ Cs
  · intro c j hj
    exact hW j.1 ⟨c, j.2, Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.occ_of_ne (genT X) N c j.1 j.2 hj⟩
  · intro c j
    exact hAmp.2.2 c j.1 j.2
  · intro c T hT
    refine hFB (PN.Pts E r) Nu Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight (fun γ => Pc * N.NG γ ^ 6) (PN.Occ (genT X) N c) _
      (fun γ => Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos γ) ?_ ?_ ?_ T
      (fun x hx => Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.occ_of_ne (genT X) N c x.1 x.2 (hT x hx))
    · intro γ ν hο
      have h1 := (hHt γ ⟨c, ν, hο⟩).1
      positivity
    · intro γ S hS
      exact hNorm c γ S hS
    · intro S hS
      refine hE5 E r S (fun γ hγ => ?_)
      obtain ⟨ν, hν⟩ := hS γ hγ
      exact hPts γ ⟨c, ν, hν⟩
  · intro T hT
    have key := hSB Cl (PN.Pts E r) Nu (PN.IsPt (genT X) N) N.a2 Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight N.J2loc N.jacobianSquareBound N.n N.NG N.ND
      N.Hh N.ngen 1 cSt AAre e1 gf Pc TB (PN.e7 C1 C0 r) (PN.eN r) Aexp
      zero_le_one hcSt hAA he1 hgf hPc.le hexp hAmp.1 s1 s2 (fun γ hγ => (hMeas γ hγ).2)
      (fun γ hγ => (hGen γ hγ).2) (fun γ hγ => (hHt γ hγ).2.2) hTB T
      (fun x hx => ⟨x.1, x.2.2, Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.occ_of_ne (genT X) N x.1 x.2.1 x.2.2 (hT x hx)⟩)
    rw [one_mul] at key
    exact key
end Formalism.L2.SG.Pf.MainEqCut
end
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace Formalism.L2.SG.Pf.MainEqCut
open Finset
end Formalism.L2.SG.Pf.MainEqCut
end
end
section
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.MainNotions.LatticeGluingRadicals
end
end
section
open Formalism.FourierDecayAlt Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace GlobalTheory.SnPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.SnPos
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos
set_option maxHeartbeats 1000000
theorem solution : PN.NGChain → MeanAmpGen → GenCutP → GlobalTheory.SnPos.RowMainEqP := by
  first | exact @GlobalTheory.SnPos.rowMainEqP_of_cut | exact GlobalTheory.SnPos.rowMainEqP_of_cut | (intros; apply GlobalTheory.SnPos.rowMainEqP_of_cut <;> assumption)
