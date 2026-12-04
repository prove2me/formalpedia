-- Prove2me | solution 1 for Formalism.L2.SG.SpectralTiesReal.theoremS_recursion_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:04:47.548481+00:00
-- url     : https://prove2.me/submissions/487c4515-6429-476d-ad50-5a6ba79fb597

import Mathlib
import Definitions.hex_5d.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremS
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Theorems.hex_bb.hex_c2.Thm_Formalism_L2_SG_SpectralTiesReal_glob_f_eq
import Theorems.hex_44.hex_db.Thm_Formalism_L2_SG_SpectralTiesReal_theoremS_rec
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_primeHyp_of_stand
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SpectralTiesReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.AdBridge Formalism.L2.SG.CntLocal Formalism.L2.SG.DataInst Formalism.L2.SG.RowsConc
namespace Formalism.L2.SG.SpectralTiesReal
theorem _root_.solution
    (hLMA : ∀ D : D7, LocalModelAt D) (hDIA : ∀ D : D7, Formalism.L2.SG.Pf.LocCP.LocTied D → DensInputAt D) (hRIA : ∀ D : D7, RowsInputP D)
    (hNG : RowNGC)
    (C₄ Cthr : ℝ) (h4 : 1 ≤ C₄) :
    ∃ CA C : ℝ, Cthr ≤ CA ∧ 1 ≤ CA ∧ 0 ≤ C ∧ C ≤ CA ∧
    ∀ (C0 CG CDel cT Cb : ℝ), 1 ≤ C0 → 0 ≤ CG → 4 < CDel → 0 < cT → 0 < Cb → 1 < cT * Cb →
    ∃ k0 : ℕ, ∀ Cg cb Cw cTf CT C0f : ℝ, ∃ Cn C'₀ Cl₀ : ℝ, 0 ≤ Cn ∧ ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (L : SizeData₂ D) (T : STies D) (hF : FinX T.Y) (u u' : D.what₂.Word)
      (G0 : Sz.Glob (InfinitePlace D.host.E)) (de de' : ℕ → ℝ) (l : ℕ)
      (i0 i0' : ∀ _ : InfinitePlace T.X.B.I.F, Fin D.R.k) (νq : T.X.B.I.Ginf → Measure T.X.B.I.Ginf)
      (X0 : Fin (2 * D.R.rS + 2) → Fin T.X.B.I.n → T.X.B.I.E)
      (Lsp : LocSp D T.Y.M) (ϖ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, 𝒪[(D.s.atP p).Fp])
      (κ : Formalism.L2.SG.TermDef.Term D u u' (T.X.Fu u) (T.Y.what₂ u) → ℕ)
      (Q : Formalism.L2.SG.PairVal.PairSys D u u' (T.X.Fu u) (T.Y.what₂ u)) (nc Th Cp Cf : ℝ),
      u ≠ u' → 0 ≤ L.sc.b →

      CarrierFull T.X T.hb T.Y u u' X0 T.ψ (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) C Th
        (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q i0 i0' νq C₄ CA G0 de de' l →
      Fintype.card (InfinitePlace T.X.B.I.F) = D.R.f →

      k0 ≤ G0.k →
      J.SzHyp G0 CA C0 CG CDel cT Cb L.sc.b Cp Th de de' (D.mem u).A.T (D.mem u').A.T (D.duS u) (D.duS u') l →
      16 ≤ Sz.cExp CDel cT Cb * Cf → Cf * Real.log L.sc.b ≤ G0.f * Real.log G0.k →
      2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k →
      PB.SizeNumbers G0.k G0.r G0.f L.sc.b G0.g1 G0.g2 (1 / 3) Cn →
      (G0.size de (D.mem u).A.T (D.duS u)).Dstar = D.what₂.Dstar →

      (T.Y.tO u u').RowBig (epsL D) (ddC T.X T.Y u u') → (T.Y.tO u u').RowNotScalar (epsL D) (ddC T.X T.Y u u') →
      Formalism.MainNotions.S.Cnt.Hyp0 D L C' Cl Cg cb Cw cTf CT C0f →
      Formalism.MainNotions.S.Cnt.Stand D u u' → ConcTie T.X T.Y → (T.Y.tO u u').AbsConv →

      (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] →
      (∀ p, Irreducible (ϖ p)) → Formula T.Y.δ Lsp u u' (T.X.Fu u) (T.Y.what₂ u) nc → RowLabel κ →
      RowsSum (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) κ (nc * ∏' p, alpD u u' p)
        (Formalism.L2.SG.RealObj.VtPt T.X u u' 1 i0 i0' (T.Y.FN u) (T.Y.FN u') νq) →

      Formalism.L2.SG.MassDataForm.RowFormC T.X T.hb T.Y u u' X0 T.ψ
        (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) C Th
        (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q T.Y.M T.Y.δ i0 i0' νq κ nc →
      PB.MassDataHyp (massDataY T.X T.hb T.Y u u' X0 T.ψ (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) C Th
          (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q i0 i0' νq) →
      PB.Link (T.Y.tO u u') (massDataY T.X T.hb T.Y u u' X0 T.ψ (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p) C Th
          (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q i0 i0' νq)
        G0 de (D.mem u).A.T (D.duS u) (D.duS u') →
      PB.SplitInputs (T.Y.tO u u') (massDataY T.X T.hb T.Y u u' X0 T.ψ (supDens Lsp T.Y.δ ϖ u u' (T.X.Fu u) (T.Y.what₂ u) / ∏' p, alpD u u' p)
          C Th (Formalism.L2.SG.PairVal.vRdef D u u' (T.X.Fu u) (T.Y.what₂ u) T.Y.δ T.Y.M) Q i0 i0' νq).tt →

      Formalism.L2.SG.TermOp.KExpansion (T.X.Fu u) (T.X.Fu u') (T.Y.cs u) (T.Y.cs u') (T.Y.FN u) (T.Y.FN u') T.Y.hK
        (T.Y.Dt u) (T.Y.Dt u') →
      Formalism.L2.SG.TermOp.AbsConvT (T.X.Fu u) (T.X.Fu u') T.Y.TR (T.Y.cs u) (T.Y.cs u') (T.Y.FN u) (T.Y.FN u') →
      (T.Y.tO u u').IdDegenerate → (T.Y.tO u u').part (T.Y.tO u u').degSet = 0 →
      ‖(T.Y.tO u u').K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * ((D.duS u : ℝ) * (D.duS u') / D.what₂.Dstar) ∧
      L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar := by
  obtain ⟨CA, C, h1, h2, h3, h5, hrest⟩ := theoremS_rec hLMA hDIA hRIA C₄ Cthr h4
  refine ⟨CA, C, h1, h2, h3, h5, ?_⟩
  intro C0 CG CDel cT Cb hC0 hCG hCDel hcT hCb hcTb
  obtain ⟨k0, hk0⟩ := hrest C0 CG CDel cT Cb hC0 hCG hCDel hcT hCb hcTb
  refine ⟨k0, ?_⟩
  intro Cg cb Cw cTf CT C0f
  obtain ⟨Cn, hCn, C'₀, Cl₀, hNG'⟩ := hNG Cg cb Cw cTf CT C0f
  refine ⟨Cn, C'₀, Cl₀, hCn, ?_⟩
  intro C' Cl hC' hCl D L T hF u u' G0 de de' l i0 i0' νq X0 Lsp ϖ κ Q nc Th Cp Cf huu hb hCar hcard hk hSz h16 hCf hk2
    hSN hDst hRB hRNS hH0 hSt hCT hAC hmod hϖ hFo hRL hRS hRF hBI hLk hSI hKE hAT hID hpart
  have hNGr := hNG' C' Cl hC' hCl D L T.X T.Y u u' hH0 hSt hCT hAC
  have hCar' := hCar
  obtain ⟨Wp, Wq, i1, i2, i3, i4, i5, S, Tw, fw, ν', m₀, τ, Qm, Qim, eP, eQ, _, hSG, _, _, _, hComp, _⟩ := hCar'
  have hComp' := hComp
  unfold Formalism.L2.SG.DataInst.Compat at hComp'
  have hGr : G0.r = D.R.rS := by rw [← hSG]; exact hComp'.1
  have hGk : G0.k = D.R.k := by rw [← hSG]; exact hComp'.2.1
  have hGf : G0.f = D.R.f := by rw [← hSG]; exact glob_f_eq S hComp
  have hCT' := hCT
  unfold Formalism.L2.SG.RowsConc.ConcTie at hCT'
  obtain ⟨_, _, hdu, hDs, _, _, ⟨_, _, _, _, _, _, _, hLT⟩, _⟩ := hCT'
  have hPH : Formalism.MainNotions.S.Lat.PrimeHyp D u (Formalism.MainNotions.S.Lat.Tu D u') := by
    first
    | exact Formalism.MainNotions.VanishingOnXAndXPlus.primeHyp_of_stand D u u' hSt
    | exact Formalism.MainNotions.VanishingOnXAndXPlus.primeHyp_of_stand D u u' (by unfold Formalism.MainNotions.VanishingOnXAndXPlus.Stand; unfold Formalism.MainNotions.S.Cnt.Stand at hSt; exact hSt)
  have hrat : (D.duS u : ℝ) * (D.duS u') / (G0.size de (D.mem u).A.T (D.duS u)).Dstar =
      Formalism.L2.SG.RowsConc.ddC T.X T.Y u u' := by
    rw [hDst]
    unfold Formalism.L2.SG.RowsConc.ddC
    rw [hdu u, hdu u', hDs]
  have heL : Real.exp (-((1 / 3 : ℝ) * G0.k * G0.f * Real.log G0.k)) = Formalism.L2.SG.RowsConc.epsL D := by
    unfold Formalism.L2.SG.RowsConc.epsL
    rw [hGk, hGf]
  have heN : ((2 : ℝ) ^ (G0.k - 2 * G0.r - 5))⁻¹ * Real.exp (Cn * ((2 * G0.r + 2 : ℕ) : ℝ) ^ 5 * G0.f * Real.log L.sc.b) =
      Formalism.L2.SG.RowsConc.epsNG D L Cn := by
    unfold Formalism.L2.SG.RowsConc.epsNG Formalism.L2.SG.RowsConc.mR
    rw [hGk, hGr, hGf]
  exact hk0 D L T.X T.hb T.Y hF u u' G0 de de' l i0 i0' νq X0 T.ψ Lsp ϖ κ Q nc Th Cp Cf (1 / 3) Cn huu ⟨T.hI hF⟩ hb hCar
    hcard hk hSz h16 hCf hk2 hmod hPH hLT hϖ hFo hRL hRS hRF hBI hLk hSI hSN
    (by first | (rw [heL, hrat]; exact hRB) | (convert hRB using 1 <;> first | exact heL | exact hrat))
    (by first | (rw [heL, hrat]; exact hRNS) | (convert hRNS using 1 <;> first | exact heL | exact hrat))
    (by first | (rw [heN, hrat]; exact hNGr) | (convert hNGr using 1 <;> first | exact heN | exact hrat))
    hDst hKE hAT hID hpart
end Formalism.L2.SG.SpectralTiesReal
