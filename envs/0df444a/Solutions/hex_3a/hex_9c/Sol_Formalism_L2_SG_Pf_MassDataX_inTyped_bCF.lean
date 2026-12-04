-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.inTyped_bCF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:56:01.609864+00:00
-- url     : https://prove2.me/submissions/53868947-3d37-4fa4-a431-f690fecb976d

import Definitions.hex_16.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXTied
import Definitions.hex_c0.hex_82.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataVolumesS
import Definitions.hex_53.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataLevelS
import Definitions.hex_d0.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXMasses
import Definitions.hex_d2.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXConditions
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_80.hex_ce.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_sdLocX_holds
import Theorems.hex_d3.hex_f9.Thm_Formalism_L2_SG_Pf_MassDataX_inTypedC_loc
import Theorems.hex_03.hex_07.Thm_Formalism_L2_SG_Pf_MassDataX_sTypIdx_holds
import Theorems.hex_db.hex_3d.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_unramAt_of_cm
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets Formalism.L2.SG.MassDataConc Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ)
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (T : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (sd C Th : ℝ)
  {F0 : FlagG (VS D) D.R.rS ((Lat.Tu D u : ℕ) : D.host.E)} {what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}
  (vR : Formalism.L2.SG.TermDef.Term D u u' F0 what₂ → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' F0 what₂)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution (hX : HypX X hb FdN FdN' u u') (hP : ProdConv X u u' ψ) (hL : LocTieX X ψ u) (hL' : LocTieX X ψ u')
    (hTF : TypFacts X u u') (hψ : IsCharAF X.B.I.F ψ) (hstd : IsStdChar ψ) :
    (bCF X hb hK FdN FdN' u u' X0 ψ T sd C Th vR Q M δ i0 i0' νq).InTyped :=
  inTypedC_loc X hb hK FdN FdN' u u' X0 ψ T sd C Th vR Q M δ i0 i0' νq
    (fun X v => SDL.sdLocX_holds X v) (fun X v _ => Formalism.L2.SG.Pf.NcX.OmVSt.unramAt_of_cm X.B.I.cm v) sTypIdx_holds
    hψ hstd hX hP hL hL' hTF
end Formalism.L2.SG.Pf.MassDataX
