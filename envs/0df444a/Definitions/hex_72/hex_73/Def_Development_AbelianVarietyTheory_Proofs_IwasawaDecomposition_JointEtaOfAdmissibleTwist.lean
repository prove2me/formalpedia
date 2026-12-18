-- Prove2me | Definitions.hex_72.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwist
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwist
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:48:49.427099+00:00
-- url     : https://prove2.me/theorems/7273dc2b-ca08-54ec-a479-21676703b790
-- title:
--   Joint Eta Of Admissible Twist
-- statement:
--   Definitions and structural lemmas for Joint Eta Of Admissible Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointEtaOfAdmissibleTwist.lean

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_fb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicFormsLevelGroupEqTwistLevel
import Definitions.hex_c0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePlaceLevelPlacesDistinctUnderlying
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitTwistPlaceOverProductCharacterRamifie
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
namespace GlobalTheory.JointLevel
open scoped TensorProduct
open Formalism.IndefR Formalism.BasicNotions.TH GlobalTheory.MtRead GlobalTheory.MtLev
open Formalism.L2.DIV (redFn rTup levFn kP blockTri blk2 blkOf dBlk upperLeftBlock ext1 G0 Pl)
section Loc
variable {D : D7} {V : HSp D} {n : ℕ} {hF : D.host.F = maximalRealSubfield D.host.E} {P : principalLevelFrame.RowPsi V n}
end Loc
variable {D : D7}
def UniDat (iso : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), ZMod (D.host.g kv.1) ≃+* kP (NX.pG D kv))
    (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (f : Formalism.IndefR.NX.U D.nd → ℂ) {n : ℕ}
    (L : Formalism.L2.DIV.LevDat D.host.E ℂ n) : Prop :=
  ∃ hr : L.r = D.R.r, blkOf (n := n) L.r L.t = blk2 L.r ∧ (∀ PP, PP ∈ L.Pg ↔ ∃ kv, PP = NX.pG D kv) ∧
    (∀ PP ∈ L.Q, PP ∈ Set.range Pq ∧ IsSplitPl D.host PP ∧ ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) ∧
    ∃ eG : G0g D.nd ≃* G0 L.Pg L.r,
      (∀ (g : G0g D.nd) kv (h : NX.pG D kv ∈ L.Pg) (a c : Fin L.r),
        (eG g ⟨NX.pG D kv, h⟩).val a c = iso kv ((g kv).val (Fin.cast hr a) (Fin.cast hr c))) ∧
      (∀ g, eG g ∈ L.P.H ↔ g ∈ Formalism.IndefR.NX.U D.nd) ∧
      ∀ g (h : eG g ∈ L.P.H) (h' : g ∈ Formalism.IndefR.NX.U D.nd), ((L.P.chi ⟨eG g, h⟩ : ℂˣ) : ℂ) = f ⟨g, h'⟩
section Dat
variable {iso : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), ZMod (D.host.g kv.1) ≃+* kP (NX.pG D kv)}
  {Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host} {f : Formalism.IndefR.NX.U D.nd → ℂ}
end Dat
section Shape
variable {iso : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), ZMod (D.host.g kv.1) ≃+* kP (NX.pG D kv)}
  {Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host} {f : Formalism.IndefR.NX.U D.nd → ℂ}
  {V : HSp D} {hF : D.host.F = maximalRealSubfield D.host.E} {P : principalLevelFrame.RowPsi V D.R.nV}
end Shape
section Rows
open Formalism.IndefR.Links Formalism.IndefR.RecTie Formalism.L2.DIV
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {cG : G0 R.Pg D.R.r ≃* G0g D.nd}
end Rows
end GlobalTheory.JointLevel
end


