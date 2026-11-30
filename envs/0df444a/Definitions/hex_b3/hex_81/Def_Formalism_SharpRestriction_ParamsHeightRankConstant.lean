-- Prove2me | Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
-- name    : Formalism_SharpRestriction_ParamsHeightRankConstant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:35:58.1461+00:00
-- url     : https://prove2.me/theorems/b381c010-627a-4d6d-852c-0d11ec2adf76
-- title:
--   Params Height Rank Constant
-- statement:
--   Definitions and structural lemmas for Params Height Rank Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions
namespace FamP
variable {eps : ℝ} (Fm : FamP eps)
def CkLow : ℝ := Fm.PK.getD 0 0
def Ck6 : ℝ := Fm.PK.getD 1 0
def CfL : ℝ := Fm.PK.getD 2 0
def cLL : ℝ := Fm.PK.getD 3 0
def CnW : ℝ := Fm.PK.getD 4 0
def Crho : ℝ := Fm.PK.getD 5 0
def CDelG : ℝ := Fm.PK.getD 6 0
def CLw : ℝ := Fm.PK.getD 7 0
def Cj0 : ℝ := Fm.PK.getD 8 0
def Cw : ℝ := Fm.PK.getD 9 0
def cw : ℝ := Fm.PK.getD 10 0
def CDel : ℝ := Fm.PK.getD 11 0
def CCount : ℝ := Fm.PK.getD 12 0
def Ch0r : ℝ := Fm.PK.getD 13 0
def Ch0k : ℝ := Fm.PK.getD 14 0
def Ch0N : ℝ := Fm.PK.getD 15 0
def Cgap : ℝ := Fm.PK.getD 16 0
def CetaF : ℝ := Fm.PK.getD 17 0
def CY : ℝ := Fm.PK.getD 18 0
def CYL : ℝ := Fm.PK.getD 19 0
def Cpde : ℝ := Fm.PK.getD 20 0
def CccK : ℝ := Fm.PK.getD 21 0
def CF : ℝ := Fm.PK.getD 22 0
def CP : ℝ := Fm.PT.getD 0 0
def eP : ℝ := Fm.PT.getD 1 0
def Cp : ℝ := Fm.PT.getD 2 0
def Cb : ℝ := Fm.PT.getD 3 0
def cTO : ℝ := Fm.PT.getD 4 0
def ChT : ℝ := Fm.PT.getD 5 0
def CbN : ℝ := Fm.PT.getD 6 0
def cPre : List ℝ := [Fm.CP]
def cOut : List ℝ := [Fm.Ct, Fm.Cc, Fm.CT2, Fm.CLw, Fm.Cj0, Fm.cw, Fm.CYL, Fm.Cpde, Fm.CccK,
  Fm.CP, Fm.Cp, Fm.eP, Fm.cTO, Fm.CTu, Fm.CetaF, max Fm.Co Fm.J]
def cMid (CH : ℝ) : List ℝ := [CH, Fm.CGam, Fm.Csz, Fm.Csz, Fm.Csz, Fm.Csz, Fm.Csz, Fm.cX.err.g,
  Fm.GK.La, Fm.CF]
def cLast : List ℝ := [Fm.CkLow, Fm.Ck6, Fm.CfL, Fm.cLL⁻¹, Fm.Crho, Fm.Crho, Fm.CDelG, Fm.Cw, Fm.CDel,
  Fm.CCount, Fm.Ch0r, Fm.Ch0k, Fm.Ch0N, Fm.Cgap, Fm.CY, Fm.Cb, Fm.ChT, Fm.CbN,
  Fm.GK.rho, Fm.GK.kII, Fm.GK.tII, Fm.GK.DII, Fm.GK.szII, Fm.GK.kII', Fm.GK.DI, Fm.GK.kappaThresholdOne,
  Fm.GK.kappaThresholdTwo, Fm.GK.kI, Fm.GK.CN, Fm.GK.CN, Fm.GK.CN, Fm.GK.CN]
example := @cPre.eq_1
example := @cOut.eq_1
example := @cMid.eq_1
example := @cLast.eq_1
end FamP
structure TransportedAlt where
  pre : ℝ
  t : List ℝ → ℝ
  mid : List ℝ → ℝ
  last : List ℝ → ℝ
def TransportedAlt.le (K K' : TransportedAlt) : Prop :=
  K.pre ≤ K'.pre ∧ (∀ l, K.t l ≤ K'.t l) ∧ (∀ l, K.mid l ≤ K'.mid l) ∧ ∀ l, K.last l ≤ K'.last l
def TransportedAlt.sup (K K' : TransportedAlt) : TransportedAlt :=
  ⟨max K.pre K'.pre, fun l => max (K.t l) (K'.t l), fun l => max (K.mid l) (K'.mid l), fun l => max (K.last l) (K'.last l)⟩
def FamP.Large {eps : ℝ} (Fm : FamP eps) (K : TransportedAlt) (CH : ℝ) : Prop :=
  (∀ c ∈ Fm.cPre, K.pre ≤ c) ∧ True ∧ (∀ c ∈ Fm.cMid CH, K.mid Fm.cOut ≤ c) ∧
    ∀ c ∈ Fm.cLast, K.last (Fm.cOut ++ Fm.cMid CH) ≤ c
abbrev FamClass : Type 1 := ∀ {eps : ℝ}, FamP eps → Prop
def Closed (𝒞 : FamClass) (P : ∀ {eps : ℝ}, FamP eps → ℝ → Prop) : Prop :=
  ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε1 → ∃ K : TransportedAlt, ∀ (Fm : FamP eps) (CH : ℝ),
    𝒞 Fm → Fm.Large K CH → P Fm CH
def TuSize {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.L x i).TuGe ∧
    ∀ u, Real.log (((Fm.D x i).mem u).A.T : ℝ) ≤ Fm.CTu * (Fm.D x i).R.m * (Fm.L x i).sc.L
def DGamSize {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, FactDGam (Fm.D x i) C
def DesignExists (𝒞 : FamClass) (C0 : ℝ) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → ∀ K : TransportedAlt, ∃ (Fm : FamP eps) (CH : ℝ),
    𝒞 Fm ∧ 0 ≤ CH ∧ Fm.Large K CH ∧ ChosenE Fm C0 CH ∧ TuSize Fm ∧
      DGamSize Fm
end Formalism.MainNotions
end


