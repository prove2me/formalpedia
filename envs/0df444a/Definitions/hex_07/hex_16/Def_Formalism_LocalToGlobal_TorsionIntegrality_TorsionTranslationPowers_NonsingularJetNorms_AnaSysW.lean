-- Prove2me | Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:07:37.64966+00:00
-- url     : https://prove2.me/theorems/071683d8-3a4b-5c5d-90be-8b2107d620b6
-- title:
--   Ana Sys W
-- statement:
--   Definitions and structural lemmas for Ana Sys W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_f0.hex_96.Thm_Formalism_L2_Th1_F_discNeZero
import Theorems.hex_4a.hex_d4.Thm_Formalism_L2_Th1_F_sigmaEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


set_option autoImplicit false
open PowerSeries
noncomputable section
namespace Formalism.L2.Th1.E
namespace AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
def Rd (f : ℂ → ℂ) (S : PowerSeries ℂ_[l]) : Prop := AnalyticAt ℂ f 0 ∧ inW l ι W f = S
variable {l ι W}
variable (l ι W)
theorem Rd.opU (x : ℂ) :
    Rd l ι W (F.opU L x (F.sgStar L)) (inW l ι W (F.opU L x (F.sgStar L))) := by
  have hs : Differentiable ℂ (F.wSigma L) := F.sigmaEntire L
  have hd : Differentiable ℂ (F.opU L x (F.sgStar L)) := by
    unfold F.opU F.sgStar F.herm
    fun_prop
  refine ⟨?_, rfl⟩
  first
  | exact hd.analyticAt 0
  | exact Differentiable.analyticAt hd 0
abbrev xc (t : ℂ) : ℂ_[l] := ι (L.weierstrassP t) - W.b₂ / 12
abbrev yc (t : ℂ) : ℂ_[l] :=
  (ι (L.derivWeierstrassP t) - W.a₁ * (ι (L.weierstrassP t) - W.b₂ / 12) - W.a₃) / 2
variable {l L ι W}
theorem disc_ne (hU : Unif l L ι W) : W.Δ ≠ 0 := by
  intro hΔ
  have h1 := hU.1
  have h2 := hU.2
  simp only [A.g₂, A.g₃] at h1 h2
  have hc := WeierstrassCurve.c_relation W
  rw [hΔ] at hc
  apply F.discNeZero L
  apply ι.injective
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero]
  rw [← h1, ← h2]
  linear_combination (-1 / 1728) * hc
theorem nonsing (hU : Unif l L ι W) (t : ℂ) (ht : t ∉ L.lattice) :
    W.toAffine.Nonsingular (xc l L ι W t) (yc l L ι W t) := by
  have hΔ := disc_ne hU
  have h1 := hU.1
  have h2 := hU.2
  simp only [A.g₂, A.g₃, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h1 h2
  have hn : (curveL l L ι).toAffine.Nonsingular (ι (L.weierstrassP t)) (ι (L.derivWeierstrassP t) / 2) := by
    first
    | exact AnaSys.nonsing (l := l) (L := L) (ι := ι) t ht
    | exact AddThm.nonsing (l := l) (L := L) (ι := ι) t ht
  have he : (curveL l L ι).toAffine.Equation (ι (L.weierstrassP t)) (ι (L.derivWeierstrassP t) / 2) := by
    first
    | exact hn.1
    | exact hn.left
    | exact (WeierstrassCurve.Affine.nonsingular_iff' _ _).1 hn |>.1
  rw [WeierstrassCurve.Affine.equation_iff] at he
  simp only [curveL, A.shortW] at he
  have heq : W.toAffine.Equation (xc l L ι W t) (yc l L ι W t) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [xc, yc, WeierstrassCurve.b₂]
    linear_combination he + (ι (L.weierstrassP t) / 4) * h1 + (1 / 4) * h2
  first
  | exact WeierstrassCurve.Affine.nonsingular_of_Δ_ne_zero heq hΔ
  | (haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
     exact (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq)
  | (haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
     exact (WeierstrassCurve.Affine.equation_iff_nonsingular (W := W)).mp heq)
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
def W0 : WeierstrassCurve ℂ := W.map (ι.symm : ℂ_[l] →+* ℂ)
variable {l L ι W}
section Trans
open F.TaylorWp
variable (L : PeriodPair) (V : WeierstrassCurve ℂ) (t : ℂ)
def xf : ℂ → ℂ := fun z => L.weierstrassP (z + t) + -(V.b₂ / 12)
def yf : ℂ → ℂ := fun z => (1 / 2) * (L.derivWeierstrassP (z + t) + (-V.a₁ * xf L V t z + -V.a₃))
variable {L V}
end Trans
section Law
variable [DecidableEq ℂ_[l]]
end Law
end AnaSysW
end Formalism.L2.Th1.E


